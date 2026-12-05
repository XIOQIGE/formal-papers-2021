module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Integral mixed circulant graph", arXiv:2106.01261, https://arxiv.org/abs/2106.01261. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Foundations for Integral Mixed Circulant Graphs

Core definitions and API for Monu Kadyan and Bikash Bhattacharjya, *Integral mixed circulant
graphs* (`arXiv:2106.01261`), stated on canonical `Digraph`, `SimpleGraph.IsIntegral`,
`Matrix.rowCirculant`, and `ZMod` carriers:

1. **Hermitian adjacency matrix and integrality on finite digraphs**: `hermitianAdjMatrix`
   (Liu–Li 2015), proof of Hermiticity, `hermitianSpectrum`, `IsHermitianIntegral`, equivalence
   with roots of the characteristic polynomial, agreement with `SimpleGraph.IsIntegral` on
   `G.toDigraph`, and graph-isomorphism invariance.
2. **Symbol sets and mixed circulant graphs on `ZMod n`**: `IsSymmZMod`, `IsSkewSymmZMod`,
   `skewPart` ($\overline{\mathcal{C}}$), `symmPart`
   ($\mathcal{C} \setminus \overline{\mathcal{C}}$), `mixedCirculantGraph`
   ($\mathrm{Circ}(\mathbb{Z}_n, \mathcal{C})$), isomorphism with
   `Digraph.cayley (Multiplicative (ZMod n))`, and reindexing of its Hermitian adjacency matrix to
   `Matrix.rowCirculant`.
3. **Complex primitive roots of unity `primRoot n`** ($w_n = \exp(2\pi i / n)$) and **Wasin So /
   mod-4 divisor sets**: `mSet` ($M_n(d)$), `gSet` ($G_n(d)$), `gSetZMod`, `oddDivisors` ($D_g$),
   `oddDivisorsMod` ($D_g^r$), `mSetMod` ($M_n^r(d)$), `gSetMod` ($G_n^r(d)$), and `gSetModZMod`.

## Main declarations

- `Papers.arxiv_2106_01261.hermitianAdjMatrix`
- `Papers.arxiv_2106_01261.hermitianSpectrum`
- `Papers.arxiv_2106_01261.IsHermitianIntegral`
- `Papers.arxiv_2106_01261.IsSymmZMod`, `Papers.arxiv_2106_01261.IsSkewSymmZMod`
- `Papers.arxiv_2106_01261.skewPart`, `Papers.arxiv_2106_01261.symmPart`
- `Papers.arxiv_2106_01261.mixedCirculantGraph`
- `Papers.arxiv_2106_01261.hermitianAdjMatrix_mixedCirculantGraph_reindex`
- `Papers.arxiv_2106_01261.primRoot`
- `Papers.arxiv_2106_01261.mSet`, `Papers.arxiv_2106_01261.gSet`,
  `Papers.arxiv_2106_01261.gSetZMod`, `Papers.arxiv_2106_01261.oddDivisors`,
  `Papers.arxiv_2106_01261.oddDivisorsMod`, `Papers.arxiv_2106_01261.mSetMod`,
  `Papers.arxiv_2106_01261.gSetMod`, `Papers.arxiv_2106_01261.gSetModZMod`

## Source correspondence

- `Mixed_circulant_20May.tex` (Sections 1–3 definitions):
  - Section 1 (Hermitian adjacency matrix, mixed/oriented/simple Cayley & circulant graphs):
    `hermitianAdjMatrix`, `hermitianSpectrum`, `IsHermitianIntegral`, `IsSymmZMod`,
    `IsSkewSymmZMod`, `skewPart`, `symmPart`, `mixedCirculantGraph`.
  - Section 2 (`M_n(d)`, `G_n(d)`, circulant matrix representation):
    `hermitianAdjMatrix_mixedCirculantGraph_reindex`, `primRoot`, `mSet`, `gSet`, `gSetZMod`.
  - Section 3 (`M_n^r(d)`, `G_n^r(d)`, `D_g`, `D_g^r`):
    `oddDivisors`, `oddDivisorsMod`, `mSetMod`, `gSetMod`, `gSetModZMod`.

## Formalization Notes

None for the foundational definitions in Sections 1–3.
-/

public section

open scoped BigOperators Polynomial ComplexConjugate

namespace Papers.arxiv_2106_01261

private lemma gcd_sub_self_left {n m : ℕ} (h : m ≤ n) : Nat.gcd (n - m) n = Nat.gcd m n := by
  have h1 : m + (n - m) = n := Nat.add_sub_of_le h
  have h2 : n - m + m = n := Nat.sub_add_cancel h
  calc Nat.gcd (n - m) n
      = Nat.gcd (n - m) (m + (n - m)) := by rw [h1]
    _ = Nat.gcd (n - m) m := Nat.gcd_add_self_right (n - m) m
    _ = Nat.gcd m (n - m) := Nat.gcd_comm _ _
    _ = Nat.gcd m (n - m + m) := (Nat.gcd_add_self_right m (n - m)).symm
    _ = Nat.gcd m n := by rw [h2]

private lemma zmod_val_neg_of_ne_zero {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) :
    (-x).val = n - x.val := by
  have hlt1 : x.val < n := ZMod.val_lt x
  have hlt2 : (-x).val < n := ZMod.val_lt (-x)
  have hpos1 : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx ((ZMod.val_eq_zero x).mp h)
  have hpos2 : 0 < (-x).val := Nat.pos_of_ne_zero fun h ↦
    hx (neg_eq_zero.mp ((ZMod.val_eq_zero (-x)).mp h))
  have hsum0 : ((x.val + (-x).val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  have hdvd : n ∣ x.val + (-x).val := (ZMod.natCast_eq_zero_iff _ n).mp hsum0
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : k = 1 := by
    have hk_pos : 0 < k := by
      by_contra h
      have h0 : k = 0 := by omega
      rw [h0, mul_zero] at hk
      omega
    have hk_lt : k < 2 := by
      by_contra h
      have h2 : 2 * n ≤ n * k := by
        calc 2 * n = n * 2 := by ring
          _ ≤ n * k := Nat.mul_le_mul_left n (by omega)
      omega
    omega
  rw [hk1, mul_one] at hk
  omega

/-! ### 1. Hermitian Adjacency Matrix and Integrality on Finite Digraphs -/

section HermitianAdjacencyMatrix

variable {V : Type*}

/-- The Hermitian adjacency matrix `H(D)` (Liu–Li 2015) of a digraph `D`: entry `(u, v)` is `1`
if both `(u, v)` and `(v, u)` are arcs, `i` if `(u, v)` is an arc and `(v, u)` is not, `-i` if
`(v, u)` is an arc and `(u, v)` is not, and `0` otherwise. -/
noncomputable def hermitianAdjMatrix (D : Digraph V) [DecidableRel D.Adj] : Matrix V V ℂ :=
  Matrix.of fun u v ↦
    if D.Adj u v then (if D.Adj v u then 1 else Complex.I)
    else (if D.Adj v u then -Complex.I else 0)

theorem hermitianAdjMatrix_def (D : Digraph V) [DecidableRel D.Adj] :
    hermitianAdjMatrix D = Matrix.of fun u v ↦
      if D.Adj u v then (if D.Adj v u then 1 else Complex.I)
      else (if D.Adj v u then -Complex.I else 0) := by
  unfold hermitianAdjMatrix; rfl

@[simp, grind =]
theorem hermitianAdjMatrix_apply (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    hermitianAdjMatrix D u v =
      if D.Adj u v then (if D.Adj v u then 1 else Complex.I)
      else (if D.Adj v u then -Complex.I else 0) := by
  rw [hermitianAdjMatrix_def]; rfl

/-- The Hermitian adjacency matrix of any digraph is Hermitian (`H(D)ᴴ = H(D)`). -/
theorem isHermitian_hermitianAdjMatrix (D : Digraph V) [DecidableRel D.Adj] :
    (hermitianAdjMatrix D).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, hermitianAdjMatrix_apply]
  by_cases huv : D.Adj u v <;> by_cases hvu : D.Adj v u <;> simp [huv, hvu]

/-- For a simple graph `G`, the Hermitian adjacency matrix of `G.toDigraph` equals `G.adjMatrix ℂ`.
-/
@[simp]
theorem hermitianAdjMatrix_toDigraph (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.toDigraph.Adj] :
    hermitianAdjMatrix G.toDigraph = G.adjMatrix ℂ := by
  ext u v
  rw [hermitianAdjMatrix_apply, SimpleGraph.adjMatrix_apply]
  simp only [SimpleGraph.toDigraph_adj]
  by_cases huv : G.Adj u v
  · have hvu : G.Adj v u := huv.symm
    simp [huv, hvu]
  · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
    simp [huv, hvu]

end HermitianAdjacencyMatrix

section HermitianSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Hermitian spectrum `Sp_H(D)` of a finite digraph `D`: the multiset of real eigenvalues of
its Hermitian adjacency matrix `H(D)`. -/
noncomputable def hermitianSpectrum (D : Digraph V) [DecidableRel D.Adj] : Multiset ℝ :=
  Finset.univ.val.map (isHermitian_hermitianAdjMatrix D).eigenvalues

theorem hermitianSpectrum_def (D : Digraph V) [DecidableRel D.Adj] :
    hermitianSpectrum D = Finset.univ.val.map (isHermitian_hermitianAdjMatrix D).eigenvalues := by
  unfold hermitianSpectrum; rfl

/-- The complex roots of the characteristic polynomial of `H(D)` are the complex casts of
`hermitianSpectrum D`. -/
theorem charpoly_roots_hermitianAdjMatrix (D : Digraph V) [DecidableRel D.Adj] :
    (hermitianAdjMatrix D).charpoly.roots = (hermitianSpectrum D).map Complex.ofReal := by
  have hchar : (hermitianAdjMatrix D).charpoly =
      ∏ i : V, (Polynomial.X -
        Polynomial.C ((isHermitian_hermitianAdjMatrix D).eigenvalues i : ℂ)) :=
    (isHermitian_hermitianAdjMatrix D).charpoly_eq
  have hne : (∏ i : V, (Polynomial.X -
      Polynomial.C ((isHermitian_hermitianAdjMatrix D).eigenvalues i : ℂ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [hchar, Polynomial.roots_prod _ _ hne, hermitianSpectrum_def]
  simp [Multiset.map_map]

/-- A finite digraph `D` is **Hermitian integral** (or simply **integral**) if every eigenvalue of
its Hermitian adjacency matrix `H(D)` is an integer. -/
def IsHermitianIntegral (D : Digraph V) [DecidableRel D.Adj] : Prop :=
  ∀ i : V, ∃ k : ℤ, (isHermitian_hermitianAdjMatrix D).eigenvalues i = (k : ℝ)

theorem isHermitianIntegral_def (D : Digraph V) [DecidableRel D.Adj] :
    IsHermitianIntegral D =
      (∀ i : V, ∃ k : ℤ, (isHermitian_hermitianAdjMatrix D).eigenvalues i = (k : ℝ)) := by
  unfold IsHermitianIntegral; rfl

@[simp]
theorem isHermitianIntegral_iff (D : Digraph V) [DecidableRel D.Adj] :
    IsHermitianIntegral D ↔
      ∀ i : V, ∃ k : ℤ, (isHermitian_hermitianAdjMatrix D).eigenvalues i = (k : ℝ) := by
  rw [isHermitianIntegral_def]

/-- Characterization of `IsHermitianIntegral` via complex roots of `H(D).charpoly`. -/
theorem isHermitianIntegral_iff_roots_charpoly (D : Digraph V) [DecidableRel D.Adj] :
    IsHermitianIntegral D ↔
      ∀ r ∈ (hermitianAdjMatrix D).charpoly.roots, ∃ k : ℤ, r = (k : ℂ) := by
  rw [isHermitianIntegral_iff, charpoly_roots_hermitianAdjMatrix, hermitianSpectrum_def]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  constructor
  · rintro h r ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := h i
    exact ⟨k, by simp [hk]⟩
  · intro h i
    obtain ⟨k, hk⟩ := h _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨k, by exact_mod_cast hk⟩

/-- For any finite simple graph `G`, `G.toDigraph` is Hermitian integral iff `G` is integral in the
sense of `SimpleGraph.IsIntegral`. -/
theorem isHermitianIntegral_toDigraph_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.toDigraph.Adj] :
    IsHermitianIntegral G.toDigraph ↔ G.IsIntegral := by
  rw [isHermitianIntegral_iff_roots_charpoly, SimpleGraph.isIntegral_iff,
    hermitianAdjMatrix_toDigraph]
  have hmap : (G.adjMatrix ℂ).charpoly =
      ((G.adjMatrix ℝ).charpoly).map (Complex.ofRealHom) := by
    rw [← Matrix.charpoly_map]
    congr 1
    ext u v
    simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  have hroots : (G.adjMatrix ℂ).charpoly.roots =
      ((G.adjMatrix ℝ).charpoly.roots).map Complex.ofRealHom := by
    have hchar : (G.adjMatrix ℝ).charpoly =
        ∏ i : V, (Polynomial.X -
          Polynomial.C (G.isHermitian_adjMatrix_real.eigenvalues i)) :=
      G.isHermitian_adjMatrix_real.charpoly_eq
    have hneℝ : (∏ i : V, (Polynomial.X -
        Polynomial.C (G.isHermitian_adjMatrix_real.eigenvalues i))) ≠ 0 :=
      (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
    have hneℂ : (∏ i : V, (Polynomial.X -
        Polynomial.C (Complex.ofRealHom (G.isHermitian_adjMatrix_real.eigenvalues i)))) ≠ 0 :=
      (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
    rw [hmap, hchar, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [Polynomial.roots_prod _ _ hneℂ, Polynomial.roots_prod _ _ hneℝ]
    simp [Multiset.map_map]
  rw [hroots]
  constructor
  · intro h r hr
    obtain ⟨k, hk⟩ := h (r : ℂ) (Multiset.mem_map_of_mem _ hr)
    exact ⟨k, Complex.ofReal_injective (by simpa using hk)⟩
  · intro h z hz
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨k, hk⟩ := h r hr
    exact ⟨k, by simp [hk]⟩

/-- Isomorphic finite digraphs have the same Hermitian spectrum. -/
theorem hermitianSpectrum_eq_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} [DecidableRel D.Adj] [DecidableRel E.Adj]
    (e : D.Iso E) :
    hermitianSpectrum D = hermitianSpectrum E := by
  have hre : Matrix.reindex e.toEquiv e.toEquiv (hermitianAdjMatrix D) = hermitianAdjMatrix E := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hermitianAdjMatrix_apply]
    have h1 : D.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ E.Adj u v :=
      e.symm.map_rel_iff
    have h2 : D.Adj (e.toEquiv.symm v) (e.toEquiv.symm u) ↔ E.Adj v u :=
      e.symm.map_rel_iff
    simp [h1, h2]
  have hroots : (hermitianAdjMatrix D).charpoly.roots = (hermitianAdjMatrix E).charpoly.roots := by
    rw [← hre, Matrix.charpoly_reindex]
  rw [charpoly_roots_hermitianAdjMatrix, charpoly_roots_hermitianAdjMatrix] at hroots
  exact Multiset.map_injective Complex.ofReal_injective hroots

/-- Isomorphic finite digraphs have the same Hermitian integrality status. -/
theorem isHermitianIntegral_iff_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} [DecidableRel D.Adj] [DecidableRel E.Adj]
    (e : D.Iso E) :
    IsHermitianIntegral D ↔ IsHermitianIntegral E := by
  rw [isHermitianIntegral_iff_roots_charpoly, isHermitianIntegral_iff_roots_charpoly,
    charpoly_roots_hermitianAdjMatrix, charpoly_roots_hermitianAdjMatrix,
    hermitianSpectrum_eq_of_iso e]

end HermitianSpectrum

/-! ### 2. Symbol Sets and Mixed Circulant Graphs on `ZMod n` -/

section SymbolSets

/-- A subset `C` of `ZMod n` is **symmetric** if `a ∈ C → -a ∈ C`. -/
def IsSymmZMod {n : ℕ} (C : Finset (ZMod n)) : Prop :=
  ∀ a ∈ C, -a ∈ C

theorem isSymmZMod_def {n : ℕ} (C : Finset (ZMod n)) :
    IsSymmZMod C = ∀ a ∈ C, -a ∈ C := by
  unfold IsSymmZMod; rfl

@[simp, grind =]
theorem isSymmZMod_iff {n : ℕ} (C : Finset (ZMod n)) :
    IsSymmZMod C ↔ ∀ a ∈ C, -a ∈ C := by
  rw [isSymmZMod_def]

/-- A subset `C` of `ZMod n` is **skew-symmetric** if `a ∈ C → -a ∉ C`. -/
def IsSkewSymmZMod {n : ℕ} (C : Finset (ZMod n)) : Prop :=
  ∀ a ∈ C, -a ∉ C

theorem isSkewSymmZMod_def {n : ℕ} (C : Finset (ZMod n)) :
    IsSkewSymmZMod C = ∀ a ∈ C, -a ∉ C := by
  unfold IsSkewSymmZMod; rfl

@[simp, grind =]
theorem isSkewSymmZMod_iff {n : ℕ} (C : Finset (ZMod n)) :
    IsSkewSymmZMod C ↔ ∀ a ∈ C, -a ∉ C := by
  rw [isSkewSymmZMod_def]

/-- The directed (skew-symmetric) part `\overline{\mathcal{C}} = {u ∈ C : -u ∉ C}` of a
symbol set `C ⊆ ZMod n`. -/
def skewPart {n : ℕ} (C : Finset (ZMod n)) : Finset (ZMod n) :=
  C.filter (fun u ↦ -u ∉ C)

theorem skewPart_def {n : ℕ} (C : Finset (ZMod n)) :
    skewPart C = C.filter (fun u ↦ -u ∉ C) := by
  unfold skewPart; rfl

@[simp, grind =]
theorem mem_skewPart {n : ℕ} (C : Finset (ZMod n)) {u : ZMod n} :
    u ∈ skewPart C ↔ u ∈ C ∧ -u ∉ C := by
  rw [skewPart_def, Finset.mem_filter]

/-- The undirected (symmetric) part `\mathcal{C} \setminus \overline{\mathcal{C}}` of a symbol
set `C ⊆ ZMod n`. -/
def symmPart {n : ℕ} (C : Finset (ZMod n)) : Finset (ZMod n) :=
  C \ skewPart C

theorem symmPart_def {n : ℕ} (C : Finset (ZMod n)) :
    symmPart C = C \ skewPart C := by
  unfold symmPart; rfl

@[simp, grind =]
theorem mem_symmPart {n : ℕ} (C : Finset (ZMod n)) {u : ZMod n} :
    u ∈ symmPart C ↔ u ∈ C ∧ -u ∈ C := by
  rw [symmPart_def, Finset.mem_sdiff, mem_skewPart]
  tauto

theorem skewPart_subset {n : ℕ} (C : Finset (ZMod n)) : skewPart C ⊆ C := by
  rw [skewPart_def]; exact Finset.filter_subset _ C

theorem symmPart_subset {n : ℕ} (C : Finset (ZMod n)) : symmPart C ⊆ C := by
  rw [symmPart_def]; exact Finset.sdiff_subset

theorem disjoint_symmPart_skewPart {n : ℕ} (C : Finset (ZMod n)) :
    Disjoint (symmPart C) (skewPart C) := by
  rw [symmPart_def]; exact Finset.sdiff_disjoint

theorem symmPart_union_skewPart {n : ℕ} (C : Finset (ZMod n)) :
    symmPart C ∪ skewPart C = C := by
  rw [symmPart_def]; exact Finset.sdiff_union_of_subset (skewPart_subset C)

theorem isSkewSymmZMod_skewPart {n : ℕ} (C : Finset (ZMod n)) :
    IsSkewSymmZMod (skewPart C) := by
  intro a ha hneg
  exact (mem_skewPart C).mp ha |>.2 ((mem_skewPart C).mp hneg |>.1)

theorem isSymmZMod_symmPart {n : ℕ} (C : Finset (ZMod n)) :
    IsSymmZMod (symmPart C) := by
  intro a ha
  rw [mem_symmPart] at ha ⊢
  exact ⟨ha.2, by simpa using ha.1⟩

theorem skewPart_eq_empty_of_isSymmZMod {n : ℕ} {C : Finset (ZMod n)} (h : IsSymmZMod C) :
    skewPart C = ∅ := by
  ext a
  simp only [mem_skewPart, Finset.notMem_empty, iff_false, not_and, not_not]
  exact h a

theorem skewPart_eq_self_of_isSkewSymmZMod {n : ℕ} {C : Finset (ZMod n)} (h : IsSkewSymmZMod C) :
    skewPart C = C := by
  ext a
  simp only [mem_skewPart, and_iff_left_iff_imp]
  exact h a

theorem symmPart_eq_self_of_isSymmZMod {n : ℕ} {C : Finset (ZMod n)} (h : IsSymmZMod C) :
    symmPart C = C := by
  rw [symmPart_def, skewPart_eq_empty_of_isSymmZMod h, Finset.sdiff_empty]

theorem symmPart_eq_empty_of_isSkewSymmZMod {n : ℕ} {C : Finset (ZMod n)} (h : IsSkewSymmZMod C) :
    symmPart C = ∅ := by
  rw [symmPart_def, skewPart_eq_self_of_isSkewSymmZMod h, Finset.sdiff_self]

theorem skewPart_union_of_symm_skew {n : ℕ} {A B : Finset (ZMod n)}
    (hA : IsSymmZMod A) (hB : IsSkewSymmZMod B) (hdisj : Disjoint A B) :
    skewPart (A ∪ B) = B := by
  ext x
  simp only [mem_skewPart, Finset.mem_union, not_or]
  constructor
  · rintro ⟨hxA | hxB, hnegA, _⟩
    · exact absurd (hA x hxA) hnegA
    · exact hxB
  · intro hxB
    refine ⟨Or.inr hxB, fun hnegA ↦ ?_, hB x hxB⟩
    have hxA : x ∈ A := by simpa using hA (-x) hnegA
    exact Finset.disjoint_left.mp hdisj hxA hxB

theorem symmPart_union_of_symm_skew {n : ℕ} {A B : Finset (ZMod n)}
    (hA : IsSymmZMod A) (hB : IsSkewSymmZMod B) (hdisj : Disjoint A B) :
    symmPart (A ∪ B) = A := by
  rw [symmPart_def, skewPart_union_of_symm_skew hA hB hdisj,
    Finset.union_sdiff_cancel_right hdisj]

end SymbolSets

section MixedCirculant

/-- The **mixed circulant graph** `\mathrm{Circ}(\mathbb{Z}_n, \mathcal{C})` on `ZMod n` with
symbol set `C ⊆ ZMod n`: there is an arc `(u, v)` iff `v - u ∈ C`. -/
def mixedCirculantGraph (n : ℕ) (C : Finset (ZMod n)) : Digraph (ZMod n) where
  Adj u v := v - u ∈ C

theorem mixedCirculantGraph_def (n : ℕ) (C : Finset (ZMod n)) :
    mixedCirculantGraph n C = ⟨fun u v ↦ v - u ∈ C⟩ := by
  unfold mixedCirculantGraph; rfl

@[simp, grind =]
theorem mixedCirculantGraph_adj (n : ℕ) (C : Finset (ZMod n)) (u v : ZMod n) :
    (mixedCirculantGraph n C).Adj u v ↔ v - u ∈ C := by
  rw [mixedCirculantGraph_def]

/-- Decidability of adjacency in `mixedCirculantGraph n C`. -/
instance instDecidableRelMixedCirculantGraph (n : ℕ) (C : Finset (ZMod n)) :
    DecidableRel (mixedCirculantGraph n C).Adj :=
  fun u v ↦ decidable_of_iff (v - u ∈ C) (mixedCirculantGraph_adj n C u v).symm

/-- The mixed circulant graph `\mathrm{Circ}(\mathbb{Z}_n, \mathcal{C})` is canonically
isomorphic to the Cayley digraph on `Multiplicative (ZMod n)` with connection set `ofAdd '' C`. -/
def mixedCirculantGraphIsoCayley (n : ℕ) (C : Finset (ZMod n)) :
    (mixedCirculantGraph n C).Iso
      (Digraph.cayley (Multiplicative (ZMod n))
        (Multiplicative.ofAdd '' (C : Set (ZMod n)))) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' {u v} := by
    rw [mixedCirculantGraph_adj, Digraph.cayley_adj]
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, h⟩
      have hx' : x = v - u := by
        have h' := congrArg Multiplicative.toAdd h
        simpa [sub_eq_add_neg, add_comm] using h'
      exact hx' ▸ hx
    · intro h
      refine ⟨v - u, h, ?_⟩
      rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, mul_comm]

theorem isLoopless_mixedCirculantGraph_iff (n : ℕ) (C : Finset (ZMod n)) :
    (mixedCirculantGraph n C).IsLoopless ↔ (0 : ZMod n) ∉ C := by
  constructor
  · intro h h0
    exact h 0 (by simpa using h0)
  · intro h u hu
    apply h
    simpa [sub_self] using hu

theorem isSymmetric_mixedCirculantGraph_iff {n : ℕ} (C : Finset (ZMod n)) :
    (mixedCirculantGraph n C).IsSymmetric ↔ IsSymmZMod C := by
  constructor
  · intro h a ha
    have hadj : (mixedCirculantGraph n C).Adj 0 a := by simpa using ha
    simpa using h hadj
  · intro h u v huv
    rw [mixedCirculantGraph_adj] at huv ⊢
    simpa [neg_sub] using h (v - u) huv

theorem isOriented_mixedCirculantGraph_iff {n : ℕ} (C : Finset (ZMod n)) :
    (mixedCirculantGraph n C).IsOriented ↔ IsSkewSymmZMod C := by
  constructor
  · intro h a ha
    have hadj : (mixedCirculantGraph n C).Adj 0 a := by simpa using ha
    simpa using h hadj
  · intro h u v huv
    rw [mixedCirculantGraph_adj] at huv ⊢
    simpa [neg_sub] using h (v - u) huv

/-- The first row of the Hermitian adjacency matrix of `\mathrm{Circ}(\mathbb{Z}_n, \mathcal{C})`
as a function `ZMod n → ℂ`. -/
noncomputable def circulantCoeff (n : ℕ) (C : Finset (ZMod n)) (l : ZMod n) : ℂ :=
  if l ∈ C then (if -l ∈ C then 1 else Complex.I) else (if -l ∈ C then -Complex.I else 0)

theorem circulantCoeff_def (n : ℕ) (C : Finset (ZMod n)) (l : ZMod n) :
    circulantCoeff n C l =
      if l ∈ C then (if -l ∈ C then 1 else Complex.I) else (if -l ∈ C then -Complex.I else 0) := by
  unfold circulantCoeff; rfl

@[simp]
theorem circulantCoeff_zero {n : ℕ} {C : Finset (ZMod n)} (h0 : (0 : ZMod n) ∉ C) :
    circulantCoeff n C 0 = 0 := by
  simp [circulantCoeff_def, h0]

/-- On `Fin n` (via `(ZMod.finEquiv n).toEquiv.symm`), the Hermitian adjacency matrix of
`\mathrm{Circ}(\mathbb{Z}_n, \mathcal{C})` equals `Matrix.rowCirculant` with first row
`fun l ↦ circulantCoeff n C (l : ZMod n)`. -/
theorem hermitianAdjMatrix_mixedCirculantGraph_reindex {n : ℕ} [NeZero n]
    (C : Finset (ZMod n)) :
    Matrix.reindex (ZMod.finEquiv n).toEquiv.symm (ZMod.finEquiv n).toEquiv.symm
        (hermitianAdjMatrix (mixedCirculantGraph n C)) =
      Matrix.rowCirculant (fun l : Fin n ↦ circulantCoeff n C (l : ZMod n)) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hermitianAdjMatrix_apply,
    Matrix.rowCirculant_apply, circulantCoeff_def]
  simp only [Equiv.symm_symm, mixedCirculantGraph_adj]
  have heq : ∀ k : Fin n, (ZMod.finEquiv n).toEquiv k = ((k : ℕ) : ZMod n) := by
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      intro k
      apply ZMod.val_injective (m + 1)
      rw [ZMod.val_natCast_of_lt k.isLt]
      rfl
  rw [heq i, heq j]
  have hsub : ((j : ℕ) : ZMod n) - ((i : ℕ) : ZMod n) = (((j - i : Fin n) : ℕ) : ZMod n) := by
    rw [Fin.val_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub i.isLt.le,
      ZMod.natCast_self, zero_sub, sub_eq_neg_add]
  have hsub' : ((i : ℕ) : ZMod n) - ((j : ℕ) : ZMod n) = -(((j - i : Fin n) : ℕ) : ZMod n) := by
    rw [← hsub, neg_sub]
  rw [hsub, hsub']

end MixedCirculant

/-! ### 3. Primitive Roots of Unity `primRoot n` -/

section PrimRoot

/-- The canonical complex primitive `n`-th root of unity `w_n = exp(2πi / n)`. -/
noncomputable def primRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

theorem primRoot_def (n : ℕ) :
    primRoot n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by
  unfold primRoot; rfl

@[simp]
theorem primRoot_ne_zero (n : ℕ) : primRoot n ≠ 0 := by
  rw [primRoot_def]; exact Complex.exp_ne_zero _

theorem isPrimitiveRoot_primRoot {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (primRoot n) n := by
  rw [primRoot_def]; exact Complex.isPrimitiveRoot_exp n hn

theorem primRoot_pow_self {n : ℕ} (hn : 0 < n) : primRoot n ^ n = 1 := by
  rw [primRoot_def]; exact Complex.exp_two_pi_I_div_pow_self hn

theorem primRoot_pow_eq_one_iff {n : ℕ} (hn : 0 < n) (r : ℕ) :
    primRoot n ^ r = 1 ↔ n ∣ r := by
  rw [primRoot_def]; exact Complex.exp_two_pi_I_div_pow_eq_one_iff hn r

theorem primRoot_pow_add_mul {n : ℕ} (hn : 0 < n) (a k : ℕ) :
    primRoot n ^ (a + k * n) = primRoot n ^ a := by
  rw [pow_add, pow_mul', primRoot_pow_self hn, one_pow, mul_one]

theorem primRoot_pow_mod {n : ℕ} (hn : 0 < n) (a : ℕ) :
    primRoot n ^ (a % n) = primRoot n ^ a := by
  have h := primRoot_pow_add_mul hn (a % n) (a / n)
  rw [mul_comm, Nat.mod_add_div] at h
  exact h.symm

theorem primRoot_pow_eq_of_modEq {n : ℕ} (hn : 0 < n) {a b : ℕ} (h : a ≡ b [MOD n]) :
    primRoot n ^ a = primRoot n ^ b := by
  rw [← primRoot_pow_mod hn a, ← primRoot_pow_mod hn b, h]

theorem primRoot_zpow_self {n : ℕ} (hn : 0 < n) : primRoot n ^ (n : ℤ) = 1 := by
  simpa using primRoot_pow_self hn

theorem primRoot_zpow_neg (n a : ℕ) :
    primRoot n ^ (-(a : ℤ)) = (primRoot n ^ a)⁻¹ :=
  zpow_neg (primRoot n) a

theorem primRoot_pow_sub_eq_inv {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a ≤ n) :
    primRoot n ^ (n - a) = (primRoot n ^ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, Nat.sub_add_cancel ha, primRoot_pow_self hn]

theorem conj_primRoot (n : ℕ) : starRingEnd ℂ (primRoot n) = (primRoot n)⁻¹ := by
  rw [primRoot_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, neg_div]

theorem conj_primRoot_pow (n a : ℕ) :
    starRingEnd ℂ (primRoot n ^ a) = (primRoot n ^ a)⁻¹ := by
  rw [map_pow, conj_primRoot, inv_pow]

theorem primRoot_pow_mul_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    primRoot n ^ d = primRoot (n / d) := by
  rw [primRoot_def, primRoot_def, ← Complex.exp_nat_mul]
  congr 1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hnd_ne : ((n / d : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos).ne'
  have hmul : (d : ℂ) * ((n / d : ℕ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn_ne, hnd_ne]
  rw [← hmul]

theorem primRoot_pow_div_four {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    primRoot n ^ (n / 4) = Complex.I := by
  have hmul : ((n / 4 : ℕ) : ℂ) * 4 = (n : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel h4
  rw [primRoot_def, ← Complex.exp_nat_mul]
  have harg : ((n / 4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp [hn_ne]
    rw [← hmul]
    ring
  rw [harg, Complex.exp_mul_I]
  simp

theorem primRoot_pow_three_div_four {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    primRoot n ^ (3 * (n / 4)) = -Complex.I := by
  rw [mul_comm, pow_mul, primRoot_pow_div_four hn h4]
  ring_nf
  simp

theorem primRoot_pow_div_two {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) :
    primRoot n ^ (n / 2) = -1 := by
  have hmul : ((n / 2 : ℕ) : ℂ) * 2 = (n : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel h2
  rw [primRoot_def, ← Complex.exp_nat_mul]
  have harg : ((n / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
      (Real.pi : ℂ) * Complex.I := by
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn_ne]
    rw [← hmul]
  rw [harg, Complex.exp_pi_mul_I]

end PrimRoot

/-! ### 4. Divisor Sets `M_n(d)`, `G_n(d)` and Mod-4 Residue Sets `M_n^r(d)`, `G_n^r(d)` -/

section DivisorSets

/-- The set `M_n(d) = {k ∈ {1, ..., n-1} : d ∣ k}` of positive multiples of `d` less than `n`. -/
def mSet (n d : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter (fun k ↦ d ∣ k)

theorem mSet_def (n d : ℕ) : mSet n d = (Finset.Ioo 0 n).filter (fun k ↦ d ∣ k) := by
  unfold mSet; rfl

@[simp, grind =]
theorem mem_mSet {n d k : ℕ} : k ∈ mSet n d ↔ 0 < k ∧ k < n ∧ d ∣ k := by
  simp [mSet_def, Finset.mem_Ioo, and_assoc]

@[simp]
theorem mSet_self (n : ℕ) : mSet n n = ∅ := by
  ext k
  simp only [mem_mSet, Finset.notMem_empty, iff_false, not_and]
  intro hk hlt hdvd
  exact absurd (Nat.le_of_dvd hk hdvd) (not_le_of_gt hlt)

/-- The set `G_n(d) = {k ∈ {1, ..., n-1} : gcd(k, n) = d}`. -/
def gSet (n d : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter (fun k ↦ Nat.gcd k n = d)

theorem gSet_def (n d : ℕ) : gSet n d = (Finset.Ioo 0 n).filter (fun k ↦ Nat.gcd k n = d) := by
  unfold gSet; rfl

@[simp, grind =]
theorem mem_gSet {n d k : ℕ} : k ∈ gSet n d ↔ 0 < k ∧ k < n ∧ Nat.gcd k n = d := by
  simp [gSet_def, Finset.mem_Ioo, and_assoc]

@[simp]
theorem gSet_self (n : ℕ) : gSet n n = ∅ := by
  ext k
  simp only [mem_gSet, Finset.notMem_empty, iff_false, not_and]
  intro hk hlt hgcd
  have hdvd : n ∣ k := hgcd ▸ Nat.gcd_dvd_left k n
  exact absurd (Nat.le_of_dvd hk hdvd) (not_le_of_gt hlt)

theorem gSet_subset_mSet (n d : ℕ) : gSet n d ⊆ mSet n d := by
  intro k hk
  rw [mem_gSet] at hk
  rw [mem_mSet]
  exact ⟨hk.1, hk.2.1, hk.2.2 ▸ Nat.gcd_dvd_left k n⟩

theorem disjoint_gSet {n d₁ d₂ : ℕ} (h : d₁ ≠ d₂) : Disjoint (gSet n d₁) (gSet n d₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  exact h ((mem_gSet.mp hk₁).2.2.symm.trans (mem_gSet.mp hk₂).2.2)

theorem gSet_eq_image_mul {n d : ℕ} (hd : d ∣ n) (hd0 : 0 < d) :
    gSet n d = (gSet (n / d) 1).image (d * ·) := by
  ext k
  simp only [mem_gSet, Finset.mem_image]
  constructor
  · rintro ⟨hk0, hkn, hgcd⟩
    have hdk : d ∣ k := hgcd ▸ Nat.gcd_dvd_left k n
    obtain ⟨m, rfl⟩ := hdk
    refine ⟨m, ⟨?_, ?_, ?_⟩, rfl⟩
    · exact Nat.pos_of_mul_pos_left hk0
    · exact (Nat.lt_div_iff_mul_lt' hd m).mpr hkn
    · have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
      rw [hnd, Nat.gcd_mul_left] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hd0 (by simpa using hgcd)
  · rintro ⟨m, ⟨hm0, hmnd, hgcd⟩, rfl⟩
    have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
    refine ⟨Nat.mul_pos hd0 hm0, ?_, ?_⟩
    · calc d * m < d * (n / d) := Nat.mul_lt_mul_of_pos_left hmnd hd0
        _ = n := hnd.symm
    · conv_lhs => rw [hnd]
      rw [Nat.gcd_mul_left, hgcd, mul_one]

theorem gSet_one_eq_Icc_filter {n : ℕ} (hn : 2 ≤ n) :
    gSet n 1 = (Finset.Icc 1 n).filter (·.Coprime n) := by
  ext k
  simp only [mem_gSet, Finset.mem_filter, Finset.mem_Icc, Nat.Coprime]
  constructor
  · rintro ⟨hk0, hkn, hgcd⟩
    exact ⟨⟨hk0, hkn.le⟩, hgcd⟩
  · rintro ⟨⟨hk1, hkn⟩, hgcd⟩
    refine ⟨hk1, lt_of_le_of_ne hkn ?_, hgcd⟩
    rintro rfl
    rw [Nat.gcd_self] at hgcd
    omega

theorem card_gSet_one {n : ℕ} (hn : 2 ≤ n) : (gSet n 1).card = n.totient := by
  rw [gSet_one_eq_Icc_filter hn]
  have h1 : (Finset.Icc 1 n).filter (·.Coprime n) = (Finset.range n).filter (n.Coprime ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
    constructor
    · rintro ⟨⟨_, hkn⟩, hcop⟩
      refine ⟨lt_of_le_of_ne hkn ?_, hcop⟩
      intro hk_eq
      rw [hk_eq] at hcop
      have h1 : n = 1 := by simpa [Nat.Coprime] using hcop
      omega
    · rintro ⟨hkn, hcop⟩
      refine ⟨⟨Nat.pos_of_ne_zero ?_, hkn.le⟩, hcop⟩
      intro hk0
      rw [hk0] at hcop
      have h1 : n = 1 := by simpa [Nat.Coprime] using hcop
      omega
  rw [h1, Nat.totient_eq_card_coprime]

theorem card_gSet {n d : ℕ} (hd : d ∣ n) (hd_lt : d < n) :
    (gSet n d).card = (n / d).totient := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hnd : 2 ≤ n / d := by
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    rcases Nat.lt_trichotomy (n / d) 2 with hlt | heq | hgt
    · have hle : n / d ≤ 1 := Nat.lt_succ_iff.mp hlt
      have hle' : d * (n / d) ≤ d * 1 := Nat.mul_le_mul_left d hle
      omega
    · omega
    · omega
  rw [gSet_eq_image_mul hd hd0, Finset.card_image_of_injective _ (mul_right_injective₀ hd0.ne'),
    card_gSet_one hnd]

/-- The image of `G_n(d)` in `ZMod n` via `Nat.cast`. -/
def gSetZMod (n d : ℕ) : Finset (ZMod n) :=
  (gSet n d).image Nat.cast

theorem gSetZMod_def (n d : ℕ) : gSetZMod n d = (gSet n d).image Nat.cast := by
  unfold gSetZMod; rfl

@[simp, grind =]
theorem mem_gSetZMod {n d : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ gSetZMod n d ↔ x.val ∈ gSet n d := by
  simp only [gSetZMod_def, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkn : k < n := (mem_gSet.mp hk).2.1
    rwa [ZMod.val_natCast_of_lt hkn]
  · intro hx
    exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩

@[simp]
theorem gSetZMod_self (n : ℕ) : gSetZMod n n = ∅ := by
  simp [gSetZMod_def]

theorem zero_notMem_gSetZMod {n d : ℕ} [NeZero n] : (0 : ZMod n) ∉ gSetZMod n d := by
  simp [mem_gSetZMod, mem_gSet]

theorem disjoint_gSetZMod {n d₁ d₂ : ℕ} [NeZero n] (h : d₁ ≠ d₂) :
    Disjoint (gSetZMod n d₁) (gSetZMod n d₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact Finset.disjoint_left.mp (disjoint_gSet h) (mem_gSetZMod.mp hx₁) (mem_gSetZMod.mp hx₂)

theorem isSymmZMod_gSetZMod {n d : ℕ} [NeZero n] : IsSymmZMod (gSetZMod n d) := by
  intro x hx
  rw [mem_gSetZMod, mem_gSet] at hx ⊢
  have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; simp at hx
  rw [zmod_val_neg_of_ne_zero hx0]
  refine ⟨Nat.sub_pos_of_lt hx.2.1, Nat.sub_lt (NeZero.pos n) hx.1, ?_⟩
  rw [gcd_sub_self_left hx.2.1.le, hx.2.2]

/-- The set `D_g` of odd positive divisors of `g`. -/
def oddDivisors (g : ℕ) : Finset ℕ :=
  g.divisors.filter Odd

theorem oddDivisors_def (g : ℕ) : oddDivisors g = g.divisors.filter Odd := by
  unfold oddDivisors; rfl

@[simp, grind =]
theorem mem_oddDivisors {g h : ℕ} : h ∈ oddDivisors g ↔ h ∣ g ∧ g ≠ 0 ∧ Odd h := by
  simp [oddDivisors_def, Nat.mem_divisors, and_assoc]

/-- The set `D_g^r` of positive divisors of `g` congruent to `r` modulo `4`. -/
def oddDivisorsMod (g r : ℕ) : Finset ℕ :=
  g.divisors.filter (fun h ↦ h % 4 = r)

theorem oddDivisorsMod_def (g r : ℕ) :
    oddDivisorsMod g r = g.divisors.filter (fun h ↦ h % 4 = r) := by
  unfold oddDivisorsMod; rfl

@[simp, grind =]
theorem mem_oddDivisorsMod {g r h : ℕ} : h ∈ oddDivisorsMod g r ↔ h ∣ g ∧ g ≠ 0 ∧ h % 4 = r := by
  simp [oddDivisorsMod_def, Nat.mem_divisors, and_assoc]

theorem disjoint_oddDivisorsMod_one_three (g : ℕ) :
    Disjoint (oddDivisorsMod g 1) (oddDivisorsMod g 3) := by
  rw [Finset.disjoint_left]
  intro h h1 h3
  have hm1 := (mem_oddDivisorsMod.mp h1).2.2
  have hm3 := (mem_oddDivisorsMod.mp h3).2.2
  omega

theorem oddDivisors_eq_union (g : ℕ) :
    oddDivisors g = oddDivisorsMod g 1 ∪ oddDivisorsMod g 3 := by
  ext h
  simp only [mem_oddDivisors, Finset.mem_union, mem_oddDivisorsMod, Nat.odd_iff]
  omega

/-- The set `M_n^r(d) = {d * k : 0 ≤ d * k < n, k ≡ r (mod 4)}` for `r ∈ {0, 1, 2, 3}`. -/
def mSetMod (n d r : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun m ↦ d ∣ m ∧ (m / d) % 4 = r)

theorem mSetMod_def (n d r : ℕ) :
    mSetMod n d r = (Finset.range n).filter (fun m ↦ d ∣ m ∧ (m / d) % 4 = r) := by
  unfold mSetMod; rfl

@[simp, grind =]
theorem mem_mSetMod {n d r m : ℕ} :
    m ∈ mSetMod n d r ↔ m < n ∧ d ∣ m ∧ (m / d) % 4 = r := by
  simp [mSetMod_def]

/-- The set `G_n^r(d) = {d * k : 1 ≤ d * k < n, gcd(d * k, n) = d, k ≡ r (mod 4)}` for
`r ∈ {1, 3}`. -/
def gSetMod (n d r : ℕ) : Finset ℕ :=
  (gSet n d).filter (fun m ↦ (m / d) % 4 = r)

theorem gSetMod_def (n d r : ℕ) :
    gSetMod n d r = (gSet n d).filter (fun m ↦ (m / d) % 4 = r) := by
  unfold gSetMod; rfl

@[simp, grind =]
theorem mem_gSetMod {n d r m : ℕ} :
    m ∈ gSetMod n d r ↔ 0 < m ∧ m < n ∧ Nat.gcd m n = d ∧ (m / d) % 4 = r := by
  simp [gSetMod_def, mem_gSet, and_assoc]

theorem gSetMod_subset_gSet (n d r : ℕ) : gSetMod n d r ⊆ gSet n d := by
  rw [gSetMod_def]; exact Finset.filter_subset _ _

theorem gSetMod_eq_image_mul {n d r : ℕ} (hd : d ∣ n) (hd0 : 0 < d) :
    gSetMod n d r = (gSetMod (n / d) 1 r).image (d * ·) := by
  ext m
  simp only [mem_gSetMod, Finset.mem_image, Nat.div_one]
  constructor
  · rintro ⟨hm0, hmn, hgcd, hmod⟩
    have hdm : d ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
    obtain ⟨k, rfl⟩ := hdm
    have hdiv : d * k / d = k := Nat.mul_div_cancel_left k hd0
    refine ⟨k, ⟨Nat.pos_of_mul_pos_left hm0, ?_, ?_, hdiv ▸ hmod⟩, rfl⟩
    · exact (Nat.lt_div_iff_mul_lt' hd k).mpr hmn
    · have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
      rw [hnd, Nat.gcd_mul_left] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hd0 (by simpa using hgcd)
  · rintro ⟨k, ⟨hk0, hknd, hgcd, hmod⟩, rfl⟩
    have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
    refine ⟨Nat.mul_pos hd0 hk0, ?_, ?_, by rwa [Nat.mul_div_cancel_left k hd0]⟩
    · calc d * k < d * (n / d) := Nat.mul_lt_mul_of_pos_left hknd hd0
        _ = n := hnd.symm
    · conv_lhs => rw [hnd]
      rw [Nat.gcd_mul_left, hgcd, mul_one]

private lemma sub_mem_gSetMod_of_mem {n d r r' m : ℕ} (h4 : 4 * d ∣ n) (hn : 0 < n)
    (hr : r + r' = 4) (hr0 : 0 < r) (hm : m ∈ gSetMod n d r) :
    n - m ∈ gSetMod n d r' := by
  rw [mem_gSetMod] at hm ⊢
  rcases hm with ⟨hm0, hmn, hgcd, hmod⟩
  obtain ⟨g, hg⟩ := h4
  have hd0 : 0 < d := by
    by_contra h; push Not at h; have : d = 0 := by omega
    subst this; simp at hg; omega
  have hdm : d ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
  obtain ⟨k, rfl⟩ := hdm
  rw [Nat.mul_div_cancel_left k hd0] at hmod
  refine ⟨Nat.sub_pos_of_lt hmn, Nat.sub_lt hn hm0, (gcd_sub_self_left hmn.le).trans hgcd, ?_⟩
  have hk_lt : k < 4 * g := by
    have : d * k < d * (4 * g) := by
      calc d * k < n := hmn
        _ = 4 * d * g := hg
        _ = d * (4 * g) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hsub_eq : n - d * k = d * (4 * g - k) := by
    rw [hg, Nat.mul_sub_left_distrib]; ring_nf
  rw [hsub_eq, Nat.mul_div_cancel_left _ hd0]
  omega

theorem card_gSetMod_one_eq_three {n d : ℕ} (h4 : 4 * d ∣ n) (hn : 0 < n) :
    (gSetMod n d 1).card = (gSetMod n d 3).card := by
  refine Finset.card_bij (fun m _ ↦ n - m) ?_ ?_ ?_
  · intro m hm
    exact sub_mem_gSetMod_of_mem h4 hn (by decide) (by decide) hm
  · intro a ha b hb hab
    have han := (mem_gSetMod.mp ha).2.1
    have hbn := (mem_gSetMod.mp hb).2.1
    omega
  · intro y hy
    have hyn := (mem_gSetMod.mp hy).2.1
    exact ⟨n - y, sub_mem_gSetMod_of_mem h4 hn (by decide) (by decide) hy,
      Nat.sub_sub_self hyn.le⟩

theorem card_gSetMod_one {n d : ℕ} (h4 : 4 * d ∣ n) (hn : 0 < n) :
    (gSetMod n d 1).card = (n / d).totient / 2 := by
  have hdn : d ∣ n := dvd_trans (dvd_mul_left d 4) h4
  have hdltn : d < n := by
    obtain ⟨g, hg⟩ := h4
    have hg0 : 0 < g := by
      by_contra h; push Not at h; have : g = 0 := by omega
      subst this; simp at hg; omega
    have hd0 : 0 < d := by
      by_contra h; push Not at h; have : d = 0 := by omega
      subst this; simp at hg; omega
    have h4d : 4 * d ≤ 4 * d * g := Nat.le_mul_of_pos_right (4 * d) hg0
    omega
  have hdisj : Disjoint (gSetMod n d 1) (gSetMod n d 3) := by
    rw [Finset.disjoint_left]
    intro m h1 h3
    have hm1 := (mem_gSetMod.mp h1).2.2.2
    have hm3 := (mem_gSetMod.mp h3).2.2.2
    omega
  have hunion : gSet n d = gSetMod n d 1 ∪ gSetMod n d 3 := by
    ext m
    simp only [Finset.mem_union, mem_gSetMod, mem_gSet]
    constructor
    · rintro ⟨hm0, hmn, hgcd⟩
      have hdm : d ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
      obtain ⟨k, rfl⟩ := hdm
      have hd0 : 0 < d := Nat.pos_of_mul_pos_right hm0
      have hdiv : d * k / d = k := Nat.mul_div_cancel_left k hd0
      have hk_odd : k % 2 = 1 := by
        by_contra hev
        have h2k : 2 ∣ k := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        have h2d_m : 2 * d ∣ d * k := by
          obtain ⟨j, rfl⟩ := h2k
          exact ⟨j, by ring⟩
        have h2d_n : 2 * d ∣ n := dvd_trans ⟨2, by ring⟩ h4
        have h2d_gcd : 2 * d ∣ Nat.gcd (d * k) n := Nat.dvd_gcd h2d_m h2d_n
        rw [hgcd] at h2d_gcd
        have := Nat.le_of_dvd hd0 h2d_gcd
        omega
      rw [hdiv]
      omega
    · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
  have hcard : (gSet n d).card = (gSetMod n d 1).card + (gSetMod n d 3).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rw [card_gSet hdn hdltn, ← card_gSetMod_one_eq_three h4 hn] at hcard
  omega

theorem card_gSetMod_three {n d : ℕ} (h4 : 4 * d ∣ n) (hn : 0 < n) :
    (gSetMod n d 3).card = (n / d).totient / 2 := by
  rw [← card_gSetMod_one_eq_three h4 hn, card_gSetMod_one h4 hn]

/-- The image of `G_n^r(d)` in `ZMod n` via `Nat.cast`. -/
def gSetModZMod (n d r : ℕ) : Finset (ZMod n) :=
  (gSetMod n d r).image Nat.cast

theorem gSetModZMod_def (n d r : ℕ) :
    gSetModZMod n d r = (gSetMod n d r).image Nat.cast := by
  unfold gSetModZMod; rfl

@[simp, grind =]
theorem mem_gSetModZMod {n d r : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ gSetModZMod n d r ↔ x.val ∈ gSetMod n d r := by
  simp only [gSetModZMod_def, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkn : k < n := (mem_gSetMod.mp hk).2.1
    rwa [ZMod.val_natCast_of_lt hkn]
  · intro hx
    exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩

theorem zero_notMem_gSetModZMod {n d r : ℕ} [NeZero n] : (0 : ZMod n) ∉ gSetModZMod n d r := by
  simp [mem_gSetModZMod, mem_gSetMod]

theorem gSetModZMod_subset_gSetZMod {n d r : ℕ} [NeZero n] :
    gSetModZMod n d r ⊆ gSetZMod n d := by
  intro x hx
  exact mem_gSetZMod.mpr (gSetMod_subset_gSet n d r (mem_gSetModZMod.mp hx))

theorem neg_mem_gSetModZMod_one_iff {n d : ℕ} [NeZero n] (h4 : 4 * d ∣ n) {x : ZMod n} :
    -x ∈ gSetModZMod n d 1 ↔ x ∈ gSetModZMod n d 3 := by
  have hn : 0 < n := NeZero.pos n
  have hstep : ∀ (r r' : ℕ) (y : ZMod n), r + r' = 4 → 0 < r →
      y ∈ gSetModZMod n d r → -y ∈ gSetModZMod n d r' := by
    intro r r' y hr hr0 hy
    rw [mem_gSetModZMod] at hy ⊢
    have hyne : y ≠ 0 := fun h0 ↦ by subst h0; simp at hy
    rw [zmod_val_neg_of_ne_zero hyne]
    exact sub_mem_gSetMod_of_mem h4 hn hr hr0 hy
  constructor
  · intro h; simpa using hstep 1 3 (-x) (by decide) (by decide) h
  · intro h; exact hstep 3 1 x (by decide) (by decide) h

theorem neg_mem_gSetModZMod_three_iff {n d : ℕ} [NeZero n] (h4 : 4 * d ∣ n) {x : ZMod n} :
    -x ∈ gSetModZMod n d 3 ↔ x ∈ gSetModZMod n d 1 := by
  simpa using (neg_mem_gSetModZMod_one_iff h4 (x := -x)).symm

theorem isSkewSymmZMod_gSetModZMod_one {n d : ℕ} [NeZero n] (h4 : 4 * d ∣ n) :
    IsSkewSymmZMod (gSetModZMod n d 1) := by
  intro x hx hneg
  have hx3 : x ∈ gSetModZMod n d 3 := (neg_mem_gSetModZMod_one_iff h4).mp hneg
  have hm1 := (mem_gSetMod.mp (mem_gSetModZMod.mp hx)).2.2.2
  have hm3 := (mem_gSetMod.mp (mem_gSetModZMod.mp hx3)).2.2.2
  omega

theorem isSkewSymmZMod_gSetModZMod_three {n d : ℕ} [NeZero n] (h4 : 4 * d ∣ n) :
    IsSkewSymmZMod (gSetModZMod n d 3) := by
  intro x hx hneg
  have hx1 : x ∈ gSetModZMod n d 1 := (neg_mem_gSetModZMod_three_iff h4).mp hneg
  have hm1 := (mem_gSetMod.mp (mem_gSetModZMod.mp hx1)).2.2.2
  have hm3 := (mem_gSetMod.mp (mem_gSetModZMod.mp hx)).2.2.2
  omega

end DivisorSets

/-! ### 5. Ramanujan-Type Sine Sums `s_n^{\mathcal{C}}(q)` and `s_n(q)` -/

section SineSums

/-- The generalized Ramanujan-type sine sum
`s_n^{\mathcal{C}}(q) = ∑_{a ∈ C} 2 sin(2π a q / n)` for a subset `C ⊆ ZMod n`. -/
noncomputable def sineSum (n : ℕ) (C : Finset (ZMod n)) (q : ℕ) : ℝ :=
  ∑ a ∈ C, 2 * Real.sin (2 * Real.pi * (a.val : ℝ) * (q : ℝ) / (n : ℝ))

theorem sineSum_def (n : ℕ) (C : Finset (ZMod n)) (q : ℕ) :
    sineSum n C q = ∑ a ∈ C, 2 * Real.sin (2 * Real.pi * (a.val : ℝ) * (q : ℝ) / (n : ℝ)) := by
  unfold sineSum; rfl

/-- The canonical Ramanujan-type sine sum `s_n(q) = ∑_{a ∈ G_n^1(1)} 2 sin(2π a q / n)`. -/
noncomputable def orientRamanujanSum (n q : ℕ) : ℝ :=
  ∑ a ∈ gSetMod n 1 1, 2 * Real.sin (2 * Real.pi * (a : ℝ) * (q : ℝ) / (n : ℝ))

theorem orientRamanujanSum_def (n q : ℕ) :
    orientRamanujanSum n q =
      ∑ a ∈ gSetMod n 1 1, 2 * Real.sin (2 * Real.pi * (a : ℝ) * (q : ℝ) / (n : ℝ)) := by
  unfold orientRamanujanSum; rfl

theorem orientRamanujanSum_eq_sineSum (n q : ℕ) :
    orientRamanujanSum n q = sineSum n (gSetModZMod n 1 1) q := by
  rw [orientRamanujanSum_def, sineSum_def, gSetModZMod_def, Finset.sum_image]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have han : a < n := (mem_gSetMod.mp ha).2.1
    rw [ZMod.val_natCast_of_lt han]
  · intro a ha b hb hab
    have han : a < n := (mem_gSetMod.mp ha).2.1
    have hbn : b < n := (mem_gSetMod.mp hb).2.1
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt han, ZMod.val_natCast_of_lt hbn] at hval

theorem two_mul_sin_eq_primRoot_div_I (n a q : ℕ) :
    ((2 * Real.sin (2 * Real.pi * (a : ℝ) * (q : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      (primRoot n ^ (a * q) - (primRoot n ^ (a * q))⁻¹) / Complex.I := by
  have hθ : (primRoot n ^ (a * q)) =
      Complex.exp (((2 * Real.pi * (a : ℝ) * (q : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [primRoot_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← Complex.exp_neg, Complex.exp_mul_I, show -(((2 * Real.pi * (a : ℝ) * (q : ℝ) /
      (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi * (a : ℝ) * (q : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sin]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

theorem ofReal_sineSum_eq_sum_primRoot (n : ℕ) (C : Finset (ZMod n)) (q : ℕ) :
    (sineSum n C q : ℂ) =
      ∑ a ∈ C, (primRoot n ^ (a.val * q) - (primRoot n ^ (a.val * q))⁻¹) / Complex.I := by
  rw [sineSum_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ two_mul_sin_eq_primRoot_div_I n a.val q

theorem ofReal_orientRamanujanSum_eq_sum_primRoot (n q : ℕ) :
    (orientRamanujanSum n q : ℂ) =
      ∑ a ∈ gSetMod n 1 1, (primRoot n ^ (a * q) - (primRoot n ^ (a * q))⁻¹) / Complex.I := by
  rw [orientRamanujanSum_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ two_mul_sin_eq_primRoot_div_I n a q

end SineSums

end Papers.arxiv_2106_01261
