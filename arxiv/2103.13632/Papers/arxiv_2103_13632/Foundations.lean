module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Switching Equivalence of Hermitian Gain Matrices

This module formalizes the foundational theory of complex unit gain matrices in
$\mathcal{H}_n(\Gamma)$, walk gains, diagonal switching equivalence, cospectrality,
maximal forests, fundamental cycles, and the characterizations of switching equivalence
from Sections 1 and 2 of Monu Kadyan and Bikash Bhattacharjya, *Switching equivalence of
Hermitian adjacency matrices of mixed graphs* (`arXiv:2103.13632`).

## Main declarations

- `Papers.arxiv_2103_13632.InHermitianGainSet`: membership of a complex matrix in
  $\mathcal{H}_n(\Gamma)$ for a subgroup `Γ : Subgroup Circle`.
- `Papers.arxiv_2103_13632.matrixGraph`: the underlying simple graph $G_A$ of a matrix `A`.
- `Papers.arxiv_2103_13632.walkGain`, `Papers.arxiv_2103_13632.realGain`,
  `Papers.arxiv_2103_13632.IsBalanced`: walk gains, real gains, and balanced gain matrices.
- `Papers.arxiv_2103_13632.switchMatrix`, `Papers.arxiv_2103_13632.switchApply`,
  `Papers.arxiv_2103_13632.IsSwitchingEquiv`: diagonal switching matrices and equivalence.
- `Papers.arxiv_2103_13632.spectrumMultiset`, `Papers.arxiv_2103_13632.IsCospectral`:
  eigenvalue multiset and cospectrality via characteristic polynomials.
- `Papers.arxiv_2103_13632.IsMaximalForest`, `Papers.arxiv_2103_13632.uniqueForestPath`,
  `Papers.arxiv_2103_13632.fundamentalCycleOfForest`: maximal forests and fundamental cycles.
- `Papers.arxiv_2103_13632.exists_switching_eq_one_on_forest`,
  `Papers.arxiv_2103_13632.switching_eq_one_on_forest_unique`: forest normalization and
  componentwise uniqueness up to a scalar multiple.
- `Papers.arxiv_2103_13632.isSwitchingEquiv_iff_forall_fundamentalCycle`,
  `Papers.arxiv_2103_13632.forall_fundamentalCycle_walkGain_eq_iff_forall_cycle`,
  `Papers.arxiv_2103_13632.isSwitchingEquiv_of_eq_on_non_bridges`,
  `Papers.arxiv_2103_13632.isSwitchingEquiv_of_isAcyclic`: fundamental-cycle
  characterizations and bridge/forest corollaries.
- `Papers.arxiv_2103_13632.IsChordlessCycle`,
  `Papers.arxiv_2103_13632.isSwitchingEquiv_iff_forall_chordlessCycle`: chordless-cycle
  characterization of switching equivalence.
- `Papers.arxiv_2103_13632.isSwitchingEquiv_neg_iff_isBipartite`,
  `Papers.arxiv_2103_13632.not_isSwitchingEquiv_neg_of_bot`,
  `Papers.arxiv_2103_13632.spectrumMultiset_symm_of_isBipartite`,
  `Papers.arxiv_2103_13632.c3MixedMatrix`: bipartite switching equivalence with `-A`,
  sharpness when `-1 ∉ Γ`, spectral symmetry about zero, and the mixed triangle example.

## Source correspondence

- Lemma 2.1 (`main.tex:138`): `exists_switching_eq_one_on_forest`,
  `exists_switchingEquiv_eq_one_on_forest`, `switching_eq_one_on_forest_unique`.
- Theorem 2.2 (`main.tex:168`): `isSwitchingEquiv_iff_forall_fundamentalCycle`.
- Corollary 2.3 (`main.tex:182`):
  `forall_fundamentalCycle_walkGain_eq_iff_forall_cycle`.
- Corollaries 2.4 and 2.5 (`main.tex:191`, `main.tex:194`):
  `isSwitchingEquiv_of_eq_on_non_bridges`, `isSwitchingEquiv_of_isAcyclic`.
- Theorem 2.6 (`main.tex:197`): `isSwitchingEquiv_iff_forall_chordlessCycle`.
- Theorem 2.7 (`main.tex:205`): `isSwitchingEquiv_neg_iff_isBipartite` (with
  explicit hypothesis `-1 ∈ Γ`) and counterexample `not_isSwitchingEquiv_neg_of_bot`.
- Corollary 2.8 (`main.tex:210`): `spectrumMultiset_symm_of_isBipartite`.
- Figure 1 (`main.tex:215`): `c3MixedMatrix` and its spectral symmetry lemmas.

## Formalization notes

In `main.tex:205` (`arXiv:2103.13632`, Theorem 2.7, characterization of switching equivalence
between `A` and
`-A`), the
hypothesis `(-1 : Circle) ∈ Γ` is needed so that `-A` belongs to $\mathcal{H}_n(\Gamma)$ and
a bipartite switching function taking values in `{1, -1}` lies in `Γ`. When `Γ = ⊥`, the
adjacency matrix of `K_2` is bipartite and belongs to $\mathcal{H}_2(\{1\})$, yet is not
switching equivalent to `-A` over `⊥` (`not_isSwitchingEquiv_neg_of_bot`).
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph

open Complex Matrix Polynomial

section HermitianGainSet

variable {V : Type*}

/-- A complex matrix `A` belongs to the Hermitian gain set $\mathcal{H}_V(\Gamma)$ if it is
Hermitian, has zero diagonal, and every entry is either `0` or lies in the complex unit
subgroup `Γ : Subgroup Circle`. -/
def InHermitianGainSet (Γ : Subgroup Circle) (A : Matrix V V ℂ) : Prop :=
  A.IsHermitian ∧ (∀ v, A v v = 0) ∧ ∀ u v, A u v = 0 ∨ ∃ g : Γ, (g : ℂ) = A u v

theorem inHermitianGainSet_def {Γ : Subgroup Circle} {A : Matrix V V ℂ} :
    InHermitianGainSet Γ A ↔
      A.IsHermitian ∧ (∀ v, A v v = 0) ∧ ∀ u v, A u v = 0 ∨ ∃ g : Γ, (g : ℂ) = A u v :=
  Iff.rfl

@[simp, grind =]
theorem inHermitianGainSet_iff {Γ : Subgroup Circle} {A : Matrix V V ℂ} :
    InHermitianGainSet Γ A ↔
      A.IsHermitian ∧ (∀ v, A v v = 0) ∧ ∀ u v, A u v = 0 ∨ ∃ g : Γ, (g : ℂ) = A u v :=
  Iff.rfl

namespace InHermitianGainSet

variable {Γ : Subgroup Circle} {A : Matrix V V ℂ}

theorem isHermitian (hA : InHermitianGainSet Γ A) : A.IsHermitian := hA.1

theorem diag_eq_zero (hA : InHermitianGainSet Γ A) (v : V) : A v v = 0 := hA.2.1 v

theorem entry_eq_zero_or_mem (hA : InHermitianGainSet Γ A) (u v : V) :
    A u v = 0 ∨ ∃ g : Γ, (g : ℂ) = A u v := hA.2.2 u v

private lemma circle_star_mul_self (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  have hinv : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj z).symm
  rw [hinv, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private lemma circle_mul_star_self (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [mul_comm, circle_star_mul_self]

/-- Any nonzero entry of a matrix in $\mathcal{H}_V(\Gamma)$ belongs to `Γ`. -/
theorem exists_mem_of_ne_zero (hA : InHermitianGainSet Γ A) {u v : V} (h : A u v ≠ 0) :
    ∃ g : Γ, (g : ℂ) = A u v :=
  (hA.entry_eq_zero_or_mem u v).resolve_left h

/-- Every nonzero entry of a matrix in $\mathcal{H}_V(\Gamma)$ has unit modulus. -/
theorem norm_eq_one_of_ne_zero (hA : InHermitianGainSet Γ A) {u v : V} (h : A u v ≠ 0) :
    ‖A u v‖ = 1 := by
  obtain ⟨g, hg⟩ := hA.exists_mem_of_ne_zero h
  exact hg ▸ g.1.norm_coe

/-- Conjugating an entry of a matrix in $\mathcal{H}_V(\Gamma)$ swaps its indices. -/
theorem conj_eq_swap (hA : InHermitianGainSet Γ A) (u v : V) :
    star (A u v) = A v u :=
  hA.isHermitian.apply v u

/-- Opposite off-diagonal nonzero entries of a matrix in $\mathcal{H}_V(\Gamma)$ are mutual
inverses. -/
theorem mul_swap_eq_one_of_ne_zero (hA : InHermitianGainSet Γ A) {u v : V} (h : A u v ≠ 0) :
    A u v * A v u = 1 := by
  obtain ⟨g, hg⟩ := hA.exists_mem_of_ne_zero h
  rw [← hA.conj_eq_swap u v, ← hg]
  exact circle_mul_star_self g.1

/-- Nonvanishing of entries in $\mathcal{H}_V(\Gamma)$ is symmetric in the two indices. -/
theorem ne_zero_iff_swap (hA : InHermitianGainSet Γ A) (u v : V) :
    A u v ≠ 0 ↔ A v u ≠ 0 := by
  constructor <;> intro h h0 <;> apply h
  · simpa [h0] using (hA.conj_eq_swap v u).symm
  · simpa [h0] using (hA.conj_eq_swap u v).symm

/-- If `-1 ∈ Γ` and `A` lies in $\mathcal{H}_V(\Gamma)$, then `-A` also lies in
$\mathcal{H}_V(\Gamma)$. -/
theorem neg_of_neg_one_mem (hA : InHermitianGainSet Γ A) (hneg : (-1 : Circle) ∈ Γ) :
    InHermitianGainSet Γ (-A) := by
  refine ⟨hA.isHermitian.neg, fun v ↦ by simp [hA.diag_eq_zero v], fun u v ↦ ?_⟩
  rcases hA.entry_eq_zero_or_mem u v with h0 | ⟨g, hg⟩
  · left; simp [h0]
  · right
    refine ⟨⟨-g.1, ?_⟩, ?_⟩
    · have : -g.1 = (-1 : Circle) * g.1 := by simp
      rw [this]
      exact Γ.mul_mem hneg g.2
    · simp [hg]

/-- Monotonicity of $\mathcal{H}_V(\Gamma)$ with respect to subgroup inclusion. -/
theorem mono {Γ' : Subgroup Circle} (hΓ : Γ ≤ Γ') (hA : InHermitianGainSet Γ A) :
    InHermitianGainSet Γ' A := by
  refine ⟨hA.isHermitian, hA.diag_eq_zero, fun u v ↦ ?_⟩
  rcases hA.entry_eq_zero_or_mem u v with h0 | ⟨g, hg⟩
  · exact Or.inl h0
  · exact Or.inr ⟨⟨g.1, hΓ g.2⟩, hg⟩

end InHermitianGainSet

/-- The underlying simple graph $G_A$ associated to a complex matrix `A`, where distinct
vertices `u` and `v` are adjacent when `A u v ≠ 0` or `A v u ≠ 0`. -/
def matrixGraph (A : Matrix V V ℂ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (A u v ≠ 0 ∨ A v u ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem matrixGraph_def {A : Matrix V V ℂ} {u v : V} :
    (matrixGraph A).Adj u v ↔ u ≠ v ∧ (A u v ≠ 0 ∨ A v u ≠ 0) :=
  Iff.rfl

@[simp, grind =]
theorem matrixGraph_adj {A : Matrix V V ℂ} {u v : V} :
    (matrixGraph A).Adj u v ↔ u ≠ v ∧ (A u v ≠ 0 ∨ A v u ≠ 0) :=
  Iff.rfl

/-- Negating a matrix preserves its underlying simple graph. -/
theorem matrixGraph_neg (A : Matrix V V ℂ) : matrixGraph (-A) = matrixGraph A := by
  ext u v
  simp [matrixGraph_adj]

/-- For a matrix `A` in $\mathcal{H}_V(\Gamma)$, adjacency in `matrixGraph A` is equivalent to
`A u v ≠ 0`. -/
theorem InHermitianGainSet.matrixGraph_adj_iff {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) {u v : V} :
    (matrixGraph A).Adj u v ↔ A u v ≠ 0 := by
  rw [matrixGraph_adj, hA.ne_zero_iff_swap u v, or_self]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  exact h (hA.diag_eq_zero u)

end HermitianGainSet

section WalkGain

variable {V : Type*} {G : SimpleGraph V}

/-- The gain $\zeta_A(w)$ of a walk `w` in `G` with respect to a complex matrix `A`, defined as
the product of matrix entries along the directed edges of `w`. -/
@[expose] def walkGain (A : Matrix V V ℂ) : ∀ {u v : V}, G.Walk u v → ℂ
  | _, _, .nil => 1
  | _, _, .cons (u := a) (v := b) _ p => A a b * walkGain A p

/-- The real gain $\Re_A(w)$ of a walk `w` with respect to `A`, equal to the real part of
`walkGain A w`. -/
@[expose] def realGain (A : Matrix V V ℂ) {u v : V} (w : G.Walk u v) : ℝ :=
  (walkGain A w).re

theorem realGain_def (A : Matrix V V ℂ) {u v : V} (w : G.Walk u v) :
    realGain A w = (walkGain A w).re :=
  rfl

@[simp, grind =]
theorem walkGain_nil (A : Matrix V V ℂ) (u : V) :
    walkGain A (SimpleGraph.Walk.nil (G := G) (u := u)) = 1 :=
  rfl

@[simp, grind =]
theorem walkGain_cons (A : Matrix V V ℂ) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkGain A (SimpleGraph.Walk.cons h p) = A u v * walkGain A p :=
  rfl

@[simp]
theorem walkGain_append (A : Matrix V V ℂ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkGain A (p.append q) = walkGain A p * walkGain A q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, mul_assoc]

@[simp]
theorem walkGain_concat (A : Matrix V V ℂ) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    walkGain A (p.concat h) = walkGain A p * A v w := by
  rw [SimpleGraph.Walk.concat_eq_append, walkGain_append, walkGain_cons, walkGain_nil, mul_one]

@[simp]
theorem walkGain_copy (A : Matrix V V ℂ) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    walkGain A (p.copy hu hv) = walkGain A p := by
  subst hu; subst hv; rfl

@[simp]
theorem walkGain_mapLe (A : Matrix V V ℂ) {H : SimpleGraph V} (hle : G ≤ H) {u v : V}
    (p : G.Walk u v) :
    walkGain A (p.mapLe hle) = walkGain A p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [SimpleGraph.Walk.mapLe, ih]

/-- Reversing a walk conjugates its gain with respect to any Hermitian matrix. -/
theorem walkGain_reverse {A : Matrix V V ℂ} (hA : A.IsHermitian) {u v : V} (w : G.Walk u v) :
    walkGain A w.reverse = star (walkGain A w) := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkGain_append, walkGain_cons, walkGain_nil, mul_one,
      walkGain_cons, star_mul', ih, hA.apply, mul_comm]

/-- Rotating a closed walk at any vertex in its support preserves its walk gain. -/
theorem walkGain_rotate [DecidableEq V] (A : Matrix V V ℂ) {u v : V} (c : G.Walk u u)
    (h : v ∈ c.support) :
    walkGain A (c.rotate v h) = walkGain A c := by
  rw [SimpleGraph.Walk.rotate, walkGain_append, mul_comm, ← walkGain_append,
    SimpleGraph.Walk.take_spec]

/-- Negating the gain matrix multiplies the walk gain by `(-1) ^ w.length`. -/
theorem walkGain_neg (A : Matrix V V ℂ) {u v : V} (w : G.Walk u v) :
    walkGain (-A) w = (-1 : ℂ) ^ w.length * walkGain A w := by
  induction w with
  | nil => simp
  | cons h p ih =>
    simp only [walkGain_cons, Matrix.neg_apply, ih, SimpleGraph.Walk.length_cons, pow_succ]
    ring

/-- Every walk in `matrixGraph A` for `A ∈ ℋ_V(Γ)` has walk gain belonging to `Γ`. -/
theorem walkGain_mem_subgroup {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) {u v : V} (w : (matrixGraph A).Walk u v) :
    ∃ g : Γ, (g : ℂ) = walkGain A w := by
  induction w with
  | nil => exact ⟨1, rfl⟩
  | cons h p ih =>
    obtain ⟨g₁, hg₁⟩ := hA.exists_mem_of_ne_zero (hA.matrixGraph_adj_iff.mp h)
    obtain ⟨g₂, hg₂⟩ := ih
    exact ⟨g₁ * g₂, by simp [walkGain_cons, ← hg₁, ← hg₂]⟩

/-- Every walk in `matrixGraph A` for `A ∈ ℋ_V(Γ)` has walk gain of unit norm. -/
theorem norm_walkGain_eq_one {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) {u v : V} (w : (matrixGraph A).Walk u v) :
    ‖walkGain A w‖ = 1 := by
  obtain ⟨g, hg⟩ := walkGain_mem_subgroup hA w
  exact hg ▸ g.1.norm_coe

/-- Every walk in `matrixGraph A` for `A ∈ ℋ_V(Γ)` has nonzero walk gain. -/
theorem walkGain_ne_zero {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) {u v : V} (w : (matrixGraph A).Walk u v) :
    walkGain A w ≠ 0 := by
  intro h
  have h1 := norm_walkGain_eq_one hA w
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- Reversing a walk preserves its real gain with respect to any Hermitian matrix. -/
theorem realGain_reverse {A : Matrix V V ℂ} (hA : A.IsHermitian) {u v : V} (w : G.Walk u v) :
    realGain A w.reverse = realGain A w := by
  simp [realGain, walkGain_reverse hA]

/-- For `A ∈ ℋ_V(Γ)`, the real gain of any walk in `matrixGraph A` is at most `1`. -/
theorem realGain_le_one {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) {u v : V} (w : (matrixGraph A).Walk u v) :
    realGain A w ≤ 1 :=
  (Complex.re_le_norm (walkGain A w)).trans_eq (norm_walkGain_eq_one hA w)

/-- When a walk gain has unit modulus, its real gain equals `1` iff its walk gain equals `1`. -/
theorem realGain_eq_one_iff {A : Matrix V V ℂ} {u v : V} {w : G.Walk u v}
    (hnorm : ‖walkGain A w‖ = 1) :
    realGain A w = 1 ↔ walkGain A w = 1 := by
  refine ⟨fun hre ↦ ?_, fun h ↦ by simp [realGain, h]⟩
  have hsq : Complex.normSq (walkGain A w) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have him2 : (walkGain A w).im * (walkGain A w).im = 0 := by
    rw [Complex.normSq_apply] at hsq
    change (walkGain A w).re = 1 at hre
    nlinarith
  exact Complex.ext hre (mul_self_eq_zero.mp him2)

/-- A matrix `A` is balanced if every cycle in its underlying graph `matrixGraph A` has walk
gain equal to `1`. -/
def IsBalanced (A : Matrix V V ℂ) : Prop :=
  ∀ (u : V) (c : (matrixGraph A).Walk u u), c.IsCycle → walkGain A c = 1

theorem isBalanced_def {A : Matrix V V ℂ} :
    IsBalanced A ↔ ∀ (u : V) (c : (matrixGraph A).Walk u u), c.IsCycle → walkGain A c = 1 :=
  Iff.rfl

@[simp, grind =]
theorem isBalanced_iff {A : Matrix V V ℂ} :
    IsBalanced A ↔ ∀ (u : V) (c : (matrixGraph A).Walk u u), c.IsCycle → walkGain A c = 1 :=
  Iff.rfl

end WalkGain

section Switching

variable {V : Type*}

/-- The diagonal switching matrix $D(\theta)$ associated to a switching function
`θ : V → Γ`. -/
@[expose] def switchMatrix [DecidableEq V] {Γ : Subgroup Circle} (θ : V → Γ) : Matrix V V ℂ :=
  Matrix.diagonal (fun v ↦ (θ v : ℂ))

theorem switchMatrix_def [DecidableEq V] {Γ : Subgroup Circle} (θ : V → Γ) :
    switchMatrix θ = Matrix.diagonal (fun v ↦ (θ v : ℂ)) :=
  rfl

/-- Applying the diagonal switching `θ : V → Γ` to a matrix `A` yields
$D(\theta)^{-1} A D(\theta)$. -/
@[expose] noncomputable def switchApply [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    (θ : V → Γ) (A : Matrix V V ℂ) : Matrix V V ℂ :=
  (switchMatrix θ)⁻¹ * A * switchMatrix θ

theorem switchApply_def [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    (θ : V → Γ) (A : Matrix V V ℂ) :
    switchApply θ A = (switchMatrix θ)⁻¹ * A * switchMatrix θ :=
  rfl

private lemma switchMatrix_mul_star_diagonal [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    (θ : V → Γ) :
    switchMatrix θ * Matrix.diagonal (fun v ↦ star (θ v : ℂ)) = 1 := by
  rw [switchMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun v ↦ InHermitianGainSet.circle_mul_star_self (θ v).1)

/-- The inverse of a diagonal switching matrix `switchMatrix θ` is its conjugate diagonal. -/
theorem switchMatrix_inv [Fintype V] [DecidableEq V] {Γ : Subgroup Circle} (θ : V → Γ) :
    (switchMatrix θ)⁻¹ = Matrix.diagonal (fun v ↦ star (θ v : ℂ)) :=
  Matrix.inv_eq_right_inv (switchMatrix_mul_star_diagonal θ)

/-- Left inverse identity `(switchMatrix θ)⁻¹ * switchMatrix θ = 1`. -/
theorem switchMatrix_inv_mul_self [Fintype V] [DecidableEq V] {Γ : Subgroup Circle} (θ : V → Γ) :
    (switchMatrix θ)⁻¹ * switchMatrix θ = 1 := by
  rw [switchMatrix_inv, switchMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun v ↦ InHermitianGainSet.circle_star_mul_self (θ v).1)

/-- Right inverse identity `switchMatrix θ * (switchMatrix θ)⁻¹ = 1`. -/
theorem switchMatrix_mul_inv [Fintype V] [DecidableEq V] {Γ : Subgroup Circle} (θ : V → Γ) :
    switchMatrix θ * (switchMatrix θ)⁻¹ = 1 := by
  rw [switchMatrix_inv]
  exact switchMatrix_mul_star_diagonal θ

@[simp, grind =]
theorem switchApply_apply [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    (θ : V → Γ) (A : Matrix V V ℂ) (u v : V) :
    switchApply θ A u v = star (θ u : ℂ) * A u v * (θ v : ℂ) := by
  rw [switchApply, switchMatrix_inv, switchMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Diagonal switching preserves membership in $\mathcal{H}_V(\Gamma)$. -/
theorem switchApply_inHermitianGainSet [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    {A : Matrix V V ℂ} (θ : V → Γ) (hA : InHermitianGainSet Γ A) :
    InHermitianGainSet Γ (switchApply θ A) := by
  refine ⟨?_, fun v ↦ by simp [hA.diag_eq_zero v], fun u v ↦ ?_⟩
  · ext u v
    simp only [Matrix.conjTranspose_apply, switchApply_apply, star_mul', star_star]
    rw [hA.conj_eq_swap v u]
    ring
  · rcases hA.entry_eq_zero_or_mem u v with h0 | ⟨g, hg⟩
    · left; simp [h0]
    · right
      refine ⟨(θ u)⁻¹ * g * θ v, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
        switchApply_apply, ← hg]
      rfl

@[simp]
theorem matrixGraph_switchApply [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    (θ : V → Γ) (A : Matrix V V ℂ) :
    matrixGraph (switchApply θ A) = matrixGraph A := by
  ext u v
  have hv : ((θ v : Circle) : ℂ) ≠ 0 := (θ v).1.coe_ne_zero
  have hu' : ((θ u : Circle) : ℂ) ≠ 0 := (θ u).1.coe_ne_zero
  simp [matrixGraph_adj, switchApply_apply, hv, hu']

/-- Under diagonal switching by `θ`, the walk gain of any walk from `u` to `v` transforms by
`star (θ u) * walkGain A w * θ v`. -/
theorem walkGain_switchApply [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    {G : SimpleGraph V} (θ : V → Γ) (A : Matrix V V ℂ) {u v : V} (w : G.Walk u v) :
    walkGain (switchApply θ A) w = star (θ u : ℂ) * walkGain A w * (θ v : ℂ) := by
  induction w with
  | @nil a =>
    simpa using (InHermitianGainSet.circle_star_mul_self (θ a).1).symm
  | @cons a b c h p ih =>
    simp only [walkGain_cons, switchApply_apply, ih]
    calc
      star ((θ a : Circle) : ℂ) * A a b * ((θ b : Circle) : ℂ) *
          (star ((θ b : Circle) : ℂ) * walkGain A p * ((θ c : Circle) : ℂ))
        = star ((θ a : Circle) : ℂ) * A a b *
          (((θ b : Circle) : ℂ) * star ((θ b : Circle) : ℂ)) *
          walkGain A p * ((θ c : Circle) : ℂ) := by ring
      _ = star ((θ a : Circle) : ℂ) * (A a b * walkGain A p) * ((θ c : Circle) : ℂ) := by
          rw [InHermitianGainSet.circle_mul_star_self (θ b).1]; ring

@[simp]
theorem walkGain_switchApply_closed [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    {G : SimpleGraph V} (θ : V → Γ) (A : Matrix V V ℂ) {u : V} (c : G.Walk u u) :
    walkGain (switchApply θ A) c = walkGain A c := by
  rw [walkGain_switchApply]
  calc
    star ((θ u : Circle) : ℂ) * walkGain A c * ((θ u : Circle) : ℂ)
      = (star ((θ u : Circle) : ℂ) * ((θ u : Circle) : ℂ)) * walkGain A c := by ring
    _ = walkGain A c := by rw [InHermitianGainSet.circle_star_mul_self (θ u).1, one_mul]

@[simp]
theorem switchApply_one [Fintype V] [DecidableEq V] {Γ : Subgroup Circle} (A : Matrix V V ℂ) :
    switchApply (1 : V → Γ) A = A := by
  ext u v
  simp [switchApply_apply]

/-- Composition law for diagonal switchings: switching by `θ₁ * θ₂` applies `θ₁` then `θ₂`. -/
theorem switchApply_mul [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    (θ₁ θ₂ : V → Γ) (A : Matrix V V ℂ) :
    switchApply (θ₁ * θ₂) A = switchApply θ₂ (switchApply θ₁ A) := by
  ext u v
  simp only [switchApply_apply, Pi.mul_apply, Subgroup.coe_mul, Circle.coe_mul, star_mul']
  ring

/-- Diagonal switching preserves the characteristic polynomial. -/
theorem charpoly_switchApply [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    (θ : V → Γ) (A : Matrix V V ℂ) :
    (switchApply θ A).charpoly = A.charpoly := by
  rw [switchApply, Matrix.charpoly_mul_comm, ← mul_assoc, switchMatrix_mul_inv, one_mul]

/-- Two complex matrices `A` and `B` are switching equivalent over `Γ : Subgroup Circle` if
there exists a switching function `θ : V → Γ` with `switchApply θ A = B`. -/
def IsSwitchingEquiv [Fintype V] [DecidableEq V] (Γ : Subgroup Circle)
    (A B : Matrix V V ℂ) : Prop :=
  ∃ θ : V → Γ, switchApply θ A = B

theorem isSwitchingEquiv_def [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    {A B : Matrix V V ℂ} :
    IsSwitchingEquiv Γ A B ↔ ∃ θ : V → Γ, switchApply θ A = B :=
  Iff.rfl

/-- Entrywise characterization of switching equivalence over `Γ`. -/
theorem isSwitchingEquiv_iff_entrywise [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    {A B : Matrix V V ℂ} :
    IsSwitchingEquiv Γ A B ↔
      ∃ θ : V → Γ, ∀ u v, star (θ u : ℂ) * A u v * (θ v : ℂ) = B u v := by
  refine ⟨fun ⟨θ, h⟩ ↦ ⟨θ, fun u v ↦ h ▸ (switchApply_apply θ A u v).symm⟩,
    fun ⟨θ, hθ⟩ ↦ ⟨θ, Matrix.ext fun u v ↦ (switchApply_apply θ A u v).trans (hθ u v)⟩⟩

namespace IsSwitchingEquiv

variable [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}

/-- Switching equivalence is reflexive. -/
theorem refl (A : Matrix V V ℂ) : IsSwitchingEquiv Γ A A :=
  ⟨1, switchApply_one A⟩

/-- Switching equivalence is symmetric. -/
theorem symm {A B : Matrix V V ℂ} (h : IsSwitchingEquiv Γ A B) : IsSwitchingEquiv Γ B A := by
  obtain ⟨θ, rfl⟩ := h
  exact ⟨θ⁻¹, by rw [← switchApply_mul, mul_inv_cancel, switchApply_one]⟩

/-- Switching equivalence is transitive. -/
theorem trans {A B C : Matrix V V ℂ}
    (hAB : IsSwitchingEquiv Γ A B) (hBC : IsSwitchingEquiv Γ B C) :
    IsSwitchingEquiv Γ A C := by
  obtain ⟨θ₁, rfl⟩ := hAB
  obtain ⟨θ₂, rfl⟩ := hBC
  exact ⟨θ₁ * θ₂, switchApply_mul θ₁ θ₂ A⟩

/-- Switching-equivalent matrices have the same underlying simple graph. -/
theorem matrixGraph_eq {A B : Matrix V V ℂ} (h : IsSwitchingEquiv Γ A B) :
    matrixGraph A = matrixGraph B := by
  obtain ⟨θ, rfl⟩ := h
  exact (matrixGraph_switchApply θ A).symm

/-- Switching-equivalent matrices assign the same walk gain to every closed walk. -/
theorem walkGain_eq_of_closed {G : SimpleGraph V} {A B : Matrix V V ℂ}
    (h : IsSwitchingEquiv Γ A B) {u : V} (c : G.Walk u u) :
    walkGain A c = walkGain B c := by
  obtain ⟨θ, rfl⟩ := h
  exact (walkGain_switchApply_closed θ A c).symm

/-- Switching-equivalent matrices have equal characteristic polynomials. -/
theorem charpoly_eq {A B : Matrix V V ℂ} (h : IsSwitchingEquiv Γ A B) :
    A.charpoly = B.charpoly := by
  obtain ⟨θ, rfl⟩ := h
  exact (charpoly_switchApply θ A).symm

end IsSwitchingEquiv

/-- Switching equivalence over `Γ` is an equivalence relation on `Matrix V V ℂ`. -/
theorem isSwitchingEquiv_equivalence [Fintype V] [DecidableEq V] (Γ : Subgroup Circle) :
    Equivalence (IsSwitchingEquiv (V := V) Γ) :=
  ⟨IsSwitchingEquiv.refl, IsSwitchingEquiv.symm, IsSwitchingEquiv.trans⟩

/-- The real eigenvalue multiset $\mathrm{Sp}(A)$ of a Hermitian matrix `A`. -/
@[expose] noncomputable def spectrumMultiset [Fintype V] [DecidableEq V] {A : Matrix V V ℂ}
    (hA : A.IsHermitian) : Multiset ℝ :=
  Finset.univ.val.map hA.eigenvalues

theorem spectrumMultiset_def [Fintype V] [DecidableEq V] {A : Matrix V V ℂ}
    (hA : A.IsHermitian) :
    spectrumMultiset hA = Finset.univ.val.map hA.eigenvalues :=
  rfl

/-- Two square matrices are cospectral if they have the same characteristic polynomial. -/
def IsCospectral [Fintype V] [DecidableEq V] (A B : Matrix V V ℂ) : Prop :=
  A.charpoly = B.charpoly

theorem isCospectral_def [Fintype V] [DecidableEq V] {A B : Matrix V V ℂ} :
    IsCospectral A B ↔ A.charpoly = B.charpoly :=
  Iff.rfl

@[simp, grind =]
theorem isCospectral_iff [Fintype V] [DecidableEq V] {A B : Matrix V V ℂ} :
    IsCospectral A B ↔ A.charpoly = B.charpoly :=
  Iff.rfl

/-- Two Hermitian complex matrices are cospectral if and only if they have the same real
eigenvalue multiset. -/
theorem IsHermitian.isCospectral_iff_spectrumMultiset_eq [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsCospectral A B ↔ spectrumMultiset hA = spectrumMultiset hB := by
  rw [isCospectral_iff]
  constructor
  · intro hchar
    have hroots := congrArg Polynomial.roots hchar
    rw [hA.roots_charpoly_eq_eigenvalues, hB.roots_charpoly_eq_eigenvalues] at hroots
    have hre := congrArg (Multiset.map Complex.re) hroots
    simpa [spectrumMultiset, Multiset.map_map, Function.comp_def] using hre
  · intro hspec
    rw [hA.charpoly_eq, hB.charpoly_eq]
    have hprod : ∀ f : V → ℝ,
        (∏ i : V, (X - C (f i : ℂ))) =
          ((Finset.univ.val.map f).map (fun x : ℝ ↦ X - C (x : ℂ))).prod := by
      intro f
      rw [Multiset.map_map]
      rfl
    exact (hprod hA.eigenvalues).trans
      ((congrArg (fun s : Multiset ℝ ↦ (s.map (fun x : ℝ ↦ X - C (x : ℂ))).prod) hspec).trans
        (hprod hB.eigenvalues).symm)

/-- Switching-equivalent matrices are cospectral. -/
theorem IsSwitchingEquiv.isCospectral [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    {A B : Matrix V V ℂ} (h : IsSwitchingEquiv Γ A B) :
    IsCospectral A B :=
  h.charpoly_eq

end Switching

section MaximalForest

variable {V : Type*}

/-- A subgraph `F` of `G` is a maximal forest of `G` if `F ≤ G`, `F` is acyclic, and `F` has
the same reachability relation as `G`. -/
@[expose] def IsMaximalForest (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧ F.Reachable = G.Reachable

theorem isMaximalForest_def {G F : SimpleGraph V} :
    IsMaximalForest G F ↔ F ≤ G ∧ F.IsAcyclic ∧ F.Reachable = G.Reachable :=
  Iff.rfl

@[grind =]
theorem isMaximalForest_iff {G F : SimpleGraph V} :
    IsMaximalForest G F ↔ F ≤ G ∧ F.IsAcyclic ∧ F.Reachable = G.Reachable :=
  Iff.rfl

/-- Every simple graph admits a maximal forest. -/
theorem exists_isMaximalForest (G : SimpleGraph V) : ∃ F, IsMaximalForest G F := by
  obtain ⟨F, hle, hacyc, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  exact ⟨F, hle, hacyc, hreach⟩

/-- The unique path in a maximal forest `F` of `G` between two `G`-reachable vertices `u` and
`v`. -/
@[expose] noncomputable def uniqueForestPath {G F : SimpleGraph V} (hF : IsMaximalForest G F)
    {u v : V} (h : G.Reachable u v) : F.Walk u v :=
  (hF.2.2 ▸ h).exists_isPath.choose

/-- `uniqueForestPath hF h` is a path in `F`. -/
theorem uniqueForestPath_isPath {G F : SimpleGraph V} (hF : IsMaximalForest G F)
    {u v : V} (h : G.Reachable u v) :
    (uniqueForestPath hF h).IsPath :=
  (hF.2.2 ▸ h).exists_isPath.choose_spec

/-- Any path in `F` from `u` to `v` coincides with `uniqueForestPath hF h`. -/
theorem uniqueForestPath_unique {G F : SimpleGraph V} (hF : IsMaximalForest G F)
    {u v : V} (h : G.Reachable u v) {p : F.Walk u v} (hp : p.IsPath) :
    p = uniqueForestPath hF h := by
  have hsub := hF.2.1.subsingleton_path u v
  exact congrArg Subtype.val
    (hsub.elim ⟨p, hp⟩ ⟨uniqueForestPath hF h, uniqueForestPath_isPath hF h⟩)

/-- The fundamental cycle $C_F(e)$ of `G` associated to a maximal forest `F` and a non-forest
edge `u ~ v`, oriented as the edge `v ~ u` followed by the unique `F`-path from `u` to `v`. -/
@[expose] noncomputable def fundamentalCycleOfForest
    {G F : SimpleGraph V} (hF : IsMaximalForest G F)
    {u v : V} (huv : G.Adj u v) (_hnf : ¬ F.Adj u v) : G.Walk v v :=
  SimpleGraph.Walk.cons huv.symm ((uniqueForestPath hF huv.reachable).mapLe hF.1)

theorem fundamentalCycleOfForest_def {G F : SimpleGraph V} (hF : IsMaximalForest G F)
    {u v : V} (huv : G.Adj u v) (hnf : ¬ F.Adj u v) :
    fundamentalCycleOfForest hF huv hnf =
      SimpleGraph.Walk.cons huv.symm ((uniqueForestPath hF huv.reachable).mapLe hF.1) :=
  rfl

/-- Every fundamental cycle with respect to a maximal forest is a cycle in `G`. -/
theorem fundamentalCycleOfForest_isCycle {G F : SimpleGraph V} (hF : IsMaximalForest G F)
    {u v : V} (huv : G.Adj u v) (hnf : ¬ F.Adj u v) :
    (fundamentalCycleOfForest hF huv hnf).IsCycle := by
  rw [fundamentalCycleOfForest, SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨(uniqueForestPath_isPath hF huv.reachable).mapLe hF.1, ?_⟩
  intro hmem
  have hmem' : s(v, u) ∈ (uniqueForestPath hF huv.reachable).edges := by
    simpa [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map] using hmem
  exact hnf ((uniqueForestPath hF huv.reachable).adj_of_mem_edges hmem').symm

/-- An edge belongs to the fundamental cycle `fundamentalCycleOfForest hF huv hnf` iff it is
either `s(u, v)` or an edge of the unique forest path between `u` and `v`. -/
theorem mem_edges_fundamentalCycleOfForest_iff {G F : SimpleGraph V} (hF : IsMaximalForest G F)
    {u v : V} (huv : G.Adj u v) (hnf : ¬ F.Adj u v) {e : Sym2 V} :
    e ∈ (fundamentalCycleOfForest hF huv hnf).edges ↔
      e = s(u, v) ∨ e ∈ (uniqueForestPath hF huv.reachable).edges := by
  simp [fundamentalCycleOfForest, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map,
    Sym2.eq_swap]

end MaximalForest

section SwitchingTheorems

variable {V : Type*}

/-- Helper: on a maximal forest `F` of `matrixGraph A`, any `F`-walk has gain equal to the
switching product along the unique paths to chosen component roots. -/
private lemma walkGain_eq_one_of_forall_adj_eq_one {G F : SimpleGraph V}
    (hle : F ≤ G) {A : Matrix V V ℂ} (h1 : ∀ i j, F.Adj i j → A i j = 1)
    {u v : V} (p : F.Walk u v) :
    walkGain A (p.mapLe hle) = 1 := by
  induction p with
  | nil => simp [SimpleGraph.Walk.mapLe]
  | @cons a b c hab p ih =>
    simp [SimpleGraph.Walk.mapLe, h1 a b hab, ih]

/-- For every Hermitian gain matrix `A ∈ ℋ_V(Γ)` and maximal forest `F` of `matrixGraph A`,
there is a switching function `θ : V → Γ` making every edge of `F` have gain `1`. -/
theorem exists_switching_eq_one_on_forest [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    {A : Matrix V V ℂ} (hA : InHermitianGainSet Γ A) {F : SimpleGraph V}
    (hF : IsMaximalForest (matrixGraph A) F) :
    ∃ θ : V → Γ, ∀ i j, F.Adj i j → switchApply θ A i j = 1 := by
  classical
  -- Choose a root in each connected component of `F`.
  let root : F.ConnectedComponent → V := fun c ↦ c.nonempty_supp.choose
  have hroot_mem : ∀ c : F.ConnectedComponent, root c ∈ c.supp :=
    fun c ↦ c.nonempty_supp.choose_spec
  have hroot_reach : ∀ w : V, (matrixGraph A).Reachable w (root (F.connectedComponentMk w)) := by
    intro w
    have hFreach : F.Reachable w (root (F.connectedComponentMk w)) :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp
        (hroot_mem (F.connectedComponentMk w)) |> fun h ↦
          SimpleGraph.ConnectedComponent.exact h.symm
    exact hF.2.2 ▸ hFreach
  let P : ∀ w : V, F.Walk w (root (F.connectedComponentMk w)) :=
    fun w ↦ uniqueForestPath hF (hroot_reach w)
  have hP_path : ∀ w : V, (P w).IsPath := fun w ↦ uniqueForestPath_isPath hF (hroot_reach w)
  let θ : V → Γ := fun w ↦
    (walkGain_mem_subgroup hA ((P w).mapLe hF.1)).choose
  have hθ : ∀ w : V, ((θ w : Circle) : ℂ) = walkGain A ((P w).mapLe hF.1) :=
    fun w ↦ (walkGain_mem_subgroup hA ((P w).mapLe hF.1)).choose_spec
  refine ⟨θ, fun i j hij ↦ ?_⟩
  have hcomp : F.connectedComponentMk i = F.connectedComponentMk j :=
    SimpleGraph.ConnectedComponent.sound hij.reachable
  have hr : root (F.connectedComponentMk j) = root (F.connectedComponentMk i) :=
    congrArg root hcomp.symm
  let Pi : F.Walk i (root (F.connectedComponentMk i)) := P i
  let Pj : F.Walk j (root (F.connectedComponentMk i)) := (P j).copy rfl hr
  have hPi : Pi.IsPath := hP_path i
  have hPj : Pj.IsPath := by simpa [Pj] using hP_path j
  have hθi : ((θ i : Circle) : ℂ) = walkGain A (Pi.mapLe hF.1) := hθ i
  have hθj : ((θ j : Circle) : ℂ) = walkGain A (Pj.mapLe hF.1) := by
    rw [hθ j, walkGain_mapLe, walkGain_mapLe, walkGain_copy]
  rw [switchApply_apply, hθi, hθj, walkGain_mapLe, walkGain_mapLe]
  by_cases hmem : i ∈ Pj.support
  · -- Then `Pj = Walk.cons hij.symm Pi`.
    have hPj_eq : Pj = SimpleGraph.Walk.cons hij.symm Pi := by
      have hsub := hF.2.1.subsingleton_path j (root (F.connectedComponentMk i))
      have hPi_not : j ∉ Pi.support := by
        intro hj
        have := hF.2.1.ne_mem_support_of_support_of_adj_of_isPath hPj.reverse hPi.reverse
          hij.symm (by simpa using hmem)
        exact this (by simpa using hj)
      have hcons_path : (SimpleGraph.Walk.cons hij.symm Pi).IsPath :=
        SimpleGraph.Walk.IsPath.cons hPi hPi_not
      exact congrArg Subtype.val (hsub.elim ⟨Pj, hPj⟩ ⟨_, hcons_path⟩)
    rw [hPj_eq, walkGain_cons]
    have hmul1 : A i j * A j i = 1 :=
      hA.mul_swap_eq_one_of_ne_zero (hA.matrixGraph_adj_iff.mp (hF.1 hij))
    have hmul2 : star (walkGain A Pi) * walkGain A Pi = 1 := by
      obtain ⟨g, hg⟩ := walkGain_mem_subgroup hA (Pi.mapLe hF.1)
      rw [walkGain_mapLe] at hg
      exact hg ▸ InHermitianGainSet.circle_star_mul_self g.1
    calc
      star (walkGain A Pi) * A i j * (A j i * walkGain A Pi)
        = (star (walkGain A Pi) * walkGain A Pi) * (A i j * A j i) := by ring
      _ = 1 := by rw [hmul2, hmul1, mul_one]
  · -- Then `Pi = Walk.cons hij Pj`.
    have hPi_eq : Pi = SimpleGraph.Walk.cons hij Pj := by
      have hsub := hF.2.1.subsingleton_path i (root (F.connectedComponentMk i))
      have hcons_path : (SimpleGraph.Walk.cons hij Pj).IsPath :=
        SimpleGraph.Walk.IsPath.cons hPj hmem
      exact congrArg Subtype.val (hsub.elim ⟨Pi, hPi⟩ ⟨_, hcons_path⟩)
    rw [hPi_eq, walkGain_cons, star_mul']
    have hmul1 : star (A i j) * A i j = 1 := by
      rw [hA.conj_eq_swap i j]
      exact hA.mul_swap_eq_one_of_ne_zero (hA.matrixGraph_adj_iff.mp (hF.1 hij.symm))
    have hmul2 : star (walkGain A Pj) * walkGain A Pj = 1 := by
      obtain ⟨g, hg⟩ := walkGain_mem_subgroup hA (Pj.mapLe hF.1)
      rw [walkGain_mapLe] at hg
      exact hg ▸ InHermitianGainSet.circle_star_mul_self g.1
    calc
      star (A i j) * star (walkGain A Pj) * A i j * walkGain A Pj
        = (star (walkGain A Pj) * walkGain A Pj) * (star (A i j) * A i j) := by ring
      _ = 1 := by rw [hmul2, hmul1, mul_one]

/-- Every matrix `A ∈ ℋ_V(Γ)` is switching equivalent to a matrix `A' ∈ ℋ_V(Γ)` whose entries
along a chosen maximal forest `F` of `matrixGraph A` are all equal to `1`. -/
theorem exists_switchingEquiv_eq_one_on_forest [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    {A : Matrix V V ℂ} (hA : InHermitianGainSet Γ A) {F : SimpleGraph V}
    (hF : IsMaximalForest (matrixGraph A) F) :
    ∃ A', InHermitianGainSet Γ A' ∧ IsSwitchingEquiv Γ A A' ∧
      ∀ i j, F.Adj i j → A' i j = 1 := by
  obtain ⟨θ, hθ⟩ := exists_switching_eq_one_on_forest hA hF
  exact ⟨switchApply θ A, switchApply_inHermitianGainSet θ hA, ⟨θ, rfl⟩, hθ⟩

/-- Any two switching functions normalizing a Hermitian gain matrix `A` to `1` on a maximal
forest `F` differ by a constant scalar multiple on each connected component of `F`. -/
theorem switching_eq_one_on_forest_unique [Fintype V] [DecidableEq V] {Γ : Subgroup Circle}
    {A : Matrix V V ℂ} (hA : InHermitianGainSet Γ A) {F : SimpleGraph V}
    (hF : IsMaximalForest (matrixGraph A) F) {θ₁ θ₂ : V → Γ}
    (h1 : ∀ i j, F.Adj i j → switchApply θ₁ A i j = 1)
    (h2 : ∀ i j, F.Adj i j → switchApply θ₂ A i j = 1)
    {u v : V} (hreach : F.Reachable u v) :
    θ₂ v * (θ₁ v)⁻¹ = θ₂ u * (θ₁ u)⁻¹ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    rw [ih]
    have hstep1 := h1 a b hab
    have hstep2 := h2 a b hab
    rw [switchApply_apply] at hstep1 hstep2
    have hne : A a b ≠ 0 := hA.matrixGraph_adj_iff.mp (hF.1 hab)
    have heq : star ((θ₂ a : Circle) : ℂ) * A a b * ((θ₂ b : Circle) : ℂ) =
        star ((θ₁ a : Circle) : ℂ) * A a b * ((θ₁ b : Circle) : ℂ) := by
      rw [hstep1, hstep2]
    have hcoe : ((θ₂ b * (θ₁ b)⁻¹ : Γ) : ℂ) = ((θ₂ a * (θ₁ a)⁻¹ : Γ) : ℂ) := by
      have h1a : star ((θ₁ a : Circle) : ℂ) = (((θ₁ a : Circle)⁻¹ : Circle) : ℂ) :=
        (Circle.coe_inv_eq_conj _).symm
      have h2a : star ((θ₂ a : Circle) : ℂ) = (((θ₂ a : Circle)⁻¹ : Circle) : ℂ) :=
        (Circle.coe_inv_eq_conj _).symm
      rw [h1a, h2a] at heq
      have heq' : (((θ₂ a : Circle)⁻¹ : Circle) : ℂ) * ((θ₂ b : Circle) : ℂ) =
          (((θ₁ a : Circle)⁻¹ : Circle) : ℂ) * ((θ₁ b : Circle) : ℂ) :=
        mul_right_cancel₀ hne (by linear_combination heq)
      have hza : ((θ₂ a : Circle) : ℂ) ≠ 0 := (θ₂ a).1.coe_ne_zero
      have hzb : ((θ₁ b : Circle) : ℂ) ≠ 0 := (θ₁ b).1.coe_ne_zero
      have h1a0 : ((θ₁ a : Circle) : ℂ) ≠ 0 := (θ₁ a).1.coe_ne_zero
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Circle.coe_mul, Circle.coe_inv] at heq' ⊢
      field_simp at heq' ⊢
      linear_combination heq'
    exact Subtype.ext (Circle.coe_injective hcoe)

/-- Two matrices `A, B ∈ ℋ_V(Γ)` with the same underlying graph `G` are switching equivalent
if and only if they have the same walk gain on every fundamental cycle of `G` with respect to
a maximal forest `F`. -/
theorem isSwitchingEquiv_iff_forall_fundamentalCycle [Fintype V] [DecidableEq V]
    {Γ : Subgroup Circle} {G F : SimpleGraph V} {A B : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G) (hF : IsMaximalForest G F) :
    IsSwitchingEquiv Γ A B ↔
      ∀ u v (huv : G.Adj u v) (hnf : ¬ F.Adj u v),
        walkGain A (fundamentalCycleOfForest hF huv hnf) =
          walkGain B (fundamentalCycleOfForest hF huv hnf) := by
  constructor
  · intro hAB u v huv hnf
    exact hAB.walkGain_eq_of_closed (fundamentalCycleOfForest hF huv hnf)
  · intro hfund
    have hFA : IsMaximalForest (matrixGraph A) F := hGA.symm ▸ hF
    have hFB : IsMaximalForest (matrixGraph B) F := hGB.symm ▸ hF
    obtain ⟨θA, hθA⟩ := exists_switching_eq_one_on_forest hA hFA
    obtain ⟨θB, hθB⟩ := exists_switching_eq_one_on_forest hB hFB
    have hA'B' : switchApply θA A = switchApply θB B := by
      ext u v
      by_cases huv : G.Adj u v
      · by_cases hFuv : F.Adj u v
        · rw [hθA u v hFuv, hθB u v hFuv]
        · have hgainA' : walkGain (switchApply θA A) (fundamentalCycleOfForest hF huv.symm
              (fun h ↦ hFuv h.symm)) = switchApply θA A u v := by
            rw [fundamentalCycleOfForest, walkGain_cons,
              walkGain_eq_one_of_forall_adj_eq_one hF.1 hθA, mul_one]
          have hgainB' : walkGain (switchApply θB B) (fundamentalCycleOfForest hF huv.symm
              (fun h ↦ hFuv h.symm)) = switchApply θB B u v := by
            rw [fundamentalCycleOfForest, walkGain_cons,
              walkGain_eq_one_of_forall_adj_eq_one hF.1 hθB, mul_one]
          rw [← hgainA', ← hgainB', walkGain_switchApply_closed, walkGain_switchApply_closed]
          exact hfund v u huv.symm (fun h ↦ hFuv h.symm)
      · have hA0 : A u v = 0 := by
          by_contra hne
          exact huv (hGA ▸ hA.matrixGraph_adj_iff.mpr hne)
        have hB0 : B u v = 0 := by
          by_contra hne
          exact huv (hGB ▸ hB.matrixGraph_adj_iff.mpr hne)
        simp [switchApply_apply, hA0, hB0]
    have h1 : IsSwitchingEquiv Γ A (switchApply θA A) := ⟨θA, rfl⟩
    have h2 : IsSwitchingEquiv Γ (switchApply θB B) B := IsSwitchingEquiv.symm ⟨θB, rfl⟩
    rw [← hA'B'] at h2
    exact h1.trans h2

/-- For `A, B ∈ ℋ_V(Γ)` on a finite vertex type `V` with the same underlying graph `G` and a
maximal forest `F` of `G`, `A` and `B` agree on all fundamental cycles with respect to `F` if
and only if they agree on all cycles of `G`. -/
theorem forall_fundamentalCycle_walkGain_eq_iff_forall_cycle [Finite V]
    {Γ : Subgroup Circle} {G F : SimpleGraph V} {A B : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G) (hF : IsMaximalForest G F) :
    (∀ u v (huv : G.Adj u v) (hnf : ¬ F.Adj u v),
        walkGain A (fundamentalCycleOfForest hF huv hnf) =
          walkGain B (fundamentalCycleOfForest hF huv hnf)) ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain A c = walkGain B c := by
  classical
  have _ := Fintype.ofFinite V
  constructor
  · intro hfund u c _hc
    have hsw := (isSwitchingEquiv_iff_forall_fundamentalCycle hA hB hGA hGB hF).mpr hfund
    exact hsw.walkGain_eq_of_closed c
  · intro hall u v huv hnf
    exact hall v (fundamentalCycleOfForest hF huv hnf)
      (fundamentalCycleOfForest_isCycle hF huv hnf)

/-- Two matrices `A, B ∈ ℋ_V(Γ)` with the same underlying graph `G` are switching equivalent
if they agree on every cycle of `G`. -/
theorem isSwitchingEquiv_iff_forall_cycle [Fintype V] [DecidableEq V]
    {Γ : Subgroup Circle} {G : SimpleGraph V} {A B : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G) :
    IsSwitchingEquiv Γ A B ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain A c = walkGain B c := by
  obtain ⟨F, hF⟩ := exists_isMaximalForest G
  exact (isSwitchingEquiv_iff_forall_fundamentalCycle hA hB hGA hGB hF).trans
    (forall_fundamentalCycle_walkGain_eq_iff_forall_cycle hA hB hGA hGB hF)

private lemma walkGain_eq_of_forall_edge_eq {G : SimpleGraph V} {A B : Matrix V V ℂ}
    {u v : V} (w : G.Walk u v) (h : ∀ a b, s(a, b) ∈ w.edges → A a b = B a b) :
    walkGain A w = walkGain B w := by
  induction w with
  | nil => rfl
  | @cons a b c hab p ih =>
    rw [walkGain_cons, walkGain_cons, h a b (by simp), ih]
    intro x y hxy
    exact h x y (by simp [hxy])

/-- If `A, B ∈ ℋ_V(Γ)` have the same underlying graph `G` and agree on every non-bridge edge
of `G`, then `A` and `B` are switching equivalent. -/
theorem isSwitchingEquiv_of_eq_on_non_bridges [Fintype V] [DecidableEq V]
    {Γ : Subgroup Circle} {G : SimpleGraph V} {A B : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G)
    (hnb : ∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v) → A u v = B u v) :
    IsSwitchingEquiv Γ A B := by
  rw [isSwitchingEquiv_iff_forall_cycle hA hB hGA hGB]
  intro u c hc
  refine walkGain_eq_of_forall_edge_eq c fun a b hab ↦ ?_
  have hadj : G.Adj a b := c.adj_of_mem_edges hab
  have hnotbr : ¬ G.IsBridge s(a, b) :=
    fun hbr ↦ hbr.notMem_edges_of_isCycle hc hab
  exact hnb a b hadj hnotbr

/-- Any two matrices `A, B ∈ ℋ_V(Γ)` whose common underlying graph `G` is acyclic (a forest)
are switching equivalent. -/
theorem isSwitchingEquiv_of_isAcyclic [Fintype V] [DecidableEq V]
    {Γ : Subgroup Circle} {G : SimpleGraph V} {A B : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G) (hacyc : G.IsAcyclic) :
    IsSwitchingEquiv Γ A B := by
  rw [isSwitchingEquiv_iff_forall_cycle hA hB hGA hGB]
  intro u c hc
  exact (hacyc c hc).elim

/-- A closed walk `c` in `G` is a chordless (induced) cycle if it is a cycle and every edge of
`G` between two vertices of `c` already belongs to `c.edges`. -/
def IsChordlessCycle (G : SimpleGraph V) {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ x ∈ c.support, ∀ y ∈ c.support, G.Adj x y → s(x, y) ∈ c.edges

theorem isChordlessCycle_def {G : SimpleGraph V} {u : V} {c : G.Walk u u} :
    IsChordlessCycle G c ↔
      c.IsCycle ∧ ∀ x ∈ c.support, ∀ y ∈ c.support, G.Adj x y → s(x, y) ∈ c.edges :=
  Iff.rfl

@[simp, grind =]
theorem isChordlessCycle_iff {G : SimpleGraph V} {u : V} {c : G.Walk u u} :
    IsChordlessCycle G c ↔
      c.IsCycle ∧ ∀ x ∈ c.support, ∀ y ∈ c.support, G.Adj x y → s(x, y) ∈ c.edges :=
  Iff.rfl

/-- Splitting a cycle along a chord `x ~ y` produces two strictly shorter cycles whose walk
gains multiply to `walkGain A c` (after cancelling `A x y * A y x = 1`). -/
private lemma exists_chord_split {G : SimpleGraph V} {u x y : V} (c : G.Walk u u)
    (hc : c.IsCycle) (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : G.Adj x y)
    (hne : s(x, y) ∉ c.edges) :
    ∃ (c₁ : G.Walk x x) (c₂ : G.Walk y y),
      c₁.IsCycle ∧ c₂.IsCycle ∧ c₁.length < c.length ∧ c₂.length < c.length ∧
      ∀ (A : Matrix V V ℂ), A x y * A y x = 1 →
        walkGain A c = walkGain A c₁ * walkGain A c₂ := by
  classical
  let r := c.rotate x hx
  have hr_cyc : r.IsCycle := hc.rotate hx
  have hr_len : r.length = c.length := c.length_rotate x hx
  have hy_r : y ∈ r.support := (c.mem_support_rotate_iff x hx).mpr hy
  have hne_r : s(x, y) ∉ r.edges := by
    rwa [(c.rotate_edges x hx).perm.mem_iff]
  let p : G.Walk x y := r.takeUntil y hy_r
  let q : G.Walk y x := r.dropUntil y hy_r
  have hpq : p.append q = r := r.take_spec hy_r
  have hlen_sum : p.length + q.length = c.length := by
    rw [← SimpleGraph.Walk.length_append, hpq, hr_len]
  have hxy_ne : x ≠ y := hxy.ne
  have hp_not_nil : ¬ p.Nil := fun h ↦ hxy_ne (SimpleGraph.Walk.Nil.eq h)
  have hq_not_nil : ¬ q.Nil := fun h ↦ hxy_ne (SimpleGraph.Walk.Nil.eq h).symm
  have hp_path : p.IsPath :=
    SimpleGraph.Walk.IsCycle.isPath_of_append_left hq_not_nil (hpq.symm ▸ hr_cyc)
  have hq_path : q.IsPath :=
    SimpleGraph.Walk.IsCycle.isPath_of_append_right hp_not_nil (hpq.symm ▸ hr_cyc)
  have hp_edge : s(y, x) ∉ p.edges := by
    intro hmem
    have : s(x, y) ∈ r.edges := by
      rw [← hpq, SimpleGraph.Walk.edges_append, List.mem_append]
      exact Or.inl (Sym2.eq_swap ▸ hmem)
    exact hne_r this
  have hq_edge : s(x, y) ∉ q.edges := by
    intro hmem
    have : s(x, y) ∈ r.edges := by
      rw [← hpq, SimpleGraph.Walk.edges_append, List.mem_append]
      exact Or.inr hmem
    exact hne_r this
  have hp_two : 2 ≤ p.length := by
    cases hp : p with
    | nil => exact (hp_not_nil (by simp [hp])).elim
    | cons _ p' =>
      cases p' with
      | nil => exact (hp_edge (by simp [hp, Sym2.eq_swap])).elim
      | cons _ _ => simp
  have hq_two : 2 ≤ q.length := by
    cases hq : q with
    | nil => exact (hq_not_nil (by simp [hq])).elim
    | cons _ q' =>
      cases q' with
      | nil => exact (hq_edge (by simp [hq])).elim
      | cons _ _ => simp
  let c1y : G.Walk y y := SimpleGraph.Walk.cons hxy.symm p
  have hc1y : c1y.IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff p hxy.symm).mpr ⟨hp_path, hp_edge⟩
  let c2x : G.Walk x x := SimpleGraph.Walk.cons hxy q
  have hc2x : c2x.IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff q hxy).mpr ⟨hq_path, hq_edge⟩
  refine ⟨c2x, c1y, hc2x, hc1y,
    by simp only [c2x, SimpleGraph.Walk.length_cons]; omega,
    by simp only [c1y, SimpleGraph.Walk.length_cons]; omega, fun A hmul ↦ ?_⟩
  rw [← walkGain_rotate A c hx]
  change walkGain A r = walkGain A c2x * walkGain A c1y
  rw [← hpq, walkGain_append]
  simp only [c2x, c1y, walkGain_cons]
  linear_combination (walkGain A p * walkGain A q) * hmul.symm

/-- Two matrices `A, B ∈ ℋ_V(Γ)` with the same underlying graph `G` are switching equivalent
if and only if they have the same walk gain on every chordless cycle of `G`. -/
theorem isSwitchingEquiv_iff_forall_chordlessCycle [Fintype V] [DecidableEq V]
    {Γ : Subgroup Circle} {G : SimpleGraph V} {A B : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G) :
    IsSwitchingEquiv Γ A B ↔
      ∀ (u : V) (c : G.Walk u u), IsChordlessCycle G c → walkGain A c = walkGain B c := by
  rw [isSwitchingEquiv_iff_forall_cycle hA hB hGA hGB]
  constructor
  · intro hall u c hc
    exact hall u c hc.1
  · intro hchord
    suffices hlen : ∀ n (u : V) (c : G.Walk u u), c.length = n → c.IsCycle →
        walkGain A c = walkGain B c by
      intro u c hc
      exact hlen c.length u c rfl hc
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u c hclen hc
      by_cases hch : IsChordlessCycle G c
      · exact hchord u c hch
      · simp only [isChordlessCycle_iff, hc, true_and, not_forall] at hch
        obtain ⟨x, hx, y, hy, hxy, hne⟩ := hch
        obtain ⟨c₁, c₂, hc₁, hc₂, hl₁, hl₂, hsplit⟩ :=
          exists_chord_split c hc hx hy hxy hne
        have hAxy : A x y * A y x = 1 :=
          hA.mul_swap_eq_one_of_ne_zero (hA.matrixGraph_adj_iff.mp (hGA.symm ▸ hxy))
        have hBxy : B x y * B y x = 1 :=
          hB.mul_swap_eq_one_of_ne_zero (hB.matrixGraph_adj_iff.mp (hGB.symm ▸ hxy))
        rw [hsplit A hAxy, hsplit B hBxy]
        rw [ih c₁.length (hclen ▸ hl₁) x c₁ rfl hc₁,
          ih c₂.length (hclen ▸ hl₂) y c₂ rfl hc₂]

private lemma exists_loop_split_of_not_isPath {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ¬ p.IsPath) :
    ∃ (x : V) (p₁ : G.Walk u x) (p₂ : G.Walk x x) (p₃ : G.Walk x v),
      ¬ p₂.Nil ∧ p = p₁.append (p₂.append p₃) := by
  induction p with
  | nil => exact (hp SimpleGraph.Walk.IsPath.nil).elim
  | @cons a b c hab q ih =>
    by_cases hq : q.IsPath
    · have ha_mem : a ∈ q.support := by
        by_contra ha_not
        exact hp (SimpleGraph.Walk.IsPath.cons hq ha_not)
      obtain ⟨q₁, q₂, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp ha_mem
      exact ⟨a, .nil, SimpleGraph.Walk.cons hab q₁, q₂, by simp, rfl⟩
    · obtain ⟨x, p₁, p₂, p₃, hp₂, rfl⟩ := ih hq
      exact ⟨x, SimpleGraph.Walk.cons hab p₁, p₂, p₃, hp₂, rfl⟩

/-- Helper: a simple graph is bipartite if and only if every cycle has even length. -/
private lemma isBipartite_iff_forall_isCycle_even {G : SimpleGraph V} :
    G.IsBipartite ↔ ∀ (u : V) (c : G.Walk u u), c.IsCycle → Even c.length := by
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
  constructor
  · intro hall u c _hc
    exact hall u c
  · intro hcyc
    suffices hlen : ∀ n (u : V) (w : G.Walk u u), w.length = n → Even w.length by
      intro u w
      exact hlen w.length u w rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u w hwlen
      cases w with
      | nil => simp
      | @cons _ b _ hab p =>
        by_cases hpath : p.IsPath
        · by_cases hlen3 : 3 ≤ (SimpleGraph.Walk.cons hab p).length
          · have hcw : (SimpleGraph.Walk.cons hab p).IsCycle := by
              rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
              exact ⟨by simpa using hpath, hlen3⟩
            exact hcyc u (SimpleGraph.Walk.cons hab p) hcw
          · cases p with
            | nil => exact (hab.ne rfl).elim
            | @cons _ f _ hbc q =>
              cases q with
              | nil => simp
              | cons _ _ =>
                simp only [SimpleGraph.Walk.length_cons] at hlen3
                omega
        · obtain ⟨x, p₁, p₂, p₃, hp₂, rfl⟩ := exists_loop_split_of_not_isPath p hpath
          let w' : G.Walk u u := SimpleGraph.Walk.cons hab (p₁.append p₃)
          have hp₂_pos : 0 < p₂.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hp₂
          have hw'_pos : 0 < w'.length := by simp [w']
          have hsum : (SimpleGraph.Walk.cons hab (p₁.append (p₂.append p₃))).length =
              w'.length + p₂.length := by
            simp only [w', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append]
            omega
          have hev₁ : Even w'.length := ih w'.length (by omega) u w' rfl
          have hev₂ : Even p₂.length := ih p₂.length (by omega) x p₂ rfl
          rw [hsum]
          exact hev₁.add hev₂

/-- Given `A ∈ ℋ_V(Γ)` with `(-1 : Circle) ∈ Γ`, `A` is switching equivalent to `-A` over `Γ`
if and only if the underlying graph `matrixGraph A` is bipartite. -/
theorem isSwitchingEquiv_neg_iff_isBipartite [Fintype V] [DecidableEq V]
    {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hneg : (-1 : Circle) ∈ Γ) :
    IsSwitchingEquiv Γ A (-A) ↔ (matrixGraph A).IsBipartite := by
  have hnegA : InHermitianGainSet Γ (-A) := hA.neg_of_neg_one_mem hneg
  rw [isSwitchingEquiv_iff_forall_cycle hA hnegA rfl (matrixGraph_neg A),
    isBipartite_iff_forall_isCycle_even]
  constructor
  · intro hall u c hc
    have hgain := hall u c hc
    rw [walkGain_neg] at hgain
    have hne : walkGain A c ≠ 0 := walkGain_ne_zero hA c
    have hpow : (-1 : ℂ) ^ c.length = 1 := by
      have : ((-1 : ℂ) ^ c.length) * walkGain A c = 1 * walkGain A c := by
        rw [one_mul, ← hgain]
      exact mul_right_cancel₀ hne this
    by_contra hnot
    have hodd : Odd c.length := Nat.not_even_iff_odd.mp hnot
    rw [hodd.neg_one_pow] at hpow
    have : (-1 : ℂ) ≠ 1 := by norm_num
    exact this hpow
  · intro heven u c hc
    rw [walkGain_neg, (heven u c hc).neg_one_pow, one_mul]

/-- Sharpness counterexample when `-1 ∉ Γ`: for `Γ = ⊥` and the adjacency matrix `A` of `K_2`,
`A ∈ ℋ_{Fin 2}(⊥)` and `matrixGraph A` is bipartite, yet `A` is not switching equivalent to
`-A` over `⊥`. -/
theorem not_isSwitchingEquiv_neg_of_bot :
    let A : Matrix (Fin 2) (Fin 2) ℂ := (completeGraph (Fin 2)).adjMatrix ℂ
    InHermitianGainSet (⊥ : Subgroup Circle) A ∧
      (matrixGraph A).IsBipartite ∧
      ¬ IsSwitchingEquiv (⊥ : Subgroup Circle) A (-A) := by
  intro A
  have hA : InHermitianGainSet (⊥ : Subgroup Circle) A := by
    refine ⟨?_, fun v ↦ by simp [A], fun u v ↦ ?_⟩
    · ext u v
      simp only [Matrix.conjTranspose_apply, A, SimpleGraph.adjMatrix_apply,
        SimpleGraph.top_adj, ne_comm]
      split_ifs <;> simp
    · simp only [A, SimpleGraph.adjMatrix_apply]
      split_ifs
      · right; exact ⟨1, rfl⟩
      · left; rfl
  have hG : matrixGraph A = completeGraph (Fin 2) := by
    ext u v
    rw [hA.matrixGraph_adj_iff]
    simp only [A, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj]
    split_ifs with h
    · simp [h]
    · simp [h]
  have hbip : (matrixGraph A).IsBipartite := by
    rw [hG]
    refine ⟨SimpleGraph.Coloring.mk id ?_⟩
    intro u v huv
    exact huv
  have hnot : ¬ IsSwitchingEquiv (⊥ : Subgroup Circle) A (-A) := by
    rintro ⟨θ, hθ⟩
    have h01 := congrFun (congrFun hθ 0) 1
    have hθ0 : θ 0 = 1 := Subtype.ext ((Subgroup.mem_bot).mp (θ 0).2)
    have hθ1 : θ 1 = 1 := Subtype.ext ((Subgroup.mem_bot).mp (θ 1).2)
    simp only [switchApply_apply, hθ0, hθ1, OneMemClass.coe_one, Circle.coe_one, star_one,
      one_mul, mul_one, Matrix.neg_apply, A, SimpleGraph.adjMatrix_apply,
      SimpleGraph.top_adj] at h01
    norm_num at h01
  exact ⟨hA, hbip, hnot⟩

/-- Helper: the characteristic polynomial of `-A` relates to `A` by negating all eigenvalues. -/
private lemma spectrumMultiset_neg_eq_map_neg [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    spectrumMultiset hA.neg = (spectrumMultiset hA).map (fun x ↦ -x) := by
  have hchar : (-A).charpoly = ∏ i : V, (X - C ((-(hA.eigenvalues i) : ℝ) : ℂ)) := by
    have hspec : -A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal (fun i ↦ ((-(hA.eigenvalues i) : ℝ) : ℂ))) := by
      conv_lhs => rw [hA.spectral_theorem]
      rw [← map_neg]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    conv_lhs =>
      rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots : (-A).charpoly.roots =
      ((spectrumMultiset hA).map (fun x : ℝ ↦ ((-x : ℝ) : ℂ))) := by
    rw [hchar, Polynomial.roots_prod]
    · simp [spectrumMultiset, Multiset.map_map]
    · rw [Finset.prod_ne_zero_iff]
      intro a _
      exact Polynomial.X_sub_C_ne_zero _
  rw [hA.neg.roots_charpoly_eq_eigenvalues] at hroots
  have hre := congrArg (Multiset.map Complex.re) hroots
  simpa [spectrumMultiset, Multiset.map_map, Function.comp_def] using hre

/-- If `A ∈ ℋ_V(Γ)` has a bipartite underlying graph, then `(-A).charpoly = A.charpoly`
(without requiring `-1 ∈ Γ`). -/
theorem charpoly_neg_eq_of_isBipartite [Fintype V] [DecidableEq V]
    {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hbip : (matrixGraph A).IsBipartite) :
    (-A).charpoly = A.charpoly := by
  have hAtop : InHermitianGainSet (⊤ : Subgroup Circle) A := hA.mono le_top
  have hsw : IsSwitchingEquiv (⊤ : Subgroup Circle) A (-A) :=
    (isSwitchingEquiv_neg_iff_isBipartite hAtop (Subgroup.mem_top _)).mpr hbip
  exact hsw.charpoly_eq.symm

/-- If `A ∈ ℋ_V(Γ)` has a bipartite underlying graph, then the eigenvalue multiset of `A` is
symmetric about zero (for any subgroup `Γ : Subgroup Circle`). -/
theorem spectrumMultiset_symm_of_isBipartite [Fintype V] [DecidableEq V]
    {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hbip : (matrixGraph A).IsBipartite) :
    (spectrumMultiset hA.isHermitian).map (fun x ↦ -x) = spectrumMultiset hA.isHermitian := by
  rw [← spectrumMultiset_neg_eq_map_neg hA.isHermitian]
  exact (IsHermitian.isCospectral_iff_spectrumMultiset_eq hA.isHermitian.neg hA.isHermitian).mp
    (charpoly_neg_eq_of_isBipartite hA hbip)

end SwitchingTheorems

section FigureOneExample

/-- The Hermitian adjacency matrix of the mixed triangle $C_3^\phi$ (with one directed edge
`0 → 1` of weight `I` and two undirected edges `1 — 2`, `2 — 0` of weight `1`), showing that
spectral symmetry about zero does not imply bipartiteness. -/
@[expose] def c3MixedMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => I
    | 1, 0 => -I
    | 0, 2 => 1
    | 2, 0 => 1
    | 1, 2 => 1
    | 2, 1 => 1
    | _, _ => 0

theorem c3MixedMatrix_def :
    c3MixedMatrix = Matrix.of fun (i j : Fin 3) ↦
      match i.1, j.1 with
      | 0, 1 => I
      | 1, 0 => -I
      | 0, 2 => 1
      | 2, 0 => 1
      | 1, 2 => 1
      | 2, 1 => 1
      | _, _ => 0 :=
  rfl

/-- `c3MixedMatrix` is Hermitian. -/
theorem c3MixedMatrix_isHermitian : c3MixedMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c3MixedMatrix]

/-- `c3MixedMatrix` belongs to $\mathcal{H}_{3}(S^1)$. -/
theorem c3MixedMatrix_inHermitianGainSet :
    InHermitianGainSet (⊤ : Subgroup Circle) c3MixedMatrix := by
  refine ⟨c3MixedMatrix_isHermitian, fun v ↦ by fin_cases v <;> simp [c3MixedMatrix], fun u v ↦ ?_⟩
  by_cases huv : c3MixedMatrix u v = 0
  · exact Or.inl huv
  · refine Or.inr ⟨⟨⟨c3MixedMatrix u v, ?_⟩, Subgroup.mem_top _⟩, rfl⟩
    fin_cases u <;> fin_cases v <;> simp_all [c3MixedMatrix, Submonoid.unitSphere]

/-- The underlying graph of `c3MixedMatrix` is the triangle `completeGraph (Fin 3)`. -/
theorem matrixGraph_c3MixedMatrix :
    matrixGraph c3MixedMatrix = completeGraph (Fin 3) := by
  ext u v
  rw [c3MixedMatrix_inHermitianGainSet.matrixGraph_adj_iff]
  fin_cases u <;> fin_cases v <;> simp [c3MixedMatrix, Complex.I_ne_zero]

/-- The underlying graph of `c3MixedMatrix` is not bipartite. -/
theorem not_isBipartite_matrixGraph_c3MixedMatrix :
    ¬ (matrixGraph c3MixedMatrix).IsBipartite := by
  rw [matrixGraph_c3MixedMatrix]
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  revert h01 h02 h12
  generalize c 0 = a, c 1 = b, c 2 = d
  fin_cases a <;> fin_cases b <;> fin_cases d <;> decide

/-- The characteristic polynomial of `c3MixedMatrix` is $X^3 - 3X$. -/
theorem charpoly_c3MixedMatrix :
    c3MixedMatrix.charpoly = X ^ 3 - 3 * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, c3MixedMatrix, Matrix.of_apply,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.diagonal_apply, ite_true, ite_false, Fin.reduceEq,
    map_zero, map_one, map_neg, sub_zero, zero_sub]
  have hI2 : (C I : ℂ[X]) ^ 2 = -1 := by
    rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination (X : ℂ[X]) * hI2

/-- `-c3MixedMatrix` has the same characteristic polynomial as `c3MixedMatrix`. -/
theorem charpoly_neg_c3MixedMatrix :
    (-c3MixedMatrix).charpoly = c3MixedMatrix.charpoly := by
  rw [charpoly_c3MixedMatrix, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.neg_apply, c3MixedMatrix, Matrix.of_apply,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.diagonal_apply, ite_true, ite_false,
    Fin.reduceEq, neg_zero, neg_neg,
    map_zero, map_one, map_neg, sub_zero, zero_sub]
  have hI2 : (C I : ℂ[X]) ^ 2 = -1 := by
    rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination (X : ℂ[X]) * hI2

/-- Despite `matrixGraph c3MixedMatrix` not being bipartite, the eigenvalues of
`c3MixedMatrix` are symmetric about zero. -/
theorem spectrumMultiset_symm_c3MixedMatrix :
    (spectrumMultiset c3MixedMatrix_isHermitian).map (fun x ↦ -x) =
      spectrumMultiset c3MixedMatrix_isHermitian := by
  rw [← spectrumMultiset_neg_eq_map_neg c3MixedMatrix_isHermitian]
  exact (IsHermitian.isCospectral_iff_spectrumMultiset_eq c3MixedMatrix_isHermitian.neg
    c3MixedMatrix_isHermitian).mp charpoly_neg_c3MixedMatrix

end FigureOneExample

attribute [nolint defsWithUnderscore] InHermitianGainSet IsBalanced IsChordlessCycle IsCospectral
  IsMaximalForest IsSwitchingEquiv c3MixedMatrix fundamentalCycleOfForest matrixGraph realGain
  spectrumMultiset switchApply switchMatrix uniqueForestPath walkGain

end Papers.arxiv_2103_13632
