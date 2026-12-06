module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Korban, Serap Sahinkaya, Deniz
   Ustun, "Reversible $G^k$-Codes with Applications to DNA Codes", arXiv:2108.02033 (v1),
   https://arxiv.org/abs/2108.02033. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Linter.Style
public import Papers.arxiv_2108_02033.GroupMatrixRingCodes

/-!
# Reversible Group Matrix Ring Codes, Reversible $G^k$-Codes, and Dihedral DNA Codes

This module formalizes Section 3 of Korban, Sahinkaya, and
Ustun (`arXiv:2108.02033v1`). It defines the structured group matrix ring element
$v^* = \sum_i \sigma(v_{g_i}) g_i \in M_k(R)G$, the associated block matrix $\sigma_k^*(v)$,
group matrix ring code $C_k^*(v)$, flattened matrix $\tau_k^*(v)$, and $R$-linear code
$B_k^*(v)$. It proves that any linear group matrix ring code under an
`IndexTwoInvolutionOrdering` of $G$ is reversible, that
$B_k^*(v)$ is reversible of index $1$ when both $G$ and $T_1, \dots, T_n$ carry
`IndexTwoInvolutionOrdering`s, and that $\eta(B_k^*(v))$ over
$\mathbb{F}_4$ is a reversible DNA code. Finally, it constructs the
canonical `IndexTwoInvolutionOrdering` on the dihedral group $D_{2p}$
and proves the block-circulant structure $\begin{pmatrix} A_i & B_i \\ B_i^T & A_i^T \end{pmatrix}$
and row-reversibility of the dihedral generator matrix $\mathcal{G} = \tau_k^*(v)$.

## Main declarations

* `Papers.arxiv_2108_02033.mkStarElement`, `Papers.arxiv_2108_02033.sigmaKStar`,
  `Papers.arxiv_2108_02033.ckStar`, `Papers.arxiv_2108_02033.tauKStar`,
  `Papers.arxiv_2108_02033.bkStar`: structured group matrix ring element $v^*$ and its
  associated matrices and codes $\sigma_k^*(v), C_k^*(v), \tau_k^*(v), B_k^*(v)$.
* `Papers.arxiv_2108_02033.reversible_of_leftIdeal_groupMatrixRing`,
  `Papers.arxiv_2108_02033.ckStar_reversible`: Theorem 3.1.
* `Papers.arxiv_2108_02033.reverseWord_row_tauKStar`,
  `Papers.arxiv_2108_02033.bkStar_reversible`: Theorem 3.2, proving that
  $B_k^*(v)$ is reversible of index $1$.
* `Papers.arxiv_2108_02033.eta_bkStar_reversible`: Theorem 3.3, proving that
  $\eta(B_k^*(v))$ is a reversible DNA code of index $1$.
* `Papers.arxiv_2108_02033.dihedralFixedOrdering`: canonical `IndexTwoInvolutionOrdering` on
  `DihedralGroup p`.
* `Papers.arxiv_2108_02033.dihedralHurleyMatrix_quadrants`,
  `Papers.arxiv_2108_02033.dihedralGeneratorMatrix`,
  `Papers.arxiv_2108_02033.dihedralGeneratorCode_reversible`: block-circulant decomposition
  and row-reversibility of $\mathcal{G} = \tau_k^*(v)$ for dihedral groups.

## Source correspondence

* `main.tex`:
  * Section 3.1 and Eq. (3.1) (lines 232--272): `mkStarElement`, `sigmaKStar`, `ckStar`,
    `tauKStar`, `bkStar`.
  * Theorem 3.1 (lines 290--306):
    `reversible_of_leftIdeal_groupMatrixRing`, `ckStar_reversible`.
  * Theorem 3.2 (lines 310--320): `reverseWord_row_tauKStar`,
    `bkStar_reversible`.
  * Theorem 3.3 (lines 326--329): `eta_bkStar_reversible`.
  * Definition 3.4, Eq. (3.5), and Eq. (3.6) (lines 333--366):
    `dihedralFixedOrdering`, `dihedralHurleyMatrix_quadrants`, `dihedralGeneratorMatrix`,
    `dihedralGeneratorCode_reversible`.

## Formalization Notes

* Line 328: the paper writes $\eta(B_k^*(v))$ in $R^{kn}$ (where $R = \mathbb{F}_4$) as a slight
  abuse of notation for $S_{D_4}^{kn} = \eta(R^{kn})$.
* Lines 353--356: $g_1^{-2} g_1$ and $g_n^{-2} g_1$ in the displayed matrix are typographical
  errors for $g_2^{-1} g_1$ and $g_n^{-1} g_1$.
-/

public section

namespace Papers.arxiv_2108_02033

open Finset Matrix MonoidAlgebra TauCeti

/-! ### Structured Element $v^* \in M_k(R)G$, $\sigma_k^*(v)$, and $B_k^*(v)$ -/

/-- The group matrix ring element $v^* = \sum_{i=0}^{n-1} \sigma(v_{g_i}) g_i \in M_k(R)G$
constructed from a family of group ring elements $v_{g_i} \in R T_i$. -/
@[nolint defsWithUnderscore]
noncomputable def mkStarElement {R G : Type*} [Semiring R] {n k : ℕ}
    (g : Fin n ≃ G) {T : Fin n → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i)) :
    MonoidAlgebra (Matrix (Fin k) (Fin k) R) G :=
  ∑ i : Fin n, MonoidAlgebra.single (g i) (hurleyMatrix (t i) (v i))

theorem mkStarElement_coeff {R G : Type*} [Semiring R] {n k : ℕ}
    (g : Fin n ≃ G) {T : Fin n → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i)) (x : G) :
    (mkStarElement g t v).coeff x =
      hurleyMatrix (t (g.symm x)) (v (g.symm x)) := by
  simp only [mkStarElement, coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  rw [Finset.sum_eq_single (g.symm x)]
  · simp [Finsupp.single_eq_same]
  · intro i _ hi
    have hne : g i ≠ x := fun h => hi (g.symm_apply_eq.mpr h.symm).symm
    exact Finsupp.single_eq_of_ne hne.symm
  · intro h
    exact absurd (Finset.mem_univ (g.symm x)) h

/-- The structured block matrix $\sigma_k^*(v) \in M_n(M_k(R))$. -/
@[nolint defsWithUnderscore]
noncomputable def sigmaKStar {R G : Type*} [Semiring R] [Group G] {n k : ℕ}
    (g : Fin n ≃ G) {T : Fin n → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i)) :
    Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) R) :=
  blockHurleyMatrix g (mkStarElement g t v)

@[simp]
theorem sigmaKStar_apply {R G : Type*} [Semiring R] [Group G] {n k : ℕ}
    (g : Fin n ≃ G) {T : Fin n → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i)) (i j : Fin n) :
    sigmaKStar g t v i j =
      hurleyMatrix (t (g.symm ((g i)⁻¹ * g j))) (v (g.symm ((g i)⁻¹ * g j))) := by
  simp [sigmaKStar, mkStarElement_coeff]

/-- Construction 1: the structured group matrix ring code $C_k^*(v) = \langle \sigma_k^*(v) \rangle$
over $M_k(R)$. -/
@[nolint defsWithUnderscore]
noncomputable def ckStar {R G : Type*} [Semiring R] [Group G] {n k : ℕ}
    (g : Fin n ≃ G) {T : Fin n → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i)) :
    Submodule (Matrix (Fin k) (Fin k) R) (Fin n → Matrix (Fin k) (Fin k) R) :=
  groupMatrixRingCode g (mkStarElement g t v)

/-- Construction 2: the flattened matrix $\tau_k^*(v) \in M_{nk}(R)$. -/
@[nolint defsWithUnderscore]
noncomputable def tauKStar {R G : Type*} [Semiring R] [Group G] {n k : ℕ}
    (g : Fin n ≃ G) {T : Fin n → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i)) :
    Matrix (Fin (n * k)) (Fin (n * k)) R :=
  flatBlockHurleyMatrix g (mkStarElement g t v)

@[simp]
theorem tauKStar_apply {R G : Type*} [Semiring R] [Group G] {n k : ℕ}
    (g : Fin n ≃ G) {T : Fin n → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i))
    (i₁ j₁ : Fin n) (i₂ j₂ : Fin k) :
    tauKStar g t v (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
      let idx := g.symm ((g i₁)⁻¹ * g j₁)
      (v idx).coeff ((t idx i₂)⁻¹ * t idx j₂) := by
  simp only [tauKStar, flatBlockHurleyMatrix_apply, mkStarElement_coeff, hurleyMatrix_apply]

/-- Construction 2: the $R$-linear code $B_k^*(v) = \langle \tau_k^*(v) \rangle \subseteq R^{nk}$.
-/
@[nolint defsWithUnderscore]
noncomputable def bkStar {R G : Type*} [Semiring R] [Group G] {n k : ℕ}
    (g : Fin n ≃ G) {T : Fin n → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i)) :
    LinearCode R (Fin (n * k)) :=
  gkBlockCode g (mkStarElement g t v)

theorem bkStar_def {R G : Type*} [Semiring R] [Group G] {n k : ℕ}
    (g : Fin n ≃ G) {T : Fin n → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i)) :
    bkStar g t v = Submodule.span R (Set.range (tauKStar g t v).row) := by
  unfold bkStar tauKStar
  rw [gkBlockCode_def]

/-! ### Theorem 3.1 -/

/-- Theorem 3.1: under an `IndexTwoInvolutionOrdering` of $G$ of
order $2\ell$, any linear group matrix ring code in $(M_k(R))^{2\ell}$ corresponding via
`groupRingCoordEquiv` to a left ideal $I \subseteq M_k(R)G$ is reversible of index $1$ over
$M_k(R)$. -/
theorem reversible_of_leftIdeal_groupMatrixRing {R G : Type*} [Ring R] [Group G] {ℓ k : ℕ}
    (ord : IndexTwoInvolutionOrdering G ℓ)
    (I : Submodule (MonoidAlgebra (Matrix (Fin k) (Fin k) R) G)
      (MonoidAlgebra (Matrix (Fin k) (Fin k) R) G)) :
    ∀ c : Fin (2 * ℓ) → Matrix (Fin k) (Fin k) R,
      groupRingCoordEquiv (Matrix (Fin k) (Fin k) R) ord.toEquiv c ∈ I →
      groupRingCoordEquiv (Matrix (Fin k) (Fin k) R) ord.toEquiv (reverseWord c) ∈ I :=
  reversible_of_leftIdeal_groupRing ord I

/-- Corollary of Theorem 3.1: $C_k^*(v)$ is reversible of index
$1$ over $M_k(R)$. -/
theorem ckStar_reversible {R G : Type*} [Ring R] [Group G] {ℓ k : ℕ}
    (ordG : IndexTwoInvolutionOrdering G ℓ) {T : Fin (2 * ℓ) → Type*} [∀ i, Group (T i)]
    (t : ∀ i, Fin k ≃ T i) (v : ∀ i, MonoidAlgebra R (T i)) :
    ∀ c ∈ ckStar ordG.toEquiv t v, reverseWord c ∈ ckStar ordG.toEquiv t v := by
  intro c hc
  rw [ckStar, groupMatrixRingCode_def, Submodule.mem_span_range_iff_exists_fun] at hc ⊢
  obtain ⟨a, rfl⟩ := hc
  refine ⟨fun i => a (Fin.rev i), ?_⟩
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (2 * ℓ)))]
  funext j
  simp only [reverseWord_apply, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply,
    Fin.revPerm_apply, Fin.rev_rev, smul_eq_mul, blockHurleyMatrix_apply,
    IndexTwoInvolutionOrdering.toEquiv_rev]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  calc (ordG.β * ordG.toEquiv i)⁻¹ * ordG.toEquiv j
      = (ordG.toEquiv i)⁻¹ * ordG.β⁻¹ * ordG.toEquiv j := by
          rw [_root_.mul_inv_rev]
    _ = (ordG.toEquiv i)⁻¹ * (ordG.β * ordG.toEquiv j) := by
          rw [ordG.β_inv, mul_assoc]

/-! ### Theorem 3.2: Reversibility of $B_k^*(v)$ -/

private theorem finProdFinEquiv_rev {a b : ℕ} (p : Fin a × Fin b) :
    Fin.rev (finProdFinEquiv p) = finProdFinEquiv (Fin.rev p.1, Fin.rev p.2) := by
  ext
  simp only [Fin.val_rev, finProdFinEquiv, Equiv.coe_fn_mk]
  have h1 : p.1.val + 1 ≤ a := p.1.isLt
  have h2 : p.2.val + 1 ≤ b := p.2.isLt
  have hmul : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
  have hlt : p.2.val + b * p.1.val + 1 ≤ a * b := by
    have : p.2.val + b * p.1.val < (p.1.val + 1) * b := by
      have : (p.1.val + 1) * b = b * p.1.val + b := by ring
      omega
    omega
  zify [h1, h2, hlt]
  ring

/-- Key row-reversibility identity for $\tau_k^*(v)$: reversing the row indexed by $(i_0, r_0)$
yields the row indexed by $(\mathrm{rev}\ i_0, \mathrm{rev}\ r_0)$. -/
theorem reverseWord_row_tauKStar {R G : Type*} [Semiring R] [Group G] {ℓ m : ℕ}
    (ordG : IndexTwoInvolutionOrdering G ℓ)
    {T : Fin (2 * ℓ) → Type*} [∀ i, Group (T i)]
    (ordT : ∀ i, IndexTwoInvolutionOrdering (T i) m)
    (v : ∀ i, MonoidAlgebra R (T i)) (i₀ : Fin (2 * ℓ)) (r₀ : Fin (2 * m)) :
    reverseWord ((tauKStar ordG.toEquiv (fun i => (ordT i).toEquiv) v).row
      (finProdFinEquiv (i₀, r₀))) =
    (tauKStar ordG.toEquiv (fun i => (ordT i).toEquiv) v).row
      (finProdFinEquiv (Fin.rev i₀, Fin.rev r₀)) := by
  ext col
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective col
  simp only [reverseWord_apply, Matrix.row_apply, finProdFinEquiv_rev, tauKStar_apply]
  have hg_eq : (ordG.toEquiv i₀)⁻¹ * ordG.toEquiv (Fin.rev j) =
      (ordG.toEquiv (Fin.rev i₀))⁻¹ * ordG.toEquiv j := by
    calc (ordG.toEquiv i₀)⁻¹ * ordG.toEquiv (Fin.rev j)
        = (ordG.toEquiv i₀)⁻¹ * (ordG.β * ordG.toEquiv j) := by
            rw [IndexTwoInvolutionOrdering.toEquiv_rev]
      _ = (ordG.toEquiv i₀)⁻¹ * ((ordG.β)⁻¹ * ordG.toEquiv j) := by
            rw [ordG.β_inv]
      _ = (ordG.β * ordG.toEquiv i₀)⁻¹ * ordG.toEquiv j := by
            rw [_root_.mul_inv_rev, mul_assoc]
      _ = (ordG.toEquiv (Fin.rev i₀))⁻¹ * ordG.toEquiv j := by
            rw [← IndexTwoInvolutionOrdering.toEquiv_rev]
  generalize hidx : ordG.toEquiv.symm ((ordG.toEquiv (Fin.rev i₀))⁻¹ * ordG.toEquiv j) = idx
  have hidx' : ordG.toEquiv.symm ((ordG.toEquiv i₀)⁻¹ * ordG.toEquiv (Fin.rev j)) = idx := by
    rw [hg_eq, hidx]
  rw [hidx']
  congr 1
  calc ((ordT idx).toEquiv r₀)⁻¹ * (ordT idx).toEquiv (Fin.rev c)
      = ((ordT idx).toEquiv r₀)⁻¹ * ((ordT idx).β * (ordT idx).toEquiv c) := by
          rw [IndexTwoInvolutionOrdering.toEquiv_rev]
    _ = ((ordT idx).toEquiv r₀)⁻¹ * (((ordT idx).β)⁻¹ * (ordT idx).toEquiv c) := by
          rw [(ordT idx).β_inv]
    _ = ((ordT idx).β * (ordT idx).toEquiv r₀)⁻¹ * (ordT idx).toEquiv c := by
          rw [_root_.mul_inv_rev, mul_assoc]
    _ = ((ordT idx).toEquiv (Fin.rev r₀))⁻¹ * (ordT idx).toEquiv c := by
          rw [← IndexTwoInvolutionOrdering.toEquiv_rev]

private theorem reverseWord_add_lin {R : Type*} [Semiring R] {n : ℕ} (x y : Fin n → R) :
    reverseWord (x + y) = reverseWord x + reverseWord y := rfl

private theorem reverseWord_smul_lin {R : Type*} [Semiring R] {n : ℕ} (r : R) (x : Fin n → R) :
    reverseWord (r • x) = r • reverseWord x := rfl

/-- Theorem 3.2: under `IndexTwoInvolutionOrdering`s on $G$ of order $2\ell$ and
each $T_i$ of order $2m$, the code $B_k^*(v) \subseteq R^{(2\ell)(2m)}$ is reversible of index
$1$. -/
theorem bkStar_reversible {R G : Type*} [Semiring R] [Group G] {ℓ m : ℕ}
    (ordG : IndexTwoInvolutionOrdering G ℓ)
    {T : Fin (2 * ℓ) → Type*} [∀ i, Group (T i)]
    (ordT : ∀ i, IndexTwoInvolutionOrdering (T i) m)
    (v : ∀ i, MonoidAlgebra R (T i)) :
    ∀ c ∈ bkStar ordG.toEquiv (fun i => (ordT i).toEquiv) v,
      reverseWord c ∈ bkStar ordG.toEquiv (fun i => (ordT i).toEquiv) v := by
  intro c hc
  rw [bkStar_def, Submodule.mem_span_range_iff_exists_fun] at hc ⊢
  obtain ⟨a, rfl⟩ := hc
  let e : Fin ((2 * ℓ) * (2 * m)) ≃ Fin ((2 * ℓ) * (2 * m)) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr Fin.revPerm Fin.revPerm).trans finProdFinEquiv)
  refine ⟨fun idx => a (e.symm idx), ?_⟩
  have hsum : reverseWord (∑ idx, a idx •
      (tauKStar ordG.toEquiv (fun i => (ordT i).toEquiv) v).row idx) =
      ∑ idx, a idx • reverseWord
        ((tauKStar ordG.toEquiv (fun i => (ordT i).toEquiv) v).row idx) := by
    ext j
    simp [reverseWord_apply, Finset.sum_apply]
  rw [hsum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [e.symm_apply_apply]
  congr 1
  obtain ⟨⟨i₀, r₀⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [reverseWord_row_tauKStar]
  congr 1
  simp [e]

/-! ### Theorem 3.3: Reversible DNA Codes from $B_k^*(v)$ -/

/-- Theorem 3.3: over $R = \mathbb{F}_4$, under `IndexTwoInvolutionOrdering`s
on $G$ and $T_1, \dots, T_{2\ell}$, the DNA code $\eta(B_k^*(v)) \subseteq S_{D_4}^{(2\ell)(2m)}$
is reversible of index $1$. -/
theorem eta_bkStar_reversible {G : Type*} [Group G] {ℓ m : ℕ}
    (ordG : IndexTwoInvolutionOrdering G ℓ)
    {T : Fin (2 * ℓ) → Type*} [∀ i, Group (T i)]
    (ordT : ∀ i, IndexTwoInvolutionOrdering (T i) m)
    (v : ∀ i, MonoidAlgebra F4 (T i)) :
    ∀ x ∈ (etaWord ((2 * ℓ) * (2 * m))) ''
        (bkStar ordG.toEquiv (fun i => (ordT i).toEquiv) v : Set (Fin ((2 * ℓ) * (2 * m)) → F4)),
      reverseWord x ∈ (etaWord ((2 * ℓ) * (2 * m))) ''
        (bkStar ordG.toEquiv (fun i => (ordT i).toEquiv) v :
          Set (Fin ((2 * ℓ) * (2 * m)) → F4)) := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨reverseWord c, bkStar_reversible ordG ordT v c hc, ?_⟩
  exact etaWord_reverseWord c

/-! ### Dihedral Group Ordering and Generator Matrix $\mathcal{G}$ -/

/-- The rotation subgroup $\langle r(1) \rangle \le D_{2p}$. -/
@[nolint defsWithUnderscore]
def dihedralRotationSubgroup (p : ℕ) : Subgroup (DihedralGroup p) where
  carrier := Set.range DihedralGroup.r
  one_mem' := ⟨0, DihedralGroup.r_zero⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, (DihedralGroup.r_mul_r i j).symm⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, (DihedralGroup.inv_r i).symm⟩

theorem dihedralRotationSubgroup_index (p : ℕ) [NeZero p] :
    (dihedralRotationSubgroup p).index = 2 := by
  have hmul := Subgroup.index_mul_card (dihedralRotationSubgroup p)
  rw [DihedralGroup.nat_card] at hmul
  have hrot : Nat.card (dihedralRotationSubgroup p) = p := by
    have hbij : Function.Bijective (fun i : ZMod p =>
        (⟨DihedralGroup.r i, ⟨i, rfl⟩⟩ : dihedralRotationSubgroup p)) := by
      constructor
      · intro i j h
        exact DihedralGroup.r.inj (Subtype.mk.inj h)
      · rintro ⟨_, ⟨i, rfl⟩⟩
        exact ⟨i, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, ZMod.card]
  rw [hrot] at hmul
  exact Nat.mul_right_cancel (Nat.pos_of_ne_zero (NeZero.ne p)) hmul

/-- Bijection between `Fin p` and the rotation subgroup of `DihedralGroup p`. -/
@[nolint defsWithUnderscore]
noncomputable def dihedralRotFinEquiv (p : ℕ) [NeZero p] :
    Fin p ≃ dihedralRotationSubgroup p where
  toFun i := ⟨DihedralGroup.r (i.val : ZMod p), ⟨(i.val : ZMod p), rfl⟩⟩
  invFun x := ⟨(Classical.choose x.2).val, ZMod.val_lt _⟩
  left_inv i := by
    ext
    dsimp only
    have hex : ∃ z : ZMod p, DihedralGroup.r z = DihedralGroup.r (i.val : ZMod p) :=
      ⟨(i.val : ZMod p), rfl⟩
    have hz : Classical.choose hex = (i.val : ZMod p) :=
      DihedralGroup.r.inj (Classical.choose_spec hex)
    rw [hz, ZMod.val_natCast_of_lt i.isLt]
  right_inv x := by
    ext
    dsimp only
    simp [Classical.choose_spec x.2]

@[simp]
theorem dihedralRotFinEquiv_apply (p : ℕ) [NeZero p] (i : Fin p) :
    (dihedralRotFinEquiv p i : DihedralGroup p) = DihedralGroup.r (i.val : ZMod p) := by
  unfold dihedralRotFinEquiv
  rfl

/-- Definition 3.4 (Eq. (3.5)): the canonical `IndexTwoInvolutionOrdering` on
$D_{2p}$ listing $\{e, a, a^2, \dots, a^{p-1}, ba^{p-1}, ba^{p-2}, \dots, ba, b\}$. -/
@[nolint defsWithUnderscore]
noncomputable def dihedralFixedOrdering (p : ℕ) [NeZero p] :
    IndexTwoInvolutionOrdering (DihedralGroup p) p where
  H := dihedralRotationSubgroup p
  index_H := dihedralRotationSubgroup_index p
  β := DihedralGroup.sr 0
  β_not_mem := by
    rintro ⟨i, hi⟩
    cases hi
  β_inv := DihedralGroup.inv_sr 0
  h := dihedralRotFinEquiv p
  h_zero := by
    ext
    simp [DihedralGroup.r_zero]

theorem dihedralFixedOrdering_toEquiv_lt (p : ℕ) [NeZero p] (i : Fin (2 * p)) (hi : i.val < p) :
    (dihedralFixedOrdering p).toEquiv i = DihedralGroup.r (i.val : ZMod p) := by
  simp only [IndexTwoInvolutionOrdering.toEquiv_apply, IndexTwoInvolutionOrdering.toFun_lt _ hi,
    dihedralFixedOrdering, dihedralRotFinEquiv_apply]

theorem dihedralFixedOrdering_toEquiv_ge (p : ℕ) [NeZero p] (i : Fin (2 * p)) (hi : ¬ i.val < p) :
    (dihedralFixedOrdering p).toEquiv i =
      DihedralGroup.sr ((2 * p - 1 - i.val : ℕ) : ZMod p) := by
  simp only [IndexTwoInvolutionOrdering.toEquiv_apply, IndexTwoInvolutionOrdering.toFun_ge _ hi,
    dihedralFixedOrdering, dihedralRotFinEquiv_apply, DihedralGroup.sr_mul_r, zero_add]

/-- Block-circulant decomposition of $\sigma(w)$ over $D_{2m}$: its four $m \times m$ quadrants
are $A$, $B$, $B^T$, and $A^T$ where $A$ and $B$ are right-shifted circulants. -/
theorem dihedralHurleyMatrix_quadrants {R : Type*} [Semiring R] (m : ℕ) [NeZero m]
    (w : MonoidAlgebra R (DihedralGroup m)) (r c : Fin m) :
    let σ := hurleyMatrix (dihedralFixedOrdering m).toEquiv w
    let a : ZMod m → R := fun u => w.coeff (DihedralGroup.r u)
    let b : ZMod m → R := fun u => w.coeff (DihedralGroup.sr (m - 1 - u))
    let rTop : Fin (2 * m) := ⟨r.val, by omega⟩
    let rBot : Fin (2 * m) := ⟨m + r.val, by omega⟩
    let cLeft : Fin (2 * m) := ⟨c.val, by omega⟩
    let cRight : Fin (2 * m) := ⟨m + c.val, by omega⟩
    σ rTop cLeft = rightCirculant a (r.val : ZMod m) (c.val : ZMod m) ∧
    σ rTop cRight = rightCirculant b (r.val : ZMod m) (c.val : ZMod m) ∧
    σ rBot cLeft = (rightCirculant b)ᵀ (r.val : ZMod m) (c.val : ZMod m) ∧
    σ rBot cRight = (rightCirculant a)ᵀ (r.val : ZMod m) (c.val : ZMod m) := by
  dsimp only
  have hrTop : (dihedralFixedOrdering m).toEquiv ⟨r.val, by omega⟩ =
      DihedralGroup.r (r.val : ZMod m) :=
    dihedralFixedOrdering_toEquiv_lt m ⟨r.val, by omega⟩ r.isLt
  have hcLeft : (dihedralFixedOrdering m).toEquiv ⟨c.val, by omega⟩ =
      DihedralGroup.r (c.val : ZMod m) :=
    dihedralFixedOrdering_toEquiv_lt m ⟨c.val, by omega⟩ c.isLt
  have hrBot : (dihedralFixedOrdering m).toEquiv ⟨m + r.val, by omega⟩ =
      DihedralGroup.sr ((m - 1 - r.val : ℕ) : ZMod m) := by
    rw [dihedralFixedOrdering_toEquiv_ge m ⟨m + r.val, by omega⟩ (by dsimp; omega)]
    congr 2
    dsimp
    omega
  have hcRight : (dihedralFixedOrdering m).toEquiv ⟨m + c.val, by omega⟩ =
      DihedralGroup.sr ((m - 1 - c.val : ℕ) : ZMod m) := by
    rw [dihedralFixedOrdering_toEquiv_ge m ⟨m + c.val, by omega⟩ (by dsimp; omega)]
    congr 2
    dsimp
    omega
  have hcast : ∀ x : Fin m,
      ((m - 1 - x.val : ℕ) : ZMod m) = (m : ZMod m) - 1 - (x.val : ZMod m) := by
    intro x
    have hx : x.val ≤ m - 1 := by omega
    rw [Nat.cast_sub hx, Nat.cast_sub (Nat.one_le_of_lt x.isLt), Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hurleyMatrix_apply, hrTop, hcLeft, DihedralGroup.inv_r, DihedralGroup.r_mul_r,
      rightCirculant_apply]
    congr 2
    ring
  · simp only [hurleyMatrix_apply, hrTop, hcRight, DihedralGroup.inv_r, DihedralGroup.r_mul_sr,
      rightCirculant_apply, hcast]
    congr 2
    ring
  · simp only [hurleyMatrix_apply, hrBot, hcLeft, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r,
      Matrix.transpose_apply, rightCirculant_apply, hcast]
    congr 2
    ring
  · simp only [hurleyMatrix_apply, hrBot, hcRight, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr,
      Matrix.transpose_apply, rightCirculant_apply, hcast]
    congr 2
    ring

/-- The dihedral generator matrix $\mathcal{G} = \tau_{2m}^*(v)$ constructed from $G = D_{2\ell}$
and $T = D_{2m}$. -/
@[nolint defsWithUnderscore]
noncomputable def dihedralGeneratorMatrix {R : Type*} [Semiring R] (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (v : Fin (2 * ℓ) → MonoidAlgebra R (DihedralGroup m)) :
    Matrix (Fin ((2 * ℓ) * (2 * m))) (Fin ((2 * ℓ) * (2 * m))) R :=
  tauKStar (dihedralFixedOrdering ℓ).toEquiv (fun _ => (dihedralFixedOrdering m).toEquiv) v

theorem dihedralGeneratorMatrix_def {R : Type*} [Semiring R] (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (v : Fin (2 * ℓ) → MonoidAlgebra R (DihedralGroup m)) :
    dihedralGeneratorMatrix ℓ m v =
      tauKStar (dihedralFixedOrdering ℓ).toEquiv
        (fun _ => (dihedralFixedOrdering m).toEquiv) v := by
  unfold dihedralGeneratorMatrix
  rfl

/-- Reversibility of the code $\langle \mathcal{G} \rangle$ generated by the dihedral matrix
$\mathcal{G} = \tau_{2m}^*(v)$. -/
theorem dihedralGeneratorCode_reversible {R : Type*} [Semiring R] (ℓ m : ℕ) [NeZero ℓ] [NeZero m]
    (v : Fin (2 * ℓ) → MonoidAlgebra R (DihedralGroup m)) :
    ∀ c ∈ Submodule.span R (Set.range (dihedralGeneratorMatrix ℓ m v).row),
      reverseWord c ∈ Submodule.span R (Set.range (dihedralGeneratorMatrix ℓ m v).row) := by
  unfold dihedralGeneratorMatrix
  rw [← bkStar_def]
  exact bkStar_reversible (dihedralFixedOrdering ℓ) (fun _ => dihedralFixedOrdering m) v

end Papers.arxiv_2108_02033
