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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Tactic.Linter.Style
public import Papers.arxiv_2108_02033.DnaCodes
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Right-Shifted Circulants, Group Ring Codes, and Reversibility

This module formalizes Sections 2.2 and 2.3 of Korban, Sahinkaya, and Ustun
(`arXiv:2108.02033v1`). It defines
right-shifted circulant matrices, the Hurley matrix $\sigma(v) \in M_n(R)$ associated to an
element $v \in RG$ of a group ring, group codes $\mathcal{C}(v) = \langle \sigma(v) \rangle$,
reversibility of index $\alpha$, the index-$2$ subgroup and involution group ordering, and the
theorem that any linear $G$-code (left ideal in $RG$) under this
ordering is reversible of index $1$.

## Main declarations

* `Papers.arxiv_2108_02033.rightCirculant`: right-shifted circulant matrix
  $\mathrm{circ}(\alpha_0, \dots, \alpha_{n-1})$ where row $i$ is shifted right by $i$ steps.
* `Papers.arxiv_2108_02033.hurleyMatrix`: Hurley's matrix $\sigma(v)$ with $(i, j)$ entry
  $v(g_i^{-1} g_j)$ for $v \in RG$ and an indexing $g : \mathrm{Fin}\ n \simeq G$.
* `Papers.arxiv_2108_02033.groupCode`: the group code $\mathcal{C}(v) = \langle \sigma(v) \rangle$
  as a `TauCeti.LinearCode R (Fin n)`.
* `Papers.arxiv_2108_02033.groupRingCoordEquiv`,
  `Papers.arxiv_2108_02033.groupCode_iff_mem_span`: identification of $\mathcal{C}(v)$ with
  the principal left ideal $(RG) v \subseteq RG$.
* `Papers.arxiv_2108_02033.IsReversibleOfIndex`: reversibility of index $\alpha$ for codes of
  block length $s \alpha$.
* `Papers.arxiv_2108_02033.IndexTwoInvolutionOrdering`: ordering
  $\{e, h_1, \dots, h_{\ell-1}, \beta h_{\ell-1}, \dots, \beta h_1, \beta\}$ of a group $G$ of
  order $2\ell$ from an index-$2$ subgroup $H$ and an involution $\beta \notin H$.
* `Papers.arxiv_2108_02033.reversible_of_leftIdeal_groupRing`,
  `Papers.arxiv_2108_02033.groupCode_reversible`: reversibility of index $1$ for any left-ideal
  $G$-code and for $\mathcal{C}(v)$ under `IndexTwoInvolutionOrdering`.

## Source correspondence

* `main.tex`:
  * Section 2.2 (lines 94--127): `rightCirculant`,
    `hurleyMatrix`, `groupCode`, `groupCode_iff_mem_span`.
  * Definition 2.1 (lines 133--135): `IsReversibleOfIndex`.
  * Eq. (2.4) (lines 137--142): `IndexTwoInvolutionOrdering`.
  * Theorem 2.2 (lines 145--147): `reversible_of_leftIdeal_groupRing`,
    `groupCode_reversible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_02033

open Finset Matrix MonoidAlgebra TauCeti

/-! ### Right-Shifted Circulant Matrices -/

/-- Right-shifted circulant matrix $\mathrm{circ}(v_0, \dots, v_{n-1})$ over a subtraction monoid
index type, where entry $(i, j)$ is $v(j - i)$ (each row shifts one position to the right
relative to the preceding row). -/
@[nolint defsWithUnderscore]
def rightCirculant {n α : Type*} [Sub n] (v : n → α) : Matrix n n α :=
  (Matrix.circulant v)ᵀ

@[simp]
theorem rightCirculant_apply {n α : Type*} [Sub n] (v : n → α) (i j : n) :
    rightCirculant v i j = v (j - i) := by
  unfold rightCirculant
  rfl

@[simp]
theorem transpose_rightCirculant {n α : Type*} [Sub n] (v : n → α) :
    (rightCirculant v)ᵀ = Matrix.circulant v := by
  unfold rightCirculant
  exact Matrix.transpose_transpose (Matrix.circulant v)

@[simp]
theorem rightCirculant_zero {n α : Type*} [Zero α] [Sub n] :
    rightCirculant (0 : n → α) = 0 := by
  ext i j
  rfl

@[simp]
theorem rightCirculant_add {n α : Type*} [Add α] [Sub n] (v w : n → α) :
    rightCirculant (v + w) = rightCirculant v + rightCirculant w := by
  ext i j
  rfl

/-! ### Hurley Matrix $\sigma(v)$ and Group Codes $\mathcal{C}(v)$ -/

/-- Hurley's matrix $\sigma(v) \in M_n(R)$ for an element $v \in RG$ with respect to a bijection
$g : \mathrm{Fin}\ n \simeq G$, defined by $(\sigma(v))_{i, j} = v(g_i^{-1} g_j)$. -/
@[nolint defsWithUnderscore]
def hurleyMatrix {R G : Type*} [Semiring R] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (v : MonoidAlgebra R G) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => v.coeff ((g i)⁻¹ * g j)

@[simp]
theorem hurleyMatrix_apply {R G : Type*} [Semiring R] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (v : MonoidAlgebra R G) (i j : Fin n) :
    hurleyMatrix g v i j = v.coeff ((g i)⁻¹ * g j) := by
  unfold hurleyMatrix
  rfl

/-- The group code $\mathcal{C}(v) = \langle \sigma(v) \rangle \subseteq R^n$ generated by the rows
of $\sigma(v)$. -/
@[nolint defsWithUnderscore]
def groupCode {R G : Type*} [Semiring R] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (v : MonoidAlgebra R G) : LinearCode R (Fin n) :=
  Submodule.span R (Set.range (hurleyMatrix g v).row)

theorem groupCode_def {R G : Type*} [Semiring R] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (v : MonoidAlgebra R G) :
    groupCode g v = Submodule.span R (Set.range (hurleyMatrix g v).row) := by
  unfold groupCode
  rfl

/-- Over a field, `groupCode` coincides with `Matrix.generatedBy (hurleyMatrix g v)`. -/
theorem groupCode_eq_generatedBy {F G : Type*} [Field F] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (v : MonoidAlgebra F G) :
    groupCode g v = (hurleyMatrix g v).generatedBy := by
  rw [groupCode_def]
  exact (Matrix.generatedBy_eq_span_rows (hurleyMatrix g v)).symm

/-- Linear isomorphism identifying $R^n$ with $RG$ via
$(c_0, \dots, c_{n-1}) \mapsto \sum_i c_i g_i$. -/
@[nolint defsWithUnderscore]
noncomputable def groupRingCoordEquiv (R : Type*) {G : Type*} [Semiring R] {n : ℕ}
    (g : Fin n ≃ G) : (Fin n → R) ≃ₗ[R] MonoidAlgebra R G where
  toFun c := ∑ i : Fin n, MonoidAlgebra.single (g i) (c i)
  invFun w i := w.coeff (g i)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, MonoidAlgebra.smul_single', RingHom.id_apply,
      Finset.smul_sum]
  left_inv c := by
    ext j
    simp only [coeff_sum, coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · exact Finsupp.single_eq_same
    · intro i _ hij
      have hne : g i ≠ g j := fun h => hij (g.injective h)
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  right_inv w := by
    ext x
    simp only [coeff_sum, coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single (g.symm x)]
    · simp [Finsupp.single_eq_same]
    · intro i _ hi
      have hne : g i ≠ x := fun h => hi (g.symm_apply_eq.mpr h.symm).symm
      exact Finsupp.single_eq_of_ne hne.symm
    · intro h
      exact absurd (Finset.mem_univ (g.symm x)) h

@[simp]
theorem groupRingCoordEquiv_apply (R : Type*) {G : Type*} [Semiring R] {n : ℕ}
    (g : Fin n ≃ G) (c : Fin n → R) :
    groupRingCoordEquiv R g c = ∑ i : Fin n, MonoidAlgebra.single (g i) (c i) := by
  unfold groupRingCoordEquiv
  rfl

@[simp]
theorem groupRingCoordEquiv_symm_apply (R : Type*) {G : Type*} [Semiring R] {n : ℕ}
    (g : Fin n ≃ G) (w : MonoidAlgebra R G) (i : Fin n) :
    (groupRingCoordEquiv R g).symm w i = w.coeff (g i) := by
  unfold groupRingCoordEquiv
  rfl

theorem groupRingCoordEquiv_row_hurleyMatrix {R G : Type*} [Semiring R] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (v : MonoidAlgebra R G) (i : Fin n) :
    groupRingCoordEquiv R g ((hurleyMatrix g v).row i) =
      MonoidAlgebra.single (g i) 1 * v := by
  ext x
  simp only [groupRingCoordEquiv_apply, row_apply, hurleyMatrix_apply, coeff_sum, coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, coeff_single_mul_apply, one_mul]
  rw [Finset.sum_eq_single (g.symm x)]
  · simp [Finsupp.single_eq_same]
  · intro j _ hj
    have hne : g j ≠ x := fun h => hj (g.symm_apply_eq.mpr h.symm).symm
    exact Finsupp.single_eq_of_ne hne.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Under `groupRingCoordEquiv R g`, a codeword $c \in R^n$ belongs to $\mathcal{C}(v)$ if and
only if $\sum_i c_i g_i$ lies in the left $RG$-submodule (principal left ideal) generated by $v$. -/
theorem groupCode_iff_mem_span {R G : Type*} [Ring R] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (v : MonoidAlgebra R G) (c : Fin n → R) :
    c ∈ groupCode g v ↔
      groupRingCoordEquiv R g c ∈
        Submodule.span (MonoidAlgebra R G) ({v} : Set (MonoidAlgebra R G)) := by
  have hmem : c ∈ groupCode g v ↔ ∃ a : Fin n → R,
      ∑ i : Fin n, a i • (hurleyMatrix g v).row i = c := by
    rw [groupCode_def, Submodule.mem_span_range_iff_exists_fun]
  rw [hmem, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨∑ i : Fin n, MonoidAlgebra.single (g i) (a i), ?_⟩
    rw [smul_eq_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, groupRingCoordEquiv_row_hurleyMatrix, ← smul_mul_assoc,
      MonoidAlgebra.smul_single']
    simp [mul_one]
  · rintro ⟨u, hu⟩
    rw [smul_eq_mul] at hu
    refine ⟨fun i => u.coeff (g i), ?_⟩
    apply (groupRingCoordEquiv R g).injective
    rw [← hu, map_sum]
    have hu_eq : u = ∑ i : Fin n, MonoidAlgebra.single (g i) (u.coeff (g i)) :=
      ((groupRingCoordEquiv R g).apply_symm_apply u).symm
    conv_rhs => rw [hu_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, groupRingCoordEquiv_row_hurleyMatrix, ← smul_mul_assoc,
      MonoidAlgebra.smul_single']
    simp [mul_one]

/-! ### Reversibility of Index $\alpha$ -/

/-- A code $C \subseteq R^{s \alpha}$ is reversible of index $\alpha$ if reversing the order of the
$s$ blocks of length $\alpha$ preserves membership in $C$. -/
@[nolint defsWithUnderscore]
def IsReversibleOfIndex {R : Type*} {s α : ℕ} (C : Set (Fin (s * α) → R)) : Prop :=
  ∀ c ∈ C, (fun idx : Fin (s * α) =>
    let q := finProdFinEquiv.symm idx
    c (finProdFinEquiv (Fin.rev q.1, q.2))) ∈ C

/-- For index $\alpha = 1$, reversibility of index $1$ coincides with closure under `reverseWord`.
-/
theorem isReversibleOfIndex_one_iff {R : Type*} {s : ℕ} (C : Set (Fin (s * 1) → R)) :
    IsReversibleOfIndex C ↔ ∀ c ∈ C, reverseWord c ∈ C := by
  have hrev_eq : ∀ (c : Fin (s * 1) → R),
      (fun idx : Fin (s * 1) =>
        let q := finProdFinEquiv.symm idx
        c (finProdFinEquiv (Fin.rev q.1, q.2))) = reverseWord c := by
    intro c
    ext idx
    simp only [reverseWord_apply]
    congr 1
    ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.val_rev,
      Fin.divNat, Fin.modNat, mul_one]
    omega
  constructor
  · intro h c hc
    rw [← hrev_eq c]
    exact h c hc
  · intro h c hc
    rw [hrev_eq c]
    exact h c hc

/-! ### Index-2 Subgroup and Involution Ordering -/

/-- Ordering `{e, h_1, ..., h_{ℓ-1}, β h_{ℓ-1}, ..., β h_1, β}` of a group `G` of order `2 * ℓ`
determined by an index-`2` subgroup `H` and an involution `β ∉ H`. -/
structure IndexTwoInvolutionOrdering (G : Type*) [Group G] (ℓ : ℕ) where
  /-- The subgroup $H \le G$ of index $2$. -/
  H : Subgroup G
  /-- Proof that $[G : H] = 2$. -/
  index_H : H.index = 2
  /-- The involution $\beta \notin H$. -/
  β : G
  /-- Proof that $\beta \notin H$. -/
  β_not_mem : β ∉ H
  /-- Proof that $\beta^{-1} = \beta$. -/
  β_inv : β⁻¹ = β
  /-- Enumeration $h_0, h_1, \dots, h_{\ell-1}$ of $H$ with $h_0 = e$. -/
  h : Fin ℓ ≃ H
  /-- Proof that $h_0 = 1$. -/
  h_zero : h ⟨0, Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact Fin.elim0 (h.symm 1)⟩ = 1

namespace IndexTwoInvolutionOrdering

variable {G : Type*} [Group G] {ℓ : ℕ} (ord : IndexTwoInvolutionOrdering G ℓ)

theorem β_mul_β : ord.β * ord.β = 1 := by
  calc ord.β * ord.β = ord.β⁻¹ * ord.β := by rw [ord.β_inv]
    _ = 1 := inv_mul_cancel ord.β

/-- The raw listing function `Fin (2 * ℓ) → G` given by Eq. (2.4). -/
@[nolint defsWithUnderscore]
def toFun (i : Fin (2 * ℓ)) : G :=
  if hi : i.val < ℓ then
    (ord.h ⟨i.val, hi⟩ : G)
  else
    ord.β * (ord.h ⟨2 * ℓ - 1 - i.val, by omega⟩ : G)

theorem toFun_lt {i : Fin (2 * ℓ)} (hi : i.val < ℓ) :
    ord.toFun i = (ord.h ⟨i.val, hi⟩ : G) :=
  dite_eq_left_of_eq_true (eq_true hi)

theorem toFun_ge {i : Fin (2 * ℓ)} (hi : ¬ i.val < ℓ) :
    ord.toFun i = ord.β * (ord.h ⟨2 * ℓ - 1 - i.val, by omega⟩ : G) :=
  dite_eq_right_of_eq_false (eq_false hi)

/-- Key symmetry of the ordering in Eq. (2.4): reversing the index corresponds to left
multiplication by $\beta$. -/
theorem toFun_rev (i : Fin (2 * ℓ)) : ord.toFun (Fin.rev i) = ord.β * ord.toFun i := by
  simp only [toFun, Fin.val_rev]
  by_cases hi : i.val < ℓ
  · have hrev : ¬ (2 * ℓ - (i.val + 1) < ℓ) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hrev), dite_eq_left_of_eq_true (eq_true hi)]
    congr 1
    apply congrArg Subtype.val
    apply congrArg ord.h
    ext
    dsimp
    omega
  · have hrev : 2 * ℓ - (i.val + 1) < ℓ := by omega
    rw [dite_eq_left_of_eq_true (eq_true hrev), dite_eq_right_of_eq_false (eq_false hi)]
    have hidx : (⟨2 * ℓ - (i.val + 1), hrev⟩ : Fin ℓ) =
        ⟨2 * ℓ - 1 - i.val, by omega⟩ := by
      ext
      dsimp
      omega
    rw [hidx, ← mul_assoc, ord.β_mul_β, one_mul]

private theorem mem_or_β_mul_mem (x : G) : x ∈ ord.H ∨ ∃ y : ord.H, ord.β * (y : G) = x := by
  by_cases hx : x ∈ ord.H
  · exact Or.inl hx
  · right
    have hcard : Nat.card (G ⧸ ord.H) = 2 := by
      rw [← Subgroup.index_eq_card, ord.index_H]
    have hfin : Finite (G ⧸ ord.H) := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype (G ⧸ ord.H) := Fintype.ofFinite (G ⧸ ord.H)
    let f : Fin 3 → G ⧸ ord.H := ![QuotientGroup.mk 1, QuotientGroup.mk x, QuotientGroup.mk ord.β]
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hle : Nat.card (Fin 3) ≤ Nat.card (G ⧸ ord.H) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective f hinj
      rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
      omega
    have h1x : (QuotientGroup.mk 1 : G ⧸ ord.H) ≠ QuotientGroup.mk x := by
      intro h
      have hmem : (1 : G)⁻¹ * x ∈ ord.H := QuotientGroup.eq.mp h
      rw [inv_one, one_mul] at hmem
      exact hx hmem
    have h1β : (QuotientGroup.mk 1 : G ⧸ ord.H) ≠ QuotientGroup.mk ord.β := by
      intro h
      have hmem : (1 : G)⁻¹ * ord.β ∈ ord.H := QuotientGroup.eq.mp h
      rw [inv_one, one_mul] at hmem
      exact ord.β_not_mem hmem
    have hxβ : (QuotientGroup.mk x : G ⧸ ord.H) = QuotientGroup.mk ord.β := by
      by_contra hne
      apply hnotinj
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hab ⊢
      · exact absurd hab h1x
      · exact absurd hab h1β
      · exact absurd hab.symm h1x
      · exact absurd hab hne
      · exact absurd hab.symm h1β
      · exact absurd hab.symm hne
    have hmem : x⁻¹ * ord.β ∈ ord.H := QuotientGroup.eq.mp hxβ
    have hmem' : ord.β * x ∈ ord.H := by
      have hinv := ord.H.inv_mem hmem
      simpa [ord.β_inv] using hinv
    refine ⟨⟨ord.β * x, hmem'⟩, ?_⟩
    dsimp only
    rw [← mul_assoc, ord.β_mul_β, one_mul]

theorem toFun_injective : Function.Injective ord.toFun := by
  intro i j hij
  simp only [toFun] at hij
  by_cases hi : i.val < ℓ <;> by_cases hj : j.val < ℓ
  · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)] at hij
    have hsub : ord.h ⟨i.val, hi⟩ = ord.h ⟨j.val, hj⟩ := Subtype.ext hij
    have hfin := ord.h.injective hsub
    exact Fin.ext (Fin.mk.inj hfin)
  · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hj)] at hij
    exfalso
    have hmem1 : (ord.h ⟨i.val, hi⟩ : G) ∈ ord.H := (ord.h ⟨i.val, hi⟩).2
    rw [hij] at hmem1
    have hmem2 : (ord.h ⟨2 * ℓ - 1 - j.val, by omega⟩ : G) ∈ ord.H :=
      (ord.h ⟨2 * ℓ - 1 - j.val, by omega⟩).2
    have hβ : ord.β ∈ ord.H := by
      have hmul := ord.H.mul_mem hmem1 (ord.H.inv_mem hmem2)
      simpa [mul_assoc] using hmul
    exact ord.β_not_mem hβ
  · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_left_of_eq_true (eq_true hj)] at hij
    exfalso
    have hmem1 : (ord.h ⟨j.val, hj⟩ : G) ∈ ord.H := (ord.h ⟨j.val, hj⟩).2
    rw [← hij] at hmem1
    have hmem2 : (ord.h ⟨2 * ℓ - 1 - i.val, by omega⟩ : G) ∈ ord.H :=
      (ord.h ⟨2 * ℓ - 1 - i.val, by omega⟩).2
    have hβ : ord.β ∈ ord.H := by
      have hmul := ord.H.mul_mem hmem1 (ord.H.inv_mem hmem2)
      simpa [mul_assoc] using hmul
    exact ord.β_not_mem hβ
  · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hj)] at hij
    have hcancel := mul_left_cancel hij
    have hsub : ord.h ⟨2 * ℓ - 1 - i.val, by omega⟩ = ord.h ⟨2 * ℓ - 1 - j.val, by omega⟩ :=
      Subtype.ext hcancel
    have hfin := Fin.mk.inj (ord.h.injective hsub)
    ext
    omega

theorem toFun_surjective : Function.Surjective ord.toFun := by
  intro x
  rcases ord.mem_or_β_mul_mem x with hx | ⟨y, hy⟩
  · let idx := ord.h.symm ⟨x, hx⟩
    refine ⟨⟨idx.val, by omega⟩, ?_⟩
    simp only [toFun, dite_eq_left_of_eq_true (eq_true idx.isLt)]
    exact congrArg Subtype.val (ord.h.apply_symm_apply ⟨x, hx⟩)
  · let idx := ord.h.symm y
    refine ⟨⟨2 * ℓ - 1 - idx.val, by omega⟩, ?_⟩
    simp only [toFun]
    have hnot : ¬ (2 * ℓ - 1 - idx.val < ℓ) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    have hfin : (⟨2 * ℓ - 1 - (2 * ℓ - 1 - idx.val), by omega⟩ : Fin ℓ) = idx := by
      ext
      dsimp
      omega
    rw [hfin, ord.h.apply_symm_apply y, hy]

/-- The bijection `Fin (2 * ℓ) ≃ G` given by Eq. (2.4). -/
@[nolint defsWithUnderscore]
noncomputable def toEquiv : Fin (2 * ℓ) ≃ G :=
  Equiv.ofBijective ord.toFun ⟨ord.toFun_injective, ord.toFun_surjective⟩

@[simp]
theorem toEquiv_apply (i : Fin (2 * ℓ)) : ord.toEquiv i = ord.toFun i := by
  unfold toEquiv
  rfl

theorem toEquiv_rev (i : Fin (2 * ℓ)) : ord.toEquiv (Fin.rev i) = ord.β * ord.toEquiv i := by
  rw [toEquiv_apply, toEquiv_apply]
  exact ord.toFun_rev i

end IndexTwoInvolutionOrdering

/-! ### Theorem 2.2: Reversibility of Linear $G$-Codes -/

/-- Theorem 2.2: under an `IndexTwoInvolutionOrdering` of $G$ of order $2\ell$,
any linear $G$-code $C \subseteq R^{2\ell}$ corresponding via `groupRingCoordEquiv` to a left
ideal $I \subseteq RG$ is reversible of index $1$. -/
theorem reversible_of_leftIdeal_groupRing {R G : Type*} [Ring R] [Group G] {ℓ : ℕ}
    (ord : IndexTwoInvolutionOrdering G ℓ)
    (I : Submodule (MonoidAlgebra R G) (MonoidAlgebra R G)) :
    ∀ c : Fin (2 * ℓ) → R,
      groupRingCoordEquiv R ord.toEquiv c ∈ I →
      groupRingCoordEquiv R ord.toEquiv (reverseWord c) ∈ I := by
  intro c hc
  have hmul : MonoidAlgebra.single ord.β (1 : R) * groupRingCoordEquiv R ord.toEquiv c ∈ I :=
    I.smul_mem (MonoidAlgebra.single ord.β (1 : R)) hc
  have heq : groupRingCoordEquiv R ord.toEquiv (reverseWord c) =
      MonoidAlgebra.single ord.β (1 : R) * groupRingCoordEquiv R ord.toEquiv c := by
    simp only [groupRingCoordEquiv_apply, reverseWord_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, single_mul_single, one_mul]
    rw [IndexTwoInvolutionOrdering.toEquiv_rev]
  rwa [heq]

/-- Corollary of Theorem 2.2: the group code $\mathcal{C}(v)$ under
`IndexTwoInvolutionOrdering` is reversible of index $1$. -/
theorem groupCode_reversible {R G : Type*} [Ring R] [Group G] {ℓ : ℕ}
    (ord : IndexTwoInvolutionOrdering G ℓ) (v : MonoidAlgebra R G) :
    ∀ c ∈ groupCode ord.toEquiv v, reverseWord c ∈ groupCode ord.toEquiv v := by
  intro c hc
  rw [groupCode_iff_mem_span] at hc ⊢
  exact reversible_of_leftIdeal_groupRing ord
    (Submodule.span (MonoidAlgebra R G) ({v} : Set (MonoidAlgebra R G))) c hc

end Papers.arxiv_2108_02033

attribute [nolint defsWithUnderscore]
  Papers.arxiv_2108_02033.IndexTwoInvolutionOrdering.H
  Papers.arxiv_2108_02033.IndexTwoInvolutionOrdering.β
  Papers.arxiv_2108_02033.IndexTwoInvolutionOrdering.h
