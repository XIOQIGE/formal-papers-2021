module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
   "Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302,
   https://arxiv.org/abs/2109.08302. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
"Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302 (v1),
https://arxiv.org/abs/2109.08302.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08302.RackModel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement

/-!
# Block Vandermonde Invertibility, MDS UER Decoding, and Intra-Rack Recovery

This module formalizes Lemma 2.2 (``), auxiliary MDS UER error-correcting
decoding, and intra-rack Vandermonde linear recovery for `arXiv:2109.08302v1` (*Rack-Aware MSR
Codes with Multiple Erasure Tolerance* by Jiaojiao Wang, Dabin Zheng, and Shenghua Li).

## Main declarations

* `Papers.arxiv_2109_08302.blockVandermonde`: block Vandermonde matrix `(M_j^i)`.
* `Papers.arxiv_2109_08302.isUnit_blockVandermonde`: Lemma 2.2 — invertibility of a block
  Vandermonde matrix of pairwise commuting matrices with invertible pairwise differences.
* `Papers.arxiv_2109_08302.IsMDSArrayCode.exists_uer_decoder`: UER error-correcting decoder for
  an `(n', k')` MDS array code on any helper subset of size `d' ≥ k' + 2 e_bar`.
* `Papers.arxiv_2109_08302.intraRackLinearRecover`,
  `Papers.arxiv_2109_08302.intraRackLinearRecover_spec`: `F`-linear intra-rack Vandermonde
  recovery of `h` failed host-rack nodes from `h` power-weighted sums and surviving nodes.

## Source correspondence

* `main.tex` (`arXiv:2109.08302v1`): Lemma 2.2
  (``, lines 201–213), MDS error-correction decoding step (Theorem 2.3
  lines 329–332 and Theorem 3.3 lines 505–506), and intra-rack Vandermonde recovery (Eq. (16),
  ``, lines 336–355).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2109_08302

/-! ### 1. Block Vandermonde matrix invertibility (Lemma 2.2) -/

/-- Block Vandermonde matrix associated to `m` square matrices `M : Fin m → Matrix α α F`,
whose `(i, j)` block of size `α × α` is `M j ^ (i : ℕ)`. -/
def blockVandermonde {m : ℕ} {α F : Type*} [Semiring F] [Fintype α] [DecidableEq α]
    (M : Fin m → Matrix α α F) : Matrix (Fin m × α) (Fin m × α) F :=
  Matrix.of fun p q ↦ (M q.1 ^ (p.1 : ℕ)) p.2 q.2

/-- Defining equation for `blockVandermonde`. -/
theorem blockVandermonde_def {m : ℕ} {α F : Type*} [Semiring F] [Fintype α] [DecidableEq α]
    (M : Fin m → Matrix α α F) :
    blockVandermonde M = Matrix.of fun p q ↦ (M q.1 ^ (p.1 : ℕ)) p.2 q.2 := by rfl

/-- Entrywise evaluation of `blockVandermonde`. -/
@[simp, grind =]
theorem blockVandermonde_apply {m : ℕ} {α F : Type*} [Semiring F] [Fintype α] [DecidableEq α]
    (M : Fin m → Matrix α α F) (p q : Fin m × α) :
    blockVandermonde M p q = (M q.1 ^ (p.1 : ℕ)) p.2 q.2 := by rfl

/-- Evaluation of `(blockVandermonde M) *ᵥ x` at `(t, a) : Fin m × α` as the `a`-th coordinate of
`∑ j : Fin m, (M j ^ (t : ℕ)) *ᵥ (fun b ↦ x (j, b))`. -/
theorem blockVandermonde_mulVec_apply {m : ℕ} {α F : Type*} [Semiring F]
    [Fintype α] [DecidableEq α]
    (M : Fin m → Matrix α α F) (x : Fin m × α → F) (p : Fin m × α) :
    (blockVandermonde M *ᵥ x) p =
      (∑ j : Fin m, (M j ^ (p.1 : ℕ)) *ᵥ (fun b ↦ x (j, b))) p.2 := by
  simp only [Matrix.mulVec, dotProduct, blockVandermonde_apply]
  rw [Fintype.sum_prod_type, Finset.sum_apply]
  rfl

/-- If a finite family of pairwise commuting square matrices `M : ι → Matrix α α F` over a ring `F`
has invertible pairwise differences `IsUnit (M i - M j)` for all distinct `i, j ∈ S`, then any
family of vectors `v : ι → (α → F)` satisfying `∑ j ∈ S, (M j ^ t) *ᵥ (v j) = 0` for all
`0 ≤ t < S.card` vanishes identically on `S`. -/
theorem eq_zero_of_commute_of_isUnit_sub_of_sum_pow_mulVec_eq_zero
    {ι α F : Type*} [Ring F] [Fintype α] [DecidableEq α]
    (S : Finset ι) (M : ι → Matrix α α F) (v : ι → (α → F))
    (hcomm : ∀ i ∈ S, ∀ j ∈ S, M i * M j = M j * M i)
    (hunit : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (M i - M j))
    (hsum : ∀ t < S.card, ∑ j ∈ S, (M j ^ t) *ᵥ (v j) = 0) :
    ∀ j ∈ S, v j = 0 := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty =>
    intro j hj
    exact absurd hj (Finset.notMem_empty j)
  | @insert i₀ S hi₀ ih =>
    have hcard : (insert i₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hi₀
    let v' : ι → (α → F) := fun j ↦ (M j - M i₀) *ᵥ (v j)
    have hsum' : ∀ t < S.card, ∑ j ∈ S, (M j ^ t) *ᵥ (v' j) = 0 := by
      intro t ht
      have h0 := hsum t (by omega)
      have h1 := hsum (t + 1) (by omega)
      have hsub :
          ∑ j ∈ insert i₀ S, (M j ^ (t + 1)) *ᵥ (v j) -
            M i₀ *ᵥ (∑ j ∈ insert i₀ S, (M j ^ t) *ᵥ (v j)) = 0 := by
        rw [h1, h0, Matrix.mulVec_zero, sub_self]
      rw [Matrix.mulVec_sum, ← Finset.sum_sub_distrib] at hsub
      have hterm : ∀ j ∈ insert i₀ S,
          (M j ^ (t + 1)) *ᵥ (v j) - M i₀ *ᵥ ((M j ^ t) *ᵥ (v j)) = (M j ^ t) *ᵥ (v' j) := by
        intro j hj
        have hcj : Commute (M j) (M i₀) :=
          hcomm j hj i₀ (Finset.mem_insert_self i₀ S)
        have hpow_comm : M j ^ t * M i₀ = M i₀ * M j ^ t := hcj.pow_left t
        calc
          (M j ^ (t + 1)) *ᵥ (v j) - M i₀ *ᵥ ((M j ^ t) *ᵥ (v j))
              = (M j ^ t * M j) *ᵥ (v j) - (M i₀ * M j ^ t) *ᵥ (v j) := by
                rw [pow_succ, Matrix.mulVec_mulVec]
          _ = (M j ^ t * M j) *ᵥ (v j) - (M j ^ t * M i₀) *ᵥ (v j) := by
                rw [hpow_comm]
          _ = (M j ^ t * (M j - M i₀)) *ᵥ (v j) := by
                rw [← Matrix.sub_mulVec, mul_sub]
          _ = (M j ^ t) *ᵥ (v' j) := by
                rw [Matrix.mulVec_mulVec]
      have hsum_ins : ∑ j ∈ insert i₀ S, (M j ^ t) *ᵥ (v' j) = 0 := by
        rw [← hsub]
        exact (Finset.sum_congr rfl hterm).symm
      rw [Finset.sum_insert hi₀] at hsum_ins
      have hi₀_zero : (M i₀ ^ t) *ᵥ (v' i₀) = 0 := by
        simp [v', sub_self, Matrix.zero_mulVec, Matrix.mulVec_zero]
      rw [hi₀_zero, zero_add] at hsum_ins
      exact hsum_ins
    have hv'_zero : ∀ j ∈ S, v' j = 0 :=
      ih v'
        (fun i hi j hj ↦ hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi j hj ↦ hunit i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        hsum'
    have hv_S : ∀ j ∈ S, v j = 0 := by
      intro j hj
      have hj_ne : j ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hj)
      obtain ⟨u, hu⟩ := hunit j (Finset.mem_insert_of_mem hj) i₀ (Finset.mem_insert_self i₀ S) hj_ne
      have hv'j : (M j - M i₀) *ᵥ (v j) = 0 := hv'_zero j hj
      calc
        v j = (1 : Matrix α α F) *ᵥ (v j) := (Matrix.one_mulVec (v j)).symm
        _ = (↑u⁻¹ * (M j - M i₀)) *ᵥ (v j) := by rw [← hu, Units.inv_mul]
        _ = ↑u⁻¹ *ᵥ ((M j - M i₀) *ᵥ (v j)) := (Matrix.mulVec_mulVec (v j) _ _).symm
        _ = 0 := by rw [hv'j, Matrix.mulVec_zero]
    have hv_i₀ : v i₀ = 0 := by
      have h0 := hsum 0 (by omega)
      rw [Finset.sum_insert hi₀, pow_zero, Matrix.one_mulVec] at h0
      have hrest : ∑ j ∈ S, (M j ^ 0) *ᵥ (v j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hv_S j hj, Matrix.mulVec_zero]
      rw [hrest, add_zero] at h0
      exact h0
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact hv_i₀
    · exact hv_S j hjS

/-- Multiplication by `blockVandermonde M` is injective when the blocks `M i` commute pairwise and
have invertible pairwise differences `IsUnit (M i - M j)` for `i ≠ j`. -/
theorem injective_blockVandermonde_mulVecLin
    {m : ℕ} {α F : Type*} [CommRing F] [Fintype α] [DecidableEq α]
    (M : Fin m → Matrix α α F)
    (hcomm : ∀ i j, M i * M j = M j * M i)
    (hunit : ∀ i j, i ≠ j → IsUnit (M i - M j)) :
    Function.Injective (blockVandermonde M).mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let v : Fin m → (α → F) := fun j b ↦ x (j, b)
  have hsum : ∀ t < (Finset.univ : Finset (Fin m)).card,
      ∑ j ∈ (Finset.univ : Finset (Fin m)), (M j ^ t) *ᵥ (v j) = 0 := by
    intro t ht
    rw [Finset.card_univ, Fintype.card_fin] at ht
    ext a
    have hpa := congrFun hx (⟨t, ht⟩, a)
    rw [Matrix.mulVecLin_apply, blockVandermonde_mulVec_apply] at hpa
    exact hpa
  have hv0 := eq_zero_of_commute_of_isUnit_sub_of_sum_pow_mulVec_eq_zero
    (Finset.univ : Finset (Fin m)) M v
    (fun i _ j _ ↦ hcomm i j)
    (fun i _ j _ ↦ hunit i j)
    hsum
  ext ⟨j, a⟩
  exact congrFun (hv0 j (Finset.mem_univ j)) a

/-- Multiplication by `blockVandermonde M` over a field is bijective when the blocks `M i` commute
pairwise and have invertible pairwise differences. -/
theorem bijective_blockVandermonde_mulVecLin
    {m : ℕ} {α F : Type*} [Field F] [Fintype α] [DecidableEq α]
    (M : Fin m → Matrix α α F)
    (hcomm : ∀ i j, M i * M j = M j * M i)
    (hunit : ∀ i j, i ≠ j → IsUnit (M i - M j)) :
    Function.Bijective (blockVandermonde M).mulVecLin := by
  have hinj := injective_blockVandermonde_mulVecLin M hcomm hunit
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Block Vandermonde Invertibility** (Lemma 2.2): for square matrices
`M : Fin m → Matrix α α F` over a field `F`, if `M i * M j = M j * M i` for all `i, j` and
`IsUnit (M i - M j)` for all `i ≠ j`, then `blockVandermonde M` is invertible. -/
theorem isUnit_blockVandermonde
    {m : ℕ} {α F : Type*} [Field F] [Fintype α] [DecidableEq α]
    (M : Fin m → Matrix α α F)
    (hcomm : ∀ i j, M i * M j = M j * M i)
    (hunit : ∀ i j, i ≠ j → IsUnit (M i - M j)) :
    IsUnit (blockVandermonde M) := by
  have hbij := bijective_blockVandermonde_mulVecLin M hcomm hunit
  choose invVec hinvVec using fun q : Fin m × α ↦ hbij.2 (Pi.single q 1)
  let R : Matrix (Fin m × α) (Fin m × α) F := Matrix.of fun p q ↦ invVec q p
  have hmul : blockVandermonde M * R = 1 := by
    ext p q
    have hq := congrFun (hinvVec q) p
    simpa [R, Matrix.mulVecLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.one_apply, Pi.single_apply, eq_comm] using hq
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (blockVandermonde M).det * R.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-! ### 2. Auxiliary MDS error-correction decoder and intra-rack Vandermonde linear recovery -/

/-- Two codewords of an `(n', k')` MDS array code that agree on a subset `H` of at least `k'`
nodes are equal. -/
theorem IsMDSArrayCode.eq_of_agree_on_subset {F ι β : Type*} [Field F] [Fintype ι]
    {C_aux : TauCeti.LinearArrayCode F ι β} {k' : ℕ}
    (hmds : TauCeti.IsMDSArrayCode C_aux k')
    {y₁ y₂ : ι → β → F} (hy₁ : y₁ ∈ C_aux) (hy₂ : y₂ ∈ C_aux)
    {H : Set ι} (hH : k' ≤ H.ncard) (hagree : ∀ i ∈ H, y₁ i = y₂ i) :
    y₁ = y₂ := by
  obtain ⟨s, hsH, hs_card⟩ := Set.exists_subset_card_eq hH
  have heq : (⟨y₁, hy₁⟩ : C_aux) = ⟨y₂, hy₂⟩ :=
    (hmds.bijective_restrict hs_card).1 <| by
      ext i b
      exact congrFun (hagree i.1 (hsH i.2)) b
  exact congrArg Subtype.val heq

/-- Uniqueness of UER decoding on a helper subset `D` of size `d' ≥ k' + 2 * e_bar` in an
`(n', k')` MDS array code: if two codewords `y₁, y₂ ∈ C_aux` yield the same received helper vector
on `D` after adding errors `err₁, err₂` of support size at most `e_bar`, then `y₁ = y₂`. -/
theorem IsMDSArrayCode.eq_of_add_err_eq {F ι β : Type*} [Field F] [Fintype ι]
    {C_aux : TauCeti.LinearArrayCode F ι β} {k' d' e_bar : ℕ}
    (hmds : TauCeti.IsMDSArrayCode C_aux k')
    {D : Set ι} (hD : D.ncard = d') (hke : k' + 2 * e_bar ≤ d')
    {y₁ y₂ : ι → β → F} (hy₁ : y₁ ∈ C_aux) (hy₂ : y₂ ∈ C_aux)
    {err₁ err₂ : D → β → F}
    (herr₁ : (Function.support err₁).ncard ≤ e_bar)
    (herr₂ : (Function.support err₂).ncard ≤ e_bar)
    (hrec : (fun i : D ↦ y₁ i.1 + err₁ i) = (fun i : D ↦ y₂ i.1 + err₂ i)) :
    y₁ = y₂ := by
  let E : Set ι := Subtype.val '' (Function.support err₁ ∪ Function.support err₂)
  have hED : E ⊆ D := by
    rintro _ ⟨i, -, rfl⟩
    exact i.2
  have hE_le : E.ncard ≤ 2 * e_bar := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    have hunion := Set.ncard_union_le (Function.support err₁) (Function.support err₂)
    omega
  let H : Set ι := D \ E
  have hH_card : k' ≤ H.ncard := by
    have hdisj : Disjoint H E := disjoint_sdiff_self_left
    have hsum := Set.ncard_union_eq hdisj
    rw [Set.sdiff_union_of_subset hED, hD] at hsum
    omega
  refine IsMDSArrayCode.eq_of_agree_on_subset hmds hy₁ hy₂ hH_card fun i hiH ↦ ?_
  have hiD : i ∈ D := hiH.1
  have hiE : i ∉ E := hiH.2
  have h1 : err₁ ⟨i, hiD⟩ = 0 := by
    by_contra hne
    exact hiE ⟨⟨i, hiD⟩, Or.inl hne, rfl⟩
  have h2 : err₂ ⟨i, hiD⟩ = 0 := by
    by_contra hne
    exact hiE ⟨⟨i, hiD⟩, Or.inr hne, rfl⟩
  have hi_eq := congrFun hrec ⟨i, hiD⟩
  simpa [h1, h2] using hi_eq

/-- Existence of an error-correcting decoder for an `(n', k')` MDS array code restricted to any
helper subset `D` of size `d' ≥ k' + 2 * e_bar`, recovering the full codeword `y ∈ C_aux` whenever
at most `e_bar` helper coordinates in `D` are corrupted. -/
theorem IsMDSArrayCode.exists_uer_decoder {F ι β : Type*} [Field F] [Fintype ι]
    {C_aux : TauCeti.LinearArrayCode F ι β} {k' d' e_bar : ℕ}
    (hmds : TauCeti.IsMDSArrayCode C_aux k')
    {D : Set ι} (hD : D.ncard = d') (hke : k' + 2 * e_bar ≤ d') :
    ∃ decode : (D → β → F) → (ι → β → F),
      ∀ y ∈ C_aux, ∀ err : D → β → F,
        (Function.support err).ncard ≤ e_bar →
        decode (fun i : D ↦ y i.1 + err i) = y := by
  classical
  let decode : (D → β → F) → (ι → β → F) := fun r ↦
    if h : ∃ y ∈ C_aux, ∃ err : D → β → F,
        (Function.support err).ncard ≤ e_bar ∧ (fun i : D ↦ y i.1 + err i) = r then
      h.choose
    else 0
  refine ⟨decode, fun y hy err herr ↦ ?_⟩
  have hex : ∃ y' ∈ C_aux, ∃ err' : D → β → F,
      (Function.support err').ncard ≤ e_bar ∧
      (fun i : D ↦ y' i.1 + err' i) = (fun i : D ↦ y i.1 + err i) :=
    ⟨y, hy, err, herr, rfl⟩
  dsimp [decode]
  simp only [hex, ↓reduceDIte]
  rcases hex.choose_spec with ⟨hy', err', herr', heq⟩
  exact IsMDSArrayCode.eq_of_add_err_eq hmds hD hke hy' hy herr' herr heq

/-- If `γ` has multiplicative order `u`, then the powers `g ↦ γ ^ (g : ℕ)` on `Fin u` are pairwise
distinct. -/
theorem injective_pow_fin_of_orderOf_eq {M : Type*} [Monoid M] {γ : M} {u : ℕ}
    (hγ : orderOf γ = u) :
    Function.Injective (fun g : Fin u ↦ γ ^ (g : ℕ)) := by
  intro g₁ g₂ heq
  have h1 : (g₁ : ℕ) < orderOf γ := hγ ▸ g₁.2
  have h2 : (g₂ : ℕ) < orderOf γ := hγ ▸ g₂.2
  exact Fin.ext (pow_injOn_Iio_orderOf h1 h2 heq)

/-- Canonical `F`-linear intra-rack Vandermonde recovery map reconstructing the failed node values
`F_fail → V` in a host rack from the `h` power-weighted intra-rack sums
`Δ m = ∑ g : Fin u, (γ ^ (g * m)) • x g` (`0 ≤ m < h`) together with the surviving intra-rack node
values `F_failᶜ → V`. -/
noncomputable def intraRackLinearRecover {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {u h : ℕ}
    (γ : F) (F_fail : Set (Fin u)) (hF_card : F_fail.ncard = h) :
    ((Fin h → V) × (↥F_failᶜ → V)) →ₗ[F] (F_fail → V) :=
  let hcard : @Fintype.card F_fail (Fintype.ofFinite F_fail) = h := by
    rwa [@Set.fintypeCard_eq_ncard _ F_fail (Fintype.ofFinite F_fail)]
  let eF : Fin h ≃ F_fail :=
    (@Fintype.equivFinOfCardEq F_fail (Fintype.ofFinite F_fail) h hcard).symm
  let V_mat : Matrix (Fin h) (Fin h) F :=
    (Matrix.vandermonde (fun a : Fin h ↦ γ ^ ((eF a).1 : ℕ)))ᵀ
  let V_inv : Matrix (Fin h) (Fin h) F := V_mat⁻¹
  { toFun := fun p i ↦
      ∑ m : Fin h, V_inv (eF.symm i) m •
        (p.1 m - ∑ g ∈ (Fintype.ofFinite ↥F_failᶜ).elems,
          (γ ^ ((g.1 : ℕ) * (m : ℕ))) • p.2 g)
    map_add' := fun p q ↦ by
      ext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← smul_add]
      congr 1
      simp only [smul_add, Finset.sum_add_distrib, sub_add_sub_comm]
    map_smul' := fun r p ↦ by
      ext i
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
        Finset.smul_sum, smul_sub, smul_comm r] }

/-- Defining formula for `intraRackLinearRecover`. -/
theorem intraRackLinearRecover_def {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {u h : ℕ}
    (γ : F) (F_fail : Set (Fin u)) (hF_card : F_fail.ncard = h)
    (p : (Fin h → V) × (↥F_failᶜ → V)) (i : F_fail) :
    intraRackLinearRecover γ F_fail hF_card p i =
      let hcard : @Fintype.card F_fail (Fintype.ofFinite F_fail) = h := by
        rwa [@Set.fintypeCard_eq_ncard _ F_fail (Fintype.ofFinite F_fail)]
      let eF : Fin h ≃ F_fail :=
        (@Fintype.equivFinOfCardEq F_fail (Fintype.ofFinite F_fail) h hcard).symm
      let V_mat : Matrix (Fin h) (Fin h) F :=
        (Matrix.vandermonde (fun a : Fin h ↦ γ ^ ((eF a).1 : ℕ)))ᵀ
      ∑ m : Fin h, V_mat⁻¹ (eF.symm i) m •
        (p.1 m - ∑ g ∈ (Fintype.ofFinite ↥F_failᶜ).elems,
          (γ ^ ((g.1 : ℕ) * (m : ℕ))) • p.2 g) := by rfl

/-- **Intra-Rack Vandermonde Linear Recovery**: when `g ↦ γ ^ (g : ℕ)` is injective on `Fin u`,
`intraRackLinearRecover` reconstructs the failed nodes `fun g : F_fail ↦ x g.1` of any host-rack
vector `x : Fin u → V` from the `h` power-weighted syndromes
`fun m : Fin h ↦ ∑ g : Fin u, (γ ^ ((g : ℕ) * (m : ℕ))) • x g` and the surviving nodes
`fun g : ↥F_failᶜ ↦ x g.1`. -/
@[simp]
theorem intraRackLinearRecover_spec {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {u h : ℕ}
    {γ : F} (hγ : Function.Injective (fun g : Fin u ↦ γ ^ (g : ℕ)))
    (F_fail : Set (Fin u)) (hF_card : F_fail.ncard = h) (x : Fin u → V) :
    intraRackLinearRecover γ F_fail hF_card
      (fun m : Fin h ↦ ∑ g : Fin u, (γ ^ ((g : ℕ) * (m : ℕ))) • x g,
       fun g : ↥F_failᶜ ↦ x g.1) =
      fun g : F_fail ↦ x g.1 := by
  classical
  ext i
  rw [intraRackLinearRecover_def]
  have hcard : @Fintype.card F_fail (Fintype.ofFinite F_fail) = h := by
    rwa [@Set.fintypeCard_eq_ncard _ F_fail (Fintype.ofFinite F_fail)]
  let eF : Fin h ≃ F_fail :=
    (@Fintype.equivFinOfCardEq F_fail (Fintype.ofFinite F_fail) h hcard).symm
  let V_mat : Matrix (Fin h) (Fin h) F :=
    (Matrix.vandermonde (fun a : Fin h ↦ γ ^ ((eF a).1 : ℕ)))ᵀ
  change ∑ m : Fin h, V_mat⁻¹ (eF.symm i) m •
      ((∑ g : Fin u, (γ ^ ((g : ℕ) * (m : ℕ))) • x g) -
        ∑ g ∈ (Fintype.ofFinite ↥F_failᶜ).elems, (γ ^ ((g.1 : ℕ) * (m : ℕ))) • x g.1) = x i.1
  have hrhs_eq : ∀ m : Fin h,
      (∑ g : Fin u, (γ ^ ((g : ℕ) * (m : ℕ))) • x g) -
        ∑ g ∈ (Fintype.ofFinite ↥F_failᶜ).elems, (γ ^ ((g.1 : ℕ) * (m : ℕ))) • x g.1 =
      ∑ b : Fin h, V_mat m b • x (eF b).1 := by
    intro m
    let f : Fin u → V := fun g ↦ (γ ^ ((g : ℕ) * (m : ℕ))) • x g
    have hsplit :
        (∑ g : Fin u, f g) =
          (∑ g ∈ (Fintype.ofFinite F_fail).elems, f g.1) +
            (∑ g ∈ (Fintype.ofFinite ↥F_failᶜ).elems, f g.1) := by
      have h1 : (∑ g ∈ (Fintype.ofFinite F_fail).elems, f g.1) =
          ∑ g : Fin u, if g ∈ F_fail then f g else 0 := by
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩)
          (fun g _ ↦ @Fintype.complete F_fail (Fintype.ofFinite F_fail) _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun g _ ↦ ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have h2 : (∑ g ∈ (Fintype.ofFinite ↥F_failᶜ).elems, f g.1) =
          ∑ g : Fin u, if g ∉ F_fail then f g else 0 := by
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩)
          (fun g _ ↦ @Fintype.complete ↥F_failᶜ (Fintype.ofFinite ↥F_failᶜ) _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun g _ ↦ ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hg : g ∈ F_fail <;> simp [hg]
    change (∑ g : Fin u, f g) - (∑ g ∈ (Fintype.ofFinite ↥F_failᶜ).elems, f g.1) = _
    rw [hsplit, add_sub_cancel_right]
    have heF : (∑ g ∈ (Fintype.ofFinite F_fail).elems, f g.1) = ∑ b : Fin h, f (eF b).1 := by
      refine Finset.sum_bij (fun g _ ↦ eF.symm g) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ eF.symm.injective h)
        (fun b _ ↦ ⟨eF b, @Fintype.complete F_fail (Fintype.ofFinite F_fail) _,
          eF.symm_apply_apply b⟩)
        (fun g _ ↦ by simp)
    rw [heF]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [f, V_mat, Matrix.transpose_apply, Matrix.vandermonde_apply, ← pow_mul]
  simp_rw [hrhs_eq, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hsmul_sum : ∀ b : Fin h,
      (∑ m : Fin h, V_mat⁻¹ (eF.symm i) m • (V_mat m b • x (eF b).1)) =
        ((V_mat⁻¹ * V_mat) (eF.symm i) b) • x (eF b).1 := by
    intro b
    simp_rw [smul_smul, ← Finset.sum_smul, Matrix.mul_apply]
  simp_rw [hsmul_sum]
  have hdet : V_mat.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
    intro a _
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    have hab : b ≠ a := ne_of_gt (Finset.mem_Ioi.mp hb)
    refine sub_ne_zero.mpr fun heq ↦ hab ?_
    exact eF.injective (Subtype.ext (hγ heq))
  have hinv_mul : V_mat⁻¹ * V_mat = 1 :=
    Matrix.nonsing_inv_mul V_mat (isUnit_iff_ne_zero.mpr hdet)
  rw [hinv_mul]
  simp [Matrix.one_apply, eF.apply_symm_apply]

end Papers.arxiv_2109_08302
