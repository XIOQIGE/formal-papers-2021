module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.PfaffianStraightening
public import Papers.arxiv_2112_00792.BideterminantReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Congruence Actions of Elementary and Reversal Matrices on Pfaffians

This module develops the congruence substitution `X ↦ M X Mᵀ` on the polynomial ring
`MvPolynomial (StrictUpper m) S` and proves the exact action of elementary matrices `E_{i,j}(z)`
and the reversal matrix `J_m` on principal sub-Pfaffians over every commutative ring `S`
(including characteristic `2`).
-/

public section

namespace Papers.arxiv_2112_00792

open scoped BigOperators Matrix
open MvPolynomial Matrix

section CongruenceSubstitution

/-! ### 1. Congruence Substitution `X ↦ M X Mᵀ` on Skew-Symmetric Variables -/

/-- Congruence substitution `X ↦ M * X * Mᵀ` on `MvPolynomial (StrictUpper m) S`. -/
@[expose] noncomputable def substCongrMat {S : Type*} [CommRing S] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) S) :
    MvPolynomial (StrictUpper m) S →ₐ[S] MvPolynomial (StrictUpper m) S :=
  let MC : Matrix (Fin m) (Fin m) (MvPolynomial (StrictUpper m) S) := M.map MvPolynomial.C
  MvPolynomial.aeval fun p => (MC * genericSkewMatrix S m * MCᵀ) p.1.1 p.1.2

theorem substCongrMat_genericSkewMatrix {S : Type*} [CommRing S] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) S) :
    (substCongrMat M).mapMatrix (genericSkewMatrix S m) =
      M.map MvPolynomial.C * genericSkewMatrix S m * (M.map MvPolynomial.C)ᵀ := by
  let MC : Matrix (Fin m) (Fin m) (MvPolynomial (StrictUpper m) S) := M.map MvPolynomial.C
  have halt : IsAlternating (MC * genericSkewMatrix S m * MCᵀ) :=
    isAlternating_congruence (genericSkewMatrix_isAlternating S m) MC
  ext a b
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply]
  by_cases hlt : a < b
  · have hX : genericSkewMatrix S m a b = MvPolynomial.X ⟨(a, b), hlt⟩ := by
      simp [genericSkewMatrix_def, hlt]
    rw [hX]; simp [substCongrMat]
  · by_cases hgt : b < a
    · have hX : genericSkewMatrix S m a b = -MvPolynomial.X ⟨(b, a), hgt⟩ := by
        simp [genericSkewMatrix_def, hlt, hgt]
      rw [hX, map_neg]
      have h1 : substCongrMat M (MvPolynomial.X ⟨(b, a), hgt⟩) =
          (MC * genericSkewMatrix S m * MCᵀ) b a := by simp [substCongrMat, MC]
      rw [h1, halt.2 b a, neg_neg]
    · have hab : a = b := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
      subst hab
      rw [(genericSkewMatrix_isAlternating S m).1 a, map_zero, halt.1 a]

theorem substCongrMat_pfaffList {S : Type*} [CommRing S] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) S) (r : List (Fin m)) :
    substCongrMat M (pfaffList (genericSkewMatrix S m) r) =
      pfaffList (M.map MvPolynomial.C * genericSkewMatrix S m * (M.map MvPolynomial.C)ᵀ) r := by
  rw [← substCongrMat_genericSkewMatrix M]
  exact (pfaffList_map (substCongrMat M).toRingHom (genericSkewMatrix S m) r).symm

theorem substCongrMat_comp {S : Type*} [CommRing S] {m : ℕ}
    (M₁ M₂ : Matrix (Fin m) (Fin m) S) (f : MvPolynomial (StrictUpper m) S) :
    substCongrMat M₁ (substCongrMat M₂ f) = substCongrMat (M₂ * M₁) f := by
  let M₂C : Matrix (Fin m) (Fin m) (MvPolynomial (StrictUpper m) S) := M₂.map MvPolynomial.C
  let M₁C : Matrix (Fin m) (Fin m) (MvPolynomial (StrictUpper m) S) := M₁.map MvPolynomial.C
  let M₂₁C : Matrix (Fin m) (Fin m) (MvPolynomial (StrictUpper m) S) :=
    (M₂ * M₁).map MvPolynomial.C
  have h : (substCongrMat M₁).comp (substCongrMat M₂) = substCongrMat (M₂ * M₁) := by
    apply MvPolynomial.algHom_ext
    intro p
    simp only [AlgHom.comp_apply, substCongrMat, MvPolynomial.aeval_X]
    change substCongrMat M₁ ((M₂C * genericSkewMatrix S m * M₂Cᵀ) p.1.1 p.1.2) =
      (M₂₁C * genericSkewMatrix S m * M₂₁Cᵀ) p.1.1 p.1.2
    have hmap : (substCongrMat M₁).mapMatrix (M₂C * genericSkewMatrix S m * M₂Cᵀ) =
        M₂₁C * genericSkewMatrix S m * M₂₁Cᵀ := by
      rw [map_mul, map_mul, substCongrMat_genericSkewMatrix]
      have hM₂ : (substCongrMat M₁).mapMatrix M₂C = M₂C := by ext a b; simp [M₂C]
      have hM₂T : (substCongrMat M₁).mapMatrix M₂Cᵀ = M₂Cᵀ := by ext a b; simp [M₂C]
      rw [hM₂, hM₂T]
      have hmul : M₂₁C = M₂C * M₁C := by
        ext a b
        simp only [M₂₁C, M₂C, M₁C, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      rw [hmul, Matrix.transpose_mul]
      simp only [M₁C, Matrix.mul_assoc]
    exact congrFun (congrFun hmap p.1.1) p.1.2
  exact congrArg (fun φ => φ f) h

end CongruenceSubstitution

section ElementaryCongruence

/-! ### 2. Action of Elementary and Reversal Matrices on Principal Sub-Pfaffians -/

/-- Exact permutation realizing `rowSub i j r` from `Function.update r idx j`, with sign
`rowSubSign i j r`. -/
private theorem exists_perm_rowSub {m : ℕ} {i j : Fin m} (hij : i < j)
    {r : List (Fin m)} (hr : r.Pairwise (· < ·)) (hi : i ∈ r) (hj : j ∉ r)
    {idx : ℕ} (hidx : idx < r.length) (hr_idx : r[idx]'hidx = i) :
    ∃ π : Equiv.Perm (Fin r.length),
      Equiv.Perm.sign π = rowSubSign i j r ∧
      ∀ a : Fin r.length,
        (if π a = ⟨idx, hidx⟩ then j else r[(π a).1]) =
          (rowSub i j r)[a.1]'((length_rowSub i j r).symm ▸ a.2) := by
  have hmono : ∀ (a b : ℕ) (ha : a < r.length) (hb : b < r.length), a < b → r[a] < r[b] :=
    List.pairwise_iff_getElem.1 hr
  let k : ℕ := r.countP fun x => decide (i < x ∧ x < j)
  have hidx_k : idx + k < r.length := by
    have hflt_sub : (r.filter fun x => decide (i < x ∧ x < j)) ⊆ r.drop (idx + 1) := by
      intro x hx
      rw [List.mem_filter] at hx
      have hcond : i < x ∧ x < j := by simpa using hx.2
      rcases List.getElem_of_mem hx.1 with ⟨t, ht, rfl⟩
      have hgt : idx < t := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact lt_irrefl _ (hr_idx ▸ hcond.1)
        · exact not_lt.2 (le_of_lt (hmono t idx ht hidx hlt)) (hr_idx ▸ hcond.1)
      rw [List.mem_iff_getElem]
      exact ⟨t - (idx + 1), by simp; omega, by simp; congr 1; omega⟩
    have hnd_flt : (r.filter fun x => decide (i < x ∧ x < j)).Nodup :=
      (hr.imp ne_of_lt).filter _
    have hle_len : (r.filter fun x => decide (i < x ∧ x < j)).length ≤ (r.drop (idx + 1)).length :=
      calc (r.filter fun x => decide (i < x ∧ x < j)).length
          = (r.filter fun x => decide (i < x ∧ x < j)).toFinset.card :=
            (List.toFinset_card_of_nodup hnd_flt).symm
        _ ≤ (r.drop (idx + 1)).toFinset.card := Finset.card_le_card (fun x hx => by
            simpa using hflt_sub (by simpa using hx))
        _ ≤ (r.drop (idx + 1)).length := List.toFinset_card_le _
    rw [List.length_drop, ← List.countP_eq_length_filter] at hle_len
    change k ≤ r.length - (idx + 1) at hle_len
    omega
  have hbetween : ∀ (t : ℕ) (ht : t < r.length),
      (i < r[t] ∧ r[t] < j) ↔ (idx < t ∧ t ≤ idx + k) := by
    let S := (List.finRange r.length).filter fun t => decide (i < r[t.1] ∧ r[t.1] < j)
    have hS_len : S.length = k := by
      have hof : r = (List.finRange r.length).map (fun t : Fin r.length => r[t.1]) :=
        List.ext_getElem (by simp) (fun _ _ _ => by simp)
      have hmap : r.filter (fun x => decide (i < x ∧ x < j)) =
          S.map (fun t : Fin r.length => r[t.1]) := by
        conv_lhs => rw [hof]
        rw [List.filter_map]; rfl
      have hlen_eq : (r.filter fun x => decide (i < x ∧ x < j)).length = S.length := by
        rw [hmap, List.length_map]
      rw [← hlen_eq, ← List.countP_eq_length_filter]
    have hS_eq : S = (List.finRange k).map fun t => (⟨idx + 1 + t.1, by omega⟩ : Fin r.length) := by
      have hS_pw : S.Pairwise (· < ·) := (List.pairwise_lt_finRange r.length).filter _
      have hcont : ∀ (a : Fin r.length), a ∈ S → ∀ (b : Fin r.length),
          idx < b.1 → b.1 < a.1 → b ∈ S := by
        intro a ha b hgb hba
        rw [List.mem_filter] at ha ⊢
        have ha' : i < r[a.1] ∧ r[a.1] < j := by simpa using ha.2
        refine ⟨List.mem_finRange b, ?_⟩
        have h1 : i < r[b.1] := hr_idx ▸ hmono idx b.1 hidx b.2 hgb
        have h2 : r[b.1] < j := lt_trans (hmono b.1 a.1 b.2 a.2 hba) ha'.2
        simp [h1, h2]
      have hgt_idx : ∀ a ∈ S, idx < a.1 := by
        intro a ha
        rw [List.mem_filter] at ha
        have ha' : i < r[a.1] ∧ r[a.1] < j := by simpa using ha.2
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with hEq | hlt
        · have hra : r[a.1] = i := by simpa [hEq] using hr_idx
          exact lt_irrefl i (hra ▸ ha'.1)
        · exact not_lt.2 (le_of_lt (hmono a.1 idx a.2 hidx hlt)) (hr_idx ▸ ha'.1)
      apply List.ext_getElem (by simp [hS_len])
      intro u hu₁ hu₂
      have hu : u < k := by simp only [List.length_map, List.length_finRange] at hu₂; exact hu₂
      simp only [List.getElem_map, List.getElem_finRange]
      have hmonoS := List.pairwise_iff_getElem.1 hS_pw
      have hge : idx + 1 + u ≤ (S[u]'hu₁).1 := by
        induction u with
        | zero => have := hgt_idx (S[0]'hu₁) (List.getElem_mem _); omega
        | succ u ih =>
          have h1 := ih (by omega) (by simp; omega) (by omega)
          have h2 : (S[u]'(by omega)).1 < (S[u + 1]'hu₁).1 :=
            hmonoS u (u + 1) (by omega) hu₁ (Nat.lt_succ_self u)
          omega
      have hle : (S[u]'hu₁).1 ≤ idx + 1 + u := by
        by_contra hgt; push Not at hgt
        have hsub_all : ∀ t : Fin (u + 1),
            (⟨idx + 1 + t.1, by have := (S[u]'hu₁).2; omega⟩ : Fin r.length) ∈ S := fun t =>
          hcont (S[u]'hu₁) (List.getElem_mem _) _ (by dsimp; omega) (by dsimp; omega)
        have hlt_S : ∀ t : Fin (u + 1),
            (⟨idx + 1 + t.1, by have := (S[u]'hu₁).2; omega⟩ : Fin r.length) < S[u]'hu₁ :=
          fun t => by change idx + 1 + t.1 < (S[u]'hu₁).1; omega
        have hmap_idx : ∀ t : Fin (u + 1), ∃ v : Fin u, S[v.1]'(by omega) =
            (⟨idx + 1 + t.1, by have := (S[u]'hu₁).2; omega⟩ : Fin r.length) := by
          intro t
          rcases List.getElem_of_mem (hsub_all t) with ⟨v, hv, hv_eq⟩
          have hv_lt : v < u := by
            by_contra hv_ge; push Not at hv_ge
            rcases eq_or_lt_of_le hv_ge with rfl | hgtv
            · exact lt_irrefl _ (hv_eq ▸ hlt_S t)
            · exact not_lt.2 (le_of_lt (hmonoS u v hu₁ hv hgtv)) (hv_eq ▸ hlt_S t)
          exact ⟨⟨v, hv_lt⟩, hv_eq⟩
        let g : Fin (u + 1) → Fin u := fun t => Classical.choose (hmap_idx t)
        have hg : ∀ t, S[(g t).1]'(by omega) =
            (⟨idx + 1 + t.1, by have := (S[u]'hu₁).2; omega⟩ : Fin r.length) :=
          fun t => Classical.choose_spec (hmap_idx t)
        have hginj : Function.Injective g := by
          intro t₁ t₂ hEq
          have h1 : (⟨idx + 1 + t₁.1, by have := (S[u]'hu₁).2; omega⟩ : Fin r.length) =
              ⟨idx + 1 + t₂.1, by have := (S[u]'hu₁).2; omega⟩ := by
            have hv : (g t₁).1 = (g t₂).1 := congrArg Fin.val hEq
            have hstep : S[(g t₁).1]'(by omega) = S[(g t₂).1]'(by omega) := by congr 1
            exact (hg t₁).symm.trans (hstep.trans (hg t₂))
          have h2 := congrArg Fin.val h1; dsimp at h2; exact Fin.ext (by omega)
        have := Fintype.card_le_of_injective g hginj
        simp at this
      exact Fin.ext (by dsimp; omega)
    intro t ht
    have hmem_iff : (⟨t, ht⟩ : Fin r.length) ∈ S ↔ i < r[t] ∧ r[t] < j := by simp [S]
    rw [← hmem_iff, hS_eq, List.mem_map]
    constructor
    · rintro ⟨u, _, hu⟩
      have := congrArg Fin.val hu; dsimp at this; omega
    · intro ⟨h1, h2⟩
      exact ⟨⟨t - (idx + 1), by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩
  let shiftR : ∀ d : ℕ, idx + d < r.length → Equiv.Perm (Fin r.length) :=
    Nat.rec (fun _ => 1) fun d ihd hd =>
      ihd (by omega) * Equiv.swap (⟨idx + d, by omega⟩ : Fin r.length) ⟨idx + d + 1, hd⟩
  have hshift_sign : ∀ (d : ℕ) (hd : idx + d < r.length),
      Equiv.Perm.sign (shiftR d hd) = (-1 : ℤˣ) ^ d := by
    intro d
    induction d with
    | zero => intro _; simp [shiftR]
    | succ d ihd =>
      intro hd
      have hne : (⟨idx + d, by omega⟩ : Fin r.length) ≠ ⟨idx + d + 1, hd⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      change Equiv.Perm.sign
        (shiftR d (by omega) *
          Equiv.swap (⟨idx + d, by omega⟩ : Fin r.length) ⟨idx + d + 1, hd⟩) = _
      rw [map_mul, ihd (by omega), Equiv.Perm.sign_swap hne, pow_succ]
  have hshift_val : ∀ (d : ℕ) (hd : idx + d < r.length) (a : Fin r.length),
      (shiftR d hd a).1 =
        if a.1 < idx then a.1
        else if a.1 < idx + d then a.1 + 1
        else if a.1 = idx + d then idx
        else a.1 := by
    intro d
    induction d with
    | zero => intro _ a; change a.1 = _; split_ifs <;> omega
    | succ d ihd =>
      intro hd a
      change (shiftR d (by omega)
        (Equiv.swap (⟨idx + d, by omega⟩ : Fin r.length) ⟨idx + d + 1, hd⟩ a)).1 = _
      rw [ihd (by omega), Equiv.swap_apply_def]
      by_cases h1 : a = ⟨idx + d, by omega⟩
      · simp only [h1, ↓reduceIte]
        have h1' : a.1 = idx + d := congrArg Fin.val h1
        split_ifs <;> omega
      · simp only [h1, ↓reduceIte]
        have h1' : a.1 ≠ idx + d := fun h => h1 (Fin.ext h)
        by_cases h2 : a = ⟨idx + d + 1, hd⟩
        · simp only [h2, ↓reduceIte]
          have h2' : a.1 = idx + d + 1 := congrArg Fin.val h2
          split_ifs <;> omega
        · simp only [h2, ↓reduceIte]
          have h2' : a.1 ≠ idx + d + 1 := fun h => h2 (Fin.ext h)
          split_ifs <;> omega
  let π : Equiv.Perm (Fin r.length) := shiftR k hidx_k
  let f : Fin r.length → Fin m := fun a => if π a = ⟨idx, hidx⟩ then j else r[(π a).1]
  have hf_val : ∀ a : Fin r.length,
      f a = if h1 : a.1 < idx then r[a.1]'(by omega)
            else if h2 : a.1 < idx + k then r[a.1 + 1]'(by omega)
            else if a.1 = idx + k then j
            else r[a.1] := by
    intro a
    have hπv := hshift_val k hidx_k a
    dsimp only [f, π]
    by_cases h1 : a.1 < idx
    · have hπe : (shiftR k hidx_k a).1 = a.1 := by simpa [h1] using hπv
      have hne : shiftR k hidx_k a ≠ ⟨idx, hidx⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [h1, hne, ↓reduceIte, ↓reduceDIte, hπe]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : a.1 < idx + k
      · have hπe : (shiftR k hidx_k a).1 = a.1 + 1 := by simpa [h1, h2] using hπv
        have hne : shiftR k hidx_k a ≠ ⟨idx, hidx⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [h2, hne, ↓reduceIte, ↓reduceDIte, hπe]
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : a.1 = idx + k
        · have hπe : (shiftR k hidx_k a).1 = idx := by simpa [h1, h2, h3] using hπv
          have heq : shiftR k hidx_k a = ⟨idx, hidx⟩ := Fin.ext hπe
          simp only [h3, heq, ↓reduceIte]
        · have hπe : (shiftR k hidx_k a).1 = a.1 := by simpa [h1, h2, h3] using hπv
          have hne : shiftR k hidx_k a ≠ ⟨idx, hidx⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [h3, hne, ↓reduceIte, hπe]
  have hf_mono : StrictMono f := by
    intro a b hab
    rw [hf_val a, hf_val b]
    have hlt_j : ∀ (t : ℕ) (ht : t < r.length), idx < t → t ≤ idx + k → r[t] < j :=
      fun t ht h1 h2 => ((hbetween t ht).2 ⟨h1, h2⟩).2
    have hgt_j : ∀ (t : ℕ) (ht : t < r.length), idx + k < t → j < r[t] := by
      intro t ht hgt
      have h1 : i < r[t] := hr_idx ▸ hmono idx t hidx ht (by omega)
      have hnot : ¬ (i < r[t] ∧ r[t] < j) := fun h => by
        have := (hbetween t ht).1 h; omega
      have hne : r[t] ≠ j := fun h => hj (h ▸ List.getElem_mem _)
      exact lt_of_le_of_ne (not_lt.1 fun hlt => hnot ⟨h1, hlt⟩) hne.symm
    split_ifs with ha1 ha2 ha3 hb1 hb2 hb3 <;> try omega
    · exact hmono a.1 b.1 a.2 b.2 hab
    · exact hmono a.1 (b.1 + 1) a.2 (by omega) (by omega)
    · exact lt_trans (hr_idx ▸ hmono a.1 idx a.2 hidx ha1) hij
    · exact hmono a.1 b.1 a.2 b.2 hab
    · exact hmono (a.1 + 1) (b.1 + 1) (by omega) (by omega) (by omega)
    · exact hlt_j (a.1 + 1) (by omega) (by omega) (by omega)
    · exact lt_trans (hlt_j (a.1 + 1) (by omega) (by omega) (by omega))
        (hgt_j b.1 b.2 (by omega))
    · exact hgt_j b.1 b.2 (by omega)
    · exact hmono a.1 b.1 a.2 b.2 hab
  have hof_eq : List.ofFn f = rowSub i j r := by
    have hof_inc : (List.ofFn f).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.length_ofFn] at ha hb
      simp only [List.getElem_ofFn]
      exact hf_mono (Fin.mk_lt_mk.2 hab)
    have hr'_inc : (rowSub i j r).Pairwise (· < ·) := pairwise_lt_rowSub hr
    have hmem : ∀ x, x ∈ List.ofFn f ↔ x ∈ rowSub i j r := by
      intro x
      rw [List.mem_ofFn, mem_rowSub_of_changed hi hj]
      constructor
      · rintro ⟨a, rfl⟩
        dsimp only [f]
        split_ifs with hEq
        · exact Or.inl rfl
        · right
          refine ⟨List.getElem_mem _, fun hxi => hEq ?_⟩
          have hget : r[(π a).1] = r[idx] := hxi.trans hr_idx.symm
          exact List.nodup_iff_injective_getElem.1 (hr.imp ne_of_lt)
            (a₁ := π a) (a₂ := ⟨idx, hidx⟩) hget
      · rintro (rfl | ⟨hxr, hxi⟩)
        · exact ⟨π.symm ⟨idx, hidx⟩, by simp [f]⟩
        · rcases List.getElem_of_mem hxr with ⟨t, ht, rfl⟩
          refine ⟨π.symm ⟨t, ht⟩, ?_⟩
          have hne : (⟨t, ht⟩ : Fin r.length) ≠ ⟨idx, hidx⟩ := fun h =>
            hxi (by have := congrArg Fin.val h; dsimp at this; subst this; exact hr_idx)
          simp [f, hne]
    have hperm := (List.perm_ext_iff_of_nodup (hof_inc.imp ne_of_lt) (hr'_inc.imp ne_of_lt)).2 hmem
    exact hperm.eq_of_sortedLE
      (List.sortedLE_iff_pairwise.2 (hof_inc.imp le_of_lt))
      (List.sortedLE_iff_pairwise.2 (hr'_inc.imp le_of_lt))
  refine ⟨π, ?_, fun a => ?_⟩
  · rw [hshift_sign k hidx_k]
    simp [rowSubSign_def, hi, hj, k]
  · calc f a = (List.ofFn f)[a.1]'(by simp) :=
          (List.getElem_ofFn (f := f) (i := a.1) (by simp)).symm
      _ = (rowSub i j r)[a.1]'((length_rowSub i j r).symm ▸ a.2) := by simp only [hof_eq]

/-- Helper: entry formula for `elemMat m i j z * A * (elemMat m i j z)ᵀ`. -/
private theorem elemMat_congr_apply {S : Type*} [CommRing S] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) S) (i j : Fin m) (z : S) (a b : Fin m) :
    (elemMat m i j z * A * (elemMat m i j z)ᵀ) a b =
      A a b + (if a = i then z * A j b else 0) + (if b = i then z * A a j else 0) +
        (if a = i ∧ b = i then z * z * A j j else 0) := by
  let E := elemMat m i j z
  have hE_entry : ∀ u v : Fin m, E u v =
      (if u = v then (1 : S) else 0) + (if u = i ∧ v = j then z else 0) := by
    intro u v
    simp only [E, elemMat_def, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    congr 1
    have hiff : (i = u ∧ j = v) ↔ (u = i ∧ v = j) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
    simp only [hiff]
  have hEA : ∀ u v : Fin m, (E * A) u v = A u v + if u = i then z * A j v else 0 := by
    intro u v
    simp only [Matrix.mul_apply, hE_entry]
    have hsplit : ∀ k : Fin m,
        ((if u = k then (1 : S) else 0) + (if u = i ∧ k = j then z else 0)) * A k v =
        (if u = k then A k v else 0) + (if u = i ∧ k = j then z * A k v else 0) := by
      intro k; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single u]
      · simp
      · intro k _ hku; simp [Ne.symm hku]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hui : u = i
      · subst hui
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · simp [hui]
        · intro k _; simp [hui]
  change (E * A * Eᵀ) a b = _
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hE_entry]
  have hsplit : ∀ k : Fin m, (E * A) a k *
      ((if b = k then (1 : S) else 0) + (if b = i ∧ k = j then z else 0)) =
      (if b = k then (E * A) a k else 0) + (if b = i ∧ k = j then (E * A) a k * z else 0) := by
    intro k; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ => hsplit k]
  rw [Finset.sum_add_distrib]
  have hs1 : ∑ k : Fin m, (if b = k then (E * A) a k else 0) = (E * A) a b := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [Ne.symm hkb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 : ∑ k : Fin m, (if b = i ∧ k = j then (E * A) a k * z else 0) =
      if b = i then (E * A) a j * z else 0 := by
    by_cases hbi : b = i
    · subst hbi
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [hbi]
      · intro k _; simp [hbi]
  rw [hs1, hs2, hEA a b, hEA a j]
  by_cases hai : a = i <;> by_cases hbi : b = i <;>
    simp only [hai, hbi, ↓reduceIte, and_self, and_false, false_and] <;> ring

/-- Action of an elementary congruence `E_{i,j}(z) A E_{i,j}(z)ᵀ` (`i < j`) on a principal
sub-Pfaffian `pfaffList A r` for any alternating matrix `A` and strictly increasing row `r`,
over EVERY commutative ring `S` (including characteristic `2`). -/
theorem pfaffList_elemMat_congr {S : Type*} [CommRing S] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) S} (hA : IsAlternating A)
    {i j : Fin m} (hij : i < j) (z : S)
    {r : List (Fin m)} (hr : r.Pairwise (· < ·)) :
    pfaffList (elemMat m i j z * A * (elemMat m i j z)ᵀ) r =
      pfaffList A r +
        if i ∈ r ∧ j ∉ r then
          z * ((rowSubSign i j r : ℤ) : S) * pfaffList A (rowSub i j r)
        else 0 := by
  let E := elemMat m i j z
  by_cases hev : r.length % 2 = 0
  · obtain ⟨h, hr_len⟩ : ∃ h, r.length = 2 * h := ⟨r.length / 2, by omega⟩
    have hr'_len : (rowSub i j r).length = 2 * h := (length_rowSub i j r).trans hr_len
    let f : Fin (2 * h) → Fin m := fun u => r[u.1]'(by omega)
    rw [pfaffList_of_even _ r hr_len, pfaffList_of_even _ r hr_len]
    by_cases hi : i ∈ r
    · by_cases hj : j ∈ r
      · -- Both `i` and `j` are in `r`: congruence on the `2h × 2h` submatrix by `E'_{p,q}(z)`.
        simp only [hi, hj, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        rcases List.getElem_of_mem hi with ⟨p₀, hp₀, hrp⟩
        rcases List.getElem_of_mem hj with ⟨q₀, hq₀, hrq⟩
        let p : Fin (2 * h) := ⟨p₀, by omega⟩
        let q : Fin (2 * h) := ⟨q₀, by omega⟩
        have hpq : p ≠ q := fun hEq => by
          have hv : p₀ = q₀ := congrArg Fin.val hEq
          have : i = j := hrp.symm.trans (by subst hv; exact hrq)
          exact ne_of_lt hij this
        have hfp : f p = i := hrp
        have hfq : f q = j := hrq
        have hfinj : Function.Injective f := fun u v hEq => by
          have := List.nodup_iff_injective_getElem.1 (hr.imp ne_of_lt)
            (a₁ := ⟨u.1, by omega⟩) (a₂ := ⟨v.1, by omega⟩) hEq
          exact Fin.ext (by simpa using congrArg Fin.val this)
        let E' := elemMat (2 * h) p q z
        have hsub : (E * A * Eᵀ).submatrix f f = E' * (A.submatrix f f) * E'ᵀ := by
          ext u v
          simp only [Matrix.submatrix_apply, E, E', elemMat_congr_apply, hfq, hA.1 j, mul_zero]
          have hu_iff : f u = i ↔ u = p :=
            ⟨fun h => hfinj (h.trans hfp.symm), fun h => h ▸ hfp⟩
          have hv_iff : f v = i ↔ v = p :=
            ⟨fun h => hfinj (h.trans hfp.symm), fun h => h ▸ hfp⟩
          simp only [hu_iff, hv_iff, ite_self, add_zero]
        rw [hsub, pfaffian_congruence (isAlternating_submatrix hA f) E',
          det_elemMat hpq z, one_mul]
      · -- `i ∈ r` and `j ∉ r`: expand by canonical perfect matchings!
        simp only [hi, hj, not_false_eq_true, and_self, ↓reduceIte]
        rcases List.getElem_of_mem hi with ⟨idx, hidx, hr_idx⟩
        let idxF : Fin (2 * h) := ⟨idx, by omega⟩
        have hf_idx : f idxF = i := hr_idx
        have hfinj : Function.Injective f := fun u v hEq => by
          have := List.nodup_iff_injective_getElem.1 (hr.imp ne_of_lt)
            (a₁ := ⟨u.1, by omega⟩) (a₂ := ⟨v.1, by omega⟩) hEq
          exact Fin.ext (by simpa using congrArg Fin.val this)
        let f' : Fin (2 * h) → Fin m := fun u => if u = idxF then j else f u
        have hmatch_split : pfaffian h ((E * A * Eᵀ).submatrix f f) =
            pfaffian h (A.submatrix f f) + z * pfaffian h (A.submatrix f' f') := by
          rw [pfaffian_eq_sum_matchings, pfaffian_eq_sum_matchings, pfaffian_eq_sum_matchings,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          let pos : Fin (2 * h) := σ.symm idxF
          let t₀ : Fin h := ⟨pos.1 / 2, by omega⟩
          have hne_t₀ : ∀ t : Fin h, t ≠ t₀ →
              σ ⟨2 * t.1, by omega⟩ ≠ idxF ∧ σ ⟨2 * t.1 + 1, by omega⟩ ≠ idxF := by
            intro t ht
            constructor <;> intro hEq <;> apply ht
            · have hp : (⟨2 * t.1, by omega⟩ : Fin (2 * h)) = pos :=
                σ.injective (by simpa [pos] using hEq)
              have hv := congrArg Fin.val hp; dsimp at hv
              exact Fin.ext (by dsimp [t₀]; omega)
            · have hp : (⟨2 * t.1 + 1, by omega⟩ : Fin (2 * h)) = pos :=
                σ.injective (by simpa [pos] using hEq)
              have hv := congrArg Fin.val hp; dsimp at hv
              exact Fin.ext (by dsimp [t₀]; omega)
          have hpair_ne : ∀ t : Fin h, t ≠ t₀ →
              (E * A * Eᵀ) (f (σ ⟨2 * t.1, by omega⟩)) (f (σ ⟨2 * t.1 + 1, by omega⟩)) =
                A (f (σ ⟨2 * t.1, by omega⟩)) (f (σ ⟨2 * t.1 + 1, by omega⟩)) ∧
              A (f' (σ ⟨2 * t.1, by omega⟩)) (f' (σ ⟨2 * t.1 + 1, by omega⟩)) =
                A (f (σ ⟨2 * t.1, by omega⟩)) (f (σ ⟨2 * t.1 + 1, by omega⟩)) := by
            intro t ht
            obtain ⟨h1, h2⟩ := hne_t₀ t ht
            have hf1 : f (σ ⟨2 * t.1, by omega⟩) ≠ i := fun h => h1 (hfinj (h.trans hf_idx.symm))
            have hf2 : f (σ ⟨2 * t.1 + 1, by omega⟩) ≠ i := fun h =>
              h2 (hfinj (h.trans hf_idx.symm))
            refine ⟨?_, ?_⟩
            · dsimp only [E]; rw [elemMat_congr_apply]; simp [hf1, hf2]
            · simp [f', h1, h2]
          have hpair_t₀ :
              (E * A * Eᵀ) (f (σ ⟨2 * t₀.1, by omega⟩)) (f (σ ⟨2 * t₀.1 + 1, by omega⟩)) =
                A (f (σ ⟨2 * t₀.1, by omega⟩)) (f (σ ⟨2 * t₀.1 + 1, by omega⟩)) +
                z * A (f' (σ ⟨2 * t₀.1, by omega⟩)) (f' (σ ⟨2 * t₀.1 + 1, by omega⟩)) := by
            have hne_pair : σ ⟨2 * t₀.1, by omega⟩ ≠ σ ⟨2 * t₀.1 + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val (σ.injective h); dsimp at this; omega
            by_cases hev_pos : pos.1 % 2 = 0
            · have hpos_eq : (⟨2 * t₀.1, by omega⟩ : Fin (2 * h)) = pos :=
                Fin.ext (by dsimp [t₀]; omega)
              have h1 : σ ⟨2 * t₀.1, by omega⟩ = idxF := by rw [hpos_eq]; simp [pos]
              have h2 : σ ⟨2 * t₀.1 + 1, by omega⟩ ≠ idxF := fun h => hne_pair (h1.trans h.symm)
              have hf1 : f (σ ⟨2 * t₀.1, by omega⟩) = i := h1 ▸ hf_idx
              have hf2 : f (σ ⟨2 * t₀.1 + 1, by omega⟩) ≠ i := fun h =>
                h2 (hfinj (h.trans hf_idx.symm))
              dsimp only [E]; rw [elemMat_congr_apply]
              simp only [hf1, hf2, ↓reduceIte, and_false, add_zero]
              simp only [f', h1, h2, ↓reduceIte]
            · have hpos_eq : (⟨2 * t₀.1 + 1, by omega⟩ : Fin (2 * h)) = pos :=
                Fin.ext (by dsimp [t₀]; omega)
              have h2 : σ ⟨2 * t₀.1 + 1, by omega⟩ = idxF := by rw [hpos_eq]; simp [pos]
              have h1 : σ ⟨2 * t₀.1, by omega⟩ ≠ idxF := fun h => hne_pair (h.trans h2.symm)
              have hf2 : f (σ ⟨2 * t₀.1 + 1, by omega⟩) = i := h2 ▸ hf_idx
              have hf1 : f (σ ⟨2 * t₀.1, by omega⟩) ≠ i := fun h =>
                h1 (hfinj (h.trans hf_idx.symm))
              dsimp only [E]; rw [elemMat_congr_apply]
              simp only [hf1, hf2, ↓reduceIte, false_and, add_zero]
              simp only [f', h1, h2, ↓reduceIte]
          have hprod_eq :
              (∏ t : Fin h,
                ((E * A * Eᵀ).submatrix f f) (σ ⟨2 * t.1, by omega⟩)
                  (σ ⟨2 * t.1 + 1, by omega⟩)) =
              (∏ t : Fin h,
                (A.submatrix f f) (σ ⟨2 * t.1, by omega⟩) (σ ⟨2 * t.1 + 1, by omega⟩)) +
              z * (∏ t : Fin h,
                (A.submatrix f' f') (σ ⟨2 * t.1, by omega⟩) (σ ⟨2 * t.1 + 1, by omega⟩)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)]
            simp only [Matrix.submatrix_apply]
            have hrest1 :
                ∏ t ∈ Finset.univ.erase t₀,
                  (E * A * Eᵀ) (f (σ ⟨2 * t.1, by omega⟩)) (f (σ ⟨2 * t.1 + 1, by omega⟩)) =
                ∏ t ∈ Finset.univ.erase t₀,
                  A (f (σ ⟨2 * t.1, by omega⟩)) (f (σ ⟨2 * t.1 + 1, by omega⟩)) :=
              Finset.prod_congr rfl fun t ht => (hpair_ne t (Finset.ne_of_mem_erase ht)).1
            have hrest2 :
                ∏ t ∈ Finset.univ.erase t₀,
                  A (f' (σ ⟨2 * t.1, by omega⟩)) (f' (σ ⟨2 * t.1 + 1, by omega⟩)) =
                ∏ t ∈ Finset.univ.erase t₀,
                  A (f (σ ⟨2 * t.1, by omega⟩)) (f (σ ⟨2 * t.1 + 1, by omega⟩)) :=
              Finset.prod_congr rfl fun t ht => (hpair_ne t (Finset.ne_of_mem_erase ht)).2
            rw [hpair_t₀, hrest1, hrest2]
            ring
          simp only [matchingProd_def]
          rw [hprod_eq]
          ring
        rw [hmatch_split, pfaffList_of_even _ (rowSub i j r) hr'_len]
        congr 1
        obtain ⟨π, hπ_sign, hπ_apply⟩ := exists_perm_rowSub hij hr hi hj hidx hr_idx
        let e : Fin (2 * h) ≃ Fin r.length := finCongr hr_len.symm
        let π' : Equiv.Perm (Fin (2 * h)) := Equiv.permCongr e.symm π
        have hπ'_sign : Equiv.Perm.sign π' = rowSubSign i j r :=
          (Equiv.Perm.sign_permCongr e.symm π).trans hπ_sign
        have hmat_perm : (A.submatrix f' f').submatrix π' π' =
            A.submatrix (fun u : Fin (2 * h) => (rowSub i j r)[u.1]'(by omega))
              (fun u : Fin (2 * h) => (rowSub i j r)[u.1]'(by omega)) := by
          ext u v
          simp only [Matrix.submatrix_apply]
          have hfu : f' (π' u) = (rowSub i j r)[u.1]'(by omega) := by
            have h1 := hπ_apply (e u)
            have hcond : (π' u = idxF) ↔ (π (e u) = ⟨idx, hidx⟩) := by
              constructor <;> intro hEq
              · apply Fin.ext
                have := congrArg Fin.val hEq
                simpa [π', Equiv.permCongr_apply, e, idxF] using this
              · apply Fin.ext
                have := congrArg Fin.val hEq
                simpa [π', Equiv.permCongr_apply, e, idxF] using this
            dsimp only [f']
            simp only [hcond]
            simpa [π', Equiv.permCongr_apply, e, f] using h1
          have hfv : f' (π' v) = (rowSub i j r)[v.1]'(by omega) := by
            have h1 := hπ_apply (e v)
            have hcond : (π' v = idxF) ↔ (π (e v) = ⟨idx, hidx⟩) := by
              constructor <;> intro hEq
              · apply Fin.ext
                have := congrArg Fin.val hEq
                simpa [π', Equiv.permCongr_apply, e, idxF] using this
              · apply Fin.ext
                have := congrArg Fin.val hEq
                simpa [π', Equiv.permCongr_apply, e, idxF] using this
            dsimp only [f']
            simp only [hcond]
            simpa [π', Equiv.permCongr_apply, e, f] using h1
          rw [hfu, hfv]
        have hpf := pfaffian_submatrix_perm (isAlternating_submatrix hA f') π'
        rw [hmat_perm, hπ'_sign] at hpf
        have hsq : ((rowSubSign i j r : ℤ) : S) * ((rowSubSign i j r : ℤ) : S) = 1 := by
          rw [← Int.cast_mul, ← Units.val_mul]
          have hunit : rowSubSign i j r * rowSubSign i j r = 1 := by
            unfold rowSubSign; split_ifs
            · rw [← pow_add, ← two_mul, pow_mul]; norm_num
            · simp
          rw [hunit]; simp
        have hpf_eq : pfaffian h (A.submatrix f' f') =
            ((rowSubSign i j r : ℤ) : S) *
              pfaffian h (A.submatrix (fun u : Fin (2 * h) => (rowSub i j r)[u.1]'(by omega))
                (fun u : Fin (2 * h) => (rowSub i j r)[u.1]'(by omega))) := by
          calc pfaffian h (A.submatrix f' f')
              = 1 * pfaffian h (A.submatrix f' f') := (one_mul _).symm
            _ = ((rowSubSign i j r : ℤ) : S) *
                (((rowSubSign i j r : ℤ) : S) * pfaffian h (A.submatrix f' f')) := by
                rw [← mul_assoc, hsq, one_mul]
            _ = _ := by rw [← hpf]
        rw [hpf_eq]; ring
    · -- `i ∉ r`: `E * A * Eᵀ` equals `A` on all entries of `r`.
      simp only [hi, false_and, ↓reduceIte, add_zero]
      congr 1
      refine Matrix.ext fun u v => ?_
      simp only [Matrix.submatrix_apply, elemMat_congr_apply]
      have hu : r[u.1]'(by omega) ≠ i := fun h => hi (h ▸ List.getElem_mem _)
      have hv : r[v.1]'(by omega) ≠ i := fun h => hi (h ▸ List.getElem_mem _)
      simp only [hu, hv, ↓reduceIte, false_and, add_zero]
  · have hev' : (rowSub i j r).length % 2 ≠ 0 := by rw [length_rowSub]; exact hev
    simp [pfaffList_def, hev, hev']

/-- Sign of the reversal permutation `revPerm k` equals `revRowSign k = (-1)^(k*(k-1)/2)`. -/
theorem sign_revPerm (k : ℕ) : Equiv.Perm.sign (revPerm k) = revRowSign k := by
  have h :=
    substLeftMat_revMat_rowMinor_revCanon (S := ℤ) (n := k) (m := k) le_rfl (List.finRange k)
  let ev : MvPolynomial (Fin k × Fin k) ℤ →+* ℤ :=
    MvPolynomial.eval fun p : Fin k × Fin k => if p.1 = p.2 then (1 : ℤ) else 0
  have hev_h := congrArg ev h
  simp only [Int.cast_id] at hev_h
  have hRHS : ev (MvPolynomial.C (revRowSign k : ℤ) *
      rowMinor ℤ ((List.finRange k).map fun i => ⟨i.1, i.2⟩) (List.finRange k)) =
      (revRowSign k : ℤ) := by
    rw [map_mul]
    have hC : ev (MvPolynomial.C (revRowSign k : ℤ)) = (revRowSign k : ℤ) := by
      simp [ev]
    have hdet : ev (rowMinor ℤ ((List.finRange k).map fun i => ⟨i.1, i.2⟩) (List.finRange k)) =
        1 := by
      simp only [rowMinor_def]
      have hlen : ((List.finRange k).map fun i : Fin k => (⟨i.1, i.2⟩ : Fin k)).length =
          (List.finRange k).length := by simp
      simp only [hlen, ↓reduceDIte]
      rw [RingHom.map_det]
      have hI : ev.mapMatrix (Matrix.of fun (a b : Fin ((List.finRange k).map
            fun i : Fin k => (⟨i.1, i.2⟩ : Fin k)).length) =>
            MvPolynomial.X (((List.finRange k).map fun i : Fin k => (⟨i.1, i.2⟩ : Fin k))[a],
              (List.finRange k)[Fin.cast hlen b])) = 1 := by
        ext a b
        simp [ev, Matrix.one_apply, Fin.ext_iff]
      rw [hI, Matrix.det_one]
    rw [hC, hdet, mul_one]
  have hLHS : ev (substLeftMat (revMat (S := ℤ) k)
      (rowMinor ℤ ((List.finRange k).map fun i => ⟨k - k + i.1, by omega⟩) (List.finRange k))) =
      (Equiv.Perm.sign (revPerm k) : ℤ) := by
    simp only [rowMinor_def]
    have hlen : ((List.finRange k).map fun i : Fin k => (⟨k - k + i.1, by omega⟩ : Fin k)).length =
        (List.finRange k).length := by simp
    simp only [hlen, ↓reduceDIte]
    rw [AlgHom.map_det, RingHom.map_det]
    let e : Fin ((List.finRange k).map fun i : Fin k => (⟨k - k + i.1, by omega⟩ : Fin k)).length ≃
        Fin k := finCongr (by simp)
    rw [← Matrix.det_reindex_self e]
    have hmat : Matrix.reindex e e (ev.mapMatrix ((substLeftMat (revMat (S := ℤ) k)).mapMatrix
        (Matrix.of fun (a b : Fin ((List.finRange k).map
            fun i : Fin k => (⟨k - k + i.1, by omega⟩ : Fin k)).length) =>
          MvPolynomial.X (((List.finRange k).map fun i : Fin k =>
            (⟨k - k + i.1, by omega⟩ : Fin k))[a], (List.finRange k)[Fin.cast hlen b])))) =
        (1 : Matrix (Fin k) (Fin k) ℤ).submatrix (revPerm k) id := by
      ext a b
      simp only [Matrix.reindex_apply, RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.of_apply, substLeftMat_def, revMat_def,
        Matrix.submatrix_apply, id_eq,
        Matrix.one_apply, revPerm_def, Equiv.coe_fn_mk, ev, MvPolynomial.aeval_X, map_sum, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hterm : ∀ l : Fin k, (if l = Fin.rev (((List.finRange k).map fun i : Fin k =>
            (⟨k - k + i.1, by omega⟩ : Fin k))[e.symm a]) then (1 : ℤ) else 0) *
          (if l = (List.finRange k)[Fin.cast hlen (e.symm b)] then 1 else 0) =
          if l = b then (if l = Fin.rev a then 1 else 0) else 0 := by
        intro l
        have ha : ((List.finRange k).map fun i : Fin k =>
            (⟨k - k + i.1, by omega⟩ : Fin k))[e.symm a] = a := by
          apply Fin.ext; simp [e]
        have hb : (List.finRange k)[Fin.cast hlen (e.symm b)] = b := by
          apply Fin.ext; simp [e]
        rw [ha, hb]
        by_cases hlb : l = b <;> by_cases hla : l = Fin.rev a <;> simp [hlb, hla]
      simp_rw [hterm]
      rw [Finset.sum_eq_single b]
      · simp [eq_comm]
      · intro l _ hlb; simp [hlb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one, Int.cast_id]
  rw [hLHS, hRHS] at hev_h
  exact Units.ext hev_h

/-- Action of `revMat m` by congruence on the reversed canonical row of length `2 * k`. -/
theorem pfaffList_revMat_congr {S : Type*} [CommRing S] {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) S} (hA : IsAlternating A) (hk : 2 * k ≤ m) :
    pfaffList (revMat (S := S) m * A * (revMat (S := S) m)ᵀ)
      ((List.finRange (2 * k)).map fun i => (⟨m - 2 * k + i.1, by omega⟩ : Fin m)) =
      ((revRowSign (2 * k) : ℤ) : S) *
        pfaffList A
          ((List.finRange (2 * k)).map fun i => (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin m)) := by
  let rRev : List (Fin m) := (List.finRange (2 * k)).map fun i => ⟨m - 2 * k + i.1, by omega⟩
  let rCan : List (Fin m) := (List.finRange (2 * k)).map fun i => ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hlen1 : rRev.length = 2 * k := by simp [rRev]
  have hlen2 : rCan.length = 2 * k := by simp [rCan]
  rw [pfaffList_of_even _ rRev hlen1, pfaffList_of_even _ rCan hlen2]
  have hsub : (revMat (S := S) m * A * (revMat (S := S) m)ᵀ).submatrix
      (fun i : Fin (2 * k) => rRev[i.1]'(by omega))
      (fun i : Fin (2 * k) => rRev[i.1]'(by omega)) =
      (A.submatrix (fun i : Fin (2 * k) => rCan[i.1]'(by omega))
        (fun i : Fin (2 * k) => rCan[i.1]'(by omega))).submatrix
        (revPerm (2 * k)) (revPerm (2 * k)) := by
    ext u v
    have hmul : ∀ a b : Fin m, (revMat (S := S) m * A * (revMat (S := S) m)ᵀ) a b =
        A (Fin.rev a) (Fin.rev b) := by
      intro a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, revMat_def, Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.rev b)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (Fin.rev a)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.submatrix_apply]
    rw [hmul]
    have hrev_u : Fin.rev (rRev[u.1]'(by omega)) = rCan[(revPerm (2 * k) u).1]'(by omega) := by
      apply Fin.ext
      simp only [rRev, rCan, revPerm_def, Equiv.coe_fn_mk, List.getElem_map, List.getElem_finRange,
        Fin.val_rev, Fin.val_cast]
      have hu := u.2; omega
    have hrev_v : Fin.rev (rRev[v.1]'(by omega)) = rCan[(revPerm (2 * k) v).1]'(by omega) := by
      apply Fin.ext
      simp only [rRev, rCan, revPerm_def, Equiv.coe_fn_mk, List.getElem_map, List.getElem_finRange,
        Fin.val_rev, Fin.val_cast]
      have hv := v.2; omega
    rw [hrev_u, hrev_v]
  rw [hsub, pfaffian_submatrix_perm (isAlternating_submatrix hA _) (revPerm (2 * k)), sign_revPerm]

/-- Congruence action of `elemMat m i j z` on a full `pfaffMonomial S T` when every row of `T` is
strictly increasing. -/
theorem substCongrMat_elemMat_pfaffMonomial {S : Type*} [CommRing S] {m : ℕ}
    {i j : Fin m} (hij : i < j) (z : S)
    (T : List (List (Fin m))) (hinc : ∀ r ∈ T, r.Pairwise (· < ·)) :
    substCongrMat (elemMat m i j z) (pfaffMonomial S T) =
      (T.map fun r =>
        pfaffList (genericSkewMatrix S m) r +
          if i ∈ r ∧ j ∉ r then
            MvPolynomial.C (z * ((rowSubSign i j r : ℤ) : S)) *
              pfaffList (genericSkewMatrix S m) (rowSub i j r)
          else 0).prod := by
  induction T with
  | nil => simp [pfaffMonomial_def]
  | cons r tl ih =>
    rw [pfaffMonomial_cons, map_mul, ih (fun x hx => hinc x (List.mem_cons_of_mem _ hx))]
    simp only [List.map_cons, List.prod_cons]
    congr 1
    rw [substCongrMat_pfaffList]
    have hmapE : (elemMat m i j z).map (MvPolynomial.C (σ := StrictUpper m)) =
        elemMat m i j (MvPolynomial.C z) := by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.map_apply, elemMat_def, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, map_add]
      congr 1 <;> split_ifs <;> simp
    rw [hmapE, pfaffList_elemMat_congr (genericSkewMatrix_isAlternating S m) hij
      (MvPolynomial.C z) (hinc r (List.mem_cons_self ..))]
    congr 1
    split_ifs <;> simp [map_mul, map_intCast]

/-- Congruence action of `revMat m` on `pfaffMonomial S (revCanonTableau m σ hσ)` for an even
partition `σ`. -/
theorem substCongrMat_revMat_pfaffMonomial_revCanon {S : Type*} [CommRing S] {m : ℕ}
    (σ : List ℕ) (hσ : ∀ x ∈ σ, x ≤ m) (heven : ∀ x ∈ σ, x % 2 = 0) :
    substCongrMat (revMat (S := S) m) (pfaffMonomial S (revCanonTableau m σ hσ)) =
      MvPolynomial.C ((revTabSign σ : ℤ) : S) * pfaffMonomial S (stdCanonTab σ hσ) := by
  induction σ with
  | nil => simp [revCanonTableau_def, stdCanonTab_def, revTabSign_def, pfaffMonomial_def]
  | cons len σ' ih =>
    have hlen_le : len ≤ m := hσ len (List.mem_cons_self ..)
    have hlen_ev : len % 2 = 0 := heven len (List.mem_cons_self ..)
    have hσ' : ∀ x ∈ σ', x ≤ m := fun x hx => hσ x (List.mem_cons_of_mem _ hx)
    have heven' : ∀ x ∈ σ', x % 2 = 0 := fun x hx => heven x (List.mem_cons_of_mem _ hx)
    have hrc : revCanonTableau m (len :: σ') hσ =
        ((List.finRange len).map fun i => (⟨m - len + i.1, by omega⟩ : Fin m)) ::
          revCanonTableau m σ' hσ' := by simp [revCanonTableau_def]
    have hsc : stdCanonTab (len :: σ') hσ =
        ((List.finRange len).map fun i => (⟨i.1, lt_of_lt_of_le i.2 hlen_le⟩ : Fin m)) ::
          stdCanonTab σ' hσ' := by simp [stdCanonTab_def]
    rw [hrc, hsc, pfaffMonomial_cons, pfaffMonomial_cons, map_mul, ih hσ' heven']
    obtain ⟨k, rfl⟩ : ∃ k, len = 2 * k := ⟨len / 2, by omega⟩
    rw [substCongrMat_pfaffList]
    have hmapJ : (revMat (S := S) m).map (MvPolynomial.C (σ := StrictUpper m)) =
        revMat (S := MvPolynomial (StrictUpper m) S) m := by
      ext a b; simp only [Matrix.map_apply, revMat_def, Matrix.of_apply]; split_ifs <;> simp
    rw [hmapJ, pfaffList_revMat_congr (genericSkewMatrix_isAlternating S m) hlen_le]
    simp only [revTabSign_def, List.map_cons, List.prod_cons, Units.val_mul, Int.cast_mul, map_mul,
      map_intCast]
    ring

end ElementaryCongruence

end Papers.arxiv_2112_00792
