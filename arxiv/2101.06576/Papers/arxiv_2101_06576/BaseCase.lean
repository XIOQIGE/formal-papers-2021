module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06576.DFinite

import Mathlib.Data.Finsupp.Lex
import Mathlib.Tactic.Ring

/-!
# Base-Case Lemma and Compatible Systems Corollary

This module proves the Base-Case Lemma (`LM:basecase`, `main.tex:286-317`) and the
Compatible-Systems Corollary (`COR:compatible`, `main.tex:318-324`) for `D`-finite elements
over `K = k(t, x₁, …, xₙ)`.

Corresponds to Section 3 (`main.tex:286-324`) of `main.tex`
(`arXiv:2101.06576`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

section BaseCase

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

omit [CharZero k] in
private lemma opX_mem_weylSubalg {S : Set (WeylGen n)} {i : Fin n}
    (h : Sum.inl (some i) ∈ S) : opX k n i ∈ weylSubalg k n S := by
  rw [← opVar_some, ← weylGenOp_inl]
  exact weylGenOp_mem_weylSubalg k n h

omit [CharZero k] in
private lemma opDX_mem_weylSubalg {S : Set (WeylGen n)} {i : Fin n}
    (h : Sum.inr (some i) ∈ S) : opDX k n i ∈ weylSubalg k n S := by
  rw [opDX_eq, ← weylGenOp_inr]
  exact weylGenOp_mem_weylSubalg k n h

omit [CharZero k] in
private lemma opXProd_mul_opDXProd_self (I : Finset (Fin n)) (d : Fin n →₀ ℕ)
    (hd : ∀ i, i ∉ I → d i = 0) :
    let S_I : Set (WeylGen n) :=
      ((fun i : Fin n ↦ Sum.inl (some i)) '' (I : Set (Fin n))) ∪
        ((fun i : Fin n ↦ Sum.inr (some i)) '' (I : Set (Fin n)))
    ∃ M : Fin n → DiffOpRing k n, (∀ i ∈ I, M i ∈ weylSubalg k n S_I) ∧
      opXProd k n d * opDXProd k n d =
        (∏ i ∈ I, ((-1 : k) ^ d i * (d i).factorial)) • (1 : DiffOpRing k n) +
          ∑ i ∈ I, opDX k n i * M i := by
  classical
  induction I using Finset.induction generalizing d with
  | empty =>
    intro S_I
    have hd0 : d = 0 := by ext i; exact hd i (Finset.notMem_empty i)
    subst hd0
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
  | @insert j I hj ih =>
    intro S_I
    let d' : Fin n →₀ ℕ := d - Finsupp.single j (d j)
    have hd'_eq : d = Finsupp.single j (d j) + d' := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [d']
      · simp [d']
    have hd'_supp : ∀ i, i ∉ I → d' i = 0 := by
      intro i hi
      by_cases hij : i = j
      · subst hij; simp [d']
      · have hni : i ∉ insert j I := by simp [hij, hi]
        simp [d', Ne.symm hij, hd i hni]
    obtain ⟨M', hM'S, hM'eq⟩ := ih d' hd'_supp
    obtain ⟨R, hRS, hform⟩ := weyl_formula2 k n (some j) (d j) (d j)
    simp only [le_rfl, ↓reduceIte, tsub_self, pow_zero, Nat.descFactorial_self] at hform
    let S_I' : Set (WeylGen n) :=
      ((fun i : Fin n ↦ Sum.inl (some i)) '' (I : Set (Fin n))) ∪
        ((fun i : Fin n ↦ Sum.inr (some i)) '' (I : Set (Fin n)))
    have hSI'_le : S_I' ⊆ S_I := by
      rintro g (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
      · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
    have hSj_le : ({Sum.inl (some j), Sum.inr (some j)} : Set (WeylGen n)) ⊆ S_I := by
      rintro g (rfl | rfl)
      · exact Or.inl ⟨j, Finset.mem_insert_self j I, rfl⟩
      · exact Or.inr ⟨j, Finset.mem_insert_self j I, rfl⟩
    have hX_mem : opXProd k n d' ∈ weylSubalg k n S_I' := by
      rw [opXProd_eq]
      refine list_prod_mem_subalg _ _ ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      by_cases hi : i ∈ I
      · exact (weylSubalg k n S_I').pow_mem
          (opX_mem_weylSubalg k n (Or.inl ⟨i, hi, rfl⟩)) _
      · rw [hd'_supp i hi, pow_zero]; exact (weylSubalg k n S_I').one_mem
    have hDX_mem : opDXProd k n d' ∈ weylSubalg k n S_I' := by
      rw [opDXProd_eq]
      refine list_prod_mem_subalg _ _ ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      by_cases hi : i ∈ I
      · exact (weylSubalg k n S_I').pow_mem
          (opDX_mem_weylSubalg k n (Or.inr ⟨i, hi, rfl⟩)) _
      · rw [hd'_supp i hi, pow_zero]; exact (weylSubalg k n S_I').one_mem
    have hcomm_dxj : ∀ P ∈ weylSubalg k n S_I',
        opDX k n j ^ d j * P = P * opDX k n j ^ d j := by
      intro P hP
      have h1 : opDX k n j * P = P * opDX k n j := by
        rw [opDX_eq]
        refine commute_opD_of_mem_weylSubalg k n ?_ hP
        rintro (⟨i, hi, h⟩ | ⟨i, _, h⟩)
        · exact hj (Option.some_injective _ (Sum.inl.inj h) ▸ hi)
        · exact Sum.inr_ne_inl h
      induction d j with
      | zero => simp
      | succ t iht => rw [pow_succ', mul_assoc, iht, ← mul_assoc, h1, mul_assoc]
    have hcomm_d'_d : opXProd k n d * opDXProd k n d =
        (opX k n j ^ d j * opDX k n j ^ d j) * (opXProd k n d' * opDXProd k n d') := by
      conv_lhs => rw [hd'_eq]
      rw [opXProd_add, opDXProd_add, opXProd_single, opDXProd_single]
      have hcomm_x : opXProd k n d' * opDX k n j ^ d j = opDX k n j ^ d j * opXProd k n d' :=
        (hcomm_dxj _ hX_mem).symm
      calc
        (opX k n j ^ d j * opXProd k n d') * (opDX k n j ^ d j * opDXProd k n d')
          = opX k n j ^ d j * (opXProd k n d' * opDX k n j ^ d j) * opDXProd k n d' := by
              simp only [mul_assoc]
        _ = opX k n j ^ d j * (opDX k n j ^ d j * opXProd k n d') * opDXProd k n d' := by
              rw [hcomm_x]
        _ = (opX k n j ^ d j * opDX k n j ^ d j) * (opXProd k n d' * opDXProd k n d') := by
              simp only [mul_assoc]
    let αj : k := (-1 : k) ^ d j * (d j).factorial
    let M : Fin n → DiffOpRing k n := fun i ↦
      if i = j then R * (opXProd k n d' * opDXProd k n d') else αj • M' i
    refine ⟨M, fun i hi ↦ ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp only [M, ↓reduceIte]
        exact (weylSubalg k n S_I).mul_mem (weylSubalg_mono k n hSj_le hRS)
          ((weylSubalg k n S_I).mul_mem (weylSubalg_mono k n hSI'_le hX_mem)
            (weylSubalg_mono k n hSI'_le hDX_mem))
      · have hiI : i ∈ I := (Finset.mem_insert.mp hi).resolve_left hij
        simp only [M, hij, ↓reduceIte]
        exact (weylSubalg k n S_I).smul_mem (weylSubalg_mono k n hSI'_le (hM'S i hiI)) αj
    · rw [hcomm_d'_d]
      have hform' : opX k n j ^ d j * opDX k n j ^ d j =
          αj • (1 : DiffOpRing k n) + opDX k n j * R := by
        simpa [opVar_some, opDX_eq, αj] using hform
      rw [hform', add_mul, smul_mul_assoc, one_mul]
      conv_lhs => arg 1; rw [hM'eq]
      rw [smul_add, smul_smul, Finset.smul_sum, Finset.prod_insert hj, Finset.sum_insert hj]
      have hprod_eq : ∏ i ∈ I, ((-1 : k) ^ d' i * (d' i).factorial) =
          ∏ i ∈ I, ((-1 : k) ^ d i * (d i).factorial) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [d', Ne.symm hij]
      rw [hprod_eq]
      have hsum_eq : ∑ i ∈ I, αj • (opDX k n i * M' i) = ∑ i ∈ I, opDX k n i * M i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [M, hij]
      rw [hsum_eq]
      simp only [M, αj, ↓reduceIte, mul_assoc]
      abel

omit [CharZero k] in
private lemma opXProd_mul_opDXProd_of_lt (I : Finset (Fin n)) (d₁ d₂ : Fin n →₀ ℕ)
    (hd₁ : ∀ i, i ∉ I → d₁ i = 0) (hd₂ : ∀ i, i ∉ I → d₂ i = 0)
    (i₀ : Fin n) (hi₀ : i₀ ∈ I) (hlt : d₁ i₀ < d₂ i₀) :
    let S_I : Set (WeylGen n) :=
      ((fun i : Fin n ↦ Sum.inl (some i)) '' (I : Set (Fin n))) ∪
        ((fun i : Fin n ↦ Sum.inr (some i)) '' (I : Set (Fin n)))
    ∃ M ∈ weylSubalg k n S_I, opXProd k n d₁ * opDXProd k n d₂ = opDX k n i₀ * M := by
  classical
  intro S_I
  let d₁' : Fin n →₀ ℕ := d₁ - Finsupp.single i₀ (d₁ i₀)
  let d₂' : Fin n →₀ ℕ := d₂ - Finsupp.single i₀ (d₂ i₀)
  have hd₁_eq : d₁ = Finsupp.single i₀ (d₁ i₀) + d₁' := by
    ext i; by_cases h : i = i₀ <;> simp [d₁', h]
  have hd₂_eq : d₂ = Finsupp.single i₀ (d₂ i₀) + d₂' := by
    ext i; by_cases h : i = i₀ <;> simp [d₂', h]
  let S_rest : Set (WeylGen n) :=
    ((fun i : Fin n ↦ Sum.inl (some i)) '' ((I.erase i₀ : Finset (Fin n)) : Set (Fin n))) ∪
      ((fun i : Fin n ↦ Sum.inr (some i)) '' ((I.erase i₀ : Finset (Fin n)) : Set (Fin n)))
  have hX'_mem : opXProd k n d₁' ∈ weylSubalg k n S_rest := by
    rw [opXProd_eq]
    refine list_prod_mem_subalg _ _ ?_
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    by_cases hi : i ∈ I.erase i₀
    · exact (weylSubalg k n S_rest).pow_mem (opX_mem_weylSubalg k n (Or.inl ⟨i, hi, rfl⟩)) _
    · have h0 : d₁' i = 0 := by
        by_cases h1 : i = i₀
        · subst h1; simp [d₁']
        · have hni : i ∉ I := fun h ↦ hi (Finset.mem_erase.mpr ⟨h1, h⟩)
          simp [d₁', Ne.symm h1, hd₁ i hni]
      rw [h0, pow_zero]; exact (weylSubalg k n S_rest).one_mem
  have hDX'_mem : opDXProd k n d₂' ∈ weylSubalg k n S_rest := by
    rw [opDXProd_eq]
    refine list_prod_mem_subalg _ _ ?_
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    by_cases hi : i ∈ I.erase i₀
    · exact (weylSubalg k n S_rest).pow_mem (opDX_mem_weylSubalg k n (Or.inr ⟨i, hi, rfl⟩)) _
    · have h0 : d₂' i = 0 := by
        by_cases h1 : i = i₀
        · subst h1; simp [d₂']
        · have hni : i ∉ I := fun h ↦ hi (Finset.mem_erase.mpr ⟨h1, h⟩)
          simp [d₂', Ne.symm h1, hd₂ i hni]
      rw [h0, pow_zero]; exact (weylSubalg k n S_rest).one_mem
  have hcomm_dx :
      opDX k n i₀ ^ d₂ i₀ * opXProd k n d₁' = opXProd k n d₁' * opDX k n i₀ ^ d₂ i₀ := by
    have h1 : opDX k n i₀ * opXProd k n d₁' = opXProd k n d₁' * opDX k n i₀ := by
      rw [opDX_eq]
      refine commute_opD_of_mem_weylSubalg k n ?_ hX'_mem
      rintro (⟨i, hi, h⟩ | ⟨i, _, h⟩)
      · exact (Finset.mem_erase.mp hi).1 (Option.some_injective _ (Sum.inl.inj h))
      · exact Sum.inr_ne_inl h
    induction d₂ i₀ with
    | zero => simp
    | succ t iht => rw [pow_succ', mul_assoc, iht, ← mul_assoc, h1, mul_assoc]
  obtain ⟨R, hRS, hform⟩ := weyl_formula2 k n (some i₀) (d₁ i₀) (d₂ i₀)
  have hnot : ¬ d₂ i₀ ≤ d₁ i₀ := by omega
  simp only [hnot, ↓reduceIte, zero_add, opVar_some, ← opDX_eq] at hform
  have hrest_le : S_rest ⊆ S_I := by
    rintro g (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, Finset.mem_of_mem_erase hi, rfl⟩
    · exact Or.inr ⟨i, Finset.mem_of_mem_erase hi, rfl⟩
  have hi₀_le : ({Sum.inl (some i₀), Sum.inr (some i₀)} : Set (WeylGen n)) ⊆ S_I := by
    rintro g (rfl | rfl)
    · exact Or.inl ⟨i₀, hi₀, rfl⟩
    · exact Or.inr ⟨i₀, hi₀, rfl⟩
  refine ⟨R * (opXProd k n d₁' * opDXProd k n d₂'),
    (weylSubalg k n S_I).mul_mem (weylSubalg_mono k n hi₀_le hRS)
      ((weylSubalg k n S_I).mul_mem (weylSubalg_mono k n hrest_le hX'_mem)
        (weylSubalg_mono k n hrest_le hDX'_mem)), ?_⟩
  conv_lhs => rw [hd₁_eq, hd₂_eq]
  rw [opXProd_add, opDXProd_add, opXProd_single, opDXProd_single]
  calc
    (opX k n i₀ ^ d₁ i₀ * opXProd k n d₁') * (opDX k n i₀ ^ d₂ i₀ * opDXProd k n d₂')
      = opX k n i₀ ^ d₁ i₀ * (opXProd k n d₁' * opDX k n i₀ ^ d₂ i₀) * opDXProd k n d₂' := by
          simp only [mul_assoc]
    _ = opX k n i₀ ^ d₁ i₀ * (opDX k n i₀ ^ d₂ i₀ * opXProd k n d₁') * opDXProd k n d₂' := by
          rw [hcomm_dx]
    _ = (opX k n i₀ ^ d₁ i₀ * opDX k n i₀ ^ d₂ i₀) * (opXProd k n d₁' * opDXProd k n d₂') := by
          simp only [mul_assoc]
    _ = opDX k n i₀ * (R * (opXProd k n d₁' * opDXProd k n d₂')) := by
          rw [hform, mul_assoc]

omit [CharZero k] in
private lemma opDXProd_mul_opXProd_self (J : Finset (Fin n)) (e : Fin n →₀ ℕ)
    (he : ∀ j, j ∉ J → e j = 0) :
    let S_J : Set (WeylGen n) :=
      ((fun j : Fin n ↦ Sum.inl (some j)) '' (J : Set (Fin n))) ∪
        ((fun j : Fin n ↦ Sum.inr (some j)) '' (J : Set (Fin n)))
    ∃ N : Fin n → DiffOpRing k n, (∀ j ∈ J, N j ∈ weylSubalg k n S_J) ∧
      opDXProd k n e * opXProd k n e =
        (∏ j ∈ J, ((e j).factorial : k)) • (1 : DiffOpRing k n) +
          ∑ j ∈ J, N j * opDX k n j := by
  classical
  induction J using Finset.induction generalizing e with
  | empty =>
    intro S_J
    have he0 : e = 0 := by ext j; exact he j (Finset.notMem_empty j)
    subst he0
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
  | @insert j J hj ih =>
    intro S_J
    let e' : Fin n →₀ ℕ := e - Finsupp.single j (e j)
    have he'_eq : e = Finsupp.single j (e j) + e' := by
      ext i; by_cases hij : i = j <;> simp [e', hij]
    have he'_supp : ∀ i, i ∉ J → e' i = 0 := by
      intro i hi
      by_cases hij : i = j
      · subst hij; simp [e']
      · have hni : i ∉ insert j J := by simp [hij, hi]
        simp [e', Ne.symm hij, he i hni]
    obtain ⟨N', hN'S, hN'eq⟩ := ih e' he'_supp
    obtain ⟨R, hRS, hform⟩ := weyl_formula1 k n (some j) (e j) (e j)
    simp only [le_rfl, ↓reduceIte, tsub_self, pow_zero, Nat.descFactorial_self] at hform
    let S_J' : Set (WeylGen n) :=
      ((fun i : Fin n ↦ Sum.inl (some i)) '' (J : Set (Fin n))) ∪
        ((fun i : Fin n ↦ Sum.inr (some i)) '' (J : Set (Fin n)))
    have hSJ'_le : S_J' ⊆ S_J := by
      rintro g (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
      · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
    have hSj_le : ({Sum.inl (some j), Sum.inr (some j)} : Set (WeylGen n)) ⊆ S_J := by
      rintro g (rfl | rfl)
      · exact Or.inl ⟨j, Finset.mem_insert_self j J, rfl⟩
      · exact Or.inr ⟨j, Finset.mem_insert_self j J, rfl⟩
    have hX_mem : opXProd k n e' ∈ weylSubalg k n S_J' := by
      rw [opXProd_eq]
      refine list_prod_mem_subalg _ _ ?_
      intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
      by_cases hi : i ∈ J
      · exact (weylSubalg k n S_J').pow_mem (opX_mem_weylSubalg k n (Or.inl ⟨i, hi, rfl⟩)) _
      · rw [he'_supp i hi, pow_zero]; exact (weylSubalg k n S_J').one_mem
    have hDX_mem : opDXProd k n e' ∈ weylSubalg k n S_J' := by
      rw [opDXProd_eq]
      refine list_prod_mem_subalg _ _ ?_
      intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
      by_cases hi : i ∈ J
      · exact (weylSubalg k n S_J').pow_mem (opDX_mem_weylSubalg k n (Or.inr ⟨i, hi, rfl⟩)) _
      · rw [he'_supp i hi, pow_zero]; exact (weylSubalg k n S_J').one_mem
    have hcomm_xj : ∀ P ∈ weylSubalg k n S_J',
        opX k n j ^ e j * P = P * opX k n j ^ e j := by
      intro P hP
      have h1 : opX k n j * P = P * opX k n j := by
        rw [← opVar_some]
        refine commute_opVar_of_mem_weylSubalg k n ?_ hP
        rintro (⟨i, _, h⟩ | ⟨i, hi, h⟩)
        · exact Sum.inl_ne_inr h
        · exact hj (Option.some_injective _ (Sum.inr.inj h) ▸ hi)
      induction e j with
      | zero => simp
      | succ t iht => rw [pow_succ', mul_assoc, iht, ← mul_assoc, h1, mul_assoc]
    have hcomm_dxj : ∀ P ∈ weylSubalg k n S_J',
        opDX k n j * P = P * opDX k n j := by
      intro P hP
      rw [opDX_eq]
      refine commute_opD_of_mem_weylSubalg k n ?_ hP
      rintro (⟨i, hi, h⟩ | ⟨i, _, h⟩)
      · exact hj (Option.some_injective _ (Sum.inl.inj h) ▸ hi)
      · exact Sum.inr_ne_inl h
    have hcomm_split : opDXProd k n e * opXProd k n e =
        (opDXProd k n e' * opXProd k n e') * (opDX k n j ^ e j * opX k n j ^ e j) := by
      conv_lhs => rw [he'_eq]
      rw [opDXProd_add, opXProd_add, opDXProd_single, opXProd_single]
      have h1 : opDX k n j ^ e j * opDXProd k n e' = opDXProd k n e' * opDX k n j ^ e j := by
        induction e j with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', mul_assoc, iht, ← mul_assoc, hcomm_dxj _ hDX_mem, mul_assoc]
      have h2 : opDX k n j ^ e j * opXProd k n e' = opXProd k n e' * opDX k n j ^ e j := by
        induction e j with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', mul_assoc, iht, ← mul_assoc, hcomm_dxj _ hX_mem, mul_assoc]
      calc
        (opDX k n j ^ e j * opDXProd k n e') * (opX k n j ^ e j * opXProd k n e')
          = opDXProd k n e' * (opDX k n j ^ e j * opX k n j ^ e j) * opXProd k n e' := by
              rw [h1]; simp only [mul_assoc]
        _ = opDXProd k n e' * (opDX k n j ^ e j * (opX k n j ^ e j * opXProd k n e')) := by
              simp only [mul_assoc]
        _ = opDXProd k n e' * (opDX k n j ^ e j * (opXProd k n e' * opX k n j ^ e j)) := by
              rw [hcomm_xj _ hX_mem]
        _ = opDXProd k n e' * ((opDX k n j ^ e j * opXProd k n e') * opX k n j ^ e j) := by
              simp only [mul_assoc]
        _ = (opDXProd k n e' * opXProd k n e') * (opDX k n j ^ e j * opX k n j ^ e j) := by
              rw [h2]; simp only [mul_assoc]
    let βj : k := ((e j).factorial : k)
    let N : Fin n → DiffOpRing k n := fun i ↦
      if i = j then (opDXProd k n e' * opXProd k n e') * R else βj • N' i
    refine ⟨N, fun i hi ↦ ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp only [N, ↓reduceIte]
        exact (weylSubalg k n S_J).mul_mem
          ((weylSubalg k n S_J).mul_mem (weylSubalg_mono k n hSJ'_le hDX_mem)
            (weylSubalg_mono k n hSJ'_le hX_mem))
          (weylSubalg_mono k n hSj_le hRS)
      · have hiJ : i ∈ J := (Finset.mem_insert.mp hi).resolve_left hij
        simp only [N, hij, ↓reduceIte]
        exact (weylSubalg k n S_J).smul_mem (weylSubalg_mono k n hSJ'_le (hN'S i hiJ)) βj
    · rw [hcomm_split]
      have hform' : opDX k n j ^ e j * opX k n j ^ e j =
          βj • (1 : DiffOpRing k n) + R * opDX k n j := by
        simpa [opVar_some, opDX_eq, βj] using hform
      rw [hform', mul_add, mul_smul_comm, mul_one]
      conv_lhs => arg 1; rw [hN'eq]
      rw [smul_add, smul_smul, Finset.smul_sum, Finset.prod_insert hj, Finset.sum_insert hj]
      have hprod_eq : ∏ i ∈ J, ((e' i).factorial : k) = ∏ i ∈ J, ((e i).factorial : k) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [e', Ne.symm hij]
      rw [hprod_eq]
      have hsum_eq : ∑ i ∈ J, βj • (N' i * opDX k n i) = ∑ i ∈ J, N i * opDX k n i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [N, hij]
      rw [hsum_eq]
      simp only [N, βj, ↓reduceIte, mul_assoc]
      abel

omit [CharZero k] in
private lemma opDXProd_mul_opXProd_of_lt (J : Finset (Fin n)) (e₁ e₂ : Fin n →₀ ℕ)
    (he₁ : ∀ j, j ∉ J → e₁ j = 0) (he₂ : ∀ j, j ∉ J → e₂ j = 0)
    (j₀ : Fin n) (hj₀ : j₀ ∈ J) (hlt : e₂ j₀ < e₁ j₀) :
    let S_J : Set (WeylGen n) :=
      ((fun j : Fin n ↦ Sum.inl (some j)) '' (J : Set (Fin n))) ∪
        ((fun j : Fin n ↦ Sum.inr (some j)) '' (J : Set (Fin n)))
    ∃ N ∈ weylSubalg k n S_J, opDXProd k n e₁ * opXProd k n e₂ = N * opDX k n j₀ := by
  classical
  intro S_J
  let e₁' : Fin n →₀ ℕ := e₁ - Finsupp.single j₀ (e₁ j₀)
  let e₂' : Fin n →₀ ℕ := e₂ - Finsupp.single j₀ (e₂ j₀)
  have he₁_eq : e₁ = Finsupp.single j₀ (e₁ j₀) + e₁' := by
    ext i; by_cases h : i = j₀ <;> simp [e₁', h]
  have he₂_eq : e₂ = Finsupp.single j₀ (e₂ j₀) + e₂' := by
    ext i; by_cases h : i = j₀ <;> simp [e₂', h]
  let S_rest : Set (WeylGen n) :=
    ((fun i : Fin n ↦ Sum.inl (some i)) '' ((J.erase j₀ : Finset (Fin n)) : Set (Fin n))) ∪
      ((fun i : Fin n ↦ Sum.inr (some i)) '' ((J.erase j₀ : Finset (Fin n)) : Set (Fin n)))
  have hDX'_mem : opDXProd k n e₁' ∈ weylSubalg k n S_rest := by
    rw [opDXProd_eq]
    refine list_prod_mem_subalg _ _ ?_
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    by_cases hi : i ∈ J.erase j₀
    · exact (weylSubalg k n S_rest).pow_mem (opDX_mem_weylSubalg k n (Or.inr ⟨i, hi, rfl⟩)) _
    · have h0 : e₁' i = 0 := by
        by_cases h1 : i = j₀
        · subst h1; simp [e₁']
        · have hni : i ∉ J := fun h ↦ hi (Finset.mem_erase.mpr ⟨h1, h⟩)
          simp [e₁', Ne.symm h1, he₁ i hni]
      rw [h0, pow_zero]; exact (weylSubalg k n S_rest).one_mem
  have hX'_mem : opXProd k n e₂' ∈ weylSubalg k n S_rest := by
    rw [opXProd_eq]
    refine list_prod_mem_subalg _ _ ?_
    intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
    by_cases hi : i ∈ J.erase j₀
    · exact (weylSubalg k n S_rest).pow_mem (opX_mem_weylSubalg k n (Or.inl ⟨i, hi, rfl⟩)) _
    · have h0 : e₂' i = 0 := by
        by_cases h1 : i = j₀
        · subst h1; simp [e₂']
        · have hni : i ∉ J := fun h ↦ hi (Finset.mem_erase.mpr ⟨h1, h⟩)
          simp [e₂', Ne.symm h1, he₂ i hni]
      rw [h0, pow_zero]; exact (weylSubalg k n S_rest).one_mem
  have hcomm_dx : ∀ P ∈ weylSubalg k n S_rest, opDX k n j₀ * P = P * opDX k n j₀ := by
    intro P hP
    rw [opDX_eq]
    refine commute_opD_of_mem_weylSubalg k n ?_ hP
    rintro (⟨i, hi, h⟩ | ⟨i, _, h⟩)
    · exact (Finset.mem_erase.mp hi).1 (Option.some_injective _ (Sum.inl.inj h))
    · exact Sum.inr_ne_inl h
  have hcomm_x : ∀ P ∈ weylSubalg k n S_rest, opX k n j₀ * P = P * opX k n j₀ := by
    intro P hP
    rw [← opVar_some]
    refine commute_opVar_of_mem_weylSubalg k n ?_ hP
    rintro (⟨i, _, h⟩ | ⟨i, hi, h⟩)
    · exact Sum.inl_ne_inr h
    · exact (Finset.mem_erase.mp hi).1 (Option.some_injective _ (Sum.inr.inj h))
  have hcomm_pow_dx : ∀ (m : ℕ) (P : DiffOpRing k n), P ∈ weylSubalg k n S_rest →
      opDX k n j₀ ^ m * P = P * opDX k n j₀ ^ m := by
    intro m P hP
    induction m with
    | zero => simp
    | succ t iht => rw [pow_succ', mul_assoc, iht, ← mul_assoc, hcomm_dx P hP, mul_assoc]
  have hcomm_pow_x : ∀ (m : ℕ) (P : DiffOpRing k n), P ∈ weylSubalg k n S_rest →
      opX k n j₀ ^ m * P = P * opX k n j₀ ^ m := by
    intro m P hP
    induction m with
    | zero => simp
    | succ t iht => rw [pow_succ', mul_assoc, iht, ← mul_assoc, hcomm_x P hP, mul_assoc]
  obtain ⟨R, hRS, hform⟩ := weyl_formula1 k n (some j₀) (e₁ j₀) (e₂ j₀)
  have hnot : ¬ e₁ j₀ ≤ e₂ j₀ := by omega
  simp only [hnot, ↓reduceIte, zero_add, opVar_some, ← opDX_eq] at hform
  have hrest_le : S_rest ⊆ S_J := by
    rintro g (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, Finset.mem_of_mem_erase hi, rfl⟩
    · exact Or.inr ⟨i, Finset.mem_of_mem_erase hi, rfl⟩
  have hj₀_le : ({Sum.inl (some j₀), Sum.inr (some j₀)} : Set (WeylGen n)) ⊆ S_J := by
    rintro g (rfl | rfl)
    · exact Or.inl ⟨j₀, hj₀, rfl⟩
    · exact Or.inr ⟨j₀, hj₀, rfl⟩
  refine ⟨(opDXProd k n e₁' * opXProd k n e₂') * R,
    (weylSubalg k n S_J).mul_mem
      ((weylSubalg k n S_J).mul_mem (weylSubalg_mono k n hrest_le hDX'_mem)
        (weylSubalg_mono k n hrest_le hX'_mem))
      (weylSubalg_mono k n hj₀_le hRS), ?_⟩
  conv_lhs => rw [he₁_eq, he₂_eq]
  rw [opDXProd_add, opXProd_add, opDXProd_single, opXProd_single]
  calc
    (opDX k n j₀ ^ e₁ j₀ * opDXProd k n e₁') * (opX k n j₀ ^ e₂ j₀ * opXProd k n e₂')
      = opDXProd k n e₁' * (opDX k n j₀ ^ e₁ j₀ * (opX k n j₀ ^ e₂ j₀ * opXProd k n e₂')) := by
          rw [hcomm_pow_dx _ _ hDX'_mem]; simp only [mul_assoc]
    _ = opDXProd k n e₁' * (opDX k n j₀ ^ e₁ j₀ * (opXProd k n e₂' * opX k n j₀ ^ e₂ j₀)) := by
          rw [hcomm_pow_x _ _ hX'_mem]
    _ = opDXProd k n e₁' * ((opDX k n j₀ ^ e₁ j₀ * opXProd k n e₂') * opX k n j₀ ^ e₂ j₀) := by
          simp only [mul_assoc]
    _ = (opDXProd k n e₁' * opXProd k n e₂') * (opDX k n j₀ ^ e₁ j₀ * opX k n j₀ ^ e₂ j₀) := by
          rw [hcomm_pow_dx _ _ hX'_mem]; simp only [mul_assoc]
    _ = ((opDXProd k n e₁' * opXProd k n e₂') * R) * opDX k n j₀ := by
          rw [hform]; simp only [mul_assoc]

/-- **Base-Case Lemma** (`LM:basecase`, `main.tex:286-317`):
Given `D`-finite elements `f_1, …, f_m ∈ U`, disjoint subsets `I, J ⊆ {1, …, n}`, and
`V ⊆ {x_i, ∂_{x_i} | i ∉ I ∪ J}` with `|V| = n - |I| - |J|`, there exists an operator
`P = L + ∑_{i ∈ I} ∂_{x_i} M_i + ∑_{j ∈ J} N_j ∂_{x_j}` annihilating all `f_l`, with
`L ∈ k⟨{t, ∂_t} ∪ V⟩ \ {0}`, `M_i ∈ 𝔚`, and `N_j ∈ 𝔚` free of `x_i` for all `i ∈ I`. -/
theorem basecase_lemma {m : ℕ} (f : Fin m → U) (hf : ∀ l, IsDFinite k n U (f l))
    (I J : Finset (Fin n)) (hIJ : Disjoint I J)
    (V : Finset (WeylGen n))
    (hV_sub : ∀ g ∈ V, ∃ r : Fin n, r ∉ I ∧ r ∉ J ∧
      (g = Sum.inl (some r) ∨ g = Sum.inr (some r)))
    (hV_card : V.card = n - I.card - J.card) :
    ∃ (L : DiffOpRing k n) (M N : Fin n → DiffOpRing k n),
      L ∈ weylSubalg k n ({Sum.inl none, Sum.inr none} ∪ (V : Set (WeylGen n))) ∧
      L ≠ 0 ∧
      (∀ i ∈ I, M i ∈ weylAlg k n) ∧
      (∀ j ∈ J, N j ∈ weylSubalg k n
        (Set.univ \ ((fun i : Fin n ↦ Sum.inl (some i)) '' (I : Set (Fin n))))) ∧
      (∀ l : Fin m, opApply k n U
        (L + (∑ i ∈ I, opDX k n i * M i) + ∑ j ∈ J, N j * opDX k n j) (f l) = 0) := by
  classical
  let S_t : Finset (WeylGen n) := {Sum.inl none, Sum.inr none}
  let S_I : Finset (WeylGen n) := I.image fun i ↦ Sum.inr (some i)
  let S_J : Finset (WeylGen n) := J.image fun j ↦ Sum.inl (some j)
  let S : Finset (WeylGen n) := S_t ∪ S_I ∪ S_J ∪ V
  have hcard_t : S_t.card = 2 := Finset.card_pair (by intro h; cases h)
  have hcard_I : S_I.card = I.card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some_injective _ (Sum.inr.inj h))
  have hcard_J : S_J.card = J.card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some_injective _ (Sum.inl.inj h))
  have hdisj_tI : Disjoint S_t S_I := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rw [Finset.mem_image] at hg2; obtain ⟨i, _, rfl⟩ := hg2
    simp [S_t] at hg1
  have hdisj_tI_J : Disjoint (S_t ∪ S_I) S_J := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rw [Finset.mem_image] at hg2; obtain ⟨j, _, rfl⟩ := hg2
    simp only [Finset.mem_union, S_t, S_I, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hg1
    rcases hg1 with (h | h) | ⟨i, _, h⟩ <;> cases h
  have hdisj_all_V : Disjoint (S_t ∪ S_I ∪ S_J) V := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    obtain ⟨r, hrI, hrJ, rfl | rfl⟩ := hV_sub g hg2
    · simp only [Finset.mem_union, S_t, S_I, S_J, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at hg1
      rcases hg1 with ((h | h) | ⟨i, _, h⟩) | ⟨j, hj, h⟩
      · cases h
      · cases h
      · cases h
      · exact hrJ (Option.some_injective _ (Sum.inl.inj h) ▸ hj)
    · simp only [Finset.mem_union, S_t, S_I, S_J, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at hg1
      rcases hg1 with ((h | h) | ⟨i, hi, h⟩) | ⟨j, _, h⟩
      · cases h
      · cases h
      · exact hrI (Option.some_injective _ (Sum.inr.inj h) ▸ hi)
      · cases h
  have hIJ_le : I.card + J.card ≤ n := by
    have h1 := Finset.card_le_univ (I ∪ J)
    rw [Finset.card_union_of_disjoint hIJ, Fintype.card_fin] at h1
    exact h1
  have hS_card : n + 1 < S.card := by
    rw [Finset.card_union_of_disjoint hdisj_all_V, Finset.card_union_of_disjoint hdisj_tI_J,
      Finset.card_union_of_disjoint hdisj_tI, hcard_t, hcard_I, hcard_J, hV_card]
    omega
  obtain ⟨T, hTS, hT_ne, hT_ann⟩ := modified_lipshitz_lemma k n U f hf S hS_card
  let S_base : Set (WeylGen n) := {Sum.inl none, Sum.inr none} ∪ (V : Set (WeylGen n))
  let S_mid : Set (WeylGen n) :=
    S_base ∪ (fun j : Fin n ↦ Sum.inl (some j)) '' (J : Set (Fin n))
  have hS_eq : (S : Set (WeylGen n)) =
      S_mid ∪ (fun i : Fin n ↦ Sum.inr (some i)) '' (I : Set (Fin n)) := by
    ext g
    simp only [S, S_mid, S_base, S_t, S_I, S_J, Finset.coe_union, Finset.coe_image,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inr h))
    · rintro ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inr h))
  rw [hS_eq] at hTS
  have hdisj_I_mid : ∀ i ∈ I, Sum.inl (some i) ∉ S_mid := by
    intro i hi hmem
    rcases hmem with (h1 | h2) | ⟨j, hj, h3⟩
    · rcases h1 with h | h <;> cases h
    · obtain ⟨r, hrI, _, h | h⟩ := hV_sub _ h2
      · exact hrI (Option.some_injective _ (Sum.inl.inj h) ▸ hi)
      · cases h
    · exact (Finset.disjoint_left.mp hIJ hi) (Option.some_injective _ (Sum.inl.inj h3) ▸ hj)
  obtain ⟨c₁, hc₁_mem, hc₁_supp, hc₁_eq⟩ := exists_expand_deriv_set k n I hdisj_I_mid hTS
  have hc₁_ne : c₁.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; rw [h0, Finsupp.sum_zero_index] at hc₁_eq; exact hT_ne hc₁_eq
  obtain ⟨dBar, hdBar_s, hdBar_min⟩ :=
    Finset.exists_min_image c₁.support (fun d : Fin n →₀ ℕ ↦ toLex d) hc₁_ne
  have hTdBar_ne : c₁ dBar ≠ 0 := Finsupp.mem_support_iff.mp hdBar_s
  -- Step 1 (EQ:part1): `opXProd dBar * T = α • c₁ dBar + ∑ i ∈ I, ∂_{x_i} * M₁_i`
  let α : k := ∏ i ∈ I, ((-1 : k) ^ dBar i * (dBar i).factorial)
  have hα_ne : α ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpart1 : ∃ M₁ : Fin n → DiffOpRing k n, (∀ i ∈ I, M₁ i ∈ weylAlg k n) ∧
      opXProd k n dBar * T = α • c₁ dBar + ∑ i ∈ I, opDX k n i * M₁ i := by
    have hterm : ∀ d ∈ c₁.support,
        ∃ M_d : Fin n → DiffOpRing k n, (∀ i ∈ I, M_d i ∈ weylAlg k n) ∧
          opXProd k n dBar * (opDXProd k n d * c₁ d) =
            (if d = dBar then α • c₁ dBar else 0) + ∑ i ∈ I, opDX k n i * M_d i := by
      intro d hd
      by_cases hdeq : d = dBar
      · subst d
        obtain ⟨M₀, hM₀, heq0⟩ := opXProd_mul_opDXProd_self k n I dBar (hc₁_supp dBar hdBar_s)
        refine ⟨fun i ↦ M₀ i * c₁ dBar, fun i hi ↦
          (weylAlg k n).mul_mem (weylSubalg_le_weylAlg k n _ (hM₀ i hi))
            (weylSubalg_le_weylAlg k n _ (hc₁_mem dBar)), ?_⟩
        rw [← mul_assoc, heq0, add_mul, smul_mul_assoc, one_mul, Finset.sum_mul]
        simp only [↓reduceIte, mul_assoc]
        rfl
      · have hlt_lex : toLex dBar < toLex d :=
          lt_of_le_of_ne (hdBar_min d hd) (fun h ↦ hdeq (ofLex.injective h).symm)
        obtain ⟨i₀, _, hi₀_lt⟩ := hlt_lex
        simp only [ofLex_toLex] at hi₀_lt
        have hi₀I : i₀ ∈ I := by
          by_contra hni
          have h1 := hc₁_supp dBar hdBar_s i₀ hni
          have h2 := hc₁_supp d hd i₀ hni
          omega
        obtain ⟨M₀, hM₀, heq0⟩ := opXProd_mul_opDXProd_of_lt k n I dBar d
          (hc₁_supp dBar hdBar_s) (hc₁_supp d hd) i₀ hi₀I hi₀_lt
        refine ⟨fun i ↦ if i = i₀ then M₀ * c₁ d else 0, fun i hi ↦ ?_, ?_⟩
        · by_cases h : i = i₀
          · subst h; simp only [↓reduceIte]
            exact (weylAlg k n).mul_mem (weylSubalg_le_weylAlg k n _ hM₀)
              (weylSubalg_le_weylAlg k n _ (hc₁_mem d))
          · simp only [h, ↓reduceIte]; exact (weylAlg k n).zero_mem
        · simp only [hdeq, ↓reduceIte, zero_add]
          rw [← mul_assoc, heq0, mul_assoc, Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi; simp [hi]
          · intro hni; exact (hni hi₀I).elim
    choose Md hMd_mem hMd_eq using hterm
    refine ⟨fun i ↦ ∑ d ∈ c₁.support.attach, Md d.val d.prop i,
      fun i hi ↦ (weylAlg k n).sum_mem fun d _ ↦ hMd_mem d.val d.prop i hi, ?_⟩
    conv_lhs => rw [hc₁_eq]
    rw [Finsupp.sum, Finset.mul_sum, ← Finset.sum_attach]
    have hsum_eq : ∑ d ∈ c₁.support.attach, opXProd k n dBar * (opDXProd k n d.val * c₁ d.val) =
        ∑ d ∈ c₁.support.attach,
          ((if d.val = dBar then α • c₁ dBar else 0) + ∑ i ∈ I, opDX k n i * Md d.val d.prop i) :=
      Finset.sum_congr rfl fun d _ ↦ hMd_eq d.val d.prop
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · rw [Finset.sum_attach c₁.support (fun d ↦ if d = dBar then α • c₁ dBar else 0),
        Finset.sum_ite_eq' c₁.support dBar]
      simp [hdBar_s]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
  obtain ⟨M₁, hM₁_mem, hpart1_eq⟩ := hpart1
  -- Step 2 (EQ:part2): expand `c₁ dBar ∈ k⟨S_base ∪ {x_j | j ∈ J}⟩` and apply `opDXProd eBar`.
  have hdisj_J_base : ∀ j ∈ J, Sum.inr (some j) ∉ S_base := by
    intro j hj hmem
    rcases hmem with h1 | h2
    · rcases h1 with h | h <;> cases h
    · obtain ⟨r, _, hrJ, h | h⟩ := hV_sub _ h2
      · cases h
      · exact hrJ (Option.some_injective _ (Sum.inr.inj h) ▸ hj)
  obtain ⟨c₂, hc₂_mem, hc₂_supp, hc₂_eq⟩ := exists_expand_var_set k n J hdisj_J_base (hc₁_mem dBar)
  have hc₂_ne : c₂.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; rw [h0, Finsupp.sum_zero_index] at hc₂_eq; exact hTdBar_ne hc₂_eq
  obtain ⟨eBar, heBar_s, heBar_max⟩ :=
    Finset.exists_max_image c₂.support (fun e : Fin n →₀ ℕ ↦ toLex e) hc₂_ne
  have hLeBar_ne : c₂ eBar ≠ 0 := Finsupp.mem_support_iff.mp heBar_s
  let β : k := ∏ j ∈ J, ((eBar j).factorial : k)
  have hβ_ne : β ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let S_noI : Set (WeylGen n) :=
    Set.univ \ ((fun i : Fin n ↦ Sum.inl (some i)) '' (I : Set (Fin n)))
  have hbase_le_noI : S_base ⊆ S_noI := by
    intro g hg
    refine ⟨Set.mem_univ g, ?_⟩
    rintro ⟨i, hi, rfl⟩
    exact hdisj_I_mid i hi (Or.inl hg)
  have hJ_le_noI : (((fun j : Fin n ↦ Sum.inl (some j)) '' (J : Set (Fin n))) ∪
      ((fun j : Fin n ↦ Sum.inr (some j)) '' (J : Set (Fin n)))) ⊆ S_noI := by
    rintro g (⟨j, hj, rfl⟩ | ⟨j, _, rfl⟩)
    · refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨i, hi, h⟩
      exact (Finset.disjoint_left.mp hIJ hi) (Option.some_injective _ (Sum.inl.inj h) ▸ hj)
    · refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨i, _, h⟩; exact Sum.inl_ne_inr h
  have hcomm_eBar : ∀ P ∈ weylSubalg k n S_base, opDXProd k n eBar * P = P * opDXProd k n eBar := by
    intro P hP
    have h1 : ∀ j ∈ J, opDX k n j * P = P * opDX k n j := by
      intro j hj
      rw [opDX_eq]
      refine commute_opD_of_mem_weylSubalg k n ?_ hP
      rintro (h1 | h2)
      · rcases h1 with h | h <;> cases h
      · obtain ⟨r, _, hrJ, h | h⟩ := hV_sub _ h2
        · exact hrJ (Option.some_injective _ (Sum.inl.inj h) ▸ hj)
        · cases h
    rw [opDXProd_eq]
    have hall : ∀ x ∈ ((List.finRange n).map fun j ↦ opDX k n j ^ eBar j), x * P = P * x := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      by_cases hj : j ∈ J
      · induction eBar j with
        | zero => simp
        | succ t iht => rw [pow_succ', mul_assoc, iht, ← mul_assoc, h1 j hj, mul_assoc]
      · rw [hc₂_supp eBar heBar_s j hj, pow_zero, one_mul, mul_one]
    generalize ((List.finRange n).map fun j ↦ opDX k n j ^ eBar j) = l at hall ⊢
    induction l with
    | nil => simp
    | cons a l ihl =>
      rw [List.prod_cons, mul_assoc, ihl (fun x hx ↦ hall x (List.mem_cons_of_mem a hx)),
        ← mul_assoc, hall a (List.mem_cons_self ..), mul_assoc]
  have hpart2 : ∃ N₁ : Fin n → DiffOpRing k n, (∀ j ∈ J, N₁ j ∈ weylSubalg k n S_noI) ∧
      opDXProd k n eBar * c₁ dBar = β • c₂ eBar + ∑ j ∈ J, N₁ j * opDX k n j := by
    have hterm : ∀ e ∈ c₂.support,
        ∃ N_e : Fin n → DiffOpRing k n, (∀ j ∈ J, N_e j ∈ weylSubalg k n S_noI) ∧
          opDXProd k n eBar * (c₂ e * opXProd k n e) =
            (if e = eBar then β • c₂ eBar else 0) + ∑ j ∈ J, N_e j * opDX k n j := by
      intro e he
      rw [← mul_assoc, hcomm_eBar _ (hc₂_mem e), mul_assoc]
      by_cases heeq : e = eBar
      · subst e
        obtain ⟨N₀, hN₀, heq0⟩ := opDXProd_mul_opXProd_self k n J eBar (hc₂_supp eBar heBar_s)
        refine ⟨fun j ↦ c₂ eBar * N₀ j, fun j hj ↦
          (weylSubalg k n S_noI).mul_mem (weylSubalg_mono k n hbase_le_noI (hc₂_mem eBar))
            (weylSubalg_mono k n hJ_le_noI (hN₀ j hj)), ?_⟩
        rw [heq0, mul_add, mul_smul_comm, mul_one, Finset.mul_sum]
        simp only [↓reduceIte, mul_assoc]
        rfl
      · have hlt_lex : toLex e < toLex eBar :=
          lt_of_le_of_ne (heBar_max e he) (fun h ↦ heeq (ofLex.injective h))
        obtain ⟨j₀, _, hj₀_lt⟩ := hlt_lex
        simp only [ofLex_toLex] at hj₀_lt
        have hj₀J : j₀ ∈ J := by
          by_contra hnj
          have h1 := hc₂_supp e he j₀ hnj
          have h2 := hc₂_supp eBar heBar_s j₀ hnj
          omega
        obtain ⟨N₀, hN₀, heq0⟩ := opDXProd_mul_opXProd_of_lt k n J eBar e
          (hc₂_supp eBar heBar_s) (hc₂_supp e he) j₀ hj₀J hj₀_lt
        refine ⟨fun j ↦ if j = j₀ then c₂ e * N₀ else 0, fun j _ ↦ ?_, ?_⟩
        · by_cases h : j = j₀
          · subst h; simp only [↓reduceIte]
            exact (weylSubalg k n S_noI).mul_mem (weylSubalg_mono k n hbase_le_noI (hc₂_mem e))
              (weylSubalg_mono k n hJ_le_noI hN₀)
          · simp only [h, ↓reduceIte]; exact (weylSubalg k n S_noI).zero_mem
        · simp only [heeq, ↓reduceIte, zero_add]
          rw [heq0, ← mul_assoc, Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro hnj; exact (hnj hj₀J).elim
    choose Ne hNe_mem hNe_eq using hterm
    refine ⟨fun j ↦ ∑ e ∈ c₂.support.attach, Ne e.val e.prop j,
      fun j hj ↦ (weylSubalg k n S_noI).sum_mem fun e _ ↦ hNe_mem e.val e.prop j hj, ?_⟩
    conv_lhs => rw [hc₂_eq]
    rw [Finsupp.sum, Finset.mul_sum, ← Finset.sum_attach]
    have hsum_eq : ∑ e ∈ c₂.support.attach, opDXProd k n eBar * (c₂ e.val * opXProd k n e.val) =
        ∑ e ∈ c₂.support.attach,
          ((if e.val = eBar then β • c₂ eBar else 0) + ∑ j ∈ J, Ne e.val e.prop j * opDX k n j) :=
      Finset.sum_congr rfl fun e _ ↦ hNe_eq e.val e.prop
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · rw [Finset.sum_attach c₂.support (fun e ↦ if e = eBar then β • c₂ eBar else 0),
        Finset.sum_ite_eq' c₂.support eBar]
      simp [heBar_s]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
  obtain ⟨N₁, hN₁_mem, hpart2_eq⟩ := hpart2
  -- Combine Step 1 and Step 2:
  have hDX_eBar_mem : opDXProd k n eBar ∈ weylAlg k n := by
    rw [opDXProd_eq, weylAlg_eq]
    refine list_prod_mem_subalg _ _ ?_
    intro x hx; rw [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx
    exact (weylSubalg k n Set.univ).pow_mem
      (opDX_mem_weylSubalg k n (Set.mem_univ (Sum.inr (some j)))) _
  have hcomm_eBar_dx :
      ∀ i : Fin n, opDXProd k n eBar * opDX k n i = opDX k n i * opDXProd k n eBar := by
    intro i
    rw [← pow_one (opDX k n i), ← opDXProd_single, ← opDXProd_add, add_comm, opDXProd_add]
  refine ⟨(α * β) • c₂ eBar,
    fun i ↦ opDXProd k n eBar * M₁ i,
    fun j ↦ α • N₁ j,
    (weylSubalg k n S_base).smul_mem (hc₂_mem eBar) (α * β),
    smul_ne_zero (mul_ne_zero hα_ne hβ_ne) hLeBar_ne,
    fun i hi ↦ (weylAlg k n).mul_mem hDX_eBar_mem (hM₁_mem i hi),
    fun j hj ↦ (weylSubalg k n S_noI).smul_mem (hN₁_mem j hj) α,
    fun l ↦ ?_⟩
  have hP_eq : (α * β) • c₂ eBar + (∑ i ∈ I, opDX k n i * (opDXProd k n eBar * M₁ i)) +
      ∑ j ∈ J, (α • N₁ j) * opDX k n j = (opDXProd k n eBar * opXProd k n dBar) * T := by
    rw [mul_assoc, hpart1_eq, mul_add, mul_smul_comm, hpart2_eq, smul_add, smul_smul,
      Finset.smul_sum, Finset.mul_sum]
    have h1 : ∑ i ∈ I, opDXProd k n eBar * (opDX k n i * M₁ i) =
        ∑ i ∈ I, opDX k n i * (opDXProd k n eBar * M₁ i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hcomm_eBar_dx i, mul_assoc]
    have h2 : ∑ j ∈ J, α • (N₁ j * opDX k n j) = ∑ j ∈ J, (α • N₁ j) * opDX k n j :=
      Finset.sum_congr rfl fun j _ ↦ (smul_mul_assoc α (N₁ j) (opDX k n j)).symm
    rw [h1, h2]
    abel
  rw [hP_eq, opApply_mul, hT_ann l, opApply_zero_right]

/-- **Corollary (`COR:compatible`, `main.tex:318-324`)**:
If `f_1, …, f_m ∈ U` are `D`-finite over `K`, `J ⊆ {1, …, n}`, `V ⊆ {x_i, ∂_{x_i} | i ∉ J}`
with `|V| = n - |J|`, and `∂_{x_j}(f_l) = 0` for all `j ∈ J` and `l`, then there exists a nonzero
operator `L ∈ k⟨{t, ∂_t} ∪ V⟩` such that `L(f_l) = 0` for all `l`. -/
theorem compatible_systems_corollary {m : ℕ} (f : Fin m → U) (hf : ∀ l, IsDFinite k n U (f l))
    (J : Finset (Fin n)) (V : Finset (WeylGen n))
    (hV_sub : ∀ g ∈ V, ∃ r : Fin n, r ∉ J ∧ (g = Sum.inl (some r) ∨ g = Sum.inr (some r)))
    (hV_card : V.card = n - J.card)
    (hkill : ∀ j ∈ J, ∀ l : Fin m, extDerivX k n U j (f l) = 0) :
    ∃ L ∈ weylSubalg k n ({Sum.inl none, Sum.inr none} ∪ (V : Set (WeylGen n))),
      L ≠ 0 ∧ ∀ l : Fin m, opApply k n U L (f l) = 0 := by
  have hV_sub' : ∀ g ∈ V, ∃ r : Fin n, r ∉ (∅ : Finset (Fin n)) ∧ r ∉ J ∧
      (g = Sum.inl (some r) ∨ g = Sum.inr (some r)) := by
    intro g hg
    obtain ⟨r, hrJ, h⟩ := hV_sub g hg
    exact ⟨r, Finset.notMem_empty r, hrJ, h⟩
  obtain ⟨L, _, N, hLV, hLne, _, _, hP⟩ :=
    basecase_lemma k n U f hf ∅ J (Finset.disjoint_empty_left J) V hV_sub' (by simpa using hV_card)
  refine ⟨L, hLV, hLne, fun l ↦ ?_⟩
  have hPl := hP l
  simp only [Finset.sum_empty, add_zero] at hPl
  rw [opApply_add_left, opApply_sum_left] at hPl
  have hsum0 : ∑ j ∈ J, opApply k n U (N j * opDX k n j) (f l) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [opApply_mul, opDX_eq, opApply_opD]
    have h0 : DiffExtension.deriv (k := k) (n := n) (U := U) (some j) (f l) = 0 := by
      simpa [extDerivX_eq] using hkill j hj l
    rw [h0, opApply_zero_right]
  rw [hsum0, add_zero] at hPl
  exact hPl

end BaseCase

end Papers.arxiv_2101_06576
