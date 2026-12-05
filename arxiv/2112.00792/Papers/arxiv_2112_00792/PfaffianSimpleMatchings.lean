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

public import Papers.arxiv_2112_00792.PfaffianClows
public import Papers.arxiv_2112_00792.PfaffianMatching

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pair Permutations and Simple Clow Permutations

Helper module for the Mahajan–Subramanya–Vinay (2004) Pfaffian ABP construction:
relates block-preserving permutations, matching involutions, and the signed edge
product of a simple valid clow sequence (`sign_mul_matchingProd_clowSeqPerm`).
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix

section PairPermutations

/-- Lifting a permutation `b : Equiv.Perm (Fin t)` of blocks to the permutation of `Fin (2 * t)`
that moves each block `{2*i, 2*i+1}` rigidly to `{2*(b i), 2*(b i)+1}`. -/
@[expose] def pairPerm {t : ℕ} (b : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (2 * t)) where
  toFun x := ⟨2 * (b (blockOf x)).1 + x.1 % 2, by omega⟩
  invFun x := ⟨2 * (b.symm (blockOf x)).1 + x.1 % 2, by omega⟩
  left_inv x := by
    ext; dsimp only
    have hblk : blockOf (⟨2 * (b (blockOf x)).1 + x.1 % 2, by omega⟩ : Fin (2 * t)) =
        b (blockOf x) := by ext; simp [blockOf_def]; omega
    have hmod : (2 * (b (blockOf x)).1 + x.1 % 2) % 2 = x.1 % 2 := by omega
    rw [hblk, Equiv.symm_apply_apply, hmod]
    simp only [blockOf_def]
    omega
  right_inv x := by
    ext; dsimp only
    have hblk : blockOf (⟨2 * (b.symm (blockOf x)).1 + x.1 % 2, by omega⟩ : Fin (2 * t)) =
        b.symm (blockOf x) := by ext; simp [blockOf_def]; omega
    have hmod : (2 * (b.symm (blockOf x)).1 + x.1 % 2) % 2 = x.1 % 2 := by omega
    rw [hblk, Equiv.apply_symm_apply, hmod]
    simp only [blockOf_def]
    omega

theorem pairPerm_one {t : ℕ} : pairPerm (1 : Equiv.Perm (Fin t)) = 1 := by
  ext x; simp [pairPerm, blockOf_def]; omega

theorem pairPerm_mul {t : ℕ} (b₁ b₂ : Equiv.Perm (Fin t)) :
    pairPerm (b₁ * b₂) = pairPerm b₁ * pairPerm b₂ := by
  ext x
  simp only [pairPerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk]
  have hblk : blockOf (⟨2 * (b₂ (blockOf x)).1 + x.1 % 2, by omega⟩ : Fin (2 * t)) =
      b₂ (blockOf x) := by ext; simp [blockOf_def]; omega
  have hmod : (2 * (b₂ (blockOf x)).1 + x.1 % 2) % 2 = x.1 % 2 := by omega
  simp only [hblk, hmod]

/-- Every block-pair permutation `pairPerm b` is EVEN (`sign = 1`). -/
theorem sign_pairPerm {t : ℕ} (b : Equiv.Perm (Fin t)) :
    Equiv.Perm.sign (pairPerm b) = 1 := by
  induction b using Equiv.Perm.swap_induction_on with
  | one => rw [pairPerm_one, map_one]
  | swap_mul f i j hij ih =>
    rw [pairPerm_mul, map_mul, ih, mul_one]
    let eᵢ : Fin (2 * t) := ⟨2 * i.1, by omega⟩
    let eⱼ : Fin (2 * t) := ⟨2 * j.1, by omega⟩
    let oᵢ : Fin (2 * t) := ⟨2 * i.1 + 1, by omega⟩
    let oⱼ : Fin (2 * t) := ⟨2 * j.1 + 1, by omega⟩
    have he_ne : eᵢ ≠ eⱼ := fun h =>
      hij (Fin.ext (by have := congrArg Fin.val h; dsimp [eᵢ, eⱼ] at this; omega))
    have ho_ne : oᵢ ≠ oⱼ := fun h =>
      hij (Fin.ext (by have := congrArg Fin.val h; dsimp [oᵢ, oⱼ] at this; omega))
    have hsw : pairPerm (Equiv.swap i j) = Equiv.swap eᵢ eⱼ * Equiv.swap oᵢ oⱼ := by
      ext x
      simp only [pairPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hxi : blockOf x = i
      · have hx1 : x = eᵢ ∨ x = oᵢ := by
          have : x.1 / 2 = i.1 := congrArg Fin.val hxi
          by_cases hm : x.1 % 2 = 0
          · exact Or.inl (Fin.ext (by dsimp [eᵢ]; omega))
          · exact Or.inr (Fin.ext (by dsimp [oᵢ]; omega))
        rcases hx1 with rfl | rfl
        · have hne1 : eᵢ ≠ oᵢ := by
            intro h; have := congrArg Fin.val h; dsimp [eᵢ, oᵢ] at this; omega
          have hne2 : eᵢ ≠ oⱼ := by
            intro h; have := congrArg Fin.val h; dsimp [eᵢ, oⱼ] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left]
          simp [hxi, eᵢ, eⱼ]
        · have hne1 : oⱼ ≠ eᵢ := by
            intro h; have := congrArg Fin.val h; dsimp [eᵢ, oⱼ] at this; omega
          have hne2 : oⱼ ≠ eⱼ := by
            intro h; have := congrArg Fin.val h; dsimp [eⱼ, oⱼ] at this; omega
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          simp [hxi, oᵢ, oⱼ]
      · by_cases hxj : blockOf x = j
        · have hx1 : x = eⱼ ∨ x = oⱼ := by
            have : x.1 / 2 = j.1 := congrArg Fin.val hxj
            by_cases hm : x.1 % 2 = 0
            · exact Or.inl (Fin.ext (by dsimp [eⱼ]; omega))
            · exact Or.inr (Fin.ext (by dsimp [oⱼ]; omega))
          rcases hx1 with rfl | rfl
          · have hne1 : eⱼ ≠ oᵢ := by
              intro h; have := congrArg Fin.val h; dsimp [eⱼ, oᵢ] at this; omega
            have hne2 : eⱼ ≠ oⱼ := by
              intro h; have := congrArg Fin.val h; dsimp [eⱼ, oⱼ] at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
            simp [hxj, eᵢ, eⱼ]
          · have hne1 : oᵢ ≠ eᵢ := by
              intro h; have := congrArg Fin.val h; dsimp [eᵢ, oᵢ] at this; omega
            have hne2 : oᵢ ≠ eⱼ := by
              intro h; have := congrArg Fin.val h; dsimp [eⱼ, oᵢ] at this; omega
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            simp [hxj, oᵢ, oⱼ]
        · have hne_ei : x ≠ eᵢ := fun h => hxi (by subst h; ext; simp [blockOf_def, eᵢ])
          have hne_ej : x ≠ eⱼ := fun h => hxj (by subst h; ext; simp [blockOf_def, eⱼ])
          have hne_oi : x ≠ oᵢ := fun h => hxi (by subst h; ext; simp [blockOf_def, oᵢ]; omega)
          have hne_oj : x ≠ oⱼ := fun h => hxj (by subst h; ext; simp [blockOf_def, oⱼ]; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hne_oi hne_oj,
            Equiv.swap_apply_of_ne_of_ne hne_ei hne_ej,
            Equiv.swap_apply_of_ne_of_ne hxi hxj]
          simp [blockOf_def]; omega
    rw [hsw, map_mul, Equiv.Perm.sign_swap he_ne, Equiv.Perm.sign_swap ho_ne]
    simp

/-- The fixed-point-free involution `matePerm` swapping `2*i ↔ 2*i+1`. -/
@[expose] def matePerm (t : ℕ) : Equiv.Perm (Fin (2 * t)) where
  toFun := mate
  invFun := mate
  left_inv := mate_mate
  right_inv := mate_mate

theorem matePerm_apply (t : ℕ) (x : Fin (2 * t)) : matePerm t x = mate x := rfl

theorem matePerm_inv (t : ℕ) : (matePerm t)⁻¹ = matePerm t := by
  ext x; rfl

/-- Flipping a subset `S : Finset (Fin t)` of 2-element blocks `{2*i, 2*i+1}`. -/
@[expose] def flipBlocks {t : ℕ} (S : Finset (Fin t)) : Equiv.Perm (Fin (2 * t)) where
  toFun x := if blockOf x ∈ S then mate x else x
  invFun x := if blockOf x ∈ S then mate x else x
  left_inv x := by
    by_cases h : blockOf x ∈ S <;> simp [h, blockOf_mate, mate_mate]
  right_inv x := by
    by_cases h : blockOf x ∈ S <;> simp [h, blockOf_mate, mate_mate]

theorem sign_flipBlocks {t : ℕ} (S : Finset (Fin t)) :
    Equiv.Perm.sign (flipBlocks S) = (-1 : ℤˣ) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : flipBlocks (∅ : Finset (Fin t)) = 1 := by ext x; simp [flipBlocks]
    rw [h1, map_one, Finset.card_empty, pow_zero]
  | insert i S hi ih =>
    have hmul : flipBlocks (insert i S) =
        Equiv.swap (evenVert i) (mate (evenVert i)) * flipBlocks S := by
      ext x
      simp only [flipBlocks, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
        Finset.mem_insert]
      by_cases hxi : blockOf x = i
      · have hnotS : blockOf x ∉ S := hxi ▸ hi
        rw [ite_eq_left (Or.inl hxi), ite_eq_right hnotS]
        have hx : x = evenVert i ∨ x = mate (evenVert i) :=
          blockOf_eq_iff.1 ((blockOf_evenVert i).trans hxi.symm)
        rcases hx with rfl | rfl
        · rw [Equiv.swap_apply_left]
        · rw [Equiv.swap_apply_right, mate_mate]
      · simp only [hxi, false_or]
        have hne1 : (if blockOf x ∈ S then mate x else x) ≠ evenVert i := by
          intro h; apply hxi
          have hb := congrArg blockOf h
          rw [blockOf_evenVert] at hb
          by_cases hS : blockOf x ∈ S <;> simpa [hS, blockOf_mate] using hb
        have hne2 : (if blockOf x ∈ S then mate x else x) ≠ mate (evenVert i) := by
          intro h; apply hxi
          have hb := congrArg blockOf h
          rw [blockOf_mate, blockOf_evenVert] at hb
          by_cases hS : blockOf x ∈ S <;> simpa [hS, blockOf_mate] using hb
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rw [hmul, map_mul, Equiv.Perm.sign_swap (mate_ne _).symm, ih,
      Finset.card_insert_of_notMem hi, pow_succ']

/-- The fixed-point-free matching involution `π ∘ matePerm ∘ π⁻¹` induced by a permutation `π`
(pairing `π (2*i) ↔ π (2*i+1)`). -/
@[expose] def matchingInvolution {t : ℕ} (π : Equiv.Perm (Fin (2 * t))) :
    Equiv.Perm (Fin (2 * t)) :=
  π * matePerm t * π⁻¹

theorem matchingInvolution_def {t : ℕ} (π : Equiv.Perm (Fin (2 * t))) :
    matchingInvolution π = π * matePerm t * π⁻¹ := rfl

theorem matchingInvolution_self {t : ℕ} (π : Equiv.Perm (Fin (2 * t))) (x : Fin (2 * t)) :
    matchingInvolution π (matchingInvolution π x) = x := by
  simp [matchingInvolution, matePerm, mate_mate]

theorem matchingInvolution_ne {t : ℕ} (π : Equiv.Perm (Fin (2 * t))) (x : Fin (2 * t)) :
    matchingInvolution π x ≠ x := by
  simp only [matchingInvolution, Equiv.Perm.coe_mul, Function.comp_apply, matePerm, Equiv.coe_fn_mk]
  intro h
  exact mate_ne (π⁻¹ x) (π.injective (by simpa using h))

/-- If two permutations `π₁, π₂` induce the same unordered perfect matching (`matchingInvolution`),
then `sign(π₁) * matchingProd A π₁ = sign(π₂) * matchingProd A π₂` for every alternating `A`! -/
theorem sign_mul_matchingProd_eq_of_same_matching {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    {π₁ π₂ : Equiv.Perm (Fin (2 * t))}
    (hmatch : matchingInvolution π₁ = matchingInvolution π₂) :
    ((Equiv.Perm.sign π₁ : ℤ) : R) * matchingProd A π₁ =
      ((Equiv.Perm.sign π₂ : ℤ) : R) * matchingProd A π₂ := by
  classical
  -- `τ := π₂⁻¹ * π₁` commutes with `matePerm t`, so `τ = pairPerm b * flipBlocks S`!
  let τ : Equiv.Perm (Fin (2 * t)) := π₂⁻¹ * π₁
  have hcomm : ∀ x, τ (mate x) = mate (τ x) := by
    intro x
    have h1 := congrArg (fun f => f (π₁ x)) hmatch
    simp only [matchingInvolution, Equiv.Perm.coe_mul, Function.comp_apply, matePerm,
      Equiv.coe_fn_mk, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
    have h2 := congrArg (fun y => π₂⁻¹ y) h1
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h2
    simpa [τ, Equiv.Perm.coe_mul] using h2
  have hblk_pres : ∀ x y, blockOf x = blockOf y → blockOf (τ x) = blockOf (τ y) := by
    intro x y hxy
    rcases blockOf_eq_iff.1 hxy with rfl | rfl
    · rfl
    · rw [hcomm, blockOf_mate]
  -- Define `b : Equiv.Perm (Fin t)` by `b i := blockOf (τ (evenVert i))`.
  have hb_inj : Function.Injective (fun i : Fin t => blockOf (τ (evenVert i))) := by
    intro i j hij
    rcases blockOf_eq_iff.1 hij with heq | hmate
    · have := τ.injective heq.symm
      rw [← blockOf_evenVert i, ← blockOf_evenVert j, this]
    · have := τ.injective (hmate.trans (hcomm (evenVert i)).symm)
      have hb := congrArg blockOf this
      rw [blockOf_evenVert, blockOf_mate, blockOf_evenVert] at hb
      exact hb.symm
  let b : Equiv.Perm (Fin t) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hb_inj)
  let S : Finset (Fin t) := Finset.univ.filter fun i : Fin t => (τ (evenVert i)).1 % 2 ≠ 0
  have hτ_eq : τ = pairPerm b * flipBlocks S := by
    ext x
    have hx_cases : x = evenVert (blockOf x) ∨ x = mate (evenVert (blockOf x)) :=
      blockOf_eq_iff.1 (blockOf_evenVert (blockOf x))
    have hev_eq : ∀ i : Fin t, τ (evenVert i) = (pairPerm b * flipBlocks S) (evenVert i) := by
      intro i
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, flipBlocks, Equiv.coe_fn_mk,
        blockOf_evenVert, S, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hmod : (τ (evenVert i)).1 % 2 = 0
      · rw [ite_eq_right (not_not.2 hmod)]
        simp only [pairPerm, Equiv.coe_fn_mk]
        have hbval : (b i).1 = (τ (evenVert i)).1 / 2 := rfl
        ext; dsimp only; rw [blockOf_evenVert, hbval, evenVert_mod]; omega
      · rw [ite_eq_left hmod]
        simp only [pairPerm, Equiv.coe_fn_mk]
        have hmod_m : (mate (evenVert i)).1 % 2 = 1 := by
          change (if (2 * i.1) % 2 = 0 then 2 * i.1 + 1 else 2 * i.1 - 1) % 2 = 1
          split_ifs <;> omega
        have hbval : (b i).1 = (τ (evenVert i)).1 / 2 := rfl
        ext; dsimp only; rw [blockOf_mate, blockOf_evenVert, hbval, hmod_m]; omega
    rcases hx_cases with hx | hx
    · rw [hx, hev_eq]
    · rw [hx, hcomm, hev_eq]
      -- `pairPerm b * flipBlocks S` also commutes with `mate`!
      have hpf_comm : ∀ y, (pairPerm b * flipBlocks S) (mate y) =
          mate ((pairPerm b * flipBlocks S) y) := by
        intro y
        have h1 : flipBlocks S (mate y) = mate (flipBlocks S y) := by
          simp only [flipBlocks, Equiv.coe_fn_mk, blockOf_mate]
          split_ifs <;> simp [mate_mate]
        have h2 : ∀ z, pairPerm b (mate z) = mate (pairPerm b z) := by
          intro z
          ext
          change 2 * (b (blockOf (mate z))).1 + (mate z).1 % 2 =
            if (2 * (b (blockOf z)).1 + z.1 % 2) % 2 = 0 then
              (2 * (b (blockOf z)).1 + z.1 % 2) + 1
            else (2 * (b (blockOf z)).1 + z.1 % 2) - 1
          rw [blockOf_mate]
          simp only [mate_def]; split_ifs <;> omega
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]
      rw [hpf_comm]
  have hπ₁ : π₁ = π₂ * (pairPerm b * flipBlocks S) := by
    rw [← hτ_eq]; simp [τ]
  rw [hπ₁, map_mul, map_mul, sign_pairPerm, one_mul, sign_flipBlocks]
  -- Now compare `matchingProd A (π₂ * (pairPerm b * flipBlocks S))` with `matchingProd A π₂`!
  have hprod : matchingProd A (π₂ * (pairPerm b * flipBlocks S)) =
      ((-1 : R) ^ S.card) * matchingProd A π₂ := by
    simp only [matchingProd_def]
    have hterm : ∀ i : Fin t,
        A ((π₂ * (pairPerm b * flipBlocks S)) ⟨2 * i.1, by omega⟩)
          ((π₂ * (pairPerm b * flipBlocks S)) ⟨2 * i.1 + 1, by omega⟩) =
        (if i ∈ S then (-1 : R) else 1) *
          A (π₂ ⟨2 * (b i).1, by omega⟩) (π₂ ⟨2 * (b i).1 + 1, by omega⟩) := by
      intro i
      have he : (⟨2 * i.1, by omega⟩ : Fin (2 * t)) = evenVert i := rfl
      have ho : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * t)) = mate (evenVert i) := by
        ext; simp [mate_def, evenVert_def]
      rw [he, ho]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, flipBlocks, Equiv.coe_fn_mk,
        blockOf_mate, blockOf_evenVert]
      have h1_ev : pairPerm b (evenVert i) = ⟨2 * (b i).1, by omega⟩ := by
        ext; dsimp only [pairPerm, Equiv.coe_fn_mk]
        rw [blockOf_evenVert, evenVert_mod]; omega
      have h1_od : pairPerm b (mate (evenVert i)) = ⟨2 * (b i).1 + 1, by omega⟩ := by
        ext; dsimp only [pairPerm, Equiv.coe_fn_mk]
        rw [blockOf_mate, blockOf_evenVert]
        have hmod_m : (mate (evenVert i)).1 % 2 = 1 := by
          change (if (2 * i.1) % 2 = 0 then 2 * i.1 + 1 else 2 * i.1 - 1) % 2 = 1
          split_ifs <;> omega
        rw [hmod_m]
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte, mate_mate, h1_od, h1_ev]
        rw [hA.2]; ring
      · simp only [hiS, ↓reduceIte, one_mul, h1_ev, h1_od]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1; simp
    · exact Equiv.prod_comp b (fun j : Fin t =>
        A (π₂ ⟨2 * j.1, by omega⟩) (π₂ ⟨2 * j.1 + 1, by omega⟩))
  rw [hprod]
  push_cast
  have hsq : (-1 : R) ^ S.card * (-1 : R) ^ S.card = 1 := by
    rw [← mul_pow]; norm_num
  calc
    ((Equiv.Perm.sign π₂ : ℤ) : R) * (-1 : R) ^ S.card *
        ((-1 : R) ^ S.card * matchingProd A π₂)
      = ((Equiv.Perm.sign π₂ : ℤ) : R) * ((-1 : R) ^ S.card * (-1 : R) ^ S.card) *
          matchingProd A π₂ := by ring
    _ = ((Equiv.Perm.sign π₂ : ℤ) : R) * matchingProd A π₂ := by rw [hsq, mul_one]

/-- Two canonical matchings with the same `matchingInvolution` are EQUAL! -/
theorem canonicalMatching_eq_of_same_matching {t : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (2 * t))}
    (h1 : IsCanonicalMatching σ₁) (h2 : IsCanonicalMatching σ₂)
    (hmatch : matchingInvolution σ₁ = matchingInvolution σ₂) : σ₁ = σ₂ := by
  -- The set of first endpoints `{σ (2*i) | i}` equals `{x | x < matchingInvolution σ x}`!
  have hlt_iff : ∀ {σ : Equiv.Perm (Fin (2 * t))}, IsCanonicalMatching σ →
      ∀ x, x < matchingInvolution σ x ↔ (σ⁻¹ x).1 % 2 = 0 := by
    intro σ hσ x
    let k := σ⁻¹ x
    have hx : x = σ k := (Equiv.apply_symm_apply σ x).symm
    have hinv : matchingInvolution σ x = σ (mate k) := by
      simp [matchingInvolution, matePerm, k]
    change x < matchingInvolution σ x ↔ k.1 % 2 = 0
    rw [hinv]; conv_lhs => rw [hx]
    by_cases hmod : k.1 % 2 = 0
    · have hk0 : σ k = σ ⟨2 * (k.1 / 2), by omega⟩ :=
        congrArg σ (Fin.ext (by dsimp; omega))
      have hkm : mate k = ⟨2 * (k.1 / 2) + 1, by omega⟩ := Fin.ext (by simp [mate_def, hmod]; omega)
      simp only [hmod, iff_true]
      rw [hkm, hk0]
      exact hσ.1 ⟨k.1 / 2, by omega⟩
    · have hk1 : σ k = σ ⟨2 * (k.1 / 2) + 1, by omega⟩ :=
        congrArg σ (Fin.ext (by dsimp; omega))
      have hkm : mate k = ⟨2 * (k.1 / 2), by omega⟩ := Fin.ext (by simp [mate_def, hmod]; omega)
      simp only [hmod, iff_false]
      rw [hkm, hk1]
      exact not_lt.2 (le_of_lt (hσ.1 ⟨k.1 / 2, by omega⟩))
  -- Therefore the strictly increasing functions `i ↦ σ₁ (2*i)` and `i ↦ σ₂ (2*i)` have the SAME
  -- range,
  -- hence are EQUAL!
  have hev_eq : ∀ i : Fin t, σ₁ ⟨2 * i.1, by omega⟩ = σ₂ ⟨2 * i.1, by omega⟩ := by
    let f₁ : Fin t → Fin (2 * t) := fun i => σ₁ ⟨2 * i.1, by omega⟩
    let f₂ : Fin t → Fin (2 * t) := fun i => σ₂ ⟨2 * i.1, by omega⟩
    have hf₁_mono : StrictMono f₁ := fun a b hab => h1.2 a b hab
    have hf₂_mono : StrictMono f₂ := fun a b hab => h2.2 a b hab
    have hrange : Set.range f₁ = Set.range f₂ := by
      ext x
      have hmem : ∀ {σ : Equiv.Perm (Fin (2 * t))}, IsCanonicalMatching σ →
          (x ∈ Set.range (fun i : Fin t => σ ⟨2 * i.1, by omega⟩) ↔
            x < matchingInvolution σ x) := by
        intro σ hσ
        rw [hlt_iff hσ]
        constructor
        · rintro ⟨i, rfl⟩; simp
        · intro hmod
          refine ⟨⟨(σ⁻¹ x).1 / 2, by omega⟩, ?_⟩
          have hfin : (⟨2 * ((σ⁻¹ x).1 / 2), by omega⟩ : Fin (2 * t)) = σ⁻¹ x := by
            apply Fin.ext
            change 2 * ((σ⁻¹ x).1 / 2) = (σ⁻¹ x).1
            omega
          exact (congrArg σ hfin).trans (Equiv.apply_symm_apply σ x)
      rw [hmem h1, hmem h2, hmatch]
    -- Two strict-mono functions `Fin t → Fin (2 * t)` with the same range are equal!
    have hfeq : f₁ = f₂ := by
      funext i
      have hset : Finset.univ.image f₁ = Finset.univ.image f₂ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact Set.ext_iff.1 hrange x
      have horder : ∀ (k : ℕ) (hk : k < t), f₁ ⟨k, hk⟩ = f₂ ⟨k, hk⟩ := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hk
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : f₁ ⟨k, hk⟩ ∈ Finset.univ.image f₂ := by
              rw [← hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rcases Finset.mem_image.1 hmem with ⟨j, _, hj⟩
            have hjk : j.1 < k := by
              by_contra hge
              have hle : (⟨k, hk⟩ : Fin t) ≤ j := Fin.le_def.2 (Nat.le_of_not_lt hge)
              have := hf₂_mono.monotone hle
              rw [hj] at this
              exact not_lt_of_ge this hlt
            have hprev := ih j.1 hjk j.2
            have hlt1 : f₁ j < f₁ ⟨k, hk⟩ := hf₁_mono (Fin.lt_def.2 hjk)
            rw [hprev, hj] at hlt1
            exact lt_irrefl _ hlt1
          · have hmem : f₂ ⟨k, hk⟩ ∈ Finset.univ.image f₁ := by
              rw [hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rcases Finset.mem_image.1 hmem with ⟨j, _, hj⟩
            have hjk : j.1 < k := by
              by_contra hge
              have hle : (⟨k, hk⟩ : Fin t) ≤ j := Fin.le_def.2 (Nat.le_of_not_lt hge)
              have := hf₁_mono.monotone hle
              rw [hj] at this
              exact not_lt_of_ge this hgt
            have hprev := ih j.1 hjk j.2
            have hlt2 : f₂ j < f₂ ⟨k, hk⟩ := hf₂_mono (Fin.lt_def.2 hjk)
            rw [← hprev, hj] at hlt2
            exact lt_irrefl _ hlt2
      exact horder i.1 i.2
    intro i; exact congrFun hfeq i
  ext x
  by_cases hmod : x.1 % 2 = 0
  · have hx : x = ⟨2 * (x.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hx]; exact congrArg Fin.val (hev_eq ⟨x.1 / 2, by omega⟩)
  · have hx : x = mate ⟨2 * (x.1 / 2), by omega⟩ := Fin.ext (by simp [mate_def]; omega)
    rw [hx]
    have h1m : σ₁ (mate ⟨2 * (x.1 / 2), by omega⟩) =
        matchingInvolution σ₁ (σ₁ ⟨2 * (x.1 / 2), by omega⟩) := by
      simp [matchingInvolution, matePerm]
    have h2m : σ₂ (mate ⟨2 * (x.1 / 2), by omega⟩) =
        matchingInvolution σ₂ (σ₂ ⟨2 * (x.1 / 2), by omega⟩) := by
      simp [matchingInvolution, matePerm]
    rw [h1m, h2m, hmatch, hev_eq ⟨x.1 / 2, by omega⟩]

end PairPermutations

section SimpleClowsToMatchings

/-- Cycle permutation of `Fin (2 * t)` induced by a simple clow `c = v₀ :: ws`:
on the `2k` vertices in blocks of `c`, maps `(v_j, mate v_j)` cyclically by shifting left 1
(i.e. `v₀ ↦ mate v₀ ↦ v₁ ↦ mate v₁ ↦ ... ↦ mate v_{k-1} ↦ v₀`).
More directly, we build the list of `2 * t` vertices `clowSeqVerts C` for any clow sequence `C`. -/
@[expose] def clowVerts {t : ℕ} : List (Fin (2 * t)) → List (Fin (2 * t))
  | [] => []
  | v₀ :: ws => ((v₀ :: ws).flatMap fun v => [v, mate v]).drop 1 ++ [v₀]

theorem clowVerts_nil {t : ℕ} : clowVerts ([] : List (Fin (2 * t))) = [] := rfl

theorem clowVerts_cons {t : ℕ} (v₀ : Fin (2 * t)) (ws : List (Fin (2 * t))) :
    clowVerts (v₀ :: ws) = ((v₀ :: ws).flatMap fun v => [v, mate v]).drop 1 ++ [v₀] := rfl

/-- Concatenate the vertex lists `clowVerts c` across all clows `c` in a clow sequence `C`. -/
@[expose] def clowSeqVerts {t : ℕ} (C : List (List (Fin (2 * t)))) : List (Fin (2 * t)) :=
  (C.map clowVerts).flatten

theorem clowSeqVerts_def {t : ℕ} (C : List (List (Fin (2 * t)))) :
    clowSeqVerts C = (C.map clowVerts).flatten := rfl

theorem clowVerts_length {t : ℕ} (c : List (Fin (2 * t))) :
    (clowVerts c).length = 2 * c.length := by
  cases c with
  | nil => simp [clowVerts]
  | cons v₀ ws =>
    simp [clowVerts, List.length_flatMap]
    omega

theorem clowSeqVerts_length {t : ℕ} (C : List (List (Fin (2 * t)))) :
    (clowSeqVerts C).length = 2 * (C.map List.length).sum := by
  induction C with
  | nil => simp [clowSeqVerts]
  | cons c cs ih =>
    simp only [clowSeqVerts, List.map_cons, List.flatten_cons, List.length_append,
      clowVerts_length, List.sum_cons] at ih ⊢
    rw [ih]; omega

theorem length_flatMap_pair {t : ℕ} (L : List (Fin (2 * t))) :
    (L.flatMap fun v => [v, mate v]).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons v vs ih => simp [ih]; omega

theorem clowVerts_perm_pairVerts {t : ℕ} (c : List (Fin (2 * t))) :
    (clowVerts c).Perm (c.flatMap fun v => [v, mate v]) := by
  cases c with
  | nil => exact List.Perm.refl _
  | cons v₀ ws =>
    simp only [clowVerts, List.flatMap_cons, List.cons_append, List.nil_append,
      List.drop_succ_cons, List.drop_zero]
    exact List.perm_append_singleton v₀ (mate v₀ :: ws.flatMap fun v => [v, mate v])

theorem clowSeqVerts_nodup {t : ℕ} {C : List (List (Fin (2 * t)))}
    (hs : IsSimpleClowSeq C) : (clowSeqVerts C).Nodup := by
  have hperm : ∀ D : List (List (Fin (2 * t))),
      (clowSeqVerts D).Perm (D.flatten.flatMap fun v => [v, mate v]) := by
    intro D
    induction D with
    | nil => exact List.Perm.refl _
    | cons c cs ih =>
      change (clowVerts c ++ clowSeqVerts cs).Perm _
      rw [List.flatten_cons, List.flatMap_append]
      exact (clowVerts_perm_pairVerts c).append ih
  rw [(hperm C).nodup_iff]
  have hnd : ∀ (L : List (Fin (2 * t))), (L.map blockOf).Nodup →
      (L.flatMap fun v => [v, mate v]).Nodup := by
    intro L
    induction L with
    | nil => intro _; exact List.nodup_nil
    | cons v vs ih =>
      intro hL
      rw [List.map_cons, List.nodup_cons] at hL
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨?_, ?_, ih hL.2⟩
      · intro hmem
        rcases List.mem_cons.1 hmem with h1 | h2
        · exact mate_ne v h1.symm
        · rcases List.mem_flatMap.1 h2 with ⟨w, hw, hvw⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvw
          have hblk : blockOf v = blockOf w := by
            rcases hvw with rfl | rfl
            · rfl
            · exact blockOf_mate w
          exact hL.1 (hblk ▸ List.mem_map_of_mem hw)
      · intro hmem
        rcases List.mem_flatMap.1 hmem with ⟨w, hw, hvw⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvw
        have hblk : blockOf v = blockOf w := by
          rcases hvw with h1 | h1
          · rw [← blockOf_mate v, h1]
          · rw [← blockOf_mate v, h1, blockOf_mate]
        exact hL.1 (hblk ▸ List.mem_map_of_mem hw)
  exact hnd C.flatten hs

/-- The permutation `π_C : Equiv.Perm (Fin (2 * t))` listing the edges of a simple valid clow
sequence `C` in pairs `((π_C (2*i), π_C (2*i+1)))`. -/
@[expose] noncomputable def clowSeqPerm {t : ℕ} (ht : 0 < t) {C : List (List (Fin (2 * t)))}
    (hval : IsValidClowSeq ht C) (hs : IsSimpleClowSeq C) : Equiv.Perm (Fin (2 * t)) :=
  let L := clowSeqVerts C
  have hlen : L.length = 2 * t := by rw [clowSeqVerts_length, hval.1]
  have hnd : L.Nodup := clowSeqVerts_nodup hs
  have hinj : Function.Injective (fun i : Fin (2 * t) => L[i.1]'(by omega)) := by
    intro i j hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hEq)
  Equiv.ofBijective (fun i : Fin (2 * t) => L[i.1]'(by omega))
    (Finite.injective_iff_bijective.1 hinj)

/-- Cyclic shift `i ↦ (i + 1) % n` on `Fin n` for `1 ≤ n`. -/
private def rotFin (n : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext; dsimp only
    have hi2 := i.2
    by_cases hi : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hi, show i.1 + 1 + n - 1 = i.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
    · have hi' : i.1 + 1 = n := by omega
      rw [hi', Nat.mod_self, show 0 + n - 1 = i.1 by omega, Nat.mod_eq_of_lt hi2]
  right_inv i := by
    ext; dsimp only
    have hi2 := i.2
    by_cases hi : i.1 = 0
    · rw [hi]
      have h1 : (0 + n - 1) % n = n - 1 := by
        rw [show 0 + n - 1 = n - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
    · have h1 : (i.1 + n - 1) % n = i.1 - 1 := by
        rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi2]

/-- Helper: moving the head of a list of length `2k` to the end shifts every position left by 1,
which on `Fin (2k)` is a single `2k`-cycle of sign `(-1)^(2k - 1) = -1`! -/
private theorem sign_rotBlock {k : ℕ} (hk : 1 ≤ k) :
    Equiv.Perm.sign (rotFin (2 * k) (by omega)) = -1 := by
  have hgen : ∀ (n : ℕ) (hn : 1 ≤ n), Equiv.Perm.sign (rotFin n hn) = (-1 : ℤˣ) ^ (n - 1) := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ m ih =>
      intro _
      cases m with
      | zero =>
        have h1 : rotFin 1 (by omega) = 1 := by ext i; simp [Fin.eq_zero i]
        rw [h1, map_one]; simp
      | succ m' =>
        let r' := rotFin (m' + 1) (by omega)
        let e : Fin (m' + 1) ⊕ Fin 1 ≃ Fin (m' + 2) := finSumFinEquiv
        let liftR : Equiv.Perm (Fin (m' + 2)) :=
          e.permCongr (Equiv.Perm.sumCongr r' (1 : Equiv.Perm (Fin 1)))
        have hlift_cast : ∀ y : Fin (m' + 1), liftR y.castSucc = (r' y).castSucc := by
          intro y
          have he : e.symm y.castSucc = Sum.inl y := by
            apply e.injective; rw [Equiv.apply_symm_apply]; ext; simp [e]
          simp only [liftR, Equiv.permCongr_apply, he, Equiv.Perm.sumCongr_apply, Sum.map_inl]
          ext; simp [e]
        have hlift_last : liftR (Fin.last (m' + 1)) = Fin.last (m' + 1) := by
          have he : e.symm (Fin.last (m' + 1)) = Sum.inr 0 := by
            apply e.injective; rw [Equiv.apply_symm_apply]; ext; simp [e]
          simp only [liftR, Equiv.permCongr_apply, he, Equiv.Perm.sumCongr_apply, Sum.map_inr,
            Equiv.Perm.one_apply]
          ext; simp [e]
        have hfac : rotFin (m' + 2) (by omega) =
            liftR * Equiv.swap (Fin.last (m' + 1)) (Fin.castSucc (Fin.last m')) := by
          ext x
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          by_cases hx1 : x = Fin.last (m' + 1)
          · subst hx1
            rw [Equiv.swap_apply_left, hlift_cast]
            simp [r', rotFin]
          · by_cases hx2 : x = Fin.castSucc (Fin.last m')
            · subst hx2
              rw [Equiv.swap_apply_right, hlift_last]
              simp [rotFin, Nat.mod_eq_of_lt (show m' + 1 < m' + 2 by omega)]
            · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
              have hxlt : x.1 < m' := by
                have h1 : x.1 ≠ m' + 1 := fun h => hx1 (Fin.ext h)
                have h2 : x.1 ≠ m' := fun h => hx2 (Fin.ext h)
                omega
              have hx_eq : x = (⟨x.1, by omega⟩ : Fin (m' + 1)).castSucc := Fin.ext rfl
              conv_rhs => rw [hx_eq, hlift_cast]
              simp only [Fin.val_castSucc, r', rotFin, Equiv.coe_fn_mk]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hne : (Fin.last (m' + 1) : Fin (m' + 2)) ≠ Fin.castSucc (Fin.last m') := by
          intro h; have := congrArg Fin.val h; simp at this
        have hsign_lift : Equiv.Perm.sign liftR = Equiv.Perm.sign r' := by
          simp [liftR]
        rw [hfac, map_mul, hsign_lift, ih (by omega), Equiv.Perm.sign_swap hne]
        simp [pow_succ]
  have h := hgen (2 * k) (by omega)
  have hodd : (-1 : ℤˣ) ^ (2 * k - 1) = -1 := by
    have heq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [heq, pow_succ, pow_mul]; norm_num
  simpa [hodd] using h

private def rawEdgeProd {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) :
    Fin (2 * t) → List (Fin (2 * t)) → Fin (2 * t) → R
  | u, [], target => A (mate u) target
  | u, v :: rest, target => A (mate u) v * rawEdgeProd A v rest target

private def clowRawProd {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) : List (Fin (2 * t)) → R
  | [] => 1
  | v₀ :: ws => rawEdgeProd A v₀ ws v₀

/-- **Exact Weight & Sign Identity for Simple Clow Sequences**:
for every simple valid clow sequence `C`, `sign(π_C) * matchingProd A π_C = clowSeqWeight A C`! -/
theorem sign_mul_matchingProd_clowSeqPerm {R : Type*} [CommRing R] {t : ℕ} (ht : 0 < t)
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} {C : List (List (Fin (2 * t)))}
    (hval : IsValidClowSeq ht C) (hs : IsSimpleClowSeq C) :
    ((Equiv.Perm.sign (clowSeqPerm ht hval hs) : ℤ) : R) *
        matchingProd A (clowSeqPerm ht hval hs) =
      clowSeqWeight A C := by
  classical
  -- Step 1: Factor `clowSeqPerm` as `pairPerm b * flipBlocks S * blockRots`!
  let verts := C.flatten
  have hverts_len : verts.length = t := by
    simp [verts, List.length_flatten, hval.1]
  have hverts_nd : (verts.map blockOf).Nodup := hs
  -- Block permutation `b : Equiv.Perm (Fin t)` defined by `i ↦ blockOf verts[i]`.
  have hb_inj : Function.Injective (fun i : Fin t => blockOf (verts[i.1]'(by omega))) := by
    intro i j hEq
    have hget : (verts.map blockOf)[i.1]'(by simp [hverts_len]) =
        (verts.map blockOf)[j.1]'(by simp [hverts_len]) := by simpa using hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hverts_nd).1 hget)
  let b : Equiv.Perm (Fin t) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hb_inj)
  let S : Finset (Fin t) := Finset.univ.filter fun i : Fin t => (verts[i.1]'(by omega)).1 % 2 ≠ 0
  -- The unrotated vertex list `P = verts.flatMap (fun v => [v, mate v])` equals
  -- `i ↦ (pairPerm b * flipBlocks S) i`!
  let π0 : Equiv.Perm (Fin (2 * t)) := pairPerm b * flipBlocks S
  have hπ0_even : ∀ i : Fin t, π0 ⟨2 * i.1, by omega⟩ = verts[i.1]'(by omega) := by
    intro i
    have he : (⟨2 * i.1, by omega⟩ : Fin (2 * t)) = evenVert i := rfl
    rw [he]
    simp only [π0, Equiv.Perm.coe_mul, Function.comp_apply, flipBlocks, Equiv.coe_fn_mk,
      blockOf_evenVert, S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hmod : (verts[i.1]'(by omega)).1 % 2 = 0
    · rw [ite_eq_right (not_not.2 hmod)]
      simp only [pairPerm, Equiv.coe_fn_mk]
      have hbval : (b i).1 = (verts[i.1]'(by omega)).1 / 2 := rfl
      ext; dsimp only; rw [blockOf_evenVert, hbval, evenVert_mod]; omega
    · rw [ite_eq_left hmod]
      simp only [pairPerm, Equiv.coe_fn_mk]
      have hmod_m : (mate (evenVert i)).1 % 2 = 1 := by
        change (if (2 * i.1) % 2 = 0 then 2 * i.1 + 1 else 2 * i.1 - 1) % 2 = 1
        split_ifs <;> omega
      have hbval : (b i).1 = (verts[i.1]'(by omega)).1 / 2 := rfl
      ext; dsimp only; rw [blockOf_mate, blockOf_evenVert, hbval, hmod_m]; omega
  have hπ0_odd : ∀ i : Fin t, π0 ⟨2 * i.1 + 1, by omega⟩ = mate (verts[i.1]'(by omega)) := by
    intro i
    have ho : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * t)) = mate (evenVert i) := by
      ext; simp [mate_def, evenVert_def]
    rw [ho, ← hπ0_even i]
    have hcomm : ∀ y, π0 (mate y) = mate (π0 y) := by
      intro y
      have h1 : flipBlocks S (mate y) = mate (flipBlocks S y) := by
        simp only [flipBlocks, Equiv.coe_fn_mk, blockOf_mate]; split_ifs <;> simp [mate_mate]
      have h2 : ∀ z, pairPerm b (mate z) = mate (pairPerm b z) := by
        intro z
        ext
        change 2 * (b (blockOf (mate z))).1 + (mate z).1 % 2 =
          if (2 * (b (blockOf z)).1 + z.1 % 2) % 2 = 0 then
            (2 * (b (blockOf z)).1 + z.1 % 2) + 1
          else (2 * (b (blockOf z)).1 + z.1 % 2) - 1
        rw [blockOf_mate]
        simp only [mate_def]; split_ifs <;> omega
      simp only [π0, Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]
    exact hcomm (evenVert i)
  -- Now compare `clowSeqPerm` with `π0`: on each clow block of length `2 * c.length`,
  -- `π0⁻¹ * clowSeqPerm` is the cyclic shift left by 1!
  let rotAll : Equiv.Perm (Fin (2 * t)) := π0⁻¹ * clowSeqPerm ht hval hs
  -- Prove by induction on `C` (generalizing the block list) that the sign of `rotAll` is
  -- `(-1)^C.length`
  -- AND `matchingProd A (clowSeqPerm ht hval hs)` equals `∏ c ∈ C, ∏_j A (mate v_j) v_{j+1}`!
  have hrot_sign_and_prod :
      Equiv.Perm.sign rotAll = (-1 : ℤˣ) ^ C.length ∧
      matchingProd A (clowSeqPerm ht hval hs) = (C.map (clowRawProd A)).prod := by
    -- Helper: for any list of positive lengths `ls` with sum `s`, rotating each consecutive
    -- segment of length `2 * l` by `+1 mod (2 * l)` has sign `(-1)^ls.length`!
    have hseg_sign : ∀ (L : List ℕ) (hpos : ∀ l ∈ L, 1 ≤ l),
        let N := 2 * L.sum
        ∃ ρ : Equiv.Perm (Fin N),
          Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ L.length ∧
          ∀ (D : List (List (Fin (2 * t)))) (hDL : D.map List.length = L),
            ∀ i : Fin N,
              (clowSeqVerts D)[i.1]'(by rw [clowSeqVerts_length, hDL]; exact i.2) =
              (D.flatten.flatMap fun v => [v, mate v])[(ρ i).1]'(by
                have : (D.flatten.flatMap fun v => [v, mate v]).length = N := by
                  rw [length_flatMap_pair, List.length_flatten, hDL]
                rw [this]; exact (ρ i).2) := by
      intro L
      induction L with
      | nil =>
        intro _
        refine ⟨1, by simp only [List.length_nil, pow_zero, Equiv.Perm.sign_one], fun D hDL i => ?_⟩
        exact False.elim (Nat.not_lt_zero _ i.2)
      | cons l ls ih =>
        intro hpos
        have hl : 1 ≤ l := hpos l (List.mem_cons_self ..)
        have hls : ∀ x ∈ ls, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
        rcases ih hls with ⟨ρ₂, hρ₂_sign, hρ₂_get⟩
        let r₁ : Equiv.Perm (Fin (2 * l)) := rotFin (2 * l) (by omega)
        have hr₁_sign : Equiv.Perm.sign r₁ = -1 := sign_rotBlock hl
        let N := 2 * (l :: ls).sum
        let eSum : Fin (2 * l) ⊕ Fin (2 * ls.sum) ≃ Fin N :=
          finSumFinEquiv.trans (finCongr (by simp [N]; omega))
        let ρ : Equiv.Perm (Fin N) :=
          eSum.permCongr (Equiv.Perm.sumCongr r₁ ρ₂)
        refine ⟨ρ, ?_, ?_⟩
        · simp only [ρ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, hr₁_sign, hρ₂_sign,
            List.length_cons, pow_succ']
        · intro D hDL i
          cases D with
          | nil => simp at hDL
          | cons c cs =>
            have hc_len : c.length = l := (List.cons.inj hDL).1
            have hcs_len : cs.map List.length = ls := (List.cons.inj hDL).2
            have hc_ne : c ≠ [] := by intro h0; subst h0; simp at hc_len; omega
            obtain ⟨v₀, ws, rfl⟩ := List.exists_cons_of_ne_nil hc_ne
            simp only [clowSeqVerts, List.map_cons, List.flatten_cons, List.flatMap_append]
            by_cases hi : i.1 < 2 * l
            · -- Inside first clow `v₀ :: ws`
              have hi_c : i.1 < (clowVerts (v₀ :: ws)).length := by
                rw [clowVerts_length, hc_len]; exact hi
              rw [List.getElem_append_left hi_c]
              have he_inv : eSum.symm i = Sum.inl ⟨i.1, hi⟩ := by
                apply eSum.injective
                rw [Equiv.apply_symm_apply]
                ext; simp [eSum]
              have hρi : (ρ i).1 = (i.1 + 1) % (2 * l) := by
                simp only [ρ, Equiv.permCongr_apply, he_inv,
                  Equiv.Perm.sumCongr_apply, Sum.map_inl]
                simp [eSum, r₁, rotFin]
              have hpair_len : ((v₀ :: ws).flatMap fun v => [v, mate v]).length = 2 * l := by
                rw [length_flatMap_pair, hc_len]
              have hlt_p : (ρ i).1 < ((v₀ :: ws).flatMap fun v => [v, mate v]).length := by
                rw [hpair_len, hρi]; exact Nat.mod_lt _ (by omega)
              rw [List.getElem_append_left hlt_p]
              simp only [clowVerts]
              by_cases hlast : i.1 + 1 < 2 * l
              · have h1 : i.1 < (((v₀ :: ws).flatMap fun v => [v, mate v]).drop 1).length := by
                  rw [List.length_drop, hpair_len]; omega
                rw [List.getElem_append_left h1, List.getElem_drop]
                congr 1; rw [hρi, Nat.mod_eq_of_lt hlast]; omega
              · have hi_eq : i.1 = 2 * l - 1 := by omega
                have h1 : ¬(i.1 < (((v₀ :: ws).flatMap fun v => [v, mate v]).drop 1).length) := by
                  rw [List.length_drop, hpair_len]; omega
                rw [List.getElem_append_right (not_lt.1 h1)]
                have hzero : (ρ i).1 = 0 := by rw [hρi, show i.1 + 1 = 2 * l by omega, Nat.mod_self]
                simp [hzero]
            · -- Inside remaining clows `cs`
              have hi_ge : 2 * l ≤ i.1 := not_lt.1 hi
              have hi_c : (clowVerts (v₀ :: ws)).length ≤ i.1 := by
                rw [clowVerts_length, hc_len]; exact hi_ge
              rw [List.getElem_append_right hi_c]
              have hj_lt : i.1 - 2 * l < 2 * ls.sum := by
                have := i.2; simp only [List.sum_cons] at this; omega
              let j : Fin (2 * ls.sum) := ⟨i.1 - 2 * l, hj_lt⟩
              have he_inv : eSum.symm i = Sum.inr j := by
                apply eSum.injective
                rw [Equiv.apply_symm_apply]
                ext; simp [eSum, j]; omega
              have hρi : (ρ i).1 = 2 * l + (ρ₂ j).1 := by
                simp only [ρ, Equiv.permCongr_apply, he_inv,
                  Equiv.Perm.sumCongr_apply, Sum.map_inr]
                simp [eSum]
              have hpair_len : ((v₀ :: ws).flatMap fun v => [v, mate v]).length = 2 * l := by
                rw [length_flatMap_pair, hc_len]
              have hge_p : ((v₀ :: ws).flatMap fun v => [v, mate v]).length ≤ (ρ i).1 := by
                rw [hpair_len, hρi]; omega
              rw [List.getElem_append_right hge_p]
              have hstep := hρ₂_get cs hcs_len j
              have hidx1 : i.1 - (clowVerts (v₀ :: ws)).length = j.1 := by
                simp [j, clowVerts_length, hc_len]
              have hidx2 : (ρ i).1 - ((v₀ :: ws).flatMap fun v => [v, mate v]).length =
                  (ρ₂ j).1 := by
                rw [hρi, hpair_len]; omega
              simp only [hidx1, hidx2]
              exact hstep
    have hposC : ∀ l ∈ C.map List.length, 1 ≤ l := by
      intro l hl
      rcases List.mem_map.1 hl with ⟨c, hc, rfl⟩
      exact List.length_pos_of_ne_nil (isValidClow_ne_nil (hval.2.1 c hc))
    rcases hseg_sign (C.map List.length) hposC with ⟨ρ, hρ_sign, hρ_get⟩
    let ρ' : Equiv.Perm (Fin (2 * t)) := (finCongr (by rw [hval.1])).permCongr ρ
    have hrot_eq : rotAll = ρ' := by
      ext i
      have h1 : π0 (rotAll i) = clowSeqPerm ht hval hs i := by
        simp [rotAll]
      have h2 : π0 (ρ' i) =
        (clowSeqVerts C)[i.1]'(by rw [clowSeqVerts_length, hval.1]; exact i.2) := by
        have hstep := hρ_get C rfl ⟨i.1, by rw [hval.1]; exact i.2⟩
        have hρ'_val : (ρ' i).1 = (ρ ⟨i.1, by rw [hval.1]; exact i.2⟩).1 := rfl
        -- Show `π0 j = (verts.flatMap (fun v => [v, mate v]))[j.1]` for every `j : Fin (2 * t)`!
        have hπ0_get : ∀ j : Fin (2 * t),
            π0 j = (verts.flatMap fun v => [v, mate v])[j.1]'(by
              rw [length_flatMap_pair, hverts_len]; exact j.2) := by
          intro j
          have hpair_at : ∀ (L : List (Fin (2 * t))) (q : ℕ) (hq : q < L.length),
              (L.flatMap fun v => [v, mate v])[2 * q]'(by rw [length_flatMap_pair]; omega) =
                L[q]'hq ∧
              (L.flatMap fun v => [v, mate v])[2 * q + 1]'(by rw [length_flatMap_pair]; omega) =
                mate (L[q]'hq) := by
            intro L
            induction L with
            | nil => intro q hq; simp at hq
            | cons a as iha =>
              intro q hq
              cases q with
              | zero => simp
              | succ q' =>
                have hq' : q' < as.length := by simp at hq; omega
                have hrec := iha q' hq'
                simp only [List.flatMap_cons, List.cons_append, List.nil_append]
                constructor
                · simpa [show 2 * (q' + 1) = 2 * q' + 1 + 1 by omega] using hrec.1
                · simpa [show 2 * (q' + 1) + 1 = (2 * q' + 1) + 1 + 1 by omega] using hrec.2
          let q : Fin t := ⟨j.1 / 2, by omega⟩
          have hpair := hpair_at verts q.1 (by rw [hverts_len]; exact q.2)
          by_cases hm : j.1 % 2 = 0
          · have hj : j = ⟨2 * q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
            rw [hj, hπ0_even q]
            exact hpair.1.symm
          · have hj : j = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
            rw [hj, hπ0_odd q]
            exact hpair.2.symm
        rw [hπ0_get (ρ' i), hstep]
        congr 1
      have hinj := π0.injective (h1.trans (by
        change (clowSeqVerts C)[i.1]'(by rw [clowSeqVerts_length, hval.1]; exact i.2) = π0 (ρ' i)
        exact h2.symm))
      exact congrArg Fin.val hinj
    refine ⟨?_, ?_⟩
    · rw [hrot_eq]; simp [ρ', hρ_sign]
    · -- Compute `matchingProd A (clowSeqPerm ht hval hs)` by splitting the product across clows!
      have hprod_list : ∀ (D : List (List (Fin (2 * t)))),
          (∀ c ∈ D, c ≠ []) →
          (∏ i : Fin (D.map List.length).sum,
            A ((clowSeqVerts D)[2 * i.1]'(by rw [clowSeqVerts_length]; omega))
              ((clowSeqVerts D)[2 * i.1 + 1]'(by rw [clowSeqVerts_length]; omega))) =
          (D.map (clowRawProd A)).prod := by
        intro D
        induction D with
        | nil => intro _; simp
        | cons c cs ih =>
          intro hneD
          have hc_ne := hneD c (List.mem_cons_self ..)
          have hcs_ne : ∀ d ∈ cs, d ≠ [] := fun d hd => hneD d (List.mem_cons_of_mem _ hd)
          obtain ⟨v₀, ws, rfl⟩ := List.exists_cons_of_ne_nil hc_ne
          have hsplit_prod :
              (∏ i : Fin (((v₀ :: ws) :: cs).map List.length).sum,
                A ((clowSeqVerts ((v₀ :: ws) :: cs))[2 * i.1]'(by rw [clowSeqVerts_length]; omega))
                  ((clowSeqVerts ((v₀ :: ws) :: cs))[2 * i.1 + 1]'(by
                    rw [clowSeqVerts_length]; omega))) =
              (∏ i : Fin ((v₀ :: ws).length + (cs.map List.length).sum),
                A ((clowSeqVerts ((v₀ :: ws) :: cs))[2 * i.1]'(by
                    rw [clowSeqVerts_length]; simp only [List.map_cons, List.sum_cons]; omega))
                  ((clowSeqVerts ((v₀ :: ws) :: cs))[2 * i.1 + 1]'(by
                    rw [clowSeqVerts_length]; simp only [List.map_cons, List.sum_cons]; omega))) :=
            Finset.prod_bij (fun i _ => ⟨i.1, by simpa using i.2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a₁ _ a₂ _ h => Fin.ext (congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          rw [hsplit_prod, Fin.prod_univ_add]
          conv_rhs => rw [List.map_cons, List.prod_cons]
          congr 1
          · -- First clow `v₀ :: ws`: product over `Fin (v₀ :: ws).length`!
            have hsingle : ∀ (u target : Fin (2 * t)) (L : List (Fin (2 * t))),
                let V := (u :: L).flatMap (fun v => [v, mate v])
                let W := V.drop 1 ++ [target]
                (∏ i : Fin (L.length + 1),
                  A (W[2 * i.1]'(by
                      simp only [W, V, List.length_append, List.length_drop, length_flatMap_pair,
                        List.length_cons]; omega))
                    (W[2 * i.1 + 1]'(by
                      simp only [W, V, List.length_append, List.length_drop, length_flatMap_pair,
                        List.length_cons]; omega))) =
                  rawEdgeProd A u L target := by
              intro u target L
              induction L generalizing u with
              | nil => simp [rawEdgeProd]
              | cons v L ihL =>
                dsimp only
                rw [Fin.prod_univ_succ]
                simp only [rawEdgeProd]
                congr 1
                rw [← ihL v]
                refine Finset.prod_congr rfl fun x _ => ?_
                simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.drop_succ_cons, List.drop_zero, Fin.val_succ]
                have h1 : 2 * (x.1 + 1) = (2 * x.1) + 1 + 1 := by omega
                simp only [h1, List.getElem_cons_succ]
            have h1 := hsingle v₀ v₀ ws
            refine (Finset.prod_congr rfl fun i _ => ?_).trans h1
            have hlt1 : 2 * i.1 < (clowVerts (v₀ :: ws)).length := by rw [clowVerts_length]; omega
            have hlt2 : 2 * i.1 + 1 < (clowVerts (v₀ :: ws)).length := by
              rw [clowVerts_length]; omega
            simp only [clowSeqVerts, List.map_cons, List.flatten_cons, Fin.val_castAdd,
              List.getElem_append_left hlt1, List.getElem_append_left hlt2]
            rfl
          · -- Remaining clows `cs`
            rw [← ih hcs_ne]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hlen1 : (clowVerts (v₀ :: ws)).length = 2 * (v₀ :: ws).length := clowVerts_length _
            have hge1 : (clowVerts (v₀ :: ws)).length ≤ 2 * ((v₀ :: ws).length + i.1) := by omega
            have hge2 : (clowVerts (v₀ :: ws)).length ≤ 2 * ((v₀ :: ws).length + i.1) + 1 := by
              omega
            simp only [clowSeqVerts, List.map_cons, List.flatten_cons, Fin.val_natAdd,
              List.getElem_append_right hge1, List.getElem_append_right hge2]
            congr 1 <;> (congr 1; omega)
      have hbase := hprod_list C (fun c hc => isValidClow_ne_nil (hval.2.1 c hc))
      rw [← hbase]
      simp only [matchingProd_def]
      refine Finset.prod_bij (fun i _ => ⟨i.1, by rw [hval.1]; exact i.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by have := hval.1; have := j.2; omega⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by rfl)
  -- Combine `sign (clowSeqPerm) = sign π0 * sign rotAll = (-1)^S.card * (-1)^C.length`!
  have hclow_eq : clowSeqPerm ht hval hs = π0 * rotAll := by simp [rotAll]
  rw [hclow_eq, map_mul, show π0 = pairPerm b * flipBlocks S from rfl, map_mul,
    sign_pairPerm, one_mul, sign_flipBlocks, hrot_sign_and_prod.1]
  rw [← hclow_eq, hrot_sign_and_prod.2]
  -- Compare `(-1)^S.card` with `∏ v ∈ verts, psign v`!
  have hS_prod : ((-1 : R) ^ S.card) = (verts.map fun v => (psign v : R)).prod := by
    have hfin : (verts.map fun v => (psign v : R)).prod =
        ∏ i : Fin t, (psign (verts[i.1]'(by omega)) : R) := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hverts_len])
      intro i hi₁ hi₂
      simp
    rw [hfin]
    have hite : ∀ i : Fin t, (psign (verts[i.1]'(by omega)) : R) =
        if i ∈ S then (-1 : R) else 1 := by
      intro i
      simp only [psign_def, S, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : (verts[i.1]'(by omega)).1 % 2 = 0 <;> simp [hm]
    simp_rw [hite]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; simp
  push_cast
  rw [hS_prod]
  -- Distribute `(verts.map psign).prod * (-1)^C.length` across each clow `c ∈ C`!
  have hverts_prod : (verts.map fun v => (psign v : R)).prod =
      (C.map fun c => (c.map fun v => (psign v : R)).prod).prod := by
    simp [verts, List.map_flatten, List.prod_flatten, Function.comp_def]
  rw [hverts_prod]
  have hneg_pow : (-1 : R) ^ C.length = (C.map fun _ => (-1 : R)).prod := by
    simp
  rw [hneg_pow]
  -- Combine the 3 `C.map` products term-by-term!
  have hprod3 : ∀ (D : List (List (Fin (2 * t)))),
      (∀ c ∈ D, c ≠ []) →
      (D.map fun c => (c.map fun v => (psign v : R)).prod).prod *
      (D.map fun _ => (-1 : R)).prod *
      (D.map (clowRawProd A)).prod =
      clowSeqWeight A D := by
    intro D
    induction D with
    | nil => intro _; simp [clowSeqWeight_def]
    | cons c cs ih =>
      intro hneD
      have hc_ne := hneD c (List.mem_cons_self ..)
      have hcs_ne : ∀ d ∈ cs, d ≠ [] := fun d hd => hneD d (List.mem_cons_of_mem _ hd)
      simp only [List.map_cons, List.prod_cons, clowSeqWeight_def] at ih ⊢
      have hcw : (c.map fun v => (psign v : R)).prod * (-1 : R) * clowRawProd A c =
          clowWeight A c := by
        cases c with
        | nil => exact absurd rfl hc_ne
        | cons v₀ ws =>
          simp only [clowWeight_cons, clowRawProd]
          have hwalk : ∀ (u target : Fin (2 * t)) (L : List (Fin (2 * t))),
              ((u :: L).map fun v => (psign v : R)).prod * rawEdgeProd A u L target =
                walkProd A u L target := by
            intro u target L
            induction L generalizing u with
            | nil => simp [walkProd_nil, msvEdge_def, rawEdgeProd]
            | cons v L ihL =>
              simp only [List.map_cons, List.prod_cons, walkProd_cons, msvEdge_def, rawEdgeProd]
              rw [← ihL v]
              simp only [List.map_cons, List.prod_cons]
              ring
          have hw := hwalk v₀ v₀ ws
          calc
            ((v₀ :: ws).map fun v => (psign v : R)).prod * (-1 : R) * rawEdgeProd A v₀ ws v₀
              = -(((v₀ :: ws).map fun v => (psign v : R)).prod * rawEdgeProd A v₀ ws v₀) := by ring
            _ = -walkProd A v₀ ws v₀ := congrArg (-·) hw
      calc
        ((c.map fun v => (psign v : R)).prod *
            (cs.map fun c => (c.map fun v => (psign v : R)).prod).prod) *
          ((-1 : R) * (cs.map fun _ => (-1 : R)).prod) *
          (clowRawProd A c * (cs.map (clowRawProd A)).prod)
          = ((c.map fun v => (psign v : R)).prod * (-1 : R) * clowRawProd A c) *
            ((cs.map fun c => (c.map fun v => (psign v : R)).prod).prod *
             (cs.map fun _ => (-1 : R)).prod * (cs.map (clowRawProd A)).prod) := by ring
        _ = clowWeight A c * (cs.map (clowWeight A)).prod := by rw [hcw, ih hcs_ne]
  exact hprod3 C (fun c hc => isValidClow_ne_nil (hval.2.1 c hc))


end SimpleClowsToMatchings

end Papers.arxiv_2112_00792
