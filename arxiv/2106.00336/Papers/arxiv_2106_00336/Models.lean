module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2106_00336.LowDimModels

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# 4-Dimensional Nilpotent Left-Symmetric and Novikov Algebra Models

Formalization of all 24 non-Novikov 4-dimensional complex nilpotent left-symmetric algebra models
`L4_01`–`L4_24` (Theorem A, `arXiv:2106.00336`), the two 4-dimensional Novikov irreducible
component families `N4_20` and `N4_22` (Proof of Theorem B), the printed-`N4_22` erratum
counterexample `N4_22_printed`, their polynomial family representations (`MvPolynomial`), and
variety membership / non-Novikov proofs.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety

public section

/-! ### 1. Shared Strictly Upper-Triangular Verification Helpers -/

section Helpers

private lemma mkAlgStruct_eq_fold {n : ℕ} (l : List (Fin n × Fin n × Fin n × ℂ))
    (hnodup : (l.map fun e ↦ (e.1, e.2.1, e.2.2.1)).Nodup) (i j k : Fin n) :
    mkAlgStruct ℂ n l (i, j, k) =
      l.foldr (fun e acc ↦ if i = e.1 ∧ j = e.2.1 ∧ k = e.2.2.1 then e.2.2.2 else acc) 0 := by
  induction l with
  | nil => simp [mkAlgStruct_apply]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, d, v⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, not_exists,
      not_and] at hnodup
    obtain ⟨hfresh, htl⟩ := hnodup
    rw [mkAlgStruct_apply, List.map_cons, List.sum_cons, List.foldr_cons]
    have htl_sum : (tl.map fun e ↦
        if e.1 = i ∧ e.2.1 = j ∧ e.2.2.1 = k then e.2.2.2 else 0).sum =
        mkAlgStruct ℂ n tl (i, j, k) := (mkAlgStruct_apply ℂ n tl i j k).symm
    rw [htl_sum]
    by_cases hmatch : i = a ∧ j = b ∧ k = d
    · rcases hmatch with ⟨rfl, rfl, rfl⟩
      have hzero : mkAlgStruct ℂ n tl (i, j, k) = 0 := by
        rw [mkAlgStruct_apply]
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨⟨a', b', d', v'⟩, hmem, rfl⟩
        split_ifs with heq
        · rcases heq with ⟨rfl, rfl, rfl⟩
          exact absurd rfl (hfresh a' b' d' v' hmem)
        · rfl
      simp [hzero]
    · have hne : ¬(a = i ∧ b = j ∧ d = k) := fun ⟨h1, h2, h3⟩ ↦
        hmatch ⟨h1.symm, h2.symm, h3.symm⟩
      simp [hmatch, hne, ih htl]

private def IsStrictUpper4 (c : AlgStruct ℂ 4) : Prop :=
  ∀ i j k : Fin 4, k ≤ i ∨ k ≤ j → c (i, j, k) = 0

private lemma isStrictUpper4_mkAlgStruct (l : List (Fin 4 × Fin 4 × Fin 4 × ℂ))
    (hl : ∀ e ∈ l, e.1 < e.2.2.1 ∧ e.2.1 < e.2.2.1) :
    IsStrictUpper4 (mkAlgStruct ℂ 4 l) := by
  intro i j k hijk
  rw [mkAlgStruct_apply]
  refine List.sum_eq_zero fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
  split_ifs with heq
  · exfalso
    obtain ⟨h1, h2⟩ := hl e he
    rcases heq with ⟨rfl, rfl, rfl⟩
    omega
  · rfl

private lemma isStrictUpper4_mkAlgStruct_bool (l : List (Fin 4 × Fin 4 × Fin 4 × ℂ))
    (hl : (l.map fun e ↦ (e.1, e.2.1, e.2.2.1)).all
      (fun t ↦ decide (t.1 < t.2.2 ∧ t.2.1 < t.2.2)) = true) :
    IsStrictUpper4 (mkAlgStruct ℂ 4 l) := by
  refine isStrictUpper4_mkAlgStruct l fun e he ↦ ?_
  simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hl
  exact hl e he

private lemma lowerCentral_four_eq_bot_of_isStrictUpper4 {c : AlgStruct ℂ 4}
    (hc : IsStrictUpper4 c) : NonAssocAlg.lowerCentralSubmodule ℂ c.Alg 4 = ⊥ := by
  let V (m : ℕ) : Submodule ℂ c.Alg :=
    { carrier := {x | ∀ k : Fin 4, k.val < m → x.val k = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {a b} ha hb k hk ↦ by
        change (a + b).val k = 0
        rw [LinearMap.BilinAlg.add_val, Pi.add_apply, ha k hk, hb k hk, add_zero]
      smul_mem' := fun r {x} hx k hk ↦ by
        change (r • x).val k = 0
        rw [LinearMap.BilinAlg.smul_val, Pi.smul_apply, hx k hk, smul_zero] }
  have hle : ∀ m : ℕ, NonAssocAlg.lowerCentralSubmodule ℂ c.Alg m ≤ V m := by
    intro m
    induction m with
    | zero => exact fun _ _ k hk ↦ absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      rw [NonAssocAlg.lowerCentralSubmodule_succ]
      refine sup_le ?_ ?_ <;> rw [NonAssocAlg.mulSubmodule_le_iff]
      · intro x hx y _ k hk
        have hx' : ∀ i : Fin 4, i.val < m → x.val i = 0 := ih hx
        change (x * y).val k = 0
        rw [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hi : i.val < m
        · rw [hx' i hi, zero_mul, zero_mul]
        · rw [hc i j k (Or.inl (Fin.le_def.mpr (by omega))), mul_zero]
      · intro y _ x hx k hk
        have hx' : ∀ j : Fin 4, j.val < m → x.val j = 0 := ih hx
        change (y * x).val k = 0
        rw [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j.val < m
        · rw [hx' j hj, mul_zero, zero_mul]
        · rw [hc i j k (Or.inr (Fin.le_def.mpr (by omega))), mul_zero]
  exact eq_bot_iff.mpr fun x hx ↦
    LinearMap.BilinAlg.ext (funext fun k ↦ hle 4 hx k k.isLt)

private lemma mul_left_coord (c : AlgStruct ℂ 4) (i j k m : Fin 4) :
    c.toBilinMap (c.toBilinMap (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1) m =
      ∑ r : Fin 4, c (i, j, r) * c (r, k, m) := by
  simp [AlgStruct.toBilinMap_apply, Pi.single_apply, ite_mul]

private lemma mul_right_coord (c : AlgStruct ℂ 4) (i j k m : Fin 4) :
    c.toBilinMap (Pi.single i 1) (c.toBilinMap (Pi.single j 1) (Pi.single k 1)) m =
      ∑ r : Fin 4, c (j, k, r) * c (i, r, m) := by
  simp only [AlgStruct.toBilinMap_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_ite_eq']; simp

private def assoc3 (c : AlgStruct ℂ 4) (i j k : Fin 4) : ℂ :=
  c (i, j, 1) * c (1, k, 3) + c (i, j, 2) * c (2, k, 3) -
    (c (j, k, 1) * c (i, 1, 3) + c (j, k, 2) * c (i, 2, 3))

private def rcomm3 (c : AlgStruct ℂ 4) (i j k : Fin 4) : ℂ :=
  c (i, j, 1) * c (1, k, 3) + c (i, j, 2) * c (2, k, 3)

private lemma mul_left_coord_two_of_isStrictUpper4 {c : AlgStruct ℂ 4} (hc : IsStrictUpper4 c)
    (i j k : Fin 4) :
    ∑ r : Fin 4, c (i, j, r) * c (r, k, 2) =
      if i = 0 ∧ j = 0 then c (0, 0, 1) * c (1, k, 2) else 0 := by
  have hsum : ∑ r : Fin 4, c (i, j, r) * c (r, k, 2) = c (i, j, 1) * c (1, k, 2) := by
    rw [Fin.sum_univ_four, hc i j 0 (Or.inl (Fin.zero_le _)),
      hc 2 k 2 (Or.inl (le_refl 2)), hc 3 k 2 (Or.inl (by decide))]
    ring
  rw [hsum]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · have hzero : c (i, j, 1) = 0 := by
      rcases not_and_or.mp h with hi | hj
      · exact hc i j 1 (Or.inl (Fin.le_def.mpr (by omega)))
      · exact hc i j 1 (Or.inr (Fin.le_def.mpr (by omega)))
    rw [hzero, zero_mul]

private lemma mul_right_coord_two_of_isStrictUpper4 {c : AlgStruct ℂ 4} (hc : IsStrictUpper4 c)
    (i j k : Fin 4) :
    ∑ r : Fin 4, c (j, k, r) * c (i, r, 2) =
      if j = 0 ∧ k = 0 then c (0, 0, 1) * c (i, 1, 2) else 0 := by
  have hsum : ∑ r : Fin 4, c (j, k, r) * c (i, r, 2) = c (j, k, 1) * c (i, 1, 2) := by
    rw [Fin.sum_univ_four, hc j k 0 (Or.inl (Fin.zero_le _)),
      hc i 2 2 (Or.inr (le_refl 2)), hc i 3 2 (Or.inr (by decide))]
    ring
  rw [hsum]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · have hzero : c (j, k, 1) = 0 := by
      rcases not_and_or.mp h with hj | hk
      · exact hc j k 1 (Or.inl (Fin.le_def.mpr (by omega)))
      · exact hc j k 1 (Or.inr (Fin.le_def.mpr (by omega)))
    rw [hzero, zero_mul]

private lemma assoc_coord_eq_zero_of_isStrictUpper4 {c : AlgStruct ℂ 4} (hc : IsStrictUpper4 c)
    {i j k m : Fin 4} (hm : m < 2 ∨ i = 3 ∨ j = 3 ∨ k = 3) :
    LinearMap.mulAssociator c.toBilinMap
      (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) m = 0 := by
  simp only [LinearMap.mulAssociator_apply, Pi.sub_apply, mul_left_coord, mul_right_coord]
  have hL : ∑ r : Fin 4, c (i, j, r) * c (r, k, m) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases hm with hm | rfl | rfl | rfl
    · by_cases hr : r = 0
      · subst hr; rw [hc i j 0 (Or.inl (Fin.zero_le _)), zero_mul]
      · rw [hc r k m (Or.inl (Fin.le_def.mpr (by omega))), mul_zero]
    · rw [hc 3 j r (Or.inl (Fin.le_last _)), zero_mul]
    · rw [hc i 3 r (Or.inr (Fin.le_last _)), zero_mul]
    · rw [hc r 3 m (Or.inr (Fin.le_last _)), mul_zero]
  have hR : ∑ r : Fin 4, c (j, k, r) * c (i, r, m) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases hm with hm | rfl | rfl | rfl
    · by_cases hr : r = 0
      · subst hr; rw [hc j k 0 (Or.inl (Fin.zero_le _)), zero_mul]
      · rw [hc i r m (Or.inr (Fin.le_def.mpr (by omega))), mul_zero]
    · rw [hc 3 r m (Or.inl (Fin.le_last _)), mul_zero]
    · rw [hc 3 k r (Or.inl (Fin.le_last _)), zero_mul]
    · rw [hc j 3 r (Or.inr (Fin.le_last _)), zero_mul]
  rw [hL, hR, sub_zero]

private lemma assoc3_022_eq_zero {c : AlgStruct ℂ 4} (hc : IsStrictUpper4 c)
    {i : Fin 4} : assoc3 c i 2 2 = 0 := by
  simp only [assoc3]
  rw [hc i 2 1 (Or.inr (by decide)), hc i 2 2 (Or.inr (le_refl 2)),
    hc 2 2 1 (Or.inl (by decide)), hc 2 2 2 (Or.inl (le_refl 2))]
  ring

private lemma assoc3_2i2_eq_zero {c : AlgStruct ℂ 4} (hc : IsStrictUpper4 c)
    {i : Fin 4} : assoc3 c 2 i 2 = 0 := by
  simp only [assoc3]
  rw [hc 2 i 1 (Or.inl (by decide)), hc 2 i 2 (Or.inl (le_refl 2)),
    hc i 2 1 (Or.inr (by decide)), hc i 2 2 (Or.inr (le_refl 2))]
  ring

private lemma isLeftSymmetric_of_isStrictUpper4 {c : AlgStruct ℂ 4} (hc : IsStrictUpper4 c)
    (hm2 : c (0, 0, 1) * c (1, 1, 2) = 0)
    (h010 : assoc3 c 0 1 0 = assoc3 c 1 0 0) (h011 : assoc3 c 0 1 1 = assoc3 c 1 0 1)
    (h012 : assoc3 c 0 1 2 = assoc3 c 1 0 2) (h020 : assoc3 c 0 2 0 = assoc3 c 2 0 0)
    (h021 : assoc3 c 0 2 1 = assoc3 c 2 0 1) (h120 : assoc3 c 1 2 0 = assoc3 c 2 1 0)
    (h121 : assoc3 c 1 2 1 = assoc3 c 2 1 1) :
    LinearMap.IsLeftSymmetric c.toBilinMap := by
  rw [isLeftSymmetric_toBilinMap_iff_basis]
  have hlt (i j k : Fin 4) (hij : i < j) (hj3 : j < 3) (hk3 : k < 3) :
      LinearMap.mulAssociator c.toBilinMap (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) =
        LinearMap.mulAssociator c.toBilinMap
          (Pi.single j 1) (Pi.single i 1) (Pi.single k 1) := by
    ext m
    by_cases hm : m < 2
    · rw [assoc_coord_eq_zero_of_isStrictUpper4 hc (Or.inl hm),
        assoc_coord_eq_zero_of_isStrictUpper4 hc (Or.inl hm)]
    · have hm23 : m = 2 ∨ m = 3 := by omega
      rcases hm23 with rfl | rfl
      · simp only [LinearMap.mulAssociator_apply, Pi.sub_apply, mul_left_coord, mul_right_coord,
          mul_left_coord_two_of_isStrictUpper4 hc, mul_right_coord_two_of_isStrictUpper4 hc]
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp_all [Fin.lt_def, hc 2 1 2 (Or.inl (le_refl 2))]
      · simp only [LinearMap.mulAssociator_apply, Pi.sub_apply, mul_left_coord, mul_right_coord,
          Fin.sum_univ_four, hc i j 0 (Or.inl (Fin.zero_le _)),
          hc j i 0 (Or.inl (Fin.zero_le _)), hc j k 0 (Or.inl (Fin.zero_le _)),
          hc i k 0 (Or.inl (Fin.zero_le _)), hc 3 k 3 (Or.inl (le_refl 3)),
          hc i 3 3 (Or.inr (le_refl 3)), hc j 3 3 (Or.inr (le_refl 3)),
          zero_mul, mul_zero, zero_add, add_zero]
        change assoc3 c i j k = assoc3 c j i k
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first
          | (exfalso; exact absurd hij (by decide))
          | (exfalso; exact absurd hk3 (by decide))
          | (exfalso; exact absurd hj3 (by decide))
          | exact h010 | exact h011 | exact h012
          | exact h020 | exact h021 | exact h120 | exact h121
          | exact (assoc3_022_eq_zero hc).trans (assoc3_2i2_eq_zero hc).symm
  intro i j k
  by_cases h3 : i = 3 ∨ j = 3 ∨ k = 3
  · ext m
    have h3' : m < 2 ∨ j = 3 ∨ i = 3 ∨ k = 3 := by
      rcases h3 with rfl | rfl | rfl <;> simp
    rw [assoc_coord_eq_zero_of_isStrictUpper4 hc (Or.inr h3),
      assoc_coord_eq_zero_of_isStrictUpper4 hc h3']
  · push Not at h3
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt i j k hij (by omega) (by omega)
    · rfl
    · exact (hlt j i k hji (by omega) (by omega)).symm

private lemma mem_nilpotentLeftSymmVariety_of_isStrictUpper4 {c : AlgStruct ℂ 4}
    (hc : IsStrictUpper4 c) (hm2 : c (0, 0, 1) * c (1, 1, 2) = 0)
    (h010 : assoc3 c 0 1 0 = assoc3 c 1 0 0) (h011 : assoc3 c 0 1 1 = assoc3 c 1 0 1)
    (h012 : assoc3 c 0 1 2 = assoc3 c 1 0 2) (h020 : assoc3 c 0 2 0 = assoc3 c 2 0 0)
    (h021 : assoc3 c 0 2 1 = assoc3 c 2 0 1) (h120 : assoc3 c 1 2 0 = assoc3 c 2 1 0)
    (h121 : assoc3 c 1 2 1 = assoc3 c 2 1 1) :
    c ∈ nilpotentLeftSymmVariety ℂ 4 :=
  mem_nilpotentLeftSymmVariety_iff_lowerCentral.mpr
    ⟨isLeftSymmetric_of_isStrictUpper4 hc hm2 h010 h011 h012 h020 h021 h120 h121,
      lowerCentral_four_eq_bot_of_isStrictUpper4 hc⟩

private lemma mem_nilpotentNovikovVariety_of_isStrictUpper4 {c : AlgStruct ℂ 4}
    (hc : IsStrictUpper4 c) (hls : LinearMap.IsLeftSymmetric c.toBilinMap)
    (hm2 : c (0, 0, 1) * c (1, 1, 2) = 0)
    (h001 : rcomm3 c 0 0 1 = rcomm3 c 0 1 0) (h002 : rcomm3 c 0 0 2 = rcomm3 c 0 2 0)
    (h012 : rcomm3 c 0 1 2 = rcomm3 c 0 2 1) (h101 : rcomm3 c 1 0 1 = rcomm3 c 1 1 0)
    (h102 : rcomm3 c 1 0 2 = rcomm3 c 1 2 0) (h112 : rcomm3 c 1 1 2 = rcomm3 c 1 2 1)
    (h201 : rcomm3 c 2 0 1 = rcomm3 c 2 1 0) (h202 : rcomm3 c 2 0 2 = rcomm3 c 2 2 0)
    (h212 : rcomm3 c 2 1 2 = rcomm3 c 2 2 1) :
    c ∈ nilpotentNovikovVariety ℂ 4 := by
  refine mem_nilpotentNovikovVariety_iff_lowerCentral.mpr ⟨hls, ?_,
    lowerCentral_four_eq_bot_of_isStrictUpper4 hc⟩
  rw [rightComm_alg_iff_basis]
  have hlt (i j k : Fin 4) (hjk : j < k) (hi3 : i < 3) (hk3 : k < 3) :
      c.toBilinMap (c.toBilinMap (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1) =
        c.toBilinMap (c.toBilinMap (Pi.single i 1) (Pi.single k 1)) (Pi.single j 1) := by
    ext m
    rw [mul_left_coord, mul_left_coord]
    by_cases hm : m < 2
    · have hzero (a b : Fin 4) : ∑ r : Fin 4, c (i, a, r) * c (r, b, m) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          by_cases hr : r = 0
          · subst hr; rw [hc i a 0 (Or.inl (Fin.zero_le _)), zero_mul]
          · rw [hc r b m (Or.inl (Fin.le_def.mpr (by omega))), mul_zero]
      rw [hzero j k, hzero k j]
    · have hm23 : m = 2 ∨ m = 3 := by omega
      rcases hm23 with rfl | rfl
      · rw [mul_left_coord_two_of_isStrictUpper4 hc, mul_left_coord_two_of_isStrictUpper4 hc]
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp_all [Fin.lt_def, hc 1 2 2 (Or.inr (le_refl 2))]
      · simp only [Fin.sum_univ_four, hc i j 0 (Or.inl (Fin.zero_le _)),
          hc i k 0 (Or.inl (Fin.zero_le _)), hc 3 k 3 (Or.inl (le_refl 3)),
          hc 3 j 3 (Or.inl (le_refl 3)), zero_mul, mul_zero, zero_add, add_zero]
        change rcomm3 c i j k = rcomm3 c i k j
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first
          | (exfalso; exact absurd hjk (by decide))
          | (exfalso; exact absurd hi3 (by decide))
          | (exfalso; exact absurd hk3 (by decide))
          | exact h001 | exact h002 | exact h012
          | exact h101 | exact h102 | exact h112
          | exact h201 | exact h202 | exact h212
  intro i j k
  by_cases h3 : i = 3 ∨ j = 3 ∨ k = 3
  · ext m; rw [mul_left_coord, mul_left_coord]
    have hzero (a b : Fin 4) (h3' : i = 3 ∨ a = 3 ∨ b = 3) :
        ∑ r : Fin 4, c (i, a, r) * c (r, b, m) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rcases h3' with rfl | rfl | rfl
        · rw [hc 3 a r (Or.inl (Fin.le_last _)), zero_mul]
        · rw [hc i 3 r (Or.inr (Fin.le_last _)), zero_mul]
        · rw [hc r 3 m (Or.inr (Fin.le_last _)), mul_zero]
    rw [hzero j k h3, hzero k j (by rcases h3 with rfl | rfl | rfl <;> simp)]
  · push Not at h3
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact hlt i j k hjk (by omega) (by omega)
    · rfl
    · exact (hlt i k j hkj (by omega) (by omega)).symm

private lemma not_mem_nilpotentNovikovVariety_of_basis_ne {c : AlgStruct ℂ 4} (i j k m : Fin 4)
    (h : c (i, j, 0) * c (0, k, m) + c (i, j, 1) * c (1, k, m) +
        c (i, j, 2) * c (2, k, m) + c (i, j, 3) * c (3, k, m) ≠
      c (i, k, 0) * c (0, j, m) + c (i, k, 1) * c (1, j, m) +
        c (i, k, 2) * c (2, j, m) + c (i, k, 3) * c (3, j, m)) :
    c ∉ nilpotentNovikovVariety ℂ 4 := by
  intro hc
  have hrc := (mem_nilpotentNovikovVariety_iff_lowerCentral.mp hc).2.1
  have hm := congrFun (rightComm_alg_iff_basis.mp hrc i j k) m
  rw [mul_left_coord, mul_left_coord, Fin.sum_univ_four, Fin.sum_univ_four] at hm
  exact h (by simpa [add_assoc] using hm)

private lemma polyFamily_mkAlgStruct {σ : Type*} {n : ℕ}
    (entries : List (Fin n × Fin n × Fin n × MvPolynomial σ ℂ)) (x : σ → ℂ) :
    polyFamily (mkAlgStruct (MvPolynomial σ ℂ) n entries) x =
      mkAlgStruct ℂ n
        (entries.map fun e ↦ (e.1, e.2.1, e.2.2.1, MvPolynomial.aeval x e.2.2.2)) := by
  ext ⟨i, j, k⟩
  rw [polyFamily_apply, mkAlgStruct_apply, mkAlgStruct_apply, map_list_sum, List.map_map,
    List.map_map]
  congr 1; congr 1; funext ⟨a, b, d, p⟩
  simp only [Function.comp_apply]
  split_ifs <;> simp

end Helpers

/-! ### 2. The 24 Non-Novikov 4D Nilpotent LSA Models (`L4_01`–`L4_24`) -/

section NonNovikovModels

/-- 4D non-Novikov nilpotent LSA `L^4_{01}` (`e₁²=e₂, e₁e₂=e₄, e₂e₃=e₄, e₃e₁=e₄`). -/
def L4_01 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 3, 1), (1, 2, 3, 1), (2, 0, 3, 1)]
/-- Definitional unfolding of `L4_01`. -/
theorem L4_01_def :
    L4_01 = mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 3, 1), (1, 2, 3, 1), (2, 0, 3, 1)] := by rfl
/-- Coordinate formula for `L4_01`. -/
@[simp] theorem L4_01_apply (i j k : Fin 4) :
    L4_01 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 3 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 else if i = 2 ∧ j = 0 ∧ k = 3 then 1 else 0 := by
  rw [L4_01_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{02}` (`e₁²=e₂, e₂e₃=e₄, e₃e₁=e₄`). -/
def L4_02 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 1, 1), (1, 2, 3, 1), (2, 0, 3, 1)]
/-- Definitional unfolding of `L4_02`. -/
theorem L4_02_def :
    L4_02 = mkAlgStruct ℂ 4 [(0, 0, 1, 1), (1, 2, 3, 1), (2, 0, 3, 1)] := by rfl
/-- Coordinate formula for `L4_02`. -/
@[simp] theorem L4_02_apply (i j k : Fin 4) :
    L4_02 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 1 ∧ j = 2 ∧ k = 3 then 1
      else if i = 2 ∧ j = 0 ∧ k = 3 then 1 else 0 := by
  rw [L4_02_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{03}` (`e₁²=e₂, e₁e₂=e₄, e₂e₃=e₄`). -/
def L4_03 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 3, 1), (1, 2, 3, 1)]
/-- Definitional unfolding of `L4_03`. -/
theorem L4_03_def :
    L4_03 = mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 3, 1), (1, 2, 3, 1)] := by rfl
/-- Coordinate formula for `L4_03`. -/
@[simp] theorem L4_03_apply (i j k : Fin 4) :
    L4_03 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 3 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 else 0 := by
  rw [L4_03_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{04}` (`e₁²=e₂, e₂e₃=e₄`). -/
def L4_04 : AlgStruct ℂ 4 := mkAlgStruct ℂ 4 [(0, 0, 1, 1), (1, 2, 3, 1)]
/-- Definitional unfolding of `L4_04`. -/
theorem L4_04_def : L4_04 = mkAlgStruct ℂ 4 [(0, 0, 1, 1), (1, 2, 3, 1)] := by rfl
/-- Coordinate formula for `L4_04`. -/
@[simp] theorem L4_04_apply (i j k : Fin 4) :
    L4_04 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 1 ∧ j = 2 ∧ k = 3 then 1 else 0 := by
  rw [L4_04_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{05}` (`e₁²=e₃, e₂²=e₃, e₃e₁=e₄`). -/
def L4_05 : AlgStruct ℂ 4 := mkAlgStruct ℂ 4 [(0, 0, 2, 1), (1, 1, 2, 1), (2, 0, 3, 1)]
/-- Definitional unfolding of `L4_05`. -/
theorem L4_05_def : L4_05 = mkAlgStruct ℂ 4 [(0, 0, 2, 1), (1, 1, 2, 1), (2, 0, 3, 1)] := by rfl
/-- Coordinate formula for `L4_05`. -/
@[simp] theorem L4_05_apply (i j k : Fin 4) :
    L4_05 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then 1 else if i = 1 ∧ j = 1 ∧ k = 2 then 1
      else if i = 2 ∧ j = 0 ∧ k = 3 then 1 else 0 := by
  rw [L4_05_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{06}` (`e₁²=e₃, e₁e₂=e₄, e₂²=e₃, e₃e₁=e₄`). -/
def L4_06 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, 1), (0, 1, 3, 1), (1, 1, 2, 1), (2, 0, 3, 1)]
/-- Definitional unfolding of `L4_06`. -/
theorem L4_06_def :
    L4_06 = mkAlgStruct ℂ 4 [(0, 0, 2, 1), (0, 1, 3, 1), (1, 1, 2, 1), (2, 0, 3, 1)] := by rfl
/-- Coordinate formula for `L4_06`. -/
@[simp] theorem L4_06_apply (i j k : Fin 4) :
    L4_06 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then 1 else if i = 0 ∧ j = 1 ∧ k = 3 then 1
      else if i = 1 ∧ j = 1 ∧ k = 2 then 1 else if i = 2 ∧ j = 0 ∧ k = 3 then 1 else 0 := by
  rw [L4_06_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{07}` (`e₁²=e₃, e₂²=e₃, e₃e₁=e₄, e₃e₂=i e₄`). -/
def L4_07 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, 1), (1, 1, 2, 1), (2, 0, 3, 1), (2, 1, 3, Complex.I)]
/-- Definitional unfolding of `L4_07`. -/
theorem L4_07_def :
    L4_07 = mkAlgStruct ℂ 4 [(0, 0, 2, 1), (1, 1, 2, 1), (2, 0, 3, 1), (2, 1, 3, Complex.I)] := by
  rfl
/-- Coordinate formula for `L4_07`. -/
@[simp] theorem L4_07_apply (i j k : Fin 4) :
    L4_07 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then 1 else if i = 1 ∧ j = 1 ∧ k = 2 then 1
      else if i = 2 ∧ j = 0 ∧ k = 3 then 1
      else if i = 2 ∧ j = 1 ∧ k = 3 then Complex.I else 0 := by
  rw [L4_07_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{08}` (`e₁²=e₃, e₁e₂=e₄, e₂²=e₃, e₃e₁=e₄, e₃e₂=i e₄`). -/
def L4_08 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, 1), (0, 1, 3, 1), (1, 1, 2, 1), (2, 0, 3, 1), (2, 1, 3, Complex.I)]
/-- Definitional unfolding of `L4_08`. -/
theorem L4_08_def :
    L4_08 = mkAlgStruct ℂ 4
      [(0, 0, 2, 1), (0, 1, 3, 1), (1, 1, 2, 1), (2, 0, 3, 1), (2, 1, 3, Complex.I)] := by rfl
/-- Coordinate formula for `L4_08`. -/
@[simp] theorem L4_08_apply (i j k : Fin 4) :
    L4_08 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then 1 else if i = 0 ∧ j = 1 ∧ k = 3 then 1
      else if i = 1 ∧ j = 1 ∧ k = 2 then 1 else if i = 2 ∧ j = 0 ∧ k = 3 then 1
      else if i = 2 ∧ j = 1 ∧ k = 3 then Complex.I else 0 := by
  rw [L4_08_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{09}` (`e₁e₂=e₃, e₁e₃=-2 e₄, e₂e₁=-e₃, e₃e₁=e₄`). -/
def L4_09 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 1, 2, 1), (0, 2, 3, -2), (1, 0, 2, -1), (2, 0, 3, 1)]
/-- Definitional unfolding of `L4_09`. -/
theorem L4_09_def :
    L4_09 = mkAlgStruct ℂ 4 [(0, 1, 2, 1), (0, 2, 3, -2), (1, 0, 2, -1), (2, 0, 3, 1)] := by rfl
/-- Coordinate formula for `L4_09`. -/
@[simp] theorem L4_09_apply (i j k : Fin 4) :
    L4_09 (i, j, k) =
      if i = 0 ∧ j = 1 ∧ k = 2 then 1 else if i = 0 ∧ j = 2 ∧ k = 3 then -2
      else if i = 1 ∧ j = 0 ∧ k = 2 then -1 else if i = 2 ∧ j = 0 ∧ k = 3 then 1 else 0 := by
  rw [L4_09_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{10}` (`e₁e₂=e₃, e₁e₃=-2 e₄, e₂e₁=-e₃, e₂²=e₄, e₃e₁=e₄`). -/
def L4_10 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 1, 2, 1), (0, 2, 3, -2), (1, 0, 2, -1), (1, 1, 3, 1), (2, 0, 3, 1)]
/-- Definitional unfolding of `L4_10`. -/
theorem L4_10_def :
    L4_10 = mkAlgStruct ℂ 4
      [(0, 1, 2, 1), (0, 2, 3, -2), (1, 0, 2, -1), (1, 1, 3, 1), (2, 0, 3, 1)] := by rfl
/-- Coordinate formula for `L4_10`. -/
@[simp] theorem L4_10_apply (i j k : Fin 4) :
    L4_10 (i, j, k) =
      if i = 0 ∧ j = 1 ∧ k = 2 then 1 else if i = 0 ∧ j = 2 ∧ k = 3 then -2
      else if i = 1 ∧ j = 0 ∧ k = 2 then -1 else if i = 1 ∧ j = 1 ∧ k = 3 then 1
      else if i = 2 ∧ j = 0 ∧ k = 3 then 1 else 0 := by
  rw [L4_10_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{11}(λ)`. -/
def L4_11 (lam : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, lam), (1, 0, 2, 1), (1, 1, 2, 1), (1, 2, 3, 1), (2, 0, 3, lam)]
/-- Definitional unfolding of `L4_11`. -/
theorem L4_11_def (lam : ℂ) :
    L4_11 lam = mkAlgStruct ℂ 4
      [(0, 0, 2, lam), (1, 0, 2, 1), (1, 1, 2, 1), (1, 2, 3, 1), (2, 0, 3, lam)] := by rfl
/-- Coordinate formula for `L4_11`. -/
@[simp] theorem L4_11_apply (lam : ℂ) (i j k : Fin 4) :
    L4_11 lam (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then lam else if i = 1 ∧ j = 0 ∧ k = 2 then 1
      else if i = 1 ∧ j = 1 ∧ k = 2 then 1 else if i = 1 ∧ j = 2 ∧ k = 3 then 1
      else if i = 2 ∧ j = 0 ∧ k = 3 then lam else 0 := by
  rw [L4_11_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{12}(λ)`. -/
def L4_12 (lam : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 2, lam), (0, 1, 3, 1), (1, 0, 2, 1), (1, 1, 2, 1), (1, 2, 3, 1), (2, 0, 3, lam)]
/-- Definitional unfolding of `L4_12`. -/
theorem L4_12_def (lam : ℂ) :
    L4_12 lam = mkAlgStruct ℂ 4
      [(0, 0, 2, lam), (0, 1, 3, 1), (1, 0, 2, 1), (1, 1, 2, 1), (1, 2, 3, 1), (2, 0, 3, lam)] := by
  rfl
/-- Coordinate formula for `L4_12`. -/
@[simp] theorem L4_12_apply (lam : ℂ) (i j k : Fin 4) :
    L4_12 lam (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then lam else if i = 0 ∧ j = 1 ∧ k = 3 then 1
      else if i = 1 ∧ j = 0 ∧ k = 2 then 1 else if i = 1 ∧ j = 1 ∧ k = 2 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 else if i = 2 ∧ j = 0 ∧ k = 3 then lam else 0 := by
  rw [L4_12_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- Parametric two-variable form of `L^4_{13}` (`g` stands for `√(1 - 4λ)`). -/
def L4_13_param (lam g : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1), (1, 1, 2, 1),
    (1, 2, 3, 1 - g), (2, 0, 3, -lam * (1 + g)), (2, 1, 3, -2 * lam)]
/-- Definitional unfolding of `L4_13_param`. -/
theorem L4_13_param_def (lam g : ℂ) :
    L4_13_param lam g = mkAlgStruct ℂ 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1),
      (1, 1, 2, 1), (1, 2, 3, 1 - g), (2, 0, 3, -lam * (1 + g)), (2, 1, 3, -2 * lam)] := by rfl
/-- Coordinate formula for `L4_13_param`. -/
@[simp] theorem L4_13_param_apply (lam g : ℂ) (i j k : Fin 4) :
    L4_13_param lam g (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then lam else if i = 0 ∧ j = 2 ∧ k = 3 then 2 * lam
      else if i = 1 ∧ j = 0 ∧ k = 2 then 1 else if i = 1 ∧ j = 1 ∧ k = 2 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 - g
      else if i = 2 ∧ j = 0 ∧ k = 3 then -lam * (1 + g)
      else if i = 2 ∧ j = 1 ∧ k = 3 then -2 * lam else 0 := by
  rw [L4_13_param_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{13}(λ)`. -/
noncomputable def L4_13 (lam : ℂ) : AlgStruct ℂ 4 :=
  L4_13_param lam (Complex.sqrt (1 - 4 * lam))
/-- Definitional unfolding of `L4_13`. -/
theorem L4_13_def (lam : ℂ) :
    L4_13 lam = L4_13_param lam (Complex.sqrt (1 - 4 * lam)) := by rfl
/-- Coordinate formula for `L4_13`. -/
@[simp] theorem L4_13_apply (lam : ℂ) (i j k : Fin 4) :
    L4_13 lam (i, j, k) = L4_13_param lam (Complex.sqrt (1 - 4 * lam)) (i, j, k) := by rfl

/-- Parametric two-variable form of `L^4_{14}` (`g` stands for `√(1 - 4λ)`). -/
def L4_14_param (lam g : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1), (1, 1, 2, 1),
    (1, 1, 3, 1), (1, 2, 3, 1 - g), (2, 0, 3, -lam * (1 + g)), (2, 1, 3, -2 * lam)]
/-- Definitional unfolding of `L4_14_param`. -/
theorem L4_14_param_def (lam g : ℂ) :
    L4_14_param lam g = mkAlgStruct ℂ 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1),
      (1, 1, 2, 1), (1, 1, 3, 1), (1, 2, 3, 1 - g), (2, 0, 3, -lam * (1 + g)),
      (2, 1, 3, -2 * lam)] := by rfl
/-- Coordinate formula for `L4_14_param`. -/
@[simp] theorem L4_14_param_apply (lam g : ℂ) (i j k : Fin 4) :
    L4_14_param lam g (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then lam else if i = 0 ∧ j = 2 ∧ k = 3 then 2 * lam
      else if i = 1 ∧ j = 0 ∧ k = 2 then 1 else if i = 1 ∧ j = 1 ∧ k = 2 then 1
      else if i = 1 ∧ j = 1 ∧ k = 3 then 1 else if i = 1 ∧ j = 2 ∧ k = 3 then 1 - g
      else if i = 2 ∧ j = 0 ∧ k = 3 then -lam * (1 + g)
      else if i = 2 ∧ j = 1 ∧ k = 3 then -2 * lam else 0 := by
  rw [L4_14_param_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{14}(λ)`. -/
noncomputable def L4_14 (lam : ℂ) : AlgStruct ℂ 4 :=
  L4_14_param lam (Complex.sqrt (1 - 4 * lam))
/-- Definitional unfolding of `L4_14`. -/
theorem L4_14_def (lam : ℂ) :
    L4_14 lam = L4_14_param lam (Complex.sqrt (1 - 4 * lam)) := by rfl
/-- Coordinate formula for `L4_14`. -/
@[simp] theorem L4_14_apply (lam : ℂ) (i j k : Fin 4) :
    L4_14 lam (i, j, k) = L4_14_param lam (Complex.sqrt (1 - 4 * lam)) (i, j, k) := by rfl

/-- Branch-free polynomial reparameterization `L^4_{14}((1 - g²)/4)` by `g`. -/
noncomputable def L4_14_g (g : ℂ) : AlgStruct ℂ 4 := L4_14_param ((1 - g ^ 2) / 4) g
/-- Definitional unfolding of `L4_14_g`. -/
theorem L4_14_g_def (g : ℂ) : L4_14_g g = L4_14_param ((1 - g ^ 2) / 4) g := by rfl
/-- Coordinate formula for `L4_14_g`. -/
@[simp] theorem L4_14_g_apply (g : ℂ) (i j k : Fin 4) :
    L4_14_g g (i, j, k) = L4_14_param ((1 - g ^ 2) / 4) g (i, j, k) := by rfl

/-- Parametric two-variable form of `L^4_{15}` (`g` stands for `√(1 - 4λ)`). -/
def L4_15_param (lam g : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1), (1, 1, 2, 1),
    (1, 2, 3, 1 + g), (2, 0, 3, -lam * (1 - g)), (2, 1, 3, -2 * lam)]
/-- Definitional unfolding of `L4_15_param`. -/
theorem L4_15_param_def (lam g : ℂ) :
    L4_15_param lam g = mkAlgStruct ℂ 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1),
      (1, 1, 2, 1), (1, 2, 3, 1 + g), (2, 0, 3, -lam * (1 - g)), (2, 1, 3, -2 * lam)] := by rfl
/-- Coordinate formula for `L4_15_param`. -/
@[simp] theorem L4_15_param_apply (lam g : ℂ) (i j k : Fin 4) :
    L4_15_param lam g (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then lam else if i = 0 ∧ j = 2 ∧ k = 3 then 2 * lam
      else if i = 1 ∧ j = 0 ∧ k = 2 then 1 else if i = 1 ∧ j = 1 ∧ k = 2 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 + g
      else if i = 2 ∧ j = 0 ∧ k = 3 then -lam * (1 - g)
      else if i = 2 ∧ j = 1 ∧ k = 3 then -2 * lam else 0 := by
  rw [L4_15_param_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{15}(λ)`. -/
noncomputable def L4_15 (lam : ℂ) : AlgStruct ℂ 4 :=
  L4_15_param lam (Complex.sqrt (1 - 4 * lam))
/-- Definitional unfolding of `L4_15`. -/
theorem L4_15_def (lam : ℂ) :
    L4_15 lam = L4_15_param lam (Complex.sqrt (1 - 4 * lam)) := by rfl
/-- Coordinate formula for `L4_15`. -/
@[simp] theorem L4_15_apply (lam : ℂ) (i j k : Fin 4) :
    L4_15 lam (i, j, k) = L4_15_param lam (Complex.sqrt (1 - 4 * lam)) (i, j, k) := by rfl

/-- Parametric two-variable form of `L^4_{16}` (`g` stands for `√(1 - 4λ)`). -/
def L4_16_param (lam g : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1), (1, 1, 2, 1),
    (1, 1, 3, 1), (1, 2, 3, 1 + g), (2, 0, 3, -lam * (1 - g)), (2, 1, 3, -2 * lam)]
/-- Definitional unfolding of `L4_16_param`. -/
theorem L4_16_param_def (lam g : ℂ) :
    L4_16_param lam g = mkAlgStruct ℂ 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1),
      (1, 1, 2, 1), (1, 1, 3, 1), (1, 2, 3, 1 + g), (2, 0, 3, -lam * (1 - g)),
      (2, 1, 3, -2 * lam)] := by rfl
/-- Coordinate formula for `L4_16_param`. -/
@[simp] theorem L4_16_param_apply (lam g : ℂ) (i j k : Fin 4) :
    L4_16_param lam g (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then lam else if i = 0 ∧ j = 2 ∧ k = 3 then 2 * lam
      else if i = 1 ∧ j = 0 ∧ k = 2 then 1 else if i = 1 ∧ j = 1 ∧ k = 2 then 1
      else if i = 1 ∧ j = 1 ∧ k = 3 then 1 else if i = 1 ∧ j = 2 ∧ k = 3 then 1 + g
      else if i = 2 ∧ j = 0 ∧ k = 3 then -lam * (1 - g)
      else if i = 2 ∧ j = 1 ∧ k = 3 then -2 * lam else 0 := by
  rw [L4_16_param_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{16}(λ)`. -/
noncomputable def L4_16 (lam : ℂ) : AlgStruct ℂ 4 :=
  L4_16_param lam (Complex.sqrt (1 - 4 * lam))
/-- Definitional unfolding of `L4_16`. -/
theorem L4_16_def (lam : ℂ) :
    L4_16 lam = L4_16_param lam (Complex.sqrt (1 - 4 * lam)) := by rfl
/-- Coordinate formula for `L4_16`. -/
@[simp] theorem L4_16_apply (lam : ℂ) (i j k : Fin 4) :
    L4_16 lam (i, j, k) = L4_16_param lam (Complex.sqrt (1 - 4 * lam)) (i, j, k) := by rfl

/-- Branch-free polynomial reparameterization `L^4_{16}((1 - g²)/4)` by `g`. -/
noncomputable def L4_16_g (g : ℂ) : AlgStruct ℂ 4 := L4_16_param ((1 - g ^ 2) / 4) g
/-- Definitional unfolding of `L4_16_g`. -/
theorem L4_16_g_def (g : ℂ) : L4_16_g g = L4_16_param ((1 - g ^ 2) / 4) g := by rfl
/-- Coordinate formula for `L4_16_g`. -/
@[simp] theorem L4_16_g_apply (g : ℂ) (i j k : Fin 4) :
    L4_16_g g (i, j, k) = L4_16_param ((1 - g ^ 2) / 4) g (i, j, k) := by rfl

private lemma sqrt_one_sub_four_mul_eq {g : ℂ} (hg : 0 < g.re) :
    Complex.sqrt (1 - 4 * ((1 - g ^ 2) / 4)) = g := by
  have h1 : 1 - 4 * ((1 - g ^ 2) / 4) = g ^ 2 := by ring
  rw [h1]
  have hsq : Complex.sqrt (g ^ 2) ^ 2 = g ^ 2 := Complex.sq_sqrt (g ^ 2)
  have hmul : (Complex.sqrt (g ^ 2) - g) * (Complex.sqrt (g ^ 2) + g) = 0 := by
    linear_combination hsq
  have hne : Complex.sqrt (g ^ 2) + g ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith [Complex.sqrt_re_nonneg (g ^ 2)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)

/-- On the right half-plane `0 < g.re`, `L4_14_g g` coincides with `L4_14 ((1 - g ^ 2) / 4)`. -/
theorem L4_14_g_eq_L4_14 {g : ℂ} (hg : 0 < g.re) : L4_14_g g = L4_14 ((1 - g ^ 2) / 4) := by
  rw [L4_14_g_def, L4_14_def, sqrt_one_sub_four_mul_eq hg]

/-- On the right half-plane `0 < g.re`, `L4_16_g g` coincides with `L4_16 ((1 - g ^ 2) / 4)`. -/
theorem L4_16_g_eq_L4_16 {g : ℂ} (hg : 0 < g.re) : L4_16_g g = L4_16 ((1 - g ^ 2) / 4) := by
  rw [L4_16_g_def, L4_16_def, sqrt_one_sub_four_mul_eq hg]

/-- 4D non-Novikov nilpotent LSA `L^4_{17}(α)`. -/
def L4_17 (alpha : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 1, 1), (0, 2, 3, alpha), (1, 0, 2, 1), (1, 1, 3, 1), (2, 0, 3, 1 - alpha)]
/-- Definitional unfolding of `L4_17`. -/
theorem L4_17_def (alpha : ℂ) :
    L4_17 alpha = mkAlgStruct ℂ 4
      [(0, 0, 1, 1), (0, 2, 3, alpha), (1, 0, 2, 1), (1, 1, 3, 1), (2, 0, 3, 1 - alpha)] := by
  rfl
/-- Coordinate formula for `L4_17`. -/
@[simp] theorem L4_17_apply (alpha : ℂ) (i j k : Fin 4) :
    L4_17 alpha (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 2 ∧ k = 3 then alpha
      else if i = 1 ∧ j = 0 ∧ k = 2 then 1 else if i = 1 ∧ j = 1 ∧ k = 3 then 1
      else if i = 2 ∧ j = 0 ∧ k = 3 then 1 - alpha else 0 := by
  rw [L4_17_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{18}`. -/
def L4_18 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 1, 1), (0, 1, 3, 1), (0, 2, 3, -1), (1, 0, 2, 1), (1, 1, 3, 1), (2, 0, 3, 2)]
/-- Definitional unfolding of `L4_18`. -/
theorem L4_18_def :
    L4_18 = mkAlgStruct ℂ 4
      [(0, 0, 1, 1), (0, 1, 3, 1), (0, 2, 3, -1), (1, 0, 2, 1), (1, 1, 3, 1), (2, 0, 3, 2)] := by
  rfl
/-- Coordinate formula for `L4_18`. -/
@[simp] theorem L4_18_apply (i j k : Fin 4) :
    L4_18 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 3 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then -1 else if i = 1 ∧ j = 0 ∧ k = 2 then 1
      else if i = 1 ∧ j = 1 ∧ k = 3 then 1 else if i = 2 ∧ j = 0 ∧ k = 3 then 2 else 0 := by
  rw [L4_18_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{19}` (`e₁²=e₂, e₂e₁=e₃, e₂e₃=e₄`). -/
def L4_19 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 1, 1), (1, 0, 2, 1), (1, 2, 3, 1)]
/-- Definitional unfolding of `L4_19`. -/
theorem L4_19_def :
    L4_19 = mkAlgStruct ℂ 4 [(0, 0, 1, 1), (1, 0, 2, 1), (1, 2, 3, 1)] := by rfl
/-- Coordinate formula for `L4_19`. -/
@[simp] theorem L4_19_apply (i j k : Fin 4) :
    L4_19 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 1 ∧ j = 0 ∧ k = 2 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 else 0 := by
  rw [L4_19_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{20}` (`e₁²=e₂, e₁e₃=e₄, e₂e₁=e₃, e₂e₃=e₄, e₃e₁=-e₄`). -/
def L4_20 : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 2, 3, 1), (1, 0, 2, 1), (1, 2, 3, 1), (2, 0, 3, -1)]
/-- Definitional unfolding of `L4_20`. -/
theorem L4_20_def :
    L4_20 = mkAlgStruct ℂ 4
      [(0, 0, 1, 1), (0, 2, 3, 1), (1, 0, 2, 1), (1, 2, 3, 1), (2, 0, 3, -1)] := by rfl
/-- Coordinate formula for `L4_20`. -/
@[simp] theorem L4_20_apply (i j k : Fin 4) :
    L4_20 (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 2 ∧ k = 3 then 1
      else if i = 1 ∧ j = 0 ∧ k = 2 then 1 else if i = 1 ∧ j = 2 ∧ k = 3 then 1
      else if i = 2 ∧ j = 0 ∧ k = 3 then -1 else 0 := by
  rw [L4_20_def]; exact mkAlgStruct_eq_fold _ (by decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{21}(α)`. -/
def L4_21 (alpha : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 3, 1), (0, 2, 3, alpha), (1, 0, 2, 1),
    (1, 2, 3, 1), (2, 0, 3, -alpha)]
/-- Definitional unfolding of `L4_21`. -/
theorem L4_21_def (alpha : ℂ) :
    L4_21 alpha = mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 3, 1), (0, 2, 3, alpha), (1, 0, 2, 1),
      (1, 2, 3, 1), (2, 0, 3, -alpha)] := by rfl
/-- Coordinate formula for `L4_21`. -/
@[simp] theorem L4_21_apply (alpha : ℂ) (i j k : Fin 4) :
    L4_21 alpha (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 3 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then alpha else if i = 1 ∧ j = 0 ∧ k = 2 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 else if i = 2 ∧ j = 0 ∧ k = 3 then -alpha else 0 := by
  rw [L4_21_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{22}(α)`. -/
def L4_22 (alpha : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 * alpha + 1),
    (1, 0, 3, 1), (1, 1, 3, 1), (2, 0, 3, -1)]
/-- Definitional unfolding of `L4_22`. -/
theorem L4_22_def (alpha : ℂ) :
    L4_22 alpha = mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 * alpha + 1),
      (1, 0, 3, 1), (1, 1, 3, 1), (2, 0, 3, -1)] := by rfl
/-- Coordinate formula for `L4_22`. -/
@[simp] theorem L4_22_apply (alpha : ℂ) (i j k : Fin 4) :
    L4_22 alpha (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then 2 * alpha + 1
      else if i = 1 ∧ j = 0 ∧ k = 3 then 1 else if i = 1 ∧ j = 1 ∧ k = 3 then 1
      else if i = 2 ∧ j = 0 ∧ k = 3 then -1 else 0 := by
  rw [L4_22_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{23}(λ, α)`. -/
def L4_23 (lam alpha : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, (2 - lam) * alpha + 1),
    (1, 0, 2, lam), (1, 1, 3, lam * alpha + 1), (2, 0, 3, lam * alpha - 1)]
/-- Definitional unfolding of `L4_23`. -/
theorem L4_23_def (lam alpha : ℂ) :
    L4_23 lam alpha = mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 2, 1),
      (0, 2, 3, (2 - lam) * alpha + 1), (1, 0, 2, lam), (1, 1, 3, lam * alpha + 1),
      (2, 0, 3, lam * alpha - 1)] := by rfl
/-- Coordinate formula for `L4_23`. -/
@[simp] theorem L4_23_apply (lam alpha : ℂ) (i j k : Fin 4) :
    L4_23 lam alpha (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then (2 - lam) * alpha + 1
      else if i = 1 ∧ j = 0 ∧ k = 2 then lam
      else if i = 1 ∧ j = 1 ∧ k = 3 then lam * alpha + 1
      else if i = 2 ∧ j = 0 ∧ k = 3 then lam * alpha - 1 else 0 := by
  rw [L4_23_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D non-Novikov nilpotent LSA `L^4_{24}(λ)`. -/
def L4_24 (lam : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 * (3 - lam)), (1, 0, 2, lam),
    (1, 0, 3, 1), (1, 1, 3, 2 * lam * (lam + 1)), (2, 0, 3, 4 * lam)]
/-- Definitional unfolding of `L4_24`. -/
theorem L4_24_def (lam : ℂ) :
    L4_24 lam = mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 * (3 - lam)),
      (1, 0, 2, lam), (1, 0, 3, 1), (1, 1, 3, 2 * lam * (lam + 1)), (2, 0, 3, 4 * lam)] := by rfl
/-- Coordinate formula for `L4_24`. -/
@[simp] theorem L4_24_apply (lam : ℂ) (i j k : Fin 4) :
    L4_24 lam (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then 2 * (3 - lam)
      else if i = 1 ∧ j = 0 ∧ k = 2 then lam else if i = 1 ∧ j = 0 ∧ k = 3 then 1
      else if i = 1 ∧ j = 1 ∧ k = 3 then 2 * lam * (lam + 1)
      else if i = 2 ∧ j = 0 ∧ k = 3 then 4 * lam else 0 := by
  rw [L4_24_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

end NonNovikovModels

/-! ### 3. 4D Novikov Models and Printed-`N^4_{22}` Erratum Counterexample -/

section NovikovModels

/-- 4D nilpotent Novikov algebra `N^4_{20}(α)`. -/
def N4_20 (alpha : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 3, alpha), (0, 1, 2, 1), (0, 2, 3, 1), (1, 1, 3, 1), (1, 2, 3, 1), (2, 1, 3, -1)]
/-- Definitional unfolding of `N4_20`. -/
theorem N4_20_def (alpha : ℂ) :
    N4_20 alpha = mkAlgStruct ℂ 4
      [(0, 0, 3, alpha), (0, 1, 2, 1), (0, 2, 3, 1), (1, 1, 3, 1), (1, 2, 3, 1), (2, 1, 3, -1)] :=
  by rfl
/-- Coordinate formula for `N4_20`. -/
@[simp] theorem N4_20_apply (alpha : ℂ) (i j k : Fin 4) :
    N4_20 alpha (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 3 then alpha else if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then 1 else if i = 1 ∧ j = 1 ∧ k = 3 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 else if i = 2 ∧ j = 1 ∧ k = 3 then -1 else 0 := by
  rw [N4_20_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- 4D nilpotent Novikov algebra `N^4_{22}(λ)` (corrected formula with `e₂ e₁ = λ e₃`). -/
def N4_22 (lam : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 - lam), (1, 0, 2, lam), (1, 1, 3, lam), (2, 0, 3, lam)]
/-- Definitional unfolding of `N4_22`. -/
theorem N4_22_def (lam : ℂ) :
    N4_22 lam = mkAlgStruct ℂ 4
      [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 - lam),
        (1, 0, 2, lam), (1, 1, 3, lam), (2, 0, 3, lam)] := by rfl
/-- Coordinate formula for `N4_22`. -/
@[simp] theorem N4_22_apply (lam : ℂ) (i j k : Fin 4) :
    N4_22 lam (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then 2 - lam else if i = 1 ∧ j = 0 ∧ k = 2 then lam
      else if i = 1 ∧ j = 1 ∧ k = 3 then lam else if i = 2 ∧ j = 0 ∧ k = 3 then lam else 0 := by
  rw [N4_22_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- Printed table formula for `N^4_{22}(λ)` (`e₂ e₁ = λ e₄` instead of `λ e₃`). -/
def N4_22_printed (lam : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 - lam), (1, 0, 3, lam), (1, 1, 3, lam), (2, 0, 3, lam)]
/-- Definitional unfolding of `N4_22_printed`. -/
theorem N4_22_printed_def (lam : ℂ) :
    N4_22_printed lam = mkAlgStruct ℂ 4
      [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 - lam),
        (1, 0, 3, lam), (1, 1, 3, lam), (2, 0, 3, lam)] := by rfl
/-- Coordinate formula for `N4_22_printed`. -/
@[simp] theorem N4_22_printed_apply (lam : ℂ) (i j k : Fin 4) :
    N4_22_printed lam (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then 2 - lam else if i = 1 ∧ j = 0 ∧ k = 3 then lam
      else if i = 1 ∧ j = 1 ∧ k = 3 then lam else if i = 2 ∧ j = 0 ∧ k = 3 then lam else 0 := by
  rw [N4_22_printed_def]
  exact mkAlgStruct_eq_fold _ (by simp only [List.map_cons, List.map_nil]; decide) i j k

/-- Erratum counterexample: the printed table formula for `N^4_{22}(λ)` fails left-symmetry at
`(e₁, e₂, e₁)` whenever `λ ≠ 0`. -/
theorem not_isLeftSymmetric_N4_22_printed {lam : ℂ} (h : lam ≠ 0) :
    ¬ LinearMap.IsLeftSymmetric (N4_22_printed lam).toBilinMap := by
  intro hls
  have h010 := congrFun (hls (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)) 3
  simp only [LinearMap.mulAssociator_apply, Pi.sub_apply, mul_left_coord, mul_right_coord,
    Fin.sum_univ_four] at h010
  simp only [N4_22_printed_apply] at h010
  norm_num at h010
  exact h (by linear_combination h010 / 2)

end NovikovModels

/-! ### 4. Polynomial Family Representations -/

section PolynomialFamilies

/-- Polynomial family representation of `L^4_{12}(λ)` over `MvPolynomial Unit ℂ`. -/
noncomputable def L4_12_poly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial Unit ℂ :=
  mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 2, MvPolynomial.X ()), (0, 1, 3, 1),
    (1, 0, 2, 1), (1, 1, 2, 1), (1, 2, 3, 1), (2, 0, 3, MvPolynomial.X ())]
/-- Definitional unfolding of `L4_12_poly`. -/
theorem L4_12_poly_def :
    L4_12_poly = mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 2, MvPolynomial.X ()),
      (0, 1, 3, 1), (1, 0, 2, 1), (1, 1, 2, 1), (1, 2, 3, 1),
      (2, 0, 3, MvPolynomial.X ())] := by rfl
/-- Evaluating `polyFamily L4_12_poly` at `x` recovers `L4_12 (x ())`. -/
@[simp] theorem polyFamily_L4_12_poly (x : Unit → ℂ) :
    polyFamily L4_12_poly x = L4_12 (x ()) := by
  rw [L4_12_poly_def, polyFamily_mkAlgStruct, L4_12_def]; simp

/-- Polynomial family representation of `L^4_{21}(α)` over `MvPolynomial Unit ℂ`. -/
noncomputable def L4_21_poly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial Unit ℂ :=
  mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 1, 1), (0, 1, 3, 1),
    (0, 2, 3, MvPolynomial.X ()), (1, 0, 2, 1), (1, 2, 3, 1), (2, 0, 3, -MvPolynomial.X ())]
/-- Definitional unfolding of `L4_21_poly`. -/
theorem L4_21_poly_def :
    L4_21_poly = mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 1, 1), (0, 1, 3, 1),
      (0, 2, 3, MvPolynomial.X ()), (1, 0, 2, 1), (1, 2, 3, 1),
      (2, 0, 3, -MvPolynomial.X ())] := by rfl
/-- Evaluating `polyFamily L4_21_poly` at `x` recovers `L4_21 (x ())`. -/
@[simp] theorem polyFamily_L4_21_poly (x : Unit → ℂ) :
    polyFamily L4_21_poly x = L4_21 (x ()) := by
  rw [L4_21_poly_def, polyFamily_mkAlgStruct, L4_21_def]; simp

/-- Polynomial family representation of `L^4_{23}(λ, α)` over `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def L4_23_poly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 2) ℂ :=
  mkAlgStruct (MvPolynomial (Fin 2) ℂ) 4 [(0, 0, 1, 1), (0, 1, 2, 1),
    (0, 2, 3, (2 - MvPolynomial.X 0) * MvPolynomial.X 1 + 1), (1, 0, 2, MvPolynomial.X 0),
    (1, 1, 3, MvPolynomial.X 0 * MvPolynomial.X 1 + 1),
    (2, 0, 3, MvPolynomial.X 0 * MvPolynomial.X 1 - 1)]
/-- Definitional unfolding of `L4_23_poly`. -/
theorem L4_23_poly_def :
    L4_23_poly = mkAlgStruct (MvPolynomial (Fin 2) ℂ) 4 [(0, 0, 1, 1), (0, 1, 2, 1),
      (0, 2, 3, (2 - MvPolynomial.X 0) * MvPolynomial.X 1 + 1), (1, 0, 2, MvPolynomial.X 0),
      (1, 1, 3, MvPolynomial.X 0 * MvPolynomial.X 1 + 1),
      (2, 0, 3, MvPolynomial.X 0 * MvPolynomial.X 1 - 1)] := by rfl
/-- Evaluating `polyFamily L4_23_poly` at `x` recovers `L4_23 (x 0) (x 1)`. -/
@[simp] theorem polyFamily_L4_23_poly (x : Fin 2 → ℂ) :
    polyFamily L4_23_poly x = L4_23 (x 0) (x 1) := by
  rw [L4_23_poly_def, polyFamily_mkAlgStruct, L4_23_def]; simp

/-- Polynomial family representation of `L^4_{14,g}(g)` over `MvPolynomial Unit ℂ`. -/
noncomputable def L4_14_g_poly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial Unit ℂ :=
  let lam : MvPolynomial Unit ℂ := MvPolynomial.C (4⁻¹ : ℂ) * (1 - MvPolynomial.X () ^ 2)
  mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1),
    (1, 1, 2, 1), (1, 1, 3, 1), (1, 2, 3, 1 - MvPolynomial.X ()),
    (2, 0, 3, -lam * (1 + MvPolynomial.X ())), (2, 1, 3, -2 * lam)]
/-- Definitional unfolding of `L4_14_g_poly`. -/
theorem L4_14_g_poly_def :
    L4_14_g_poly =
      let lam : MvPolynomial Unit ℂ := MvPolynomial.C (4⁻¹ : ℂ) * (1 - MvPolynomial.X () ^ 2)
      mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1),
        (1, 1, 2, 1), (1, 1, 3, 1), (1, 2, 3, 1 - MvPolynomial.X ()),
        (2, 0, 3, -lam * (1 + MvPolynomial.X ())), (2, 1, 3, -2 * lam)] := by rfl
/-- Evaluating `polyFamily L4_14_g_poly` at `x` recovers `L4_14_g (x ())`. -/
@[simp] theorem polyFamily_L4_14_g_poly (x : Unit → ℂ) :
    polyFamily L4_14_g_poly x = L4_14_g (x ()) := by
  have hlam : MvPolynomial.aeval x (MvPolynomial.C (4⁻¹ : ℂ) * (1 - MvPolynomial.X () ^ 2)) =
      (1 - x () ^ 2) / 4 := by simp [div_eq_mul_inv, mul_comm]
  rw [L4_14_g_poly_def]; dsimp only; rw [polyFamily_mkAlgStruct, L4_14_g_def, L4_14_param_def]
  simp only [List.map_cons, List.map_nil, map_mul, map_neg, map_ofNat, map_one, map_sub,
    map_add, MvPolynomial.aeval_X, hlam]

/-- Polynomial family representation of `L^4_{16,g}(g)` over `MvPolynomial Unit ℂ`. -/
noncomputable def L4_16_g_poly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial Unit ℂ :=
  let lam : MvPolynomial Unit ℂ := MvPolynomial.C (4⁻¹ : ℂ) * (1 - MvPolynomial.X () ^ 2)
  mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1),
    (1, 1, 2, 1), (1, 1, 3, 1), (1, 2, 3, 1 + MvPolynomial.X ()),
    (2, 0, 3, -lam * (1 - MvPolynomial.X ())), (2, 1, 3, -2 * lam)]
/-- Definitional unfolding of `L4_16_g_poly`. -/
theorem L4_16_g_poly_def :
    L4_16_g_poly =
      let lam : MvPolynomial Unit ℂ := MvPolynomial.C (4⁻¹ : ℂ) * (1 - MvPolynomial.X () ^ 2)
      mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 2, lam), (0, 2, 3, 2 * lam), (1, 0, 2, 1),
        (1, 1, 2, 1), (1, 1, 3, 1), (1, 2, 3, 1 + MvPolynomial.X ()),
        (2, 0, 3, -lam * (1 - MvPolynomial.X ())), (2, 1, 3, -2 * lam)] := by rfl
/-- Evaluating `polyFamily L4_16_g_poly` at `x` recovers `L4_16_g (x ())`. -/
@[simp] theorem polyFamily_L4_16_g_poly (x : Unit → ℂ) :
    polyFamily L4_16_g_poly x = L4_16_g (x ()) := by
  have hlam : MvPolynomial.aeval x (MvPolynomial.C (4⁻¹ : ℂ) * (1 - MvPolynomial.X () ^ 2)) =
      (1 - x () ^ 2) / 4 := by simp [div_eq_mul_inv, mul_comm]
  rw [L4_16_g_poly_def]; dsimp only; rw [polyFamily_mkAlgStruct, L4_16_g_def, L4_16_param_def]
  simp only [List.map_cons, List.map_nil, map_mul, map_neg, map_ofNat, map_one, map_sub,
    map_add, MvPolynomial.aeval_X, hlam]

/-- Polynomial family representation of `N^4_{20}(α)` over `MvPolynomial Unit ℂ`. -/
noncomputable def N4_20_poly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial Unit ℂ :=
  mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 3, MvPolynomial.X ()), (0, 1, 2, 1),
    (0, 2, 3, 1), (1, 1, 3, 1), (1, 2, 3, 1), (2, 1, 3, -1)]
/-- Definitional unfolding of `N4_20_poly`. -/
theorem N4_20_poly_def :
    N4_20_poly = mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 3, MvPolynomial.X ()),
      (0, 1, 2, 1), (0, 2, 3, 1), (1, 1, 3, 1), (1, 2, 3, 1), (2, 1, 3, -1)] := by rfl
/-- Evaluating `polyFamily N4_20_poly` at `x` recovers `N4_20 (x ())`. -/
@[simp] theorem polyFamily_N4_20_poly (x : Unit → ℂ) :
    polyFamily N4_20_poly x = N4_20 (x ()) := by
  rw [N4_20_poly_def, polyFamily_mkAlgStruct, N4_20_def]; simp

/-- Polynomial family representation of `N^4_{22}(λ)` over `MvPolynomial Unit ℂ`. -/
noncomputable def N4_22_poly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial Unit ℂ :=
  mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 1, 1), (0, 1, 2, 1),
    (0, 2, 3, 2 - MvPolynomial.X ()), (1, 0, 2, MvPolynomial.X ()),
    (1, 1, 3, MvPolynomial.X ()), (2, 0, 3, MvPolynomial.X ())]
/-- Definitional unfolding of `N4_22_poly`. -/
theorem N4_22_poly_def :
    N4_22_poly = mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 1, 1), (0, 1, 2, 1),
      (0, 2, 3, 2 - MvPolynomial.X ()), (1, 0, 2, MvPolynomial.X ()),
      (1, 1, 3, MvPolynomial.X ()), (2, 0, 3, MvPolynomial.X ())] := by rfl
/-- Evaluating `polyFamily N4_22_poly` at `x` recovers `N4_22 (x ())`. -/
@[simp] theorem polyFamily_N4_22_poly (x : Unit → ℂ) :
    polyFamily N4_22_poly x = N4_22 (x ()) := by
  rw [N4_22_poly_def, polyFamily_mkAlgStruct, N4_22_def]; simp

end PolynomialFamilies

/-! ### 5. Variety Membership and Non-Novikov Proofs -/

section VarietyMembership

/-- `L4_01` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_01_mem_nilpotentLeftSymmVariety : L4_01 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_01_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_02` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_02_mem_nilpotentLeftSymmVariety : L4_02 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_02_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_03` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_03_mem_nilpotentLeftSymmVariety : L4_03 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_03_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_04` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_04_mem_nilpotentLeftSymmVariety : L4_04 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_04_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_05` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_05_mem_nilpotentLeftSymmVariety : L4_05 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_05_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_06` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_06_mem_nilpotentLeftSymmVariety : L4_06 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_06_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_07` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_07_mem_nilpotentLeftSymmVariety : L4_07 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_07_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_08` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_08_mem_nilpotentLeftSymmVariety : L4_08 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_08_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_09` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_09_mem_nilpotentLeftSymmVariety : L4_09 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_09_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]
  ring

/-- `L4_10` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_10_mem_nilpotentLeftSymmVariety : L4_10 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_10_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]
  ring

/-- `L4_11 lam` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_11_mem_nilpotentLeftSymmVariety (lam : ℂ) :
    L4_11 lam ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_11_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]

/-- `L4_12 lam` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_12_mem_nilpotentLeftSymmVariety (lam : ℂ) :
    L4_12 lam ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_12_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]

/-- `L4_13_param lam g` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_13_param_mem_nilpotentLeftSymmVariety (lam g : ℂ) :
    L4_13_param lam g ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_13_param_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]
  ring

/-- `L4_13 lam` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_13_mem_nilpotentLeftSymmVariety (lam : ℂ) :
    L4_13 lam ∈ nilpotentLeftSymmVariety ℂ 4 :=
  L4_13_param_mem_nilpotentLeftSymmVariety lam _

/-- `L4_14_param lam g` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_14_param_mem_nilpotentLeftSymmVariety (lam g : ℂ) :
    L4_14_param lam g ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_14_param_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]
  ring

/-- `L4_14 lam` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_14_mem_nilpotentLeftSymmVariety (lam : ℂ) :
    L4_14 lam ∈ nilpotentLeftSymmVariety ℂ 4 :=
  L4_14_param_mem_nilpotentLeftSymmVariety lam _

/-- `L4_14_g g` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_14_g_mem_nilpotentLeftSymmVariety (g : ℂ) :
    L4_14_g g ∈ nilpotentLeftSymmVariety ℂ 4 :=
  L4_14_param_mem_nilpotentLeftSymmVariety ((1 - g ^ 2) / 4) g

/-- `L4_15_param lam g` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_15_param_mem_nilpotentLeftSymmVariety (lam g : ℂ) :
    L4_15_param lam g ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_15_param_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]
  ring

/-- `L4_15 lam` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_15_mem_nilpotentLeftSymmVariety (lam : ℂ) :
    L4_15 lam ∈ nilpotentLeftSymmVariety ℂ 4 :=
  L4_15_param_mem_nilpotentLeftSymmVariety lam _

/-- `L4_16_param lam g` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_16_param_mem_nilpotentLeftSymmVariety (lam g : ℂ) :
    L4_16_param lam g ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_16_param_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]
  ring

/-- `L4_16 lam` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_16_mem_nilpotentLeftSymmVariety (lam : ℂ) :
    L4_16 lam ∈ nilpotentLeftSymmVariety ℂ 4 :=
  L4_16_param_mem_nilpotentLeftSymmVariety lam _

/-- `L4_16_g g` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_16_g_mem_nilpotentLeftSymmVariety (g : ℂ) :
    L4_16_g g ∈ nilpotentLeftSymmVariety ℂ 4 :=
  L4_16_param_mem_nilpotentLeftSymmVariety ((1 - g ^ 2) / 4) g

/-- `L4_17 alpha` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_17_mem_nilpotentLeftSymmVariety (alpha : ℂ) :
    L4_17 alpha ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_17_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]

/-- `L4_18` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_18_mem_nilpotentLeftSymmVariety : L4_18 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_18_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]
  ring

/-- `L4_19` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_19_mem_nilpotentLeftSymmVariety : L4_19 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_19_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_20` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_20_mem_nilpotentLeftSymmVariety : L4_20 ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_20_def]; exact isStrictUpper4_mkAlgStruct_bool _ (by decide)
  all_goals simp [assoc3]

/-- `L4_21 alpha` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_21_mem_nilpotentLeftSymmVariety (alpha : ℂ) :
    L4_21 alpha ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_21_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]

/-- `L4_22 alpha` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_22_mem_nilpotentLeftSymmVariety (alpha : ℂ) :
    L4_22 alpha ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_22_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]

/-- `L4_23 lam alpha` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_23_mem_nilpotentLeftSymmVariety (lam alpha : ℂ) :
    L4_23 lam alpha ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_23_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]
  ring

/-- `L4_24 lam` belongs to `nilpotentLeftSymmVariety ℂ 4`. -/
theorem L4_24_mem_nilpotentLeftSymmVariety (lam : ℂ) :
    L4_24 lam ∈ nilpotentLeftSymmVariety ℂ 4 := by
  refine mem_nilpotentLeftSymmVariety_of_isStrictUpper4 ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [L4_24_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  all_goals simp [assoc3]
  ring

/-- `L4_01` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₃)`). -/
theorem L4_01_not_mem_nilpotentNovikovVariety : L4_01 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 2 3 (by simp)

/-- `L4_02` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₃)`). -/
theorem L4_02_not_mem_nilpotentNovikovVariety : L4_02 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 2 3 (by simp)

/-- `L4_03` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₃)`). -/
theorem L4_03_not_mem_nilpotentNovikovVariety : L4_03 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 2 3 (by simp)

/-- `L4_04` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₃)`). -/
theorem L4_04_not_mem_nilpotentNovikovVariety : L4_04 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 2 3 (by simp)

/-- `L4_05` is non-Novikov (fails right-commutativity at `(e₂, e₂, e₁)`). -/
theorem L4_05_not_mem_nilpotentNovikovVariety : L4_05 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 1 1 0 3 (by simp)

/-- `L4_06` is non-Novikov (fails right-commutativity at `(e₂, e₂, e₁)`). -/
theorem L4_06_not_mem_nilpotentNovikovVariety : L4_06 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 1 1 0 3 (by simp)

/-- `L4_07` is non-Novikov (fails right-commutativity at `(e₂, e₂, e₁)`). -/
theorem L4_07_not_mem_nilpotentNovikovVariety : L4_07 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 1 1 0 3 (by simp)

/-- `L4_08` is non-Novikov (fails right-commutativity at `(e₂, e₂, e₁)`). -/
theorem L4_08_not_mem_nilpotentNovikovVariety : L4_08 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 1 1 0 3 (by simp)

/-- `L4_09` is non-Novikov (fails right-commutativity at `(e₁, e₂, e₁)`). -/
theorem L4_09_not_mem_nilpotentNovikovVariety : L4_09 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 1 0 3 (by simp)

/-- `L4_10` is non-Novikov (fails right-commutativity at `(e₁, e₂, e₁)`). -/
theorem L4_10_not_mem_nilpotentNovikovVariety : L4_10 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 1 0 3 (by simp)

/-- `L4_11 lam` is non-Novikov for `lam ≠ 0` (fails right-commutativity at `(e₂, e₂, e₁)`). -/
theorem L4_11_not_mem_nilpotentNovikovVariety {lam : ℂ} (h : lam ≠ 0) :
    L4_11 lam ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 1 1 0 3 (by simpa using h)

/-- `L4_12 lam` is non-Novikov for `lam ≠ 0` (fails right-commutativity at `(e₂, e₂, e₁)`). -/
theorem L4_12_not_mem_nilpotentNovikovVariety {lam : ℂ} (h : lam ≠ 0) :
    L4_12 lam ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 1 1 0 3 (by simpa using h)

/-- `L4_13_param lam g` is non-Novikov for `lam ≠ 0` (at `(e₁, e₁, e₂)`). -/
theorem L4_13_param_not_mem_nilpotentNovikovVariety {lam g : ℂ} (h : lam ≠ 0) :
    L4_13_param lam g ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 1 3 (by
    simp only [L4_13_param_apply]
    norm_num
    intro heq
    exact h (by simpa [mul_eq_zero] using heq))

/-- `L4_13 lam` is non-Novikov for `lam ≠ 0`. -/
theorem L4_13_not_mem_nilpotentNovikovVariety {lam : ℂ} (h : lam ≠ 0) :
    L4_13 lam ∉ nilpotentNovikovVariety ℂ 4 :=
  L4_13_param_not_mem_nilpotentNovikovVariety h

/-- `L4_14_param lam g` is non-Novikov for `lam ≠ 0` (at `(e₁, e₁, e₂)`). -/
theorem L4_14_param_not_mem_nilpotentNovikovVariety {lam g : ℂ} (h : lam ≠ 0) :
    L4_14_param lam g ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 1 3 (by
    simp only [L4_14_param_apply]
    norm_num
    intro heq
    exact h (by simpa [mul_eq_zero] using heq))

/-- `L4_14 lam` is non-Novikov for `lam ≠ 0`. -/
theorem L4_14_not_mem_nilpotentNovikovVariety {lam : ℂ} (h : lam ≠ 0) :
    L4_14 lam ∉ nilpotentNovikovVariety ℂ 4 :=
  L4_14_param_not_mem_nilpotentNovikovVariety h

/-- `L4_14_g g` is non-Novikov for `g ^ 2 ≠ 1`. -/
theorem L4_14_g_not_mem_nilpotentNovikovVariety {g : ℂ} (hg : g ^ 2 ≠ 1) :
    L4_14_g g ∉ nilpotentNovikovVariety ℂ 4 :=
  L4_14_param_not_mem_nilpotentNovikovVariety (div_ne_zero (sub_ne_zero.mpr hg.symm) (by norm_num))

/-- `L4_15_param lam g` is non-Novikov for `lam ≠ 0` (at `(e₁, e₁, e₂)`). -/
theorem L4_15_param_not_mem_nilpotentNovikovVariety {lam g : ℂ} (h : lam ≠ 0) :
    L4_15_param lam g ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 1 3 (by
    simp only [L4_15_param_apply]
    norm_num
    intro heq
    exact h (by simpa [mul_eq_zero] using heq))

/-- `L4_15 lam` is non-Novikov for `lam ≠ 0`. -/
theorem L4_15_not_mem_nilpotentNovikovVariety {lam : ℂ} (h : lam ≠ 0) :
    L4_15 lam ∉ nilpotentNovikovVariety ℂ 4 :=
  L4_15_param_not_mem_nilpotentNovikovVariety h

/-- `L4_16_param lam g` is non-Novikov for `lam ≠ 0` (at `(e₁, e₁, e₂)`). -/
theorem L4_16_param_not_mem_nilpotentNovikovVariety {lam g : ℂ} (h : lam ≠ 0) :
    L4_16_param lam g ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 1 3 (by
    simp only [L4_16_param_apply]
    norm_num
    intro heq
    exact h (by simpa [mul_eq_zero] using heq))

/-- `L4_16 lam` is non-Novikov for `lam ≠ 0`. -/
theorem L4_16_not_mem_nilpotentNovikovVariety {lam : ℂ} (h : lam ≠ 0) :
    L4_16 lam ∉ nilpotentNovikovVariety ℂ 4 :=
  L4_16_param_not_mem_nilpotentNovikovVariety h

/-- `L4_16_g g` is non-Novikov for `g ^ 2 ≠ 1`. -/
theorem L4_16_g_not_mem_nilpotentNovikovVariety {g : ℂ} (hg : g ^ 2 ≠ 1) :
    L4_16_g g ∉ nilpotentNovikovVariety ℂ 4 :=
  L4_16_param_not_mem_nilpotentNovikovVariety (div_ne_zero (sub_ne_zero.mpr hg.symm) (by norm_num))

/-- `L4_17 alpha` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₂)`). -/
theorem L4_17_not_mem_nilpotentNovikovVariety (alpha : ℂ) :
    L4_17 alpha ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 1 3 (by simp)

/-- `L4_18` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₂)`). -/
theorem L4_18_not_mem_nilpotentNovikovVariety : L4_18 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 1 3 (by simp)

/-- `L4_19` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₃)`). -/
theorem L4_19_not_mem_nilpotentNovikovVariety : L4_19 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 2 3 (by simp)

/-- `L4_20` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₃)`). -/
theorem L4_20_not_mem_nilpotentNovikovVariety : L4_20 ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 2 3 (by simp)

/-- `L4_21 alpha` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₃)`). -/
theorem L4_21_not_mem_nilpotentNovikovVariety (alpha : ℂ) :
    L4_21 alpha ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 2 3 (by simp)

/-- `L4_22 alpha` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₂)`). -/
theorem L4_22_not_mem_nilpotentNovikovVariety (alpha : ℂ) :
    L4_22 alpha ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 1 3 (by simp; norm_num)

/-- `L4_23 lam alpha` is non-Novikov (fails right-commutativity at `(e₁, e₁, e₂)`). -/
theorem L4_23_not_mem_nilpotentNovikovVariety (lam alpha : ℂ) :
    L4_23 lam alpha ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 1 3 (by
    simp only [L4_23_apply]
    norm_num
    intro heq
    have h2 : (2 : ℂ) = 0 := by linear_combination heq
    norm_num at h2)

/-- `L4_24 lam` is non-Novikov for `lam ∉ {0, 1}` (at `(e₁, e₁, e₂)`). -/
theorem L4_24_not_mem_nilpotentNovikovVariety {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    L4_24 lam ∉ nilpotentNovikovVariety ℂ 4 :=
  not_mem_nilpotentNovikovVariety_of_basis_ne 0 0 1 3 (by
    simp only [L4_24_apply]
    norm_num
    intro heq
    have hmul : 2 * lam * (lam - 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hmul with h2l | hl1
    · exact h0 ((mul_eq_zero.mp h2l).resolve_left (by norm_num))
    · exact h1 (sub_eq_zero.mp hl1))

/-- `N4_20 alpha` belongs to `nilpotentNovikovVariety ℂ 4`. -/
theorem N4_20_mem_nilpotentNovikovVariety (alpha : ℂ) :
    N4_20 alpha ∈ nilpotentNovikovVariety ℂ 4 := by
  have hsu : IsStrictUpper4 (N4_20 alpha) := by
    rw [N4_20_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  have hls : LinearMap.IsLeftSymmetric (N4_20 alpha).toBilinMap := by
    refine isLeftSymmetric_of_isStrictUpper4 hsu (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [assoc3]
  refine mem_nilpotentNovikovVariety_of_isStrictUpper4 hsu hls (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [rcomm3]

/-- `N4_22 lam` belongs to `nilpotentNovikovVariety ℂ 4`. -/
theorem N4_22_mem_nilpotentNovikovVariety (lam : ℂ) :
    N4_22 lam ∈ nilpotentNovikovVariety ℂ 4 := by
  have hsu : IsStrictUpper4 (N4_22 lam) := by
    rw [N4_22_def]
    exact isStrictUpper4_mkAlgStruct_bool _ (by simp only [List.map_cons, List.map_nil]; decide)
  have hls : LinearMap.IsLeftSymmetric (N4_22 lam).toBilinMap := by
    refine isLeftSymmetric_of_isStrictUpper4 hsu (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [assoc3]
    ring
  refine mem_nilpotentNovikovVariety_of_isStrictUpper4 hsu hls (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [rcomm3]

/-- The printed table formula `N4_22_printed lam` does not belong to
`nilpotentLeftSymmVariety ℂ 4` whenever `lam ≠ 0`. -/
theorem N4_22_printed_not_mem_nilpotentLeftSymmVariety {lam : ℂ} (h : lam ≠ 0) :
    N4_22_printed lam ∉ nilpotentLeftSymmVariety ℂ 4 := fun hc ↦
  not_isLeftSymmetric_N4_22_printed h (mem_nilpotentLeftSymmVariety_iff_lowerCentral.mp hc).1

end VarietyMembership

end

end Papers.arxiv_2106_00336
