module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aria Beaupré, Anthony Dickson, David Milan,
   Christin Sum, "On the inverse hull of a Markov shift", arXiv:2102.13612,
   https://arxiv.org/abs/2102.13612. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13612.Semilattice
public import Papers.arxiv_2102_13612.DomainSets

/-!
# The Isomorphism and Main Characterization of Inverse Hulls of Markov Shifts (§4.2)

This module formalizes the second part of §4.2 (*The isomorphism*, lines 485–534) of Beaupré,
Dickson, Milan, and Sum, *On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):

1. **Proposition 4.9 (``, lines 487–495)**:
   `hullWordTheta`, `hullThetaDomainProd`, `hullNormalFormTheta`, and
   `dom_unop_hullNormalFormTheta_eq_hullDomainSet` ($\mathrm{dom}(\varphi) = D_\alpha$ in
   $H(L^0)$, proved directly via Lemma 4.7 without assuming generation).
2. **Action representation $\Gamma_0$ and isomorphism $\Gamma : H \simeq* H(L^0)$ (lines 507–534)**:
   `mul_mem_hullDomainSet_star_of_mem_hullDomainSet`, `hullDomainSet_mul`,
   `hullDomainSet_of_mem_hullLanguage`, `hullActionPartialPerm`, and
   `hullToZeroInverseHullMulEquiv`.
3. **Theorem 4.10 (``, lines 499–534)**:
   `zeroInverseHullMulEquivOfMulEquiv`, `map_zero_of_mulEquiv`,
   `hullToMarkovInverseHullMulEquiv`, `markovSemigroupMulEquivOfEquiv`,
   `markovInverseHullMulEquivOfEquiv`, `isMarkovIdempotentSet_markovRangeIdempotents`,
   `hullAlphabet_markovRangeIdempotents_eq`, `hullLanguage_markovRangeIdempotents_eq`,
   `generatesWithZero_hullLanguage_markovRangeIdempotents`, and
   `nonempty_mulEquiv_markovInverseHull_iff`.
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

universe u

/-! ### 1. Action Representation $\Gamma_0$ and Proposition 4.9 (§4.2, lines 485–534) -/

section IsomorphismAndMainTheorem

variable {H : Type*} [InverseSemigroupWithZero H] {O : Set H}

theorem isZeroLeftCancel_hullLanguageSemigroup (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) : IsZeroLeftCancel (HullLanguageSemigroup O) :=
  (isZeroCancel_iff.mp (isZeroCancel_hullLanguageSemigroup hcomb hO)).1

theorem mul_mem_hullDomainSet_star_of_mem_hullDomainSet (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O))
    {α x : H} (hx : x ∈ hullDomainSet O α) :
    α * x ∈ hullDomainSet O (star α) ∧ star α * (α * x) = x := by
  refine ⟨?_, star_mul_mul_of_mem_hullDomainSet hx⟩
  have hα0 : α ≠ 0 := right_ne_zero_of_mem_hullDomainSet hx
  obtain ⟨w, as, v, hw, has, hA, hv, rfl⟩ :=
    exists_hullNormalForm_of_mem_closure hcomb hO (generatesWithZero_iff.mp hgen α hα0) hα0
  obtain ⟨hxL, y, hyL, hxy, hwy, hall⟩ :=
    (mem_hullDomainSet_hullNormalForm_iff hcomb hO hw has hA hv).mp hx
  rw [hullNormalForm_mul_of_mem_hullDomainSet hO hw has hA hv hxL hyL hxy hwy hall,
    star_hullNormalForm, mem_hullDomainSet_hullNormalForm_iff hcomb hO hv has hA hw]
  exact ⟨hwy, y, hyL, rfl, hxy ▸ hxL, hall⟩

private lemma hullNormalForm_none_mul_some_eq (hO : IsMarkovIdempotentSet O)
    {as₁ : List H} (has₁ : as₁ ≠ []) (hA₁ : ∀ a ∈ as₁, a ∈ hullAlphabet O)
    {u₂ : H} (hu₂ : u₂ ∈ hullLanguage O) (w₁ : Option H) (as₂ : List H) (v₂ : Option H)
    (hne : hullNormalForm w₁ as₁ none * hullNormalForm (some u₂) as₂ v₂ ≠ 0) :
    hullNormalForm w₁ as₁ none * hullNormalForm (some u₂) as₂ v₂ =
      hullNormalForm (some (optionMul w₁ u₂)) as₂ v₂ := by
  have hrew : hullNormalForm w₁ as₁ none * hullNormalForm (some u₂) as₂ v₂ =
      optionMul w₁ ((hullDomainProd as₁ * u₂) * hullNormalForm none as₂ v₂) := by
    rw [hullNormalForm_none_right_mul, hullNormalForm_some_left, mul_assoc]
  have hdom_ne : hullDomainProd as₁ * u₂ ≠ 0 :=
    fun h0 ↦ hne (by rw [hrew, h0, zero_mul, optionMul_zero])
  have habs : hullDomainProd as₁ * u₂ = u₂ :=
    (hullDomainProd_mul_word_iff hO has₁ hA₁ hu₂).2
      ((hullDomainProd_mul_word_iff hO has₁ hA₁ hu₂).1.mp hdom_ne)
  rw [hrew, habs, optionMul_mul, ← hullNormalForm_some_left]

private lemma hullNormalForm_some_mul_none_eq (hO : IsMarkovIdempotentSet O)
    {u₁ : H} (hu₁ : u₁ ∈ hullLanguage O) {as₂ : List H} (has₂ : as₂ ≠ [])
    (hA₂ : ∀ a ∈ as₂, a ∈ hullAlphabet O) (w₁ : Option H) (as₁ : List H) (v₂ : Option H)
    (hne : hullNormalForm w₁ as₁ (some u₁) * hullNormalForm none as₂ v₂ ≠ 0) :
    hullNormalForm w₁ as₁ (some u₁) * hullNormalForm none as₂ v₂ =
      hullNormalForm w₁ as₁ (some (optionMul v₂ u₁)) := by
  have hstar_ne : hullNormalForm v₂ as₂ none * hullNormalForm (some u₁) as₁ w₁ ≠ 0 := by
    rwa [← star_hullNormalForm w₁ as₁ (some u₁), ← star_hullNormalForm none as₂ v₂, ← star_mul,
      Ne, star_eq_zero_iff]
  have hEq := congrArg star (hullNormalForm_none_mul_some_eq hO has₂ hA₂ hu₁ v₂ as₁ w₁ hstar_ne)
  rwa [← star_hullNormalForm w₁ as₁ (some u₁), ← star_hullNormalForm none as₂ v₂, ← star_mul,
    star_star, star_hullNormalForm] at hEq

private lemma mul_star_self_ne_star_none_mul_self (hO : IsMarkovIdempotentSet O)
    {w₁ w₂ v₂ : Option H} {as₁ as₂ : List H}
    (hw₁ : ∀ u ∈ w₁, u ∈ hullLanguage O) (has₁ : as₁ ≠ []) (hA₁ : ∀ a ∈ as₁, a ∈ hullAlphabet O)
    (hw₂ : ∀ u ∈ w₂, u ∈ hullLanguage O) (has₂ : as₂ ≠ []) (hA₂ : ∀ a ∈ as₂, a ∈ hullAlphabet O)
    (hv₂ : ∀ u ∈ v₂, u ∈ hullLanguage O) {z : H} (hz : z ∈ hullLanguage O)
    (hxz : optionMul v₂ z ≠ 0) (hne : hullNormalForm w₁ as₁ none * hullNormalForm w₂ as₂ v₂ ≠ 0) :
    optionMul v₂ z * star (optionMul v₂ z) ≠
      star (hullNormalForm w₁ as₁ none * hullNormalForm w₂ as₂ v₂) *
        (hullNormalForm w₁ as₁ none * hullNormalForm w₂ as₂ v₂) := by
  cases w₂ with
  | none =>
    rw [hullNormalForm_none_mul_none w₁ has₁ has₂ v₂]
    exact mul_star_self_ne_star_hullNormalForm_mul_self hO hw₁
      (List.append_ne_nil_of_left_ne_nil has₁ as₂)
      (fun a ha ↦ (List.mem_append.mp ha).elim (hA₁ a) (hA₂ a)) hv₂ hz (Or.inl hxz)
  | some u₂ =>
    have hu₂ : u₂ ∈ hullLanguage O := hw₂ u₂ rfl
    have hEq := hullNormalForm_none_mul_some_eq hO has₁ hA₁ hu₂ w₁ as₂ v₂ hne; rw [hEq]
    have hw₁u₂_ne : optionMul w₁ u₂ ≠ 0 := by
      rw [hEq, hullNormalForm_some_left] at hne; exact left_ne_zero_of_mul hne
    have hw' : ∀ u ∈ (some (optionMul w₁ u₂) : Option H), u ∈ hullLanguage O := by
      intro u hu; simp only [Option.mem_def, Option.some.injEq] at hu
      exact hu ▸ (optionMul_mem_hullLanguage_iff hw₁ hu₂).mpr hw₁u₂_ne
    exact mul_star_self_ne_star_hullNormalForm_mul_self hO hw' has₂ hA₂ hv₂ hz (Or.inl hxz)

private lemma mul_star_self_ne_star_some_mul_none_self (hO : IsMarkovIdempotentSet O)
    {w₁ v₂ : Option H} {as₁ as₂ : List H} {u₁ y : H}
    (hw₁ : ∀ u ∈ w₁, u ∈ hullLanguage O) (has₁ : as₁ ≠ []) (hA₁ : ∀ a ∈ as₁, a ∈ hullAlphabet O)
    (hu₁ : u₁ ∈ hullLanguage O) (has₂ : as₂ ≠ []) (hA₂ : ∀ a ∈ as₂, a ∈ hullAlphabet O)
    (hv₂ : ∀ u ∈ v₂, u ∈ hullLanguage O) (hy : y ∈ hullLanguage O) (hxy : optionMul v₂ (u₁ * y) ≠ 0)
    (hne : hullNormalForm w₁ as₁ (some u₁) * hullNormalForm none as₂ v₂ ≠ 0) :
    optionMul v₂ (u₁ * y) * star (optionMul v₂ (u₁ * y)) ≠
      star (hullNormalForm w₁ as₁ (some u₁) * hullNormalForm none as₂ v₂) *
        (hullNormalForm w₁ as₁ (some u₁) * hullNormalForm none as₂ v₂) := by
  rw [hullNormalForm_some_mul_none_eq hO hu₁ has₂ hA₂ w₁ as₁ v₂ hne]
  rw [optionMul_mul] at hxy ⊢
  have hv' : ∀ u ∈ (some (optionMul v₂ u₁) : Option H), u ∈ hullLanguage O := by
    intro u hu; simp only [Option.mem_def, Option.some.injEq] at hu
    exact hu ▸ (optionMul_mem_hullLanguage_iff hv₂ hu₁).mpr (left_ne_zero_of_mul hxy)
  have hxy' : optionMul (some (optionMul v₂ u₁)) y ≠ 0 := by
    rw [optionMul_some]; exact hxy
  simpa only [optionMul_some] using
    mul_star_self_ne_star_hullNormalForm_mul_self (v := some (optionMul v₂ u₁))
      hO hw₁ has₁ hA₁ hv' hy (Or.inl hxy')

theorem hullDomainSet_mul (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) (α β : H) :
    hullDomainSet O (α * β) = {x ∈ hullDomainSet O β | β * x ∈ hullDomainSet O α} := by
  ext x; simp only [Set.mem_sep_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨hxβ, hβxα⟩ ↦ ?_⟩
  · have hle_β : NaturalLE (star (α * β) * (α * β)) (star β * β) := by
      rw [star_mul,
        show star β * star α * (α * β) = star β * (star α * α) * β by simp only [mul_assoc]]
      exact naturalLE_conj_star_left β (star_mul_self_mem_idempotents α)
    have hxβ : x ∈ hullDomainSet O β :=
      mem_hullDomainSet_iff.mpr ⟨(mem_hullDomainSet_iff.mp hx).1,
        (mem_hullDomainSet_iff.mp hx).2.trans_le hle_β⟩
    obtain ⟨hβx_star, hstar_βx⟩ :=
      mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hxβ
    have hαβ_x := star_mul_self_mul_of_mem_hullDomainSet hx
    have hβ_βx : (β * star β) * (β * x) = β * x := by
      simpa only [star_star] using star_mul_self_mul_of_mem_hullDomainSet hβx_star
    have hα_βx : (star α * α) * (β * x) = β * x := by
      calc (star α * α) * (β * x) = (β * star β) * ((star α * α) * (β * x)) := by
            nth_rw 1 [← hβ_βx]; rw [← mul_assoc (star α * α),
              InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents α)
                (mul_star_self_mem_idempotents β), mul_assoc]
        _ = β * x := by simpa only [star_mul, mul_assoc] using congrArg (β * ·) hαβ_x
    refine ⟨hxβ, mem_hullDomainSet_iff.mpr
      ⟨(mem_hullDomainSet_iff.mp hβx_star).1, naturalLT_iff.mpr ⟨?_, fun hEq ↦ ?_⟩⟩⟩
    · rw [naturalLE_idempotent_iff_eq_mul (mul_star_self_mem_idempotents (β * x)),
        ← mul_assoc, hα_βx]
    · apply (mem_hullDomainSet_iff.mp hx).2.ne
      rw [← hstar_βx, show (star β * (β * x)) * star (star β * (β * x)) =
        star β * ((β * x) * star (β * x)) * β by simp [star_mul, mul_assoc], hEq]
      simp only [star_mul, mul_assoc]
  · have hstar_βx : star β * (β * x) = x := star_mul_mul_of_mem_hullDomainSet hxβ
    have hα_βx : (star α * α) * (β * x) = β * x := star_mul_self_mul_of_mem_hullDomainSet hβxα
    have hαβ_x : (star (α * β) * (α * β)) * x = x := by
      rw [show (star (α * β) * (α * β)) * x = star β * ((star α * α) * (β * x)) by
        simp [star_mul, mul_assoc], hα_βx, hstar_βx]
    refine mem_hullDomainSet_iff.mpr
      ⟨(mem_hullDomainSet_iff.mp hxβ).1, naturalLT_iff.mpr ⟨?_, ?_⟩⟩
    · rw [naturalLE_idempotent_iff_eq_mul (mul_star_self_mem_idempotents x), ← mul_assoc, hαβ_x]
    · have hαβx_ne : (α * β) * x ≠ 0 := by
        rw [mul_assoc]; exact mul_ne_zero_of_mem_hullDomainSet hβxα
      have hαβ_ne : α * β ≠ 0 := left_ne_zero_of_mul hαβx_ne
      have hα_ne : α ≠ 0 := left_ne_zero_of_mul hαβ_ne
      have hβ_ne : β ≠ 0 := right_ne_zero_of_mul hαβ_ne
      obtain ⟨w₁, as₁, v₁, hw₁, has₁, hA₁, hv₁, rfl⟩ :=
        exists_hullNormalForm_of_mem_closure hcomb hO (generatesWithZero_iff.mp hgen α hα_ne) hα_ne
      obtain ⟨w₂, as₂, v₂, hw₂, has₂, hA₂, hv₂, rfl⟩ :=
        exists_hullNormalForm_of_mem_closure hcomb hO (generatesWithZero_iff.mp hgen β hβ_ne) hβ_ne
      obtain ⟨hxL, z, hzL, hxz, hw₂z, hall₂⟩ :=
        (mem_hullDomainSet_hullNormalForm_iff hcomb hO hw₂ has₂ hA₂ hv₂).mp hxβ
      have hβx_eq : hullNormalForm w₂ as₂ v₂ * x = optionMul w₂ z :=
        hullNormalForm_mul_of_mem_hullDomainSet hO hw₂ has₂ hA₂ hv₂ hxL hzL hxz hw₂z hall₂
      obtain ⟨_, y, hyL, hβxy, _, _⟩ :=
        (mem_hullDomainSet_hullNormalForm_iff hcomb hO hw₁ has₁ hA₁ hv₁).mp hβxα
      subst hxz; have hxz_ne : optionMul v₂ z ≠ 0 := ne_zero_of_mem_hullLanguage hxL
      cases v₁ with
      | none =>
        exact mul_star_self_ne_star_none_mul_self hO hw₁ has₁ hA₁ hw₂ has₂ hA₂ hv₂ hzL
          hxz_ne hαβ_ne
      | some u₁ =>
        have hu₁ : u₁ ∈ hullLanguage O := hv₁ u₁ rfl
        rw [hβx_eq, optionMul_some] at hβxy
        cases w₂ with
        | none =>
          rw [optionMul_none] at hβxy; subst hβxy
          exact mul_star_self_ne_star_some_mul_none_self hO hw₁ has₁ hA₁ hu₁ has₂ hA₂ hv₂ hyL
            hxz_ne hαβ_ne
        | some u₂ =>
          have hu₂ : u₂ ∈ hullLanguage O := hw₂ u₂ rfl
          rw [optionMul_some] at hβxy hw₂z
          have hmid : hullNormalForm w₁ as₁ (some u₁) * hullNormalForm (some u₂) as₂ v₂ =
              hullNormalForm w₁ as₁ none * (star u₁ * u₂) * hullNormalForm none as₂ v₂ := by
            rw [hullNormalForm_some_right, hullNormalForm_some_left]; simp only [mul_assoc]
          obtain ⟨a, ha, hua⟩ := exists_last_letter_of_mem_hullLanguage hu₁
          rcases star_word_mul_word hcomb hO hu₁ hu₂ ha hua with
            ⟨u, huL, _, hstar⟩ | ⟨u, huL, hu₁_eq, hstar⟩ | ⟨_, hstar⟩ | ⟨_, _, _, hstar⟩
          · have hEq : hullNormalForm w₁ as₁ (some u₁) * hullNormalForm (some u₂) as₂ v₂ =
                hullNormalForm w₁ as₁ none * hullNormalForm (some u) as₂ v₂ := by
              rw [hmid, hstar, mul_assoc, ← hullNormalForm_some_left]
            rw [hEq] at hαβ_ne ⊢
            have hu' : ∀ s ∈ (some u : Option H), s ∈ hullLanguage O := by
              intro s hs; simp only [Option.mem_def, Option.some.injEq] at hs; exact hs ▸ huL
            exact mul_star_self_ne_star_none_mul_self hO hw₁ has₁ hA₁ hu' has₂ hA₂ hv₂ hzL
              hxz_ne hαβ_ne
          · have hEq : hullNormalForm w₁ as₁ (some u₁) * hullNormalForm (some u₂) as₂ v₂ =
                hullNormalForm w₁ as₁ (some u) * hullNormalForm none as₂ v₂ := by
              rw [hmid, hstar, ← hullNormalForm_some_right]
            have huyL : u * y ∈ hullLanguage O :=
              mul_mem_hullLanguage huL hyL (right_ne_zero_of_mul
                (by rw [← mul_assoc, ← hu₁_eq, ← hβxy]; exact ne_zero_of_mem_hullLanguage hw₂z))
            have hzy : z = u * y := by
              rw [← star_word_mul_word_of_mul_right hO hu₂ hw₂z hzL rfl,
                ← star_word_mul_word_of_mul_right hO hu₂ hw₂z huyL
                  (by rw [hβxy, hu₁_eq, mul_assoc])]
            subst hzy; rw [hEq] at hαβ_ne ⊢
            exact mul_star_self_ne_star_some_mul_none_self hO hw₁ has₁ hA₁ huL has₂ hA₂ hv₂ hyL
              hxz_ne hαβ_ne
          · have hEq : hullNormalForm w₁ as₁ (some u₁) * hullNormalForm (some u₂) as₂ v₂ =
                hullNormalForm w₁ (as₁ ++ [a]) none * hullNormalForm none as₂ v₂ := by
              rw [hmid, hstar, ← hullDomainProd_singleton, ← hullNormalForm_none_none [a],
                hullNormalForm_none_mul_none w₁ has₁ (List.cons_ne_nil a []) none]
            rw [hEq] at hαβ_ne ⊢
            have hA₁a : ∀ b ∈ as₁ ++ [a], b ∈ hullAlphabet O := by
              intro b hb; rcases List.mem_append.mp hb with h | h; · exact hA₁ b h
              simp only [List.mem_singleton] at h; exact h ▸ ha
            exact mul_star_self_ne_star_none_mul_self hO hw₁
              (List.append_ne_nil_of_left_ne_nil has₁ [a]) hA₁a (by simp) has₂ hA₂ hv₂ hzL
              hxz_ne hαβ_ne
          · rw [hmid, hstar, mul_zero, zero_mul] at hαβ_ne; exact (hαβ_ne rfl).elim

theorem hullDomainSet_of_mem_hullLanguage (hO : IsMarkovIdempotentSet O)
    {u : H} (hu : u ∈ hullLanguage O) : hullDomainSet O u = {x ∈ hullLanguage O | u * x ≠ 0} := by
  ext x; rw [mem_hullDomainSet_iff, Set.mem_sep_iff]
  refine ⟨fun ⟨hxL, hlt⟩ ↦
      ⟨hxL, mul_ne_zero_of_mem_hullDomainSet (mem_hullDomainSet_iff.mpr ⟨hxL, hlt⟩)⟩,
    fun ⟨hxL, hux_ne⟩ ↦ ⟨hxL, ?_⟩⟩
  have huxL : u * x ∈ hullLanguage O := mul_mem_hullLanguage hu hxL hux_ne
  have hstar_ux : (star u * u) * x = x := by
    rw [mul_assoc]; exact star_word_mul_word_of_mul_right hO hu huxL hxL rfl
  refine naturalLT_iff.mpr ⟨?_, fun hEq ↦ ?_⟩
  · rw [naturalLE_idempotent_iff_eq_mul (mul_star_self_mem_idempotents x), ← mul_assoc, hstar_ux]
  · exact mul_star_self_notMem_idempotentUpset_sdiff_of_mem_hullLanguage hO hxL
      (hEq ▸ star_mul_self_mem_idempotentUpset_sdiff_of_mem_hullLanguage hO hu)

/-- The partial bijection $\Gamma_0(\alpha) \in I(L^0 \setminus \{0\})$ acting on
`NonzeroElem (HullLanguageSemigroup O)` with domain $D_\alpha$ by $x \mapsto \alpha x$. -/
noncomputable def hullActionPartialPerm (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) (α : H) :
    (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ := by
  classical exact MulOpposite.op ⟨{
    toFun := fun x ↦ if hx : x.1.1 ∈ hullDomainSet O α then
      some (mkNonzeroHullLanguage
        (mem_hullDomainSet_iff.mp
          (mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hx).1).1) else none
    invFun := fun y ↦ if hy : y.1.1 ∈ hullDomainSet O (star α) then
      some (mkNonzeroHullLanguage
        (mem_hullDomainSet_iff.mp
          (mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hy).1).1) else none
    inv := fun x y ↦ ⟨fun hinv ↦ by
      split_ifs at hinv with hy; rcases hinv with ⟨⟩
      obtain ⟨h1, h2⟩ := mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hy
      rw [star_star] at h1 h2
      have hx : (mkNonzeroHullLanguage (mem_hullDomainSet_iff.mp h1).1).1.1 ∈
          hullDomainSet O α := by
        rw [coe_mkNonzeroHullLanguage]; exact h1
      simp only [dite_eq_left_of_eq_true (eq_true hx), Option.some.injEq]
      exact Subtype.ext (Subtype.ext (by simp only [coe_mkNonzeroHullLanguage, h2])), fun hto ↦ by
      split_ifs at hto with hx; rcases hto with ⟨⟩
      obtain ⟨h1, h2⟩ := mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hx
      have hy : (mkNonzeroHullLanguage (mem_hullDomainSet_iff.mp h1).1).1.1 ∈
          hullDomainSet O (star α) := by
        rw [coe_mkNonzeroHullLanguage]; exact h1
      simp only [dite_eq_left_of_eq_true (eq_true hy), Option.some.injEq]
      exact Subtype.ext (Subtype.ext (by simp only [coe_mkNonzeroHullLanguage, h2]))⟩ }⟩

theorem mem_toPEquiv_unop_hullActionPartialPerm_iff (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O))
    {α : H} {x y : NonzeroElem (HullLanguageSemigroup O)} :
    y ∈ (hullActionPartialPerm hcomb hO hgen α).unop.toPEquiv x ↔
      x.1.1 ∈ hullDomainSet O α ∧ y.1.1 = α * x.1.1 := by
  classical change (if hx : x.1.1 ∈ hullDomainSet O α then
      some (mkNonzeroHullLanguage
        (mem_hullDomainSet_iff.mp
          (mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hx).1).1)
    else none) = some y ↔ _
  by_cases hx : x.1.1 ∈ hullDomainSet O α
  · rw [dite_eq_left_of_eq_true (eq_true hx), Option.some.injEq, Subtype.ext_iff, Subtype.ext_iff,
      coe_mkNonzeroHullLanguage]
    exact ⟨fun h ↦ ⟨hx, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
  · rw [dite_eq_right_of_eq_false (eq_false hx)]
    exact ⟨by rintro ⟨⟩, fun ⟨h, _⟩ ↦ (hx h).elim⟩

@[simp] theorem dom_unop_hullActionPartialPerm (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) (α : H) :
    (hullActionPartialPerm hcomb hO hgen α).unop.dom =
      {x : NonzeroElem (HullLanguageSemigroup O) | x.1.1 ∈ hullDomainSet O α} := by
  ext x; rw [PartialPerm.mem_dom_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hy⟩ ↦ ((mem_toPEquiv_unop_hullActionPartialPerm_iff hcomb hO hgen).mp hy).1,
    fun hx ↦ ⟨mkNonzeroHullLanguage
      (mem_hullDomainSet_iff.mp
        (mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hx).1).1,
      (mem_toPEquiv_unop_hullActionPartialPerm_iff hcomb hO hgen).mpr
        ⟨hx, coe_mkNonzeroHullLanguage _⟩⟩⟩

@[simp] theorem hullActionPartialPerm_zero (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) :
    hullActionPartialPerm hcomb hO hgen 0 = 0 := by
  rw [eq_zero_iff_dom_unop_eq_empty, dom_unop_hullActionPartialPerm, hullDomainSet_zero]; rfl

@[simp] theorem hullActionPartialPerm_star (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) (α : H) :
    hullActionPartialPerm hcomb hO hgen (star α) =
      star (hullActionPartialPerm hcomb hO hgen α) := by
  refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun x y ↦ ?_)
  have hsymm : y ∈ (star (hullActionPartialPerm hcomb hO hgen α)).unop.toPEquiv x ↔
      x ∈ (hullActionPartialPerm hcomb hO hgen α).unop.toPEquiv y := by
    change y ∈ (hullActionPartialPerm hcomb hO hgen α).unop.toPEquiv.symm x ↔ _
    simp only [Option.mem_def, PEquiv.eq_some_iff]
  rw [hsymm, mem_toPEquiv_unop_hullActionPartialPerm_iff,
    mem_toPEquiv_unop_hullActionPartialPerm_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hy, hx⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hx
    rw [star_star] at h1 h2; exact ⟨hy ▸ h1, by rw [hy, h2]⟩
  · obtain ⟨h1, h2⟩ := mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hy
    exact ⟨hx ▸ h1, by rw [hx, h2]⟩

theorem hullActionPartialPerm_mul (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) (α β : H) :
    hullActionPartialPerm hcomb hO hgen (α * β) =
      hullActionPartialPerm hcomb hO hgen α * hullActionPartialPerm hcomb hO hgen β := by
  refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun x y ↦ ?_)
  rw [PartialPerm.mem_unop_mul_iff, mem_toPEquiv_unop_hullActionPartialPerm_iff,
    hullDomainSet_mul hcomb hO hgen α β, Set.mem_sep_iff]
  refine ⟨fun ⟨⟨hxβ, hβxα⟩, hy⟩ ↦
      ⟨mkNonzeroHullLanguage (mem_hullDomainSet_iff.mp hβxα).1, ?_, ?_⟩,
    fun ⟨z, hzx, hyz⟩ ↦ ?_⟩
  · rw [mem_toPEquiv_unop_hullActionPartialPerm_iff]
    exact ⟨hxβ, coe_mkNonzeroHullLanguage _⟩
  · rw [mem_toPEquiv_unop_hullActionPartialPerm_iff, coe_mkNonzeroHullLanguage]
    exact ⟨hβxα, by rw [hy, mul_assoc]⟩
  · rw [mem_toPEquiv_unop_hullActionPartialPerm_iff] at hzx hyz
    rcases hzx with ⟨hxβ, hzx_eq⟩; rcases hyz with ⟨hzα, hyz_eq⟩
    rw [hzx_eq] at hzα hyz_eq; exact ⟨⟨hxβ, hzα⟩, by rw [hyz_eq, ← mul_assoc]⟩

theorem hullActionPartialPerm_of_mem_hullLanguage (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O))
    {u : H} (hu : u ∈ hullLanguage O) :
    hullActionPartialPerm hcomb hO hgen u =
      hullTheta (isZeroLeftCancel_hullLanguageSemigroup hcomb hO) ⟨u, Or.inr hu⟩ := by
  refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun x y ↦ ?_)
  rw [mem_toPEquiv_unop_hullActionPartialPerm_iff, mem_toPEquiv_unop_hullTheta_iff,
    Subtype.ext_iff, coe_mul_hullLanguageSemigroup, hullDomainSet_of_mem_hullLanguage hO hu,
    Set.mem_sep_iff]
  have hxL : x.1.1 ∈ hullLanguage O := val_mem_hullLanguage_of_nonzeroElem x
  have hy_ne : y.1.1 ≠ 0 := ne_zero_of_mem_hullLanguage (val_mem_hullLanguage_of_nonzeroElem y)
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨hxL, h ▸ hy_ne⟩, h⟩⟩

/-- Total map $H \to L \cup \{0\}$ (`HullLanguageSemigroup O`). -/
noncomputable def hullToLanguageSemigroup (O : Set H) (x : H) : HullLanguageSemigroup O := by
  classical exact if hx : x ∈ hullLanguage O then ⟨x, Or.inr hx⟩ else 0

@[simp] theorem hullToLanguageSemigroup_of_mem {x : H} (hx : x ∈ hullLanguage O) :
    hullToLanguageSemigroup O x = ⟨x, Or.inr hx⟩ := by
  classical exact dite_eq_left_of_eq_true (eq_true hx)

/-- Generator $\theta_x \in H(L^0)$ associated with $x \in H$. -/
noncomputable def hullWordTheta (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O)
    (x : H) : ZeroInverseHull (isZeroLeftCancel_hullLanguageSemigroup hcomb hO) :=
  theta (isZeroLeftCancel_hullLanguageSemigroup hcomb hO) (hullToLanguageSemigroup O x)

theorem coe_hullWordTheta_of_mem (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O)
    (hgen : GeneratesWithZero (hullLanguage O)) {u : H} (hu : u ∈ hullLanguage O) :
    (hullWordTheta hcomb hO u : (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ) =
      hullActionPartialPerm hcomb hO hgen u := by
  rw [hullWordTheta, coe_theta, hullToLanguageSemigroup_of_mem hu,
    hullActionPartialPerm_of_mem_hullLanguage hcomb hO hgen hu]

/-- Product $\theta_{a_1}^{-1} \theta_{a_1} \cdots \theta_{a_n}^{-1} \theta_{a_n} \in H(L^0)$. -/
noncomputable def hullThetaDomainProd (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O) :
    List H → ZeroInverseHull (isZeroLeftCancel_hullLanguageSemigroup hcomb hO)
  | [] => 0
  | [a] => star (hullWordTheta hcomb hO a) * hullWordTheta hcomb hO a
  | a :: b :: t => (star (hullWordTheta hcomb hO a) * hullWordTheta hcomb hO a) *
      hullThetaDomainProd hcomb hO (b :: t)

/-- The normal-form product $\varphi = \theta_w \theta_{a_1}^{-1} \theta_{a_1} \cdots
\theta_{a_n}^{-1} \theta_{a_n} \theta_v^{-1} \in H(L^0)$ of Proposition 4.9 (line 489). -/
noncomputable def hullNormalFormTheta (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O)
    (w : Option H) (as : List H) (v : Option H) :
    ZeroInverseHull (isZeroLeftCancel_hullLanguageSemigroup hcomb hO) :=
  match w, v with
  | none, none => hullThetaDomainProd hcomb hO as
  | some w, none => hullWordTheta hcomb hO w * hullThetaDomainProd hcomb hO as
  | none, some v => hullThetaDomainProd hcomb hO as * star (hullWordTheta hcomb hO v)
  | some w, some v =>
    hullWordTheta hcomb hO w * hullThetaDomainProd hcomb hO as * star (hullWordTheta hcomb hO v)

private lemma mem_toPEquiv_unop_hullWordTheta_iff (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) {u : H} (hu : u ∈ hullLanguage O)
    {x y : NonzeroElem (HullLanguageSemigroup O)} :
    y ∈ (hullWordTheta hcomb hO u :
      (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ).unop.toPEquiv x ↔
      y.1.1 = u * x.1.1 := by
  rw [hullWordTheta, coe_theta, hullToLanguageSemigroup_of_mem hu,
    mem_toPEquiv_unop_hullTheta_iff, Subtype.ext_iff, coe_mul_hullLanguageSemigroup]

private lemma dom_unop_hullWordTheta_of_mem (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) {u : H} (hu : u ∈ hullLanguage O) :
    (hullWordTheta hcomb hO u :
      (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ).unop.dom =
      {x : NonzeroElem (HullLanguageSemigroup O) | u * x.1.1 ∈ hullLanguage O} := by
  ext x
  rw [PartialPerm.mem_dom_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hux ↦ ⟨mkNonzeroHullLanguage hux, ?_⟩⟩
  · rw [mem_toPEquiv_unop_hullWordTheta_iff hcomb hO hu] at hy
    exact hy ▸ val_mem_hullLanguage_of_nonzeroElem y
  · rw [mem_toPEquiv_unop_hullWordTheta_iff hcomb hO hu, coe_mkNonzeroHullLanguage]

private lemma coe_hullThetaDomainProd_eq_leftPartialId (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) {as : List H} (has : as ≠ [])
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) :
    (hullThetaDomainProd hcomb hO as :
      (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ) =
      leftPartialId {y : NonzeroElem (HullLanguageSemigroup O) |
        ∀ a ∈ as, a * y.1.1 ∈ hullLanguage O} := by
  induction as with
  | nil => exact (has rfl).elim
  | cons a t ih =>
    have haL : a ∈ hullLanguage O := hullAlphabet_subset_hullLanguage hO (hA a List.mem_cons_self)
    rcases t with _ | ⟨b, t'⟩
    · simp only [hullThetaDomainProd, InverseSubsemigroup.coe_mul, InverseSubsemigroup.coe_star,
        star_mul_self_eq_leftPartialId_dom, dom_unop_hullWordTheta_of_mem hcomb hO haL,
        List.mem_singleton, forall_eq]
    · have hbt : b :: t' ≠ [] := List.cons_ne_nil b t'
      simp only [hullThetaDomainProd, InverseSubsemigroup.coe_mul, InverseSubsemigroup.coe_star,
        star_mul_self_eq_leftPartialId_dom, dom_unop_hullWordTheta_of_mem hcomb hO haL,
        ih hbt (fun c hc ↦ hA c (List.mem_cons_of_mem a hc)), leftPartialId_mul_leftPartialId,
        leftPartialId_inj]
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]

private lemma dom_unop_hullNormalFormTheta_none_of_ne_nil (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) {w : Option H} (hw : ∀ u ∈ w, u ∈ hullLanguage O)
    {as : List H} (has : as ≠ []) (hA : ∀ a ∈ as, a ∈ hullAlphabet O) :
    (hullNormalFormTheta hcomb hO w as none :
      (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ).unop.dom =
      {y : NonzeroElem (HullLanguageSemigroup O) |
        optionMul w y.1.1 ∈ hullLanguage O ∧ ∀ a ∈ as, a * y.1.1 ∈ hullLanguage O} := by
  cases w with
  | none =>
    rw [hullNormalFormTheta, coe_hullThetaDomainProd_eq_leftPartialId hcomb hO has hA,
      dom_unop_leftPartialId]
    ext y; simp only [Set.mem_ofPred_eq, optionMul_none]
    exact ⟨fun h ↦ ⟨val_mem_hullLanguage_of_nonzeroElem y, h⟩, fun h ↦ h.2⟩
  | some u =>
    have hu : u ∈ hullLanguage O := hw u rfl
    rw [hullNormalFormTheta, InverseSubsemigroup.coe_mul,
      coe_hullThetaDomainProd_eq_leftPartialId hcomb hO has hA, dom_unop_mul]
    ext y; simp only [Set.mem_ofPred_eq, unop_leftPartialId,
      PartialPerm.mem_toPEquiv_partialId_iff, dom_unop_hullWordTheta_of_mem hcomb hO hu,
      optionMul_some]
    refine ⟨fun ⟨z, ⟨hy_all, hyz⟩, hz_u⟩ ↦ ⟨hyz ▸ hz_u, hy_all⟩,
      fun ⟨hu_y, hy_all⟩ ↦ ⟨y, ⟨hy_all, rfl⟩, hu_y⟩⟩

/-- **Proposition 4.9** (``, lines 487–495): $\mathrm{dom}(\varphi) = D_\alpha$
in $H(L^0)$. -/
theorem dom_unop_hullNormalFormTheta_eq_hullDomainSet (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O)
    {w v : Option H} {as : List H} (hw : ∀ u ∈ w, u ∈ hullLanguage O)
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) (hv : ∀ u ∈ v, u ∈ hullLanguage O) :
    (hullNormalFormTheta hcomb hO w as v :
      (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ).unop.dom =
      {x : NonzeroElem (HullLanguageSemigroup O) |
        x.1.1 ∈ hullDomainSet O (hullNormalForm w as v)} := by
  by_cases has : as = []
  · subst has
    have hzero0 : hullThetaDomainProd hcomb hO [] = 0 := by
      rw [← Subtype.coe_inj, coe_zero_zeroInverseHull, eq_zero_iff_dom_unop_eq_empty]
      simp [hullThetaDomainProd]
    have hzero_nf : hullNormalFormTheta hcomb hO w [] v = 0 := by
      cases w <;> cases v <;>
        simp [hullNormalFormTheta, hzero0]
    rw [hzero_nf, coe_zero_zeroInverseHull, MulOpposite.unop_zero, dom_zero_partialPerm]; ext x
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
    intro hx
    have hne : hullNormalForm w [] v ≠ 0 := right_ne_zero_of_mem_hullDomainSet hx
    cases w <;> cases v <;> simp [hullNormalForm_none_none, hullNormalForm_some_none,
      hullNormalForm_none_some, hullNormalForm_some_some, hullDomainProd_nil] at hne
  · cases v with
    | none =>
      rw [dom_unop_hullNormalFormTheta_none_of_ne_nil hcomb hO hw has hA]
      ext x; simp only [Set.mem_ofPred_eq,
        mem_hullDomainSet_hullNormalForm_none_iff hO hw has hA]
      exact ⟨fun h ↦ ⟨val_mem_hullLanguage_of_nonzeroElem x, h⟩, fun h ↦ h.2⟩
    | some u =>
      have hu : u ∈ hullLanguage O := hv u rfl
      have hdecomp : hullNormalFormTheta hcomb hO w as (some u) =
          hullNormalFormTheta hcomb hO w as none * star (hullWordTheta hcomb hO u) := by
        cases w <;> rfl
      rw [hdecomp, InverseSubsemigroup.coe_mul, InverseSubsemigroup.coe_star, dom_unop_mul,
        dom_unop_hullNormalFormTheta_none_of_ne_nil hcomb hO hw has hA]
      ext x
      have hsymm : ∀ y : NonzeroElem (HullLanguageSemigroup O),
          y ∈ (star (hullWordTheta hcomb hO u :
            (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ)).unop.toPEquiv x ↔
            x ∈ (hullWordTheta hcomb hO u :
              (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ).unop.toPEquiv y := by
        intro y
        change y ∈ (hullWordTheta hcomb hO u :
          (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ).unop.toPEquiv.symm x ↔ _
        simp only [Option.mem_def, PEquiv.eq_some_iff]
      simp only [Set.mem_ofPred_eq, hsymm, mem_toPEquiv_unop_hullWordTheta_iff hcomb hO hu,
        mem_hullDomainSet_hullNormalForm_iff hcomb hO hw has hA hv, optionMul_some]
      refine ⟨fun ⟨y, hxy, hwy, hall⟩ ↦
          ⟨val_mem_hullLanguage_of_nonzeroElem x, y.1.1,
            val_mem_hullLanguage_of_nonzeroElem y, hxy, hwy, hall⟩,
        fun ⟨_, y₀, hy₀, hxy, hwy, hall⟩ ↦
          ⟨mkNonzeroHullLanguage hy₀,
            by simpa only [coe_mkNonzeroHullLanguage] using ⟨hxy, hwy, hall⟩⟩⟩

theorem coe_hullThetaDomainProd (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O))
    {as : List H} (hA : ∀ a ∈ as, a ∈ hullAlphabet O) :
    (hullThetaDomainProd hcomb hO as :
      (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ) =
      hullActionPartialPerm hcomb hO hgen (hullDomainProd as) := by
  induction as with
  | nil => simp [hullThetaDomainProd]
  | cons a t ih =>
    have haL := hullAlphabet_subset_hullLanguage hO (hA a List.mem_cons_self)
    rcases t with _ | ⟨b, t'⟩
    · simp [hullThetaDomainProd, coe_hullWordTheta_of_mem hcomb hO hgen haL,
        hullActionPartialPerm_mul]
    · simp only [hullThetaDomainProd, hullDomainProd_cons_cons, InverseSubsemigroup.coe_mul,
        InverseSubsemigroup.coe_star, coe_hullWordTheta_of_mem hcomb hO hgen haL,
        ih (fun c hc ↦ hA c (List.mem_cons_of_mem a hc)),
        hullActionPartialPerm_mul, hullActionPartialPerm_star]

theorem coe_hullNormalFormTheta (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O))
    {w v : Option H} {as : List H} (hw : ∀ u ∈ w, u ∈ hullLanguage O)
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) (hv : ∀ u ∈ v, u ∈ hullLanguage O) :
    (hullNormalFormTheta hcomb hO w as v :
      (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ) =
      hullActionPartialPerm hcomb hO hgen (hullNormalForm w as v) := by
  cases w with
  | none =>
    cases v with
    | none =>
      rw [hullNormalFormTheta, hullNormalForm_none_none, coe_hullThetaDomainProd hcomb hO hgen hA]
    | some u =>
      simp [hullNormalFormTheta, coe_hullThetaDomainProd hcomb hO hgen hA,
        coe_hullWordTheta_of_mem hcomb hO hgen (hv u rfl), hullActionPartialPerm_mul]
  | some s =>
    cases v with
    | none =>
      simp [hullNormalFormTheta, coe_hullThetaDomainProd hcomb hO hgen hA,
        coe_hullWordTheta_of_mem hcomb hO hgen (hw s rfl), hullActionPartialPerm_mul]
    | some u =>
      simp [hullNormalFormTheta, coe_hullThetaDomainProd hcomb hO hgen hA,
        coe_hullWordTheta_of_mem hcomb hO hgen (hw s rfl),
        coe_hullWordTheta_of_mem hcomb hO hgen (hv u rfl), hullActionPartialPerm_mul]

theorem hullActionPartialPerm_mem_zeroInverseHullSubsemigroup (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) (α : H) :
    hullActionPartialPerm hcomb hO hgen α ∈
      zeroInverseHullSubsemigroup (isZeroLeftCancel_hullLanguageSemigroup hcomb hO) := by
  by_cases hα0 : α = 0
  · subst hα0; rw [hullActionPartialPerm_zero]; exact zero_mem_zeroInverseHullSubsemigroup _
  · obtain ⟨w, as, v, hw, _, hA, hv, rfl⟩ :=
      exists_hullNormalForm_of_mem_closure hcomb hO (generatesWithZero_iff.mp hgen α hα0) hα0
    rw [← coe_hullNormalFormTheta hcomb hO hgen hw hA hv]
    exact (hullNormalFormTheta hcomb hO w as v).2

/-- The isomorphism $\Gamma : H \simeq* H(L^0)$ (Section 4.2, proof of Theorem 4.10,
lines 507–534). -/
noncomputable def hullToZeroInverseHullMulEquiv (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) :
    H ≃* ZeroInverseHull (isZeroLeftCancel_hullLanguageSemigroup hcomb hO) := by
  refine MulEquiv.ofBijective
    ({ toFun := fun α ↦ ⟨hullActionPartialPerm hcomb hO hgen α,
         hullActionPartialPerm_mem_zeroInverseHullSubsemigroup hcomb hO hgen α⟩
       map_mul' := fun α β ↦ Subtype.ext (hullActionPartialPerm_mul hcomb hO hgen α β) } :
      H →ₙ* ZeroInverseHull (isZeroLeftCancel_hullLanguageSemigroup hcomb hO))
    ⟨fun α β hEq ↦ ?_, fun φ ↦ ?_⟩
  · have hEq_val :
        hullActionPartialPerm hcomb hO hgen α = hullActionPartialPerm hcomb hO hgen β :=
      congrArg Subtype.val hEq
    have hdom_eq := congrArg (fun f : (PartialPerm _)ᵐᵒᵖ ↦ f.unop.dom) hEq_val
    rw [dom_unop_hullActionPartialPerm, dom_unop_hullActionPartialPerm] at hdom_eq
    have hD : hullDomainSet O α = hullDomainSet O β := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hmem : mkNonzeroHullLanguage (mem_hullDomainSet_iff.mp hx).1 ∈
            {z : NonzeroElem (HullLanguageSemigroup O) | z.1.1 ∈ hullDomainSet O α} := by
          rw [Set.mem_ofPred_eq, coe_mkNonzeroHullLanguage]; exact hx
        rw [hdom_eq, Set.mem_ofPred_eq, coe_mkNonzeroHullLanguage] at hmem; exact hmem
      · have hmem : mkNonzeroHullLanguage (mem_hullDomainSet_iff.mp hx).1 ∈
            {z : NonzeroElem (HullLanguageSemigroup O) | z.1.1 ∈ hullDomainSet O β} := by
          rw [Set.mem_ofPred_eq, coe_mkNonzeroHullLanguage]; exact hx
        rw [← hdom_eq, Set.mem_ofPred_eq, coe_mkNonzeroHullLanguage] at hmem; exact hmem
    refine isRightReductiveRelativeTo_iff.mp
      (isRightReductiveRelativeTo_of_generatesWithZero hcomb hO hgen) hD fun x hx ↦ ?_
    let x₀ : NonzeroElem (HullLanguageSemigroup O) :=
      mkNonzeroHullLanguage (mem_hullDomainSet_iff.mp hx).1
    let y₀ : NonzeroElem (HullLanguageSemigroup O) :=
      mkNonzeroHullLanguage
        (mem_hullDomainSet_iff.mp
          (mul_mem_hullDomainSet_star_of_mem_hullDomainSet hcomb hO hgen hx).1).1
    have hx₀_dom : x₀.1.1 ∈ hullDomainSet O α := by
      dsimp only [x₀]; rw [coe_mkNonzeroHullLanguage]; exact hx
    have hy₀ : y₀ ∈ (hullActionPartialPerm hcomb hO hgen α).unop.toPEquiv x₀ :=
      (mem_toPEquiv_unop_hullActionPartialPerm_iff hcomb hO hgen).mpr
        ⟨hx₀_dom, (coe_mkNonzeroHullLanguage _).trans (congrArg (α * ·)
          (coe_mkNonzeroHullLanguage _).symm)⟩
    rw [hEq_val, mem_toPEquiv_unop_hullActionPartialPerm_iff] at hy₀
    simpa only [x₀, y₀, coe_mkNonzeroHullLanguage] using hy₀.2
  · let U : InverseSubsemigroup (PartialPerm (NonzeroElem (HullLanguageSemigroup O)))ᵐᵒᵖ :=
      { carrier := Set.range (hullActionPartialPerm hcomb hO hgen)
        mul_mem' := by
          rintro _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
          exact ⟨α * β, hullActionPartialPerm_mul hcomb hO hgen α β⟩
        star_mem' := by
          rintro _ ⟨α, rfl⟩; exact ⟨star α, hullActionPartialPerm_star hcomb hO hgen α⟩ }
    have hle :
        zeroInverseHullSubsemigroup (isZeroLeftCancel_hullLanguageSemigroup hcomb hO) ≤ U := by
      rw [zeroInverseHullSubsemigroup_def, InverseSubsemigroup.closure_le]
      rintro _ ⟨⟨x, rfl | hxL⟩, rfl⟩
      · refine ⟨0, ?_⟩; rw [hullActionPartialPerm_zero]
        exact (hullTheta_zero (isZeroLeftCancel_hullLanguageSemigroup hcomb hO)).symm
      · exact ⟨x, hullActionPartialPerm_of_mem_hullLanguage hcomb hO hgen hxL⟩
    obtain ⟨α, hα⟩ := hle φ.2; exact ⟨α, Subtype.ext hα⟩

end IsomorphismAndMainTheorem

/-! ### 2. Transport of `ZeroInverseHull` and Full Theorem 4.10 (§3 & §4.2, lines 499–534) -/

section MainTheoremEquivalence

private def nonzeroElemEquivOfMulEquiv {S₁ S₂ : Type*} [SemigroupWithZero S₁]
    [SemigroupWithZero S₂] (e : S₁ ≃* S₂) (he0 : e 0 = 0) :
    NonzeroElem S₁ ≃ NonzeroElem S₂ where
  toFun x := ⟨e x.1, fun h ↦ x.2 (e.injective (h.trans he0.symm))⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 (by rw [← e.apply_symm_apply y.1, h, he0])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private noncomputable def partialPermOpMulEquiv {X₁ X₂ : Type*} (φ : X₁ ≃ X₂) :
    (PartialPerm X₁)ᵐᵒᵖ ≃* (PartialPerm X₂)ᵐᵒᵖ where
  toFun := PartialPerm.pullbackInjOp φ.symm φ.symm.injective
  invFun := PartialPerm.pullbackInjOp φ φ.injective
  left_inv f := by
    rw [PartialPerm.pullbackInjOp_comp]
    have hcomp : φ.symm ∘ φ = id := funext φ.symm_apply_apply; simp [hcomp]
  right_inv g := by
    rw [PartialPerm.pullbackInjOp_comp]
    have hcomp : φ ∘ φ.symm = id := funext φ.apply_symm_apply; simp [hcomp]
  map_mul' f g := by
    refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun x z ↦ ?_)
    rw [PartialPerm.unop_pullbackInjOp, PartialPerm.mem_pullbackInj_iff,
      PartialPerm.mem_unop_mul_iff, PartialPerm.mem_unop_mul_iff]
    refine ⟨fun ⟨y, hyx, hzy⟩ ↦ ⟨φ y, ?_, ?_⟩, fun ⟨y, hyx, hzy⟩ ↦ ⟨φ.symm y, ?_, ?_⟩⟩
    · rwa [PartialPerm.unop_pullbackInjOp, PartialPerm.mem_pullbackInj_iff, φ.symm_apply_apply]
    · rwa [PartialPerm.unop_pullbackInjOp, PartialPerm.mem_pullbackInj_iff, φ.symm_apply_apply]
    · rwa [PartialPerm.unop_pullbackInjOp, PartialPerm.mem_pullbackInj_iff] at hyx
    · rwa [PartialPerm.unop_pullbackInjOp, PartialPerm.mem_pullbackInj_iff] at hzy

private lemma partialPermOpMulEquiv_hullTheta {S₁ S₂ : Type*} [SemigroupWithZero S₁]
    [SemigroupWithZero S₂] (hS₁ : IsZeroLeftCancel S₁) (hS₂ : IsZeroLeftCancel S₂)
    (e : S₁ ≃* S₂) (he0 : e 0 = 0) (s : S₁) :
    partialPermOpMulEquiv (nonzeroElemEquivOfMulEquiv e he0) (hullTheta hS₁ s) =
      hullTheta hS₂ (e s) := by
  refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun x y ↦ ?_)
  change y ∈ (PartialPerm.pullbackInj (nonzeroElemEquivOfMulEquiv e he0).symm
      (nonzeroElemEquivOfMulEquiv e he0).symm.injective (hullTheta hS₁ s).unop).toPEquiv x ↔ _
  rw [PartialPerm.mem_pullbackInj_iff, mem_toPEquiv_unop_hullTheta_iff,
    mem_toPEquiv_unop_hullTheta_iff]
  change e.symm y.1 = s * e.symm x.1 ↔ y.1 = e s * x.1
  exact ⟨fun h ↦ by simpa [map_mul] using congrArg e h,
    fun h ↦ e.injective (by simp [map_mul, h])⟩

private lemma mem_zeroInverseHullSubsemigroup_partialPermOpMulEquiv {S₁ S₂ : Type*}
    [SemigroupWithZero S₁] [SemigroupWithZero S₂]
    (hS₁ : IsZeroLeftCancel S₁) (hS₂ : IsZeroLeftCancel S₂)
    (e : S₁ ≃* S₂) (he0 : e 0 = 0) {f : (PartialPerm (NonzeroElem S₁))ᵐᵒᵖ}
    (hf : f ∈ zeroInverseHullSubsemigroup hS₁) :
    partialPermOpMulEquiv (nonzeroElemEquivOfMulEquiv e he0) f ∈
      zeroInverseHullSubsemigroup hS₂ := by
  let ψ := partialPermOpMulEquiv (nonzeroElemEquivOfMulEquiv e he0)
  have hstar : ∀ g, ψ (star g) = star (ψ g) :=
    (InverseSemigroup.IsPremorphism.of_mulHom ψ.toMulHom).map_star
  rw [zeroInverseHullSubsemigroup_def] at hf
  refine InverseSubsemigroup.closure_induction
    (p := fun g ↦ ψ g ∈ zeroInverseHullSubsemigroup hS₂) (fun g hg ↦ ?_)
    (fun g₁ g₂ _ _ ih₁ ih₂ ↦ by
      rw [map_mul]; exact (zeroInverseHullSubsemigroup hS₂).mul_mem ih₁ ih₂)
    (fun g _ ih ↦ by rw [hstar]; exact (zeroInverseHullSubsemigroup hS₂).star_mem ih) hf
  rcases hg with ⟨s, rfl⟩; rw [partialPermOpMulEquiv_hullTheta hS₁ hS₂ e he0 s]
  exact hullTheta_mem_zeroInverseHullSubsemigroup hS₂ (e s)

/-- A zero-preserving multiplicative equivalence $e : S_1 \simeq* S_2$ between $0$-left
cancellative semigroups with zero induces $H(S_1) \simeq* H(S_2)$. -/
noncomputable def zeroInverseHullMulEquivOfMulEquiv {S₁ S₂ : Type*}
    [SemigroupWithZero S₁] [SemigroupWithZero S₂]
    (hS₁ : IsZeroLeftCancel S₁) (hS₂ : IsZeroLeftCancel S₂) (e : S₁ ≃* S₂) (he0 : e 0 = 0) :
    ZeroInverseHull hS₁ ≃* ZeroInverseHull hS₂ where
  toFun f := ⟨partialPermOpMulEquiv (nonzeroElemEquivOfMulEquiv e he0) f.1,
    mem_zeroInverseHullSubsemigroup_partialPermOpMulEquiv hS₁ hS₂ e he0 f.2⟩
  invFun g := ⟨partialPermOpMulEquiv (nonzeroElemEquivOfMulEquiv e.symm
      (by rw [← he0, e.symm_apply_apply])) g.1,
    mem_zeroInverseHullSubsemigroup_partialPermOpMulEquiv hS₂ hS₁ e.symm
      (by rw [← he0, e.symm_apply_apply]) g.2⟩
  left_inv f := Subtype.ext <| by
    have hEq : nonzeroElemEquivOfMulEquiv e.symm (by rw [← he0, e.symm_apply_apply]) =
        (nonzeroElemEquivOfMulEquiv e he0).symm := by ext x; rfl
    dsimp only; rw [hEq]
    exact (partialPermOpMulEquiv (nonzeroElemEquivOfMulEquiv e he0)).symm_apply_apply f.1
  right_inv g := Subtype.ext <| by
    have hEq : nonzeroElemEquivOfMulEquiv e.symm (by rw [← he0, e.symm_apply_apply]) =
        (nonzeroElemEquivOfMulEquiv e he0).symm := by ext x; rfl
    dsimp only; rw [hEq]
    exact (partialPermOpMulEquiv (nonzeroElemEquivOfMulEquiv e he0)).apply_symm_apply g.1
  map_mul' f g := Subtype.ext (map_mul _ f.1 g.1)

theorem map_zero_of_mulEquiv {S₁ S₂ : Type*} [SemigroupWithZero S₁] [SemigroupWithZero S₂]
    (e : S₁ ≃* S₂) : e 0 = 0 := by
  rw [← zero_mul (e.symm 0), map_mul, e.apply_symm_apply, mul_zero]

/-- **Backward direction of Theorem 4.10** (``, lines 507–534):
$H \simeq* \mathrm{MarkovInverseHull}\ (\mathrm{recoveredMatrix}\ O)$. -/
noncomputable def hullToMarkovInverseHullMulEquiv {H : Type*} [InverseSemigroupWithZero H]
    {O : Set H} (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O)
    (hgen : GeneratesWithZero (hullLanguage O)) :
    H ≃* MarkovInverseHull (recoveredMatrix O) :=
  (hullToZeroInverseHullMulEquiv hcomb hO hgen).trans
    (zeroInverseHullMulEquivOfMulEquiv (isZeroLeftCancel_hullLanguageSemigroup hcomb hO)
      MarkovSemigroup.isZeroLeftCancel (hullLanguageSemigroupMulEquiv hcomb hO hgen)
      (map_zero_of_mulEquiv _))

private lemma map_mem_markovLanguage_iff {A₁ A₂ : Type*}
    {T₁ : Matrix A₁ A₁ ℕ} {T₂ : Matrix A₂ A₂ ℕ} (e : A₁ ≃ A₂)
    (hT : ∀ a b : A₁, T₁ a b = T₂ (e a) (e b)) (w : List A₁) :
    w.map e ∈ markovLanguage T₂ ↔ w ∈ markovLanguage T₁ := by
  rw [markovLanguage_def, markovLanguage_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  simp only [ne_eq, List.map_eq_nil_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy, k, hof⟩ ↦ ?_, fun ⟨x, hx, k, hof⟩ ↦ ?_⟩
  · refine ⟨fun n ↦ e.symm (y n), mem_markovSubshift_iff.mpr fun n ↦ ?_, k, ?_⟩
    · rw [hT, e.apply_symm_apply, e.apply_symm_apply]; exact mem_markovSubshift_iff.mp hy n
    · refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
      have hyi := congrArg (fun l : List A₂ ↦ l[i]?) hof; simp [hi₂] at hyi; simp [hyi]
  · refine ⟨fun n ↦ e (x n), mem_markovSubshift_iff.mpr fun n ↦ ?_, k, ?_⟩
    · rw [← hT]; exact mem_markovSubshift_iff.mp hx n
    · refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
      have hi_w : i < w.length := by simpa using hi₂
      have hxi := congrArg (fun l : List A₁ ↦ l[i]?) hof; simp [hi_w] at hxi; simp [hxi]

/-- Transport of `MarkovSemigroup` along an alphabet equivalence $e : A_1 \simeq A_2$. -/
noncomputable def markovSemigroupMulEquivOfEquiv {A₁ A₂ : Type*}
    {T₁ : Matrix A₁ A₁ ℕ} {T₂ : Matrix A₂ A₂ ℕ} (e : A₁ ≃ A₂)
    (hT : ∀ a b : A₁, T₁ a b = T₂ (e a) (e b)) : MarkovSemigroup T₁ ≃* MarkovSemigroup T₂ where
  toFun
    | .zero => .zero
    | .word w hw => .word (w.map e) ((map_mem_markovLanguage_iff e hT w).mpr hw)
  invFun
    | .zero => .zero
    | .word w hw => .word (w.map e.symm) ((map_mem_markovLanguage_iff e.symm
        (fun a b ↦ by simpa using (hT (e.symm a) (e.symm b)).symm) w).mpr hw)
  left_inv x := by
    rcases x with _ | ⟨w, hw⟩; · rfl
    have hcomp : e.symm ∘ e = id := funext e.symm_apply_apply; simp [List.map_map, hcomp]
  right_inv y := by
    rcases y with _ | ⟨w, hw⟩; · rfl
    have hcomp : e ∘ e.symm = id := funext e.apply_symm_apply; simp [List.map_map, hcomp]
  map_mul' x y := by
    rcases x with _ | ⟨u, hu⟩; · rfl
    rcases y with _ | ⟨v, hv⟩; · rfl
    by_cases huv : u ++ v ∈ markovLanguage T₁
    · have huv₂ : u.map e ++ v.map e ∈ markovLanguage T₂ := by
        rw [← List.map_append]; exact (map_mem_markovLanguage_iff e hT (u ++ v)).mpr huv
      rw [MarkovSemigroup.word_mul_word_of_mem hu hv huv,
        MarkovSemigroup.word_mul_word_of_mem _ _ huv₂, MarkovSemigroup.word_inj, List.map_append]
    · have huv₂ : u.map e ++ v.map e ∉ markovLanguage T₂ := by
        rw [← List.map_append]; exact mt (map_mem_markovLanguage_iff e hT (u ++ v)).mp huv
      rw [MarkovSemigroup.word_mul_word_of_notMem hu hv huv,
        MarkovSemigroup.word_mul_word_of_notMem _ _ huv₂]; rfl

/-- Transport of `MarkovInverseHull` along an alphabet equivalence $e : A_1 \simeq A_2$. -/
noncomputable def markovInverseHullMulEquivOfEquiv {A₁ A₂ : Type*}
    {T₁ : Matrix A₁ A₁ ℕ} {T₂ : Matrix A₂ A₂ ℕ} (e : A₁ ≃ A₂)
    (hT : ∀ a b : A₁, T₁ a b = T₂ (e a) (e b)) : MarkovInverseHull T₁ ≃* MarkovInverseHull T₂ :=
  zeroInverseHullMulEquivOfMulEquiv MarkovSemigroup.isZeroLeftCancel
    MarkovSemigroup.isZeroLeftCancel (markovSemigroupMulEquivOfEquiv e hT) (map_zero_of_mulEquiv _)

/-- **Summary of Section 3 (Propositions 3.4–3.6)**: $\mathrm{markovRangeIdempotents}\ hrow$
satisfies (O1)–(O5). -/
theorem isMarkovIdempotentSet_markovRangeIdempotents {A : Type*} [Nonempty A]
    {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) :
    IsMarkovIdempotentSet (markovRangeIdempotents hrow) where
  subset_idempotents := markovRangeIdempotents_subset_idempotents hrow
  ne_zero := fun _ he ↦ ne_zero_of_mem_markovRangeIdempotents hrow he
  orthogonal := isMutuallyOrthogonal_markovRangeIdempotents hrow
  comparable := fun _ he ↦ comparable_markovRangeIdempotents_of_mem_idempotents hrow he
  upset_mul_mem := fun _ hα _ hβ ↦ mul_mem_insert_zero_upset_markovRangeIdempotents hrow hα hβ
  upset_sdiff_mul_mem := fun _ hα _ hβ ↦
    mul_mem_insert_zero_upset_sdiff_markovRangeIdempotents hrow hα hβ
  eq_of_inter_principalDownset_eq := fun _ hα _ hβ h ↦
    eq_of_markovRangeIdempotents_inter_principalDownset_eq hrow hα hβ h
  eq_of_greenD := fun _ _ _ hα _ hβ hD₁ hD₂ ↦
    eq_of_greenD_of_mem_upset_sdiff_markovRangeIdempotents hrow hα hβ (hD₁.symm.trans hD₂)

/-- The recovered alphabet `hullAlphabet (markovRangeIdempotents hrow)` of $H(S_T)$ is
$\{\theta_a : a \in A\}$. -/
theorem hullAlphabet_markovRangeIdempotents_eq {A : Type*}
    {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) :
    hullAlphabet (markovRangeIdempotents hrow) = Set.range (markovLetterTheta hrow) := by
  have hsub : Set.range (markovLetterTheta hrow) ⊆ hullAlphabet (markovRangeIdempotents hrow) := by
    rintro _ ⟨a, rfl⟩
    rw [mem_hullAlphabet_iff, ← markovDomainIdempotent_def, ← markovRangeIdempotent_def]
    exact ⟨markovDomainIdempotent_mem_upset_sdiff hrow a,
      (mem_markovRangeIdempotents_iff hrow).mpr ⟨a, rfl⟩⟩
  refine Set.Subset.antisymm (fun γ hγ ↦ ?_) hsub
  obtain ⟨a, ha_eq⟩ := (mem_markovRangeIdempotents_iff hrow).mp (mem_hullAlphabet_iff.mp hγ).2
  have : Nonempty A := ⟨a⟩
  exact ⟨a, (mul_star_injOn_hullAlphabet (isCombinatorial_markovInverseHull hrow)
    (isMarkovIdempotentSet_markovRangeIdempotents hrow) hγ (hsub ⟨a, rfl⟩)
    (ha_eq.symm.trans (markovRangeIdempotent_def hrow a))).symm⟩

private lemma listProdZero_map_markovLetterTheta {A : Type*}
    {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) :
    ∀ {u : List A} (_ : u ≠ []),
      (∀ hu : u ∈ markovLanguage T,
        listProdZero (u.map (markovLetterTheta hrow)) = markovTheta u hu) ∧
      (u ∉ markovLanguage T → listProdZero (u.map (markovLetterTheta hrow)) = 0)
  | [], hu => (hu rfl).elim
  | [a], _ =>
    ⟨fun _ ↦ by rw [List.map_singleton, listProdZero_singleton, markovLetterTheta_def],
     fun hnot ↦ (hnot (singleton_mem_markovLanguage hrow a)).elim⟩
  | a :: b :: t, _ => by
    have ht : b :: t ≠ [] := List.cons_ne_nil b t
    obtain ⟨ih_mem, ih_not⟩ := listProdZero_map_markovLetterTheta hrow ht
    have hcons : listProdZero ((a :: b :: t).map (markovLetterTheta hrow)) =
        markovLetterTheta hrow a * listProdZero ((b :: t).map (markovLetterTheta hrow)) := by
      simpa only [List.map_cons] using
        listProdZero_cons_of_ne_nil (markovLetterTheta hrow a) (by simp)
    refine ⟨fun hu ↦ ?_, fun hnot ↦ ?_⟩
    · have hbt : b :: t ∈ markovLanguage T :=
        right_mem_markovLanguage_of_append ht (show [a] ++ (b :: t) ∈ markovLanguage T from hu)
      rw [hcons, ih_mem hbt, markovLetterTheta_def]
      exact markovTheta_mul_markovTheta_of_mem (singleton_mem_markovLanguage hrow a) hbt hu
    · rw [hcons]
      by_cases hbt : b :: t ∈ markovLanguage T
      · rw [ih_mem hbt, markovLetterTheta_def]
        exact markovTheta_mul_markovTheta_of_notMem (singleton_mem_markovLanguage hrow a) hbt hnot
      · rw [ih_not hbt, mul_zero]

/-- The recovered language `hullLanguage (markovRangeIdempotents hrow)` of $H(S_T)$ is
$\{\theta_u : u \in L_T\}$. -/
theorem hullLanguage_markovRangeIdempotents_eq {A : Type*}
    {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) :
    hullLanguage (markovRangeIdempotents hrow) =
      {γ : MarkovInverseHull T | ∃ (u : List A) (hu : u ∈ markovLanguage T),
        markovTheta u hu = γ} := by
  ext γ; rw [mem_hullLanguage_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hγ_ne, w, hw, hAw, hprod⟩ ↦ ?_, ?_⟩
  · have hsub : ∀ x ∈ w, x ∈ Set.range (markovLetterTheta hrow) := by
      simpa only [hullAlphabet_markovRangeIdempotents_eq hrow] using hAw
    choose f hf using fun x : {x // x ∈ w} ↦ hsub x.1 x.2
    let u : List A := w.attach.map f
    have hu_map : u.map (markovLetterTheta hrow) = w := by
      dsimp only [u]; rw [List.map_map]; conv_rhs => rw [← List.attach_map_subtype_val w]
      exact List.map_congr_left fun x _ ↦ hf x
    have hu_ne : u ≠ [] := fun hnil ↦ hw (by rw [← hu_map, hnil, List.map_nil])
    by_cases hu : u ∈ markovLanguage T
    · exact ⟨u, hu, by rw [← (listProdZero_map_markovLetterTheta hrow hu_ne).1 hu, hu_map, hprod]⟩
    · rw [← hu_map, (listProdZero_map_markovLetterTheta hrow hu_ne).2 hu] at hprod
      exact (hγ_ne hprod.symm).elim
  · rintro ⟨u, hu, rfl⟩; have hu_ne : u ≠ [] := ne_nil_of_mem_markovLanguage hu
    refine ⟨markovTheta_ne_zero hrow hu, u.map (markovLetterTheta hrow),
      mt List.map_eq_nil_iff.mp hu_ne, fun x hx ↦ ?_,
      (listProdZero_map_markovLetterTheta hrow hu_ne).1 hu⟩
    rw [hullAlphabet_markovRangeIdempotents_eq hrow]
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩

/-- The recovered language `hullLanguage (markovRangeIdempotents hrow)` generates $H(S_T)$. -/
theorem generatesWithZero_hullLanguage_markovRangeIdempotents {A : Type*}
    {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) :
    GeneratesWithZero (hullLanguage (markovRangeIdempotents hrow)) := by
  rw [generatesWithZero_iff]
  have htheta_mem : ∀ {u : List A} (hu : u ∈ markovLanguage T),
      markovTheta u hu ∈ InverseSubsemigroup.closure (hullLanguage (markovRangeIdempotents hrow)) :=
    fun {u} hu ↦ InverseSubsemigroup.subset_closure <| by
      rw [hullLanguage_markovRangeIdempotents_eq hrow]; exact ⟨u, hu, rfl⟩
  have hdom_mem : ∀ {xs : List A}, xs ≠ [] →
      markovDomainProd hrow xs ∈
        InverseSubsemigroup.closure (hullLanguage (markovRangeIdempotents hrow)) := by
    intro xs; induction xs with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      intro _
      have ha_mem : markovDomainIdempotent hrow a ∈
          InverseSubsemigroup.closure (hullLanguage (markovRangeIdempotents hrow)) := by
        rw [markovDomainIdempotent_def, markovLetterTheta_def]
        exact InverseSubsemigroup.mul_mem _
          (InverseSubsemigroup.star_mem _ (htheta_mem (singleton_mem_markovLanguage hrow a)))
          (htheta_mem (singleton_mem_markovLanguage hrow a))
      rcases t with _ | ⟨b, t'⟩
      · simpa using ha_mem
      · rw [markovDomainProd_cons_of_ne_nil hrow a (List.cons_ne_nil b t')]
        exact InverseSubsemigroup.mul_mem _ ha_mem (ih (List.cons_ne_nil b t'))
  intro γ hγ; obtain ⟨s, hs, xs, hxs, w, hw, rfl⟩ := exists_markovNormalForm_of_ne_zero hrow hγ
  by_cases hs0 : s = []
  · subst hs0; by_cases hw0 : w = []
    · subst hw0; rw [markovNormalForm_nil_nil]; exact hdom_mem hxs
    · have hw' : w ∈ markovLanguage T := (mem_markovLanguageWithOne_iff.mp hw).resolve_left hw0
      rw [markovNormalForm_nil_of_mem hrow hs xs hw' hw]
      exact InverseSubsemigroup.mul_mem _ (hdom_mem hxs)
        (InverseSubsemigroup.star_mem _ (htheta_mem hw'))
  · have hs' : s ∈ markovLanguage T := (mem_markovLanguageWithOne_iff.mp hs).resolve_left hs0
    by_cases hw0 : w = []
    · subst hw0; rw [markovNormalForm_of_mem_nil hrow hs' hs xs hw]
      exact InverseSubsemigroup.mul_mem _ (htheta_mem hs') (hdom_mem hxs)
    · have hw' : w ∈ markovLanguage T := (mem_markovLanguageWithOne_iff.mp hw).resolve_left hw0
      rw [markovNormalForm_of_mem_of_mem hrow hs' hs xs hw' hw]
      exact InverseSubsemigroup.mul_mem _
        (InverseSubsemigroup.mul_mem _ (htheta_mem hs') (hdom_mem hxs))
        (InverseSubsemigroup.star_mem _ (htheta_mem hw'))

theorem map_star_of_mulEquiv {H₁ H₂ : Type*} [InverseSemigroup H₁] [InverseSemigroup H₂]
    (f : H₁ ≃* H₂) (x : H₁) : f (star x) = star (f x) :=
  (InverseSemigroup.IsPremorphism.of_mulHom f.toMulHom).map_star x

theorem map_mem_idempotents_iff {H₁ H₂ : Type*} [InverseSemigroup H₁] [InverseSemigroup H₂]
    (f : H₁ ≃* H₂) {e : H₁} : f e ∈ idempotents H₂ ↔ e ∈ idempotents H₁ := by
  rw [mem_idempotents_iff, mem_idempotents_iff, ← map_mul, f.injective.eq_iff]

theorem map_naturalLE_iff {H₁ H₂ : Type*} [InverseSemigroup H₁] [InverseSemigroup H₂]
    (f : H₁ ≃* H₂) {a b : H₁} : NaturalLE (f a) (f b) ↔ NaturalLE a b := by
  rw [naturalLE_iff, naturalLE_iff, ← map_star_of_mulEquiv, ← map_mul, ← map_mul,
    f.injective.eq_iff]

theorem map_greenD_iff {H₁ H₂ : Type*} [InverseSemigroup H₁] [InverseSemigroup H₂]
    (f : H₁ ≃* H₂) {a b : H₁} : GreenD (f a) (f b) ↔ GreenD a b := by
  rw [greenD_iff, greenD_iff]
  refine ⟨fun ⟨c, hL, hR⟩ ↦ ⟨f.symm c, ?_, ?_⟩, fun ⟨c, hL, hR⟩ ↦ ⟨f c, ?_, ?_⟩⟩
  · rw [greenL_iff_star_mul_eq] at hL ⊢
    exact f.injective (by simpa [map_mul, map_star_of_mulEquiv] using hL)
  · rw [greenR_iff_mul_star_eq] at hR ⊢
    exact f.injective (by simpa [map_mul, map_star_of_mulEquiv] using hR)
  · rw [greenL_iff_star_mul_eq] at hL ⊢
    simpa [map_mul, map_star_of_mulEquiv] using congrArg f hL
  · rw [greenR_iff_mul_star_eq] at hR ⊢
    simpa [map_mul, map_star_of_mulEquiv] using congrArg f hR

theorem isCombinatorial_of_mulEquiv {H₁ H₂ : Type*} [InverseSemigroup H₁]
    [InverseSemigroup H₂] (f : H₁ ≃* H₂) (hcomb : IsCombinatorial H₂) : IsCombinatorial H₁ := by
  rw [isCombinatorial_iff_forall_star_mul_self_eq] at hcomb ⊢; intro s hs
  rw [← map_mem_idempotents_iff f]
  exact hcomb (f s) (by simpa [map_mul, map_star_of_mulEquiv] using congrArg f hs)

private lemma map_idempotentUpset_eq {H₁ H₂ : Type*} [InverseSemigroup H₁] [InverseSemigroup H₂]
    (f : H₁ ≃* H₂) (O : Set H₂) : idempotentUpset (f ⁻¹' O) = f ⁻¹' idempotentUpset O := by
  ext x; simp only [Set.mem_preimage, mem_idempotentUpset_iff, ← map_mem_idempotents_iff f]
  refine and_congr_right fun _ ↦ ⟨fun ⟨e, he, hle⟩ ↦ ⟨f e, he, (map_naturalLE_iff f).mpr hle⟩,
    fun ⟨e, he, hle⟩ ↦ ⟨f.symm e, by simpa using he, ?_⟩⟩
  rwa [← map_naturalLE_iff f, f.apply_symm_apply]

theorem isMarkovIdempotentSet_preimage_of_mulEquiv {H₁ H₂ : Type*}
    [InverseSemigroupWithZero H₁] [InverseSemigroupWithZero H₂]
    (f : H₁ ≃* H₂) {O : Set H₂} (hO : IsMarkovIdempotentSet O) :
    IsMarkovIdempotentSet (f ⁻¹' O) where
  subset_idempotents := fun _ he ↦ (map_mem_idempotents_iff f).mp (hO.subset_idempotents he)
  ne_zero := fun e he h0 ↦ hO.ne_zero (f e) he (by rw [h0, map_zero_of_mulEquiv])
  orthogonal := isMutuallyOrthogonal_iff.mpr fun _ he _ hg hne ↦ f.injective <| by
    rw [map_mul, map_zero_of_mulEquiv]
    exact isMutuallyOrthogonal_iff.mp hO.orthogonal he hg fun h ↦ hne (f.injective h)
  comparable := fun e he ↦ by
    obtain ⟨g, hg, hle⟩ := hO.comparable (f e) ((map_mem_idempotents_iff f).mpr he)
    exact ⟨f.symm g, by simpa using hg,
      hle.imp (fun h ↦ (map_naturalLE_iff f).mp (by simpa using h))
        (fun h ↦ (map_naturalLE_iff f).mp (by simpa using h))⟩
  upset_mul_mem := fun α hα β hβ ↦ by
    rw [Set.mem_insert_iff, map_idempotentUpset_eq] at hα hβ ⊢
    rcases hO.upset_mul_mem _ (hα.imp (fun h ↦ by rw [h, map_zero_of_mulEquiv]) id) _
      (hβ.imp (fun h ↦ by rw [h, map_zero_of_mulEquiv]) id) with h0 | hup
    · exact Or.inl (f.injective (by rw [map_mul, h0, map_zero_of_mulEquiv]))
    · exact Or.inr (by simpa [map_mul] using hup)
  upset_sdiff_mul_mem := fun α hα β hβ ↦ by
    rw [Set.mem_insert_iff, Set.mem_sdiff, map_idempotentUpset_eq] at hα hβ ⊢
    rcases hO.upset_sdiff_mul_mem _ (hα.imp (fun h ↦ by rw [h, map_zero_of_mulEquiv]) id) _
      (hβ.imp (fun h ↦ by rw [h, map_zero_of_mulEquiv]) id) with h0 | hup
    · exact Or.inl (f.injective (by rw [map_mul, h0, map_zero_of_mulEquiv]))
    · exact Or.inr (by simpa [map_mul] using hup)
  eq_of_inter_principalDownset_eq := fun α hα β hβ hinter ↦ by
    rw [Set.mem_sdiff, map_idempotentUpset_eq] at hα hβ
    refine f.injective (hO.eq_of_inter_principalDownset_eq (f α) hα (f β) hβ ?_)
    ext e; have hmem := Set.ext_iff.mp hinter (f.symm e)
    simpa only [Set.mem_inter_iff, Set.mem_preimage, mem_principalDownset_iff,
      ← map_mem_idempotents_iff f, ← map_naturalLE_iff f, f.apply_symm_apply] using hmem
  eq_of_greenD := fun e he α hα β hβ hD₁ hD₂ ↦ by
    rw [Set.mem_sdiff, map_idempotentUpset_eq] at hα hβ
    exact f.injective (hO.eq_of_greenD (f e) he (f α) hα (f β) hβ
      ((map_greenD_iff f).mpr hD₁) ((map_greenD_iff f).mpr hD₂))

private lemma map_listProdZero_of_mulEquiv {S₁ S₂ : Type*} [SemigroupWithZero S₁]
    [SemigroupWithZero S₂] (f : S₁ ≃* S₂) :
    ∀ w : List S₁, f (listProdZero w) = listProdZero (w.map f)
  | [] => by simp [map_zero_of_mulEquiv f]
  | [_] => by simp
  | a :: b :: t => by
    simp only [List.map_cons, listProdZero_cons_cons, map_mul,
      map_listProdZero_of_mulEquiv f (b :: t)]

private lemma map_hullAlphabet_eq {H₁ H₂ : Type*}
    [InverseSemigroupWithZero H₁] [InverseSemigroupWithZero H₂] (f : H₁ ≃* H₂) (O : Set H₂) :
    hullAlphabet (f ⁻¹' O) = f ⁻¹' hullAlphabet O := by
  ext a; simp only [Set.mem_preimage, mem_hullAlphabet_iff, Set.mem_sdiff, map_idempotentUpset_eq,
    ← map_mul, ← map_star_of_mulEquiv]

theorem map_hullLanguage_eq {H₁ H₂ : Type*}
    [InverseSemigroupWithZero H₁] [InverseSemigroupWithZero H₂] (f : H₁ ≃* H₂) (O : Set H₂) :
    hullLanguage (f ⁻¹' O) = f ⁻¹' hullLanguage O := by
  ext x; simp only [Set.mem_preimage, mem_hullLanguage_iff, map_hullAlphabet_eq]
  have hne_iff : x ≠ 0 ↔ f x ≠ 0 := by rw [← map_zero_of_mulEquiv f, Ne, Ne, f.injective.eq_iff]
  refine and_congr hne_iff ⟨fun ⟨w, hw, hA, hprod⟩ ↦ ?_, fun ⟨w, hw, hA, hprod⟩ ↦ ?_⟩
  · refine ⟨w.map f, mt List.map_eq_nil_iff.mp hw, ?_, by
      rw [← map_listProdZero_of_mulEquiv f w, hprod]⟩
    intro b hb; rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact hA a ha
  · refine ⟨w.map f.symm, mt List.map_eq_nil_iff.mp hw, ?_, ?_⟩
    · intro a ha; rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩; simpa using hA b hb
    · apply f.injective; rw [map_listProdZero_of_mulEquiv f, List.map_map]
      have hcomp : f ∘ f.symm = id := funext f.apply_symm_apply; simpa [hcomp] using hprod

theorem generatesWithZero_preimage_of_mulEquiv {H₁ H₂ : Type*}
    [InverseSemigroupWithZero H₁] [InverseSemigroupWithZero H₂]
    (f : H₁ ≃* H₂) {S : Set H₂} (hgen : GeneratesWithZero S) : GeneratesWithZero (f ⁻¹' S) := by
  rw [generatesWithZero_iff] at hgen ⊢; intro x hx
  have hfx : f x ≠ 0 := fun h0 ↦ hx (f.injective (h0.trans (map_zero_of_mulEquiv f).symm))
  have hcl : ∀ y ∈ InverseSubsemigroup.closure S,
      f.symm y ∈ InverseSubsemigroup.closure (f ⁻¹' S) := fun y hy ↦
    InverseSubsemigroup.closure_induction
      (fun z hz ↦ InverseSubsemigroup.subset_closure (by simpa using hz))
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_mul]; exact InverseSubsemigroup.mul_mem _ ih₁ ih₂)
      (fun _ _ ih ↦ by rw [map_star_of_mulEquiv f.symm]; exact InverseSubsemigroup.star_mem _ ih)
      hy
  simpa using hcl (f x) (hgen (f x) hfx)

/-- **Theorem 4.10** (``, lines 499–505): An inverse semigroup with zero $H$ is
isomorphic to the inverse hull of a Markov subshift (over a nonempty alphabet $A$ and $0$-$1$
transition matrix $T$ with no zero rows) iff $H$ is combinatorial, there is $\mathcal{O} \subseteq
H$ satisfying (O1)–(O5), and $L$ (`hullLanguage O`) generates $H$. -/
theorem nonempty_mulEquiv_markovInverseHull_iff {H : Type u} [InverseSemigroupWithZero H] :
    (∃ (A : Type u) (_ : Nonempty A) (T : Matrix A A ℕ),
      T.IsZeroOne ∧ HasNoZeroRows T ∧ Nonempty (H ≃* MarkovInverseHull T)) ↔
    IsCombinatorial H ∧
      ∃ O : Set H, IsMarkovIdempotentSet O ∧ GeneratesWithZero (hullLanguage O) := by
  refine ⟨fun ⟨A, _, T, _, hrow, ⟨f⟩⟩ ↦ ?_, fun ⟨hcomb, O, hO, hgen⟩ ↦ ?_⟩
  · refine ⟨isCombinatorial_of_mulEquiv f (isCombinatorial_markovInverseHull hrow),
      f ⁻¹' markovRangeIdempotents hrow, isMarkovIdempotentSet_preimage_of_mulEquiv f
        (isMarkovIdempotentSet_markovRangeIdempotents hrow), ?_⟩
    rw [map_hullLanguage_eq]; exact generatesWithZero_preimage_of_mulEquiv f
      (generatesWithZero_hullLanguage_markovRangeIdempotents hrow)
  · obtain ⟨e, he⟩ := hO.nonempty
    rw [eq_mul_star_image_hullAlphabet hcomb hO hgen] at he; rcases he with ⟨a, ha, _⟩
    exact ⟨hullAlphabet O, ⟨⟨a, ha⟩⟩, recoveredMatrix O, isZeroOne_recoveredMatrix O,
      hasNoZeroRows_recoveredMatrix hcomb hO hgen,
      ⟨hullToMarkovInverseHullMulEquiv hcomb hO hgen⟩⟩

end MainTheoremEquivalence

end Papers.arxiv_2102_13612
