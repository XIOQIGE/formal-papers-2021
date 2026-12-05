module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01060.TwoQueryClaim

import all Papers.arxiv_2111_01060.Defs
import all Papers.arxiv_2111_01060.Preliminaries

/-!
# Two-Query Linear and Affine Insdel LDC Impossibility (Section 3.2, Theorem 1)

This module proves Theorem 1 from Section 3.2 of Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu,
*Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions and Deletions*
(`arXiv:2111.01060`), under standard Lean axioms: every linear or affine $2$-query binary insdel
LDC has message length $n \le O_{\delta, \varepsilon}(1)$, both in the public-key model (adaptive
and non-adaptive) and in the private-key model (adaptive and non-adaptive) against oblivious
channels.

## Main declarations

* `Papers.arxiv_2111_01060.twoQueryLinearBound`: Explicit constant upper bound
  `max (max 2 (twoQueryBadProbThresh δ (ε / 32))) (6144 / twoQueryGamma δ ε ^ 4)`.
* `Papers.arxiv_2111_01060.twoQueryLinear_upper_bound`,
  `Papers.arxiv_2111_01060.twoQueryLinear_adaptive_upper_bound`:
  $n \le O_{\delta, \varepsilon}(1)$ for non-adaptive and adaptive public-key linear/affine
  $2$-query insdel LDCs.
* `Papers.arxiv_2111_01060.twoQueryLinear_privKey_upper_bound`,
  `Papers.arxiv_2111_01060.twoQueryLinear_privKey_adaptive_upper_bound`:
  $n \le O_{\delta, \varepsilon}(1)$ for non-adaptive and adaptive private-key linear/affine
  $2$-query insdel LDCs.

## Source correspondence

* Linear/affine correlation and Theorem 1 (`\label{thm:linearLDC}`, `intro.tex:70-73`,
  `2querylb.tex:123-260`) ↔ `twoQueryLinearBound`, `twoQueryLinear_upper_bound`,
  `twoQueryLinear_adaptive_upper_bound`, `twoQueryLinear_privKey_upper_bound`,
  `twoQueryLinear_privKey_adaptive_upper_bound`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Explicit constant bound for Theorem 1 -/

/-- Explicit constant upper bound on message length `n` for `(2, δ, ε)` linear/affine binary
insdel LDCs: `max (max 2 (twoQueryBadProbThresh δ (ε / 32))) (6144 / twoQueryGamma δ ε ^ 4)`. -/
noncomputable def twoQueryLinearBound (δ ε : ℝ) : ℝ :=
  max ((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) (6144 / twoQueryGamma δ ε ^ 4)

theorem twoQueryLinearBound_nonneg (δ ε : ℝ) : 0 ≤ twoQueryLinearBound δ ε := by
  dsimp only [twoQueryLinearBound]
  exact le_trans (by norm_num) (le_max_left _ _)

/-! ### Fourier correlation dichotomy for affine and linear binary codes -/

private def zMod2Sign (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

private def flipCoord {m : ℕ} (k : Fin m) (v : Fin m → Bool) : Fin m → Bool :=
  Function.update v k (!(v k))

@[simp]
private theorem flipCoord_self {m : ℕ} (k : Fin m) (v : Fin m → Bool) :
    flipCoord k v k = !(v k) := by
  dsimp only [flipCoord]
  exact Function.update_self k (!(v k)) v

private theorem flipCoord_ne {m : ℕ} {k j : Fin m} {v : Fin m → Bool} (h : j ≠ k) :
    flipCoord k v j = v j := by
  dsimp only [flipCoord]
  exact Function.update_of_ne h (!(v k)) v

private def flipCoordEquiv {m : ℕ} (k : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := flipCoord k
  invFun := flipCoord k
  left_inv v := by
    ext j
    by_cases h : j = k
    · subst h; simp
    · rw [flipCoord_ne h, flipCoord_ne h]
  right_inv v := by
    ext j
    by_cases h : j = k
    · subst h; simp
    · rw [flipCoord_ne h, flipCoord_ne h]

private theorem boolSign_symm_eq_zMod2Sign (z : ZMod 2) :
    boolSign (boolEquivZMod2.symm z) = zMod2Sign z := by
  fin_cases z <;> rfl

private theorem zMod2Sign_add (u v : ZMod 2) :
    zMod2Sign (u + v) = zMod2Sign u * zMod2Sign v := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u with rfl | rfl <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) v with rfl | rfl <;>
    simp [zMod2Sign, h11, h10]

private theorem prod_zMod2Sign_eq {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ j ∈ s, zMod2Sign (f j)) = zMod2Sign (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zMod2Sign]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zMod2Sign_add]

private theorem sum_zMod2Sign_linear_ne_zero {n : ℕ}
    (ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hsum : (∑ u : Fin n → ZMod 2, zMod2Sign (ψ u)) ≠ 0) :
    ψ = 0 := by
  by_contra hne
  have hex : ∃ u₀ : Fin n → ZMod 2, ψ u₀ = 1 := by
    by_contra hnot
    push Not at hnot
    apply hne
    refine LinearMap.ext fun u ↦ ?_
    have h0 := hnot u
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ψ u) with h | h
    · exact h
    · exact absurd h h0
  obtain ⟨u₀, hu₀⟩ := hex
  have hneg : (∑ u : Fin n → ZMod 2, zMod2Sign (ψ u)) =
      -∑ u : Fin n → ZMod 2, zMod2Sign (ψ u) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft u₀)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h1 : ψ ((Equiv.addLeft u₀) u) = 1 + ψ u := by
      change ψ (u₀ + u) = 1 + ψ u
      rw [map_add, hu₀]
    rw [h1, zMod2Sign_add]
    have hs1 : zMod2Sign 1 = -1 := rfl
    rw [hs1]; ring
  exact hsum (by linarith)

private theorem zMod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a :=
  CharTwo.add_eq_zero.trans eq_comm

private theorem affine_goodPair_trichotomy {n m : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (b : Fin m → ZMod 2)
    (hC : ∀ x, vecToZMod2 (C x) = L (vecToZMod2 x) + b)
    {i : Fin n} {Q : {Q : Finset (Fin (2 * m)) // Q.card = 2}}
    (hQ : Q ∈ stdGoodSet C 2 ε i) :
    (∃ hk : (twoQueryPairStart Q).1 < m,
      ∀ u : Fin n → ZMod 2, L u ⟨(twoQueryPairStart Q).1, hk⟩ = u i) ∨
    (∃ hℓ : (twoQueryPairEnd Q).1 < m,
      ∀ u : Fin n → ZMod 2, L u ⟨(twoQueryPairEnd Q).1, hℓ⟩ = u i) ∨
    (∃ (hk : (twoQueryPairStart Q).1 < m) (hℓ : (twoQueryPairEnd Q).1 < m),
      ∀ u : Fin n → ZMod 2,
        L u ⟨(twoQueryPairStart Q).1, hk⟩ + L u ⟨(twoQueryPairEnd Q).1, hℓ⟩ = u i) := by
  classical
  rw [mem_goodSet_iff, isGoodQuery_def] at hQ
  obtain ⟨g, hg⟩ := hQ
  let μPad := uniformFintype (Fin m → Bool)
  let μ := msgPadPMF n μPad
  have hex : ∃ S ⊆ Q.1, ε / (2 : ℝ) ^ 2 / 2 ≤
      |∑ ω : (Fin n → Bool) × (Fin m → Bool),
        (μ ω).toReal * (boolSign (ω.1 i) * ∏ j ∈ S, boolSign (augmentWord (C ω.1) ω.2 j))| := by
    by_contra hnot
    push Not at hnot
    have hlt := fourier_decoding_bound_pmf μ (fun ω ↦ ω.1 i)
      (fun ω ↦ augmentWord (C ω.1) ω.2) Q.1 Q.2 (ε := ε / 2)
      (fun S hSQ ↦ by
        have := hnot S hSQ
        linarith [show (ε / 2) / (2 : ℝ) ^ 2 = ε / (2 : ℝ) ^ 2 / 2 by ring]) g
    linarith
  obtain ⟨S, hSQ, hS_ge⟩ := hex
  have hS_ne0 : (∑ ω : (Fin n → Bool) × (Fin m → Bool),
      (μ ω).toReal * (boolSign (ω.1 i) * ∏ j ∈ S, boolSign (augmentWord (C ω.1) ω.2 j))) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hS_ge
    linarith [show 0 < ε / (2 : ℝ) ^ 2 / 2 by positivity]
  have hS_lt_m : ∀ j ∈ S, j.1 < m := by
    intro j₀ hj₀
    by_contra hnot
    have hm_le : m ≤ j₀.1 := Nat.le_of_not_lt hnot
    let j₀' : Fin m := ⟨j₀.1 - m, by omega⟩
    let eFlip : ((Fin n → Bool) × (Fin m → Bool)) ≃ ((Fin n → Bool) × (Fin m → Bool)) :=
      Equiv.prodCongr (Equiv.refl _) (flipCoordEquiv j₀')
    have hneg : (∑ ω : (Fin n → Bool) × (Fin m → Bool),
        (μ ω).toReal * (boolSign (ω.1 i) * ∏ j ∈ S, boolSign (augmentWord (C ω.1) ω.2 j))) =
        -∑ ω : (Fin n → Bool) × (Fin m → Bool),
          (μ ω).toReal * (boolSign (ω.1 i) * ∏ j ∈ S, boolSign (augmentWord (C ω.1) ω.2 j)) := by
      conv_lhs => rw [← Equiv.sum_comp eFlip]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hμ_eq : (μ (eFlip ω)).toReal = (μ ω).toReal := by
        rcases ω with ⟨x, pad⟩
        change (msgPadPMF n μPad (x, flipCoordEquiv j₀' pad)).toReal =
          (msgPadPMF n μPad (x, pad)).toReal
        simp only [msgPadPMF_toReal, μPad, uniformFintype_apply]
      have hprod_eq : (∏ j ∈ S, boolSign (augmentWord (C ω.1) (flipCoord j₀' ω.2) j)) =
          -∏ j ∈ S, boolSign (augmentWord (C ω.1) ω.2 j) := by
        rw [← Finset.mul_prod_erase S _ hj₀, ← Finset.mul_prod_erase S _ hj₀]
        have hj₀_eq : augmentWord (C ω.1) (flipCoord j₀' ω.2) j₀ =
            !(augmentWord (C ω.1) ω.2 j₀) := by
          rw [augmentWord_right _ _ hm_le, augmentWord_right _ _ hm_le]; simp [j₀']
        have hrest : (∏ j ∈ S.erase j₀, boolSign (augmentWord (C ω.1) (flipCoord j₀' ω.2) j)) =
            ∏ j ∈ S.erase j₀, boolSign (augmentWord (C ω.1) ω.2 j) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          by_cases hjm : j.1 < m
          · rw [augmentWord_left _ _ hjm, augmentWord_left _ _ hjm]
          · have hmj : m ≤ j.1 := Nat.le_of_not_lt hjm
            rw [augmentWord_right _ _ hmj, augmentWord_right _ _ hmj]
            have hne' : (⟨j.1 - m, by omega⟩ : Fin m) ≠ j₀' := fun heq ↦
              hne (Fin.ext (by have := congrArg Fin.val heq; dsimp only [j₀'] at this; omega))
            rw [flipCoord_ne hne']
        rw [hj₀_eq, boolSign_not, hrest]; ring
      change (μ (eFlip ω)).toReal *
          (boolSign (ω.1 i) * ∏ j ∈ S, boolSign (augmentWord (C ω.1) (flipCoord j₀' ω.2) j)) = _
      rw [hμ_eq, hprod_eq]; ring
    exact hS_ne0 (by linarith)
  have hx_sum : (∑ x : Fin n → Bool, boolSign (x i) *
      ∏ j ∈ S, boolSign (if h : j.1 < m then C x ⟨j.1, h⟩ else false)) ≠ 0 := by
    intro h0
    apply hS_ne0
    have hμ_val : ∀ x pad, (μ (x, pad)).toReal = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ :=
      fun x pad ↦ by simp [μ, msgPadPMF_toReal, μPad]
    have hrew : (∑ ω : (Fin n → Bool) × (Fin m → Bool), (μ ω).toReal *
        (boolSign (ω.1 i) * ∏ j ∈ S, boolSign (augmentWord (C ω.1) ω.2 j))) =
        ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → Bool, boolSign (x i) *
          ∏ j ∈ S, boolSign (if h : j.1 < m then C x ⟨j.1, h⟩ else false)) := by
      rw [Fintype.sum_prod_type]
      have hpad_const : ∀ x : Fin n → Bool,
          (∑ pad : Fin m → Bool, (μ (x, pad)).toReal *
            (boolSign (x i) * ∏ j ∈ S, boolSign (augmentWord (C x) pad j))) =
          ((2 : ℝ) ^ n)⁻¹ * (boolSign (x i) *
            ∏ j ∈ S, boolSign (if h : j.1 < m then C x ⟨j.1, h⟩ else false)) := fun x ↦ by
        have hterm : ∀ pad : Fin m → Bool,
            (μ (x, pad)).toReal *
              (boolSign (x i) * ∏ j ∈ S, boolSign (augmentWord (C x) pad j)) =
            ((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * (boolSign (x i) *
              ∏ j ∈ S, boolSign (if h : j.1 < m then C x ⟨j.1, h⟩ else false))) := fun pad ↦ by
          have hp : (∏ j ∈ S, boolSign (augmentWord (C x) pad j)) =
              ∏ j ∈ S, boolSign (if h : j.1 < m then C x ⟨j.1, h⟩ else false) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hjm := hS_lt_m j hj
            rw [augmentWord_left _ _ hjm]
            simp only [hjm, ↓reduceDIte]
          rw [hμ_val, hp]; ring
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
          mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ m) ≠ 0), one_mul]
      simp_rw [hpad_const, ← Finset.mul_sum]
    rw [hrew, h0, mul_zero]
  let eZ : (Fin n → ZMod 2) ≃ (Fin n → Bool) := Equiv.piCongrRight fun _ ↦ boolEquivZMod2.symm
  let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u ↦ u i + ∑ j ∈ S, if h : j.1 < m then L u ⟨j.1, h⟩ else 0
      map_add' := fun u₁ u₂ ↦ by
        simp only [Pi.add_apply, map_add]
        have hsum_eq : (∑ j ∈ S, if h : j.1 < m then L u₁ ⟨j.1, h⟩ + L u₂ ⟨j.1, h⟩ else 0) =
            (∑ j ∈ S, if h : j.1 < m then L u₁ ⟨j.1, h⟩ else 0) +
              (∑ j ∈ S, if h : j.1 < m then L u₂ ⟨j.1, h⟩ else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        rw [hsum_eq]; ring
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp }
  let c_b : ZMod 2 := ∑ j ∈ S, if h : j.1 < m then b ⟨j.1, h⟩ else 0
  have hz_sum : (∑ u : Fin n → ZMod 2, zMod2Sign (ψ u)) ≠ 0 := by
    intro h0
    apply hx_sum
    rw [← Equiv.sum_comp eZ]
    have hrew : (∑ u : Fin n → ZMod 2, boolSign (eZ u i) *
        ∏ j ∈ S, boolSign (if h : j.1 < m then C (eZ u) ⟨j.1, h⟩ else false)) =
        zMod2Sign c_b * ∑ u : Fin n → ZMod 2, zMod2Sign (ψ u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h1 : boolSign (eZ u i) = zMod2Sign (u i) := boolSign_symm_eq_zMod2Sign (u i)
      have hvec : vecToZMod2 (eZ u) = u := by
        ext r; simp [eZ, vecToZMod2_apply]
      have hprod : (∏ j ∈ S, boolSign (if h : j.1 < m then C (eZ u) ⟨j.1, h⟩ else false)) =
          ∏ j ∈ S, zMod2Sign (if h : j.1 < m then L u ⟨j.1, h⟩ + b ⟨j.1, h⟩ else 0) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjm := hS_lt_m j hj
        simp only [hjm, ↓reduceDIte]
        have hC_eq := congrFun (hC (eZ u)) ⟨j.1, hjm⟩
        rw [hvec, vecToZMod2_apply, Pi.add_apply] at hC_eq
        rw [← hC_eq, ← boolSign_symm_eq_zMod2Sign, Equiv.symm_apply_apply]
      rw [h1, hprod, prod_zMod2Sign_eq]
      have hsplit : (∑ j ∈ S, if h : j.1 < m then L u ⟨j.1, h⟩ + b ⟨j.1, h⟩ else 0) =
          (∑ j ∈ S, if h : j.1 < m then L u ⟨j.1, h⟩ else 0) + c_b := by
        dsimp only [c_b]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hsplit, ← zMod2Sign_add, ← zMod2Sign_add]
      congr 1
      change u i + ((∑ j ∈ S, if h : j.1 < m then L u ⟨j.1, h⟩ else 0) + c_b) =
        c_b + (u i + ∑ j ∈ S, if h : j.1 < m then L u ⟨j.1, h⟩ else 0)
      ring
    rw [hrew, h0, mul_zero]
  have hψ0 : ψ = 0 := sum_zMod2Sign_linear_ne_zero ψ hz_sum
  have hψ_eval : ∀ u : Fin n → ZMod 2,
      u i + ∑ j ∈ S, (if h : j.1 < m then L u ⟨j.1, h⟩ else 0) = 0 :=
    fun u ↦ congrArg (fun f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 ↦ f u) hψ0
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := hψ_eval (Pi.single i 1)
    rw [hemp, Finset.sum_empty, Pi.single_eq_same, add_zero] at h1
    exact one_ne_zero h1
  let k := twoQueryPairStart Q
  let ℓ := twoQueryPairEnd Q
  have hQ_pair : Q.1 = {k, ℓ} := twoQueryPair_eq_pair Q
  have hkl_lt : k < ℓ := twoQueryPairStart_lt_end Q
  have hk_ne_ℓ : k ≠ ℓ := hkl_lt.ne
  by_cases hkS : k ∈ S <;> by_cases hℓS : ℓ ∈ S
  · have hS_eq : S = {k, ℓ} := by
      ext j; rw [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hj ↦ by have := hQ_pair ▸ hSQ hj; simpa using this,
        fun h ↦ h.elim (fun h1 ↦ h1 ▸ hkS) (fun h2 ↦ h2 ▸ hℓS)⟩
    have hk_lt := hS_lt_m k hkS
    have hℓ_lt := hS_lt_m ℓ hℓS
    refine Or.inr (Or.inr ⟨hk_lt, hℓ_lt, fun u ↦ ?_⟩)
    have h1 := hψ_eval u
    rw [hS_eq, Finset.sum_pair hk_ne_ℓ] at h1
    simp only [hk_lt, hℓ_lt, ↓reduceDIte] at h1
    exact (zMod2_add_eq_zero_iff (u i) _).mp h1
  · have hS_eq : S = {k} := by
      ext j; rw [Finset.mem_singleton]
      exact ⟨fun hj ↦ by
        have := hQ_pair ▸ hSQ hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_right fun h ↦ hℓS (h ▸ hj), fun h ↦ h ▸ hkS⟩
    have hk_lt := hS_lt_m k hkS
    refine Or.inl ⟨hk_lt, fun u ↦ ?_⟩
    have h1 := hψ_eval u
    rw [hS_eq, Finset.sum_singleton] at h1
    simp only [hk_lt, ↓reduceDIte] at h1
    exact (zMod2_add_eq_zero_iff (u i) _).mp h1
  · have hS_eq : S = {ℓ} := by
      ext j; rw [Finset.mem_singleton]
      exact ⟨fun hj ↦ by
        have := hQ_pair ▸ hSQ hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left fun h ↦ hkS (h ▸ hj), fun h ↦ h ▸ hℓS⟩
    have hℓ_lt := hS_lt_m ℓ hℓS
    refine Or.inr (Or.inl ⟨hℓ_lt, fun u ↦ ?_⟩)
    have h1 := hψ_eval u
    rw [hS_eq, Finset.sum_singleton] at h1
    simp only [hℓ_lt, ↓reduceDIte] at h1
    exact (zMod2_add_eq_zero_iff (u i) _).mp h1
  · exfalso
    obtain ⟨j, hj⟩ := hS_ne
    have := hQ_pair ▸ hSQ hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim (fun h ↦ hkS (h ▸ hj)) (fun h ↦ hℓS (h ▸ hj))

/-! ### Case (a) and Case (b) bounds from Claim 1 -/

private theorem card_ico_one_ceil_lt {B : ℝ} (hB : 0 < B) :
    ((Finset.Ico 1 (Nat.ceil B)).card : ℝ) < B := by
  rw [Nat.card_Ico]
  have hceil_pos : 1 ≤ Nat.ceil B := Nat.ceil_pos.mpr hB
  have hlt := Nat.ceil_lt_add_one hB.le
  rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  linarith

private theorem linear_case_a_start {n m : ℕ} {δ ε : ℝ} (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (j : Fin n → Fin (twoQueryNumStrips m ε))
    (A₁ : Fin n → Finset {Q : Finset (Fin (2 * m)) // Q.card = 2})
    (hA₁_sub : ∀ i Q, Q ∈ A₁ i →
      Q ∈ twoQueryStrip m (twoQueryGapConst ε) (j i).1 ∧
      ∃ hk : (twoQueryPairStart Q).1 < m,
        ∀ u : Fin n → ZMod 2, L u ⟨(twoQueryPairStart Q).1, hk⟩ = u i)
    (I₁ : Finset (Fin n))
    (hI₁_card : (n : ℝ) / 4 ≤ (I₁.card : ℝ))
    (hI₁_mem : ∀ i ∈ I₁,
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ ((j i).1 + 1) / 4 ≤
        ((A₁ i).card : ℝ)) :
    (n : ℝ) ≤ 16 / twoQueryGamma δ ε := by
  classical
  let c := twoQueryGapConst ε
  let γ := twoQueryGamma δ ε
  have hc1 : 1 < c := one_lt_twoQueryGapConst hε0 hε1
  have hγ_pos : 0 < γ := twoQueryGamma_pos hδ0 hε0 hε1
  let V (i : Fin n) : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦ ∀ u : Fin n → ZMod 2, L u k = u i
  have hV_disj : ∀ i₁ ∈ I₁, ∀ i₂ ∈ I₁, i₁ ≠ i₂ → Disjoint (V i₁) (V i₂) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    rw [Finset.mem_filter] at hk1 hk2
    have h1 := hk1.2 (Pi.single i₁ 1)
    have h2 := hk2.2 (Pi.single i₁ 1)
    rw [Pi.single_eq_same] at h1
    rw [Pi.single_eq_of_ne hne.symm] at h2
    exact one_ne_zero (h1.symm.trans h2)
  have hV_card : ∀ i ∈ I₁, γ * (m : ℝ) / 4 ≤ ((V i).card : ℝ) := by
    intro i hi
    let cpow : ℝ := c ^ ((j i).1 + 1)
    have hcpow_pos : 0 < cpow := pow_pos (by linarith) _
    have hcov : A₁ i ⊆ (V i).biUnion fun k : Fin m ↦
        Finset.univ.filter fun Q : {Q : Finset (Fin (2 * m)) // Q.card = 2} ↦
          twoQueryPairStart Q = ⟨k.1, by omega⟩ ∧ (twoQueryPairGap Q : ℝ) < cpow := by
      intro Q hQ
      obtain ⟨hstrip, hk, hL⟩ := hA₁_sub i Q hQ
      rw [mem_twoQueryStrip_iff] at hstrip
      refine Finset.mem_biUnion.mpr ⟨⟨(twoQueryPairStart Q).1, hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl, hstrip.2⟩⟩
    have hcard_le : ((A₁ i).card : ℝ) ≤ ((V i).card : ℝ) * cpow := by
      calc
        ((A₁ i).card : ℝ)
          ≤ ∑ k ∈ V i,
              ((Finset.univ.filter fun Q : {Q : Finset (Fin (2 * m)) // Q.card = 2} ↦
                twoQueryPairStart Q = ⟨k.1, by omega⟩ ∧
                  (twoQueryPairGap Q : ℝ) < cpow).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ V i, cpow :=
            Finset.sum_le_sum fun k _ ↦ card_filter_pairStart_eq_le ⟨k.1, by omega⟩ hcpow_pos
        _ = ((V i).card : ℝ) * cpow := by simp [nsmul_eq_mul]
    have hmul : (γ * (m : ℝ) / 4) * cpow ≤ ((V i).card : ℝ) * cpow :=
      (by linarith [hI₁_mem i hi] : (γ * (m : ℝ) / 4) * cpow ≤ ((A₁ i).card : ℝ)).trans hcard_le
    exact le_of_mul_le_mul_right hmul hcpow_pos
  have hsum_V : (n : ℝ) / 4 * (γ * (m : ℝ) / 4) ≤ (m : ℝ) := by
    calc
      (n : ℝ) / 4 * (γ * (m : ℝ) / 4)
        ≤ (I₁.card : ℝ) * (γ * (m : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hI₁_card (by positivity)
      _ = ∑ _i ∈ I₁, γ * (m : ℝ) / 4 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ I₁, ((V i).card : ℝ) := Finset.sum_le_sum fun i hi ↦ hV_card i hi
      _ = ((I₁.biUnion V).card : ℝ) := by
          have hdisj : ∀ i₁ ∈ I₁, ∀ i₂ ∈ I₁, i₁ ≠ i₂ → Disjoint (V i₁) (V i₂) := hV_disj
          exact_mod_cast (Finset.card_biUnion hdisj).symm
      _ ≤ (m : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (I₁.biUnion V)).trans_eq (Fintype.card_fin m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [le_div_iff₀ hγ_pos]
  nlinarith only [hsum_V, hm_pos]

private theorem linear_case_a_end {n m : ℕ} {δ ε : ℝ} (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (j : Fin n → Fin (twoQueryNumStrips m ε))
    (A₂ : Fin n → Finset {Q : Finset (Fin (2 * m)) // Q.card = 2})
    (hA₂_sub : ∀ i Q, Q ∈ A₂ i →
      Q ∈ twoQueryStrip m (twoQueryGapConst ε) (j i).1 ∧
      ∃ hℓ : (twoQueryPairEnd Q).1 < m,
        ∀ u : Fin n → ZMod 2, L u ⟨(twoQueryPairEnd Q).1, hℓ⟩ = u i)
    (I₂ : Finset (Fin n))
    (hI₂_card : (n : ℝ) / 4 ≤ (I₂.card : ℝ))
    (hI₂_mem : ∀ i ∈ I₂,
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ ((j i).1 + 1) / 4 ≤
        ((A₂ i).card : ℝ)) :
    (n : ℝ) ≤ 16 / twoQueryGamma δ ε := by
  classical
  let c := twoQueryGapConst ε
  let γ := twoQueryGamma δ ε
  have hc1 : 1 < c := one_lt_twoQueryGapConst hε0 hε1
  have hγ_pos : 0 < γ := twoQueryGamma_pos hδ0 hε0 hε1
  let V (i : Fin n) : Finset (Fin m) :=
    Finset.univ.filter fun ℓ : Fin m ↦ ∀ u : Fin n → ZMod 2, L u ℓ = u i
  have hV_disj : ∀ i₁ ∈ I₂, ∀ i₂ ∈ I₂, i₁ ≠ i₂ → Disjoint (V i₁) (V i₂) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ ?_
    rw [Finset.mem_filter] at h1 h2
    have e1 := h1.2 (Pi.single i₁ 1)
    have e2 := h2.2 (Pi.single i₁ 1)
    rw [Pi.single_eq_same] at e1
    rw [Pi.single_eq_of_ne hne.symm] at e2
    exact one_ne_zero (e1.symm.trans e2)
  have hV_card : ∀ i ∈ I₂, γ * (m : ℝ) / 4 ≤ ((V i).card : ℝ) := by
    intro i hi
    let cpow : ℝ := c ^ ((j i).1 + 1)
    have hcpow_pos : 0 < cpow := pow_pos (by linarith) _
    have hcov : A₂ i ⊆ (V i).biUnion fun ℓ : Fin m ↦
        Finset.univ.filter fun Q : {Q : Finset (Fin (2 * m)) // Q.card = 2} ↦
          twoQueryPairEnd Q = ⟨ℓ.1, by omega⟩ ∧ (twoQueryPairGap Q : ℝ) < cpow := by
      intro Q hQ
      obtain ⟨hstrip, hℓ, hL⟩ := hA₂_sub i Q hQ
      rw [mem_twoQueryStrip_iff] at hstrip
      refine Finset.mem_biUnion.mpr ⟨⟨(twoQueryPairEnd Q).1, hℓ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl, hstrip.2⟩⟩
    have hcard_le : ((A₂ i).card : ℝ) ≤ ((V i).card : ℝ) * cpow := by
      calc
        ((A₂ i).card : ℝ)
          ≤ ∑ ℓ ∈ V i, ((Finset.univ.filter fun Q : {Q : Finset (Fin (2 * m)) // Q.card = 2} ↦
              twoQueryPairEnd Q = ⟨ℓ.1, by omega⟩ ∧ (twoQueryPairGap Q : ℝ) < cpow).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _ℓ ∈ V i, cpow :=
            Finset.sum_le_sum fun ℓ _ ↦ card_filter_pairEnd_eq_le ⟨ℓ.1, by omega⟩ hcpow_pos
        _ = ((V i).card : ℝ) * cpow := by simp [nsmul_eq_mul]
    have hmul : (γ * (m : ℝ) / 4) * cpow ≤ ((V i).card : ℝ) * cpow :=
      (by linarith [hI₂_mem i hi] : (γ * (m : ℝ) / 4) * cpow ≤ ((A₂ i).card : ℝ)).trans hcard_le
    exact le_of_mul_le_mul_right hmul hcpow_pos
  have hsum_V : (n : ℝ) / 4 * (γ * (m : ℝ) / 4) ≤ (m : ℝ) := by
    calc
      (n : ℝ) / 4 * (γ * (m : ℝ) / 4)
        ≤ (I₂.card : ℝ) * (γ * (m : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hI₂_card (by positivity)
      _ = ∑ _i ∈ I₂, γ * (m : ℝ) / 4 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ I₂, ((V i).card : ℝ) := Finset.sum_le_sum fun i hi ↦ hV_card i hi
      _ = ((I₂.biUnion V).card : ℝ) := by
          have hdisj : ∀ i₁ ∈ I₂, ∀ i₂ ∈ I₂, i₁ ≠ i₂ → Disjoint (V i₁) (V i₂) := hV_disj
          exact_mod_cast (Finset.card_biUnion hdisj).symm
      _ ≤ (m : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (I₂.biUnion V)).trans_eq (Fintype.card_fin m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [le_div_iff₀ hγ_pos]
  nlinarith only [hsum_V, hm_pos]

private theorem sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    ∑ a ∈ s, (t.filter fun b ↦ p a b).card =
      ∑ b ∈ t, (s.filter fun a ↦ p a b).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

private theorem linear_case_b {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (j : Fin n → Fin (twoQueryNumStrips m ε))
    (A₃ : Fin n → Finset {Q : Finset (Fin (2 * m)) // Q.card = 2})
    (hA₃_sub : ∀ i Q, Q ∈ A₃ i →
      Q ∈ twoQueryStrip m (twoQueryGapConst ε) (j i).1 ∧
      ∃ (hk : (twoQueryPairStart Q).1 < m) (hℓ : (twoQueryPairEnd Q).1 < m),
        ∀ u : Fin n → ZMod 2,
          L u ⟨(twoQueryPairStart Q).1, hk⟩ + L u ⟨(twoQueryPairEnd Q).1, hℓ⟩ = u i)
    (I₃ : Finset (Fin n))
    (hI₃_card : (n : ℝ) / 2 ≤ (I₃.card : ℝ))
    (hI₃_mem : ∀ i ∈ I₃,
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ ((j i).1 + 1) / 2 ≤
        ((A₃ i).card : ℝ)) :
    (n : ℝ) ≤ 6144 / twoQueryGamma δ ε ^ 4 := by
  classical
  let c := twoQueryGapConst ε
  let γ := twoQueryGamma δ ε
  have hc1 : 1 < c := one_lt_twoQueryGapConst hε0 hε1
  have hγ_pos : 0 < γ := twoQueryGamma_pos hδ0 hε0 hε1
  let n' := I₃.card
  have hn'_pos : 0 < n' := by
    have : (0 : ℝ) < (n' : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) / 2 := by positivity
      linarith [hI₃_card]
    exact_mod_cast this
  let key (i : Fin n) : ℕ := (j i).1 * n + i.1
  have hkey_inj : Function.Injective key := fun i₁ i₂ h ↦ by
    have h1 : i₁.1 < n := i₁.2; have h2 : i₂.1 < n := i₂.2
    dsimp only [key] at h
    have hj_eq : (j i₁).1 = (j i₂).1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : ((j i₁).1 + 1) * n ≤ (j i₂).1 * n := Nat.mul_le_mul_right n hlt
        nlinarith only [hle, h1, h2, h]
      · have hle : ((j i₂).1 + 1) * n ≤ (j i₁).1 * n := Nat.mul_le_mul_right n hlt
        nlinarith only [hle, h1, h2, h]
    exact Fin.ext (by nlinarith only [hj_eq, h])
  have hkey_mono : ∀ i₁ i₂ : Fin n, key i₁ ≤ key i₂ → (j i₁).1 ≤ (j i₂).1 := by
    intro i₁ i₂ hle
    by_contra hgt
    have hlt : (j i₂).1 + 1 ≤ (j i₁).1 := Nat.lt_of_not_ge hgt
    have hm_mul := Nat.mul_le_mul_right n hlt
    have h1 : i₁.1 < n := i₁.2; have h2 : i₂.1 < n := i₂.2
    dsimp only [key] at hle
    nlinarith only [hm_mul, h1, h2, hle]
  let S_key := I₃.image key
  have hS_key_card : S_key.card = n' := Finset.card_image_of_injective I₃ hkey_inj
  let emb : Fin n' ↪o ℕ := S_key.orderEmbOfFin hS_key_card
  have hex_ι : ∀ r : Fin n', ∃ i ∈ I₃, key i = emb r := fun r ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem S_key hS_key_card r)
  let ι : Fin n' → Fin n := fun r ↦ Classical.choose (hex_ι r)
  have hι_mem : ∀ r : Fin n', ι r ∈ I₃ := fun r ↦ (Classical.choose_spec (hex_ι r)).1
  have hι_key : ∀ r : Fin n', key (ι r) = emb r := fun r ↦ (Classical.choose_spec (hex_ι r)).2
  have hι_inj : Function.Injective ι := fun r₁ r₂ h ↦ by
    apply emb.injective
    rw [← hι_key r₁, ← hι_key r₂, h]
  have hι_mono : ∀ r₁ r₂ : Fin n', r₁ ≤ r₂ → (j (ι r₁)).1 ≤ (j (ι r₂)).1 := fun r₁ r₂ hle ↦
    hkey_mono _ _ (by rw [hι_key r₁, hι_key r₂]; exact emb.monotone hle)
  have hm0 : 0 < m := by omega
  let embPair (Q : {Q : Finset (Fin (2 * m)) // Q.card = 2}) : Fin m × Fin m :=
    (⟨(twoQueryPairStart Q).1 % m, Nat.mod_lt _ hm0⟩,
     ⟨(twoQueryPairEnd Q).1 % m, Nat.mod_lt _ hm0⟩)
  let Q_r (r : Fin n') : Finset (Fin m × Fin m) := (A₃ (ι r)).image embPair
  have hQ_r_prop : ∀ r (p : Fin m × Fin m), p ∈ Q_r r →
      p.1 < p.2 ∧ ((p.2.1 : ℝ) - (p.1.1 : ℝ)) < c ^ ((j (ι r)).1 + 1) ∧
        ∀ u : Fin n → ZMod 2, L u p.1 + L u p.2 = u (ι r) := by
    intro r p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨Q, hQ, rfl⟩
    obtain ⟨hstrip, hk, hℓ, hL⟩ := hA₃_sub (ι r) Q hQ
    rw [mem_twoQueryStrip_iff] at hstrip
    have hp1_eq : (⟨(twoQueryPairStart Q).1 % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(twoQueryPairStart Q).1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    have hp2_eq : (⟨(twoQueryPairEnd Q).1 % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(twoQueryPairEnd Q).1, hℓ⟩ := Fin.ext (Nat.mod_eq_of_lt hℓ)
    have hlt_Q := twoQueryPairStart_lt_end Q
    have hgap_eq := twoQueryPairGap_eq_sub Q
    dsimp only [embPair]
    rw [hp1_eq, hp2_eq]
    refine ⟨Fin.mk_lt_mk.mpr hlt_Q, ?_, hL⟩
    have hsub : ((twoQueryPairEnd Q).1 : ℝ) - ((twoQueryPairStart Q).1 : ℝ) =
        (twoQueryPairGap Q : ℝ) := by
      have h1 : (twoQueryPairStart Q).1 < (twoQueryPairEnd Q).1 := hlt_Q
      rw [hgap_eq, Nat.cast_sub h1.le]
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hℓ]
    linarith [hstrip.2]
  have hQ_r_card : ∀ r : Fin n',
      γ * (m : ℝ) * c ^ ((j (ι r)).1 + 1) / 2 ≤ ((Q_r r).card : ℝ) := by
    intro r
    have hinjOn : Set.InjOn embPair (A₃ (ι r) : Set _) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      obtain ⟨_, hk1, hℓ1, _⟩ := hA₃_sub (ι r) Q₁ (Finset.mem_coe.mp hQ₁)
      obtain ⟨_, hk2, hℓ2, _⟩ := hA₃_sub (ι r) Q₂ (Finset.mem_coe.mp hQ₂)
      apply twoQueryPair_injective
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · have e1 := congrArg (fun p : Fin m × Fin m ↦ p.1.1) heq
        dsimp only [embPair] at e1
        rwa [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at e1
      · have e2 := congrArg (fun p : Fin m × Fin m ↦ p.2.1) heq
        dsimp only [embPair] at e2
        rwa [Nat.mod_eq_of_lt hℓ1, Nat.mod_eq_of_lt hℓ2] at e2
    rw [Finset.card_image_of_injOn hinjOn]
    exact hI₃_mem (ι r) (hι_mem r)
  have hleft_deg_le : ∀ (r : Fin n') (k : Fin m),
      ((Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r).card : ℝ) ≤
        c ^ ((j (ι r)).1 + 1) := by
    intro r k
    let cpow := c ^ ((j (ι r)).1 + 1)
    have hcpow_pos : 0 < cpow := pow_pos (by linarith) _
    let s := Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r
    have hinj : Set.InjOn (fun ℓ : Fin m ↦ ℓ.1 - k.1) (s : Set (Fin m)) := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hℓ₁ hℓ₂
      have h1 : k.1 < ℓ₁.1 := (hQ_r_prop r (k, ℓ₁) hℓ₁.2).1
      have h2 : k.1 < ℓ₂.1 := (hQ_r_prop r (k, ℓ₂) hℓ₂.2).1
      dsimp only at heq; exact Fin.ext (by omega)
    have hsub : s.image (fun ℓ : Fin m ↦ ℓ.1 - k.1) ⊆ Finset.Ico 1 (Nat.ceil cpow) := by
      intro d hd
      rw [Finset.mem_image] at hd
      rcases hd with ⟨ℓ, hℓ, rfl⟩
      rw [Finset.mem_filter] at hℓ
      obtain ⟨hlt, hgap, _⟩ := hQ_r_prop r (k, ℓ) hℓ.2
      have hkℓ : k.1 < ℓ.1 := hlt
      have hcast : ((ℓ.1 - k.1 : ℕ) : ℝ) < cpow := by rw [Nat.cast_sub hkℓ.le]; exact hgap
      exact Finset.mem_Ico.mpr ⟨by omega, Nat.lt_ceil.mpr hcast⟩
    have hle_ico : (s.card : ℝ) ≤ ((Finset.Ico 1 (Nat.ceil cpow)).card : ℝ) := by
      exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
    exact hle_ico.trans (card_ico_one_ceil_lt hcpow_pos).le
  have hright_deg_le : ∀ (r : Fin n') (ℓ : Fin m),
      ((Finset.univ.filter fun k : Fin m ↦ (k, ℓ) ∈ Q_r r).card : ℝ) ≤
        c ^ ((j (ι r)).1 + 1) := by
    intro r ℓ
    let cpow := c ^ ((j (ι r)).1 + 1)
    have hcpow_pos : 0 < cpow := pow_pos (by linarith) _
    let s := Finset.univ.filter fun k : Fin m ↦ (k, ℓ) ∈ Q_r r
    have hinj : Set.InjOn (fun k : Fin m ↦ ℓ.1 - k.1) (s : Set (Fin m)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      have h1 : k₁.1 < ℓ.1 := (hQ_r_prop r (k₁, ℓ) hk₁.2).1
      have h2 : k₂.1 < ℓ.1 := (hQ_r_prop r (k₂, ℓ) hk₂.2).1
      dsimp only at heq; exact Fin.ext (by omega)
    have hsub : s.image (fun k : Fin m ↦ ℓ.1 - k.1) ⊆ Finset.Ico 1 (Nat.ceil cpow) := by
      intro d hd
      rw [Finset.mem_image] at hd
      rcases hd with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter] at hk
      obtain ⟨hlt, hgap, _⟩ := hQ_r_prop r (k, ℓ) hk.2
      have hkℓ : k.1 < ℓ.1 := hlt
      have hcast : ((ℓ.1 - k.1 : ℕ) : ℝ) < cpow := by rw [Nat.cast_sub hkℓ.le]; exact hgap
      exact Finset.mem_Ico.mpr ⟨by omega, Nat.lt_ceil.mpr hcast⟩
    have hle_ico : (s.card : ℝ) ≤ ((Finset.Ico 1 (Nat.ceil cpow)).card : ℝ) := by
      exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
    exact hle_ico.trans (card_ico_one_ceil_lt hcpow_pos).le
  let S_left (r : Fin n') : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦
      γ * c ^ ((j (ι r)).1 + 1) / 4 ≤
        ((Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r).card : ℝ)
  have hS_left_card : ∀ r : Fin n', γ * (m : ℝ) / 4 ≤ ((S_left r).card : ℝ) := by
    intro r
    let cpow := c ^ ((j (ι r)).1 + 1)
    have hcpow_pos : 0 < cpow := pow_pos (by linarith) _
    have hpart : ((Q_r r).card : ℝ) =
        ∑ k : Fin m, ((Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r).card : ℝ) := by
      have hcard_eq : (Q_r r).card =
          ∑ k : Fin m, (Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r).card := by
        have hbi : Q_r r = (Finset.univ : Finset (Fin m)).biUnion fun k ↦
            (Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r).map
              ⟨fun ℓ ↦ (k, ℓ), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
          ext ⟨k, ℓ⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
            true_and]
          exact ⟨fun h ↦ ⟨k, ℓ, h, rfl⟩,
            fun ⟨a, b, hab, heq⟩ ↦ by
              change (a, b) = (k, ℓ) at heq
              rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact hab⟩
        nth_rw 1 [hbi]
        rw [Finset.card_biUnion]
        · simp only [Finset.card_map]
        · intro k₁ _ k₂ _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 ↦ hne ?_
          rw [Finset.mem_map] at h1 h2
          rcases h1 with ⟨ℓ₁, _, h1⟩; rcases h2 with ⟨ℓ₂, _, h2⟩
          change (k₁, ℓ₁) = p at h1; change (k₂, ℓ₂) = p at h2
          exact (Prod.ext_iff.mp (h1.trans h2.symm)).1
      rw [hcard_eq, Nat.cast_sum]
    have hsum_le : ((Q_r r).card : ℝ) ≤
        ((S_left r).card : ℝ) * cpow + (m : ℝ) * (γ * cpow / 4) := by
      rw [hpart, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∈ S_left r)]
      have h1 : (∑ k ∈ Finset.univ.filter (fun k ↦ k ∈ S_left r),
          ((Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r).card : ℝ)) ≤
          ((S_left r).card : ℝ) * cpow := by
        calc
          _ ≤ ∑ _k ∈ Finset.univ.filter (fun k ↦ k ∈ S_left r), cpow :=
              Finset.sum_le_sum fun k _ ↦ hleft_deg_le r k
          _ = ((S_left r).card : ℝ) * cpow := by simp [nsmul_eq_mul]
      have h2 : (∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ S_left r),
          ((Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r).card : ℝ)) ≤
          (m : ℝ) * (γ * cpow / 4) := by
        calc
          _ ≤ ∑ _k ∈ Finset.univ.filter (fun k ↦ k ∉ S_left r), (γ * cpow / 4) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [Finset.mem_filter] at hk
              have hnot : ¬ γ * cpow / 4 ≤
                  ((Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r).card : ℝ) :=
                fun hle ↦ hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
              exact (lt_of_not_ge hnot).le
          _ ≤ (m : ℝ) * (γ * cpow / 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
                (by positivity)
      linarith
    have hmul : (γ * (m : ℝ) / 4) * cpow ≤ ((S_left r).card : ℝ) * cpow := by
      linarith [hQ_r_card r]
    exact le_of_mul_le_mul_right hmul hcpow_pos
  let η : ℝ := γ / 8
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  let G (k : Fin m) (r : Fin n') : Finset (Fin n') :=
    Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r ∧ k ∈ S_left r'
  let W (k : Fin m) : Finset (Fin n') := Finset.univ.filter fun r : Fin n' ↦ k ∈ S_left r
  let B (k : Fin m) : Finset (Fin n') :=
    Finset.univ.filter fun r : Fin n' ↦ k ∈ S_left r ∧ η * (n' : ℝ) ≤ ((G k r).card : ℝ)
  have hB_ge : ∀ k : Fin m, ((W k).card : ℝ) - η * (n' : ℝ) ≤ ((B k).card : ℝ) := by
    intro k
    let bad := W k \ B k
    have hbad_lt : (bad.card : ℝ) < η * (n' : ℝ) := by
      have hinj : Set.InjOn (fun r ↦ (G k r).card) (bad : Set (Fin n')) := by
        intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hr₁ hr₂
        by_contra hne
        have hlt_sub : ∀ {a b : Fin n'}, a < b → k ∈ S_left b →
            (G k a).card < (G k b).card := fun {a b} hab hbS ↦ by
          refine Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).mpr
              ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hbS⟩, fun h ↦ by
                rw [Finset.mem_filter] at h; exact absurd h.2.1 (not_le.mpr hab)⟩)
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, hx.2.1.trans hab.le, hx.2.2⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hlt_sub hlt hr₂.1.2; omega
        · have := hlt_sub hlt hr₁.1.2; omega
      have hsub : bad.image (fun r ↦ (G k r).card) ⊆ Finset.Ico 1 (Nat.ceil (η * (n' : ℝ))) := by
        intro d hd
        rw [Finset.mem_image] at hd
        rcases hd with ⟨r, hr, rfl⟩
        rcases Finset.mem_sdiff.mp hr with ⟨hrW, hrB⟩
        have hr_S : k ∈ S_left r := (Finset.mem_filter.mp hrW).2
        have hr_mem : r ∈ G k r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hr_S⟩
        have hpos : 1 ≤ (G k r).card := Finset.card_pos.mpr ⟨r, hr_mem⟩
        have hlt : ((G k r).card : ℝ) < η * (n' : ℝ) := by
          by_contra hge
          exact hrB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_S, not_lt.mp hge⟩)
        exact Finset.mem_Ico.mpr ⟨hpos, Nat.lt_ceil.mpr hlt⟩
      have hle_ico : (bad.card : ℝ) ≤ ((Finset.Ico 1 (Nat.ceil (η * (n' : ℝ)))).card : ℝ) := by
        exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
      exact hle_ico.trans_lt (card_ico_one_ceil_lt (by positivity))
    have hB_sub : B k ⊆ W k := fun r hr ↦ by
      rw [Finset.mem_filter] at hr ⊢; exact ⟨Finset.mem_univ _, hr.2.1⟩
    have hcard_eq : (B k).card + bad.card = (W k).card := by
      have hle : (B k).card ≤ (W k).card := Finset.card_le_card hB_sub
      dsimp only [bad]
      rw [Finset.card_sdiff_of_subset hB_sub]
      omega
    have hcard_eqR : ((B k).card : ℝ) + (bad.card : ℝ) = ((W k).card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith
  have hsum_B : η * (m : ℝ) * (n' : ℝ) ≤
      ∑ r : Fin n', ((Finset.univ.filter fun k : Fin m ↦ r ∈ B k).card : ℝ) := by
    have hswap1 : (∑ k : Fin m, ((W k).card : ℝ)) = ∑ r : Fin n', ((S_left r).card : ℝ) := by
      have hbi : (∑ k : Fin m, (W k).card) = ∑ r : Fin n', (S_left r).card := by
        have hs : ∀ r : Fin n',
            (Finset.univ.filter fun k : Fin m ↦ k ∈ S_left r).card = (S_left r).card :=
          fun r ↦ by rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp_rw [← hs]
        exact sum_card_filter_comm Finset.univ Finset.univ (fun k r ↦ k ∈ S_left r)
      exact_mod_cast hbi
    have hswap2 : (∑ k : Fin m, ((B k).card : ℝ)) =
        ∑ r : Fin n', ((Finset.univ.filter fun k : Fin m ↦ r ∈ B k).card : ℝ) := by
      have hbi : (∑ k : Fin m, (B k).card) =
          ∑ r : Fin n', (Finset.univ.filter fun k : Fin m ↦ r ∈ B k).card := by
        have hr : ∀ (k : Fin m) (r : Fin n'), r ∈ B k ↔
            k ∈ S_left r ∧ η * (n' : ℝ) ≤ ((G k r).card : ℝ) := fun k r ↦ by
          dsimp only [B]
          exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
        simp_rw [hr]
        exact sum_card_filter_comm Finset.univ Finset.univ
          (fun k r ↦ k ∈ S_left r ∧ η * (n' : ℝ) ≤ ((G k r).card : ℝ))
      exact_mod_cast hbi
    calc
      η * (m : ℝ) * (n' : ℝ)
        = (n' : ℝ) * (γ * (m : ℝ) / 4) - (m : ℝ) * (η * (n' : ℝ)) := by
          dsimp only [η]; ring
      _ ≤ (∑ _r : Fin n', γ * (m : ℝ) / 4) - (∑ _k : Fin m, η * (n' : ℝ)) := by
          simp [nsmul_eq_mul]
      _ ≤ (∑ r : Fin n', ((S_left r).card : ℝ)) - (∑ _k : Fin m, η * (n' : ℝ)) :=
          sub_le_sub_right (Finset.sum_le_sum fun r _ ↦ hS_left_card r) _
      _ = ∑ k : Fin m, (((W k).card : ℝ) - η * (n' : ℝ)) := by
          rw [← hswap1, ← Finset.sum_sub_distrib]
      _ ≤ ∑ k : Fin m, ((B k).card : ℝ) := Finset.sum_le_sum fun k _ ↦ hB_ge k
      _ = ∑ r : Fin n', ((Finset.univ.filter fun k : Fin m ↦ r ∈ B k).card : ℝ) := hswap2
  have hex_r0 : ∃ r₀ : Fin n',
      η * (m : ℝ) ≤ ((Finset.univ.filter fun k : Fin m ↦ r₀ ∈ B k).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hne : (Finset.univ : Finset (Fin n')).Nonempty := ⟨⟨0, hn'_pos⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun r _ ↦ hnot r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith [hsum_B]
  obtain ⟨r₀, hr₀⟩ := hex_r0
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ r₀ ∈ B k
  have hS_sub : S ⊆ S_left r₀ := fun k hk ↦ by
    rw [Finset.mem_filter] at hk; exact (Finset.mem_filter.mp hk.2).2.1
  have hS_G : ∀ k ∈ S, η * (n' : ℝ) ≤ ((G k r₀).card : ℝ) := fun k hk ↦ by
    rw [Finset.mem_filter] at hk; exact (Finset.mem_filter.mp hk.2).2.2
  let cpow₀ := c ^ ((j (ι r₀)).1 + 1)
  have hcpow₀_pos : 0 < cpow₀ := pow_pos (by linarith) _
  have hS_edges : η * (m : ℝ) * (γ * cpow₀ / 4) ≤
      ∑ ℓ : Fin m, ((S.filter fun k : Fin m ↦ (k, ℓ) ∈ Q_r r₀).card : ℝ) := by
    have hswap : (∑ ℓ : Fin m, ((S.filter fun k : Fin m ↦ (k, ℓ) ∈ Q_r r₀).card : ℝ)) =
        ∑ k ∈ S, ((Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r₀).card : ℝ) := by
      have hbi : ∑ ℓ : Fin m, (S.filter fun k : Fin m ↦ (k, ℓ) ∈ Q_r r₀).card =
          ∑ k ∈ S, (Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r₀).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      exact_mod_cast hbi
    rw [hswap]
    calc
      η * (m : ℝ) * (γ * cpow₀ / 4)
        ≤ (S.card : ℝ) * (γ * cpow₀ / 4) := mul_le_mul_of_nonneg_right hr₀ (by positivity)
      _ = ∑ _k ∈ S, (γ * cpow₀ / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, ((Finset.univ.filter fun ℓ : Fin m ↦ (k, ℓ) ∈ Q_r r₀).card : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hmem := Finset.mem_filter.mp (hS_sub hk)
          exact hmem.2
  have hex_ℓ0 : ∃ ℓ₀ : Fin m,
      η * γ * cpow₀ / 4 ≤ ((S.filter fun k : Fin m ↦ (k, ℓ₀) ∈ Q_r r₀).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun ℓ _ ↦ hnot ℓ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith [hS_edges]
  obtain ⟨ℓ₀, hℓ₀⟩ := hex_ℓ0
  let T : Finset (Fin m) := S.filter fun k : Fin m ↦ (k, ℓ₀) ∈ Q_r r₀
  have hT_sub_S : T ⊆ S := Finset.filter_subset _ _
  let U (r' : Fin n') : Finset (Fin m) := S_left r' ∩ T
  let V (r' : Fin n') : Finset (Fin m) :=
    Finset.univ.filter fun ℓ : Fin m ↦ ∃ k ∈ U r', (k, ℓ) ∈ Q_r r'
  have hV_ge_U : ∀ r' : Fin n', γ * ((U r').card : ℝ) / 4 ≤ ((V r').card : ℝ) := by
    intro r'
    let cpow' := c ^ ((j (ι r')).1 + 1)
    have hcpow'_pos : 0 < cpow' := pow_pos (by linarith) _
    let E' := (U r' ×ˢ V r').filter fun p : Fin m × Fin m ↦ p ∈ Q_r r'
    have hlow_E' : ((U r').card : ℝ) * (γ * cpow' / 4) ≤ (E'.card : ℝ) := by
      have hcard_eq : E'.card = ∑ k ∈ U r', ((V r').filter fun ℓ ↦ (k, ℓ) ∈ Q_r r').card := by
        have hbi : E' = (U r').biUnion fun k ↦
            ((V r').filter fun ℓ ↦ (k, ℓ) ∈ Q_r r').map
              ⟨fun ℓ ↦ (k, ℓ), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
          ext ⟨k, ℓ⟩
          simp only [E', Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
          exact ⟨fun ⟨⟨hk, hℓ⟩, hq⟩ ↦ ⟨k, hk, ℓ, ⟨hℓ, hq⟩, rfl⟩,
            fun ⟨k', hk', ℓ', ⟨hℓ', hq'⟩, heq⟩ ↦ by
              rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact ⟨⟨hk', hℓ'⟩, hq'⟩⟩
        rw [hbi, Finset.card_biUnion]
        · simp only [Finset.card_map]
        · intro k₁ _ k₂ _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 ↦ hne ?_
          rw [Finset.mem_map] at h1 h2
          rcases h1 with ⟨ℓ₁, _, h1⟩; rcases h2 with ⟨ℓ₂, _, h2⟩
          change (k₁, ℓ₁) = p at h1; change (k₂, ℓ₂) = p at h2
          exact (Prod.ext_iff.mp (h1.trans h2.symm)).1
      rw [hcard_eq, Nat.cast_sum]
      calc
        ((U r').card : ℝ) * (γ * cpow' / 4)
          = ∑ _k ∈ U r', (γ * cpow' / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ U r', (((V r').filter fun ℓ ↦ (k, ℓ) ∈ Q_r r').card : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkS := Finset.mem_filter.mp (Finset.mem_inter.mp hk).1
            have hsub_ℓ : Finset.univ.filter (fun ℓ ↦ (k, ℓ) ∈ Q_r r') ⊆
                (V r').filter (fun ℓ ↦ (k, ℓ) ∈ Q_r r') := fun ℓ hℓ ↦ by
              rw [Finset.mem_filter] at hℓ ⊢
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, hk, hℓ.2⟩⟩, hℓ.2⟩
            exact hkS.2.trans (by exact_mod_cast Finset.card_le_card hsub_ℓ)
    have hup_E' : (E'.card : ℝ) ≤ ((V r').card : ℝ) * cpow' := by
      have hcard_eq : E'.card = ∑ ℓ ∈ V r', ((U r').filter fun k ↦ (k, ℓ) ∈ Q_r r').card := by
        have hbi : E' = (V r').biUnion fun ℓ ↦
            ((U r').filter fun k ↦ (k, ℓ) ∈ Q_r r').map
              ⟨fun k ↦ (k, ℓ), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
          ext ⟨k, ℓ⟩
          simp only [E', Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
          exact ⟨fun ⟨⟨hk, hℓ⟩, hq⟩ ↦ ⟨ℓ, hℓ, k, ⟨hk, hq⟩, rfl⟩,
            fun ⟨ℓ', hℓ', k', ⟨hk', hq'⟩, heq⟩ ↦ by
              rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact ⟨⟨hk', hℓ'⟩, hq'⟩⟩
        rw [hbi, Finset.card_biUnion]
        · simp only [Finset.card_map]
        · intro ℓ₁ _ ℓ₂ _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 ↦ hne ?_
          rw [Finset.mem_map] at h1 h2
          rcases h1 with ⟨k₁, _, h1⟩; rcases h2 with ⟨k₂, _, h2⟩
          change (k₁, ℓ₁) = p at h1; change (k₂, ℓ₂) = p at h2
          exact (Prod.ext_iff.mp (h1.trans h2.symm)).2
      rw [hcard_eq, Nat.cast_sum]
      calc
        ∑ ℓ ∈ V r', (((U r').filter fun k ↦ (k, ℓ) ∈ Q_r r').card : ℝ)
          ≤ ∑ ℓ ∈ V r', ((Finset.univ.filter fun k : Fin m ↦ (k, ℓ) ∈ Q_r r').card : ℝ) :=
            Finset.sum_le_sum fun ℓ _ ↦ Nat.cast_le.mpr (Finset.card_le_card (by
              intro k hk; rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, hk.2⟩))
        _ ≤ ∑ _ℓ ∈ V r', cpow' := Finset.sum_le_sum fun ℓ _ ↦ hright_deg_le r' ℓ
        _ = ((V r').card : ℝ) * cpow' := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_right (by linarith) hcpow'_pos
  have hV_disj : ∀ r₁ ≤ r₀, ∀ r₂ ≤ r₀, r₁ ≠ r₂ → Disjoint (V r₁) (V r₂) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ ?_
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨k₁, hk₁, hq1⟩ := h1.2
    obtain ⟨k₂, hk₂, hq2⟩ := h2.2
    have hT1 : (k₁, ℓ₀) ∈ Q_r r₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hk₁).2).2
    have hT2 : (k₂, ℓ₀) ∈ Q_r r₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hk₂).2).2
    let u₀ : Fin n → ZMod 2 := Pi.single (ι r₁) 1
    have e1 := (hQ_r_prop r₁ (k₁, ℓ) hq1).2.2 u₀
    have e2 := (hQ_r_prop r₂ (k₂, ℓ) hq2).2.2 u₀
    have e3 := (hQ_r_prop r₀ (k₁, ℓ₀) hT1).2.2 u₀
    have e4 := (hQ_r_prop r₀ (k₂, ℓ₀) hT2).2.2 u₀
    have hsum : u₀ (ι r₁) + u₀ (ι r₂) = u₀ (ι r₀) + u₀ (ι r₀) := by
      dsimp only at e1 e2 e3 e4
      have h2ℓ : L u₀ ℓ + L u₀ ℓ = 0 := CharTwo.add_self_eq_zero _
      have h2ℓ0 : L u₀ ℓ₀ + L u₀ ℓ₀ = 0 := CharTwo.add_self_eq_zero _
      have h34 : u₀ (ι r₀) + u₀ (ι r₀) = (L u₀ k₁ + L u₀ ℓ₀) + (L u₀ k₂ + L u₀ ℓ₀) := by
        rw [e3, e4]
      rw [← e1, ← e2, h34]
      calc
        L u₀ k₁ + L u₀ ℓ + (L u₀ k₂ + L u₀ ℓ)
          = L u₀ k₁ + L u₀ k₂ + (L u₀ ℓ + L u₀ ℓ) := by ring
        _ = L u₀ k₁ + L u₀ k₂ + (L u₀ ℓ₀ + L u₀ ℓ₀) := by rw [h2ℓ, h2ℓ0]
        _ = L u₀ k₁ + L u₀ ℓ₀ + (L u₀ k₂ + L u₀ ℓ₀) := by ring
    rw [CharTwo.add_self_eq_zero] at hsum
    have hu1 : u₀ (ι r₁) = 1 := Pi.single_eq_same _ _
    have hu2 : u₀ (ι r₂) = 0 := Pi.single_eq_of_ne (fun heq ↦ hne (hι_inj heq).symm) _
    rw [hu1, hu2, add_zero] at hsum
    exact one_ne_zero hsum
  have hV_range : ((Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r₀).biUnion V).card ≤
      2 * Nat.floor cpow₀ + 1 := by
    let K := Nat.floor cpow₀
    have hlt_K : cpow₀ < (K : ℝ) + 1 := Nat.lt_floor_add_one cpow₀
    let I := Finset.Ico (ℓ₀.1 - K) (ℓ₀.1 + K + 1)
    have hsub : ((Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r₀).biUnion V).image Fin.val ⊆ I := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨ℓ, hℓ, rfl⟩
      rw [Finset.mem_biUnion] at hℓ
      rcases hℓ with ⟨r', hr', hℓV⟩
      rw [Finset.mem_filter] at hr' hℓV
      obtain ⟨k, hkU, hqr'⟩ := hℓV.2
      have hT : (k, ℓ₀) ∈ Q_r r₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hkU).2).2
      obtain ⟨hk_lt_ℓ0, hgap0, _⟩ := hQ_r_prop r₀ (k, ℓ₀) hT
      obtain ⟨hk_lt_ℓ, hgap', _⟩ := hQ_r_prop r' (k, ℓ) hqr'
      have hcpow_le : c ^ ((j (ι r')).1 + 1) ≤ cpow₀ :=
        pow_le_pow_right₀ hc1.le (Nat.add_le_add_right (hι_mono r' r₀ hr'.2) 1)
      have h1 : (ℓ₀.1 : ℝ) - (k.1 : ℝ) < (K : ℝ) + 1 := by linarith
      have h2 : (ℓ.1 : ℝ) - (k.1 : ℝ) < (K : ℝ) + 1 := by linarith
      have hkℓ0 : k.1 < ℓ₀.1 := hk_lt_ℓ0
      have hkℓ : k.1 < ℓ.1 := hk_lt_ℓ
      have h1N : ℓ₀.1 - k.1 < K + 1 := by
        exact_mod_cast (show ((ℓ₀.1 - k.1 : ℕ) : ℝ) < (K : ℝ) + 1 by
          rw [Nat.cast_sub hkℓ0.le]; exact h1)
      have h2N : ℓ.1 - k.1 < K + 1 := by
        exact_mod_cast (show ((ℓ.1 - k.1 : ℕ) : ℝ) < (K : ℝ) + 1 by
          rw [Nat.cast_sub hkℓ.le]; exact h2)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    calc
      ((Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r₀).biUnion V).card
        = (((Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r₀).biUnion V).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ I.card := Finset.card_le_card hsub
      _ = ℓ₀.1 + K + 1 - (ℓ₀.1 - K) := Nat.card_Ico _ _
      _ ≤ 2 * K + 1 := by omega
  have hsum_V_ub : (((Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r₀).biUnion V).card : ℝ) ≤
      3 * cpow₀ := by
    have h1 : (((Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r₀).biUnion V).card : ℝ) ≤
        2 * (Nat.floor cpow₀ : ℝ) + 1 := by exact_mod_cast hV_range
    have hfl : (Nat.floor cpow₀ : ℝ) ≤ cpow₀ := Nat.floor_le hcpow₀_pos.le
    have hcpow_ge1 : 1 ≤ cpow₀ := one_le_pow₀ hc1.le
    linarith
  have hsum_U_lb : η ^ 2 * γ * cpow₀ / 4 * (n' : ℝ) ≤
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r' ≤ r₀), ((U r').card : ℝ) := by
    have hswap : (∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r' ≤ r₀), ((U r').card : ℝ)) =
        ∑ k ∈ T, ((G k r₀).card : ℝ) := by
      have hbi : ∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r' ≤ r₀), (U r').card =
          ∑ k ∈ T, (G k r₀).card := by
        have hlhs : ∀ r' : Fin n', (U r').card =
            (T.filter fun k : Fin m ↦ k ∈ S_left r').card := fun r' ↦ by
          dsimp only [U]
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter]
        have hrhs : ∀ k : Fin m, (G k r₀).card =
            ((Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r₀).filter
              fun r' : Fin n' ↦ k ∈ S_left r').card := fun k ↦ by
          dsimp only [G]
          rw [Finset.filter_filter]
        simp_rw [hlhs, hrhs]
        exact sum_card_filter_comm (Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r₀) T
          (fun r' k ↦ k ∈ S_left r')
      exact_mod_cast hbi
    have hT_card : η * γ * cpow₀ / 4 ≤ (T.card : ℝ) := hℓ₀
    rw [hswap]
    calc
      η ^ 2 * γ * cpow₀ / 4 * (n' : ℝ)
        = (η * γ * cpow₀ / 4) * (η * (n' : ℝ)) := by ring
      _ ≤ (T.card : ℝ) * (η * (n' : ℝ)) :=
          mul_le_mul_of_nonneg_right hT_card (mul_nonneg hη_pos.le (Nat.cast_nonneg n'))
      _ = ∑ _k ∈ T, η * (n' : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ T, ((G k r₀).card : ℝ) := Finset.sum_le_sum fun k hk ↦ hS_G k (hT_sub_S hk)
  have hcomb : (γ / 4) * (η ^ 2 * γ * cpow₀ / 4 * (n' : ℝ)) ≤ 3 * cpow₀ := by
    calc
      (γ / 4) * (η ^ 2 * γ * cpow₀ / 4 * (n' : ℝ))
        ≤ (γ / 4) * ∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r' ≤ r₀), ((U r').card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_U_lb (by positivity)
      _ = ∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r' ≤ r₀), γ * ((U r').card : ℝ) / 4 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ r' ∈ Finset.univ.filter (fun r' : Fin n' ↦ r' ≤ r₀), ((V r').card : ℝ) :=
          Finset.sum_le_sum fun r' _ ↦ hV_ge_U r'
      _ = (((Finset.univ.filter fun r' : Fin n' ↦ r' ≤ r₀).biUnion V).card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion fun r₁ hr₁ r₂ hr₂ hne ↦
            hV_disj r₁ (Finset.mem_filter.mp hr₁).2 r₂ (Finset.mem_filter.mp hr₂).2 hne).symm
      _ ≤ 3 * cpow₀ := hsum_V_ub
  have hcancel : (γ ^ 4 / 1024) * (n' : ℝ) ≤ 3 := by
    have hmul_eq : (γ / 4) * (η ^ 2 * γ * cpow₀ / 4 * (n' : ℝ)) =
        ((γ ^ 4 / 1024) * (n' : ℝ)) * cpow₀ := by dsimp only [η]; ring
    rw [hmul_eq] at hcomb
    exact le_of_mul_le_mul_right hcomb hcpow₀_pos
  have hγ4_pos : 0 < twoQueryGamma δ ε ^ 4 := pow_pos hγ_pos 4
  rw [le_div_iff₀ hγ4_pos]
  dsimp only [γ, n'] at hcancel
  have h1024 : (I₃.card : ℝ) * twoQueryGamma δ ε ^ 4 =
      1024 * (twoQueryGamma δ ε ^ 4 / 1024 * (I₃.card : ℝ)) := by ring
  have hcancel' : (I₃.card : ℝ) * twoQueryGamma δ ε ^ 4 ≤ 3072 := by linarith [hcancel, h1024]
  nlinarith only [hI₃_card, hcancel', hγ4_pos]

private theorem twoQueryLinear_of_claim {n m : ℕ} {δ ε : ℝ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (b : Fin m → ZMod 2)
    (hC : ∀ x, vecToZMod2 (C x) = L (vecToZMod2 x) + b)
    (hclaim : ∀ i : Fin n, ∃ j : Fin (twoQueryNumStrips m ε),
      twoQueryGamma δ ε * (m : ℝ) * twoQueryGapConst ε ^ (j.1 + 1) ≤
        ((twoQueryStrip m (twoQueryGapConst ε) j.1 ∩ stdGoodSet C 2 ε i).card : ℝ)) :
    (n : ℝ) ≤ 6144 / twoQueryGamma δ ε ^ 4 := by
  classical
  let c := twoQueryGapConst ε
  let γ := twoQueryGamma δ ε
  have hγ_pos : 0 < γ := twoQueryGamma_pos hδ0 hε0 hε1
  have hγ_le1 : γ ≤ 1 := twoQueryGamma_le_one hδ0 hδ1 hε0 hε1
  let j : Fin n → Fin (twoQueryNumStrips m ε) := fun i ↦ Classical.choose (hclaim i)
  have hj_spec : ∀ i : Fin n,
      γ * (m : ℝ) * c ^ ((j i).1 + 1) ≤
        ((twoQueryStrip m c (j i).1 ∩ stdGoodSet C 2 ε i).card : ℝ) :=
    fun i ↦ Classical.choose_spec (hclaim i)
  let A₁ (i : Fin n) := (twoQueryStrip m c (j i).1 ∩ stdGoodSet C 2 ε i).filter fun Q ↦
    ∃ hk : (twoQueryPairStart Q).1 < m,
      ∀ u : Fin n → ZMod 2, L u ⟨(twoQueryPairStart Q).1, hk⟩ = u i
  let A₂ (i : Fin n) := (twoQueryStrip m c (j i).1 ∩ stdGoodSet C 2 ε i).filter fun Q ↦
    ∃ hℓ : (twoQueryPairEnd Q).1 < m,
      ∀ u : Fin n → ZMod 2, L u ⟨(twoQueryPairEnd Q).1, hℓ⟩ = u i
  let A₃ (i : Fin n) := (twoQueryStrip m c (j i).1 ∩ stdGoodSet C 2 ε i).filter fun Q ↦
    ∃ (hk : (twoQueryPairStart Q).1 < m) (hℓ : (twoQueryPairEnd Q).1 < m),
      ∀ u : Fin n → ZMod 2,
        L u ⟨(twoQueryPairStart Q).1, hk⟩ + L u ⟨(twoQueryPairEnd Q).1, hℓ⟩ = u i
  have hsum_A : ∀ i : Fin n,
      γ * (m : ℝ) * c ^ ((j i).1 + 1) ≤
        ((A₁ i).card : ℝ) + ((A₂ i).card : ℝ) + ((A₃ i).card : ℝ) := by
    intro i
    have hcov : twoQueryStrip m c (j i).1 ∩ stdGoodSet C 2 ε i ⊆ A₁ i ∪ A₂ i ∪ A₃ i := by
      intro Q hQ
      rw [Finset.mem_inter] at hQ
      rcases affine_goodPair_trichotomy hε0 L b hC hQ.2 with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr hQ, h1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr hQ, h2⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr hQ, h3⟩)
    have hle : (twoQueryStrip m c (j i).1 ∩ stdGoodSet C 2 ε i).card ≤
        (A₁ i).card + (A₂ i).card + (A₃ i).card :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact (hj_spec i).trans (by exact_mod_cast hle)
  let I₁ := Finset.univ.filter fun i : Fin n ↦
    γ * (m : ℝ) * c ^ ((j i).1 + 1) / 4 ≤ ((A₁ i).card : ℝ)
  let I₂ := Finset.univ.filter fun i : Fin n ↦
    γ * (m : ℝ) * c ^ ((j i).1 + 1) / 4 ≤ ((A₂ i).card : ℝ)
  let I₃ := Finset.univ.filter fun i : Fin n ↦
    γ * (m : ℝ) * c ^ ((j i).1 + 1) / 2 ≤ ((A₃ i).card : ℝ)
  have huniv : (Finset.univ : Finset (Fin n)) ⊆ I₁ ∪ I₂ ∪ I₃ := by
    intro i _
    by_contra hnot
    have h1 : ((A₁ i).card : ℝ) < γ * (m : ℝ) * c ^ ((j i).1 + 1) / 4 := by
      by_contra hge; exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)))
    have h2 : ((A₂ i).card : ℝ) < γ * (m : ℝ) * c ^ ((j i).1 + 1) / 4 := by
      by_contra hge; exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)))
    have h3 : ((A₃ i).card : ℝ) < γ * (m : ℝ) * c ^ ((j i).1 + 1) / 2 := by
      by_contra hge; exact hnot (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩))
    linarith [hsum_A i]
  have hsum_I : (n : ℝ) ≤ (I₁.card : ℝ) + (I₂.card : ℝ) + (I₃.card : ℝ) := by
    have hle : (Finset.univ : Finset (Fin n)).card ≤ I₁.card + I₂.card + I₃.card :=
      (Finset.card_le_card huniv).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact_mod_cast hle
  have h16_le : 16 / γ ≤ 6144 / γ ^ 4 := by
    have hγ3 : γ ^ 3 ≤ 1 := by
      have : γ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hγ_pos.le hγ_le1 3
      simpa using this
    rw [div_le_div_iff₀ hγ_pos (pow_pos hγ_pos 4)]
    have h1 : 16 * γ ^ 4 = (16 * γ ^ 3) * γ := by ring
    nlinarith only [h1, hγ3, hγ_pos]
  by_cases hI₁ : (n : ℝ) / 4 ≤ (I₁.card : ℝ)
  · exact (linear_case_a_start hm hδ0 hε0 hε1 L j A₁
      (fun i Q hQ ↦ by
        rw [Finset.mem_filter, Finset.mem_inter] at hQ; exact ⟨hQ.1.1, hQ.2⟩)
      I₁ hI₁ (fun i hi ↦ (Finset.mem_filter.mp hi).2)).trans h16_le
  · by_cases hI₂ : (n : ℝ) / 4 ≤ (I₂.card : ℝ)
    · exact (linear_case_a_end hm hδ0 hε0 hε1 L j A₂
        (fun i Q hQ ↦ by
          rw [Finset.mem_filter, Finset.mem_inter] at hQ; exact ⟨hQ.1.1, hQ.2⟩)
        I₂ hI₂ (fun i hi ↦ (Finset.mem_filter.mp hi).2)).trans h16_le
    · have hI₃ : (n : ℝ) / 2 ≤ (I₃.card : ℝ) := by linarith
      exact linear_case_b hn hm hδ0 hε0 hε1 L j A₃
        (fun i Q hQ ↦ by
          rw [Finset.mem_filter, Finset.mem_inter] at hQ; exact ⟨hQ.1.1, hQ.2⟩)
        I₃ hI₃ (fun i hi ↦ (Finset.mem_filter.mp hi).2)

/-! ### Theorem 1 (`thm:linearLDC`): public-key and private-key bounds -/

/-- **Theorem 1 (non-adaptive public-key affine)** (`thm:linearLDC`, `2querylb.tex:104, 123-260`):
every non-adaptive `(2, δ, ε)` affine binary insdel LDC with `0 < δ` and `0 < ε` satisfies
`n ≤ twoQueryLinearBound δ ε`. -/
theorem twoQueryLinear_upper_bound {n m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsNonAdaptiveInsdelLDC 2 δ ε C) (haff : IsAffineEncoding C) :
    (n : ℝ) ≤ twoQueryLinearBound δ ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [twoQueryLinearBound_nonneg]
  · have hC_ad := hC.isInsdelLDC
    have hδ_lt : δ < 1 / 2 := hC_ad.delta_lt_half hn_pos hε0
    have hδ1 : δ ≤ 1 := by linarith
    have hε1 : ε ≤ 1 / 2 := hC_ad.eps_le_half hn_pos hδ0.le
    by_cases hm_big : max 2 (twoQueryBadProbThresh δ (ε / 32)) ≤ m
    · have hm2 : 2 ≤ m := (le_max_left _ _).trans hm_big
      have hm_bad4 : twoQueryBadProbThresh δ (ε / 4) ≤ m :=
        ((twoQueryBadProbThresh_anti (by linarith : 0 < ε / 32)
          (by linarith : ε / 32 ≤ ε / 4)).trans (le_max_right 2 _)).trans hm_big
      obtain ⟨Dec, hDec⟩ := hC
      obtain ⟨L, b, hLb⟩ := (isAffineEncoding_def C).mp haff
      have hclaim := claim_fraction_of_isNonAdaptiveInsdelLDC hm2 hδ0 hδ1 hε0 hε1 hm_bad4 hDec
      exact (twoQueryLinear_of_claim hn_pos hm2 hδ0 hδ1 hε0 hε1 L b hLb hclaim).trans
        (le_max_right _ _)
    · have hm_lt : m < max 2 (twoQueryBadProbThresh δ (ε / 32)) := Nat.lt_of_not_ge hm_big
      have hn_le_m : n ≤ m := hC_ad.le_length hδ0.le hε0
      have hn_leR : (n : ℝ) ≤ ((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) := by
        exact_mod_cast hn_le_m.trans hm_lt.le
      exact hn_leR.trans (le_max_left _ _)

/-- **Theorem 1 (adaptive public-key affine)**: every (possibly adaptive) `(2, δ, ε)` affine binary
insdel LDC with `0 < δ` and `0 < ε` satisfies `n ≤ twoQueryLinearBound δ (ε / 2)`. -/
theorem twoQueryLinear_adaptive_upper_bound {n m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsInsdelLDC 2 δ ε C) (haff : IsAffineEncoding C) :
    (n : ℝ) ≤ twoQueryLinearBound δ (ε / 2) :=
  twoQueryLinear_upper_bound hδ0 (by positivity)
    (isNonAdaptiveInsdelLDC_of_isInsdelLDC_two hC) haff

/-- **Theorem 1 (non-adaptive public-key linear)**. -/
theorem twoQueryLinear_upper_bound_of_linear {n m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsNonAdaptiveInsdelLDC 2 δ ε C) (hlin : IsLinearEncoding C) :
    (n : ℝ) ≤ twoQueryLinearBound δ ε :=
  twoQueryLinear_upper_bound hδ0 hε0 hC hlin.isAffineEncoding

/-- **Theorem 1 (adaptive public-key linear)**. -/
theorem twoQueryLinear_adaptive_upper_bound_of_linear {n m : ℕ} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) {C : (Fin n → Bool) → (Fin m → Bool)}
    (hC : IsInsdelLDC 2 δ ε C) (hlin : IsLinearEncoding C) :
    (n : ℝ) ≤ twoQueryLinearBound δ (ε / 2) :=
  twoQueryLinear_adaptive_upper_bound hδ0 hε0 hC hlin.isAffineEncoding

/-- **Theorem 1 (non-adaptive private-key affine)** (`intro.tex:83-85`): every non-adaptive
`(2, δ, ε)` private-key insdel LDC with `0 < δ`, `0 < ε ≤ 1 / 2`, `μ_err ≤ ε / 16`, and affine
keyed encodings `S.enc R` satisfies `n ≤ twoQueryLinearBound δ ε`. -/
theorem twoQueryLinear_privKey_upper_bound {Key : Type*} {n m : ℕ} {δ ε μ_err : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 16)
    {S : NonAdaptivePrivKeyScheme Key Bool n m 2}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err)
    (haff : ∀ R : Key, IsAffineEncoding (S.enc R)) :
    (n : ℝ) ≤ twoQueryLinearBound δ ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [twoQueryLinearBound_nonneg]
  · have hμ_half : μ_err < 1 / 2 := by linarith
    have hδ_lt : δ < 1 / 2 := privKey_delta_lt_half hn_pos hε0 hμ_half hS
    have hδ1 : δ ≤ 1 := by linarith
    by_cases hm_big : max 2 (twoQueryBadProbThresh δ (ε / 32)) ≤ m
    · have hm2 : 2 ≤ m := (le_max_left _ _).trans hm_big
      have hm_bad : twoQueryBadProbThresh δ (ε / 32) ≤ m := (le_max_right 2 _).trans hm_big
      obtain ⟨R, hR⟩ := claim_fraction_of_privKey hm2 hδ0 hδ1 hε0 hε1 hμ hm_bad hS
      obtain ⟨L, b, hLb⟩ := (isAffineEncoding_def (S.enc R)).mp (haff R)
      exact (twoQueryLinear_of_claim hn_pos hm2 hδ0 hδ1 hε0 hε1 L b hLb hR).trans
        (le_max_right _ _)
    · have hm_lt : m < max 2 (twoQueryBadProbThresh δ (ε / 32)) := Nat.lt_of_not_ge hm_big
      have hn_le_m : n ≤ m := privKey_le_length_of_lt_half hδ0.le hε0 hμ_half hS
      have hn_leR : (n : ℝ) ≤ ((max 2 (twoQueryBadProbThresh δ (ε / 32)) : ℕ) : ℝ) := by
        exact_mod_cast hn_le_m.trans hm_lt.le
      exact hn_leR.trans (le_max_left _ _)

/-- **Theorem 1 (adaptive private-key affine)**: every (possibly adaptive) `(2, δ, ε)` private-key
insdel LDC with `0 < δ`, `0 < ε ≤ 1 / 2`, `μ_err ≤ ε / 32`, and affine keyed encodings `S.enc R`
satisfies `n ≤ twoQueryLinearBound δ (ε / 2)`. -/
theorem twoQueryLinear_privKey_adaptive_upper_bound {Key : Type*} {n m : ℕ} {δ ε μ_err : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 32)
    {S : PrivKeyScheme Key Bool n m 2}
    (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err)
    (haff : ∀ R : Key, IsAffineEncoding (S.enc R)) :
    (n : ℝ) ≤ twoQueryLinearBound δ (ε / 2) := by
  obtain ⟨S_na, _, hEnc, hS_na⟩ := isNonAdaptivePrivKey_of_privKey_two hS
  have haff_na : ∀ R : Key, IsAffineEncoding (S_na.enc R) := by rw [hEnc]; exact haff
  exact twoQueryLinear_privKey_upper_bound hδ0 (by positivity) (by linarith) (by linarith)
    hS_na haff_na

/-- **Theorem 1 (non-adaptive private-key linear)**. -/
theorem twoQueryLinear_privKey_upper_bound_of_linear {Key : Type*} {n m : ℕ} {δ ε μ_err : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 16)
    {S : NonAdaptivePrivKeyScheme Key Bool n m 2}
    (hS : IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err)
    (hlin : ∀ R : Key, IsLinearEncoding (S.enc R)) :
    (n : ℝ) ≤ twoQueryLinearBound δ ε :=
  twoQueryLinear_privKey_upper_bound hδ0 hε0 hε1 hμ hS fun R ↦ (hlin R).isAffineEncoding

/-- **Theorem 1 (adaptive private-key linear)**. -/
theorem twoQueryLinear_privKey_adaptive_upper_bound_of_linear {Key : Type*} {n m : ℕ}
    {δ ε μ_err : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 32)
    {S : PrivKeyScheme Key Bool n m 2}
    (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err)
    (hlin : ∀ R : Key, IsLinearEncoding (S.enc R)) :
    (n : ℝ) ≤ twoQueryLinearBound δ (ε / 2) :=
  twoQueryLinear_privKey_adaptive_upper_bound hδ0 hε0 hε1 hμ hS fun R ↦ (hlin R).isAffineEncoding

end Papers.arxiv_2111_01060
