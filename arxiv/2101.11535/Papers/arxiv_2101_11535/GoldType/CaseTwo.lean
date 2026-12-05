module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijing Zheng, Haibin Kan, Yanjun Li, Jie
   Peng, Deng Tang, "Constructing New APN Functions Through Relative Trace Functions",
   arXiv:2101.11535v1, https://arxiv.org/abs/2101.11535v1, DOI:
   https://doi.org/10.1109/tit.2022.3186899. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11535.GoldType.Cubes

/-!
# Theorem 3.3, Case (ii): Inverse Exponent `s ≡ (m - 2)⁻¹ (mod 2m)`

Complete proof under standard Lean axioms of Case `(ii)` of Theorem 3.3 (`arXiv:2101.11535v1`),
which the source paper cites via Budaghyan–Helleseth–Kaleyski (2020):
over a finite field `E` of cardinality `2 ^ (2 * m)` with `Odd m`, if `a ∉ subFieldHalf E m`,
`b ≠ 0`, `c ≠ 0`, `Odd s`, `(s : ZMod (2 * m)) * (m - 2) = 1`, `¬ IsCube b`, and
`c ^ (2 ^ s - 1) / b ^ (2 ^ (2 * s)) ∈ subFieldHalf E m`, then `goldPairFn m a b c s` is APN.

## Main declarations

- `goldType_isAPN_ii`

## Source correspondence

- `main.tex` (`arXiv:2101.11535v1`):
  - Section 3.1, Theorem 3.3(ii) (lines 398, 445–447): `goldType_isAPN_ii`.
-/

public section

namespace Papers.arxiv_2101_11535

open Polynomial FiniteField

section CaseTwoHelpers

private lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (a : ℕ) (x y : R) :
    (x + y) ^ (2 ^ a) = x ^ (2 ^ a) + y ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

private lemma pow_two_pow_mul_eq_self {M : Type*} [Monoid M] {x : M} {d : ℕ}
    (hx : x ^ (2 ^ d) = x) (u : ℕ) : x ^ (2 ^ (d * u)) = x := by
  induction u with
  | zero => simp
  | succ u ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

private lemma pow_two_pow_eq_of_modEq {E : Type*} [Field E] {m a b : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (hab : a ≡ b [MOD 2 * m]) (y : E) :
    y ^ (2 ^ a) = y ^ (2 ^ b) := by
  have hred : ∀ k : ℕ, y ^ (2 ^ k) = y ^ (2 ^ (k % (2 * m))) := fun k ↦ by
    have hmul := pow_two_pow_mul_eq_self (pow_two_pow_mul_two_eq_self hE y) (k / (2 * m))
    conv_lhs => rw [← Nat.div_add_mod k (2 * m), pow_add, pow_mul, hmul]
  rw [hred a, hred b, hab]

private lemma pow_two_pow_add_one_mem_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) (x : E) :
    x ^ (2 ^ m + 1) ∈ subFieldHalf E m := by
  rw [mem_subFieldHalf, pow_succ, mul_pow, ← pow_mul, ← pow_add 2 m m, ← two_mul,
    pow_two_pow_mul_two_eq_self hE, mul_comm]

private lemma isCube_of_prod_eq_one_of_isCube {E : Type*} [Field E] {d b c : E}
    (hprod : d ^ 3 * b * c = 1) (hc : IsCube c) : IsCube b := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hprod
  have hc0 : c ≠ 0 := by rintro rfl; simp at hprod
  have hb_eq : b = (d ^ 3 * c)⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd0) hc0)
    rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd0) hc0)]; linear_combination hprod
  rw [hb_eq]; exact (IsCube.mul ⟨d, rfl⟩ hc).inv

private lemma isCube_add_sq_of_div_mem_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hmem : (x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2) ∈ subFieldHalf E m) :
    IsCube (x + x ^ 2) := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have : Finite (subFieldHalf E m) := Subtype.finite
  have : Algebra.IsQuadraticExtension (subFieldHalf E m) E :=
    isQuadraticExtension_subFieldHalf hE
  refine bhk_isCube_add_sq_of_div_mem (subFieldHalf E m) (natCard_subFieldHalf hE) hm hx0 hx1 ?_
  rw [natCard_subFieldHalf hE]
  exact ⟨⟨_, hmem⟩, rfl⟩

private lemma modEq_of_mul_sub_two_eq_one {m s : ℕ} (hm : Odd m)
    (hs_inv : (s : ZMod (2 * m)) * ((m : ZMod (2 * m)) - 2) = 1) :
    2 * s + 1 ≡ m [MOD 2 * m] := by
  have hm_zmod : (m : ZMod (2 * m)) * ((m : ZMod (2 * m)) - 3) = 0 := by
    rcases hm with ⟨k, rfl⟩
    have hdvd : ((2 * (2 * k + 1) : ℕ) : ℤ) ∣ ((2 * k + 1 : ℕ) : ℤ) *
        (((2 * k + 1 : ℕ) : ℤ) - 3) := ⟨k - 1, by push_cast; ring⟩
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have hmul0 : ((2 * (s : ZMod (2 * m)) + 1) - (m : ZMod (2 * m))) *
      ((m : ZMod (2 * m)) - 2) = 0 := by linear_combination 2 * hs_inv - hm_zmod
  have hdiff0 : (2 * (s : ZMod (2 * m)) + 1) - (m : ZMod (2 * m)) = 0 := by
    linear_combination (s : ZMod (2 * m)) * hmul0 -
      ((2 * (s : ZMod (2 * m)) + 1) - (m : ZMod (2 * m))) * hs_inv
  have heq_z : ((2 * s + 1 : ℕ) : ZMod (2 * m)) = (m : ZMod (2 * m)) := by
    push_cast; exact sub_eq_zero.mp hdiff0
  exact (ZMod.natCast_eq_natCast_iff (2 * s + 1) m (2 * m)).mp heq_z

private lemma coprime_succ_of_modEq {m s : ℕ} (hmod : 2 * s + 1 ≡ m [MOD 2 * m]) :
    Nat.Coprime (s + 1) m := by
  have hmod_m : 2 * s + 1 ≡ 0 [MOD m] :=
    (hmod.of_dvd (dvd_mul_left m 2)).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have hunit : ((s + 1 : ℕ) : ZMod m) * 2 = 1 := by
    have h0 : ((2 * s + 1 : ℕ) : ZMod m) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 * s + 1) m).mpr (Nat.modEq_zero_iff_dvd.mp hmod_m)
    push_cast at h0 ⊢; linear_combination h0
  exact (ZMod.isUnit_iff_coprime (s + 1) m).mp (IsUnit.of_mul_eq_one 2 hunit)

private lemma not_mem_subFieldHalf_linear_eq_zero {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} {u P Q : E} (hu : u ∉ subFieldHalf E m)
    (hP : P ∈ subFieldHalf E m) (hQ : Q ∈ subFieldHalf E m) (heq : P * u + Q = 0) :
    P = 0 ∧ Q = 0 := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  by_cases hP0 : P = 0
  · subst hP0; simp only [zero_mul, zero_add] at heq; exact ⟨rfl, heq⟩
  · exfalso; apply hu
    have hu_eq : u = Q / P := by rw [eq_div_iff hP0, mul_comm]; exact CharTwo.add_eq_zero.mp heq
    rw [hu_eq]; exact div_mem hQ hP

private lemma goldType_ii_elim_T {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {h₂ hs w σw T : E} (hh₂0 : h₂ ≠ 0) (hhs0 : hs ≠ 0)
    (hT_sq : T ^ 2 + T = σw / hs ^ 2 + w ^ 2 / h₂ ^ 4)
    (hdet : (w / h₂ + h₂ + hs * T) * ((h₂ ^ 2 + h₂) * (hs + h₂ ^ 2) +
      (h₂ ^ 2 + h₂) * (hs * T) + (hs + h₂ ^ 2) * (h₂ ^ 2 + w / h₂ + h₂)) +
      (h₂ + hs) * ((h₂ ^ 2 + h₂) * (hs + h₂ ^ 2) * (w ^ 2 / h₂ ^ 4) +
      (h₂ ^ 2 + w / h₂ + h₂) * (hs * T)) = 0) :
    (σw + w) * h₂ * (1 + h₂) = (hs + h₂) * w * (1 + w) := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : E) = 1 := by linear_combination h2
  have h4 : (4 : E) = 0 := by linear_combination 2 * h2
  have hT2 : T ^ 2 = T + σw / hs ^ 2 + w ^ 2 / h₂ ^ 4 := by
    rw [← CharTwo.add_eq_zero,
      show T ^ 2 + (T + σw / hs ^ 2 + w ^ 2 / h₂ ^ 4) =
        (T ^ 2 + T) + (σw / hs ^ 2 + w ^ 2 / h₂ ^ 4) by ring, hT_sq, CharTwo.add_self_eq_zero]
  have hcl : h₂ ^ 3 * ((σw + w) * h₂ * (1 + h₂) + (hs + h₂) * w * (1 + w)) = 0 := by
    have hmul := congrArg (fun z : E ↦ h₂ ^ 3 * z) hdet
    simp only [mul_zero] at hmul; rw [← hmul]
    field_simp [hh₂0, hhs0] at hT2 ⊢
    have hT2' : h₂ ^ 4 * hs ^ 2 * T ^ 2 = (T * hs ^ 2 + σw) * h₂ ^ 4 + w ^ 2 * hs ^ 2 := by
      linear_combination hT2
    ring_nf
    rw [show h₂ ^ 5 * hs ^ 2 * T ^ 2 = h₂ * (h₂ ^ 4 * hs ^ 2 * T ^ 2) by ring, hT2']
    ring_nf
    simp only [h2, h3, h4, mul_zero, mul_one, add_zero, zero_add]
  exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hcl).resolve_left (pow_ne_zero 3 hh₂0))

private lemma goldType_ii_quartic_roots {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (h₂ w : E) (σ : E →+* E) (hσ_idem : ∀ z ∈ subFieldHalf E m, σ (σ z) = z ^ 2)
    (hh₂_mem : h₂ ∈ subFieldHalf E m) (hh₂0 : h₂ ≠ 0) (hh₂1 : h₂ ≠ 1)
    (hc₀_ne : σ h₂ ≠ h₂) (hw_mem : w ∈ subFieldHalf E m)
    (hrel : (σ w + w) * h₂ * (1 + h₂) = (σ h₂ + h₂) * w * (1 + w)) :
    w = 0 ∨ w = 1 ∨ w = h₂ ∨ w = h₂ + 1 := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hh₂_1 : 1 + h₂ ≠ 0 := fun h ↦ hh₂1 (CharTwo.add_eq_zero.mp h).symm
  have hden : h₂ * (1 + h₂) ≠ 0 := mul_ne_zero hh₂0 hh₂_1
  let c₀ : E := (σ h₂ + h₂) / (h₂ * (1 + h₂))
  have hc₀0 : c₀ ≠ 0 := div_ne_zero (CharTwo.add_eq_zero.not.mpr hc₀_ne) hden
  have hσc₀0 : σ c₀ ≠ 0 := (map_ne_zero σ).mpr hc₀0
  have hc₀_mul : c₀ * (h₂ * (1 + h₂)) = σ h₂ + h₂ := div_mul_cancel₀ _ hden
  have hσw : σ w = c₀ * w ^ 2 + (c₀ + 1) * w := by
    have hmul : σ w + w = c₀ * w * (1 + w) := by
      dsimp only [c₀]
      calc σ w + w = ((σ w + w) * h₂ * (1 + h₂)) / (h₂ * (1 + h₂)) := by
            field_simp [hh₂0, hh₂_1]
        _ = (σ h₂ + h₂) / (h₂ * (1 + h₂)) * w * (1 + w) := by rw [hrel]; ring
    have hexp : σ w + (c₀ * w ^ 2 + (c₀ + 1) * w) =
        (σ w + w) + c₀ * w * (1 + w) := by ring
    rw [← CharTwo.add_eq_zero, hexp, hmul, CharTwo.add_self_eq_zero]
  let Q : E[X] := C c₀ * X ^ 2 + C (c₀ + 1) * X
  let P : E[X] := C (σ c₀) * Q ^ 2 + C (σ c₀ + 1) * Q + X ^ 2
  have hQ_deg : Q.natDegree ≤ 2 := (natDegree_add_le _ _).trans
    (max_le (natDegree_C_mul_X_pow_le _ 2)
      (by simpa using (natDegree_C_mul_X_pow_le (c₀ + 1) 1).trans (by decide)))
  have hP_deg : P.natDegree ≤ 4 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))
      ((natDegree_C_mul_le _ _).trans (hQ_deg.trans (by decide)))))
    ((natDegree_X_pow_le 2).trans (by decide)))
  have hP_coeff4 : P.coeff 4 = σ c₀ * c₀ ^ 2 := by
    have hQ2 : Q ^ 2 = C (c₀ ^ 2) * X ^ 4 + C ((c₀ + 1) ^ 2) * X ^ 2 := by
      dsimp only [Q]
      rw [CharTwo.add_sq, mul_pow, mul_pow, ← C_pow, ← C_pow, ← pow_mul, pow_two (X : E[X])]
    have hlow1 : (C (σ c₀ + 1) * Q : E[X]).coeff 4 = 0 := by
      dsimp only [Q]
      rw [coeff_C_mul, coeff_add, coeff_C_mul_X_pow, ite_eq_right (by decide : (4 : ℕ) = 2 → _),
        show C (c₀ + 1) * X = C (c₀ + 1) * X ^ 1 by simp,
        coeff_C_mul_X_pow, ite_eq_right (by decide : (4 : ℕ) = 1 → _), add_zero, mul_zero]
    have hlow2 : (X ^ 2 : E[X]).coeff 4 = 0 := by
      rw [coeff_X_pow, ite_eq_right (by decide : (4 : ℕ) = 2 → _)]
    dsimp only [P]
    rw [hQ2, coeff_add, coeff_add, mul_add, coeff_add, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow,
      ite_eq_left rfl, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow,
      ite_eq_right (by decide : (4 : ℕ) = 2 → _), add_zero, hlow1, hlow2, add_zero, add_zero]
  have hP0 : P ≠ 0 := fun h ↦ mul_ne_zero hσc₀0 (pow_ne_zero 2 hc₀0)
    (by rw [← hP_coeff4, h, coeff_zero])
  have heval : ∀ z ∈ subFieldHalf E m, c₀ * z ^ 2 + (c₀ + 1) * z = σ z → P.IsRoot z :=
    fun z hz_mem hz_eq ↦ by
      rw [IsRoot.def]
      have hQz : Q.eval z = σ z := by simp only [Q, eval_add, eval_mul, eval_C, eval_pow, eval_X,
        hz_eq]
      have hmap : σ c₀ * (σ z) ^ 2 + (σ c₀ + 1) * σ z = σ (c₀ * z ^ 2 + (c₀ + 1) * z) := by
        simp only [map_add, map_mul, map_pow, map_one]
      simp only [P, eval_add, eval_mul, eval_pow, eval_C, hQz, eval_X, hmap, hz_eq,
        hσ_idem z hz_mem, CharTwo.add_self_eq_zero]
  have hh₂_eval : c₀ * h₂ ^ 2 + (c₀ + 1) * h₂ = σ h₂ := by
    have hex : c₀ * h₂ ^ 2 + (c₀ + 1) * h₂ + σ h₂ =
        c₀ * (h₂ * (1 + h₂)) + (σ h₂ + h₂) := by ring
    rw [← CharTwo.add_eq_zero, hex, hc₀_mul, CharTwo.add_self_eq_zero]
  have hh₂1_eval : c₀ * (h₂ + 1) ^ 2 + (c₀ + 1) * (h₂ + 1) = σ (h₂ + 1) := by
    rw [map_add, map_one, ← CharTwo.add_eq_zero, ← hh₂_eval]; ring_nf
    simp only [h2, show (4 : E) = 0 by linear_combination 2 * h2, mul_zero, add_zero]
  have hroot_w := heval w hw_mem hσw.symm
  have hroot_0 : P.IsRoot 0 := by simp [P, Q, IsRoot.def]
  have hroot_1 : P.IsRoot 1 := heval 1 (one_mem _) (by
    rw [one_pow, mul_one, mul_one, map_one, ← CharTwo.add_eq_zero]; ring_nf
    simp only [h2, mul_zero, add_zero])
  have hroot_h2 := heval h₂ hh₂_mem hh₂_eval
  have hroot_h21 := heval (h₂ + 1) (add_mem hh₂_mem (one_mem _)) hh₂1_eval
  classical
  let S : Finset E := {0, 1, h₂, h₂ + 1}
  have hS_sub : S ⊆ P.roots.toFinset := fun z hz ↦ by
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hh₂1_ne0 : h₂ + 1 ≠ 0 := fun h ↦ hh₂1 (CharTwo.add_eq_zero.mp h)
  have hh₂1_ne1 : h₂ + 1 ≠ 1 := fun h ↦ hh₂0 (by linear_combination h)
  have hh₂1_neh2 : h₂ + 1 ≠ h₂ := fun h ↦ one_ne_zero (by linear_combination h)
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp [hh₂1_ne1.symm, hh₂1.symm]
    · simp [hh₂0.symm, one_ne_zero.symm, hh₂1_ne0.symm]
  have hS_eq : P.roots.toFinset = S := (Finset.eq_of_subset_of_card_le hS_sub (by
    rw [hS_card]; exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP_deg))).symm
  have hw_mem_S : w ∈ S := by rw [← hS_eq, Multiset.mem_toFinset, mem_roots hP0]; exact hroot_w
  simpa [S] using hw_mem_S

private lemma goldType_ii_v2_mem {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (hs_pos : 0 < s) (hmod : 2 * s + 1 ≡ m [MOD 2 * m])
    {d x β b c : E} (hd0 : d ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hβ0 : β ≠ 0)
    (hx_s_ne : x ^ (2 ^ s) + x ≠ 0) (hβ_mem : β ∈ subFieldHalf E m)
    (hcb : c ^ (2 ^ s - 1) / b ^ (2 ^ (2 * s)) ∈ subFieldHalf E m)
    (heq1 : d ^ 3 * b * (x ^ 2 + x) = 1) (heq2 : d ^ (2 ^ s + 1) * c * (x ^ (2 ^ s) + x) = β) :
    (x ^ 2 + x) ^ (2 ^ (2 * s)) / (x ^ (2 ^ s) + x) ^ (2 ^ s - 1) ∈ subFieldHalf E m := by
  have h22s_ge : 2 ≤ 2 ^ (2 * s) := Nat.le_self_pow (by omega) 2
  have hpow_2s1 : ∀ z : E, z ^ (2 ^ (2 * s + 1)) = z ^ (2 ^ m) := pow_two_pow_eq_of_modEq hE hmod
  have heq1_pow := congrArg (fun z : E ↦ z ^ (2 ^ (2 * s))) heq1
  have heq2_pow := congrArg (fun z : E ↦ z ^ (2 ^ s - 1)) heq2
  rw [one_pow, mul_pow, mul_pow, ← pow_mul] at heq1_pow
  have hsq_nat : (2 ^ s + 1) * (2 ^ s - 1) = 2 ^ (2 * s) - 1 := by
    rw [← Nat.sq_sub_sq, one_pow, sq, ← pow_add, ← two_mul]
  rw [mul_pow, mul_pow, ← pow_mul, hsq_nat] at heq2_pow
  have hd_3_2s : d ^ (3 * 2 ^ (2 * s)) = d ^ (2 ^ (2 * s) - 1) * d ^ (2 ^ m + 1) := by
    have hd1 : d ^ (2 ^ (2 * s)) = d ^ (2 ^ (2 * s) - 1) * d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hd2 : (d ^ (2 ^ (2 * s))) ^ 2 = d ^ (2 ^ m) := by
      rw [← pow_mul, ← pow_succ, hpow_2s1]
    calc d ^ (3 * 2 ^ (2 * s)) = d ^ (2 ^ (2 * s)) * (d ^ (2 ^ (2 * s))) ^ 2 := by ring
      _ = d ^ (2 ^ (2 * s) - 1) * d * d ^ (2 ^ m) := by rw [hd2, hd1]
      _ = d ^ (2 ^ (2 * s) - 1) * d ^ (2 ^ m + 1) := by rw [pow_succ', mul_assoc]
  rw [hd_3_2s] at heq1_pow
  have hd1 : d ^ (2 ^ (2 * s) - 1) =
      β ^ (2 ^ s - 1) / (c ^ (2 ^ s - 1) * (x ^ (2 ^ s) + x) ^ (2 ^ s - 1)) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ hx_s_ne))
    rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ hx_s_ne))]
    linear_combination heq2_pow
  rw [hd1] at heq1_pow
  have hv₂_eq : (x ^ 2 + x) ^ (2 ^ (2 * s)) / (x ^ (2 ^ s) + x) ^ (2 ^ s - 1) =
      (c ^ (2 ^ s - 1) / b ^ (2 ^ (2 * s))) / (β ^ (2 ^ s - 1) * d ^ (2 ^ m + 1)) := by
    field_simp [hb0, hc0, hd0, hx_s_ne, hβ0] at heq1_pow ⊢; linear_combination heq1_pow
  rw [hv₂_eq]
  exact div_mem hcb (mul_mem (pow_mem hβ_mem _) (pow_two_pow_add_one_mem_subFieldHalf hE d))

private lemma goldType_ii_rel {E : Type*} [Field E] [Algebra (ZMod 2) E] [CharP E 2] {m s : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (hmod : 2 * s + 1 ≡ m [MOD 2 * m])
    {x v₂ : E} (hx_not : x ∉ subFieldHalf E m) (hx_s_ne : x ^ (2 ^ s) + x ≠ 0)
    (hv₂_mem : v₂ ∈ subFieldHalf E m)
    (hv₂_eq : v₂ = (x ^ 2 + x) ^ (2 ^ (2 * s)) / (x ^ (2 ^ s) + x) ^ (2 ^ s - 1)) :
    let h := x + x ^ (2 ^ m); let r := x ^ (2 ^ m + 1)
    let h₂ := h ^ (2 ^ (2 * s)); let w := r ^ (2 ^ (2 * s))
    let σ : E →+* E :=
      { toFun := fun z ↦ z ^ (2 ^ (s + 1)), map_one' := one_pow _,
        map_mul' := fun y z ↦ mul_pow y z _, map_zero' := zero_pow (pow_ne_zero _ two_ne_zero),
        map_add' := fun y z ↦ add_pow_two_pow _ y z }
    h₂ ^ 2 = h ∧ w ^ 2 = r ∧ (∀ z ∈ subFieldHalf E m, σ (σ z) = z ^ 2) ∧
      (σ w + w) * h₂ * (1 + h₂) = (σ h₂ + h₂) * w * (1 + w) := by
  intro h r h₂ w σ
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hpow_2s1 : ∀ z : E, z ^ (2 ^ (2 * s + 1)) = z ^ (2 ^ m) := pow_two_pow_eq_of_modEq hE hmod
  have hh_mem : h ∈ subFieldHalf E m := relTraceHalf_mem_subFieldHalf hE x
  have hr_mem : r ∈ subFieldHalf E m := pow_two_pow_add_one_mem_subFieldHalf hE x
  have hh0 : h ≠ 0 := fun h0 ↦ hx_not (mem_subFieldHalf.mpr (CharTwo.add_eq_zero.mp h0).symm)
  let u : E := x / h; let α : E := r / h ^ 2; let T : E := u ^ (2 ^ s) + u
  let hs : E := h ^ (2 ^ s)
  have hx_hu : x = h * u := by dsimp only [u]; rw [mul_comm, div_mul_cancel₀ _ hh0]
  have hu_not : u ∉ subFieldHalf E m := fun hu_mem ↦ hx_not (hx_hu ▸ mul_mem hh_mem hu_mem)
  have hh₂_sq : h₂ ^ 2 = h := by
    dsimp only [h₂]; rw [← pow_mul, ← pow_succ, hpow_2s1, mem_subFieldHalf.mp hh_mem]
  have hw_sq : w ^ 2 = r := by
    dsimp only [w]; rw [← pow_mul, ← pow_succ, hpow_2s1, mem_subFieldHalf.mp hr_mem]
  have hσ_h₂ : σ h₂ = hs := by
    change h₂ ^ (2 ^ (s + 1)) = h ^ (2 ^ s); rw [pow_succ', pow_mul, hh₂_sq]
  have hσ_w : σ w = r ^ (2 ^ s) := by
    change w ^ (2 ^ (s + 1)) = r ^ (2 ^ s); rw [pow_succ', pow_mul, hw_sq]
  have hσ_idem : ∀ z ∈ subFieldHalf E m, σ (σ z) = z ^ 2 := fun z hz_mem ↦ by
    change (z ^ (2 ^ (s + 1))) ^ (2 ^ (s + 1)) = z ^ 2
    rw [← pow_mul, ← pow_add, show (s + 1) + (s + 1) = (2 * s + 1) + 1 by ring,
      pow_succ, pow_mul, hpow_2s1, mem_subFieldHalf.mp hz_mem]
  have hh₂_mem : h₂ ∈ subFieldHalf E m := pow_mem hh_mem _
  have hw_mem : w ∈ subFieldHalf E m := pow_mem hr_mem _
  have hhs_mem : hs ∈ subFieldHalf E m := pow_mem hh_mem _
  have hh₂0 : h₂ ≠ 0 := pow_ne_zero _ hh0
  have hhs0 : hs ≠ 0 := pow_ne_zero _ hh0
  have hxq_xh : x ^ (2 ^ m) = x + h := by
    dsimp only [h]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hu_q : u ^ (2 ^ m) = u + 1 := by
    dsimp only [u]; rw [div_pow, mem_subFieldHalf.mp hh_mem, hxq_xh, add_div, div_self hh0]
  have hT_mem : T ∈ subFieldHalf E m := by
    rw [mem_subFieldHalf]; dsimp only [T]
    rw [add_pow_two_pow, ← pow_mul, mul_comm (2 ^ s), pow_mul, hu_q, add_pow_two_pow, one_pow]
    ring_nf; simp only [h2, zero_add]
  have hu_sq : u ^ 2 = u + α := by
    have hxh : r = x * h + x ^ 2 := by
      rw [← sub_eq_zero]; dsimp only [h, r]; rw [pow_succ']
      rw [show x * x ^ (2 ^ m) - (x * (x + x ^ (2 ^ m)) + x ^ 2) = -(0 * x ^ 2) by
        rw [← h2]; ring, zero_mul, neg_zero]
    dsimp only [u, α]; rw [hxh, div_pow, add_div]
    rw [show x * h / h ^ 2 = x / h by rw [pow_two, mul_div_mul_right x h hh0],
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hT_sq : T ^ 2 + T = σ w / hs ^ 2 + w ^ 2 / h₂ ^ 4 := by
    have hT2 : T ^ 2 + T = α ^ (2 ^ s) + α := by
      dsimp only [T]
      rw [CharTwo.add_sq, ← pow_mul, mul_comm (2 ^ s) 2, pow_mul, hu_sq, add_pow_two_pow]
      ring_nf; simp only [h2, mul_zero, add_zero, zero_add]
    have hα_s : α ^ (2 ^ s) = σ w / hs ^ 2 := by
      dsimp only [α, hs]; rw [div_pow, ← hσ_w, ← pow_mul, ← pow_mul, mul_comm 2 (2 ^ s)]
    have hα_w : α = w ^ 2 / h₂ ^ 4 := by dsimp only [α]; rw [hw_sq, ← hh₂_sq]; ring
    rw [hT2, hα_s, hα_w]
  have hTs : T ^ (2 ^ s) = u ^ (2 ^ (2 * s)) + u ^ (2 ^ s) := by
    dsimp only [T]; rw [add_pow_two_pow, ← pow_mul, ← pow_add, ← two_mul]
  have hu_22s : u ^ (2 ^ (2 * s)) = u + (T + T ^ (2 ^ s)) := by
    rw [hTs]; dsimp only [T]; ring_nf; simp only [h2, mul_zero, zero_add]
  have hT_sum : T + T ^ (2 ^ s) = w / h₂ ^ 2 + 1 := by
    have hu4s : (u ^ (2 ^ (2 * s))) ^ 2 = u + 1 := by
      rw [← pow_mul, ← pow_succ, hpow_2s1, hu_q]
    rw [hu_22s, CharTwo.add_sq, hu_sq] at hu4s
    have hTT : (T + T ^ (2 ^ s)) ^ 2 = α + 1 := by
      have hexp : (T + T ^ (2 ^ s)) ^ 2 + (α + 1) =
          (u + α + (T + T ^ (2 ^ s)) ^ 2) + (u + 1) := by
        rw [← sub_eq_zero, show (T + T ^ (2 ^ s)) ^ 2 + (α + 1) -
          ((u + α + (T + T ^ (2 ^ s)) ^ 2) + (u + 1)) = -(0 * u) by
            rw [← h2]; ring, zero_mul, neg_zero]
      rw [← CharTwo.add_eq_zero, hexp, hu4s, CharTwo.add_self_eq_zero]
    have hα_sq : α + 1 = (w / h₂ ^ 2 + 1) ^ 2 := by
      rw [CharTwo.add_sq, one_pow, div_pow, hw_sq]; dsimp only [α]; rw [← hh₂_sq, ← pow_mul]
    exact CharTwo.sq_inj.mp (hTT.trans hα_sq)
  have hv₂_mul : v₂ * (x ^ (2 ^ (2 * s)) + x ^ (2 ^ s)) =
      (x ^ (2 ^ m) + x ^ (2 ^ (2 * s))) * (x ^ (2 ^ s) + x) := by
    have hmul := congrArg (fun z : E ↦ z * (x ^ (2 ^ s) + x))
      (by rw [hv₂_eq, div_mul_cancel₀ _ (pow_ne_zero (2 ^ s - 1) hx_s_ne)] :
        v₂ * (x ^ (2 ^ s) + x) ^ (2 ^ s - 1) = (x ^ 2 + x) ^ (2 ^ (2 * s)))
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow s 2 (by decide)),
      add_pow_two_pow, add_pow_two_pow, ← pow_mul, ← pow_mul,
      show 2 ^ s * 2 ^ s = 2 ^ (2 * s) by rw [← pow_add, ← two_mul],
      show 2 * 2 ^ (2 * s) = 2 ^ (2 * s + 1) by rw [pow_succ, mul_comm], hpow_2s1] at hmul
    exact hmul
  have hx_eq : x = h₂ ^ 2 * u := by rw [hh₂_sq]; exact hx_hu
  have hxq_eq : x ^ (2 ^ m) = h₂ ^ 2 * u + h₂ ^ 2 := by rw [hxq_xh, hx_eq, hh₂_sq]
  have hxs_eq : x ^ (2 ^ s) = hs * u + hs * T := by
    rw [hx_hu, mul_pow]; change hs * u ^ (2 ^ s) = hs * u + hs * T; dsimp only [T]
    ring_nf; simp only [h2, mul_zero, zero_add]
  have hx2s_eq : x ^ (2 ^ (2 * s)) = h₂ * u + (w / h₂ + h₂) := by
    rw [hx_hu, mul_pow]; change h₂ * u ^ (2 ^ (2 * s)) = h₂ * u + (w / h₂ + h₂)
    rw [hu_22s, hT_sum]; field_simp [hh₂0]
  let A₁ := h₂ ^ 2 + h₂; let B₁ := h₂ ^ 2 + w / h₂ + h₂
  let A₂ := hs + h₂ ^ 2; let B₂ := hs * T; let A₃ := h₂ + hs; let B₃ := w / h₂ + h₂ + hs * T
  have hlin : (v₂ * A₃ + (A₁ * A₂ + A₁ * B₂ + A₂ * B₁)) * u +
      (v₂ * B₃ + (A₁ * A₂ * (w ^ 2 / h₂ ^ 4) + B₁ * B₂)) = 0 := by
    have hfac1 : x ^ (2 ^ m) + x ^ (2 ^ (2 * s)) = A₁ * u + B₁ := by
      rw [hxq_eq, hx2s_eq]; dsimp only [A₁, B₁]; ring
    have hfac2 : x ^ (2 ^ s) + x = A₂ * u + B₂ := by
      rw [hxs_eq, hx_eq]; dsimp only [A₂, B₂]; ring
    have hfac3 : x ^ (2 ^ (2 * s)) + x ^ (2 ^ s) = A₃ * u + B₃ := by
      rw [hx2s_eq, hxs_eq]; dsimp only [A₃, B₃]; ring
    have hα_w : α = w ^ 2 / h₂ ^ 4 := by dsimp only [α]; rw [hw_sq, ← hh₂_sq]; ring
    rw [hfac1, hfac2, hfac3] at hv₂_mul
    have hmul_u : (A₁ * u + B₁) * (A₂ * u + B₂) =
        (A₁ * A₂ + A₁ * B₂ + A₂ * B₁) * u + (A₁ * A₂ * (w ^ 2 / h₂ ^ 4) + B₁ * B₂) := by
      calc (A₁ * u + B₁) * (A₂ * u + B₂) = A₁ * A₂ * u ^ 2 + (A₁ * B₂ + A₂ * B₁) * u + B₁ * B₂ :=
              by ring
        _ = (A₁ * A₂ + A₁ * B₂ + A₂ * B₁) * u + (A₁ * A₂ * (w ^ 2 / h₂ ^ 4) + B₁ * B₂) := by
              rw [hu_sq, hα_w]; ring
    rw [hmul_u] at hv₂_mul
    have hgoal_eq : (v₂ * A₃ + (A₁ * A₂ + A₁ * B₂ + A₂ * B₁)) * u +
        (v₂ * B₃ + (A₁ * A₂ * (w ^ 2 / h₂ ^ 4) + B₁ * B₂)) =
        v₂ * (A₃ * u + B₃) +
          ((A₁ * A₂ + A₁ * B₂ + A₂ * B₁) * u + (A₁ * A₂ * (w ^ 2 / h₂ ^ 4) + B₁ * B₂)) := by ring
    rw [hgoal_eq, hv₂_mul, CharTwo.add_self_eq_zero]
  have hA₁ : A₁ ∈ subFieldHalf E m := add_mem (pow_mem hh₂_mem 2) hh₂_mem
  have hB₁ : B₁ ∈ subFieldHalf E m :=
    add_mem (add_mem (pow_mem hh₂_mem 2) (div_mem hw_mem hh₂_mem)) hh₂_mem
  have hA₂ : A₂ ∈ subFieldHalf E m := add_mem hhs_mem (pow_mem hh₂_mem 2)
  have hB₂ : B₂ ∈ subFieldHalf E m := mul_mem hhs_mem hT_mem
  have hA₃ : A₃ ∈ subFieldHalf E m := add_mem hh₂_mem hhs_mem
  have hB₃ : B₃ ∈ subFieldHalf E m := add_mem (add_mem (div_mem hw_mem hh₂_mem) hh₂_mem) hB₂
  obtain ⟨hP0, hQ0⟩ := not_mem_subFieldHalf_linear_eq_zero hu_not
    (add_mem (mul_mem hv₂_mem hA₃)
      (add_mem (add_mem (mul_mem hA₁ hA₂) (mul_mem hA₁ hB₂)) (mul_mem hA₂ hB₁)))
    (add_mem (mul_mem hv₂_mem hB₃)
      (add_mem (mul_mem (mul_mem hA₁ hA₂) (div_mem (pow_mem hw_mem 2) (pow_mem hh₂_mem 4)))
        (mul_mem hB₁ hB₂))) hlin
  have hdet : B₃ * (A₁ * A₂ + A₁ * B₂ + A₂ * B₁) + A₃ * (A₁ * A₂ * (w ^ 2 / h₂ ^ 4) + B₁ * B₂) =
      0 := by
    have heq := congrArg (fun z : E ↦ B₃ * z) hP0
    have heq' := congrArg (fun z : E ↦ A₃ * z) hQ0
    rw [mul_zero] at heq heq'
    have hsum : B₃ * (A₁ * A₂ + A₁ * B₂ + A₂ * B₁) + A₃ * (A₁ * A₂ * (w ^ 2 / h₂ ^ 4) + B₁ * B₂) =
        B₃ * (v₂ * A₃ + (A₁ * A₂ + A₁ * B₂ + A₂ * B₁)) +
          A₃ * (v₂ * B₃ + (A₁ * A₂ * (w ^ 2 / h₂ ^ 4) + B₁ * B₂)) := by
      ring_nf; simp only [h2, mul_zero, add_zero]
    rw [hsum, heq, heq', add_zero]
  refine ⟨hh₂_sq, hw_sq, hσ_idem, ?_⟩
  rw [hσ_h₂]; exact goldType_ii_elim_T hh₂0 hhs0 hT_sq hdet

private lemma goldType_ii_finish {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hxx_ne_cube : ¬ IsCube (x + x ^ 2)) {h₂ w : E}
    (hh₂_sq : h₂ ^ 2 = x + x ^ (2 ^ m)) (hw_sq : w ^ 2 = x ^ (2 ^ m + 1))
    (hw_cases : w = 0 ∨ w = 1 ∨ w = h₂ ∨ w = h₂ + 1) : False := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  set h : E := x + x ^ (2 ^ m); set r : E := x ^ (2 ^ m + 1)
  have hr_cases : r = 1 ∨ r = h := by
    rcases hw_cases with rfl | rfl | rfl | rfl
    · rw [zero_pow two_ne_zero] at hw_sq; exact absurd hw_sq.symm (pow_ne_zero _ hx0)
    · exact Or.inl (by rw [← hw_sq, one_pow])
    · exact Or.inr (by rw [← hw_sq, hh₂_sq])
    · exfalso
      have heq_r : r = h + 1 := by rw [← hw_sq, ← hh₂_sq, CharTwo.add_sq, one_pow]
      have hx1_pow : (x + 1) ^ (2 ^ m + 1) = 0 := by
        rw [pow_succ', add_pow_two_pow, one_pow]
        calc (x + 1) * (x ^ (2 ^ m) + 1) = x ^ (2 ^ m + 1) + (x + x ^ (2 ^ m)) + 1 := by
              rw [pow_succ']; ring
          _ = (h + 1) + h + 1 := by rw [← heq_r]
          _ = 0 := by ring_nf; simp only [h2, mul_zero, add_zero]
      by_contra!
      exact pow_ne_zero (2 ^ m + 1) (fun h0 ↦ hx1 (CharTwo.add_eq_zero.mp h0)) hx1_pow
  set cx : E := x + x ^ 2
  have hcx_norm : cx ^ (2 ^ m + 1) = h := by
    have hcx_q : cx ^ (2 ^ m) = cx + h + h ^ 2 := by
      dsimp only [cx, h]; rw [add_pow_two_pow, ← pow_mul, mul_comm 2, pow_mul, CharTwo.add_sq]
      ring_nf; simp only [h2, mul_zero, zero_add]
    have hx_sq : x ^ 2 = x * h + r := by
      dsimp only [h, r]; rw [pow_succ']; ring_nf; simp only [h2, mul_zero, zero_add]
    have hcx_mul : cx * cx ^ (2 ^ m) = r + r ^ 2 + h * r := by
      have hcx_lin : cx = x * (1 + h) + r := by dsimp only [cx]; rw [hx_sq]; ring
      rw [hcx_q, hcx_lin]
      have hexp : (x * (1 + h) + r) * (x * (1 + h) + r + h + h ^ 2) =
          (x ^ 2 + x * h) * (1 + h ^ 2) + r * (r + h + h ^ 2) := by
        ring_nf; simp only [h2, mul_zero, add_zero]
      rw [hexp, hx_sq]; ring_nf; simp only [h2, mul_zero, add_zero, zero_add]
    rw [pow_succ', hcx_mul]
    rcases hr_cases with hr1 | hrh
    · rw [hr1, one_pow, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · rw [hrh, ← pow_two, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hcx0 : cx ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp (by dsimp only [cx] at h0; linear_combination h0 : x * (x + 1) = 0) with
      rfl | h1
    · exact hx0 rfl
    · exact hx1 (CharTwo.add_eq_zero.mp h1)
  have hnum_eq : x ^ (2 ^ m) + x ^ 4 = h + cx + cx ^ 2 := by
    dsimp only [h, cx]; rw [CharTwo.add_sq, ← pow_mul]; ring_nf; simp only [h2, mul_zero, zero_add]
  have hdiv_eq : (x ^ (2 ^ m) + x ^ 4) / cx = cx + cx ^ (2 ^ m) + 1 := by
    rw [hnum_eq, ← hcx_norm, pow_succ']; field_simp [hcx0]; ring
  refine hxx_ne_cube (isCube_add_sq_of_div_mem_subFieldHalf hm hE hx0 hx1 ?_)
  rw [hdiv_eq]
  exact add_mem (relTraceHalf_mem_subFieldHalf hE cx) (one_mem _)

end CaseTwoHelpers

/-- Over a finite field `E` of order `2 ^ (2 * m)` with `Odd m`, `a ∉ subFieldHalf E m`, `b ≠ 0`,
`c ≠ 0`, `Odd s`, `(s : ZMod (2 * m)) * (m - 2) = 1`, `¬ IsCube b`, and
`c ^ (2 ^ s - 1) / b ^ (2 ^ (2 * s)) ∈ subFieldHalf E m`, the Gold-type pair `goldPairFn m a b c s`
is APN over `E`. -/
theorem goldType_isAPN_ii {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hs_odd : Odd s)
    (hs_inv : (s : ZMod (2 * m)) * ((m : ZMod (2 * m)) - 2) = 1) (hb_nc : ¬ IsCube b)
    (hcb : c ^ (2 ^ s - 1) / b ^ (2 ^ (2 * s)) ∈ subFieldHalf E m) :
    Function.IsAPN (goldPairFn m a b c s) := by
  by_contra hnot
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  obtain ⟨d, x, β, hd0, hx0, hx1, hβ_mem, heq1, heq2⟩ :=
    goldType_contra_system hm hE ha hb0 hnot
  have hmod : 2 * s + 1 ≡ m [MOD 2 * m] := modEq_of_mul_sub_two_eq_one hm hs_inv
  have hcop_s : Nat.Coprime s (2 * m) :=
    (ZMod.isUnit_iff_coprime s (2 * m)).mp (IsUnit.of_mul_eq_one _ hs_inv)
  have hcop_s1 : Nat.Coprime (s + 1) m := coprime_succ_of_modEq hmod
  have hx_s_ne : x ^ (2 ^ s) + x ≠ 0 := by
    intro h
    rcases pow_two_pow_eq_self_of_coprime_mem_subFieldHalf hE hcop_s
        (CharTwo.add_eq_zero.mp h) with rfl | rfl
    · exact hx0 rfl
    · exact hx1 rfl
  have hβ0 : β ≠ 0 := by
    rw [← heq2]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd0) hc0) hx_s_ne
  let v₂ : E := (x ^ 2 + x) ^ (2 ^ (2 * s)) / (x ^ (2 ^ s) + x) ^ (2 ^ s - 1)
  have hv₂_mem : v₂ ∈ subFieldHalf E m :=
    goldType_ii_v2_mem hE hs_odd.pos hmod hd0 hb0 hc0 hβ0 hx_s_ne hβ_mem hcb heq1 heq2
  have hxx_ne_cube : ¬ IsCube (x + x ^ 2) := fun hc ↦ by
    rw [add_comm] at hc; exact hb_nc (isCube_of_prod_eq_one_of_isCube heq1 hc)
  have hx_not : x ∉ subFieldHalf E m := fun hx_mem ↦
    hxx_ne_cube (isCube_of_mem_subFieldHalf hm hE (add_mem hx_mem (pow_mem hx_mem 2)))
  let h : E := x + x ^ (2 ^ m)
  have hh_mem : h ∈ subFieldHalf E m := relTraceHalf_mem_subFieldHalf hE x
  have hh0 : h ≠ 0 := fun h0 ↦ hx_not (mem_subFieldHalf.mpr (CharTwo.add_eq_zero.mp h0).symm)
  have hh1 : h ≠ 1 := by
    intro h1
    have hxq : x ^ (2 ^ m) = x + 1 := by
      rw [← CharTwo.add_eq_zero, ← h1]; dsimp only [h]; ring_nf; simp only [h2, mul_zero, zero_add]
    have hcxx : (x + x ^ 2) ^ (2 ^ m) = x + x ^ 2 := by
      rw [add_pow_two_pow, ← pow_mul, mul_comm 2, pow_mul, hxq, CharTwo.add_sq, one_pow]
      ring_nf; simp only [h2, zero_add]
    exact hxx_ne_cube (isCube_of_mem_subFieldHalf hm hE (mem_subFieldHalf.mpr hcxx))
  obtain ⟨hh₂_sq, hw_sq, hσ_idem, hrel⟩ :=
    goldType_ii_rel hE hmod hx_not hx_s_ne hv₂_mem rfl
  let h₂ := h ^ (2 ^ (2 * s)); let w := (x ^ (2 ^ m + 1)) ^ (2 ^ (2 * s))
  let σ : E →+* E :=
    { toFun := fun z ↦ z ^ (2 ^ (s + 1)), map_one' := one_pow _,
      map_mul' := fun y z ↦ mul_pow y z _, map_zero' := zero_pow (pow_ne_zero _ two_ne_zero),
      map_add' := fun y z ↦ add_pow_two_pow _ y z }
  have hh₂_mem : h₂ ∈ subFieldHalf E m := pow_mem hh_mem _
  have hw_mem : w ∈ subFieldHalf E m := pow_mem (pow_two_pow_add_one_mem_subFieldHalf hE x) _
  have hh₂0 : h₂ ≠ 0 := pow_ne_zero _ hh0
  have hh₂1 : h₂ ≠ 1 := fun h1 ↦ hh1 (by
    have hsq : h₂ ^ 2 = h := hh₂_sq
    rw [h1, one_pow] at hsq; exact hsq.symm)
  have hc₀_ne : σ h₂ ≠ h₂ := fun heq ↦ by
    change h₂ ^ (2 ^ (s + 1)) = h₂ at heq
    rcases pow_two_pow_subFieldHalf_coprime hh₂_mem hcop_s1 heq with h0 | h1
    · exact hh₂0 h0
    · exact hh₂1 h1
  exact goldType_ii_finish hm hE hx0 hx1 hxx_ne_cube hh₂_sq hw_sq
    (goldType_ii_quartic_roots h₂ w σ hσ_idem hh₂_mem hh₂0 hh₂1 hc₀_ne hw_mem hrel)

end Papers.arxiv_2101_11535
