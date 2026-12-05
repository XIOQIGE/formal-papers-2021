module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Arnaud Fobasso
   Tchinda, Yuming Feng, Selestin Ndjeya, "A non commutative generalization BL-rings",
   arXiv:2104.08907v1, https://arxiv.org/abs/2104.08907v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08907.OreSubringNoetherian

/-!
# Right Noetherianity of Differential Ore Subrings (`ℚ + A * X`)

This module proves that for any differential field `(K, δ')` over `ℚ` (`[Field K]`,
`σ = AlgHom.id ℚ K`, `ker δ' = ℚ`, and `∃ t, δ' t = 1`), the subring
`leftConstSubring hσ δ' = ℚ + OreExtension σ δ' * X` is right Noetherian
(`IsNoetherianRing (leftConstSubring hσ δ')ᵐᵒᵖ`), using the iterated Leibniz/Wronskian bound for
linear homogeneous differential equations `∑ k, a k * δ'^[k] c = 0` over `ker δ' = ℚ` together
with the two-generator identity for `(w * A) * X` as a right `leftConstSubring`-module.

## Main declarations

- `Papers.arxiv_2104_08907.isNoetherianRing_op_leftConstSubring`:
  `IsNoetherianRing (leftConstSubring hσ δ')ᵐᵒᵖ`.

## Formalization Notes

Used in the Example 3.11(1) counterexample (`README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2104_08907

noncomputable section OreSubringRightNoetherian

open TauCeti TauCeti.OreExtension

section RightNoetherian

private lemma delta_map_mul_id {K : Type*} [CommRing K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (hσ : σ = AlgHom.id ℚ K) (δ' : SigmaDerivation σ) (x y : K) :
    δ' (x * y) = x * δ' y + δ' x * y := by
  have hx : σ x = x := AlgHom.congr_fun hσ x
  rw [δ'.leibniz, hx]

private lemma delta_iterate_mul {K : Type*} [CommRing K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (hσ : σ = AlgHom.id ℚ K) (δ' : SigmaDerivation σ)
    (k : ℕ) (x y : K) :
    (δ' : K → K)^[k] (x * y) =
      ∑ r ∈ Finset.range (k + 1),
        (k.choose r : K) * (δ' : K → K)^[k - r] x * (δ' : K → K)^[r] y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hsplit : ∀ r ∈ Finset.range (k + 1),
        δ' ((k.choose r : K) * (δ' : K → K)^[k - r] x * (δ' : K → K)^[r] y) =
          (k.choose r : K) * (δ' : K → K)^[k + 1 - r] x * (δ' : K → K)^[r] y +
            (k.choose r : K) * (δ' : K → K)^[k - r] x * (δ' : K → K)^[r + 1] y := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsm : (k.choose r : K) * ((δ' : K → K)^[k - r] x * (δ' : K → K)^[r] y) =
          (k.choose r : ℚ) • ((δ' : K → K)^[k - r] x * (δ' : K → K)^[r] y) := by
        rw [Algebra.smul_def]
        congr 1
        exact (map_natCast (algebraMap ℚ K) (k.choose r)).symm
      have hsm' : (k.choose r : K) * δ' ((δ' : K → K)^[k - r] x * (δ' : K → K)^[r] y) =
          (k.choose r : ℚ) • δ' ((δ' : K → K)^[k - r] x * (δ' : K → K)^[r] y) := by
        rw [Algebra.smul_def]
        congr 1
        exact (map_natCast (algebraMap ℚ K) (k.choose r)).symm
      rw [mul_assoc, hsm, ← SigmaDerivation.coe_toLinearMap, map_smul,
        SigmaDerivation.coe_toLinearMap, ← hsm', delta_map_mul_id hσ δ', mul_add]
      have hsub1 : k - r + 1 = k + 1 - r := by omega
      rw [← Function.iterate_succ_apply' (δ' : K → K) (k - r) x, Nat.succ_eq_add_one, hsub1,
        ← Function.iterate_succ_apply' (δ' : K → K) r y, Nat.succ_eq_add_one]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Function.iterate_zero, id_eq, Nat.add_sub_add_right]
    have hchoose : ∀ r : ℕ,
        ((k + 1).choose (r + 1) : K) * (δ' : K → K)^[k - r] x * (δ' : K → K)^[r + 1] y =
          (k.choose r : K) * (δ' : K → K)^[k - r] x * (δ' : K → K)^[r + 1] y +
            (k.choose (r + 1) : K) * (δ' : K → K)^[k - r] x * (δ' : K → K)^[r + 1] y := by
      intro r
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [Finset.sum_congr rfl fun r _ ↦ hchoose r, Finset.sum_add_distrib]
    have hshift :
        (∑ r ∈ Finset.range (k + 1),
          (k.choose r : K) * (δ' : K → K)^[k + 1 - r] x * (δ' : K → K)^[r] y) =
        (δ' : K → K)^[k + 1] x * y +
          ∑ r ∈ Finset.range (k + 1),
            (k.choose (r + 1) : K) * (δ' : K → K)^[k - r] x * (δ' : K → K)^[r + 1] y := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Function.iterate_zero, id_eq]
      rw [add_comm _ ((δ' : K → K)^[k + 1] x * y)]
      refine congrArg ((δ' : K → K)^[k + 1] x * y + ·) ?_
      conv_rhs => rw [Finset.sum_range_succ (n := k)]
      simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hsub : k + 1 - (r + 1) = k - r := by omega
      rw [hsub]
    rw [hshift]
    ring

private lemma ode_wronskian_bound {K : Type*} [Field K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (hσ : σ = AlgHom.id ℚ K) (δ' : SigmaDerivation σ)
    (hker : ∀ x : K, δ' x = 0 → ∃ q : ℚ, algebraMap ℚ K q = x) :
    ∀ (n : ℕ) (a : ℕ → K), a n ≠ 0 →
      ∀ (m : ℕ) (c : Fin m → K), LinearIndependent ℚ c →
        (∀ i : Fin m, ∑ k ∈ Finset.range (n + 1), a k * (δ' : K → K)^[k] (c i) = 0) →
        m ≤ n := by
  intro n
  induction n with
  | zero =>
    intro a ha0 m c hli heq
    by_contra hm
    have hm_pos : 0 < m := by omega
    have h0 := heq ⟨0, hm_pos⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Function.iterate_zero,
      id_eq] at h0
    have hc0 : c ⟨0, hm_pos⟩ = 0 := (mul_eq_zero.mp h0).resolve_left ha0
    exact (hli.ne_zero ⟨0, hm_pos⟩) hc0
  | succ n ih =>
    intro a han m c hli heq
    cases m with
    | zero => exact Nat.zero_le _
    | succ m' =>
      let c0 : K := c 0
      have hc0 : c0 ≠ 0 := hli.ne_zero 0
      let y : Fin m' → K := fun j ↦ c0⁻¹ * c j.succ
      let u : Fin m' → K := fun j ↦ δ' (y j)
      have huli : LinearIndependent ℚ u := by
        rw [Fintype.linearIndependent_iff]
        intro q hq
        have hδ_sum : δ' (∑ j : Fin m', q j • y j) = 0 := by
          rw [map_sum]
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hq
          rw [← SigmaDerivation.coe_toLinearMap, map_smul, SigmaDerivation.coe_toLinearMap]
        obtain ⟨q0, hq0⟩ := hker _ hδ_sum
        have hrel : (-q0) • c 0 + ∑ j : Fin m', q j • c j.succ = 0 := by
          have hmul : c0 * (∑ j : Fin m', q j • y j) = c0 * algebraMap ℚ K q0 :=
            congrArg (c0 * ·) hq0.symm
          have hLHS : c0 * (∑ j : Fin m', q j • y j) = ∑ j : Fin m', q j • c j.succ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, mul_comm c0 (algebraMap ℚ K (q j)),
              mul_assoc, mul_inv_cancel_left₀ hc0]
          have hRHS : c0 * algebraMap ℚ K q0 = q0 • c 0 := by
            rw [Algebra.smul_def, mul_comm]
          rw [hLHS, hRHS] at hmul
          rw [neg_smul, neg_add_eq_zero, hmul]
        let qfull : Fin (m' + 1) → ℚ := Fin.cons (-q0) q
        have hrel' : ∑ i : Fin (m' + 1), qfull i • c i = 0 := by
          rw [Fin.sum_univ_succ]
          exact hrel
        have hzero := Fintype.linearIndependent_iff.mp hli qfull hrel'
        intro j
        exact hzero j.succ
      let f : ℕ → ℕ → K := fun k s ↦
        if s + 1 ≤ k then a k * (k.choose (s + 1) : K) * (δ' : K → K)^[k - (s + 1)] c0 else 0
      let b : ℕ → K := fun s ↦ ∑ k ∈ Finset.range (n + 2), f k s
      have hbn : b n ≠ 0 := by
        dsimp [b]
        rw [Finset.sum_range_succ]
        have hrest : ∑ k ∈ Finset.range (n + 1), f k n = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hlt : k < n + 1 := Finset.mem_range.mp hk
          simp only [f, show ¬ (n + 1 ≤ k) by omega, ↓reduceIte]
        rw [hrest, zero_add]
        simp only [f, le_rfl, ↓reduceIte, Nat.sub_self, Nat.choose_self, Nat.cast_one, mul_one,
          Function.iterate_zero, id_eq]
        exact mul_ne_zero han hc0
      have hbu : ∀ j : Fin m',
          ∑ s ∈ Finset.range (n + 1), b s * (δ' : K → K)^[s] (u j) = 0 := by
        intro j
        have hcj : c0 * y j = c j.succ := mul_inv_cancel_left₀ hc0 _
        have horig := heq j.succ
        rw [← hcj] at horig
        have hexp : ∀ k ∈ Finset.range (n + 2),
            a k * (δ' : K → K)^[k] (c0 * y j) =
              a k * (δ' : K → K)^[k] c0 * y j +
                ∑ s ∈ Finset.range (n + 1), f k s * (δ' : K → K)^[s] (u j) := by
          intro k hk
          have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [delta_iterate_mul hσ δ' k c0 (y j), Finset.mul_sum, Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
            Function.iterate_zero, id_eq]
          rw [add_comm]
          congr 1
          · rw [mul_assoc]
          · have hsplit_s :
                ∑ s ∈ Finset.range (n + 1), f k s * (δ' : K → K)^[s] (u j) =
                  ∑ s ∈ Finset.range k,
                    a k * ((k.choose (s + 1) : K) * (δ' : K → K)^[k - (s + 1)] c0 *
                      (δ' : K → K)^[s + 1] (y j)) := by
              have hsplit := Finset.sum_range_add_sum_Ico
                (fun s ↦ f k s * (δ' : K → K)^[s] (u j)) hkn
              rw [← hsplit]
              have htail : ∑ s ∈ Finset.Ico k (n + 1), f k s * (δ' : K → K)^[s] (u j) = 0 := by
                refine Finset.sum_eq_zero fun s hs ↦ ?_
                have hks : k ≤ s := (Finset.mem_Ico.mp hs).1
                simp only [f, show ¬ (s + 1 ≤ k) by omega, ↓reduceIte, zero_mul]
              rw [htail, add_zero]
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hsk : s + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hs)
              simp only [f, hsk, ↓reduceIte]
              dsimp [u]
              rw [← Function.iterate_succ_apply (δ' : K → K) s (y j)]
              change a k * (k.choose (s + 1) : K) * (δ' : K → K)^[k - (s + 1)] c0 *
                  (δ' : K → K)^[s + 1] (y j) = _
              ring
            exact hsplit_s.symm
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib] at horig
        have hc0_term :
            (∑ k ∈ Finset.range (n + 2), a k * (δ' : K → K)^[k] c0 * y j) = 0 := by
          have heq0 := heq 0
          rw [← Finset.sum_mul, heq0, zero_mul]
        rw [hc0_term, zero_add, Finset.sum_comm] at horig
        have hfinal :
            ∑ s ∈ Finset.range (n + 1), b s * (δ' : K → K)^[s] (u j) =
              ∑ s ∈ Finset.range (n + 1),
                ∑ k ∈ Finset.range (n + 2), f k s * (δ' : K → K)^[s] (u j) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp [b]
          rw [Finset.sum_mul]
        rw [hfinal]
        exact horig
      exact Nat.succ_le_succ (ih b hbn m' u huli hbu)

private lemma coeff_monomial_mul_C_zero {K : Type*} [DivisionRing K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (hσ : σ = AlgHom.id ℚ K) (δ' : SigmaDerivation σ)
    (k : ℕ) (a c : K) :
    coeff (monomial (σ := σ) (δ := δ') k a * C c) 0 = a * (δ' : K → K)^[k] c := by
  induction k generalizing c with
  | zero =>
    simp [monomial_zero_left, ← C_mul, coeff_C]
  | succ k ih =>
    have hmul : monomial (σ := σ) (δ := δ') (k + 1) a = monomial k a * X := by
      rw [← C_mul_X_pow_eq_monomial, pow_succ, ← mul_assoc, C_mul_X_pow_eq_monomial]
    have hcσ : σ c = c := AlgHom.congr_fun hσ c
    rw [hmul, mul_assoc, X_mul_C, hcσ, mul_add, ← mul_assoc, coeff_add,
      coeff_mul_X_zero, zero_add, ih (δ' c), Function.iterate_succ_apply]

private lemma coeff_mul_C_zero {K : Type*} [DivisionRing K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (hσ : σ = AlgHom.id ℚ K) (δ' : SigmaDerivation σ)
    (w : OreExtension σ δ') (c : K) :
    coeff (w * C c) 0 =
      ∑ k ∈ Finset.range (w.natDegree + 1), coeff w k * (δ' : K → K)^[k] c := by
  have hw_eq : w = ∑ k ∈ Finset.range (w.natDegree + 1), monomial k (coeff w k) := by
    ext n
    rw [finsetSum_coeff]
    by_cases hn : n < w.natDegree + 1
    · rw [Finset.sum_eq_single n]
      · simp [coeff_monomial]
      · intro b _ hbn; simp [coeff_monomial, hbn]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hn))
    · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (Nat.le_of_not_lt hn))]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < w.natDegree + 1 := Finset.mem_range.mp hk
      simp [coeff_monomial, show k ≠ n by omega]
  conv_lhs => rw [hw_eq, Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ coeff_monomial_mul_C_zero hσ δ' k (coeff w k) c

private lemma exists_right_split_X {K : Type*} [Field K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (hσ : σ = AlgHom.id ℚ K) (δ' : SigmaDerivation σ)
    {t : K} (ht : δ' t = 1) (b : OreExtension σ δ') :
    ∃ r₁ r₂ : leftConstSubring hσ δ', b * X = X * r₁.1 + (C t * X) * r₂.1 := by
  have hbasis : ∀ (k : ℕ) (f : K),
      monomial (σ := σ) (δ := δ') k f * X =
        X * (C (t * f) * X ^ (k + 1)) + (C t * X) * (-C f * X ^ (k + 1)) := by
    intro k f
    have hpow_X : (X : OreExtension σ δ') ^ k * X = X ^ (k + 1) := (pow_succ X k).symm
    have h1 : X * C (σ := σ) (δ := δ') (t * f) =
        C (t * f) * X + C f + C (t * δ' f) := by
      have ht_mul : δ' (t * f) = f + t * δ' f := by
        rw [delta_map_mul_id hσ δ', ht, one_mul, add_comm]
      rw [X_mul_C, AlgHom.congr_fun hσ, AlgHom.id_apply, ht_mul, map_add, add_assoc]
    have h2 : C (σ := σ) (δ := δ') t * (X * (-C f)) =
        -(C (t * f) * X) - C (t * δ' f) := by
      rw [mul_neg, X_mul_C, AlgHom.congr_fun hσ, AlgHom.id_apply, mul_neg, mul_add,
        ← mul_assoc, ← C_mul, ← C_mul]
      abel
    calc
      monomial (σ := σ) (δ := δ') k f * X
        = (C f * X ^ k) * X := by rw [C_mul_X_pow_eq_monomial]
      _ = C f * X ^ (k + 1) := by rw [mul_assoc, hpow_X]
      _ = (C (t * f) * X + C f + C (t * δ' f) + (-(C (t * f) * X) - C (t * δ' f))) *
            X ^ (k + 1) := by
          congr 1; abel
      _ = (X * C (t * f) + C t * (X * (-C f))) * X ^ (k + 1) := by rw [← h1, ← h2]
      _ = X * (C (t * f) * X ^ (k + 1)) + (C t * X) * (-C f * X ^ (k + 1)) := by
          rw [add_mul]
          simp only [mul_neg, neg_mul, mul_assoc]
  induction b using induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | add k f p _ _ ih =>
    rcases ih with ⟨r₁, r₂, hp⟩
    let u₁ : OreExtension σ δ' := C (t * f) * X ^ k
    let u₂ : OreExtension σ δ' := -C f * X ^ k
    have hm1 : C (σ := σ) (δ := δ') (t * f) * X ^ (k + 1) ∈ leftConstSubring hσ δ' := by
      rw [pow_succ, ← mul_assoc]
      exact mul_X_mem_leftConstSubring hσ δ' u₁
    have hm2 : (-C (σ := σ) (δ := δ') f) * X ^ (k + 1) ∈ leftConstSubring hσ δ' := by
      rw [pow_succ, ← mul_assoc]
      exact mul_X_mem_leftConstSubring hσ δ' u₂
    refine ⟨⟨C (t * f) * X ^ (k + 1), hm1⟩ + r₁, ⟨-C f * X ^ (k + 1), hm2⟩ + r₂, ?_⟩
    rw [add_mul, hbasis k f, hp]
    change _ = X * (C (t * f) * X ^ (k + 1) + r₁.1) +
      (C t * X) * (-C f * X ^ (k + 1) + r₂.1)
    rw [mul_add, mul_add]
    abel

/-- `leftConstSubring hσ δ'` is a right Noetherian ring whenever `[Field K]`, `σ = id`,
`ker δ' = ℚ`, and `∃ t, δ' t = 1`. -/
theorem isNoetherianRing_op_leftConstSubring {K : Type*} [Field K] [Algebra ℚ K]
    {σ : K →ₐ[ℚ] K} (hσ : σ = AlgHom.id ℚ K) (δ' : SigmaDerivation σ)
    (hker : ∀ x : K, δ' x = 0 → ∃ q : ℚ, algebraMap ℚ K q = x)
    {t : K} (ht : δ' t = 1) :
    IsNoetherianRing (leftConstSubring hσ δ')ᵐᵒᵖ := by
  classical
  let R₂ := leftConstSubring hσ δ'
  let B := OreExtension σ δ'
  let M_op : Ideal R₂ᵐᵒᵖ :=
    { carrier := {z : R₂ᵐᵒᵖ | leftConstProj hσ δ' z.unop = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        change leftConstProj hσ δ' (_ + _) = 0
        rw [map_add, ha, hb, add_zero]
      smul_mem' := fun r z hz ↦ by
        change leftConstProj hσ δ' (z.unop * r.unop) = 0
        rw [map_mul, hz, zero_mul] }
  rw [isNoetherianRing_iff, isNoetherian_iff_submodule_quotient (S := M_op)]
  refine ⟨⟨fun V ↦ ?_⟩, ⟨fun U ↦ ?_⟩⟩
  · by_cases hV : V = ⊥
    · rw [hV]; exact Submodule.fg_bot
    · obtain ⟨v₀, hv₀V, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      let V_B : Set B := {b : B | ∃ v : M_op, v ∈ V ∧ v.1.unop.1 = b}
      have hv₀_B : v₀.1.unop.1 ∈ V_B := ⟨v₀, hv₀V, rfl⟩
      have hv₀_B_ne : v₀.1.unop.1 ≠ 0 := fun h0 ↦
        hv₀_ne (Subtype.ext <| MulOpposite.unop_injective <| Subtype.ext h0)
      have hVB_zero : (0 : B) ∈ V_B := ⟨0, V.zero_mem, rfl⟩
      have hVB_add : ∀ {a b : B}, a ∈ V_B → b ∈ V_B → a + b ∈ V_B := by
        rintro _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
        exact ⟨v₁ + v₂, V.add_mem hv₁ hv₂, rfl⟩
      have hVB_neg : ∀ {a : B}, a ∈ V_B → -a ∈ V_B := by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨-v, V.neg_mem hv, rfl⟩
      have hVB_mulR : ∀ (b : B) (r : R₂), b ∈ V_B → b * r.1 ∈ V_B := by
        rintro _ r ⟨v, hv, rfl⟩
        refine ⟨MulOpposite.op r • v, V.smul_mem (MulOpposite.op r) hv, ?_⟩
        rfl
      have hVB_coeff0 : ∀ b ∈ V_B, coeff b 0 = 0 := by
        rintro _ ⟨⟨v, hvM⟩, _, rfl⟩
        exact (leftConstProj_eq_zero_iff hσ δ' v.unop).mp hvM
      let K_op : Ideal Bᵐᵒᵖ :=
        { carrier := {z : Bᵐᵒᵖ | ∀ a : B, (z.unop * a) * X ∈ V_B}
          zero_mem' := fun a ↦ by simp [hVB_zero]
          add_mem' := fun hx hy a ↦ by
            simpa only [MulOpposite.unop_add, add_mul] using hVB_add (hx a) (hy a)
          smul_mem' := fun r z hz a ↦ by
            change ((z.unop * r.unop) * a) * X ∈ V_B
            rw [mul_assoc z.unop r.unop a]
            exact hz (r.unop * a) }
      let W : Ideal Bᵐᵒᵖ := Ideal.span (MulOpposite.op '' V_B)
      have hWK : W ≤ K_op := Ideal.span_le.mpr <| by
        rintro _ ⟨b, hb, rfl⟩ a
        change (b * a) * X ∈ V_B
        rw [mul_assoc]
        exact hVB_mulR b ⟨a * X, mul_X_mem_leftConstSubring hσ δ' a⟩ hb
      have hW_ne : W ≠ ⊥ := fun hbot ↦ hv₀_B_ne <| by
        have hmem : MulOpposite.op v₀.1.unop.1 ∈ W :=
          Ideal.subset_span ⟨v₀.1.unop.1, hv₀_B, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact congrArg MulOpposite.unop hmem
      have _ : IsPrincipalIdealRing Bᵐᵒᵖ :=
        isPrincipalIdealRing_mulOpposite_iff.mpr (by rw [hσ]; exact Function.surjective_id)
      let w : B := (Submodule.IsPrincipal.generator W).unop
      have hWw : W = Ideal.span {MulOpposite.op w} := by
        simp [w]
      have hw_ne : w ≠ 0 := fun hw0 ↦ hW_ne <| by
        rw [hWw, hw0, MulOpposite.op_zero, Ideal.span_singleton_eq_bot]
      have hw_mem_W : MulOpposite.op w ∈ W := by
        rw [hWw]; exact Ideal.subset_span (Set.mem_singleton _)
      have hw_mul_V : ∀ z : B, MulOpposite.op z ∈ W → z * X ∈ V_B := fun z hz ↦ by
        simpa using hWK hz 1
      have hX_rat : ∀ q : ℚ,
          (X : B) * C (algebraMap ℚ K q) = C (algebraMap ℚ K q) * X := fun q ↦ by
        rw [X_mul_C, AlgHom.congr_fun hσ, SigmaDerivation.map_algebraMap, map_zero, add_zero]
        simp
      have hXpow_rat : ∀ (q : ℚ) (n : ℕ),
          C (σ := σ) (δ := δ') (algebraMap ℚ K q) * X ^ n =
            X ^ n * C (algebraMap ℚ K q) := by
        intro q n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← hX_rat q, ← mul_assoc]
      have hcomm_rat : ∀ (q : ℚ) (p : B),
          C (σ := σ) (δ := δ') (algebraMap ℚ K q) * p = p * C (algebraMap ℚ K q) := by
        intro q p
        induction p using induction_on with
        | zero => simp
        | add n a r _ _ ih =>
          rw [mul_add, add_mul, ih]
          congr 1
          rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, ← C_mul, mul_comm (algebraMap ℚ K q) a,
            C_mul, mul_assoc, hXpow_rat q n, ← mul_assoc]
      have hsmul_rat : ∀ (q : ℚ) (b : B), q • b = b * C (algebraMap ℚ K q) := fun q b ↦ by
        rw [← IsScalarTower.algebraMap_smul K q b, smul_eq_C_mul]
        exact hcomm_rat q b
      let V_Q : Submodule ℚ B :=
        { carrier := V_B
          zero_mem' := hVB_zero
          add_mem' := hVB_add
          smul_mem' := fun q b hb ↦ by
            change q • b ∈ V_B
            rw [hsmul_rat q b]
            exact hVB_mulR b ⟨C (algebraMap ℚ K q), algebraMap_rat_mem_leftConstSubring hσ δ' q⟩
              hb }
      let J_Q : Submodule ℚ B :=
        { carrier := {z : B | ∃ u : B, z = (w * u) * X}
          zero_mem' := ⟨0, by simp⟩
          add_mem' := by
            rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
            exact ⟨u₁ + u₂, by rw [mul_add, add_mul]⟩
          smul_mem' := by
            rintro q _ ⟨u, rfl⟩
            refine ⟨u * C (algebraMap ℚ K q), ?_⟩
            rw [hsmul_rat q ((w * u) * X), mul_assoc (w * u) X, hX_rat q,
              ← mul_assoc (w * u), mul_assoc w u] }
      have hQ_fg : (V_Q.map J_Q.mkQ).FG := by
        refine isFG_rat_quotient_of_bound (N := w.natDegree) fun m v hvV hli ↦ ?_
        have hvb_ex : ∀ i : Fin m, ∃ b : B, v i = w * b := fun i ↦ by
          have hmemW : MulOpposite.op (v i) ∈ W := Ideal.subset_span ⟨v i, hvV i, rfl⟩
          rw [hWw] at hmemW
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmemW
          refine ⟨r.unop, ?_⟩
          have hr' : MulOpposite.op (w * r.unop) = MulOpposite.op (v i) := by
            rw [MulOpposite.op_mul, MulOpposite.op_unop]
            exact hr
          exact (MulOpposite.op_injective hr').symm
        choose b hb_eq using hvb_ex
        have hdecomp_ex : ∀ i : Fin m, ∃ (c : K) (u : B), b i = C c + u * X :=
          fun i ↦ exists_add_mul_X δ' (b i)
        choose c u hcu using hdecomp_ex
        have hvi_eq : ∀ i : Fin m, v i = w * C (c i) + (w * u i) * X := fun i ↦ by
          rw [hb_eq i, hcu i, mul_add, mul_assoc w (u i) X]
        have hc_indep : LinearIndependent ℚ c := by
          rw [Fintype.linearIndependent_iff]
          intro f hf
          have hsum_in_JQ : (∑ i : Fin m, f i • v i) ∈ J_Q := by
            refine ⟨∑ i : Fin m, u i * C (algebraMap ℚ K (f i)), ?_⟩
            have hterm : ∀ i : Fin m, f i • v i =
                w * C (f i • c i) + (w * (u i * C (algebraMap ℚ K (f i)))) * X := fun i ↦ by
              rw [hvi_eq i, hsmul_rat (f i), add_mul, mul_assoc w (C (c i)),
                ← C_mul, mul_comm (c i) (algebraMap ℚ K (f i)), ← Algebra.smul_def,
                mul_assoc (w * u i) X, hX_rat (f i), ← mul_assoc (w * u i), mul_assoc w (u i)]
            calc
              ∑ i : Fin m, f i • v i
                = ∑ i : Fin m,
                    (w * C (f i • c i) + (w * (u i * C (algebraMap ℚ K (f i)))) * X) :=
                    Finset.sum_congr rfl fun i _ ↦ hterm i
              _ = w * C (∑ i : Fin m, f i • c i) +
                    (w * ∑ i : Fin m, u i * C (algebraMap ℚ K (f i))) * X := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum,
                    ← Finset.sum_mul, ← Finset.mul_sum]
              _ = (w * ∑ i : Fin m, u i * C (algebraMap ℚ K (f i))) * X := by
                  rw [hf, map_zero, mul_zero, zero_add]
          have hmk0 : ∑ i : Fin m, f i • J_Q.mkQ (v i) = 0 := by
            change ∑ i : Fin m, J_Q.mkQ (f i • v i) = 0
            rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact hsum_in_JQ
          exact (Fintype.linearIndependent_iff.mp hli) f hmk0
        have heq_ode : ∀ i : Fin m,
            ∑ k ∈ Finset.range (w.natDegree + 1), coeff w k * (δ' : K → K)^[k] (c i) = 0 := by
          intro i
          rw [← coeff_mul_C_zero hσ δ' w (c i)]
          have hwu_mem : (w * u i) * X ∈ V_B := hWK hw_mem_W (u i)
          have hwC_mem : w * C (c i) ∈ V_B := by
            have heq : w * C (c i) = v i - (w * u i) * X := by
              rw [hvi_eq i, add_sub_cancel_right]
            rw [heq]
            exact hVB_add (hvV i) (hVB_neg hwu_mem)
          exact hVB_coeff0 _ hwC_mem
        have hcoeff_ne : coeff w w.natDegree ≠ 0 := by
          rw [← leadingCoeff_def]
          exact leadingCoeff_eq_zero.not.mpr hw_ne
        exact ode_wronskian_bound hσ δ' hker w.natDegree (coeff w) hcoeff_ne m c
          hc_indep heq_ode
      rcases hQ_fg with ⟨s, hs⟩
      let liftB : (B ⧸ J_Q) → B :=
        fun x ↦ if hx : x ∈ V_Q.map J_Q.mkQ then (Submodule.mem_map.mp hx).choose else 0
      have hliftB_mem : ∀ x ∈ s, liftB x ∈ V_B := fun x hx ↦ by
        have hxQ : x ∈ V_Q.map J_Q.mkQ := by rw [← hs]; exact Submodule.subset_span hx
        simp only [liftB, hxQ, ↓reduceDIte]
        exact (Submodule.mem_map.mp hxQ).choose_spec.1
      have hliftB_mk : ∀ x ∈ s, J_Q.mkQ (liftB x) = x := fun x hx ↦ by
        have hxQ : x ∈ V_Q.map J_Q.mkQ := by rw [← hs]; exact Submodule.subset_span hx
        simp only [liftB, hxQ, ↓reduceDIte]
        exact (Submodule.mem_map.mp hxQ).choose_spec.2
      let gensB : Finset B := s.image liftB ∪ {w * X, (w * C t) * X}
      have hgensB_VB : ∀ g ∈ gensB, g ∈ V_B := fun g hg ↦ by
        simp only [gensB, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton] at hg
        rcases hg with ⟨x, hx, rfl⟩ | rfl | rfl
        · exact hliftB_mem x hx
        · exact hw_mul_V w hw_mem_W
        · exact hWK hw_mem_W (C t)
      let liftM : B → M_op := fun b ↦ if hb : b ∈ V_B then hb.choose else 0
      have hliftM_mem : ∀ b, b ∈ V_B → liftM b ∈ V := fun b hb ↦ by
        simp only [liftM, hb, ↓reduceDIte]
        exact hb.choose_spec.1
      have hliftM_val : ∀ b, b ∈ V_B → (liftM b).1.unop.1 = b := fun b hb ↦ by
        simp only [liftM, hb, ↓reduceDIte]
        exact hb.choose_spec.2
      let gensM : Finset M_op := gensB.image liftM
      have hgensM_V : (gensM : Set M_op) ⊆ V := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_image] at hx
        rcases hx with ⟨g, hg, rfl⟩
        exact hliftM_mem g (hgensB_VB g hg)
      refine ⟨gensM, le_antisymm (Submodule.span_le.mpr hgensM_V) fun v₀ hv₀V ↦ ?_⟩
      let b₀ : B := v₀.1.unop.1
      have hb₀_VB : b₀ ∈ V_B := ⟨v₀, hv₀V, rfl⟩
      have hb₀_Q : J_Q.mkQ b₀ ∈ Submodule.span ℚ (s : Set (B ⧸ J_Q)) := by
        rw [hs]; exact Submodule.mem_map_of_mem hb₀_VB
      have hs_eq : (s : Set (B ⧸ J_Q)) = J_Q.mkQ '' (s.image liftB : Set B) := by
        ext x; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨fun hx ↦ ⟨liftB x, ⟨x, hx, rfl⟩, hliftB_mk x hx⟩,
          fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ by rwa [← hxy, hliftB_mk y hy]⟩
      rw [hs_eq, ← Submodule.map_span] at hb₀_Q
      obtain ⟨z, hz_span, hzb₀⟩ := Submodule.mem_map.mp hb₀_Q
      have hspan_rat_to_M : ∀ y ∈ Submodule.span ℚ (s.image liftB : Set B),
          ∃ vz ∈ Submodule.span R₂ᵐᵒᵖ (gensM : Set M_op), vz.1.unop.1 = y := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          have hxg : x ∈ gensB := Finset.mem_union_left _ (Finset.mem_coe.mp hx)
          exact ⟨liftM x, Submodule.subset_span (Finset.mem_coe.mp
            (Finset.mem_image_of_mem liftM hxg)), hliftM_val x (hgensB_VB x hxg)⟩
        | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
        | add _ _ _ _ ha hb =>
          rcases ha with ⟨va, hva, hva_eq⟩
          rcases hb with ⟨vb, hvb, hvb_eq⟩
          exact ⟨va + vb, Submodule.add_mem _ hva hvb, by
            change va.1.unop.1 + vb.1.unop.1 = _; rw [hva_eq, hvb_eq]⟩
        | smul q x _ hx =>
          rcases hx with ⟨vx, hvx, hvx_eq⟩
          let qC : R₂ := ⟨C (algebraMap ℚ K q), algebraMap_rat_mem_leftConstSubring hσ δ' q⟩
          refine ⟨MulOpposite.op qC • vx, Submodule.smul_mem _ _ hvx, ?_⟩
          change vx.1.unop.1 * qC.1 = q • x
          rw [hvx_eq, hsmul_rat q x]
      obtain ⟨vz, hvz_span, hvz_eq⟩ := hspan_rat_to_M z hz_span
      have hbz_J : b₀ - z ∈ J_Q := by
        rw [← Submodule.Quotient.mk_eq_zero J_Q]
        change J_Q.mkQ (b₀ - z) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hzb₀.symm
      rcases hbz_J with ⟨u, hu_eq⟩
      obtain ⟨r₁, r₂, huX⟩ := exists_right_split_X hσ δ' ht u
      let vw1 : M_op := liftM (w * X)
      let vw2 : M_op := liftM ((w * C t) * X)
      have hvw1_mem : vw1 ∈ Submodule.span R₂ᵐᵒᵖ (gensM : Set M_op) :=
        Submodule.subset_span (Finset.mem_coe.mp (Finset.mem_image_of_mem liftM
          (Finset.mem_union_right _ (by simp))))
      have hvw2_mem : vw2 ∈ Submodule.span R₂ᵐᵒᵖ (gensM : Set M_op) :=
        Submodule.subset_span (Finset.mem_coe.mp (Finset.mem_image_of_mem liftM
          (Finset.mem_union_right _ (by simp))))
      have hvw1_val : vw1.1.unop.1 = w * X :=
        hliftM_val _ (hgensB_VB _ (Finset.mem_union_right _ (by simp)))
      have hvw2_val : vw2.1.unop.1 = (w * C t) * X :=
        hliftM_val _ (hgensB_VB _ (Finset.mem_union_right _ (by simp)))
      let vrem : M_op := MulOpposite.op r₁ • vw1 + MulOpposite.op r₂ • vw2
      have hvrem_mem : vrem ∈ Submodule.span R₂ᵐᵒᵖ (gensM : Set M_op) :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hvw1_mem) (Submodule.smul_mem _ _ hvw2_mem)
      have hvrem_val : vrem.1.unop.1 = b₀ - z := by
        change vw1.1.unop.1 * r₁.1 + vw2.1.unop.1 * r₂.1 = b₀ - z
        rw [hvw1_val, hvw2_val, hu_eq, mul_assoc w u X, huX, mul_add]
        simp only [mul_assoc]
      have hv₀_eq : v₀ = vz + vrem := by
        apply Subtype.ext
        apply MulOpposite.unop_injective
        apply Subtype.ext
        change b₀ = vz.1.unop.1 + vrem.1.unop.1
        rw [hvz_eq, hvrem_val, add_sub_cancel]
      rw [hv₀_eq]
      exact Submodule.add_mem _ hvz_span hvrem_mem
  · by_cases hU : U = ⊥
    · rw [hU]; exact Submodule.fg_bot
    · obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      obtain ⟨r_op, rfl⟩ := Submodule.Quotient.mk_surjective M_op u
      have hrM : r_op ∉ M_op := fun hr ↦ hu0 ((Submodule.Quotient.mk_eq_zero M_op).mpr hr)
      have hq0 : leftConstProj hσ δ' r_op.unop ≠ 0 := hrM
      let q : ℚ := leftConstProj hσ δ' r_op.unop
      let qC : R₂ := ⟨C (algebraMap ℚ K q), algebraMap_rat_mem_leftConstSubring hσ δ' q⟩
      let qInvC : R₂ := ⟨C (algebraMap ℚ K q⁻¹), algebraMap_rat_mem_leftConstSubring hσ δ' q⁻¹⟩
      have hsubM : r_op - MulOpposite.op qC ∈ M_op := by
        change leftConstProj hσ δ' (r_op.unop - qC) = 0
        rw [map_sub, leftConstProj_C_rat, sub_self]
      have hmk_eq : Submodule.Quotient.mk (p := M_op) (MulOpposite.op qC) =
          Submodule.Quotient.mk r_op := by
        rw [Submodule.Quotient.eq, ← neg_sub]
        exact M_op.neg_mem hsubM
      have h1U : (Submodule.Quotient.mk (p := M_op) 1) ∈ U := by
        have hmul_eq : MulOpposite.op qInvC * MulOpposite.op qC = 1 := by
          rw [← MulOpposite.op_mul]
          refine congrArg MulOpposite.op (Subtype.ext ?_)
          change C (algebraMap ℚ K q) * C (algebraMap ℚ K q⁻¹) = 1
          rw [← C_mul, ← map_mul, mul_inv_cancel₀ hq0, map_one, C_one]
        have hqU : Submodule.Quotient.mk (p := M_op) (MulOpposite.op qC) ∈ U := hmk_eq ▸ huU
        have := U.smul_mem (MulOpposite.op qInvC) hqU
        rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, hmul_eq] at this
      refine ⟨{Submodule.Quotient.mk (p := M_op) 1}, le_antisymm
        (Submodule.span_le.mpr (by simpa using h1U)) fun x _ ↦ ?_⟩
      obtain ⟨r', rfl⟩ := Submodule.Quotient.mk_surjective M_op x
      have hmk_smul : Submodule.Quotient.mk (p := M_op) r' =
          r' • Submodule.Quotient.mk (p := M_op) 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hmk_smul]
      exact Submodule.smul_mem _ r' (Submodule.subset_span (by simp))

end RightNoetherian

end OreSubringRightNoetherian

end Papers.arxiv_2104_08907
