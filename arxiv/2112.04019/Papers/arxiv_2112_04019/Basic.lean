module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight hierarchy of the Kasami codes", arXiv:2112.04019 (v1),
   https://arxiv.org/abs/2112.04019, DOI: https://doi.org/10.1016/j.disc.2023.113774.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Papers.arxiv_2112_04019.Defs

/-!
# Kasami Codes: Exponential Sums, Basic Parameters, and Joint Non-Vacuity

Proves Lemma 2 (`kasamiCharSum_eq`) evaluating $S(\alpha, \beta)$ across all four branches,
establishes cyclic-shift invariance of $S(\alpha, \beta)$ (`kasamiCharSum_mul_theta_eta`), links
the Hamming weight of $\mathbf{c}(\alpha, \beta)$ to $S(\alpha, \beta)$
(`two_mul_hammingNorm_kasamiWord`), derives the classical parameters
$[2^{2m} - 1, 3m, 2^{2m-1} - 2^{m-1}]$ (`finrank_kasamiCode`, `hammingMinDist_kasamiCode`), and
proves joint inhabitation of the finite-field tower hypotheses (`exists_kasamiFields`) for every
$m \ge 1$.

## Main declarations

* `Papers.arxiv_2112_04019.kasamiCharSum_eq`,
  `Papers.arxiv_2112_04019.kasamiCharSum_mul_theta_eta`.
* `Papers.arxiv_2112_04019.two_mul_hammingNorm_kasamiWord`,
  `Papers.arxiv_2112_04019.kasamiWord_eq_zero_iff`,
  `Papers.arxiv_2112_04019.kasamiWord_injective`,
  `Papers.arxiv_2112_04019.finrank_kasamiCode`,
  `Papers.arxiv_2112_04019.kasamiCode_ne_bot`,
  `Papers.arxiv_2112_04019.hammingMinDist_kasamiCode`,
  `Papers.arxiv_2112_04019.exists_kasamiFields`.

## Source correspondence

* `main.tex` (`arXiv:2112.04019v1`):
  * Section 2, Definition (`\label{K1}` parameters) & Lemma 2:
    `kasamiCharSum_eq`, `kasamiCharSum_mul_theta_eta`, `two_mul_hammingNorm_kasamiWord`,
    `kasamiWord_eq_zero_iff`, `kasamiWord_injective`, `finrank_kasamiCode`,
    `hammingMinDist_kasamiCode`, `exists_kasamiFields`.
-/

public section

namespace Papers.arxiv_2112_04019

open Finset TauCeti

private lemma charP_two_of_alg (E : Type*) [Field E] [Algebra (ZMod 2) E] : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

private lemma zmod_two_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact absurd rfl hz
  · rfl

private lemma zmod_two_add_cancel_outer (a b : ZMod 2) : a + (b + a) = b := by
  have h : a + (b + a) = b + (a + a) := by ring
  rw [h, CharTwo.add_self_eq_zero, add_zero]

private lemma neg_one_pow_zmod_two_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> decide

private lemma neg_one_pow_zmod_two_eq_ite (a : ZMod 2) :
    (-1 : ℤ) ^ a.val = if a = 0 then 1 else -1 := by
  fin_cases a <;> decide

private lemma sum_erase_zero_eq_sum_units {E M : Type*} [GroupWithZero E] [Fintype E]
    [DecidableEq E] [AddCommMonoid M] (g : E → M) :
    ∑ x ∈ (Finset.univ : Finset E).erase 0, g x = ∑ u : Eˣ, g (u : E) :=
  (Finset.sum_bij (fun (u : Eˣ) _ ↦ (u : E))
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Units.ext h)
    (fun y hy ↦ ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl).symm

private lemma sum_neg_one_pow_linearMap_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (φ : V →ₗ[ZMod 2] ZMod 2) (hφ : φ ≠ 0) :
    ∑ x : V, (-1 : ℤ) ^ (φ x).val = 0 := by
  have hex : ∃ y : V, φ y = 1 := by
    by_contra hnot
    push Not at hnot
    apply hφ
    ext y
    by_cases hy0 : φ y = 0
    · exact hy0
    · exact absurd (zmod_two_eq_one_of_ne_zero hy0) (hnot y)
  obtain ⟨y, hy⟩ := hex
  have h1 : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide
  have hneg : (∑ x : V, (-1 : ℤ) ^ (φ x).val) = - ∑ x : V, (-1 : ℤ) ^ (φ x).val := by
    calc
      ∑ x : V, (-1 : ℤ) ^ (φ x).val = ∑ x : V, (-1 : ℤ) ^ (φ (x + y)).val :=
        (Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl).symm
      _ = ∑ x : V, (-1 : ℤ) ^ (φ x).val * (-1 : ℤ) ^ (1 : ZMod 2).val := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_add, hy, neg_one_pow_zmod_two_add]
      _ = - ∑ x : V, (-1 : ℤ) ^ (φ x).val := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [h1, mul_neg_one]
  omega

private lemma sum_units_trace_eq_neg_one {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {a : E} (ha : a ≠ 0) :
    ∑ x : Eˣ, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (a * (x : E))).val = -1 := by
  let φ : E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ Algebra.trace (ZMod 2) E (a * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun r x ↦ by rw [Algebra.mul_smul_comm, map_smul, RingHom.id_apply] }
  have hφ0 : φ ≠ 0 := by
    intro h0
    have htr : Algebra.trace (ZMod 2) E ≠ 0 := Algebra.trace_ne_zero (ZMod 2) E
    have hex : ∃ y : E, Algebra.trace (ZMod 2) E y ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact htr (LinearMap.ext hnot)
    obtain ⟨y, hy⟩ := hex
    have hy' : φ (a⁻¹ * y) = 0 := DFunLike.congr_fun h0 (a⁻¹ * y)
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, mul_inv_cancel₀ ha,
      one_mul] at hy'
    exact hy hy'
  have hsum := sum_neg_one_pow_linearMap_eq_zero φ hφ0
  have hsplit : ∑ x : E, (-1 : ℤ) ^ (φ x).val =
      1 + ∑ x : Eˣ, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) E (a * (x : E))).val := by
    rw [← Finset.add_sum_erase Finset.univ (fun x : E ↦ (-1 : ℤ) ^ (φ x).val)
      (Finset.mem_univ (0 : E)), map_zero φ, ZMod.val_zero, pow_zero, sum_erase_zero_eq_sum_units]
    rfl
  omega

/-! ### Lemma 2 and shift invariance of `S(α, β)` -/

section KasamiCharSumEval

variable {m : ℕ} (F K : Type*) [Field F] [Fintype F]
  [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]

private lemma kasamiCharSum_of_beta_ne_zero (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) (α : K) {β : F} (hβ : β ≠ 0) :
    kasamiCharSum F K α β =
      (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (Algebra.norm F α / β)).val * (-(2 ^ m : ℤ)) - 1 := by
  classical
  have _ : CharP K 2 := charP_two_of_alg K
  have _ : CharP F 2 := charP_two_of_alg F
  rw [kasamiCharSum_def]
  have hnorm0 : Algebra.norm F (0 : K) = 0 := by
    apply (algebraMap F K).injective
    rw [algebraMap_norm_eq_pow_succ hm hF hK, zero_pow (Nat.succ_ne_zero _), map_zero]
  have hT0 :
      1 + ∑ u : Kˣ, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * Algebra.norm F (u : K))).val =
        -(2 ^ m : ℤ) := by
    let f : Kˣ →* Fˣ := Units.map (Algebra.norm F : K →* F)
    have hf_surj : Function.Surjective f := FiniteField.unitsMap_norm_surjective F K
    have hf_ker_card : Fintype.card f.ker = 2 ^ m + 1 := by
      have hmul := Subgroup.card_mul_index f.ker
      have hidx : f.ker.index = Fintype.card Fˣ := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
      rw [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units,
        Fintype.card_units, hF, hK] at hmul
      have hlen : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
        rw [← kasamiLength_def, kasamiLength_eq_mul]
      have h2m : 2 ≤ 2 ^ m := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      rw [hlen, mul_comm (Fintype.card f.ker)] at hmul
      exact Nat.mul_left_cancel (by omega) hmul
    have hfib :
        ∑ u : Kˣ, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * Algebra.norm F (u : K))).val =
          (2 ^ m + 1 : ℤ) *
            ∑ y : Fˣ, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * (y : F))).val := by
      have hfiber_sum : ∀ y : Fˣ,
          ∑ u ∈ Finset.univ.filter (fun u : Kˣ ↦ f u = y),
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * Algebra.norm F (u : K))).val =
            (2 ^ m + 1 : ℤ) *
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * (y : F))).val := by
        intro y
        have hconst : ∀ u ∈ Finset.univ.filter (fun u : Kˣ ↦ f u = y),
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * Algebra.norm F (u : K))).val =
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * (y : F))).val := by
          intro u hu
          have hfu : (f u : F) = (y : F) := congrArg Units.val (Finset.mem_filter.mp hu).2
          simpa [f] using congrArg (fun z ↦ (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * z)).val) hfu
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        obtain ⟨u₀, hu₀⟩ := hf_surj y
        have hcard_fib : (Finset.univ.filter (fun u : Kˣ ↦ f u = y)).card =
            Fintype.card f.ker := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨u, hu⟩ ↦ ⟨u * u₀⁻¹, by
                rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp hu).2, hu₀,
                  mul_inv_cancel]⟩
              invFun := fun ⟨k, hk⟩ ↦ ⟨k * u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul, hu₀]⟩⟩
              left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (inv_mul_cancel_right u u₀)
              right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (mul_inv_cancel_right k u₀) }
        rw [hcard_fib, hf_ker_card]
        norm_cast
      calc
        ∑ u : Kˣ, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * Algebra.norm F (u : K))).val
            = ∑ y : Fˣ, ∑ u ∈ Finset.univ.filter (fun u : Kˣ ↦ f u = y),
                (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * Algebra.norm F (u : K))).val := by
              rw [← Finset.sum_fiberwise Finset.univ f
                (fun u : Kˣ ↦ (-1 : ℤ) ^
                  (Algebra.trace (ZMod 2) F (β * Algebra.norm F (u : K))).val)]
        _ = ∑ y : Fˣ, (2 ^ m + 1 : ℤ) *
                (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * (y : F))).val :=
              Finset.sum_congr rfl fun y _ ↦ hfiber_sum y
        _ = (2 ^ m + 1 : ℤ) *
                ∑ y : Fˣ, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * (y : F))).val := by
              rw [← Finset.mul_sum]
    rw [hfib, sum_units_trace_eq_neg_one hβ]
    ring
  let c : K := α ^ (2 ^ m) / algebraMap F K β
  have hβ_map_ne : algebraMap F K β ≠ 0 := (map_ne_zero _).mpr hβ
  have hc_pow : c ^ (2 ^ m) = α / algebraMap F K β := by
    rw [div_pow, ← pow_mul, ← pow_add, ← two_mul, ← hK, FiniteField.pow_card,
      ← map_pow, ← hF, FiniteField.pow_card]
  have hnorm_shift : ∀ u : K,
      Algebra.trace (ZMod 2) K (α * (u + c)) +
        Algebra.trace (ZMod 2) F (β * Algebra.norm F (u + c)) =
        Algebra.trace (ZMod 2) F (Algebra.norm F α / β) +
          Algebra.trace (ZMod 2) F (β * Algebra.norm F u) := by
    intro u
    have hnorm_add : Algebra.norm F (u + c) =
        Algebra.norm F u + Algebra.trace F K (u * c ^ (2 ^ m)) + Algebra.norm F c := by
      apply (algebraMap F K).injective
      simp only [map_add, algebraMap_norm_eq_pow_succ hm hF hK,
        algebraMap_trace_eq_add_pow hm hF hK]
      rw [pow_add, pow_one, add_pow_two_pow m u c, mul_pow, ← pow_mul, ← pow_add, ← two_mul,
        ← hK, FiniteField.pow_card]
      ring
    have htr_cross : Algebra.trace (ZMod 2) F (β * Algebra.trace F K (u * c ^ (2 ^ m))) =
        Algebra.trace (ZMod 2) K (α * u) := by
      have heq : β * Algebra.trace F K (u * c ^ (2 ^ m)) = Algebra.trace F K (α * u) := by
        rw [← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def]
        congr 1
        rw [hc_pow, mul_left_comm, mul_div_cancel₀ _ hβ_map_ne, mul_comm]
      rw [heq, Algebra.trace_trace]
    have hnorm_c : β * Algebra.norm F c = Algebra.norm F α / β := by
      apply (algebraMap F K).injective
      rw [map_mul, algebraMap_norm_eq_pow_succ hm hF hK c, map_div₀,
        algebraMap_norm_eq_pow_succ hm hF hK α, pow_add, pow_one, hc_pow]
      dsimp only [c]
      field_simp [hβ_map_ne]
      ring
    have hαc : α * c = algebraMap F K (Algebra.norm F α / β) := by
      rw [map_div₀, algebraMap_norm_eq_pow_succ hm hF hK, pow_add, pow_one]
      dsimp only [c]
      ring
    have htr_c0 : Algebra.trace (ZMod 2) K (α * c) = 0 := by
      rw [hαc]
      exact trace_algebraMap_eq_zero hm hF hK _
    rw [mul_add, map_add, htr_c0, add_zero, hnorm_add, mul_add, mul_add, map_add, map_add,
      htr_cross, hnorm_c, ← add_assoc, zmod_two_add_cancel_outer, add_comm]
  have hsum_K :
      ∑ x : K, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) K (α * x) +
        Algebra.trace (ZMod 2) F (β * Algebra.norm F x)).val =
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (Algebra.norm F α / β)).val * (-(2 ^ m : ℤ)) := by
    calc
      ∑ x : K, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) K (α * x) +
          Algebra.trace (ZMod 2) F (β * Algebra.norm F x)).val
          = ∑ u : K, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) K (α * (u + c)) +
              Algebra.trace (ZMod 2) F (β * Algebra.norm F (u + c))).val :=
            (Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ ↦ rfl).symm
      _ = ∑ u : K, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (Algebra.norm F α / β)).val *
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * Algebra.norm F u)).val := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hnorm_shift u, neg_one_pow_zmod_two_add]
      _ = (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (Algebra.norm F α / β)).val *
              ∑ u : K, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * Algebra.norm F u)).val := by
            rw [← Finset.mul_sum]
      _ = (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (Algebra.norm F α / β)).val * (-(2 ^ m : ℤ)) := by
            congr 1
            rw [← Finset.add_sum_erase Finset.univ
              (fun u : K ↦ (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (β * Algebra.norm F u)).val)
              (Finset.mem_univ (0 : K)), hnorm0, mul_zero, map_zero, ZMod.val_zero, pow_zero,
              sum_erase_zero_eq_sum_units, hT0]
  have hsplit : ∑ x : K, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) K (α * x) +
      Algebra.trace (ZMod 2) F (β * Algebra.norm F x)).val =
      1 + ∑ x : Kˣ, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) K (α * (x : K)) +
        Algebra.trace (ZMod 2) F (β * Algebra.norm F (x : K))).val := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun x : K ↦ (-1 : ℤ) ^ (Algebra.trace (ZMod 2) K (α * x) +
        Algebra.trace (ZMod 2) F (β * Algebra.norm F x)).val)
      (Finset.mem_univ (0 : K)), mul_zero, map_zero, hnorm0, mul_zero, map_zero, add_zero,
      ZMod.val_zero, pow_zero, sum_erase_zero_eq_sum_units]
  omega

/-- **Lemma 2**: Closed-form evaluation of `kasamiCharSum F K α β`
($S(\alpha, \beta)$) for all $(\alpha, \beta) \in K \times F$. -/
theorem kasamiCharSum_eq [DecidableEq F] (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) (α : K) (β : F) :
    kasamiCharSum F K α β =
      if β = 0 then
        if α = 0 then (2 ^ (2 * m) - 1 : ℤ) else -1
      else
        if Algebra.trace (ZMod 2) F (Algebra.norm F α / β) = 0 then -(2 ^ m : ℤ) - 1
        else (2 ^ m : ℤ) - 1 := by
  split_ifs with hβ hα htr
  · subst hβ hα
    rw [kasamiCharSum_def]
    simp only [zero_mul, map_zero, add_zero, ZMod.val_zero, pow_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_units, hK]
    have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow]
    rfl
  · subst hβ
    rw [kasamiCharSum_def]
    simpa only [zero_mul, map_zero, add_zero] using sum_units_trace_eq_neg_one (E := K) hα
  · rw [kasamiCharSum_of_beta_ne_zero F K hm hF hK α hβ, htr, ZMod.val_zero, pow_zero, one_mul]
  · have htr1 : Algebra.trace (ZMod 2) F (Algebra.norm F α / β) = 1 :=
      zmod_two_eq_one_of_ne_zero htr
    rw [kasamiCharSum_of_beta_ne_zero F K hm hF hK α hβ, htr1, ZMod.val_one, pow_one]
    ring

omit [Fintype F] [IsScalarTower (ZMod 2) F K] in
/-- Shift invariance of `kasamiCharSum`: `S(α * θ, β * η) = S(α, β)`. -/
theorem kasamiCharSum_mul_theta_eta (hm : 1 ≤ m)
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (α : K) (β : F) :
    kasamiCharSum F K (α * θ) (β * kasamiEta F θ) = kasamiCharSum F K α β := by
  have hθ0 : θ ≠ 0 := hθ.ne_zero (kasamiLength_pos hm).ne'
  let uθ : Kˣ := Units.mk0 θ hθ0
  rw [kasamiCharSum_def, kasamiCharSum_def]
  refine Fintype.sum_equiv (Equiv.mulRight uθ) _ _ fun x ↦ ?_
  have hmul : Equiv.mulRight uθ x = x * uθ := rfl
  have hx1 : (α * θ) * (x : K) = α * ((x * uθ : Kˣ) : K) := by
    rw [Units.val_mul]
    simp only [uθ, Units.val_mk0]
    ring
  have hx2 : (β * kasamiEta F θ) * Algebra.norm F (x : K) =
      β * Algebra.norm F ((x * uθ : Kˣ) : K) := by
    rw [Units.val_mul, map_mul, kasamiEta_def]
    simp only [uθ, Units.val_mk0]
    ring
  rw [hmul, hx1, hx2]

end KasamiCharSumEval

/-! ### Hamming weights, dimension, minimum distance, and joint non-vacuity -/

section Parameters

private lemma kasami_index_bijective {m : ℕ} {K : Type*} [Field K] [Fintype K]
    (hm : 1 ≤ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    Function.Bijective (fun i : Fin (kasamiLength m) ↦
      Units.mk0 (θ ^ ((i : ℕ) + 1)) (pow_ne_zero _ (hθ.ne_zero (kasamiLength_pos hm).ne'))) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro i j hij
    have heq : θ ^ ((i : ℕ) + 1) = θ ^ ((j : ℕ) + 1) := congrArg Units.val hij
    rw [pow_succ, pow_succ] at heq
    have hij' : θ ^ (i : ℕ) = θ ^ (j : ℕ) :=
      mul_right_cancel₀ (hθ.ne_zero (kasamiLength_pos hm).ne') heq
    exact Fin.ext (hθ.pow_inj i.2 j.2 hij')
  · rw [Fintype.card_fin, Fintype.card_units, hK, kasamiLength_def]

variable {m : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]

omit [Fintype F] [IsScalarTower (ZMod 2) F K] in
/-- Exact relation between the Hamming weight of `kasamiWord m θ (α, β)` and `kasamiCharSum`:
`2 * w_1(c(α, β)) = 2 ^ (2 * m) - 1 - S(α, β)`. -/
theorem two_mul_hammingNorm_kasamiWord [DecidableEq K] (hm : 1 ≤ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (α : K) (β : F) :
    2 * (hammingNorm (kasamiWord m θ (α, β)) : ℤ) =
      (2 ^ (2 * m) - 1 : ℤ) - kasamiCharSum F K α β := by
  let e : Fin (kasamiLength m) ≃ Kˣ :=
    Equiv.ofBijective _ (kasami_index_bijective hm hK hθ)
  have hsum : kasamiCharSum F K α β =
      ∑ i : Fin (kasamiLength m),
        (1 - 2 * if kasamiWord m θ (α, β) i ≠ 0 then (1 : ℤ) else 0) := by
    rw [kasamiCharSum_def, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hei : ((e i : Kˣ) : K) = θ ^ ((i : ℕ) + 1) := by
      simp [e]
    have hexp :
        Algebra.trace (ZMod 2) K (α * ((e i : Kˣ) : K)) +
          Algebra.trace (ZMod 2) F (β * Algebra.norm F ((e i : Kˣ) : K)) =
          kasamiWord m θ (α, β) i := by
      rw [kasamiWord_apply, hei, map_pow, ← kasamiEta_def]
    rw [hexp, neg_one_pow_zmod_two_eq_ite]
    by_cases h0 : kasamiWord m θ (α, β) i = 0
    · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, sub_zero]
    · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
      norm_num
  have hboole :
      (∑ i : Fin (kasamiLength m), if kasamiWord m θ (α, β) i ≠ 0 then (1 : ℤ) else 0) =
        (hammingNorm (kasamiWord m θ (α, β)) : ℤ) := by
    rw [Finset.sum_boole]
    rfl
  have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by omega)
  have hlen_int : (kasamiLength m : ℤ) = (2 : ℤ) ^ (2 * m) - 1 := by
    rw [kasamiLength_def, Nat.cast_sub h1, Nat.cast_pow]
    rfl
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, hboole, hlen_int]
  ring

/-- `kasamiWord m θ (α, β) = 0` if and only if `α = 0` and `β = 0`. -/
theorem kasamiWord_eq_zero_iff (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (α : K) (β : F) :
    kasamiWord m θ (α, β) = 0 ↔ α = 0 ∧ β = 0 := by
  classical
  constructor
  · intro hzero
    have hwt : hammingNorm (kasamiWord m θ (α, β)) = 0 := by
      rw [hzero, hammingNorm_zero]
    have hS := two_mul_hammingNorm_kasamiWord hm hK hθ α β
    rw [hwt] at hS
    have hSval := kasamiCharSum_eq F K hm hF hK α β
    have h2m : (2 : ℤ) ≤ (2 : ℤ) ^ m := by
      exact_mod_cast (show 2 ≤ 2 ^ m from calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm)
    have h2_2m : (4 : ℤ) ≤ (2 : ℤ) ^ (2 * m) := by
      calc
        (4 : ℤ) ≤ (2 : ℤ) ^ m * (2 : ℤ) ^ m := by nlinarith
        _ = (2 : ℤ) ^ (2 * m) := by rw [← pow_add, ← two_mul]
    have hlt : (2 : ℤ) ^ m < (2 : ℤ) ^ (2 * m) := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega)
    by_contra hne
    rcases eq_or_ne β 0 with rfl | hβ
    · have hα : α ≠ 0 := fun h ↦ hne ⟨h, rfl⟩
      simp [hα] at hSval
      omega
    · simp only [hβ, ↓reduceIte] at hSval
      split_ifs at hSval <;> omega
  · rintro ⟨rfl, rfl⟩
    exact map_zero (kasamiWord m θ)

/-- The Kasami encoding map `kasamiWord m θ : K × F →ₗ[ZMod 2] _` is injective. -/
theorem kasamiWord_injective (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    Function.Injective (kasamiWord m (F := F) θ) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨α, β⟩ h
  obtain ⟨rfl, rfl⟩ := (kasamiWord_eq_zero_iff hm hF hK hθ α β).mp h
  rfl

/-- The Kasami code `kasamiCode m θ` has dimension `3 * m` over `ZMod 2`. -/
theorem finrank_kasamiCode (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    Module.finrank (ZMod 2) (kasamiCode m (F := F) θ) = 3 * m := by
  rw [kasamiCode_def]
  have heq : (K × F) ≃ₗ[ZMod 2] LinearMap.range (kasamiWord m (F := F) θ) :=
    LinearEquiv.ofInjective (kasamiWord m θ) (kasamiWord_injective hm hF hK hθ)
  rw [← heq.finrank_eq, Module.finrank_prod, finrank_zmod_two_eq hK, finrank_zmod_two_eq hF]
  ring

/-- For `1 ≤ m`, `kasamiCode m θ ≠ ⊥`. -/
theorem kasamiCode_ne_bot (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    kasamiCode m (F := F) θ ≠ ⊥ := by
  intro hbot
  have hdim := finrank_kasamiCode hm hF hK hθ
  rw [hbot, finrank_bot] at hdim
  omega

/-- The Kasami code `kasamiCode m θ` has minimum Hamming distance `2 ^ (2 * m - 1) - 2 ^ (m - 1)`.
-/
theorem hammingMinDist_kasamiCode (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)).hammingMinDist =
      2 ^ (2 * m - 1) - 2 ^ (m - 1) := by
  classical
  have hCne := kasamiCode_ne_bot hm hF hK hθ
  have hCadd : (kasamiCode m (F := F) θ).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hCne (Submodule.toAddSubgroup_injective h)
  have hpow_m : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one, mul_comm]
  have hpow_2m : (2 : ℤ) ^ (2 * m) = 2 * (2 : ℤ) ^ (2 * m - 1) := by
    have hm2 : 1 ≤ 2 * m := by omega
    conv_lhs => rw [← Nat.sub_add_cancel hm2, pow_add, pow_one, mul_comm]
  have hle_pow : 2 ^ (m - 1) ≤ 2 ^ (2 * m - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have htr : Algebra.trace (ZMod 2) F ≠ 0 := Algebra.trace_ne_zero (ZMod 2) F
  have hex_y : ∃ y : F, Algebra.trace (ZMod 2) F y = 1 := by
    by_contra hnot
    push Not at hnot
    apply htr
    ext y
    by_cases hy0 : Algebra.trace (ZMod 2) F y = 0
    · exact hy0
    · exact absurd (zmod_two_eq_one_of_ne_zero hy0) (hnot y)
  obtain ⟨y, hy⟩ := hex_y
  have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hy; exact zero_ne_one hy
  let β₀ : F := y⁻¹
  have hβ₀0 : β₀ ≠ 0 := inv_ne_zero hy0
  have hnorm1 : Algebra.norm F (1 : K) / β₀ = y := by
    rw [map_one, one_div, inv_inv]
  have hwt₀ : hammingNorm (kasamiWord m θ (1, β₀)) = 2 ^ (2 * m - 1) - 2 ^ (m - 1) := by
    have hS := two_mul_hammingNorm_kasamiWord hm hK hθ 1 β₀
    have hSval := kasamiCharSum_eq F K hm hF hK 1 β₀
    simp only [hβ₀0, ↓reduceIte, hnorm1, hy, one_ne_zero] at hSval
    rw [hSval] at hS
    zify [hle_pow]
    omega
  have hc₀_ne : kasamiWord m θ (1, β₀) ≠ 0 := fun h ↦
    hβ₀0 ((kasamiWord_eq_zero_iff hm hF hK hθ 1 β₀).mp h).2
  refine le_antisymm ?_ ?_
  · rw [← hwt₀]
    exact Set.hammingMinDist_le_hammingNorm (kasamiCode m (F := F) θ).zero_mem
      (kasamiWord_mem_kasamiCode m θ 1 β₀) hc₀_ne
  · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hCadd]
    intro v hv hv0
    obtain ⟨α, β, rfl⟩ := mem_kasamiCode_iff.mp hv
    have hne : ¬ (α = 0 ∧ β = 0) :=
      fun h ↦ hv0 ((kasamiWord_eq_zero_iff hm hF hK hθ α β).mpr h)
    have hS := two_mul_hammingNorm_kasamiWord hm hK hθ α β
    have hSval := kasamiCharSum_eq F K hm hF hK α β
    have hSle : kasamiCharSum F K α β ≤ (2 ^ m : ℤ) - 1 := by
      rw [hSval]
      split_ifs with hβ hα htr_ab
      · exact absurd ⟨hα, hβ⟩ hne
      · have : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num)
        omega
      · have : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
        omega
      · exact le_rfl
    zify [hle_pow]
    omega

/-- **Joint non-vacuity**: for every `m ≥ 1`, there exist finite fields `F` (`2^m` elements) and
`K` (`2^(2m)` elements) in a `ZMod 2`-algebra tower and a primitive element `θ : K` satisfying
all Kasami-code hypotheses. -/
theorem exists_kasamiFields {m : ℕ} (hm : 1 ≤ m) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Algebra (ZMod 2) F)
      (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra (ZMod 2) K)
      (_ : Algebra F K) (_ : IsScalarTower (ZMod 2) F K) (θ : K),
      Fintype.card F = 2 ^ m ∧ Fintype.card K = 2 ^ (2 * m) ∧
        IsPrimitiveRoot θ (kasamiLength m) := by
  classical
  let F := GaloisField 2 m
  let K := GaloisField 2 (2 * m)
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype K := Fintype.ofFinite K
  have hm0 : m ≠ 0 := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  have hF_nat : Nat.card F = 2 ^ m := GaloisField.card 2 m hm0
  have hK_nat : Nat.card K = 2 ^ (2 * m) := GaloisField.card 2 (2 * m) h2m0
  have hF_card : Fintype.card F = 2 ^ m := by rwa [Fintype.card_eq_nat_card]
  have hK_card : Fintype.card K = 2 ^ (2 * m) := by rwa [Fintype.card_eq_nat_card]
  have hdiv : Module.finrank (ZMod 2) F ∣ Module.finrank (ZMod 2) K := by
    rw [finrank_zmod_two_eq hF_card, finrank_zmod_two_eq hK_card]
    exact ⟨2, by ring⟩
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := F) (L := K) hdiv
  let _ : Algebra F K := f.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod 2) F K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap (ZMod 2) K r = f (algebraMap (ZMod 2) F r)
    exact (f.commutes r).symm
  obtain ⟨θu, hθu⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard_u : Fintype.card Kˣ = kasamiLength m := by
    rw [Fintype.card_units, hK_card, kasamiLength_def]
  have hord_u : orderOf θu = kasamiLength m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hθu, Nat.card_eq_fintype_card, hcard_u]
  have hθ_prim : IsPrimitiveRoot (θu : K) (kasamiLength m) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [← Units.val_pow_eq_pow_val, ← hord_u, pow_orderOf_eq_one, Units.val_one]
    · rw [← hord_u]
      apply orderOf_dvd_of_pow_eq_one
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one, hl])
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
    K, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (θu : K), hF_card, hK_card, hθ_prim⟩

end Parameters

end Papers.arxiv_2112_04019
