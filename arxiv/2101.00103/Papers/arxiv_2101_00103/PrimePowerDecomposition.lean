module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therrar Kadri, Mohammad El-Hindi, "On the
   Structure of the Generalized Group of Units", arXiv:2101.00103,
   https://arxiv.org/abs/2101.00103. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_00103.Foundations

import Mathlib.Tactic.NormNum

/-!
# Prime-Power Decompositions of the Generalized Group of Units

This module formalizes Section 3 of Therrar Kadri and Mohammad El-Hindi, *On the Structure of the
Generalized Group of Units* (`arXiv:2101.00103v1`), under standard Lean axioms.

We determine the ring decomposition of the iterated generalized group of units
`GeneralizedUnits k (ZMod (p ^ α))` (`U^k(ℤ_{p^α})`) into cyclic residue factors, treating powers
of `2` first and powers of an odd prime `p` second, together with the worked prime-chain example
`p = 47` (`U^8(ℤ_{47^6})`) and the explicit prime-power corollaries for `p = 3, 5, 7`.

## Main declarations

* `generalizedUnits_zmod_two_ringEquiv`, `subsingleton_generalizedUnits_zmod_four`,
  `generalizedUnits_zmod_four_ringEquiv`: triviality of `U^k(ℤ_2)` (`k ≥ 1`) and `U^k(ℤ_4)`
  (`k ≥ 2`).
* `generalizedUnits_zmod_two_pow_sub_ringEquiv`, `generalizedUnits_zmod_two_pow_add_ringEquiv`:
  downward and upward shift isomorphisms `U^k(ℤ_{2^α}) ≃+* U^{k-t}(ℤ_{2^{α-2t}})` and
  `U^k(ℤ_{2^α}) ≃+* U^{k+t}(ℤ_{2^{α+2t}})`.
* `generalizedUnits_zmod_two_pow_of_gt`, `generalizedUnits_zmod_two_pow_of_eq`,
  `generalizedUnits_zmod_two_pow_two_mul`, `subsingleton_generalizedUnits_zmod_two_pow_of_lt`,
  `generalizedUnits_zmod_two_pow_of_lt`, `generalizedUnits_zmod_two_pow_two_mul_add_one`,
  `isBooleanRing_generalizedUnits_zmod_two_pow_two_mul_add_one`,
  `subsingleton_generalizedUnits_zmod_two_pow_iff`,
  `subsingleton_generalizedUnits_zmod_two_pow_iff_dvd`: complete decomposition of `U^k(ℤ_{2^α})`.
* `generalizedUnits_zmod_odd_prime_ringEquiv`,
  `generalizedUnits_zmod_odd_prime_pow_pred_exp_ringEquiv`,
  `generalizedUnits_zmod_odd_prime_pow_step_ringEquiv`: odd-prime shift
  `U^k(ℤ_p) ≃+* U^{k-1}(ℤ_{p-1})` and `t`-step decomposition of `U^k(ℤ_{p^α})`.
* `generalizedUnits_eight_zmod_47_pow_six_ringEquiv`: worked example
  `U^8(ℤ_{47^6}) ≃+* ℤ_2 × ℤ_4 × ℤ_2 × ℤ_5`.
* `generalizedUnits_zmod_odd_prime_pow_of_le`, `generalizedUnits_zmod_odd_prime_pow_of_lt`,
  `generalizedUnits_zmod_odd_prime_pow_diag`, `generalizedUnits_zmod_odd_prime_pow_diag_split`,
  `generalizedUnits_zmod_odd_prime_pow_of_ge`, `generalizedUnits_zmod_odd_prime_pow_of_gt`,
  `generalizedUnits_zmod_odd_prime_pow_of_gt_split`: three-regime decomposition of `U^k(ℤ_{p^α})`.
* `generalizedUnits_zmod_three_pow_of_gt`, `generalizedUnits_zmod_three_pow_diag`,
  `subsingleton_generalizedUnits_zmod_three_pow_of_lt`,
  `subsingleton_generalizedUnits_zmod_three_pow_iff`,
  `isBooleanRing_generalizedUnits_zmod_three_pow_iff`: complete `3^α` decomposition and
  boolean/trivial characterizations.
* `generalizedUnits_zmod_odd_prime_pow_pred_of_le`,
  `generalizedUnits_zmod_odd_prime_pow_pred_of_lt`,
  `generalizedUnits_zmod_odd_prime_pow_pred_diag`,
  `generalizedUnits_zmod_odd_prime_pow_pred_of_gt`,
  `not_nonempty_generalizedUnits_three_zmod_seven_cubed_pred_two`: reduction of `U^k(ℤ_{p^α})` to
  iterates on `ℤ_{p-1}` and counterexample to the printed `ℤ_{p-2}` factor.
* `generalizedUnits_zmod_five_pow_of_gt`, `generalizedUnits_zmod_five_pow_diag`,
  `generalizedUnits_zmod_five_pow_of_add_one_eq`,
  `subsingleton_generalizedUnits_zmod_five_pow_of_add_one_lt`,
  `generalizedUnits_zmod_seven_pow_of_gt`, `generalizedUnits_zmod_seven_pow_diag`,
  `generalizedUnits_zmod_seven_pow_of_add_one_eq`,
  `subsingleton_generalizedUnits_zmod_seven_pow_of_add_one_lt`: explicit decompositions for `5^α`
  and `7^α`.

## Source correspondence

* Section 3, Lemma 2 (, lines 350–368): `generalizedUnits_zmod_two_ringEquiv`,
  `subsingleton_generalizedUnits_zmod_four`, `generalizedUnits_zmod_four_ringEquiv`.
* Section 3, Lemma 3 (, lines 370–388): `generalizedUnits_zmod_two_pow_sub_ringEquiv`,
  `generalizedUnits_zmod_two_pow_sub_addEquiv`.
* Section 3, Lemma 4 (, lines 390–406): `generalizedUnits_zmod_two_pow_add_ringEquiv`,
  `generalizedUnits_zmod_two_pow_add_addEquiv`.
* Section 3, Theorem 5 (, lines 411–469): `generalizedUnits_zmod_two_pow_of_gt`,
  `generalizedUnits_zmod_two_pow_of_eq`, `generalizedUnits_zmod_two_pow_two_mul`,
  `subsingleton_generalizedUnits_zmod_two_pow_of_lt`, `generalizedUnits_zmod_two_pow_of_lt`,
  `generalizedUnits_zmod_two_pow_two_mul_add_one`,
  `isBooleanRing_generalizedUnits_zmod_two_pow_two_mul_add_one`,
  `subsingleton_generalizedUnits_zmod_two_pow_iff`,
  `subsingleton_generalizedUnits_zmod_two_pow_iff_dvd`.
* Section 3, Lemma 5 (, lines 474–482): `generalizedUnits_zmod_odd_prime_ringEquiv`.
* Section 3, Theorem 6 (, lines 484–535):
  `generalizedUnits_zmod_odd_prime_pow_pred_exp_ringEquiv` (Eq. `(3.2)`),
  `generalizedUnits_zmod_odd_prime_pow_step_ringEquiv`.
* Section 3, Example 1 (lines 537–564): `generalizedUnits_one_zmod_47_ringEquiv` through
  `generalizedUnits_eight_zmod_47_pow_six_ringEquiv`.
* Section 3, Theorem 7 (, lines 566–637): `generalizedUnits_zmod_odd_prime_pow_of_le`,
  `generalizedUnits_zmod_odd_prime_pow_of_lt`, `generalizedUnits_zmod_odd_prime_pow_diag`,
  `generalizedUnits_zmod_odd_prime_pow_diag_split`, `generalizedUnits_zmod_odd_prime_pow_of_ge`,
  `generalizedUnits_zmod_odd_prime_pow_of_gt`, `generalizedUnits_zmod_odd_prime_pow_of_gt_split`.
* Section 3, Corollary 1 (, lines 648–712): `generalizedUnits_zmod_three_pow_of_gt`,
  `generalizedUnits_zmod_three_pow_diag`, `generalizedUnits_zmod_three_pow_of_eq`,
  `subsingleton_generalizedUnits_zmod_three_pow_of_lt`, `generalizedUnits_zmod_three_pow_of_lt`.
* Section 3, Corollary 2 (, lines 717–735):
  `generalizedUnits_zmod_odd_prime_pow_pred_of_le`,
  `generalizedUnits_zmod_odd_prime_pow_pred_of_lt`,
  `generalizedUnits_zmod_odd_prime_pow_pred_diag`,
  `generalizedUnits_zmod_odd_prime_pow_pred_of_gt`.
* Section 3, Corollary 3 (lines 743–815) & Corollary 4 (lines 817–901):
  `generalizedUnits_zmod_five_pow_of_gt` through `generalizedUnits_zmod_seven_pow_of_add_one_lt`.

## Formalization Notes

* Section 3, proof of Theorem 6 (`arXiv:2101.00103v1`, line 497): `"Suppose t = 0, then 1 < α and
  1 ≤ k"` refers to the single-step case `t = 1` (Eq. `(3.2)`).
* Section 3, Corollary 2(2) (, `arXiv:2101.00103v1`, line 728): the second factor on
  the right-hand side is printed as `U^{k-2}(ℤ_{p-2})` rather than `U^{k-2}(ℤ_{p-1})`. For `p = 7`
  and `k = 3`, `U^3(ℤ_{7^3})` has cardinality `12` whereas
  `U^2(ℤ_6) × U^1(ℤ_5) × ℤ_6` has cardinality `24`
  (`not_nonempty_generalizedUnits_three_zmod_seven_cubed_pred_two`); the repaired isomorphism is
  `generalizedUnits_zmod_odd_prime_pow_pred_diag`.
* Section 3, Corollaries 3 and 4 (`arXiv:2101.00103v1`, lines 743–833): the `α > k` and `α = k`
  formulas include a `ℤ_2` factor coming from `U^1(ℤ_{p-1})` inside `{U^{k-i}(ℤ_{p-1}) :
  1 ≤ i ≤ k - 1}` (line 778), which is nonempty only for `k ≥ 2`. At `k = 1`, `U^1(ℤ_{5^α}) ≃+*
  ℤ_4 × ℤ_{5^{α-1}}` and `U^1(ℤ_{7^α}) ≃+* ℤ_6 × ℤ_{7^{α-1}}`, lacking the extra `ℤ_2` factor
  (`not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_two_prod_four`,
  `not_nonempty_generalizedUnits_one_zmod_five_sq_ringEquiv`,
  `not_nonempty_generalizedUnits_one_zmod_seven_ringEquiv_two_prod_six`,
  `not_nonempty_generalizedUnits_one_zmod_seven_sq_ringEquiv`). In the proof of Corollary 3 (line
  807), the concluding inline formula for `α < k - 1` also prints `ℤ_2` where the corollary
  statement (line 754) has `{0}`.
-/

public section

universe u v w

namespace Papers.arxiv_2101_00103

/-! ### Private ring-product and `Fin`-indexed product helpers -/

private def prodAssocRingEquiv (A : Type u) (B : Type v) (C : Type w)
    [NonAssocSemiring A] [NonAssocSemiring B] [NonAssocSemiring C] :
    (A × B) × C ≃+* A × B × C :=
  ⟨Equiv.prodAssoc A B C, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private def prodSubsingletonLeftRingEquiv (A : Type u) (B : Type v)
    [NonAssocSemiring A] [NonAssocSemiring B] [Subsingleton A] :
    A × B ≃+* B :=
  RingEquiv.prodComm.trans (RingEquiv.prodZeroRing B A).symm

private def prodSubsingletonRightRingEquiv (A : Type u) (B : Type v)
    [NonAssocSemiring A] [NonAssocSemiring B] [Subsingleton B] :
    A × B ≃+* A :=
  (RingEquiv.prodZeroRing A B).symm

private noncomputable def generalizedUnitsPredOneRingEquiv {k : ℕ} (hk : 1 ≤ k)
    (R : Type u) [CommRing R] :
    GeneralizedUnits k R ≃+* GeneralizedUnits (k - 1) (GeneralizedUnits 1 R) :=
  (generalizedUnitsCongrIdx (by omega : k = (k - 1) + 1) R).trans
    (generalizedUnitsAddRingEquiv (k - 1) 1 R)

private lemma subsingleton_fin_zero_pi (G : Fin 0 → Type u) :
    Subsingleton ((j : Fin 0) → G j) :=
  ⟨fun _ _ ↦ funext fun j ↦ Fin.elim0 j⟩

private lemma subsingleton_fin_pi {t : ℕ} (G : ℕ → Type u)
    (h : ∀ j : ℕ, j < t → Subsingleton (G j)) :
    Subsingleton ((j : Fin t) → G j.val) :=
  ⟨fun f g ↦ funext fun j ↦ @Subsingleton.elim _ (h j.val j.isLt) (f j) (g j)⟩

private def finCongrPiRingEquiv {t₁ t₂ : ℕ} (h : t₁ = t₂) (G : ℕ → Type u)
    [∀ n, NonAssocSemiring (G n)] :
    ((j : Fin t₁) → G j.val) ≃+* ((j : Fin t₂) → G j.val) :=
  match t₁, t₂, h with | _, _, rfl => RingEquiv.refl _

private def finSplitLastRingEquiv (G : ℕ → Type u) [∀ n, NonAssocSemiring (G n)] (t : ℕ) :
    ((j : Fin (t + 1)) → G j.val) ≃+* ((j : Fin t) → G j.val) × G t where
  toFun f := (fun j ↦ f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, f ⟨t, Nat.lt_succ_self t⟩)
  invFun p j :=
    if hj : j.val < t then p.1 ⟨j.val, hj⟩
    else
      have hjt : t = j.val := by omega
      hjt ▸ p.2
  left_inv f := by
    ext ⟨v, hv⟩
    dsimp only
    split_ifs with hj
    · rfl
    · have htv : v = t := by omega
      subst htv
      rfl
  right_inv := fun ⟨g, x⟩ ↦
    Prod.ext
      (by ext ⟨v, hv⟩; dsimp only; split_ifs; rfl)
      (by dsimp only; split_ifs <;> first | rfl | omega)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def finPiLastOfSubsingletonInitRingEquiv {t : ℕ} (ht : 0 < t) (G : ℕ → Type u)
    [∀ n, NonAssocSemiring (G n)] (hSub : ∀ j : ℕ, j < t - 1 → Subsingleton (G j)) :
    ((j : Fin t) → G j.val) ≃+* G (t - 1) :=
  have _hInit : Subsingleton ((j : Fin (t - 1)) → G j.val) := subsingleton_fin_pi G hSub
  (finCongrPiRingEquiv (by omega : t = (t - 1) + 1) G).trans <|
    (finSplitLastRingEquiv G (t - 1)).trans (prodSubsingletonLeftRingEquiv _ (G (t - 1)))

/-! ### Powers of `2`: trivial base cases, exponent shifts, and complete decomposition -/

/-- For every `k ≥ 1`, `U^k(ZMod 2)` is ring-isomorphic to the trivial ring `ZMod 1`. -/
theorem generalizedUnits_zmod_two_ringEquiv {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod 2) ≃+* ZMod 1) := by
  have hSub : Subsingleton (GeneralizedUnits k (ZMod 2)) :=
    generalizedUnits_zmod_two_subsingleton hk
  exact ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

/-- For every `k ≥ 2`, `U^k(ZMod 4)` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_four {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton (GeneralizedUnits k (ZMod 4)) := by
  obtain ⟨e4⟩ := generalizedUnits_one_zmod_four_ringEquiv
  obtain ⟨eStep⟩ := generalizedUnits_congr_ringEquiv (k - 1) e4
  have hSub2 : Subsingleton (GeneralizedUnits (k - 1) (ZMod 2)) :=
    generalizedUnits_zmod_two_subsingleton (by omega)
  exact ((generalizedUnitsPredOneRingEquiv (by omega) (ZMod 4)).trans eStep).toEquiv.subsingleton

/-- For every `k ≥ 2`, `U^k(ZMod 4)` is ring-isomorphic to the trivial ring `ZMod 1`. -/
theorem generalizedUnits_zmod_four_ringEquiv {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod 4) ≃+* ZMod 1) := by
  have hSub : Subsingleton (GeneralizedUnits k (ZMod 4)) :=
    subsingleton_generalizedUnits_zmod_four hk
  exact ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

private lemma generalizedUnits_zmod_two_pow_sub_one_step {α k : ℕ} (hα : 2 ≤ α) (hk : 2 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ α)) ≃+*
      GeneralizedUnits (k - 1) (ZMod (2 ^ (α - 2)))) := by
  have hSub : Subsingleton (GeneralizedUnits (k - 1) (ZMod 2)) :=
    generalizedUnits_zmod_two_subsingleton (by omega)
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_two_pow_ringEquiv hα
  obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv (k - 1) e1
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton (k - 1)
    (ZMod 2) (ZMod (2 ^ (α - 2)))
  exact ⟨(generalizedUnitsPredOneRingEquiv (by omega) (ZMod (2 ^ α))).trans (eCongr.trans eDrop)⟩

/-- Downward shift isomorphism for powers of `2`: when `2 * t < α` and `t < k`,
`U^k(ZMod (2 ^ α))` is ring-isomorphic to `U^{k - t}(ZMod (2 ^ (α - 2 * t)))`. -/
theorem generalizedUnits_zmod_two_pow_sub_ringEquiv {α k t : ℕ} (hα : 2 * t < α) (hk : t < k) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ α)) ≃+*
      GeneralizedUnits (k - t) (ZMod (2 ^ (α - 2 * t)))) := by
  induction t with
  | zero => exact ⟨RingEquiv.refl _⟩
  | succ t ih =>
    obtain ⟨ePrev⟩ := ih (by omega) (by omega)
    obtain ⟨eStep⟩ := generalizedUnits_zmod_two_pow_sub_one_step
      (α := α - 2 * t) (k := k - t) (by omega) (by omega)
    have hk_eq : k - t - 1 = k - (t + 1) := by omega
    have hα_eq : 2 ^ (α - 2 * t - 2) = 2 ^ (α - 2 * (t + 1)) := congrArg (2 ^ ·) (by omega)
    obtain ⟨eZ⟩ := generalizedUnits_congr_ringEquiv (k - (t + 1)) (ZMod.ringEquivCongr hα_eq)
    exact ⟨ePrev.trans (eStep.trans ((generalizedUnitsCongrIdx hk_eq _).trans eZ))⟩

/-- Additive group form of `generalizedUnits_zmod_two_pow_sub_ringEquiv`. -/
theorem generalizedUnits_zmod_two_pow_sub_addEquiv {α k t : ℕ} (hα : 2 * t < α) (hk : t < k) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ α)) ≃+
      GeneralizedUnits (k - t) (ZMod (2 ^ (α - 2 * t)))) :=
  let ⟨e⟩ := generalizedUnits_zmod_two_pow_sub_ringEquiv hα hk; ⟨e.toAddEquiv⟩

/-- Upward shift isomorphism for powers of `2`: for every `k > 0`, `α : ℕ`, and `t : ℕ`,
`U^k(ZMod (2 ^ α))` is ring-isomorphic to `U^{k + t}(ZMod (2 ^ (α + 2 * t)))`. -/
theorem generalizedUnits_zmod_two_pow_add_ringEquiv {k α : ℕ} (hk : 0 < k) (t : ℕ) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ α)) ≃+*
      GeneralizedUnits (k + t) (ZMod (2 ^ (α + 2 * t)))) := by
  induction t with
  | zero => exact ⟨RingEquiv.refl _⟩
  | succ t ih =>
    obtain ⟨ePrev⟩ := ih
    have hSub : Subsingleton (GeneralizedUnits (k + t) (ZMod 2)) :=
      generalizedUnits_zmod_two_subsingleton (by omega)
    obtain ⟨eU⟩ := generalizedUnits_one_zmod_two_pow_ringEquiv
      (a := α + 2 * t + 2) (Nat.le_add_left 2 (α + 2 * t))
    have hsub_eq : 2 ^ (α + 2 * t + 2 - 2) = 2 ^ (α + 2 * t) := congrArg (2 ^ ·) (by omega)
    let eU' : GeneralizedUnits 1 (ZMod (2 ^ (α + 2 * (t + 1)))) ≃+*
        ZMod 2 × ZMod (2 ^ (α + 2 * t)) :=
      (generalizedUnitsCongrIdx rfl _).trans <|
        ((ZMod.ringEquivCongr (congrArg (2 ^ ·) (by omega : α + 2 * (t + 1) = α + 2 * t + 2)))
          |> generalizedUnits_congr_ringEquiv 1).some.trans <|
          eU.trans ((RingEquiv.refl _).prodCongr (ZMod.ringEquivCongr hsub_eq))
    obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv (k + t) eU'
    obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton (k + t)
      (ZMod 2) (ZMod (2 ^ (α + 2 * t)))
    let eStep : GeneralizedUnits (k + (t + 1)) (ZMod (2 ^ (α + 2 * (t + 1)))) ≃+*
        GeneralizedUnits (k + t) (ZMod (2 ^ (α + 2 * t))) :=
      (generalizedUnitsCongrIdx (by omega : k + (t + 1) = (k + t) + 1) _).trans <|
        (generalizedUnitsAddRingEquiv (k + t) 1 _).trans (eCongr.trans eDrop)
    exact ⟨ePrev.trans eStep.symm⟩

/-- Additive group form of `generalizedUnits_zmod_two_pow_add_ringEquiv`. -/
theorem generalizedUnits_zmod_two_pow_add_addEquiv {k α : ℕ} (hk : 0 < k) (t : ℕ) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ α)) ≃+
      GeneralizedUnits (k + t) (ZMod (2 ^ (α + 2 * t)))) :=
  let ⟨e⟩ := generalizedUnits_zmod_two_pow_add_ringEquiv hk t; ⟨e.toAddEquiv⟩

/-- For `k > 0` and `α > 2 * k`, `U^k(ZMod (2 ^ α))` is ring-isomorphic to
`ZMod 2 × ZMod (2 ^ (α - 2 * k))`. -/
theorem generalizedUnits_zmod_two_pow_of_gt {k α : ℕ} (hk : 0 < k) (hα : 2 * k < α) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ α)) ≃+* ZMod 2 × ZMod (2 ^ (α - 2 * k))) := by
  obtain ⟨eSub⟩ := generalizedUnits_zmod_two_pow_sub_ringEquiv
    (α := α) (k := k) (t := k - 1) (by omega) (by omega)
  have hk1 : k - (k - 1) = 1 := by omega
  obtain ⟨eOne⟩ := generalizedUnits_one_zmod_two_pow_ringEquiv (a := α - 2 * (k - 1)) (by omega)
  have hα_eq : 2 ^ (α - 2 * (k - 1) - 2) = 2 ^ (α - 2 * k) := congrArg (2 ^ ·) (by omega)
  exact ⟨eSub.trans <| (generalizedUnitsCongrIdx hk1 _).trans <|
    eOne.trans ((RingEquiv.refl _).prodCongr (ZMod.ringEquivCongr hα_eq))⟩

/-- For `k > 0`, `U^k(ZMod (2 ^ (2 * k)))` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_zmod_two_pow_two_mul {k : ℕ} (hk : 0 < k) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ (2 * k))) ≃+* ZMod 2) := by
  obtain ⟨eSub⟩ := generalizedUnits_zmod_two_pow_sub_ringEquiv
    (α := 2 * k) (k := k) (t := k - 1) (by omega) (by omega)
  have hk1 : k - (k - 1) = 1 := by omega
  have hpow : 2 ^ (2 * k - 2 * (k - 1)) = 4 := by
    rw [show 2 * k - 2 * (k - 1) = 2 by omega]
    norm_num
  obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv 1 (ZMod.ringEquivCongr hpow)
  obtain ⟨e4⟩ := generalizedUnits_one_zmod_four_ringEquiv
  exact ⟨eSub.trans ((generalizedUnitsCongrIdx hk1 _).trans (eCongr.trans e4))⟩

/-- For `k > 0` and `α = 2 * k`, `U^k(ZMod (2 ^ α))` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_zmod_two_pow_of_eq {k α : ℕ} (hk : 0 < k) (hα : α = 2 * k) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ α)) ≃+* ZMod 2) :=
  hα ▸ generalizedUnits_zmod_two_pow_two_mul hk

/-- For `α < 2 * k`, `U^k(ZMod (2 ^ α))` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_two_pow_of_lt {k α : ℕ} (hα : α < 2 * k) :
    Subsingleton (GeneralizedUnits k (ZMod (2 ^ α))) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [pow_zero]
    exact generalizedUnits_zmod_one_subsingleton k
  · by_cases hodd : α % 2 = 1
    · obtain ⟨eSub⟩ := generalizedUnits_zmod_two_pow_sub_ringEquiv
        (α := α) (k := k) (t := (α - 1) / 2) (by omega) (by omega)
      have hpow : 2 ^ (α - 2 * ((α - 1) / 2)) = 2 := by
        rw [show α - 2 * ((α - 1) / 2) = 1 by omega, pow_one]
      obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv (k - (α - 1) / 2)
        (ZMod.ringEquivCongr hpow)
      have hSub2 : Subsingleton (GeneralizedUnits (k - (α - 1) / 2) (ZMod 2)) :=
        generalizedUnits_zmod_two_subsingleton (by omega)
      exact (eSub.trans eCongr).toEquiv.subsingleton
    · obtain ⟨eSub⟩ := generalizedUnits_zmod_two_pow_sub_ringEquiv
        (α := α) (k := k) (t := (α - 2) / 2) (by omega) (by omega)
      have hpow : 2 ^ (α - 2 * ((α - 2) / 2)) = 4 := by
        rw [show α - 2 * ((α - 2) / 2) = 2 by omega]
        norm_num
      obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv (k - (α - 2) / 2)
        (ZMod.ringEquivCongr hpow)
      have hSub4 : Subsingleton (GeneralizedUnits (k - (α - 2) / 2) (ZMod 4)) :=
        subsingleton_generalizedUnits_zmod_four (by omega)
      exact (eSub.trans eCongr).toEquiv.subsingleton

/-- For `α < 2 * k`, `U^k(ZMod (2 ^ α))` is ring-isomorphic to the trivial ring `ZMod 1`. -/
theorem generalizedUnits_zmod_two_pow_of_lt {k α : ℕ} (hα : α < 2 * k) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ α)) ≃+* ZMod 1) := by
  have hSub : Subsingleton (GeneralizedUnits k (ZMod (2 ^ α))) :=
    subsingleton_generalizedUnits_zmod_two_pow_of_lt hα
  exact ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

/-- For `k > 0`, `U^k(ZMod (2 ^ (2 * k + 1)))` is ring-isomorphic to `ZMod 2 × ZMod 2`. -/
theorem generalizedUnits_zmod_two_pow_two_mul_add_one {k : ℕ} (hk : 0 < k) :
    Nonempty (GeneralizedUnits k (ZMod (2 ^ (2 * k + 1))) ≃+* ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := generalizedUnits_zmod_two_pow_of_gt hk (by omega : 2 * k < 2 * k + 1)
  have hpow : 2 ^ (2 * k + 1 - 2 * k) = 2 := by
    rw [show 2 * k + 1 - 2 * k = 1 by omega, pow_one]
  exact ⟨e.trans ((RingEquiv.refl _).prodCongr (ZMod.ringEquivCongr hpow))⟩

/-- For `k > 0`, `U^k(ZMod (2 ^ (2 * k + 1)))` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_zmod_two_pow_two_mul_add_one {k : ℕ} (hk : 0 < k) :
    IsBooleanRing (GeneralizedUnits k (ZMod (2 ^ (2 * k + 1)))) := by
  obtain ⟨e⟩ := generalizedUnits_zmod_two_pow_two_mul_add_one hk
  rw [isBooleanRing_congr e, isBooleanRing_prod_iff]
  exact ⟨Or.inr isBooleanRing_zmod_two, Or.inr isBooleanRing_zmod_two,
    Or.inl isBooleanRing_zmod_two⟩

/-- For `k > 0`, `U^k(ZMod (2 ^ α))` is trivial if and only if `α < 2 * k`. -/
theorem subsingleton_generalizedUnits_zmod_two_pow_iff {k α : ℕ} (hk : 0 < k) :
    Subsingleton (GeneralizedUnits k (ZMod (2 ^ α))) ↔ α < 2 * k := by
  refine ⟨fun hSub ↦ ?_, subsingleton_generalizedUnits_zmod_two_pow_of_lt⟩
  by_contra hge
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
  · obtain ⟨e⟩ := generalizedUnits_zmod_two_pow_of_eq hk heq.symm
    exact @false_of_nontrivial_of_subsingleton (ZMod 2) inferInstance
      (e.toEquiv.subsingleton_congr.mp hSub)
  · obtain ⟨e⟩ := generalizedUnits_zmod_two_pow_of_gt hk hgt
    have hProd : Subsingleton (ZMod 2 × ZMod (2 ^ (α - 2 * k))) :=
      e.toEquiv.subsingleton_congr.mp hSub
    exact @false_of_nontrivial_of_subsingleton (ZMod 2) inferInstance
      ⟨fun x y ↦ congrArg Prod.fst (@Subsingleton.elim _ hProd (x, 0) (y, 0))⟩

/-- For `k > 0`, `U^k(ZMod (2 ^ α))` is trivial if and only if `2 ^ α` divides `2 ^ (2 * k - 1)`. -/
theorem subsingleton_generalizedUnits_zmod_two_pow_iff_dvd {k α : ℕ} (hk : 0 < k) :
    Subsingleton (GeneralizedUnits k (ZMod (2 ^ α))) ↔ 2 ^ α ∣ 2 ^ (2 * k - 1) := by
  rw [subsingleton_generalizedUnits_zmod_two_pow_iff hk,
    Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)]
  omega

/-! ### Odd prime powers: step decompositions and worked example `p = 47` -/

/-- For an odd prime `p` and `k ≥ 1`, `U^k(ZMod p)` is ring-isomorphic to
`U^{k - 1}(ZMod (p - 1))`. -/
theorem generalizedUnits_zmod_odd_prime_ringEquiv {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod p) ≃+* GeneralizedUnits (k - 1) (ZMod (p - 1))) := by
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  have hp1 : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv hp hp2
  obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv (k - 1) e1
  exact ⟨(generalizedUnitsPredOneRingEquiv hk (ZMod p)).trans eCongr⟩

/-- Single-step odd-prime-power decomposition: for an odd prime `p`, `α ≥ 1`, and `k ≥ 1`,
`U^k(ZMod (p ^ α))` is ring-isomorphic to `U^k(ZMod p) × U^{k - 1}(ZMod (p ^ (α - 1)))`. -/
theorem generalizedUnits_zmod_odd_prime_pow_pred_exp_ringEquiv {p α k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hα : 1 ≤ α) (hk : 1 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      GeneralizedUnits k (ZMod p) × GeneralizedUnits (k - 1) (ZMod (p ^ (α - 1)))) := by
  have hpα : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hp1 : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  have hpα1 : NeZero (p ^ (α - 1)) := ⟨pow_ne_zero (α - 1) hp.ne_zero⟩
  obtain ⟨eU1⟩ := generalizedUnits_one_zmod_odd_prime_pow_ringEquiv hp hp2 hα
  obtain ⟨eProd⟩ := generalizedUnits_prod_of_ringEquiv (k - 1) eU1
  obtain ⟨ePrime⟩ := generalizedUnits_zmod_odd_prime_ringEquiv hp hp2 hk
  exact ⟨(generalizedUnitsPredOneRingEquiv hk (ZMod (p ^ α))).trans <|
    eProd.trans (ePrime.symm.prodCongr (RingEquiv.refl _))⟩

/-- `t`-step odd-prime-power decomposition: for an odd prime `p` with `t ≤ α` and `t ≤ k`,
`U^k(ZMod (p ^ α))` is ring-isomorphic to
`((j : Fin t) → U^{k - j}(ZMod p)) × U^{k - t}(ZMod (p ^ (α - t)))`. -/
theorem generalizedUnits_zmod_odd_prime_pow_step_ringEquiv {p α k t : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (htα : t ≤ α) (htk : t ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin t) → GeneralizedUnits (k - j.val) (ZMod p)) ×
        GeneralizedUnits (k - t) (ZMod (p ^ (α - t)))) := by
  induction t with
  | zero =>
    have hEmpty : Subsingleton ((j : Fin 0) → GeneralizedUnits (k - j.val) (ZMod p)) :=
      subsingleton_fin_zero_pi _
    exact ⟨(prodSubsingletonLeftRingEquiv
      ((j : Fin 0) → GeneralizedUnits (k - j.val) (ZMod p))
      (GeneralizedUnits (k - 0) (ZMod (p ^ (α - 0))))).symm⟩
  | succ t ih =>
    obtain ⟨ePrev⟩ := ih (by omega) (by omega)
    obtain ⟨eStep⟩ := generalizedUnits_zmod_odd_prime_pow_pred_exp_ringEquiv hp hp2
      (α := α - t) (k := k - t) (by omega) (by omega)
    have hk_eq : k - t - 1 = k - (t + 1) := by omega
    have hα_eq : p ^ (α - t - 1) = p ^ (α - (t + 1)) := congrArg (p ^ ·) (by omega)
    have hpL : NeZero (p ^ (α - t - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hpR : NeZero (p ^ (α - (t + 1))) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨eZ⟩ := generalizedUnits_congr_ringEquiv (k - (t + 1)) (ZMod.ringEquivCongr hα_eq)
    let eRight : GeneralizedUnits (k - t) (ZMod (p ^ (α - t))) ≃+*
        GeneralizedUnits (k - t) (ZMod p) ×
          GeneralizedUnits (k - (t + 1)) (ZMod (p ^ (α - (t + 1)))) :=
      eStep.trans ((RingEquiv.refl _).prodCongr ((generalizedUnitsCongrIdx hk_eq _).trans eZ))
    let eSnoc : ((j : Fin t) → GeneralizedUnits (k - j.val) (ZMod p)) ×
          GeneralizedUnits (k - t) (ZMod p) ≃+*
        ((j : Fin (t + 1)) → GeneralizedUnits (k - j.val) (ZMod p)) :=
      (finSplitLastRingEquiv (fun n ↦ GeneralizedUnits (k - n) (ZMod p)) t).symm
    exact ⟨ePrev.trans <| ((RingEquiv.refl _).prodCongr eRight).trans <|
      (prodAssocRingEquiv _ _ _).symm.trans (eSnoc.prodCongr (RingEquiv.refl _))⟩

/-- First iterate in the `p = 47` prime chain: `U^1(ZMod 47) ≃+* ZMod 2 × ZMod 23`. -/
theorem generalizedUnits_one_zmod_47_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 47) ≃+* ZMod 2 × ZMod 23) := by
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 47) (by decide) (by omega)
  have h46 : ZMod (47 - 1) ≃+* ZMod 2 × ZMod 23 :=
    (ZMod.ringEquivCongr (by norm_num : 47 - 1 = 2 * 23)).trans
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 23))
  exact ⟨e1.trans h46⟩

/-- Second iterate in the `p = 47` prime chain: `U^2(ZMod 47) ≃+* ZMod 2 × ZMod 11`. -/
theorem generalizedUnits_two_zmod_47_ringEquiv :
    Nonempty (GeneralizedUnits 2 (ZMod 47) ≃+* ZMod 2 × ZMod 11) := by
  have hSub : Subsingleton (GeneralizedUnits 1 (ZMod 2)) :=
    generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_47_ringEquiv
  obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv 1 e1
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod 23)
  obtain ⟨e23⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 23) (by decide) (by omega)
  have h22 : ZMod (23 - 1) ≃+* ZMod 2 × ZMod 11 :=
    (ZMod.ringEquivCongr (by norm_num : 23 - 1 = 2 * 11)).trans
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 11))
  exact ⟨(generalizedUnitsPredOneRingEquiv (by omega : 1 ≤ 2) (ZMod 47)).trans <|
    eCongr.trans (eDrop.trans (e23.trans h22))⟩

/-- Third iterate in the `p = 47` prime chain: `U^3(ZMod 47) ≃+* ZMod 2 × ZMod 5`. -/
theorem generalizedUnits_three_zmod_47_ringEquiv :
    Nonempty (GeneralizedUnits 3 (ZMod 47) ≃+* ZMod 2 × ZMod 5) := by
  have hSub : Subsingleton (GeneralizedUnits 1 (ZMod 2)) :=
    generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e2⟩ := generalizedUnits_two_zmod_47_ringEquiv
  obtain ⟨eCongr⟩ := unitRing_congr_ringEquiv e2
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod 11)
  obtain ⟨e11⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 11) (by decide) (by omega)
  have h10 : ZMod (11 - 1) ≃+* ZMod 2 × ZMod 5 :=
    (ZMod.ringEquivCongr (by norm_num : 11 - 1 = 2 * 5)).trans
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 5))
  exact ⟨(generalizedUnitsSuccRingEquiv 2 (ZMod 47)).trans <|
    eCongr.trans (eDrop.trans (e11.trans h10))⟩

/-- Fourth iterate in the `p = 47` prime chain: `U^4(ZMod 47) ≃+* ZMod 4`. -/
theorem generalizedUnits_four_zmod_47_ringEquiv :
    Nonempty (GeneralizedUnits 4 (ZMod 47) ≃+* ZMod 4) := by
  have hSub : Subsingleton (GeneralizedUnits 1 (ZMod 2)) :=
    generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e3⟩ := generalizedUnits_three_zmod_47_ringEquiv
  obtain ⟨eCongr⟩ := unitRing_congr_ringEquiv e3
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod 5)
  obtain ⟨e5⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 5) (by decide) (by omega)
  exact ⟨(generalizedUnitsSuccRingEquiv 3 (ZMod 47)).trans (eCongr.trans (eDrop.trans e5))⟩

/-- Fifth iterate in the `p = 47` prime chain: `U^5(ZMod 47) ≃+* ZMod 2`. -/
theorem generalizedUnits_five_zmod_47_ringEquiv :
    Nonempty (GeneralizedUnits 5 (ZMod 47) ≃+* ZMod 2) := by
  obtain ⟨e4⟩ := generalizedUnits_four_zmod_47_ringEquiv
  obtain ⟨eCongr⟩ := unitRing_congr_ringEquiv e4
  obtain ⟨eU4⟩ := generalizedUnits_one_zmod_four_ringEquiv
  exact ⟨(generalizedUnitsSuccRingEquiv 4 (ZMod 47)).trans (eCongr.trans eU4)⟩

/-- `U^5(ZMod 47)` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_five_zmod_47 :
    IsBooleanRing (GeneralizedUnits 5 (ZMod 47)) := by
  obtain ⟨e5⟩ := generalizedUnits_five_zmod_47_ringEquiv
  exact (isBooleanRing_congr e5).mpr isBooleanRing_zmod_two

/-- For all `m ≥ 6`, `U^m(ZMod 47)` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_47 {m : ℕ} (hm : 6 ≤ m) :
    Subsingleton (GeneralizedUnits m (ZMod 47)) :=
  subsingleton_generalizedUnits_of_isBooleanRing_of_lt (by omega : 5 < m)
    isBooleanRing_generalizedUnits_five_zmod_47

/-- Worked decomposition example: `U^8(ZMod (47 ^ 6)) ≃+* ZMod 2 × ZMod 4 × ZMod 2 × ZMod 5`. -/
theorem generalizedUnits_eight_zmod_47_pow_six_ringEquiv :
    Nonempty (GeneralizedUnits 8 (ZMod (47 ^ 6)) ≃+* ZMod 2 × ZMod 4 × ZMod 2 × ZMod 5) := by
  obtain ⟨eStep⟩ := generalizedUnits_zmod_odd_prime_pow_step_ringEquiv
    (p := 47) (α := 6) (k := 8) (t := 5) (by decide) (by omega) (by omega) (by omega)
  let G : ℕ → Type := fun n ↦ GeneralizedUnits (8 - n) (ZMod 47)
  have hSubInit : ∀ j : ℕ, j < 4 - 1 → Subsingleton (G j) := fun j hj ↦
    subsingleton_generalizedUnits_zmod_47 (by omega)
  let eFin5 : ((j : Fin 5) → G j.val) ≃+* GeneralizedUnits 5 (ZMod 47) ×
      GeneralizedUnits 4 (ZMod 47) :=
    (finSplitLastRingEquiv G 4).trans
      ((finPiLastOfSubsingletonInitRingEquiv (by omega : 0 < 4) G hSubInit).prodCongr
        (RingEquiv.refl _))
  obtain ⟨ePow1⟩ := generalizedUnits_congr_ringEquiv 3
    (ZMod.ringEquivCongr (by norm_num : 47 ^ (6 - 5) = 47))
  obtain ⟨eU5⟩ := generalizedUnits_five_zmod_47_ringEquiv
  obtain ⟨eU4⟩ := generalizedUnits_four_zmod_47_ringEquiv
  obtain ⟨eU3⟩ := generalizedUnits_three_zmod_47_ringEquiv
  exact ⟨eStep.trans <| (eFin5.prodCongr ePow1).trans <|
    ((eU5.prodCongr eU4).prodCongr eU3).trans
      (prodAssocRingEquiv (ZMod 2) (ZMod 4) (ZMod 2 × ZMod 5))⟩

/-! ### Three-regime decomposition of `U^k(ZMod (p ^ α))` for odd primes -/

/-- For an odd prime `p` and `α ≤ k`, `U^k(ZMod (p ^ α))` is ring-isomorphic to
`(j : Fin α) → U^{k - j}(ZMod p)`. -/
theorem generalizedUnits_zmod_odd_prime_pow_of_le {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hαk : α ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin α) → GeneralizedUnits (k - j.val) (ZMod p))) := by
  obtain ⟨eStep⟩ := generalizedUnits_zmod_odd_prime_pow_step_ringEquiv hp hp2 (le_refl α) hαk
  have hp0 : NeZero (p ^ (α - α)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpow : p ^ (α - α) = 1 := by rw [Nat.sub_self, pow_zero]
  obtain ⟨eOne⟩ := generalizedUnits_congr_ringEquiv (k - α) (ZMod.ringEquivCongr hpow)
  have hSub : Subsingleton (GeneralizedUnits (k - α) (ZMod (p ^ (α - α)))) :=
    eOne.toEquiv.subsingleton_congr.mpr (generalizedUnits_zmod_one_subsingleton (k - α))
  exact ⟨eStep.trans (prodSubsingletonRightRingEquiv _ _)⟩

/-- Strict-inequality specialization of `generalizedUnits_zmod_odd_prime_pow_of_le` (`α < k`). -/
theorem generalizedUnits_zmod_odd_prime_pow_of_lt {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hαk : α < k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin α) → GeneralizedUnits (k - j.val) (ZMod p))) :=
  generalizedUnits_zmod_odd_prime_pow_of_le hp hp2 hαk.le

/-- Diagonal odd-prime-power decomposition: for an odd prime `p`,
`U^k(ZMod (p ^ k))` is ring-isomorphic to `(j : Fin k) → U^{k - j}(ZMod p)`. -/
theorem generalizedUnits_zmod_odd_prime_pow_diag {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ k)) ≃+*
      ((j : Fin k) → GeneralizedUnits (k - j.val) (ZMod p))) :=
  generalizedUnits_zmod_odd_prime_pow_of_le hp hp2 (le_refl k)

/-- Equality-hypothesis form of `generalizedUnits_zmod_odd_prime_pow_diag` (`α = k`). -/
theorem generalizedUnits_zmod_odd_prime_pow_of_eq {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hαk : α = k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin k) → GeneralizedUnits (k - j.val) (ZMod p))) := by
  subst hαk; exact generalizedUnits_zmod_odd_prime_pow_diag hp hp2

/-- Split diagonal odd-prime-power decomposition for `k > 0`:
`U^k(ZMod (p ^ k)) ≃+* ((j : Fin (k - 1)) → U^{k - j}(ZMod p)) × U^1(ZMod p)`. -/
theorem generalizedUnits_zmod_odd_prime_pow_diag_split {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ k)) ≃+*
      ((j : Fin (k - 1)) → GeneralizedUnits (k - j.val) (ZMod p)) ×
        GeneralizedUnits 1 (ZMod p)) := by
  obtain ⟨eDiag⟩ := generalizedUnits_zmod_odd_prime_pow_diag hp hp2 (k := k)
  let G : ℕ → Type := fun n ↦ GeneralizedUnits (k - n) (ZMod p)
  have hk_eq : k - (k - 1) = 1 := by omega
  exact ⟨eDiag.trans <|
    (finCongrPiRingEquiv (by omega : k = (k - 1) + 1) G).trans <|
      (finSplitLastRingEquiv G (k - 1)).trans
        ((RingEquiv.refl _).prodCongr (generalizedUnitsCongrIdx hk_eq (ZMod p)))⟩

/-- For an odd prime `p` and `k ≤ α`, `U^k(ZMod (p ^ α))` is ring-isomorphic to
`((j : Fin k) → U^{k - j}(ZMod p)) × ZMod (p ^ (α - k))`. -/
theorem generalizedUnits_zmod_odd_prime_pow_of_ge {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hkα : k ≤ α) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin k) → GeneralizedUnits (k - j.val) (ZMod p)) × ZMod (p ^ (α - k))) := by
  obtain ⟨eStep⟩ := generalizedUnits_zmod_odd_prime_pow_step_ringEquiv hp hp2 hkα (le_refl k)
  let eZero : GeneralizedUnits (k - k) (ZMod (p ^ (α - k))) ≃+* ZMod (p ^ (α - k)) :=
    (generalizedUnitsCongrIdx (Nat.sub_self k) _).trans (generalizedUnitsZeroRingEquiv _)
  exact ⟨eStep.trans ((RingEquiv.refl _).prodCongr eZero)⟩

/-- Strict-inequality specialization of `generalizedUnits_zmod_odd_prime_pow_of_ge` (`k < α`). -/
theorem generalizedUnits_zmod_odd_prime_pow_of_gt {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hkα : k < α) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin k) → GeneralizedUnits (k - j.val) (ZMod p)) × ZMod (p ^ (α - k))) :=
  generalizedUnits_zmod_odd_prime_pow_of_ge hp hp2 hkα.le

/-- Split large-exponent odd-prime-power decomposition for `k > 0` and `k < α`:
`U^k(ZMod (p ^ α)) ≃+*
  ((j : Fin (k - 1)) → U^{k - j}(ZMod p)) × U^1(ZMod p) × ZMod (p ^ (α - k))`. -/
theorem generalizedUnits_zmod_odd_prime_pow_of_gt_split {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hkα : k < α) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin (k - 1)) → GeneralizedUnits (k - j.val) (ZMod p)) ×
        GeneralizedUnits 1 (ZMod p) × ZMod (p ^ (α - k))) := by
  obtain ⟨eGt⟩ := generalizedUnits_zmod_odd_prime_pow_of_gt hp hp2 hkα
  let G : ℕ → Type := fun n ↦ GeneralizedUnits (k - n) (ZMod p)
  have hk_eq : k - (k - 1) = 1 := by omega
  let ePi : ((j : Fin k) → G j.val) ≃+*
      ((j : Fin (k - 1)) → G j.val) × GeneralizedUnits 1 (ZMod p) :=
    (finCongrPiRingEquiv (by omega : k = (k - 1) + 1) G).trans <|
      (finSplitLastRingEquiv G (k - 1)).trans
        ((RingEquiv.refl _).prodCongr (generalizedUnitsCongrIdx hk_eq (ZMod p)))
  exact ⟨eGt.trans ((ePi.prodCongr (RingEquiv.refl _)).trans (prodAssocRingEquiv _ _ _))⟩

/-! ### Decomposition of `U^k(ZMod (3 ^ α))` -/

/-- `U^1(ZMod 3)` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_one_zmod_three_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 3) ≃+* ZMod 2) :=
  generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 3) (by decide) (by omega)

/-- For every `i ≥ 2`, `U^i(ZMod 3)` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_three {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (GeneralizedUnits i (ZMod 3)) := by
  obtain ⟨e⟩ := generalizedUnits_zmod_odd_prime_ringEquiv (p := 3) (k := i)
    (by decide) (by omega) (by omega)
  have hSub : Subsingleton (GeneralizedUnits (i - 1) (ZMod (3 - 1))) :=
    generalizedUnits_zmod_two_subsingleton (by omega)
  exact e.toEquiv.subsingleton

/-- For every `i ≥ 2`, `U^i(ZMod 3)` is ring-isomorphic to `ZMod 1`. -/
theorem generalizedUnits_zmod_three_ringEquiv {i : ℕ} (hi : 2 ≤ i) :
    Nonempty (GeneralizedUnits i (ZMod 3) ≃+* ZMod 1) := by
  have hSub : Subsingleton (GeneralizedUnits i (ZMod 3)) :=
    subsingleton_generalizedUnits_zmod_three hi
  exact ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

private lemma generalizedUnits_fin_pi_zmod_three_ringEquiv {k : ℕ} (hk : 0 < k) :
    Nonempty (((j : Fin k) → GeneralizedUnits (k - j.val) (ZMod 3)) ≃+* ZMod 2) := by
  let G : ℕ → Type := fun n ↦ GeneralizedUnits (k - n) (ZMod 3)
  have hSub : ∀ j : ℕ, j < k - 1 → Subsingleton (G j) := fun j hj ↦
    subsingleton_generalizedUnits_zmod_three (by omega)
  have hk_eq : k - (k - 1) = 1 := by omega
  obtain ⟨e3⟩ := generalizedUnits_one_zmod_three_ringEquiv
  exact ⟨(finPiLastOfSubsingletonInitRingEquiv hk G hSub).trans
    ((generalizedUnitsCongrIdx hk_eq (ZMod 3)).trans e3)⟩

/-- For `k > 0` and `k < α`, `U^k(ZMod (3 ^ α))` is ring-isomorphic to
`ZMod 2 × ZMod (3 ^ (α - k))`. -/
theorem generalizedUnits_zmod_three_pow_of_gt {k α : ℕ} (hk : 0 < k) (hα : k < α) :
    Nonempty (GeneralizedUnits k (ZMod (3 ^ α)) ≃+* ZMod 2 × ZMod (3 ^ (α - k))) := by
  obtain ⟨eGt⟩ := generalizedUnits_zmod_odd_prime_pow_of_gt (p := 3) (by decide) (by omega) hα
  obtain ⟨ePi⟩ := generalizedUnits_fin_pi_zmod_three_ringEquiv hk
  exact ⟨eGt.trans (ePi.prodCongr (RingEquiv.refl _))⟩

/-- For `k > 0`, `U^k(ZMod (3 ^ k))` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_zmod_three_pow_diag {k : ℕ} (hk : 0 < k) :
    Nonempty (GeneralizedUnits k (ZMod (3 ^ k)) ≃+* ZMod 2) := by
  obtain ⟨eDiag⟩ := generalizedUnits_zmod_odd_prime_pow_diag (p := 3) (k := k)
    (by decide) (by omega)
  obtain ⟨ePi⟩ := generalizedUnits_fin_pi_zmod_three_ringEquiv hk
  exact ⟨eDiag.trans ePi⟩

/-- For `k > 0` and `α = k`, `U^k(ZMod (3 ^ α))` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_zmod_three_pow_of_eq {k α : ℕ} (hk : 0 < k) (hα : α = k) :
    Nonempty (GeneralizedUnits k (ZMod (3 ^ α)) ≃+* ZMod 2) := by
  subst hα; exact generalizedUnits_zmod_three_pow_diag hk

/-- For `α < k`, `U^k(ZMod (3 ^ α))` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_three_pow_of_lt {k α : ℕ} (hα : α < k) :
    Subsingleton (GeneralizedUnits k (ZMod (3 ^ α))) := by
  obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_of_lt (p := 3) (by decide) (by omega) hα
  have hSubPi : Subsingleton ((j : Fin α) → GeneralizedUnits (k - j.val) (ZMod 3)) :=
    subsingleton_fin_pi (fun n ↦ GeneralizedUnits (k - n) (ZMod 3)) fun j hj ↦
      subsingleton_generalizedUnits_zmod_three (by omega)
  exact eLt.toEquiv.subsingleton

/-- For `α < k`, `U^k(ZMod (3 ^ α))` is ring-isomorphic to `ZMod 1`. -/
theorem generalizedUnits_zmod_three_pow_of_lt {k α : ℕ} (hα : α < k) :
    Nonempty (GeneralizedUnits k (ZMod (3 ^ α)) ≃+* ZMod 1) := by
  have hSub : Subsingleton (GeneralizedUnits k (ZMod (3 ^ α))) :=
    subsingleton_generalizedUnits_zmod_three_pow_of_lt hα
  exact ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

/-- For `k > 0`, `U^k(ZMod (3 ^ α))` is trivial if and only if `α < k`. -/
theorem subsingleton_generalizedUnits_zmod_three_pow_iff {k α : ℕ} (hk : 0 < k) :
    Subsingleton (GeneralizedUnits k (ZMod (3 ^ α))) ↔ α < k := by
  refine ⟨fun hSub ↦ ?_, subsingleton_generalizedUnits_zmod_three_pow_of_lt⟩
  by_contra hge
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
  · obtain ⟨e⟩ := generalizedUnits_zmod_three_pow_of_eq hk heq.symm
    exact @false_of_nontrivial_of_subsingleton (ZMod 2) inferInstance
      (e.toEquiv.subsingleton_congr.mp hSub)
  · obtain ⟨e⟩ := generalizedUnits_zmod_three_pow_of_gt hk hgt
    have hProd : Subsingleton (ZMod 2 × ZMod (3 ^ (α - k))) :=
      e.toEquiv.subsingleton_congr.mp hSub
    exact @false_of_nontrivial_of_subsingleton (ZMod 2) inferInstance
      ⟨fun x y ↦ congrArg Prod.fst (@Subsingleton.elim _ hProd (x, 0) (y, 0))⟩

/-- For `k > 0`, `U^k(ZMod (3 ^ α))` is a boolean ring if and only if `α = k`. -/
theorem isBooleanRing_generalizedUnits_zmod_three_pow_iff {k α : ℕ} (hk : 0 < k) :
    IsBooleanRing (GeneralizedUnits k (ZMod (3 ^ α))) ↔ α = k := by
  rcases lt_trichotomy α k with hlt | rfl | hgt
  · have hSub : Subsingleton (GeneralizedUnits k (ZMod (3 ^ α))) :=
      subsingleton_generalizedUnits_zmod_three_pow_of_lt hlt
    exact iff_of_false (not_isBooleanRing_of_subsingleton _) (by omega)
  · obtain ⟨e⟩ := generalizedUnits_zmod_three_pow_diag hk
    exact iff_of_true ((isBooleanRing_congr e).mpr isBooleanRing_zmod_two) rfl
  · obtain ⟨e⟩ := generalizedUnits_zmod_three_pow_of_gt hk hgt
    refine iff_of_false ?_ (by omega)
    rw [isBooleanRing_congr e, isBooleanRing_prod_iff]
    simp only [ZMod.subsingleton_iff, isBooleanRing_zmod_iff]
    rintro ⟨-, hpow1 | hpow2, -⟩
    · exact absurd hpow1 (Nat.one_lt_pow (by omega : α - k ≠ 0) (by omega : 1 < 3)).ne'
    · have hge3 : 3 ^ 1 ≤ 3 ^ (α - k) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-! ### Reduction of `U^k(ZMod (p ^ α))` to iterates on `ZMod (p - 1)` and errata witness -/

private lemma oddPrimeFinPiPredRingEquiv {p t k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (htk : t ≤ k) :
    Nonempty (((j : Fin t) → GeneralizedUnits (k - j.val) (ZMod p)) ≃+*
      ((j : Fin t) → GeneralizedUnits (k - 1 - j.val) (ZMod (p - 1)))) := by
  classical
  have hFactor : ∀ j : Fin t,
      Nonempty (GeneralizedUnits (k - j.val) (ZMod p) ≃+*
        GeneralizedUnits (k - 1 - j.val) (ZMod (p - 1))) := fun j ↦ by
    obtain ⟨e⟩ := generalizedUnits_zmod_odd_prime_ringEquiv hp hp2 (k := k - j.val) (by omega)
    exact ⟨e.trans (generalizedUnitsCongrIdx (by omega : k - j.val - 1 = k - 1 - j.val) _)⟩
  exact ⟨RingEquiv.piCongrRight fun j ↦ (hFactor j).some⟩

/-- For an odd prime `p` and `α ≤ k`, `U^k(ZMod (p ^ α))` is ring-isomorphic to
`(j : Fin α) → U^{k - 1 - j}(ZMod (p - 1))`. -/
theorem generalizedUnits_zmod_odd_prime_pow_pred_of_le {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hαk : α ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin α) → GeneralizedUnits (k - 1 - j.val) (ZMod (p - 1)))) := by
  obtain ⟨eLe⟩ := generalizedUnits_zmod_odd_prime_pow_of_le hp hp2 hαk
  obtain ⟨ePi⟩ := oddPrimeFinPiPredRingEquiv hp hp2 hαk
  exact ⟨eLe.trans ePi⟩

/-- Strict-inequality specialization of `generalizedUnits_zmod_odd_prime_pow_pred_of_le`
(`α < k`). -/
theorem generalizedUnits_zmod_odd_prime_pow_pred_of_lt {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hαk : α < k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin α) → GeneralizedUnits (k - 1 - j.val) (ZMod (p - 1)))) :=
  generalizedUnits_zmod_odd_prime_pow_pred_of_le hp hp2 hαk.le

/-- Diagonal `ZMod (p - 1)` reduction for an odd prime `p` and `k > 0`:
`U^k(ZMod (p ^ k)) ≃+* ((j : Fin (k - 1)) → U^{k - 1 - j}(ZMod (p - 1))) × ZMod (p - 1)`. -/
theorem generalizedUnits_zmod_odd_prime_pow_pred_diag {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ k)) ≃+*
      ((j : Fin (k - 1)) → GeneralizedUnits (k - 1 - j.val) (ZMod (p - 1))) × ZMod (p - 1)) := by
  obtain ⟨eLe⟩ := generalizedUnits_zmod_odd_prime_pow_pred_of_le hp hp2 (le_refl k)
  let G : ℕ → Type := fun n ↦ GeneralizedUnits (k - 1 - n) (ZMod (p - 1))
  let eZero : GeneralizedUnits (k - 1 - (k - 1)) (ZMod (p - 1)) ≃+* ZMod (p - 1) :=
    (generalizedUnitsCongrIdx (Nat.sub_self (k - 1)) _).trans (generalizedUnitsZeroRingEquiv _)
  exact ⟨eLe.trans <|
    (finCongrPiRingEquiv (by omega : k = (k - 1) + 1) G).trans <|
      (finSplitLastRingEquiv G (k - 1)).trans ((RingEquiv.refl _).prodCongr eZero)⟩

/-- Equality-hypothesis form of `generalizedUnits_zmod_odd_prime_pow_pred_diag` (`α = k`). -/
theorem generalizedUnits_zmod_odd_prime_pow_pred_of_eq {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hαk : α = k) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin (k - 1)) → GeneralizedUnits (k - 1 - j.val) (ZMod (p - 1))) × ZMod (p - 1)) := by
  subst hαk; exact generalizedUnits_zmod_odd_prime_pow_pred_diag hp hp2 hk

/-- Counterexample at `p = 7, k = 3` showing that replacing `ZMod (p - 1)` by `ZMod (p - 2)` in
the second factor of the diagonal reduction is false (`|U^3(ZMod 343)| = 12` whereas
`|U^2(ZMod 6) × U^1(ZMod 5) × ZMod 6| = 24`). -/
theorem not_nonempty_generalizedUnits_three_zmod_seven_cubed_pred_two :
    ¬ Nonempty (GeneralizedUnits 3 (ZMod (7 ^ 3)) ≃+*
      GeneralizedUnits 2 (ZMod (7 - 1)) × GeneralizedUnits 1 (ZMod (7 - 2)) × ZMod (7 - 1)) := by
  rintro ⟨eBad⟩
  obtain ⟨eGood⟩ := generalizedUnits_three_zmod_odd_prime_pow_ge_three
    (p := 7) (α := 3) (by decide) (by omega) (by omega)
  have hSub26 : Subsingleton (GeneralizedUnits 2 (ZMod 6)) :=
    (subsingleton_generalizedUnits_two_zmod_iff 6).mpr (by decide)
  have hCard26 : Nat.card (GeneralizedUnits 2 (ZMod 6)) = 1 := by
    let e26 : GeneralizedUnits 2 (ZMod 6) ≃+* ZMod 1 := ringEquivOfSubsingleton _ (ZMod 1)
    rw [Nat.card_congr e26.toEquiv, Nat.card_zmod]
  have hCard16 : Nat.card (GeneralizedUnits 1 (ZMod 6)) = 2 := by
    obtain ⟨e16⟩ := generalizedUnits_zmod_mul_of_coprime 1 (m := 2) (n := 3) (by decide)
    have hSub12 : Subsingleton (GeneralizedUnits 1 (ZMod 2)) :=
      generalizedUnits_one_zmod_two_subsingleton
    obtain ⟨e3⟩ := generalizedUnits_one_zmod_three_ringEquiv
    have e6 : GeneralizedUnits 1 (ZMod 6) ≃+* ZMod 2 :=
      (ZMod.ringEquivCongr (by norm_num : 6 = 2 * 3) |> generalizedUnits_congr_ringEquiv 1).some
        |>.trans (e16.trans ((prodSubsingletonLeftRingEquiv _ _).trans e3))
    rw [Nat.card_congr e6.toEquiv, Nat.card_zmod]
  have hCard15 : Nat.card (GeneralizedUnits 1 (ZMod 5)) = 4 := by
    obtain ⟨e15⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 5) (by decide) (by omega)
    rw [Nat.card_congr e15.toEquiv, Nat.card_zmod]
  have hLHS : Nat.card (GeneralizedUnits 3 (ZMod (7 ^ 3))) = 12 := by
    rw [Nat.card_congr eGood.toEquiv, Nat.card_prod, Nat.card_prod, Nat.card_prod]
    change Nat.card (GeneralizedUnits 2 (ZMod 6)) *
      (Nat.card (GeneralizedUnits 1 (ZMod 6)) *
        (Nat.card (ZMod 6) * Nat.card (ZMod 1))) = 12
    rw [hCard26, hCard16, Nat.card_zmod, Nat.card_zmod]
  have hRHS : Nat.card (GeneralizedUnits 2 (ZMod (7 - 1)) ×
      GeneralizedUnits 1 (ZMod (7 - 2)) × ZMod (7 - 1)) = 24 := by
    rw [Nat.card_prod, Nat.card_prod]
    change Nat.card (GeneralizedUnits 2 (ZMod 6)) *
      (Nat.card (GeneralizedUnits 1 (ZMod 5)) * Nat.card (ZMod 6)) = 24
    rw [hCard26, hCard15, Nat.card_zmod]
  have hEq : Nat.card (GeneralizedUnits 3 (ZMod (7 ^ 3))) =
      Nat.card (GeneralizedUnits 2 (ZMod (7 - 1)) ×
        GeneralizedUnits 1 (ZMod (7 - 2)) × ZMod (7 - 1)) :=
    Nat.card_congr eBad.toEquiv
  omega

/-- Large-exponent `ZMod (p - 1)` reduction for an odd prime `p`, `k > 0`, and `k < α`:
`U^k(ZMod (p ^ α)) ≃+* ((j : Fin (k - 1)) → U^{k - 1 - j}(ZMod (p - 1))) ×
  ZMod (p ^ (α - k) * (p - 1))`. -/
theorem generalizedUnits_zmod_odd_prime_pow_pred_of_gt {p α k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hkα : k < α) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      ((j : Fin (k - 1)) → GeneralizedUnits (k - 1 - j.val) (ZMod (p - 1))) ×
        ZMod (p ^ (α - k) * (p - 1))) := by
  obtain ⟨eGt⟩ := generalizedUnits_zmod_odd_prime_pow_of_gt_split hp hp2 hk hkα
  obtain ⟨ePi⟩ := oddPrimeFinPiPredRingEquiv hp hp2 (t := k - 1) (k := k) (by omega)
  obtain ⟨eU1⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv hp hp2
  have hcop : Nat.Coprime (p ^ (α - k)) (p - 1) :=
    ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).pow_left (α - k)
  let eCRT : ZMod (p - 1) × ZMod (p ^ (α - k)) ≃+* ZMod (p ^ (α - k) * (p - 1)) :=
    RingEquiv.prodComm.trans (ZMod.chineseRemainder hcop).symm
  exact ⟨eGt.trans (ePi.prodCongr ((eU1.prodCongr (RingEquiv.refl _)).trans eCRT))⟩

/-! ### Explicit prime-power decompositions for `p = 5` and `p = 7` -/

/-- `U^1(ZMod 6)` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_one_zmod_six_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 6) ≃+* ZMod 2) := by
  have hSub2 : Subsingleton (GeneralizedUnits 1 (ZMod 2)) :=
    generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv 1
    ((ZMod.ringEquivCongr (by norm_num : 6 = 2 * 3)).trans
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)))
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod 3)
  obtain ⟨e3⟩ := generalizedUnits_one_zmod_three_ringEquiv
  exact ⟨eCongr.trans (eDrop.trans e3)⟩

/-- For every `i ≥ 2`, `U^i(ZMod 6)` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_six {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (GeneralizedUnits i (ZMod 6)) :=
  subsingleton_generalizedUnits_of_le hi
    ((subsingleton_generalizedUnits_two_zmod_iff 6).mpr (by decide))

private lemma oddPrimePowOfPredTwoHelper {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hU1 : Nonempty (GeneralizedUnits 1 (ZMod (p - 1)) ≃+* ZMod 2))
    (hSub : ∀ {i : ℕ}, 2 ≤ i → Subsingleton (GeneralizedUnits i (ZMod (p - 1)))) :
    (∀ {k α : ℕ}, 2 ≤ k → k < α →
      Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
        ZMod 2 × ZMod (p - 1) × ZMod (p ^ (α - k)))) ∧
    (∀ {k : ℕ}, 2 ≤ k →
      Nonempty (GeneralizedUnits k (ZMod (p ^ k)) ≃+* ZMod 2 × ZMod (p - 1))) ∧
    (∀ {k α : ℕ}, 0 < α → α + 1 = k →
      Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+* ZMod 2)) ∧
    (∀ {k α : ℕ}, α + 1 < k → Subsingleton (GeneralizedUnits k (ZMod (p ^ α)))) := by
  obtain ⟨e1⟩ := hU1
  have hPi {t k : ℕ} (ht : 0 < t) (htk : t + 1 = k) :
      Nonempty (((j : Fin t) → GeneralizedUnits (k - 1 - j.val) (ZMod (p - 1))) ≃+* ZMod 2) := by
    let G : ℕ → Type := fun n ↦ GeneralizedUnits (k - 1 - n) (ZMod (p - 1))
    have hInit : ∀ j : ℕ, j < t - 1 → Subsingleton (G j) := fun j hj ↦ hSub (by omega)
    have hIdx : k - 1 - (t - 1) = 1 := by omega
    exact ⟨(finPiLastOfSubsingletonInitRingEquiv ht G hInit).trans
      ((generalizedUnitsCongrIdx hIdx _).trans e1)⟩
  refine ⟨fun {k α} hk hkα ↦ ?_, fun {k} hk ↦ ?_, fun {k α} hα hαk ↦ ?_, fun {k α} hαk ↦ ?_⟩
  · obtain ⟨eGt⟩ := generalizedUnits_zmod_odd_prime_pow_of_gt_split hp hp2 (by omega) hkα
    obtain ⟨ePredPi⟩ := oddPrimeFinPiPredRingEquiv hp hp2 (t := k - 1) (k := k) (by omega)
    obtain ⟨ePi2⟩ := hPi (t := k - 1) (k := k) (by omega) (by omega)
    obtain ⟨eUp⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv hp hp2
    exact ⟨eGt.trans ((ePredPi.trans ePi2).prodCongr (eUp.prodCongr (RingEquiv.refl _)))⟩
  · obtain ⟨eDiag⟩ := generalizedUnits_zmod_odd_prime_pow_pred_diag hp hp2 (k := k) (by omega)
    obtain ⟨ePi2⟩ := hPi (t := k - 1) (k := k) (by omega) (by omega)
    exact ⟨eDiag.trans (ePi2.prodCongr (RingEquiv.refl _))⟩
  · obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_pred_of_lt hp hp2 (by omega : α < k)
    obtain ⟨ePi2⟩ := hPi (t := α) (k := k) hα hαk
    exact ⟨eLt.trans ePi2⟩
  · obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_pred_of_lt hp hp2 (by omega : α < k)
    have hSubAll : Subsingleton
        ((j : Fin α) → GeneralizedUnits (k - 1 - j.val) (ZMod (p - 1))) :=
      subsingleton_fin_pi (fun n ↦ GeneralizedUnits (k - 1 - n) (ZMod (p - 1))) fun j hj ↦
        hSub (by omega)
    exact eLt.toEquiv.subsingleton

/-- For `k ≥ 2` and `k < α`, `U^k(ZMod (5 ^ α))` is ring-isomorphic to
`ZMod 2 × ZMod 4 × ZMod (5 ^ (α - k))`. -/
theorem generalizedUnits_zmod_five_pow_of_gt {k α : ℕ} (hk : 2 ≤ k) (hα : k < α) :
    Nonempty (GeneralizedUnits k (ZMod (5 ^ α)) ≃+* ZMod 2 × ZMod 4 × ZMod (5 ^ (α - k))) :=
  (oddPrimePowOfPredTwoHelper (p := 5) (by decide) (by omega)
    generalizedUnits_one_zmod_four_ringEquiv subsingleton_generalizedUnits_zmod_four).1 hk hα

/-- For `k ≥ 2`, `U^k(ZMod (5 ^ k))` is ring-isomorphic to `ZMod 2 × ZMod 4`. -/
theorem generalizedUnits_zmod_five_pow_diag {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (5 ^ k)) ≃+* ZMod 2 × ZMod 4) :=
  (oddPrimePowOfPredTwoHelper (p := 5) (by decide) (by omega)
    generalizedUnits_one_zmod_four_ringEquiv subsingleton_generalizedUnits_zmod_four).2.1 hk

/-- For `k ≥ 2` and `α = k`, `U^k(ZMod (5 ^ α))` is ring-isomorphic to `ZMod 2 × ZMod 4`. -/
theorem generalizedUnits_zmod_five_pow_of_eq {k α : ℕ} (hk : 2 ≤ k) (hα : α = k) :
    Nonempty (GeneralizedUnits k (ZMod (5 ^ α)) ≃+* ZMod 2 × ZMod 4) := by
  subst hα; exact generalizedUnits_zmod_five_pow_diag hk

/-- For `α > 0` and `α + 1 = k`, `U^k(ZMod (5 ^ α))` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_zmod_five_pow_of_add_one_eq {k α : ℕ} (hα : 0 < α) (hαk : α + 1 = k) :
    Nonempty (GeneralizedUnits k (ZMod (5 ^ α)) ≃+* ZMod 2) :=
  (oddPrimePowOfPredTwoHelper (p := 5) (by decide) (by omega)
    generalizedUnits_one_zmod_four_ringEquiv subsingleton_generalizedUnits_zmod_four).2.2.1 hα hαk

/-- For `k ≥ 2`, `U^k(ZMod (5 ^ (k - 1)))` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_zmod_five_pow_pred {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (5 ^ (k - 1))) ≃+* ZMod 2) :=
  generalizedUnits_zmod_five_pow_of_add_one_eq (by omega) (by omega)

/-- For `α + 1 < k`, `U^k(ZMod (5 ^ α))` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_five_pow_of_add_one_lt {k α : ℕ} (hαk : α + 1 < k) :
    Subsingleton (GeneralizedUnits k (ZMod (5 ^ α))) :=
  (oddPrimePowOfPredTwoHelper (p := 5) (by decide) (by omega)
    generalizedUnits_one_zmod_four_ringEquiv subsingleton_generalizedUnits_zmod_four).2.2.2 hαk

/-- For `α + 1 < k`, `U^k(ZMod (5 ^ α))` is ring-isomorphic to `ZMod 1`. -/
theorem generalizedUnits_zmod_five_pow_of_add_one_lt {k α : ℕ} (hαk : α + 1 < k) :
    Nonempty (GeneralizedUnits k (ZMod (5 ^ α)) ≃+* ZMod 1) := by
  have hSub : Subsingleton (GeneralizedUnits k (ZMod (5 ^ α))) :=
    subsingleton_generalizedUnits_zmod_five_pow_of_add_one_lt hαk
  exact ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

/-- Counterexample at `k = 1, α = 1` showing that `U^1(ZMod (5 ^ 1))` is not isomorphic to
`ZMod 2 × ZMod 4` (`|U^1(ZMod 5)| = 4 ≠ 8`), so `k ≥ 2` is required in the `α = k` branch. -/
theorem not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_two_prod_four :
    ¬ Nonempty (GeneralizedUnits 1 (ZMod (5 ^ 1)) ≃+* ZMod 2 × ZMod 4) := by
  rintro ⟨eBad⟩
  obtain ⟨e5⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 5) (by decide) (by omega)
  have hLHS : Nat.card (GeneralizedUnits 1 (ZMod (5 ^ 1))) = 4 := by
    rw [pow_one, Nat.card_congr e5.toEquiv, Nat.card_zmod]
  have hRHS : Nat.card (ZMod 2 × ZMod 4) = 8 := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hEq := Nat.card_congr eBad.toEquiv
  omega

/-- At `k = 1`, `U^1(ZMod 5)` is ring-isomorphic to `ZMod 4`. -/
theorem generalizedUnits_one_zmod_five_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 5) ≃+* ZMod 4) :=
  generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 5) (by decide) (by omega)

/-- At `k = 1` and `1 < α`, `U^1(ZMod (5 ^ α))` is ring-isomorphic to
`ZMod 4 × ZMod (5 ^ (α - 1))`. -/
theorem generalizedUnits_one_zmod_five_pow_of_gt {α : ℕ} (hα : 1 < α) :
    Nonempty (GeneralizedUnits 1 (ZMod (5 ^ α)) ≃+* ZMod 4 × ZMod (5 ^ (α - 1))) :=
  generalizedUnits_one_zmod_odd_prime_pow_ringEquiv (p := 5) (by decide) (by omega) hα.le

/-- Counterexample at `k = 1, α = 2` showing that `U^1(ZMod (5 ^ 2))` is not isomorphic to
`ZMod 2 × ZMod 4 × ZMod (5 ^ 1)` (`|U^1(ZMod 25)| = 20 ≠ 40`), so `k ≥ 2` is required in the
`k < α` branch. -/
theorem not_nonempty_generalizedUnits_one_zmod_five_sq_ringEquiv :
    ¬ Nonempty (GeneralizedUnits 1 (ZMod (5 ^ 2)) ≃+* ZMod 2 × ZMod 4 × ZMod (5 ^ (2 - 1))) := by
  rintro ⟨eBad⟩
  obtain ⟨e25⟩ := generalizedUnits_one_zmod_five_pow_of_gt (α := 2) (by omega)
  have hLHS : Nat.card (GeneralizedUnits 1 (ZMod (5 ^ 2))) = 20 := by
    rw [Nat.card_congr e25.toEquiv, Nat.card_prod]
    change Nat.card (ZMod 4) * Nat.card (ZMod 5) = 20
    rw [Nat.card_zmod, Nat.card_zmod]
  have hRHS : Nat.card (ZMod 2 × ZMod 4 × ZMod (5 ^ (2 - 1))) = 40 := by
    rw [Nat.card_prod, Nat.card_prod]
    change Nat.card (ZMod 2) * (Nat.card (ZMod 4) * Nat.card (ZMod 5)) = 40
    rw [Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
  have hEq := Nat.card_congr eBad.toEquiv
  omega

/-- For `k ≥ 2` and `k < α`, `U^k(ZMod (7 ^ α))` is ring-isomorphic to
`ZMod 2 × ZMod 6 × ZMod (7 ^ (α - k))`. -/
theorem generalizedUnits_zmod_seven_pow_of_gt {k α : ℕ} (hk : 2 ≤ k) (hα : k < α) :
    Nonempty (GeneralizedUnits k (ZMod (7 ^ α)) ≃+* ZMod 2 × ZMod 6 × ZMod (7 ^ (α - k))) :=
  (oddPrimePowOfPredTwoHelper (p := 7) (by decide) (by omega)
    generalizedUnits_one_zmod_six_ringEquiv subsingleton_generalizedUnits_zmod_six).1 hk hα

/-- For `k ≥ 2`, `U^k(ZMod (7 ^ k))` is ring-isomorphic to `ZMod 2 × ZMod 6`. -/
theorem generalizedUnits_zmod_seven_pow_diag {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (7 ^ k)) ≃+* ZMod 2 × ZMod 6) :=
  (oddPrimePowOfPredTwoHelper (p := 7) (by decide) (by omega)
    generalizedUnits_one_zmod_six_ringEquiv subsingleton_generalizedUnits_zmod_six).2.1 hk

/-- For `k ≥ 2` and `α = k`, `U^k(ZMod (7 ^ α))` is ring-isomorphic to `ZMod 2 × ZMod 6`. -/
theorem generalizedUnits_zmod_seven_pow_of_eq {k α : ℕ} (hk : 2 ≤ k) (hα : α = k) :
    Nonempty (GeneralizedUnits k (ZMod (7 ^ α)) ≃+* ZMod 2 × ZMod 6) := by
  subst hα; exact generalizedUnits_zmod_seven_pow_diag hk

/-- For `α > 0` and `α + 1 = k`, `U^k(ZMod (7 ^ α))` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_zmod_seven_pow_of_add_one_eq {k α : ℕ} (hα : 0 < α) (hαk : α + 1 = k) :
    Nonempty (GeneralizedUnits k (ZMod (7 ^ α)) ≃+* ZMod 2) :=
  (oddPrimePowOfPredTwoHelper (p := 7) (by decide) (by omega)
    generalizedUnits_one_zmod_six_ringEquiv subsingleton_generalizedUnits_zmod_six).2.2.1 hα hαk

/-- For `k ≥ 2`, `U^k(ZMod (7 ^ (k - 1)))` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_zmod_seven_pow_pred {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (GeneralizedUnits k (ZMod (7 ^ (k - 1))) ≃+* ZMod 2) :=
  generalizedUnits_zmod_seven_pow_of_add_one_eq (by omega) (by omega)

/-- For `α + 1 < k`, `U^k(ZMod (7 ^ α))` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_seven_pow_of_add_one_lt {k α : ℕ} (hαk : α + 1 < k) :
    Subsingleton (GeneralizedUnits k (ZMod (7 ^ α))) :=
  (oddPrimePowOfPredTwoHelper (p := 7) (by decide) (by omega)
    generalizedUnits_one_zmod_six_ringEquiv subsingleton_generalizedUnits_zmod_six).2.2.2 hαk

/-- For `α + 1 < k`, `U^k(ZMod (7 ^ α))` is ring-isomorphic to `ZMod 1`. -/
theorem generalizedUnits_zmod_seven_pow_of_add_one_lt {k α : ℕ} (hαk : α + 1 < k) :
    Nonempty (GeneralizedUnits k (ZMod (7 ^ α)) ≃+* ZMod 1) := by
  have hSub : Subsingleton (GeneralizedUnits k (ZMod (7 ^ α))) :=
    subsingleton_generalizedUnits_zmod_seven_pow_of_add_one_lt hαk
  exact ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

/-- At `k = 1`, `U^1(ZMod 7)` is ring-isomorphic to `ZMod 6`. -/
theorem generalizedUnits_one_zmod_seven_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 7) ≃+* ZMod 6) :=
  generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 7) (by decide) (by omega)

/-- At `k = 1` and `1 < α`, `U^1(ZMod (7 ^ α))` is ring-isomorphic to
`ZMod 6 × ZMod (7 ^ (α - 1))`. -/
theorem generalizedUnits_one_zmod_seven_pow_of_gt {α : ℕ} (hα : 1 < α) :
    Nonempty (GeneralizedUnits 1 (ZMod (7 ^ α)) ≃+* ZMod 6 × ZMod (7 ^ (α - 1))) :=
  generalizedUnits_one_zmod_odd_prime_pow_ringEquiv (p := 7) (by decide) (by omega) hα.le

/-- Counterexample at `k = 1, α = 1` showing that `U^1(ZMod (7 ^ 1))` is not isomorphic to
`ZMod 2 × ZMod 6` (`|U^1(ZMod 7)| = 6 ≠ 12`), so `k ≥ 2` is required in the `α = k` branch. -/
theorem not_nonempty_generalizedUnits_one_zmod_seven_ringEquiv_two_prod_six :
    ¬ Nonempty (GeneralizedUnits 1 (ZMod (7 ^ 1)) ≃+* ZMod 2 × ZMod 6) := by
  rintro ⟨eBad⟩
  obtain ⟨e7⟩ := generalizedUnits_one_zmod_seven_ringEquiv
  have hLHS : Nat.card (GeneralizedUnits 1 (ZMod (7 ^ 1))) = 6 := by
    rw [pow_one, Nat.card_congr e7.toEquiv, Nat.card_zmod]
  have hRHS : Nat.card (ZMod 2 × ZMod 6) = 12 := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hEq := Nat.card_congr eBad.toEquiv
  omega

/-- Counterexample at `k = 1, α = 2` showing that `U^1(ZMod (7 ^ 2))` is not isomorphic to
`ZMod 2 × ZMod 6 × ZMod (7 ^ 1)` (`|U^1(ZMod 49)| = 42 ≠ 84`), so `k ≥ 2` is required in the
`k < α` branch. -/
theorem not_nonempty_generalizedUnits_one_zmod_seven_sq_ringEquiv :
    ¬ Nonempty (GeneralizedUnits 1 (ZMod (7 ^ 2)) ≃+* ZMod 2 × ZMod 6 × ZMod (7 ^ (2 - 1))) := by
  rintro ⟨eBad⟩
  obtain ⟨e49⟩ := generalizedUnits_one_zmod_seven_pow_of_gt (α := 2) (by omega)
  have hLHS : Nat.card (GeneralizedUnits 1 (ZMod (7 ^ 2))) = 42 := by
    rw [Nat.card_congr e49.toEquiv, Nat.card_prod]
    change Nat.card (ZMod 6) * Nat.card (ZMod 7) = 42
    rw [Nat.card_zmod, Nat.card_zmod]
  have hRHS : Nat.card (ZMod 2 × ZMod 6 × ZMod (7 ^ (2 - 1))) = 84 := by
    rw [Nat.card_prod, Nat.card_prod]
    change Nat.card (ZMod 2) * (Nat.card (ZMod 6) * Nat.card (ZMod 7)) = 84
    rw [Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
  have hEq := Nat.card_congr eBad.toEquiv
  omega

end Papers.arxiv_2101_00103
