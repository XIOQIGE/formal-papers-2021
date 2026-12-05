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

public import Papers.arxiv_2101_00103.PrimePowerDecomposition

import Mathlib.Tactic.NormNum

/-!
# Boolean and Trivial Generalized Groups of Units

This module formalizes Section 4 of Therrar Kadri and Mohammad El-Hindi, *On the Structure of the
Generalized Group of Units* (`arXiv:2101.00103v1`), under standard Lean axioms.

We characterize when the iterated generalized group of units `GeneralizedUnits k (ZMod n)`
(`U^k(ℤ_n)`) is a boolean ring (`IsBooleanRing`, nontrivial and idempotent) or trivial
(`Subsingleton`, equivalently ring-isomorphic to `ZMod 1`). After completing the prime-power
criteria for `2^α` and `3^α`, we establish the necessary bound `α < k` and the exact reductions to
`U^{k - α + 1}(ℤ_p)` for odd prime powers `p^α`, work through the explicit prime chain for
`U^9(ℤ_{23^6})`, prove diagonal shift invariance under `(k, α) ↦ (k + t, α + t)`, and establish
hereditary closure of triviality and boolean-or-trivial status along divisors `m ∣ n`.

## Main declarations

* `isBooleanRing_generalizedUnits_zmod_two_pow_iff`,
  `isBooleanRing_and_subsingleton_generalizedUnits_zmod_two_pow_iff`,
  `isBooleanRing_and_subsingleton_generalizedUnits_zmod_three_pow_iff`: complete boolean and
  trivial criteria for `U^k(ℤ_{2^α})` and `U^k(ℤ_{3^α})` when `k ≥ 1`.
* `lt_of_isBooleanRing_generalizedUnits_zmod_odd_prime_pow`,
  `lt_of_subsingleton_generalizedUnits_zmod_odd_prime_pow`: necessary condition `α < k` for odd
  prime powers (`p ≠ 3` in the boolean case, `α ≥ 1` in the trivial case).
* `isBooleanRing_generalizedUnits_zmod_odd_prime_pow_iff`,
  `generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_lt_of_isBooleanRing`,
  `generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_isBooleanRing`,
  `not_nonempty_generalizedUnits_three_zmod_eleven_sq_ringEquiv_two`: odd-prime-power boolean
  reduction to `U^{k - α + 1}(ℤ_p)`, guarded isomorphism, and counterexample at `p = 11, α = 2,
  k = 3` when the boolean hypothesis is omitted.
* `subsingleton_generalizedUnits_zmod_odd_prime_pow_iff`,
  `generalizedUnits_zmod_odd_prime_pow_ringEquiv_zmod_one_iff`: odd-prime-power triviality
  reduction to `U^{k - α + 1}(ℤ_p)`.
* `generalizedUnits_one_zmod_23_ringEquiv`, `generalizedUnits_two_zmod_23_ringEquiv`,
  `generalizedUnits_three_zmod_23_ringEquiv`, `generalizedUnits_four_zmod_23_ringEquiv`,
  `isBooleanRing_generalizedUnits_nine_zmod_23_pow_six`,
  `generalizedUnits_nine_zmod_23_pow_six_ringEquiv`: worked example `U^9(ℤ_{23^6}) ≃+* ℤ_2`, plus
  explicit prime-power characterizations for `p = 5, 7, 11, 23`.
* `isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff`,
  `generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_isBooleanRing`,
  `generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_subsingleton`,
  `not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_two_sq`,
  `not_nonempty_generalizedUnits_two_zmod_eleven_ringEquiv_three_sq`,
  `not_isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff`,
  `subsingleton_generalizedUnits_zmod_odd_prime_pow_add_iff`,
  `nontrivial_generalizedUnits_zmod_odd_prime_pow_add_iff`: shift invariance under `(k + t, α + t)`
  for odd primes, guarded shift isomorphisms, and counterexamples when the boolean/trivial
  hypothesis is omitted.
* `subsingleton_generalizedUnits_zmod_prime_pow_of_le`,
  `subsingleton_generalizedUnits_zmod_of_dvd`,
  `subsingleton_or_isBooleanRing_generalizedUnits_zmod_of_dvd`: monotonicity of triviality in prime
  exponents and divisor closure of trivial and boolean-or-trivial `U^k(ℤ_n)`.

## Source correspondence

* Section 4, Theorem 8 (, lines 929–944):
  `isBooleanRing_generalizedUnits_zmod_two_pow_two_mul`,
  `isBooleanRing_generalizedUnits_zmod_two_pow_iff`,
  `isBooleanRing_and_subsingleton_generalizedUnits_zmod_two_pow_iff`,
  `isBooleanRing_and_subsingleton_generalizedUnits_zmod_three_pow_iff`.
* Section 4, Lemma 6 (, lines 950–975):
  `lt_of_isBooleanRing_generalizedUnits_zmod_odd_prime_pow`.
* Section 4, Lemma 7 (, lines 977–1016):
  `lt_of_subsingleton_generalizedUnits_zmod_odd_prime_pow`.
* Section 4, Theorem 9 (, lines 1023–1064):
  `isBooleanRing_generalizedUnits_zmod_odd_prime_pow_iff`,
  `generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_lt_of_isBooleanRing`,
  `generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_isBooleanRing`,
  `not_nonempty_generalizedUnits_three_zmod_eleven_sq_ringEquiv_two`.
* Section 4, Theorem 10 (, lines 1066–1095):
  `subsingleton_generalizedUnits_zmod_odd_prime_pow_iff`,
  `generalizedUnits_zmod_odd_prime_pow_ringEquiv_zmod_one_iff`.
* Section 4, Worked Example (lines 1097–1120):
  `generalizedUnits_one_zmod_23_ringEquiv` through
  `generalizedUnits_nine_zmod_23_pow_six_ringEquiv`.
* Section 4, Theorem 11 (, lines 1121–1177):
  `isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff`,
  `generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_isBooleanRing`,
  `generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_isBooleanRing_add`,
  `generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_subsingleton`,
  `not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_two_sq`,
  `not_nonempty_generalizedUnits_two_zmod_eleven_ringEquiv_three_sq`.
* Section 4, Corollary 5 (lines 1181–1195):
  `not_isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff`,
  `subsingleton_generalizedUnits_zmod_odd_prime_pow_add_iff`,
  `nontrivial_generalizedUnits_zmod_odd_prime_pow_add_iff`.
* Section 4, Lemma 8 (, lines 1197–1230):
  `subsingleton_generalizedUnits_zmod_prime_pow_of_le`,
  `generalizedUnits_zmod_prime_pow_ringEquiv_zmod_one_of_le`.
* Section 4, Theorem 12 (, lines 1232–1264):
  `subsingleton_generalizedUnits_zmod_of_dvd`,
  `generalizedUnits_zmod_ringEquiv_zmod_one_of_dvd`.
* Section 4, Theorem 13 (lines 1266–1280):
  `subsingleton_or_isBooleanRing_generalizedUnits_zmod_of_dvd`,
  `ringEquiv_zmod_one_or_isBooleanRing_generalizedUnits_zmod_of_dvd`.

## Formalization Notes

* Section 4, Theorem 9 (, `arXiv:2101.00103v1`, lines 1027–1031): the concluding
  sentence `"Moreover, U^k(ℤ_{p^α}) ≈ U^{k-α+1}(ℤ_p)"` holds under the equivalent boolean
  conditions of the theorem (as assumed in both directions of the proof, lines 1036–1063), whereas
  without the boolean hypothesis it fails even when `p ≠ 3` and `1 ≤ α < k`: for `p = 11, α = 2,
  k = 3`, `U^3(ℤ_{11^2}) ≃+* ℤ_2 × ℤ_4` has cardinality `8` while `U^2(ℤ_{11}) ≃+* ℤ_4` has
  cardinality `4` (`not_nonempty_generalizedUnits_three_zmod_eleven_sq_ringEquiv_two`).
* Section 4, Theorem 11 (, `arXiv:2101.00103v1`, lines 1125–1126): similarly,
  `"Moreover, U^k(ℤ_{p^α}) ≈ U^{k+t}(ℤ_{p^{α+t}})"` holds when the generalized unit rings are
  boolean (as assumed in both directions of the proof, lines 1130, 1153, and 1175) or trivial,
  whereas without that hypothesis it fails: at `p = 5, k = 1, α = 1, t = 1`, `|U^1(ℤ_5)| = 4 ≠ 8 =
  |U^2(ℤ_{5^2})|` (`not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_two_sq`), and at `p = 11,
  k = 2, α = 1, t = 1` (where `p ≠ 3` and `α < k` also hold), `|U^2(ℤ_{11})| = 4 ≠ 8 =
  |U^3(ℤ_{11^2})|` (`not_nonempty_generalizedUnits_two_zmod_eleven_ringEquiv_three_sq`). In the
  proof of Theorem 11 (line 1144), the printed citation of Corollary is a
  cross-reference typo for Theorem 9 (, used on line 1154).
-/

public section

universe u v

namespace Papers.arxiv_2101_00103

/-! ### Private indexed-product helpers -/

private def prodSubsingletonLeftRingEquiv (A : Type u) (B : Type v)
    [NonAssocSemiring A] [NonAssocSemiring B] [Subsingleton A] :
    A × B ≃+* B :=
  RingEquiv.prodComm.trans (RingEquiv.prodZeroRing B A).symm

private lemma subsingleton_pi_iff {ι : Type u} {F : ι → Type v} [∀ i, Zero (F i)] :
    Subsingleton ((i : ι) → F i) ↔ ∀ i, Subsingleton (F i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun x y ↦ ?_⟩,
    fun h ↦ ⟨fun f g ↦ funext fun i ↦ @Subsingleton.elim _ (h i) (f i) (g i)⟩⟩
  let fx : (j : ι) → F j := fun j ↦ if hj : j = i then hj ▸ x else 0
  let fy : (j : ι) → F j := fun j ↦ if hj : j = i then hj ▸ y else 0
  simpa [fx, fy] using congr_fun (@Subsingleton.elim _ h fx fy) i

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

private lemma pos_of_isBooleanRing_generalizedUnits_zmod_pow {p α k : ℕ}
    (h : IsBooleanRing (GeneralizedUnits k (ZMod (p ^ α)))) : 1 ≤ α := by
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [pow_zero] at h
    have _ : Subsingleton (GeneralizedUnits k (ZMod 1)) :=
      generalizedUnits_zmod_one_subsingleton k
    exact False.elim (not_isBooleanRing_of_subsingleton _ h)
  · omega

/-! ### Powers of `2` and `3`: complete boolean and trivial criteria -/

/-- For `k ≥ 1`, `U^k(ZMod (2 ^ (2 * k)))` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_zmod_two_pow_two_mul {k : ℕ} (hk : 1 ≤ k) :
    IsBooleanRing (GeneralizedUnits k (ZMod (2 ^ (2 * k)))) := by
  obtain ⟨e⟩ := generalizedUnits_zmod_two_pow_two_mul hk
  exact (isBooleanRing_congr e).mpr isBooleanRing_zmod_two

/-- For `k ≥ 1`, `U^k(ZMod (2 ^ α))` is a boolean ring if and only if `α = 2 * k` or
`α = 2 * k + 1`. -/
theorem isBooleanRing_generalizedUnits_zmod_two_pow_iff {k α : ℕ} (hk : 1 ≤ k) :
    IsBooleanRing (GeneralizedUnits k (ZMod (2 ^ α))) ↔ α = 2 * k ∨ α = 2 * k + 1 := by
  by_cases hlt : α < 2 * k
  · have _ : Subsingleton (GeneralizedUnits k (ZMod (2 ^ α))) :=
      subsingleton_generalizedUnits_zmod_two_pow_of_lt hlt
    exact iff_of_false (not_isBooleanRing_of_subsingleton _) (by omega)
  · rcases (by omega : α = 2 * k ∨ α = 2 * k + 1 ∨ 2 * k + 1 < α) with rfl | rfl | hgt
    · exact iff_of_true (isBooleanRing_generalizedUnits_zmod_two_pow_two_mul hk) (Or.inl rfl)
    · exact iff_of_true (isBooleanRing_generalizedUnits_zmod_two_pow_two_mul_add_one hk)
        (Or.inr rfl)
    · obtain ⟨e⟩ := generalizedUnits_zmod_two_pow_of_gt hk (by omega : 2 * k < α)
      refine iff_of_false ?_ (by omega)
      rw [isBooleanRing_congr e, isBooleanRing_prod_iff]
      simp only [ZMod.subsingleton_iff, isBooleanRing_zmod_iff]
      rintro ⟨-, h1 | h2, -⟩
      · have hge4 : 2 ^ 2 ≤ 2 ^ (α - 2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hge4 : 2 ^ 2 ≤ 2 ^ (α - 2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        omega

/-- Combined boolean and triviality characterization for `U^k(ZMod (2 ^ α))` (`k ≥ 1`):
`U^k(ZMod (2 ^ α))` is boolean iff `α = 2 * k ∨ α = 2 * k + 1`, and trivial iff `α < 2 * k`. -/
theorem isBooleanRing_and_subsingleton_generalizedUnits_zmod_two_pow_iff {k α : ℕ}
    (hk : 1 ≤ k) :
    (IsBooleanRing (GeneralizedUnits k (ZMod (2 ^ α))) ↔ α = 2 * k ∨ α = 2 * k + 1) ∧
      (Subsingleton (GeneralizedUnits k (ZMod (2 ^ α))) ↔ α < 2 * k) :=
  ⟨isBooleanRing_generalizedUnits_zmod_two_pow_iff hk,
   subsingleton_generalizedUnits_zmod_two_pow_iff hk⟩

/-- Combined boolean and triviality characterization for `U^k(ZMod (3 ^ α))` (`k ≥ 1`):
`U^k(ZMod (3 ^ α))` is boolean iff `α = k`, and trivial iff `α < k`. -/
theorem isBooleanRing_and_subsingleton_generalizedUnits_zmod_three_pow_iff {k α : ℕ}
    (hk : 1 ≤ k) :
    (IsBooleanRing (GeneralizedUnits k (ZMod (3 ^ α))) ↔ α = k) ∧
      (Subsingleton (GeneralizedUnits k (ZMod (3 ^ α))) ↔ α < k) :=
  ⟨isBooleanRing_generalizedUnits_zmod_three_pow_iff hk,
   subsingleton_generalizedUnits_zmod_three_pow_iff hk⟩

/-! ### Necessary bound `α < k` for odd prime powers -/

/-- For any odd prime `p ≠ 3`, if `U^k(ZMod (p ^ α))` is a boolean ring, then `α < k`. -/
theorem lt_of_isBooleanRing_generalizedUnits_zmod_odd_prime_pow {p α k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hB : IsBooleanRing (GeneralizedUnits k (ZMod (p ^ α)))) : α < k := by
  by_contra hge
  have hkα : k ≤ α := Nat.le_of_not_lt hge
  have hα : 1 ≤ α := pos_of_isBooleanRing_generalizedUnits_zmod_pow hB
  have hp5 : 5 ≤ p := by
    have hp_ge2 := hp.two_le
    by_cases hp4 : p = 4
    · subst hp4
      exact absurd hp (by decide)
    · omega
  rcases lt_or_eq_of_le hkα with hlt | rfl
  · obtain ⟨e⟩ := generalizedUnits_zmod_odd_prime_pow_of_gt hp hp2 hlt
    have hProd := (isBooleanRing_congr e).mp hB
    have hge5 : p ≤ p ^ (α - k) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ α - k)
    rcases (isBooleanRing_prod_iff.mp hProd).2.1 with hSub | hBool
    · have h1 : p ^ (α - k) = 1 := ZMod.subsingleton_iff.mp hSub
      omega
    · have h2 : p ^ (α - k) = 2 := (isBooleanRing_zmod_iff _).mp hBool
      omega
  · obtain ⟨e⟩ := generalizedUnits_zmod_odd_prime_pow_diag_split hp hp2 hα
    obtain ⟨eU1⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv hp hp2
    have hProd := (isBooleanRing_congr (e.trans ((RingEquiv.refl _).prodCongr eU1))).mp hB
    rcases (isBooleanRing_prod_iff.mp hProd).2.1 with hSub | hBool
    · have h1 : p - 1 = 1 := ZMod.subsingleton_iff.mp hSub
      omega
    · have h2 : p - 1 = 2 := (isBooleanRing_zmod_iff _).mp hBool
      omega

/-- For any odd prime `p` and `α ≥ 1`, if `U^k(ZMod (p ^ α))` is trivial (`Subsingleton`), then
`α < k`. -/
theorem lt_of_subsingleton_generalizedUnits_zmod_odd_prime_pow {p α k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α)
    (hSub : Subsingleton (GeneralizedUnits k (ZMod (p ^ α)))) : α < k := by
  by_contra hge
  have hkα : k ≤ α := Nat.le_of_not_lt hge
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  rcases lt_or_eq_of_le hkα with hlt | rfl
  · obtain ⟨e⟩ := generalizedUnits_zmod_odd_prime_pow_of_gt hp hp2 hlt
    have hProd : Subsingleton (((j : Fin k) → GeneralizedUnits (k - j.val) (ZMod p)) ×
        ZMod (p ^ (α - k))) := e.toEquiv.subsingleton_congr.mp hSub
    have hRight : Subsingleton (ZMod (p ^ (α - k))) :=
      ⟨fun x y ↦ congrArg Prod.snd (@Subsingleton.elim _ hProd (0, x) (0, y))⟩
    have h1 : p ^ (α - k) = 1 := ZMod.subsingleton_iff.mp hRight
    have hge3 : p ≤ p ^ (α - k) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ α - k)
    omega
  · obtain ⟨e⟩ := generalizedUnits_zmod_odd_prime_pow_diag_split hp hp2 hα
    obtain ⟨eU1⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv hp hp2
    have hProd : Subsingleton (((j : Fin (k - 1)) → GeneralizedUnits (k - j.val) (ZMod p)) ×
        ZMod (p - 1)) :=
      (e.trans ((RingEquiv.refl _).prodCongr eU1)).toEquiv.subsingleton_congr.mp hSub
    have hRight : Subsingleton (ZMod (p - 1)) :=
      ⟨fun x y ↦ congrArg Prod.snd (@Subsingleton.elim _ hProd (0, x) (0, y))⟩
    have h1 : p - 1 = 1 := ZMod.subsingleton_iff.mp hRight
    omega

/-! ### Reduction of boolean and trivial `U^k(ZMod (p ^ α))` to `U^{k - α + 1}(ZMod p)` -/

/-- For an odd prime `p` and `1 ≤ α < k`, if `U^{k - α + 1}(ZMod p)` is a boolean ring, then
`U^k(ZMod (p ^ α))` is ring-isomorphic to `U^{k - α + 1}(ZMod p)`. -/
theorem generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_lt_of_isBooleanRing {p α k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) (hαk : α < k)
    (hB : IsBooleanRing (GeneralizedUnits (k - α + 1) (ZMod p))) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+* GeneralizedUnits (k - α + 1) (ZMod p)) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_of_lt hp hp2 hαk
  let G : ℕ → Type := fun n ↦ GeneralizedUnits (k - n) (ZMod p)
  have hInit : ∀ j : ℕ, j < α - 1 → Subsingleton (G j) := fun j hj ↦
    subsingleton_generalizedUnits_of_isBooleanRing_of_lt (by omega : k - α + 1 < k - j) hB
  have hIdx : k - (α - 1) = k - α + 1 := by omega
  exact ⟨eLt.trans ((finPiLastOfSubsingletonInitRingEquiv hα G hInit).trans
    (generalizedUnitsCongrIdx hIdx (ZMod p)))⟩

/-- For an odd prime `p ≠ 3` and `α ≥ 1`, `U^k(ZMod (p ^ α))` is a boolean ring if and only if
`α < k` and `U^{k - α + 1}(ZMod p)` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_zmod_odd_prime_pow_iff {p α k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hα : 1 ≤ α) :
    IsBooleanRing (GeneralizedUnits k (ZMod (p ^ α))) ↔
      α < k ∧ IsBooleanRing (GeneralizedUnits (k - α + 1) (ZMod p)) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun hB ↦ ?_, fun ⟨hαk, hB⟩ ↦ ?_⟩
  · have hαk : α < k := lt_of_isBooleanRing_generalizedUnits_zmod_odd_prime_pow hp hp2 hp3 hB
    obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_of_lt hp hp2 hαk
    obtain ⟨hAll, j₀, hj₀⟩ := isBooleanRing_pi_iff.mp ((isBooleanRing_congr eLt).mp hB)
    let jLast : Fin α := ⟨α - 1, by omega⟩
    have hIdx : k - jLast.val = k - α + 1 := by
      dsimp [jLast]
      omega
    rcases hAll jLast with hSubLast | hBoolLast
    · have hSub0 : Subsingleton (GeneralizedUnits (k - j₀.val) (ZMod p)) :=
        subsingleton_generalizedUnits_of_le
          (by have := j₀.isLt; dsimp [jLast] at *; omega) hSubLast
      exact False.elim (not_isBooleanRing_of_subsingleton _ hj₀)
    · exact ⟨hαk, (isBooleanRing_congr (generalizedUnitsCongrIdx hIdx (ZMod p))).mp hBoolLast⟩
  · obtain ⟨e⟩ := generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_lt_of_isBooleanRing
      hp hp2 hα hαk hB
    exact (isBooleanRing_congr e).mpr hB

/-- Guarded isomorphism for boolean odd-prime-power generalized units: for any odd prime `p`, if
`U^k(ZMod (p ^ α))` is a boolean ring, then `U^k(ZMod (p ^ α))` is ring-isomorphic to
`U^{k - α + 1}(ZMod p)`. -/
theorem generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_isBooleanRing {p α k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (h : IsBooleanRing (GeneralizedUnits k (ZMod (p ^ α)))) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+* GeneralizedUnits (k - α + 1) (ZMod p)) := by
  have hα : 1 ≤ α := pos_of_isBooleanRing_generalizedUnits_zmod_pow h
  by_cases hp3 : p = 3
  · subst hp3
    have hk : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · have h2 : 3 ^ α = 2 := (isBooleanRing_zmod_iff _).mp h
        have hge3 : 3 ^ 1 ≤ 3 ^ α := Nat.pow_le_pow_right (by omega) hα
        omega
      · omega
    have hαk : α = k := (isBooleanRing_generalizedUnits_zmod_three_pow_iff hk).mp h
    subst hαk
    obtain ⟨eL⟩ := generalizedUnits_zmod_three_pow_diag hk
    obtain ⟨eR⟩ := generalizedUnits_one_zmod_three_ringEquiv
    have hIdx : α - α + 1 = 1 := by omega
    exact ⟨eL.trans (eR.symm.trans (generalizedUnitsCongrIdx hIdx (ZMod 3)).symm)⟩
  · obtain ⟨hαk, hB⟩ :=
      (isBooleanRing_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 hp3 hα).mp h
    exact generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_lt_of_isBooleanRing hp hp2 hα hαk hB

/-- For an odd prime `p` and `α ≥ 1`, `U^k(ZMod (p ^ α))` is trivial (`Subsingleton`) if and only
if `α < k` and `U^{k - α + 1}(ZMod p)` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_odd_prime_pow_iff {p α k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    Subsingleton (GeneralizedUnits k (ZMod (p ^ α))) ↔
      α < k ∧ Subsingleton (GeneralizedUnits (k - α + 1) (ZMod p)) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun hSub ↦ ?_, fun ⟨hαk, hSubLast⟩ ↦ ?_⟩
  · have hαk : α < k := lt_of_subsingleton_generalizedUnits_zmod_odd_prime_pow hp hp2 hα hSub
    obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_of_lt hp hp2 hαk
    have hPi : Subsingleton ((j : Fin α) → GeneralizedUnits (k - j.val) (ZMod p)) :=
      eLt.toEquiv.subsingleton_congr.mp hSub
    let jLast : Fin α := ⟨α - 1, by omega⟩
    have hLast : Subsingleton (GeneralizedUnits (k - jLast.val) (ZMod p)) :=
      (subsingleton_pi_iff.mp hPi) jLast
    have hIdx : k - jLast.val = k - α + 1 := by
      dsimp [jLast]
      omega
    exact ⟨hαk, (generalizedUnitsCongrIdx hIdx (ZMod p)).toEquiv.subsingleton_congr.mp hLast⟩
  · obtain ⟨eLt⟩ := generalizedUnits_zmod_odd_prime_pow_of_lt hp hp2 hαk
    have hPi : Subsingleton ((j : Fin α) → GeneralizedUnits (k - j.val) (ZMod p)) :=
      subsingleton_fin_pi (fun n ↦ GeneralizedUnits (k - n) (ZMod p)) fun j hj ↦
        subsingleton_generalizedUnits_of_le (by omega : k - α + 1 ≤ k - j) hSubLast
    exact eLt.toEquiv.subsingleton

/-- Ring-isomorphism-to-`ZMod 1` formulation of
`subsingleton_generalizedUnits_zmod_odd_prime_pow_iff`. -/
theorem generalizedUnits_zmod_odd_prime_pow_ringEquiv_zmod_one_iff {p α k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+* ZMod 1) ↔
      α < k ∧ Nonempty (GeneralizedUnits (k - α + 1) (ZMod p) ≃+* ZMod 1) := by
  rw [← subsingleton_iff_ringEquiv_zmod_one, ← subsingleton_iff_ringEquiv_zmod_one]
  exact subsingleton_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 hα

/-! ### Prime chains for `p = 11` and `p = 23` and worked example `U^9(ℤ_{23^6})` -/

/-- First iterate in the `p = 11` prime chain: `U^1(ZMod 11) ≃+* ZMod 2 × ZMod 5`. -/
theorem generalizedUnits_one_zmod_11_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 11) ≃+* ZMod 2 × ZMod 5) := by
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 11) (by decide) (by omega)
  have h10 : ZMod (11 - 1) ≃+* ZMod 2 × ZMod 5 :=
    (ZMod.ringEquivCongr (by norm_num : 11 - 1 = 2 * 5)).trans
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 5))
  exact ⟨e1.trans h10⟩

/-- Second iterate in the `p = 11` prime chain: `U^2(ZMod 11) ≃+* ZMod 4`. -/
theorem generalizedUnits_two_zmod_11_ringEquiv :
    Nonempty (GeneralizedUnits 2 (ZMod 11) ≃+* ZMod 4) := by
  have _ : Subsingleton (GeneralizedUnits 1 (ZMod 2)) :=
    generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_11_ringEquiv
  obtain ⟨eStep⟩ := unitRing_congr_ringEquiv e1
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod 5)
  obtain ⟨e5⟩ := generalizedUnits_one_zmod_five_ringEquiv
  exact ⟨(generalizedUnitsSuccRingEquiv 1 (ZMod 11)).trans (eStep.trans (eDrop.trans e5))⟩

/-- Third iterate in the `p = 11` prime chain: `U^3(ZMod 11) ≃+* ZMod 2`. -/
theorem generalizedUnits_three_zmod_11_ringEquiv :
    Nonempty (GeneralizedUnits 3 (ZMod 11) ≃+* ZMod 2) := by
  obtain ⟨e2⟩ := generalizedUnits_two_zmod_11_ringEquiv
  obtain ⟨eStep⟩ := unitRing_congr_ringEquiv e2
  obtain ⟨e4⟩ := generalizedUnits_one_zmod_four_ringEquiv
  exact ⟨(generalizedUnitsSuccRingEquiv 2 (ZMod 11)).trans (eStep.trans e4)⟩

/-- `U^3(ZMod 11)` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_three_zmod_11 :
    IsBooleanRing (GeneralizedUnits 3 (ZMod 11)) := by
  obtain ⟨e3⟩ := generalizedUnits_three_zmod_11_ringEquiv
  exact (isBooleanRing_congr e3).mpr isBooleanRing_zmod_two

/-- At `p = 11, α = 2, k = 3`, `U^3(ZMod (11 ^ 2))` is ring-isomorphic to `ZMod 2 × ZMod 4`. -/
theorem generalizedUnits_three_zmod_eleven_sq_ringEquiv :
    Nonempty (GeneralizedUnits 3 (ZMod (11 ^ 2)) ≃+* ZMod 2 × ZMod 4) := by
  obtain ⟨eStep⟩ := generalizedUnits_zmod_odd_prime_pow_pred_exp_ringEquiv
    (p := 11) (α := 2) (k := 3) (by decide) (by omega) (by omega) (by omega)
  obtain ⟨ePow⟩ := generalizedUnits_congr_ringEquiv 2
    (ZMod.ringEquivCongr (by norm_num : 11 ^ (2 - 1) = 11))
  obtain ⟨e3⟩ := generalizedUnits_three_zmod_11_ringEquiv
  obtain ⟨e2⟩ := generalizedUnits_two_zmod_11_ringEquiv
  exact ⟨eStep.trans (e3.prodCongr (ePow.trans e2))⟩

/-- Counterexample at `p = 11, α = 2, k = 3` (an odd prime `11 ≠ 3` with `1 ≤ α < k`) showing that
`U^k(ZMod (p ^ α))` is not isomorphic to `U^{k - α + 1}(ZMod p)` when the boolean hypothesis is
omitted (`|U^3(ZMod 121)| = 8 ≠ 4 = |U^2(ZMod 11)|`). -/
theorem not_nonempty_generalizedUnits_three_zmod_eleven_sq_ringEquiv_two :
    ¬ Nonempty (GeneralizedUnits 3 (ZMod (11 ^ 2)) ≃+*
      GeneralizedUnits (3 - 2 + 1) (ZMod 11)) := by
  rintro ⟨eBad⟩
  obtain ⟨eL⟩ := generalizedUnits_three_zmod_eleven_sq_ringEquiv
  obtain ⟨eR⟩ := generalizedUnits_two_zmod_11_ringEquiv
  have hLHS : Nat.card (GeneralizedUnits 3 (ZMod (11 ^ 2))) = 8 := by
    rw [Nat.card_congr eL.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hRHS : Nat.card (GeneralizedUnits (3 - 2 + 1) (ZMod 11)) = 4 := by
    change Nat.card (GeneralizedUnits 2 (ZMod 11)) = 4
    rw [Nat.card_congr eR.toEquiv, Nat.card_zmod]
  have hEq := Nat.card_congr eBad.toEquiv
  omega

/-- First iterate in the `p = 23` worked example: `U^1(ZMod 23) ≃+* ZMod 2 × ZMod 11`. -/
theorem generalizedUnits_one_zmod_23_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 23) ≃+* ZMod 2 × ZMod 11) := by
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 23) (by decide) (by omega)
  have h22 : ZMod (23 - 1) ≃+* ZMod 2 × ZMod 11 :=
    (ZMod.ringEquivCongr (by norm_num : 23 - 1 = 2 * 11)).trans
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 11))
  exact ⟨e1.trans h22⟩

/-- Second iterate in the `p = 23` worked example: `U^2(ZMod 23) ≃+* ZMod 2 × ZMod 5`. -/
theorem generalizedUnits_two_zmod_23_ringEquiv :
    Nonempty (GeneralizedUnits 2 (ZMod 23) ≃+* ZMod 2 × ZMod 5) := by
  have _ : Subsingleton (GeneralizedUnits 1 (ZMod 2)) :=
    generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_23_ringEquiv
  obtain ⟨eStep⟩ := unitRing_congr_ringEquiv e1
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod 11)
  obtain ⟨e11⟩ := generalizedUnits_one_zmod_11_ringEquiv
  exact ⟨(generalizedUnitsSuccRingEquiv 1 (ZMod 23)).trans (eStep.trans (eDrop.trans e11))⟩

/-- Third iterate in the `p = 23` worked example: `U^3(ZMod 23) ≃+* ZMod 4`. -/
theorem generalizedUnits_three_zmod_23_ringEquiv :
    Nonempty (GeneralizedUnits 3 (ZMod 23) ≃+* ZMod 4) := by
  have _ : Subsingleton (GeneralizedUnits 1 (ZMod 2)) :=
    generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e2⟩ := generalizedUnits_two_zmod_23_ringEquiv
  obtain ⟨eStep⟩ := unitRing_congr_ringEquiv e2
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod 5)
  obtain ⟨e5⟩ := generalizedUnits_one_zmod_five_ringEquiv
  exact ⟨(generalizedUnitsSuccRingEquiv 2 (ZMod 23)).trans (eStep.trans (eDrop.trans e5))⟩

/-- Fourth iterate in the `p = 23` worked example: `U^4(ZMod 23) ≃+* ZMod 2`. -/
theorem generalizedUnits_four_zmod_23_ringEquiv :
    Nonempty (GeneralizedUnits 4 (ZMod 23) ≃+* ZMod 2) := by
  obtain ⟨e3⟩ := generalizedUnits_three_zmod_23_ringEquiv
  obtain ⟨eStep⟩ := unitRing_congr_ringEquiv e3
  obtain ⟨e4⟩ := generalizedUnits_one_zmod_four_ringEquiv
  exact ⟨(generalizedUnitsSuccRingEquiv 3 (ZMod 23)).trans (eStep.trans e4)⟩

/-- `U^4(ZMod 23)` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_four_zmod_23 :
    IsBooleanRing (GeneralizedUnits 4 (ZMod 23)) := by
  obtain ⟨e4⟩ := generalizedUnits_four_zmod_23_ringEquiv
  exact (isBooleanRing_congr e4).mpr isBooleanRing_zmod_two

/-- Worked example conclusion: `U^9(ZMod (23 ^ 6))` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_nine_zmod_23_pow_six :
    IsBooleanRing (GeneralizedUnits 9 (ZMod (23 ^ 6))) :=
  (isBooleanRing_generalizedUnits_zmod_odd_prime_pow_iff
    (p := 23) (α := 6) (k := 9) (by decide) (by omega) (by omega) (by omega)).mpr
    ⟨by omega, isBooleanRing_generalizedUnits_four_zmod_23⟩

/-- Worked example reduction: `U^9(ZMod (23 ^ 6))` is ring-isomorphic to `U^4(ZMod 23)`. -/
theorem generalizedUnits_nine_zmod_23_pow_six_ringEquiv_four_zmod_23 :
    Nonempty (GeneralizedUnits 9 (ZMod (23 ^ 6)) ≃+* GeneralizedUnits 4 (ZMod 23)) :=
  generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_isBooleanRing
    (p := 23) (α := 6) (k := 9) (by decide) (by omega)
    isBooleanRing_generalizedUnits_nine_zmod_23_pow_six

/-- Worked example evaluation: `U^9(ZMod (23 ^ 6))` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_nine_zmod_23_pow_six_ringEquiv :
    Nonempty (GeneralizedUnits 9 (ZMod (23 ^ 6)) ≃+* ZMod 2) := by
  obtain ⟨eRed⟩ := generalizedUnits_nine_zmod_23_pow_six_ringEquiv_four_zmod_23
  obtain ⟨e4⟩ := generalizedUnits_four_zmod_23_ringEquiv
  exact ⟨eRed.trans e4⟩

/-! ### Explicit boolean and triviality criteria for `p = 5, 7, 11, 23` -/

private lemma oddPrimeBooleanStepIff {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hd : 2 ≤ d)
    (hNonBool : ∀ m : ℕ, m < d → ¬ IsBooleanRing (GeneralizedUnits m (ZMod p)))
    (hBool : IsBooleanRing (GeneralizedUnits d (ZMod p))) :
    (∀ {α k : ℕ}, 1 ≤ α →
      (IsBooleanRing (GeneralizedUnits k (ZMod (p ^ α))) ↔ k = α + (d - 1))) ∧
    (∀ {α k : ℕ}, 1 ≤ α →
      (Subsingleton (GeneralizedUnits k (ZMod (p ^ α))) ↔ α + (d - 1) < k)) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hSubGe : ∀ m : ℕ, d < m → Subsingleton (GeneralizedUnits m (ZMod p)) := fun m hm ↦
    subsingleton_generalizedUnits_of_isBooleanRing_of_lt hm hBool
  have hBoolSingle : ∀ m : ℕ, IsBooleanRing (GeneralizedUnits m (ZMod p)) ↔ m = d := by
    intro m
    rcases lt_trichotomy m d with hlt | rfl | hgt
    · exact iff_of_false (hNonBool m hlt) (by omega)
    · exact iff_of_true hBool rfl
    · have _ : Subsingleton (GeneralizedUnits m (ZMod p)) := hSubGe m hgt
      exact iff_of_false (not_isBooleanRing_of_subsingleton _) (by omega)
  have hSubSingle : ∀ m : ℕ, Subsingleton (GeneralizedUnits m (ZMod p)) ↔ d < m := by
    intro m
    refine ⟨fun hS ↦ ?_, hSubGe m⟩
    by_contra hle
    have hSubD : Subsingleton (GeneralizedUnits d (ZMod p)) :=
      subsingleton_generalizedUnits_of_le (Nat.le_of_not_lt hle) hS
    exact not_isBooleanRing_of_subsingleton _ hBool
  refine ⟨fun {α k} hα ↦ ?_, fun {α k} hα ↦ ?_⟩
  · rw [isBooleanRing_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 hp3 hα, hBoolSingle]
    omega
  · rw [subsingleton_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 hα, hSubSingle]
    omega

private lemma not_isBooleanRing_zmod_ne_two {n : ℕ} (hn2 : n ≠ 2) :
    ¬ IsBooleanRing (GeneralizedUnits 0 (ZMod n)) := by
  rw [isBooleanRing_generalizedUnits_zero_iff, isBooleanRing_zmod_iff]
  exact hn2

private lemma fivePowStepIff :
    (∀ {α k : ℕ}, 1 ≤ α →
      (IsBooleanRing (GeneralizedUnits k (ZMod (5 ^ α))) ↔ k = α + 1)) ∧
    (∀ {α k : ℕ}, 1 ≤ α →
      (Subsingleton (GeneralizedUnits k (ZMod (5 ^ α))) ↔ α + 1 < k)) := by
  have hU2 : IsBooleanRing (GeneralizedUnits 2 (ZMod 5)) := by
    obtain ⟨e⟩ := generalizedUnits_zmod_five_pow_pred (k := 2) (by omega)
    have hpow : 5 ^ (2 - 1) = 5 := by norm_num
    obtain ⟨ePow⟩ := generalizedUnits_congr_ringEquiv 2 (ZMod.ringEquivCongr hpow)
    exact (isBooleanRing_congr (ePow.symm.trans e)).mpr isBooleanRing_zmod_two
  have hNon : ∀ m : ℕ, m < 2 → ¬ IsBooleanRing (GeneralizedUnits m (ZMod 5)) := by
    intro m hm
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact not_isBooleanRing_zmod_ne_two (by omega)
    · obtain ⟨e1⟩ := generalizedUnits_one_zmod_five_ringEquiv
      rw [isBooleanRing_congr e1, isBooleanRing_zmod_iff]
      omega
  exact oddPrimeBooleanStepIff (p := 5) (d := 2) (by decide) (by omega) (by omega)
    (by omega) hNon hU2

/-- For `α ≥ 1`, `U^k(ZMod (5 ^ α))` is a boolean ring if and only if `k = α + 1`. -/
theorem isBooleanRing_generalizedUnits_zmod_five_pow_iff {α k : ℕ} (hα : 1 ≤ α) :
    IsBooleanRing (GeneralizedUnits k (ZMod (5 ^ α))) ↔ k = α + 1 :=
  fivePowStepIff.1 hα

/-- For `α ≥ 1`, `U^k(ZMod (5 ^ α))` is trivial if and only if `α + 1 < k`. -/
theorem subsingleton_generalizedUnits_zmod_five_pow_iff {α k : ℕ} (hα : 1 ≤ α) :
    Subsingleton (GeneralizedUnits k (ZMod (5 ^ α))) ↔ α + 1 < k :=
  fivePowStepIff.2 hα

private lemma sevenPowStepIff :
    (∀ {α k : ℕ}, 1 ≤ α →
      (IsBooleanRing (GeneralizedUnits k (ZMod (7 ^ α))) ↔ k = α + 1)) ∧
    (∀ {α k : ℕ}, 1 ≤ α →
      (Subsingleton (GeneralizedUnits k (ZMod (7 ^ α))) ↔ α + 1 < k)) := by
  have hU2 : IsBooleanRing (GeneralizedUnits 2 (ZMod 7)) := by
    obtain ⟨e⟩ := generalizedUnits_zmod_seven_pow_pred (k := 2) (by omega)
    have hpow : 7 ^ (2 - 1) = 7 := by norm_num
    obtain ⟨ePow⟩ := generalizedUnits_congr_ringEquiv 2 (ZMod.ringEquivCongr hpow)
    exact (isBooleanRing_congr (ePow.symm.trans e)).mpr isBooleanRing_zmod_two
  have hNon : ∀ m : ℕ, m < 2 → ¬ IsBooleanRing (GeneralizedUnits m (ZMod 7)) := by
    intro m hm
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact not_isBooleanRing_zmod_ne_two (by omega)
    · obtain ⟨e1⟩ := generalizedUnits_one_zmod_seven_ringEquiv
      rw [isBooleanRing_congr e1, isBooleanRing_zmod_iff]
      omega
  exact oddPrimeBooleanStepIff (p := 7) (d := 2) (by decide) (by omega) (by omega)
    (by omega) hNon hU2

/-- For `α ≥ 1`, `U^k(ZMod (7 ^ α))` is a boolean ring if and only if `k = α + 1`. -/
theorem isBooleanRing_generalizedUnits_zmod_seven_pow_iff {α k : ℕ} (hα : 1 ≤ α) :
    IsBooleanRing (GeneralizedUnits k (ZMod (7 ^ α))) ↔ k = α + 1 :=
  sevenPowStepIff.1 hα

/-- For `α ≥ 1`, `U^k(ZMod (7 ^ α))` is trivial if and only if `α + 1 < k`. -/
theorem subsingleton_generalizedUnits_zmod_seven_pow_iff {α k : ℕ} (hα : 1 ≤ α) :
    Subsingleton (GeneralizedUnits k (ZMod (7 ^ α))) ↔ α + 1 < k :=
  sevenPowStepIff.2 hα

private lemma elevenPowStepIff :
    (∀ {α k : ℕ}, 1 ≤ α →
      (IsBooleanRing (GeneralizedUnits k (ZMod (11 ^ α))) ↔ k = α + 2)) ∧
    (∀ {α k : ℕ}, 1 ≤ α →
      (Subsingleton (GeneralizedUnits k (ZMod (11 ^ α))) ↔ α + 2 < k)) := by
  have hNon : ∀ m : ℕ, m < 3 → ¬ IsBooleanRing (GeneralizedUnits m (ZMod 11)) := by
    intro m hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · exact not_isBooleanRing_zmod_ne_two (by omega)
    · obtain ⟨e1⟩ := generalizedUnits_one_zmod_11_ringEquiv
      rw [isBooleanRing_congr e1, isBooleanRing_prod_iff]
      simp only [ZMod.subsingleton_iff, isBooleanRing_zmod_iff]
      omega
    · obtain ⟨e2⟩ := generalizedUnits_two_zmod_11_ringEquiv
      rw [isBooleanRing_congr e2, isBooleanRing_zmod_iff]
      omega
  exact oddPrimeBooleanStepIff (p := 11) (d := 3) (by decide) (by omega) (by omega)
    (by omega) hNon isBooleanRing_generalizedUnits_three_zmod_11

/-- For `α ≥ 1`, `U^k(ZMod (11 ^ α))` is a boolean ring if and only if `k = α + 2`. -/
theorem isBooleanRing_generalizedUnits_zmod_eleven_pow_iff {α k : ℕ} (hα : 1 ≤ α) :
    IsBooleanRing (GeneralizedUnits k (ZMod (11 ^ α))) ↔ k = α + 2 :=
  elevenPowStepIff.1 hα

/-- For `α ≥ 1`, `U^k(ZMod (11 ^ α))` is trivial if and only if `α + 2 < k`. -/
theorem subsingleton_generalizedUnits_zmod_eleven_pow_iff {α k : ℕ} (hα : 1 ≤ α) :
    Subsingleton (GeneralizedUnits k (ZMod (11 ^ α))) ↔ α + 2 < k :=
  elevenPowStepIff.2 hα

private lemma twentyThreePowStepIff :
    (∀ {α k : ℕ}, 1 ≤ α →
      (IsBooleanRing (GeneralizedUnits k (ZMod (23 ^ α))) ↔ k = α + 3)) ∧
    (∀ {α k : ℕ}, 1 ≤ α →
      (Subsingleton (GeneralizedUnits k (ZMod (23 ^ α))) ↔ α + 3 < k)) := by
  have hNon : ∀ m : ℕ, m < 4 → ¬ IsBooleanRing (GeneralizedUnits m (ZMod 23)) := by
    intro m hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
    · exact not_isBooleanRing_zmod_ne_two (by omega)
    · obtain ⟨e1⟩ := generalizedUnits_one_zmod_23_ringEquiv
      rw [isBooleanRing_congr e1, isBooleanRing_prod_iff]
      simp only [ZMod.subsingleton_iff, isBooleanRing_zmod_iff]
      omega
    · obtain ⟨e2⟩ := generalizedUnits_two_zmod_23_ringEquiv
      rw [isBooleanRing_congr e2, isBooleanRing_prod_iff]
      simp only [ZMod.subsingleton_iff, isBooleanRing_zmod_iff]
      omega
    · obtain ⟨e3⟩ := generalizedUnits_three_zmod_23_ringEquiv
      rw [isBooleanRing_congr e3, isBooleanRing_zmod_iff]
      omega
  exact oddPrimeBooleanStepIff (p := 23) (d := 4) (by decide) (by omega) (by omega)
    (by omega) hNon isBooleanRing_generalizedUnits_four_zmod_23

/-- For `α ≥ 1`, `U^k(ZMod (23 ^ α))` is a boolean ring if and only if `k = α + 3`. -/
theorem isBooleanRing_generalizedUnits_zmod_23_pow_iff {α k : ℕ} (hα : 1 ≤ α) :
    IsBooleanRing (GeneralizedUnits k (ZMod (23 ^ α))) ↔ k = α + 3 :=
  twentyThreePowStepIff.1 hα

/-- For `α ≥ 1`, `U^k(ZMod (23 ^ α))` is trivial if and only if `α + 3 < k`. -/
theorem subsingleton_generalizedUnits_zmod_23_pow_iff {α k : ℕ} (hα : 1 ≤ α) :
    Subsingleton (GeneralizedUnits k (ZMod (23 ^ α))) ↔ α + 3 < k :=
  twentyThreePowStepIff.2 hα

/-! ### Diagonal shift invariance `(k, α) ↦ (k + t, α + t)` for odd primes -/

/-- For any odd prime `p`, `α ≥ 1`, and `k, t : ℕ`, `U^k(ZMod (p ^ α))` is a boolean ring if and
only if `U^{k + t}(ZMod (p ^ (α + t)))` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff {p α : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) (k t : ℕ) :
    IsBooleanRing (GeneralizedUnits k (ZMod (p ^ α))) ↔
      IsBooleanRing (GeneralizedUnits (k + t) (ZMod (p ^ (α + t)))) := by
  by_cases hp3 : p = 3
  · subst hp3
    rcases eq_or_ne k 0 with rfl | hk0
    · have hNotL : ¬ IsBooleanRing (GeneralizedUnits 0 (ZMod (3 ^ α))) := by
        rw [isBooleanRing_generalizedUnits_zero_iff, isBooleanRing_zmod_iff]
        have hge3 : 3 ^ 1 ≤ 3 ^ α := Nat.pow_le_pow_right (by omega) hα
        omega
      have hNotR : ¬ IsBooleanRing (GeneralizedUnits (0 + t) (ZMod (3 ^ (α + t)))) := by
        rcases eq_or_ne t 0 with rfl | ht0
        · simpa using hNotL
        · rw [zero_add, isBooleanRing_generalizedUnits_zmod_three_pow_iff (by omega : 0 < t)]
          omega
      exact iff_of_false hNotL hNotR
    · rw [isBooleanRing_generalizedUnits_zmod_three_pow_iff (by omega : 0 < k),
        isBooleanRing_generalizedUnits_zmod_three_pow_iff (by omega : 0 < k + t)]
      omega
  · rw [isBooleanRing_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 hp3 hα,
      isBooleanRing_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 hp3 (by omega : 1 ≤ α + t)]
    have hIdx : (k + t) - (α + t) + 1 = k - α + 1 := by omega
    rw [hIdx]
    exact and_congr_left' (by omega)

/-- Guarded shift isomorphism for boolean odd-prime-power generalized units: for any odd prime `p`,
if `U^k(ZMod (p ^ α))` is a boolean ring, then `U^k(ZMod (p ^ α))` is ring-isomorphic to
`U^{k + t}(ZMod (p ^ (α + t)))` for every `t : ℕ`. -/
theorem generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_isBooleanRing {p α k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (t : ℕ)
    (h : IsBooleanRing (GeneralizedUnits k (ZMod (p ^ α)))) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      GeneralizedUnits (k + t) (ZMod (p ^ (α + t)))) := by
  have hα : 1 ≤ α := pos_of_isBooleanRing_generalizedUnits_zmod_pow h
  have hAdd : IsBooleanRing (GeneralizedUnits (k + t) (ZMod (p ^ (α + t)))) :=
    (isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff hp hp2 hα k t).mp h
  obtain ⟨eL⟩ := generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_isBooleanRing hp hp2 h
  obtain ⟨eR⟩ := generalizedUnits_zmod_odd_prime_pow_ringEquiv_of_isBooleanRing hp hp2 hAdd
  have hIdx : k - α + 1 = (k + t) - (α + t) + 1 := by omega
  exact ⟨eL.trans ((generalizedUnitsCongrIdx hIdx (ZMod p)).trans eR.symm)⟩

/-- Converse guarded shift isomorphism: for an odd prime `p` and `α ≥ 1`, if
`U^{k + t}(ZMod (p ^ (α + t)))` is a boolean ring, then `U^k(ZMod (p ^ α))` is ring-isomorphic to
`U^{k + t}(ZMod (p ^ (α + t)))`. -/
theorem generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_isBooleanRing_add {p α k t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α)
    (h : IsBooleanRing (GeneralizedUnits (k + t) (ZMod (p ^ (α + t))))) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      GeneralizedUnits (k + t) (ZMod (p ^ (α + t)))) :=
  generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_isBooleanRing hp hp2 t
    ((isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff hp hp2 hα k t).mpr h)

/-- Counterexample at `p = 5, k = 1, α = 1, t = 1` showing that `U^k(ZMod (p ^ α))` is not
isomorphic to `U^{k + t}(ZMod (p ^ (α + t)))` when the boolean/trivial hypothesis is omitted
(`|U^1(ZMod 5)| = 4 ≠ 8 = |U^2(ZMod 25)|`). -/
theorem not_nonempty_generalizedUnits_one_zmod_five_ringEquiv_two_sq :
    ¬ Nonempty (GeneralizedUnits 1 (ZMod (5 ^ 1)) ≃+* GeneralizedUnits 2 (ZMod (5 ^ 2))) := by
  rintro ⟨eBad⟩
  obtain ⟨eL⟩ := generalizedUnits_one_zmod_five_ringEquiv
  obtain ⟨eR⟩ := generalizedUnits_zmod_five_pow_diag (k := 2) (by omega)
  have hLHS : Nat.card (GeneralizedUnits 1 (ZMod (5 ^ 1))) = 4 := by
    rw [pow_one, Nat.card_congr eL.toEquiv, Nat.card_zmod]
  have hRHS : Nat.card (GeneralizedUnits 2 (ZMod (5 ^ 2))) = 8 := by
    rw [Nat.card_congr eR.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hEq := Nat.card_congr eBad.toEquiv
  omega

/-- Counterexample at `p = 11, k = 2, α = 1, t = 1` (also satisfying `p ≠ 3` and `α < k`) showing
that `U^k(ZMod (p ^ α))` is not isomorphic to `U^{k + t}(ZMod (p ^ (α + t)))` when the
boolean/trivial hypothesis is omitted (`|U^2(ZMod 11)| = 4 ≠ 8 = |U^3(ZMod 121)|`). -/
theorem not_nonempty_generalizedUnits_two_zmod_eleven_ringEquiv_three_sq :
    ¬ Nonempty (GeneralizedUnits 2 (ZMod (11 ^ 1)) ≃+* GeneralizedUnits 3 (ZMod (11 ^ 2))) := by
  rintro ⟨eBad⟩
  obtain ⟨eL⟩ := generalizedUnits_two_zmod_11_ringEquiv
  obtain ⟨eR⟩ := generalizedUnits_three_zmod_eleven_sq_ringEquiv
  have hLHS : Nat.card (GeneralizedUnits 2 (ZMod (11 ^ 1))) = 4 := by
    rw [pow_one, Nat.card_congr eL.toEquiv, Nat.card_zmod]
  have hRHS : Nat.card (GeneralizedUnits 3 (ZMod (11 ^ 2))) = 8 := by
    rw [Nat.card_congr eR.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hEq := Nat.card_congr eBad.toEquiv
  omega

/-- For any odd prime `p` and `α ≥ 1`, `U^k(ZMod (p ^ α))` is not a boolean ring if and only if
`U^{k + t}(ZMod (p ^ (α + t)))` is not a boolean ring. -/
theorem not_isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff {p α : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) (k t : ℕ) :
    ¬ IsBooleanRing (GeneralizedUnits k (ZMod (p ^ α))) ↔
      ¬ IsBooleanRing (GeneralizedUnits (k + t) (ZMod (p ^ (α + t)))) :=
  not_congr (isBooleanRing_generalizedUnits_zmod_odd_prime_pow_add_iff hp hp2 hα k t)

/-- For any odd prime `p` and `α ≥ 1`, `U^k(ZMod (p ^ α))` is trivial (`Subsingleton`) if and only
if `U^{k + t}(ZMod (p ^ (α + t)))` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_odd_prime_pow_add_iff {p α : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) (k t : ℕ) :
    Subsingleton (GeneralizedUnits k (ZMod (p ^ α))) ↔
      Subsingleton (GeneralizedUnits (k + t) (ZMod (p ^ (α + t)))) := by
  rw [subsingleton_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 hα,
    subsingleton_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 (by omega : 1 ≤ α + t)]
  have hIdx : (k + t) - (α + t) + 1 = k - α + 1 := by omega
  rw [hIdx]
  exact and_congr_left' (by omega)

/-- For any odd prime `p` and `α ≥ 1`, `U^k(ZMod (p ^ α))` is nontrivial if and only if
`U^{k + t}(ZMod (p ^ (α + t)))` is nontrivial. -/
theorem nontrivial_generalizedUnits_zmod_odd_prime_pow_add_iff {p α : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) (k t : ℕ) :
    Nontrivial (GeneralizedUnits k (ZMod (p ^ α))) ↔
      Nontrivial (GeneralizedUnits (k + t) (ZMod (p ^ (α + t)))) := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial]
  exact not_congr (subsingleton_generalizedUnits_zmod_odd_prime_pow_add_iff hp hp2 hα k t)

/-- Trivial-case shift isomorphism: for any odd prime `p` and `α ≥ 1`, if `U^k(ZMod (p ^ α))` is
trivial (`Subsingleton`), then `U^k(ZMod (p ^ α))` is ring-isomorphic to
`U^{k + t}(ZMod (p ^ (α + t)))` for every `t : ℕ`. -/
theorem generalizedUnits_zmod_odd_prime_pow_add_ringEquiv_of_subsingleton {p α k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) (t : ℕ)
    (h : Subsingleton (GeneralizedUnits k (ZMod (p ^ α)))) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+*
      GeneralizedUnits (k + t) (ZMod (p ^ (α + t)))) := by
  have _ : Subsingleton (GeneralizedUnits (k + t) (ZMod (p ^ (α + t)))) :=
    (subsingleton_generalizedUnits_zmod_odd_prime_pow_add_iff hp hp2 hα k t).mp h
  exact ⟨ringEquivOfSubsingleton _ _⟩

/-! ### Exponent monotonicity and divisor closure for trivial and boolean `U^k(ZMod n)` -/

/-- For any prime `p` and `t ≤ α`, if `U^k(ZMod (p ^ α))` is trivial (`Subsingleton`), then
`U^k(ZMod (p ^ t))` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_zmod_prime_pow_of_le {p t α k : ℕ}
    (hp : p.Prime) (htα : t ≤ α)
    (hSub : Subsingleton (GeneralizedUnits k (ZMod (p ^ α)))) :
    Subsingleton (GeneralizedUnits k (ZMod (p ^ t))) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [pow_zero]
    exact generalizedUnits_zmod_one_subsingleton k
  · have ht : 1 ≤ t := by omega
    have hα : 1 ≤ α := le_trans ht htα
    by_cases hp2 : p = 2
    · subst hp2
      rcases eq_or_ne k 0 with rfl | hk0
      · have h1 : 2 ^ α = 1 := ZMod.subsingleton_iff.mp hSub
        have hge2 : 2 ^ 1 ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) hα
        omega
      · have hlt : α < 2 * k :=
          (subsingleton_generalizedUnits_zmod_two_pow_iff (by omega : 0 < k)).mp hSub
        exact subsingleton_generalizedUnits_zmod_two_pow_of_lt (by omega : t < 2 * k)
    · have _ : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨hαk, hLast⟩ :=
        (subsingleton_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 hα).mp hSub
      exact (subsingleton_generalizedUnits_zmod_odd_prime_pow_iff hp hp2 ht).mpr
        ⟨by omega, subsingleton_generalizedUnits_of_le (by omega : k - α + 1 ≤ k - t + 1) hLast⟩

/-- Ring-isomorphism-to-`ZMod 1` formulation of
`subsingleton_generalizedUnits_zmod_prime_pow_of_le`. -/
theorem generalizedUnits_zmod_prime_pow_ringEquiv_zmod_one_of_le {p t α k : ℕ}
    (hp : p.Prime) (htα : t ≤ α)
    (h : Nonempty (GeneralizedUnits k (ZMod (p ^ α)) ≃+* ZMod 1)) :
    Nonempty (GeneralizedUnits k (ZMod (p ^ t)) ≃+* ZMod 1) := by
  rw [← subsingleton_iff_ringEquiv_zmod_one] at h ⊢
  exact subsingleton_generalizedUnits_zmod_prime_pow_of_le hp htα h

/-- Prime-factorization characterization of trivial `U^k(ZMod n)` for `n ≠ 0`. -/
theorem subsingleton_generalizedUnits_zmod_iff_forall_primeFactors (k n : ℕ) [NeZero n] :
    Subsingleton (GeneralizedUnits k (ZMod n)) ↔
      ∀ p : n.primeFactors,
        Subsingleton (GeneralizedUnits k (ZMod ((p : ℕ) ^ n.factorization p))) := by
  obtain ⟨e⟩ := generalizedUnits_zmod_primeFactors_ringEquiv k n
  exact e.toEquiv.subsingleton_congr.trans subsingleton_pi_iff

/-- Prime-factorization characterization of boolean `U^k(ZMod n)` for `n ≠ 0`. -/
theorem isBooleanRing_generalizedUnits_zmod_iff_primeFactors (k n : ℕ) [NeZero n] :
    IsBooleanRing (GeneralizedUnits k (ZMod n)) ↔
      (∀ p : n.primeFactors,
        Subsingleton (GeneralizedUnits k (ZMod ((p : ℕ) ^ n.factorization p))) ∨
          IsBooleanRing (GeneralizedUnits k (ZMod ((p : ℕ) ^ n.factorization p)))) ∧
      ∃ p : n.primeFactors,
        IsBooleanRing (GeneralizedUnits k (ZMod ((p : ℕ) ^ n.factorization p))) := by
  obtain ⟨e⟩ := generalizedUnits_zmod_primeFactors_ringEquiv k n
  exact (isBooleanRing_congr e).trans isBooleanRing_pi_iff

/-- For `n ≠ 0`, if `U^k(ZMod n)` is trivial (`Subsingleton`), then `U^k(ZMod m)` is trivial
(`Subsingleton`) for every divisor `m ∣ n`. -/
theorem subsingleton_generalizedUnits_zmod_of_dvd {n m k : ℕ} [NeZero n] (hmn : m ∣ n)
    (hSub : Subsingleton (GeneralizedUnits k (ZMod n))) :
    Subsingleton (GeneralizedUnits k (ZMod m)) := by
  have hm0 : m ≠ 0 := fun hm0 ↦ NeZero.ne n (zero_dvd_iff.mp (hm0 ▸ hmn))
  have _ : NeZero m := ⟨hm0⟩
  rw [subsingleton_generalizedUnits_zmod_iff_forall_primeFactors] at hSub ⊢
  intro ⟨p, hp_mem⟩
  obtain ⟨hp, hp_dvd_m, -⟩ := Nat.mem_primeFactors.mp hp_mem
  have hp_mem_n : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_m.trans hmn, NeZero.ne n⟩
  have hle : m.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd hm0 (NeZero.ne n)).mpr hmn p
  exact subsingleton_generalizedUnits_zmod_prime_pow_of_le hp hle (hSub ⟨p, hp_mem_n⟩)

/-- Ring-isomorphism-to-`ZMod 1` formulation of `subsingleton_generalizedUnits_zmod_of_dvd`. -/
theorem generalizedUnits_zmod_ringEquiv_zmod_one_of_dvd {n m k : ℕ} [NeZero n] (hmn : m ∣ n)
    (h : Nonempty (GeneralizedUnits k (ZMod n) ≃+* ZMod 1)) :
    Nonempty (GeneralizedUnits k (ZMod m) ≃+* ZMod 1) := by
  rw [← subsingleton_iff_ringEquiv_zmod_one] at h ⊢
  exact subsingleton_generalizedUnits_zmod_of_dvd hmn h

/-- Contrapositive divisor monotonicity: for `n ≠ 0` and `m ∣ n`, if `U^k(ZMod m)` is nontrivial,
then `U^k(ZMod n)` is nontrivial. -/
theorem nontrivial_generalizedUnits_zmod_of_dvd {n m k : ℕ} [NeZero n] (hmn : m ∣ n)
    (hNon : Nontrivial (GeneralizedUnits k (ZMod m))) :
    Nontrivial (GeneralizedUnits k (ZMod n)) := by
  rw [← not_subsingleton_iff_nontrivial] at hNon ⊢
  exact fun hSub ↦ hNon (subsingleton_generalizedUnits_zmod_of_dvd hmn hSub)

/-- For `n ≠ 0`, if `U^k(ZMod n)` is a boolean ring, then for every divisor `m ∣ n`, `U^k(ZMod m)`
is either trivial (`Subsingleton`) or a boolean ring. -/
theorem subsingleton_or_isBooleanRing_generalizedUnits_zmod_of_dvd {n m k : ℕ} [NeZero n]
    (hmn : m ∣ n) (hB : IsBooleanRing (GeneralizedUnits k (ZMod n))) :
    Subsingleton (GeneralizedUnits k (ZMod m)) ∨ IsBooleanRing (GeneralizedUnits k (ZMod m)) := by
  have _ : NeZero m := ⟨fun hm0 ↦ NeZero.ne n (zero_dvd_iff.mp (hm0 ▸ hmn))⟩
  have hSubSuccN : Subsingleton (GeneralizedUnits (k + 1) (ZMod n)) :=
    (subsingleton_generalizedUnits_succ_iff k (ZMod n)).mpr (Or.inr hB)
  have hSubSuccM : Subsingleton (GeneralizedUnits (k + 1) (ZMod m)) :=
    subsingleton_generalizedUnits_zmod_of_dvd hmn hSubSuccN
  exact (subsingleton_generalizedUnits_succ_iff k (ZMod m)).mp hSubSuccM

/-- Ring-isomorphism-to-`ZMod 1` formulation of
`subsingleton_or_isBooleanRing_generalizedUnits_zmod_of_dvd`. -/
theorem ringEquiv_zmod_one_or_isBooleanRing_generalizedUnits_zmod_of_dvd {n m k : ℕ} [NeZero n]
    (hmn : m ∣ n) (hB : IsBooleanRing (GeneralizedUnits k (ZMod n))) :
    Nonempty (GeneralizedUnits k (ZMod m) ≃+* ZMod 1) ∨
      IsBooleanRing (GeneralizedUnits k (ZMod m)) := by
  rw [← subsingleton_iff_ringEquiv_zmod_one]
  exact subsingleton_or_isBooleanRing_generalizedUnits_zmod_of_dvd hmn hB

end Papers.arxiv_2101_00103
