module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srinivas Vivek, "Attacks on a
   Privacy-Preserving Publish-Subscribe System and a Ride-Hailing Service", arXiv:2105.04351,
   https://arxiv.org/abs/2105.04351. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_04351.CAPSS
public import Papers.arxiv_2105_04351.LpRide
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Non-Vacuity Witnesses

Intended-domain, non-degenerate concrete witnesses confirming that the hypotheses of all headline
theorems across `ModifiedPaillier`, `CAPSS`, and `LpRide` are jointly satisfiable:

* `witnessKeyPair35`: a modified Paillier key pair with distinct odd primes `p = 5`, `q = 7`
  (`N = 35`, `λ = 12`) and a non-trivial generator `g_p = 2 ≠ 1 + N`
  (`2 ^ 12 ≡ 421 = 12 * 35 + 1 (mod 1225)`, `μ = 3`), together with an independent blinding
  base `g = 3` (`3 ^ 12 ≡ 1016 = 29 * 35 + 1 (mod 1225)`).
* `witnessCAPSSUnit`, `witnessCAPSSNonUnit`, `witnessCAPSSZero`: concrete PP-CA-PSS contexts
  exercising Lemma 3 (`lem:blind`), Corollary 2 (`cor:broker` for unit `r_i = 4` and nonzero
  non-unit `r_i = 5`), broker threshold matching, and the sharpness counterexamples (`r_i = 0`
  and `r_i = 5`).
* `witnessLpRideSys`, `witnessGenLpRideSys`: a concrete 2-coordinate (`ω = 2`) lpRide system
  and a 2-coordinate generalized multi-modulus system (`N₀ = 15 ≠ N₁ = 35`) exercising
  Lemmas 4–5 (`lem:skid`, `lem:locr`), Remark 1 (`rem:n`), and Remark 2.
-/

public section

namespace Papers.arxiv_2105_04351

private theorem val_pow_two_twelve_mod_1225 :
    (((ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 ((5 * 7) ^ 2)) ^
        Nat.lcm (5 - 1) (7 - 1) : (ZMod ((5 * 7) ^ 2))ˣ) : ZMod ((5 * 7) ^ 2))).val = 421 := by
  have hcast :
      (((ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 ((5 * 7) ^ 2)) ^
          Nat.lcm (5 - 1) (7 - 1) : (ZMod ((5 * 7) ^ 2))ˣ) : ZMod ((5 * 7) ^ 2))) =
        ((2 ^ 12 : ℕ) : ZMod ((5 * 7) ^ 2)) := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    norm_num
  rw [hcast, ZMod.val_natCast]
  norm_num

private theorem val_pow_three_twelve_mod_1225 :
    (((ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 ((5 * 7) ^ 2)) ^
        Nat.lcm (5 - 1) (7 - 1) : (ZMod ((5 * 7) ^ 2))ˣ) : ZMod ((5 * 7) ^ 2))).val = 1016 := by
  have hcast :
      (((ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 ((5 * 7) ^ 2)) ^
          Nat.lcm (5 - 1) (7 - 1) : (ZMod ((5 * 7) ^ 2))ˣ) : ZMod ((5 * 7) ^ 2))) =
        ((3 ^ 12 : ℕ) : ZMod ((5 * 7) ^ 2)) := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    norm_num
  rw [hcast, ZMod.val_natCast]
  norm_num

private theorem val_pow_sixteen_four_mod_225 :
    (((Cslib.Crypto.Paillier.oneAddUnit (3 * 5) ^ Nat.lcm (3 - 1) (5 - 1) :
        (ZMod ((3 * 5) ^ 2))ˣ) : ZMod ((3 * 5) ^ 2))).val = 61 := by
  have hcast :
      (((Cslib.Crypto.Paillier.oneAddUnit (3 * 5) ^ Nat.lcm (3 - 1) (5 - 1) :
          (ZMod ((3 * 5) ^ 2))ˣ) : ZMod ((3 * 5) ^ 2))) =
        ((61 : ℕ) : ZMod ((3 * 5) ^ 2)) := by
    rw [Units.val_pow_eq_pow_val, Cslib.Crypto.Paillier.coe_oneAddUnit, ZMod.one_add_natCast_pow]
    norm_num
  rw [hcast, ZMod.val_natCast]
  norm_num

/-- Concrete non-degenerate `ModifiedPaillierKeyPair` with `p = 5`, `q = 7`, `N = 35`, `λ = 12`,
and non-trivial generator `g_p = 2 ≠ 1 + N`. -/
@[expose] def witnessKeyPair35 : ModifiedPaillierKeyPair where
  p := 5
  q := 7
  hp := by norm_num
  hq := by norm_num
  hne := by decide
  gP := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 ((5 * 7) ^ 2))
  hcop := by
    rw [paillierL_eq, val_pow_two_twelve_mod_1225]
    decide

/-- Concrete `ModifiedPaillierKeyPair` with `p = 3`, `q = 5`, `N = 15`, `λ = 4`, and
`g_p = 1 + 15 = 16`. -/
@[expose] def witnessKeyPair15 : ModifiedPaillierKeyPair where
  p := 3
  q := 5
  hp := by norm_num
  hq := by norm_num
  hne := by decide
  gP := Cslib.Crypto.Paillier.oneAddUnit (3 * 5)
  hcop := by
    rw [paillierL_eq, val_pow_sixteen_four_mod_225]
    decide

/-- Independent blinding base `g = 3 ∈ (ZMod (35 ^ 2))ˣ` distinct from `g_p = 2`. -/
@[expose] def witnessBaseG3 : (ZMod (witnessKeyPair35.N ^ 2))ˣ :=
  ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 ((5 * 7) ^ 2))

/-- Concrete PP-CA-PSS context on `N = 35` with unit scaling parameter `r_i = 4`. -/
@[expose] def witnessCAPSSUnit : CAPSSContext :=
  ⟨witnessKeyPair35, witnessBaseG3, 5, 4⟩

/-- Concrete PP-CA-PSS context on `N = 35` with nonzero non-unit scaling parameter `r_i = 5`. -/
@[expose] def witnessCAPSSNonUnit : CAPSSContext :=
  ⟨witnessKeyPair35, witnessBaseG3, 5, 5⟩

/-- Concrete PP-CA-PSS context on `N = 35` with zero scaling parameter `r_i = 0`. -/
@[expose] def witnessCAPSSZero : CAPSSContext :=
  ⟨witnessKeyPair35, witnessBaseG3, 5, 0⟩

/-- Concrete 2-coordinate (`ω = 2`) single-modulus lpRide system over `N = 35`. -/
@[expose] def witnessLpRideSys : LpRideSystem 2 :=
  ⟨witnessKeyPair35, witnessBaseG3, 3, 3, ![4, 9], ![6, 11]⟩

/-- Coordinate key-pair assignment for the 2-coordinate generalized lpRide witness (`N₀ = 15`,
`N₁ = 35`). -/
abbrev witnessGenKP : Fin 2 → ModifiedPaillierKeyPair :=
  Fin.cases witnessKeyPair15 (fun _ => witnessKeyPair35)

/-- Concrete 2-coordinate generalized multi-modulus lpRide system with `N₀ = 15 ≠ N₁ = 35`
(Remark 1, `rem:n`). -/
@[expose] def witnessGenLpRideSys : GenLpRideSystem 2 where
  kp := witnessGenKP
  g := Fin.cases (motive := fun i => (ZMod ((witnessGenKP i).N ^ 2))ˣ)
    (ZMod.unitOfCoprime 2 (by simp only [witnessGenKP, Fin.cases_zero]; decide))
    (fun _ => ZMod.unitOfCoprime 3 (by simp only [witnessGenKP, Fin.cases_succ]; decide))
  eps := Fin.cases (motive := fun i => ZMod (witnessGenKP i).N) 4 (fun _ => 9)
  xi := Fin.cases (motive := fun i => ZMod (witnessGenKP i).N) 6 (fun _ => 11)

/-- Non-vacuity witness for Section 2 (`lem:det`, `lem:gpl`, `cor:encm`, and decryption
correctness) on `N = 35` with non-trivial generator `g_p = 2 ≠ 1 + N`, distinct randomnesses
`r₁ = 2 ≠ r₂ = 3`, and message `m = 11`. -/
theorem witness_modified_paillier :
    ∃ r₁ r₂ : (ZMod witnessKeyPair35.N)ˣ,
      witnessKeyPair35.N = 35 ∧
      witnessKeyPair35.lambda = 12 ∧
      r₁ ≠ r₂ ∧
      witnessKeyPair35.N ∣ orderOf witnessKeyPair35.gP ∧
      witnessKeyPair35.encrypt 11 r₁ = witnessKeyPair35.encrypt 11 r₂ ∧
      witnessKeyPair35.encrypt 11 r₁ = forge witnessKeyPair35.pk 11 ∧
      decrypt witnessKeyPair35.pk
        ((witnessKeyPair35.encrypt 11 r₁ : (ZMod (witnessKeyPair35.N ^ 2))ˣ) :
          ZMod (witnessKeyPair35.N ^ 2)) = 11 := by
  refine ⟨ZMod.unitOfCoprime 2 (by decide), ZMod.unitOfCoprime 3 (by decide),
    rfl, by decide, ?_, witnessKeyPair35.N_dvd_orderOf_gP,
    lemma_det witnessKeyPair35 11 _ _, cor_encm witnessKeyPair35 11 _,
    decrypt_encrypt witnessKeyPair35 11 _⟩
  intro h
  have hval := congrArg (fun u : (ZMod witnessKeyPair35.N)ˣ => (u : ZMod witnessKeyPair35.N)) h
  rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime] at hval
  have hneq : (2 : ZMod (5 * 7)) ≠ (3 : ZMod (5 * 7)) := by decide
  exact hneq hval

/-- Non-vacuity witness for Section 3 (`lem:blind`, `cor:broker` for unit `r_i = 4` and nonzero
non-unit `r_i = 5`, broker threshold matching for `ℓ = 2`, and sharpness counterexamples for
`r_i = 0` and `r_i = 5`). -/
theorem witness_capss :
    ∃ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : (ZMod witnessKeyPair35.N)ˣ,
      IsUnit witnessCAPSSUnit.r ∧
      recoverBlindFromSubscriber (witnessCAPSSUnit.registerSubscriber ρ₁ ρ₂ ρ₃) =
        witnessCAPSSUnit.blindFactor ∧
      recoverBlindFromPublisher (witnessCAPSSUnit.registerPublisher ρ₁ ρ₂ ρ₃) =
        witnessCAPSSUnit.blindFactor ∧
      brokerRecoverSubscription witnessCAPSSUnit.kp.pk
        (witnessCAPSSUnit.registerSubscriber ρ₁ ρ₂ ρ₃)
        (witnessCAPSSUnit.blindSubscription 11 ρ₄ ρ₅) = 11 ∧
      (∀ x : ℕ, x < 2 ^ 2 →
        ((brokerMatchDiff witnessCAPSSUnit.kp.pk
            (witnessCAPSSUnit.blindSubscription (x : ZMod witnessCAPSSUnit.kp.N) ρ₁ ρ₂)
            (witnessCAPSSUnit.blindNotification (2 : ZMod witnessCAPSSUnit.kp.N) 2 ρ₃ ρ₄ ρ₅)).val
          ≤ witnessCAPSSUnit.kp.N / 2 ↔ x ≤ 2)) ∧
      brokerRecoverSubscriptionNat witnessCAPSSNonUnit.kp.pk
        (witnessCAPSSNonUnit.registerSubscriber ρ₁ ρ₂ ρ₃)
        (witnessCAPSSNonUnit.blindSubscription (3 : ZMod witnessCAPSSNonUnit.kp.N) ρ₄ ρ₅) = 3 ∧
      (witnessCAPSSNonUnit.r ≠ 0 ∧
        (0 : ZMod witnessCAPSSNonUnit.kp.N) ≠ (7 : ZMod witnessCAPSSNonUnit.kp.N) ∧
        witnessCAPSSNonUnit.blindSubscription 0 ρ₁ ρ₂ =
          witnessCAPSSNonUnit.blindSubscription 7 ρ₃ ρ₄) ∧
      ((0 : ZMod witnessCAPSSZero.kp.N) ≠ 1 ∧
        witnessCAPSSZero.blindSubscription 0 ρ₁ ρ₂ =
          witnessCAPSSZero.blindSubscription 1 ρ₃ ρ₄) := by
  let ρ₁ : (ZMod witnessKeyPair35.N)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let ρ₂ : (ZMod witnessKeyPair35.N)ˣ := ZMod.unitOfCoprime 3 (by decide)
  let ρ₃ : (ZMod witnessKeyPair35.N)ˣ := ZMod.unitOfCoprime 4 (by decide)
  let ρ₄ : (ZMod witnessKeyPair35.N)ˣ := ZMod.unitOfCoprime 6 (by decide)
  let ρ₅ : (ZMod witnessKeyPair35.N)ˣ := ZMod.unitOfCoprime 8 (by decide)
  have hUnit4 : IsUnit witnessCAPSSUnit.r :=
    (ZMod.isUnit_iff_coprime 4 (5 * 7)).mpr (by decide)
  have hNeZero5 : witnessCAPSSNonUnit.r ≠ 0 := by
    change (5 : ZMod (5 * 7)) ≠ 0
    decide
  have hMatch : ∀ x : ℕ, x < 2 ^ 2 →
      ((brokerMatchDiff witnessCAPSSUnit.kp.pk
          (witnessCAPSSUnit.blindSubscription (x : ZMod witnessCAPSSUnit.kp.N) ρ₁ ρ₂)
          (witnessCAPSSUnit.blindNotification (2 : ZMod witnessCAPSSUnit.kp.N) 2 ρ₃ ρ₄ ρ₅)).val
        ≤ witnessCAPSSUnit.kp.N / 2 ↔ x ≤ 2) := by
    intro x hx
    refine brokerMatch_decide_iff witnessCAPSSUnit (ℓ := 2) (v := 2) (x := x) 2
      ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ hx ?_ ?_
    · intro y hy
      have hy3 : y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases hy3 with rfl | rfl | rfl <;> decide
    · intro y hgt hlt
      have hy3 : y = 3 := by omega
      subst hy3
      decide
  refine ⟨ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, hUnit4,
    lemma_blind_subscriber witnessCAPSSUnit ρ₁ ρ₂ ρ₃,
    lemma_blind_publisher witnessCAPSSUnit ρ₁ ρ₂ ρ₃,
    cor_broker witnessCAPSSUnit hUnit4 11 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅,
    hMatch,
    cor_broker_of_lt_min_primes witnessCAPSSNonUnit hNeZero5
      (by decide : 3 < min 5 7) ρ₁ ρ₂ ρ₃ ρ₄ ρ₅,
    capss_nonunit_r_collision witnessCAPSSNonUnit rfl ρ₁ ρ₂ ρ₃ ρ₄,
    ⟨by decide, capss_r_eq_zero_collision witnessCAPSSZero rfl 0 1 ρ₁ ρ₂ ρ₃ ρ₄⟩⟩

/-- Non-vacuity witness for Section 4 (`lem:skid`, `lem:locr`, Remark 1 `rem:n`, and Remark 2)
on `witnessLpRideSys` (`ω = 2`, `N = 35`, `g_p = 2`, `g = 3`) and `witnessGenLpRideSys`
(`N₀ = 15 ≠ N₁ = 35`). -/
theorem witness_lpride :
    ∃ (r₁ r₂ : (ZMod witnessKeyPair35.N)ˣ)
      (rVec₁ rVec₂ : Fin 2 → (ZMod witnessKeyPair35.N)ˣ),
      (witnessGenLpRideSys.kp 0).N ≠ (witnessGenLpRideSys.kp 1).N ∧
      witnessLpRideSys.riderKeyGen r₁ rVec₁ rVec₂ =
        witnessLpRideSys.riderKeyGen r₂ rVec₂ rVec₁ ∧
      recoverTaxiKeyFromRider witnessLpRideSys.pk
        (witnessLpRideSys.riderKeyGen r₁ rVec₁ rVec₂) =
        witnessLpRideSys.taxiKeyGen r₂ rVec₂ rVec₁ ∧
      recoverRiderKeyFromTaxi witnessLpRideSys.pk
        (witnessLpRideSys.taxiKeyGen r₁ rVec₁ rVec₂) =
        witnessLpRideSys.riderKeyGen r₂ rVec₂ rVec₁ ∧
      (∀ i : Fin 2,
        (recoverRiderLocFromRider witnessLpRideSys.pk
          (witnessLpRideSys.riderKeyGen r₁ rVec₁ rVec₂)
          (reqGen ![3, 7] (witnessLpRideSys.riderKeyGen r₂ rVec₂ rVec₁) (0 : ℕ)) i).val =
          (![3, 7] : Fin 2 → ℕ) i) ∧
      (∀ i : Fin 2,
        (recoverRiderLocFromTaxi witnessLpRideSys.pk
          (witnessLpRideSys.taxiKeyGen r₁ rVec₁ rVec₂)
          (reqGen ![3, 7] (witnessLpRideSys.riderKeyGen r₂ rVec₂ rVec₁) (0 : ℕ)) i).val =
          (![3, 7] : Fin 2 → ℕ) i) ∧
      (∃ s : ℕ, witnessLpRideSys.g ^ s = forgeBase witnessLpRideSys.kp.pk) := by
  let r₁ : (ZMod witnessKeyPair35.N)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let r₂ : (ZMod witnessKeyPair35.N)ˣ := ZMod.unitOfCoprime 3 (by decide)
  let rVec₁ : Fin 2 → (ZMod witnessKeyPair35.N)ˣ := fun _ => r₁
  let rVec₂ : Fin 2 → (ZMod witnessKeyPair35.N)ˣ := fun _ => r₂
  have hc : ∀ i : Fin 2, (![3, 7] : Fin 2 → ℕ) i < witnessLpRideSys.kp.N := by
    intro i
    fin_cases i <;> decide
  have hgCop : Nat.Coprime
      (paillierL witnessKeyPair35.N
        ((witnessBaseG3 ^ witnessKeyPair35.lambda : (ZMod (witnessKeyPair35.N ^ 2))ˣ) :
          ZMod (witnessKeyPair35.N ^ 2))) witnessKeyPair35.N := by
    rw [paillierL_eq]
    change Nat.Coprime
      ((((ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 ((5 * 7) ^ 2)) ^
          Nat.lcm (5 - 1) (7 - 1) : (ZMod ((5 * 7) ^ 2))ˣ) :
        ZMod ((5 * 7) ^ 2)).val - 1) / (5 * 7)) (5 * 7)
    rw [val_pow_three_twelve_mod_1225]
    decide
  refine ⟨r₁, r₂, rVec₁, rVec₂, by decide,
    lemma_skid_riders_identical witnessLpRideSys r₁ r₂ rVec₁ rVec₂ rVec₂ rVec₁,
    lemma_skid_recover_taxi_from_rider witnessLpRideSys r₁ r₂ rVec₁ rVec₂ rVec₂ rVec₁,
    lemma_skid_recover_rider_from_taxi witnessLpRideSys r₁ r₂ rVec₁ rVec₂ rVec₂ rVec₁,
    fun i => lemma_locr_from_rider_nat witnessLpRideSys ![3, 7] (0 : ℕ)
      r₁ r₂ rVec₁ rVec₂ rVec₂ rVec₁ i (hc i),
    fun i => lemma_locr_from_taxi_nat witnessLpRideSys ![3, 7] (0 : ℕ)
      r₁ r₂ rVec₁ rVec₂ rVec₂ rVec₁ i (hc i),
    forgeBase_mem_zpowers_of_coprime witnessKeyPair35 witnessBaseG3 hgCop⟩

end Papers.arxiv_2105_04351
