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

public import Papers.arxiv_2105_04351.ModifiedPaillier
import Mathlib.Tactic.Ring

/-!
# Attack on the lpRide Ride-Hailing Service Protocol

Formalization of Section 4 (`sec:lpride`) of Srinivas Vivek, *"Attacks on a Privacy-Preserving
Publish-Subscribe System and a Ride-Hailing Service"* (`arXiv:2105.04351`), analyzing the lpRide
privacy-preserving ride-hailing service protocol of Yu et al. (2019).

## Main definitions

* `Papers.arxiv_2105_04351.LpRideSystem`, `LpRidePublicKey`, `RiderSecretKey`,
  `TaxiSecretKey`, `RideRequest`, `TaxiUpdate`: protocol entities and data structures (`eq:pklpr`,
  `eq:sku`, `eq:skt`, `eq:chatrp`, `eq:chatrm`, `eq:chattp`, `eq:chattm`).
* `Papers.arxiv_2105_04351.recoverEpsBlindFromRider`, `recoverXiBlindFromRider`,
  `recoverTaxiKeyFromRider`, `recoverEpsBlindFromTaxi`, `recoverXiBlindFromTaxi`,
  `recoverRiderKeyFromTaxi`: computable key-recovery attacks (`lem:skid`).
* `Papers.arxiv_2105_04351.recoverRiderLocFromRider`, `recoverRiderLocFromRiderViaMinus`,
  `recoverRiderLocFromTaxi`, `recoverRiderLocFromTaxiViaMinus`: computable rider-location
  recovery attacks (`lem:locr`).
* `Papers.arxiv_2105_04351.GenLpRideSystem`: generalized per-coordinate moduli/bases variant
  described in Remark 1 (`rem:n`).

## Main results

* `Papers.arxiv_2105_04351.reqGen_cPlus_eq`, `reqGen_cMinus_eq`, `taxiUpdate_cPlus_eq`,
  `taxiUpdate_cMinus_eq`, `matchPos_eq`, `matchNeg_eq`: protocol correctness equations.
* `Papers.arxiv_2105_04351.lemma_skid_riders_identical`, `lemma_skid_taxis_identical`,
  `lemma_skid_recover_blinds_from_rider`, `lemma_skid_recover_taxi_from_rider`,
  `lemma_skid_recover_blinds_from_taxi`, `lemma_skid_recover_rider_from_taxi` (`lem:skid`):
  all rider keys are identical, all taxi keys are identical, and any single rider or taxi key
  recovers all blinding factors and all remaining rider and taxi secret keys.
* `Papers.arxiv_2105_04351.lemma_locr_from_rider`, `lemma_locr_from_rider_nat`,
  `lemma_locr_from_taxi`, `lemma_locr_from_taxi_nat` (`lem:locr`): any rider or taxi recovers
  the location coordinates of all riders.
* `Papers.arxiv_2105_04351.remark_n_riders_identical`, `remark_n_taxis_identical`,
  `remark_n_recover_taxi_from_rider`, `remark_n_recover_rider_from_taxi`,
  `remark_n_recover_loc_from_rider`, `remark_n_recover_loc_from_taxi` (`rem:n`): the same
  attacks apply when distinct moduli and bases are used per coordinate.
* `Papers.arxiv_2105_04351.remark_rsp_disguised_as_rider`,
  `remark_rsp_disguised_as_taxi`, `remark_rsp_noncolluding_shift_invariance`: formalization of
  Remark 2 (disguised RSP vs. non-colluding RSP transcript invariance).
-/

public section

namespace Papers.arxiv_2105_04351

/-! ### Section 4.1: Standard lpRide System Initialization, Registration, and Matching -/

/-- Public key `PK = (N, g_p, g, μ, ℓ, κ)` of the single-modulus lpRide protocol (`eq:pklpr`,
Remark 1 `rem:n`). -/
@[ext]
structure LpRidePublicKey (ω : ℕ) where
  /-- Modified Paillier public key `(N, g_p, μ)`. -/
  mpk : ModifiedPaillierPublicKey
  /-- Blinding base `g ∈ (ZMod (N ^ 2))ˣ`. -/
  g : (ZMod (mpk.N ^ 2))ˣ
  /-- Bit length `ℓ` of road-network embedding coordinates. -/
  ell : ℕ
  /-- Bit-size parameter `κ` of taxi randomizers. -/
  kappa : ℕ

/-- Authority-initialized lpRide system parameters `(PK, SK)` for `ω` embedding coordinates
(Section 4.1, Remark 1 `rem:n`). -/
@[ext]
structure LpRideSystem (ω : ℕ) where
  /-- Shared modified Paillier key pair `(p, q, g_p)` giving `N`, `λ`, and `μ`. -/
  kp : ModifiedPaillierKeyPair
  /-- Blinding base `g ∈ (ZMod (N ^ 2))ˣ`. -/
  g : (ZMod (kp.N ^ 2))ˣ
  /-- Bit length `ℓ` of road-network embedding coordinates. -/
  ell : ℕ
  /-- Bit-size parameter `κ` of taxi randomizers. -/
  kappa : ℕ
  /-- Secret blinding exponents `ε = ⟨ε_i⟩_{1 ≤ i ≤ ω}` in `ZMod N`. -/
  eps : Fin ω → ZMod kp.N
  /-- Secret blinding exponents `ξ = ⟨ξ_i⟩_{1 ≤ i ≤ ω}` in `ZMod N`. -/
  xi : Fin ω → ZMod kp.N

/-- Rider secret key `sk_u = (E'(-1), ⟨g^(-ε_i) E'(-1)⟩, ⟨g^(-ξ_i) E'(-1)⟩)` (`eq:sku`). -/
@[ext]
structure RiderSecretKey (ω N : ℕ) where
  /-- First component `sk_u[1] = E'(-1)`. -/
  encNegOne : (ZMod (N ^ 2))ˣ
  /-- Second component `sk_u[2][i] = g^(-ε_i) * E'(-1)`. -/
  blindedEps : Fin ω → (ZMod (N ^ 2))ˣ
  /-- Third component `sk_u[3][i] = g^(-ξ_i) * E'(-1)`. -/
  blindedXi : Fin ω → (ZMod (N ^ 2))ˣ

/-- Taxi secret key `sk_{t_k} = (E'(1), ⟨g^(ε_i) E'(1)⟩, ⟨g^(ξ_i) E'(1)⟩)` (`eq:skt`). -/
@[ext]
structure TaxiSecretKey (ω N : ℕ) where
  /-- First component `sk_{t_k}[1] = E'(1)`. -/
  encOne : (ZMod (N ^ 2))ˣ
  /-- Second component `sk_{t_k}[2][i] = g^(ε_i) * E'(1)`. -/
  blindedEps : Fin ω → (ZMod (N ^ 2))ˣ
  /-- Third component `sk_{t_k}[3][i] = g^(ξ_i) * E'(1)`. -/
  blindedXi : Fin ω → (ZMod (N ^ 2))ˣ

/-- Encrypted ride request `R̂_u = (ĉ_u^+, ĉ_u^-, z_u)` sent by a rider to the RSP
(`eq:chatrp`, `eq:chatrm`). -/
@[ext]
structure RideRequest (ω N : ℕ) (Zone : Type*) where
  /-- Positive blinded ciphertext vector `ĉ_u^+`. -/
  cPlus : Fin ω → (ZMod (N ^ 2))ˣ
  /-- Negative blinded ciphertext vector `ĉ_u^-`. -/
  cMinus : Fin ω → (ZMod (N ^ 2))ˣ
  /-- Zone identifier `z_u`. -/
  zone : Zone

/-- Encrypted taxi location update `L̂_{t_k} = (ĉ_{t_k}^+, ĉ_{t_k}^-, z_{t_k})` sent by a taxi
to the RSP (`eq:chattp`, `eq:chattm`). -/
@[ext]
structure TaxiUpdate (ω N : ℕ) (Zone : Type*) where
  /-- Positive blinded ciphertext vector `ĉ_{t_k}^+`. -/
  cPlus : Fin ω → (ZMod (N ^ 2))ˣ
  /-- Negative blinded ciphertext vector `ĉ_{t_k}^-`. -/
  cMinus : Fin ω → (ZMod (N ^ 2))ˣ
  /-- Zone identifier `z_{t_k}`. -/
  zone : Zone

namespace LpRideSystem

/-- Public key broadcast by the authority (`eq:pklpr`). -/
abbrev pk {ω : ℕ} (sys : LpRideSystem ω) : LpRidePublicKey ω :=
  ⟨sys.kp.pk, sys.g, sys.ell, sys.kappa⟩

/-- Constant `(ω + 1)`-tuple `μ = ⟨μ_i⟩_{0 ≤ i ≤ ω}` (Remark 1 `rem:n`). -/
def muVec {ω : ℕ} (sys : LpRideSystem ω) : Fin (ω + 1) → ZMod sys.kp.N :=
  fun _ => sys.kp.mu

/-- Constant `(ω + 1)`-tuple `λ = ⟨λ_i⟩_{0 ≤ i ≤ ω}` (Remark 1 `rem:n`). -/
def lambdaVec {ω : ℕ} (sys : LpRideSystem ω) : Fin (ω + 1) → ℕ :=
  fun _ => sys.kp.lambda

/-- Coordinate blinding factor `g ^ ε_i`. -/
def epsBlind {ω : ℕ} (sys : LpRideSystem ω) (i : Fin ω) : (ZMod (sys.kp.N ^ 2))ˣ :=
  sys.g ^ (sys.eps i).val

/-- Coordinate blinding factor `g ^ ξ_i`. -/
def xiBlind {ω : ℕ} (sys : LpRideSystem ω) (i : Fin ω) : (ZMod (sys.kp.N ^ 2))ˣ :=
  sys.g ^ (sys.xi i).val

/-- Rider key generation `RiderKeyGen(u, PK, SK)` (`eq:sku`), permitting independent
randomnesses `r₀, rEps, rXi` across entries. -/
def riderKeyGen {ω : ℕ} (sys : LpRideSystem ω)
    (r₀ : (ZMod sys.kp.N)ˣ) (rEps rXi : Fin ω → (ZMod sys.kp.N)ˣ) :
    RiderSecretKey ω sys.kp.N where
  encNegOne := sys.kp.encrypt (-1) r₀
  blindedEps i := (sys.epsBlind i)⁻¹ * sys.kp.encrypt (-1) (rEps i)
  blindedXi i := (sys.xiBlind i)⁻¹ * sys.kp.encrypt (-1) (rXi i)

/-- Taxi key generation `TaxiKeyGen(t_k, PK, SK)` (`eq:skt`), permitting independent
randomnesses `r₀, rEps, rXi` across entries. -/
def taxiKeyGen {ω : ℕ} (sys : LpRideSystem ω)
    (r₀ : (ZMod sys.kp.N)ˣ) (rEps rXi : Fin ω → (ZMod sys.kp.N)ˣ) :
    TaxiSecretKey ω sys.kp.N where
  encOne := sys.kp.encrypt 1 r₀
  blindedEps i := sys.epsBlind i * sys.kp.encrypt 1 (rEps i)
  blindedXi i := sys.xiBlind i * sys.kp.encrypt 1 (rXi i)

end LpRideSystem

/-- Ride request generation `ReqGen(c_u, sk_u)` (`eq:chatrp`, `eq:chatrm`). -/
def reqGen {ω N : ℕ} {Zone : Type*} (c : Fin ω → ℕ) (sk : RiderSecretKey ω N) (zone : Zone) :
    RideRequest ω N Zone where
  cPlus i := sk.blindedEps i * sk.encNegOne ^ (-(c i : ℤ) - 1)
  cMinus i := sk.blindedXi i * sk.encNegOne ^ ((c i : ℤ) - 1)
  zone := zone

/-- Taxi location update generation `TaxiUpdate(c_{t_k}, sk_{t_k})` (`eq:chattp`,
`eq:chattm`). -/
def taxiUpdate {ω N : ℕ} {Zone : Type*} (c r₁ r₂ : Fin ω → ℕ) (sk : TaxiSecretKey ω N)
    (zone : Zone) : TaxiUpdate ω N Zone where
  cPlus i := sk.blindedXi i * sk.encOne ^ ((c i : ℤ) - 1 + (r₁ i : ℤ))
  cMinus i := sk.blindedEps i * sk.encOne ^ (-(c i : ℤ) - 1 + (r₂ i : ℤ))
  zone := zone

/-- Verification of `eq:chatrp`:
`ĉ_u^+[i] = sk_u[2][i] * sk_u[1]^(-c_u[i] - 1) = g^(-ε_i) * E'(c_u[i])`. -/
theorem reqGen_cPlus_eq {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω) (c : Fin ω → ℕ)
    (r₀ : (ZMod sys.kp.N)ˣ) (rEps rXi : Fin ω → (ZMod sys.kp.N)ˣ) (zone : Zone) (i : Fin ω) :
    (reqGen c (sys.riderKeyGen r₀ rEps rXi) zone).cPlus i =
      (sys.epsBlind i)⁻¹ * forge sys.kp.pk (c i : ZMod sys.kp.N) := by
  simp only [reqGen, LpRideSystem.riderKeyGen]
  rw [mul_assoc, cor_encm, cor_encm, ← forge_mul_int, ← forge_add]
  congr 2
  push_cast
  ring

/-- Verification of `eq:chatrm`:
`ĉ_u^-[i] = sk_u[3][i] * sk_u[1]^(c_u[i] - 1) = g^(-ξ_i) * E'(-c_u[i])`. -/
theorem reqGen_cMinus_eq {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω) (c : Fin ω → ℕ)
    (r₀ : (ZMod sys.kp.N)ˣ) (rEps rXi : Fin ω → (ZMod sys.kp.N)ˣ) (zone : Zone) (i : Fin ω) :
    (reqGen c (sys.riderKeyGen r₀ rEps rXi) zone).cMinus i =
      (sys.xiBlind i)⁻¹ * forge sys.kp.pk (-(c i : ZMod sys.kp.N)) := by
  simp only [reqGen, LpRideSystem.riderKeyGen]
  rw [mul_assoc, cor_encm, cor_encm, ← forge_mul_int, ← forge_add]
  congr 2
  push_cast
  ring

/-- Verification of `eq:chattp`:
`ĉ_{t_k}^+[i] = sk_{t_k}[3][i] * sk_{t_k}[1]^(c_{t_k}[i] - 1 + r_1[i])`
`= g^(ξ_i) * E'(c_{t_k}[i] + r_1[i])`. -/
theorem taxiUpdate_cPlus_eq {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (c r₁ r₂ : Fin ω → ℕ) (r₀ : (ZMod sys.kp.N)ˣ) (rEps rXi : Fin ω → (ZMod sys.kp.N)ˣ)
    (zone : Zone) (i : Fin ω) :
    (taxiUpdate c r₁ r₂ (sys.taxiKeyGen r₀ rEps rXi) zone).cPlus i =
      sys.xiBlind i * forge sys.kp.pk ((c i : ZMod sys.kp.N) + (r₁ i : ZMod sys.kp.N)) := by
  simp only [taxiUpdate, LpRideSystem.taxiKeyGen]
  rw [mul_assoc, cor_encm, cor_encm, ← forge_mul_int, ← forge_add]
  congr 2
  push_cast
  ring

/-- Verification of `eq:chattm`:
`ĉ_{t_k}^-[i] = sk_{t_k}[2][i] * sk_{t_k}[1]^(-c_{t_k}[i] - 1 + r_2[i])`
`= g^(ε_i) * E'(-c_{t_k}[i] + r_2[i])`. -/
theorem taxiUpdate_cMinus_eq {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (c r₁ r₂ : Fin ω → ℕ) (r₀ : (ZMod sys.kp.N)ˣ) (rEps rXi : Fin ω → (ZMod sys.kp.N)ˣ)
    (zone : Zone) (i : Fin ω) :
    (taxiUpdate c r₁ r₂ (sys.taxiKeyGen r₀ rEps rXi) zone).cMinus i =
      sys.epsBlind i * forge sys.kp.pk (-(c i : ZMod sys.kp.N) + (r₂ i : ZMod sys.kp.N)) := by
  simp only [taxiUpdate, LpRideSystem.taxiKeyGen]
  rw [mul_assoc, cor_encm, cor_encm, ← forge_mul_int, ← forge_add]
  congr 2
  push_cast
  ring

/-- RSP positive-coordinate ride matching `D'(ĉ_{t_k}^+[i] * ĉ_u^-[i])` (Section 4.1). -/
def matchPos {ω : ℕ} {Zone : Type*} (pk : LpRidePublicKey ω)
    (req : RideRequest ω pk.mpk.N Zone) (upd : TaxiUpdate ω pk.mpk.N Zone) (i : Fin ω) :
    ZMod pk.mpk.N :=
  decrypt pk.mpk ((upd.cPlus i * req.cMinus i : (ZMod (pk.mpk.N ^ 2))ˣ) : ZMod (pk.mpk.N ^ 2))

/-- RSP negative-coordinate ride matching `D'(ĉ_{t_k}^-[i] * ĉ_u^+[i])` (Section 4.1). -/
def matchNeg {ω : ℕ} {Zone : Type*} (pk : LpRidePublicKey ω)
    (req : RideRequest ω pk.mpk.N Zone) (upd : TaxiUpdate ω pk.mpk.N Zone) (i : Fin ω) :
    ZMod pk.mpk.N :=
  decrypt pk.mpk ((upd.cMinus i * req.cPlus i : (ZMod (pk.mpk.N ^ 2))ˣ) : ZMod (pk.mpk.N ^ 2))

/-- Ride-matching correctness (`matchPos`):
`D'(ĉ_{t_k}^+[i] * ĉ_u^-[i]) = c_{t_k}[i] - c_u[i] + r_1[i]`. -/
theorem matchPos_eq {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (cRider cTaxi r₁ r₂ : Fin ω → ℕ)
    (r₀ r'₀ : (ZMod sys.kp.N)ˣ) (rEps rXi r'Eps r'Xi : Fin ω → (ZMod sys.kp.N)ˣ)
    (zRider zTaxi : Zone) (i : Fin ω) :
    matchPos sys.pk (reqGen cRider (sys.riderKeyGen r₀ rEps rXi) zRider)
        (taxiUpdate cTaxi r₁ r₂ (sys.taxiKeyGen r'₀ r'Eps r'Xi) zTaxi) i =
      (cTaxi i : ZMod sys.kp.N) - (cRider i : ZMod sys.kp.N) + (r₁ i : ZMod sys.kp.N) := by
  unfold matchPos
  rw [taxiUpdate_cPlus_eq, reqGen_cMinus_eq]
  have hmul :
      (sys.xiBlind i * forge sys.kp.pk ((cTaxi i : ZMod sys.kp.N) + (r₁ i : ZMod sys.kp.N))) *
        ((sys.xiBlind i)⁻¹ * forge sys.kp.pk (-(cRider i : ZMod sys.kp.N))) =
      forge sys.kp.pk
        ((cTaxi i : ZMod sys.kp.N) - (cRider i : ZMod sys.kp.N) + (r₁ i : ZMod sys.kp.N)) := by
    calc
      (sys.xiBlind i * forge sys.kp.pk ((cTaxi i : ZMod sys.kp.N) + (r₁ i : ZMod sys.kp.N))) *
          ((sys.xiBlind i)⁻¹ * forge sys.kp.pk (-(cRider i : ZMod sys.kp.N)))
          = (sys.xiBlind i * (sys.xiBlind i)⁻¹) *
              (forge sys.kp.pk ((cTaxi i : ZMod sys.kp.N) + (r₁ i : ZMod sys.kp.N)) *
                forge sys.kp.pk (-(cRider i : ZMod sys.kp.N))) := by
            exact mul_mul_mul_comm _ _ _ _
      _ = forge sys.kp.pk
            (((cTaxi i : ZMod sys.kp.N) + (r₁ i : ZMod sys.kp.N)) +
              -(cRider i : ZMod sys.kp.N)) := by
            rw [mul_inv_cancel, one_mul, ← forge_add]
      _ = forge sys.kp.pk
            ((cTaxi i : ZMod sys.kp.N) - (cRider i : ZMod sys.kp.N) +
              (r₁ i : ZMod sys.kp.N)) := by
            congr 1
            ring
  rw [hmul, decrypt_forge]

/-- Ride-matching correctness (`matchNeg`):
`D'(ĉ_{t_k}^-[i] * ĉ_u^+[i]) = c_u[i] - c_{t_k}[i] + r_2[i]`. -/
theorem matchNeg_eq {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (cRider cTaxi r₁ r₂ : Fin ω → ℕ)
    (r₀ r'₀ : (ZMod sys.kp.N)ˣ) (rEps rXi r'Eps r'Xi : Fin ω → (ZMod sys.kp.N)ˣ)
    (zRider zTaxi : Zone) (i : Fin ω) :
    matchNeg sys.pk (reqGen cRider (sys.riderKeyGen r₀ rEps rXi) zRider)
        (taxiUpdate cTaxi r₁ r₂ (sys.taxiKeyGen r'₀ r'Eps r'Xi) zTaxi) i =
      (cRider i : ZMod sys.kp.N) - (cTaxi i : ZMod sys.kp.N) + (r₂ i : ZMod sys.kp.N) := by
  unfold matchNeg
  rw [taxiUpdate_cMinus_eq, reqGen_cPlus_eq]
  have hmul :
      (sys.epsBlind i * forge sys.kp.pk (-(cTaxi i : ZMod sys.kp.N) + (r₂ i : ZMod sys.kp.N))) *
        ((sys.epsBlind i)⁻¹ * forge sys.kp.pk (cRider i : ZMod sys.kp.N)) =
      forge sys.kp.pk
        ((cRider i : ZMod sys.kp.N) - (cTaxi i : ZMod sys.kp.N) + (r₂ i : ZMod sys.kp.N)) := by
    calc
      (sys.epsBlind i * forge sys.kp.pk (-(cTaxi i : ZMod sys.kp.N) + (r₂ i : ZMod sys.kp.N))) *
          ((sys.epsBlind i)⁻¹ * forge sys.kp.pk (cRider i : ZMod sys.kp.N))
          = (sys.epsBlind i * (sys.epsBlind i)⁻¹) *
              (forge sys.kp.pk (-(cTaxi i : ZMod sys.kp.N) + (r₂ i : ZMod sys.kp.N)) *
                forge sys.kp.pk (cRider i : ZMod sys.kp.N)) := by
            exact mul_mul_mul_comm _ _ _ _
      _ = forge sys.kp.pk
            ((-(cTaxi i : ZMod sys.kp.N) + (r₂ i : ZMod sys.kp.N)) +
              (cRider i : ZMod sys.kp.N)) := by
            rw [mul_inv_cancel, one_mul, ← forge_add]
      _ = forge sys.kp.pk
            ((cRider i : ZMod sys.kp.N) - (cTaxi i : ZMod sys.kp.N) +
              (r₂ i : ZMod sys.kp.N)) := by
            congr 1
            ring
  rw [hmul, decrypt_forge]

/-! ### Section 4.2: Key-Recovery Attack (`lem:skid`) -/

/-- **Lemma 4 (`lem:skid`, rider key identity)**: The secret keys of all riders are identical
regardless of the registration randomnesses chosen by the authority. -/
theorem lemma_skid_riders_identical {ω : ℕ} (sys : LpRideSystem ω)
    (r₀ r'₀ : (ZMod sys.kp.N)ˣ) (rEps rXi r'Eps r'Xi : Fin ω → (ZMod sys.kp.N)ˣ) :
    sys.riderKeyGen r₀ rEps rXi = sys.riderKeyGen r'₀ r'Eps r'Xi := by
  refine RiderSecretKey.ext ?_ (funext fun i => ?_) (funext fun i => ?_)
  · exact lemma_det sys.kp (-1) r₀ r'₀
  · simp only [LpRideSystem.riderKeyGen, lemma_det sys.kp (-1) (rEps i) (r'Eps i)]
  · simp only [LpRideSystem.riderKeyGen, lemma_det sys.kp (-1) (rXi i) (r'Xi i)]

/-- **Lemma 4 (`lem:skid`, taxi key identity)**: The secret keys of all taxis are identical
regardless of the registration randomnesses chosen by the authority. -/
theorem lemma_skid_taxis_identical {ω : ℕ} (sys : LpRideSystem ω)
    (r₀ r'₀ : (ZMod sys.kp.N)ˣ) (rEps rXi r'Eps r'Xi : Fin ω → (ZMod sys.kp.N)ˣ) :
    sys.taxiKeyGen r₀ rEps rXi = sys.taxiKeyGen r'₀ r'Eps r'Xi := by
  refine TaxiSecretKey.ext ?_ (funext fun i => ?_) (funext fun i => ?_)
  · exact lemma_det sys.kp 1 r₀ r'₀
  · simp only [LpRideSystem.taxiKeyGen, lemma_det sys.kp 1 (rEps i) (r'Eps i)]
  · simp only [LpRideSystem.taxiKeyGen, lemma_det sys.kp 1 (rXi i) (r'Xi i)]

/-- Computable recovery of `g ^ ε_i` from `PK` and any rider secret key (`lem:skid`). -/
def recoverEpsBlindFromRider {ω : ℕ} (pk : LpRidePublicKey ω)
    (skU : RiderSecretKey ω pk.mpk.N) (i : Fin ω) : (ZMod (pk.mpk.N ^ 2))ˣ :=
  (skU.blindedEps i * (forge pk.mpk (-1))⁻¹)⁻¹

/-- Computable recovery of `g ^ ξ_i` from `PK` and any rider secret key (`lem:skid`). -/
def recoverXiBlindFromRider {ω : ℕ} (pk : LpRidePublicKey ω)
    (skU : RiderSecretKey ω pk.mpk.N) (i : Fin ω) : (ZMod (pk.mpk.N ^ 2))ˣ :=
  (skU.blindedXi i * (forge pk.mpk (-1))⁻¹)⁻¹

/-- Computable reconstruction of the taxi secret key from `PK` and any rider secret key
(`lem:skid`). -/
def recoverTaxiKeyFromRider {ω : ℕ} (pk : LpRidePublicKey ω)
    (skU : RiderSecretKey ω pk.mpk.N) : TaxiSecretKey ω pk.mpk.N where
  encOne := forge pk.mpk 1
  blindedEps i := recoverEpsBlindFromRider pk skU i * forge pk.mpk 1
  blindedXi i := recoverXiBlindFromRider pk skU i * forge pk.mpk 1

/-- Computable recovery of `g ^ ε_i` from `PK` and any taxi secret key (`lem:skid`). -/
def recoverEpsBlindFromTaxi {ω : ℕ} (pk : LpRidePublicKey ω)
    (skT : TaxiSecretKey ω pk.mpk.N) (i : Fin ω) : (ZMod (pk.mpk.N ^ 2))ˣ :=
  skT.blindedEps i * (forge pk.mpk 1)⁻¹

/-- Computable recovery of `g ^ ξ_i` from `PK` and any taxi secret key (`lem:skid`). -/
def recoverXiBlindFromTaxi {ω : ℕ} (pk : LpRidePublicKey ω)
    (skT : TaxiSecretKey ω pk.mpk.N) (i : Fin ω) : (ZMod (pk.mpk.N ^ 2))ˣ :=
  skT.blindedXi i * (forge pk.mpk 1)⁻¹

/-- Computable reconstruction of the rider secret key from `PK` and any taxi secret key
(`lem:skid`). -/
def recoverRiderKeyFromTaxi {ω : ℕ} (pk : LpRidePublicKey ω)
    (skT : TaxiSecretKey ω pk.mpk.N) : RiderSecretKey ω pk.mpk.N where
  encNegOne := forge pk.mpk (-1)
  blindedEps i := (recoverEpsBlindFromTaxi pk skT i)⁻¹ * forge pk.mpk (-1)
  blindedXi i := (recoverXiBlindFromTaxi pk skT i)⁻¹ * forge pk.mpk (-1)

/-- **Lemma 4 (`lem:skid`, rider blinding recovery)**: Any registered rider recovers every
blinding factor `g ^ ε_i` and `g ^ ξ_i`. -/
theorem lemma_skid_recover_blinds_from_rider {ω : ℕ} (sys : LpRideSystem ω)
    (r₀ : (ZMod sys.kp.N)ˣ) (rEps rXi : Fin ω → (ZMod sys.kp.N)ˣ) (i : Fin ω) :
    recoverEpsBlindFromRider sys.pk (sys.riderKeyGen r₀ rEps rXi) i = sys.epsBlind i ∧
      recoverXiBlindFromRider sys.pk (sys.riderKeyGen r₀ rEps rXi) i = sys.xiBlind i := by
  constructor
  · unfold recoverEpsBlindFromRider LpRideSystem.riderKeyGen
    dsimp only
    rw [cor_encm, mul_inv_cancel_right, inv_inv]
  · unfold recoverXiBlindFromRider LpRideSystem.riderKeyGen
    dsimp only
    rw [cor_encm, mul_inv_cancel_right, inv_inv]

/-- **Lemma 4 (`lem:skid`, rider-to-taxi key recovery)**: Knowing any one rider secret key
and `PK` suffices to compute the secret key of every taxi. -/
theorem lemma_skid_recover_taxi_from_rider {ω : ℕ} (sys : LpRideSystem ω)
    (r₀ r'₀ : (ZMod sys.kp.N)ˣ) (rEps rXi r'Eps r'Xi : Fin ω → (ZMod sys.kp.N)ˣ) :
    recoverTaxiKeyFromRider sys.pk (sys.riderKeyGen r₀ rEps rXi) =
      sys.taxiKeyGen r'₀ r'Eps r'Xi := by
  ext i : 2
  · simp only [recoverTaxiKeyFromRider, LpRideSystem.taxiKeyGen, cor_encm]
  · simp only [recoverTaxiKeyFromRider, LpRideSystem.taxiKeyGen,
      (lemma_skid_recover_blinds_from_rider sys r₀ rEps rXi i).1, cor_encm]
  · simp only [recoverTaxiKeyFromRider, LpRideSystem.taxiKeyGen,
      (lemma_skid_recover_blinds_from_rider sys r₀ rEps rXi i).2, cor_encm]

/-- **Lemma 4 (`lem:skid`, taxi blinding recovery)**: Any registered taxi recovers every
blinding factor `g ^ ε_i` and `g ^ ξ_i`. -/
theorem lemma_skid_recover_blinds_from_taxi {ω : ℕ} (sys : LpRideSystem ω)
    (r₀ : (ZMod sys.kp.N)ˣ) (rEps rXi : Fin ω → (ZMod sys.kp.N)ˣ) (i : Fin ω) :
    recoverEpsBlindFromTaxi sys.pk (sys.taxiKeyGen r₀ rEps rXi) i = sys.epsBlind i ∧
      recoverXiBlindFromTaxi sys.pk (sys.taxiKeyGen r₀ rEps rXi) i = sys.xiBlind i := by
  constructor
  · unfold recoverEpsBlindFromTaxi LpRideSystem.taxiKeyGen
    dsimp only
    rw [cor_encm, mul_inv_cancel_right]
  · unfold recoverXiBlindFromTaxi LpRideSystem.taxiKeyGen
    dsimp only
    rw [cor_encm, mul_inv_cancel_right]

/-- **Lemma 4 (`lem:skid`, taxi-to-rider key recovery)**: Knowing any one taxi secret key
and `PK` suffices to compute the secret key of every rider. -/
theorem lemma_skid_recover_rider_from_taxi {ω : ℕ} (sys : LpRideSystem ω)
    (r₀ r'₀ : (ZMod sys.kp.N)ˣ) (rEps rXi r'Eps r'Xi : Fin ω → (ZMod sys.kp.N)ˣ) :
    recoverRiderKeyFromTaxi sys.pk (sys.taxiKeyGen r₀ rEps rXi) =
      sys.riderKeyGen r'₀ r'Eps r'Xi := by
  ext i : 2
  · simp only [recoverRiderKeyFromTaxi, LpRideSystem.riderKeyGen, cor_encm]
  · simp only [recoverRiderKeyFromTaxi, LpRideSystem.riderKeyGen,
      (lemma_skid_recover_blinds_from_taxi sys r₀ rEps rXi i).1, cor_encm]
  · simp only [recoverRiderKeyFromTaxi, LpRideSystem.riderKeyGen,
      (lemma_skid_recover_blinds_from_taxi sys r₀ rEps rXi i).2, cor_encm]

/-! ### Section 4.2: Rider Location-Recovery Attack (`lem:locr`) -/

/-- Rider location recovery from `ĉ_u^+` by another rider (`lem:locr`). -/
def recoverRiderLocFromRider {ω : ℕ} {Zone : Type*} (pk : LpRidePublicKey ω)
    (skAttacker : RiderSecretKey ω pk.mpk.N) (req : RideRequest ω pk.mpk.N Zone) (i : Fin ω) :
    ZMod pk.mpk.N :=
  decrypt pk.mpk
    ((recoverEpsBlindFromRider pk skAttacker i * req.cPlus i : (ZMod (pk.mpk.N ^ 2))ˣ) :
      ZMod (pk.mpk.N ^ 2))

/-- Rider location recovery from `ĉ_u^-` by another rider (`lem:locr`). -/
def recoverRiderLocFromRiderViaMinus {ω : ℕ} {Zone : Type*} (pk : LpRidePublicKey ω)
    (skAttacker : RiderSecretKey ω pk.mpk.N) (req : RideRequest ω pk.mpk.N Zone) (i : Fin ω) :
    ZMod pk.mpk.N :=
  -decrypt pk.mpk
    ((recoverXiBlindFromRider pk skAttacker i * req.cMinus i : (ZMod (pk.mpk.N ^ 2))ˣ) :
      ZMod (pk.mpk.N ^ 2))

/-- Rider location recovery from `ĉ_u^+` by any taxi (`lem:locr`). -/
def recoverRiderLocFromTaxi {ω : ℕ} {Zone : Type*} (pk : LpRidePublicKey ω)
    (skAttacker : TaxiSecretKey ω pk.mpk.N) (req : RideRequest ω pk.mpk.N Zone) (i : Fin ω) :
    ZMod pk.mpk.N :=
  decrypt pk.mpk
    ((recoverEpsBlindFromTaxi pk skAttacker i * req.cPlus i : (ZMod (pk.mpk.N ^ 2))ˣ) :
      ZMod (pk.mpk.N ^ 2))

/-- Rider location recovery from `ĉ_u^-` by any taxi (`lem:locr`). -/
def recoverRiderLocFromTaxiViaMinus {ω : ℕ} {Zone : Type*} (pk : LpRidePublicKey ω)
    (skAttacker : TaxiSecretKey ω pk.mpk.N) (req : RideRequest ω pk.mpk.N Zone) (i : Fin ω) :
    ZMod pk.mpk.N :=
  -decrypt pk.mpk
    ((recoverXiBlindFromTaxi pk skAttacker i * req.cMinus i : (ZMod (pk.mpk.N ^ 2))ˣ) :
      ZMod (pk.mpk.N ^ 2))

/-- **Lemma 5 (`lem:locr`, rider attacker)**: Any registered rider recovers the location
coordinates of any other rider (via both `ĉ_u^+` and `ĉ_u^-`). -/
theorem lemma_locr_from_rider {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (cTarget : Fin ω → ℕ) (zTarget : Zone)
    (rAtt rTgt : (ZMod sys.kp.N)ˣ)
    (rAttEps rAttXi rTgtEps rTgtXi : Fin ω → (ZMod sys.kp.N)ˣ) (i : Fin ω) :
    recoverRiderLocFromRider sys.pk (sys.riderKeyGen rAtt rAttEps rAttXi)
        (reqGen cTarget (sys.riderKeyGen rTgt rTgtEps rTgtXi) zTarget) i =
      (cTarget i : ZMod sys.kp.N) ∧
    recoverRiderLocFromRiderViaMinus sys.pk (sys.riderKeyGen rAtt rAttEps rAttXi)
        (reqGen cTarget (sys.riderKeyGen rTgt rTgtEps rTgtXi) zTarget) i =
      (cTarget i : ZMod sys.kp.N) := by
  constructor
  · unfold recoverRiderLocFromRider
    rw [(lemma_skid_recover_blinds_from_rider sys rAtt rAttEps rAttXi i).1,
      reqGen_cPlus_eq, ← mul_assoc, mul_inv_cancel, one_mul, decrypt_forge]
  · unfold recoverRiderLocFromRiderViaMinus
    rw [(lemma_skid_recover_blinds_from_rider sys rAtt rAttEps rAttXi i).2,
      reqGen_cMinus_eq, ← mul_assoc, mul_inv_cancel, one_mul, decrypt_forge, neg_neg]

/-- **Lemma 5 (`lem:locr`, exact integer coordinates from rider)**: Whenever `c_u[i] < N`
(e.g. `c_u[i] < 2^ℓ ≤ N`), any rider recovers the exact integer coordinate `c_u[i]`. -/
theorem lemma_locr_from_rider_nat {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (cTarget : Fin ω → ℕ) (zTarget : Zone)
    (rAtt rTgt : (ZMod sys.kp.N)ˣ)
    (rAttEps rAttXi rTgtEps rTgtXi : Fin ω → (ZMod sys.kp.N)ˣ)
    (i : Fin ω) (hc : cTarget i < sys.kp.N) :
    (recoverRiderLocFromRider sys.pk (sys.riderKeyGen rAtt rAttEps rAttXi)
        (reqGen cTarget (sys.riderKeyGen rTgt rTgtEps rTgtXi) zTarget) i).val = cTarget i := by
  have : NeZero sys.kp.N := sys.kp.neZero_N
  rw [(lemma_locr_from_rider sys cTarget zTarget rAtt rTgt rAttEps rAttXi rTgtEps rTgtXi i).1,
    ZMod.val_natCast_of_lt hc]

/-- **Lemma 5 (`lem:locr`, taxi attacker)**: Any registered taxi recovers the location
coordinates of any rider (via both `ĉ_u^+` and `ĉ_u^-`). -/
theorem lemma_locr_from_taxi {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (cTarget : Fin ω → ℕ) (zTarget : Zone)
    (rAtt rTgt : (ZMod sys.kp.N)ˣ)
    (rAttEps rAttXi rTgtEps rTgtXi : Fin ω → (ZMod sys.kp.N)ˣ) (i : Fin ω) :
    recoverRiderLocFromTaxi sys.pk (sys.taxiKeyGen rAtt rAttEps rAttXi)
        (reqGen cTarget (sys.riderKeyGen rTgt rTgtEps rTgtXi) zTarget) i =
      (cTarget i : ZMod sys.kp.N) ∧
    recoverRiderLocFromTaxiViaMinus sys.pk (sys.taxiKeyGen rAtt rAttEps rAttXi)
        (reqGen cTarget (sys.riderKeyGen rTgt rTgtEps rTgtXi) zTarget) i =
      (cTarget i : ZMod sys.kp.N) := by
  constructor
  · unfold recoverRiderLocFromTaxi
    rw [(lemma_skid_recover_blinds_from_taxi sys rAtt rAttEps rAttXi i).1,
      reqGen_cPlus_eq, ← mul_assoc, mul_inv_cancel, one_mul, decrypt_forge]
  · unfold recoverRiderLocFromTaxiViaMinus
    rw [(lemma_skid_recover_blinds_from_taxi sys rAtt rAttEps rAttXi i).2,
      reqGen_cMinus_eq, ← mul_assoc, mul_inv_cancel, one_mul, decrypt_forge, neg_neg]

/-- **Lemma 5 (`lem:locr`, exact integer coordinates from taxi)**: Whenever `c_u[i] < N`,
any taxi recovers the exact integer coordinate `c_u[i]`. -/
theorem lemma_locr_from_taxi_nat {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (cTarget : Fin ω → ℕ) (zTarget : Zone)
    (rAtt rTgt : (ZMod sys.kp.N)ˣ)
    (rAttEps rAttXi rTgtEps rTgtXi : Fin ω → (ZMod sys.kp.N)ˣ)
    (i : Fin ω) (hc : cTarget i < sys.kp.N) :
    (recoverRiderLocFromTaxi sys.pk (sys.taxiKeyGen rAtt rAttEps rAttXi)
        (reqGen cTarget (sys.riderKeyGen rTgt rTgtEps rTgtXi) zTarget) i).val = cTarget i := by
  have : NeZero sys.kp.N := sys.kp.neZero_N
  rw [(lemma_locr_from_taxi sys cTarget zTarget rAtt rTgt rAttEps rAttXi rTgtEps rTgtXi i).1,
    ZMod.val_natCast_of_lt hc]

/-! ### Remark 1 (`rem:n`): Generalized Per-Coordinate Moduli and Bases Variant -/

/-- Generalized lpRide system where each coordinate `i : Fin ω` uses its own modified Paillier
modulus/base pair `kp i` and blinding base `g i` (Remark 1, `rem:n`). -/
@[ext]
structure GenLpRideSystem (ω : ℕ) where
  /-- Per-coordinate modified Paillier key pairs. -/
  kp : Fin ω → ModifiedPaillierKeyPair
  /-- Per-coordinate blinding bases `g_i ∈ (ZMod (N_i ^ 2))ˣ`. -/
  g : (i : Fin ω) → (ZMod ((kp i).N ^ 2))ˣ
  /-- Per-coordinate secret blinding exponents `ε_i ∈ ZMod N_i`. -/
  eps : (i : Fin ω) → ZMod (kp i).N
  /-- Per-coordinate secret blinding exponents `ξ_i ∈ ZMod N_i`. -/
  xi : (i : Fin ω) → ZMod (kp i).N

/-- Per-coordinate public keys for the generalized lpRide variant (Remark 1, `rem:n`). -/
abbrev GenLpRideSystem.pk {ω : ℕ} (sys : GenLpRideSystem ω) (i : Fin ω) :
    ModifiedPaillierPublicKey :=
  (sys.kp i).pk

/-- Rider secret key in the generalized per-coordinate lpRide variant (Remark 1, `rem:n`). -/
@[ext]
structure GenRiderSecretKey {ω : ℕ} (N : Fin ω → ℕ) where
  /-- Per-coordinate `E'_i(-1)`. -/
  encNegOne : (i : Fin ω) → (ZMod (N i ^ 2))ˣ
  /-- Per-coordinate `g_i^(-ε_i) * E'_i(-1)`. -/
  blindedEps : (i : Fin ω) → (ZMod (N i ^ 2))ˣ
  /-- Per-coordinate `g_i^(-ξ_i) * E'_i(-1)`. -/
  blindedXi : (i : Fin ω) → (ZMod (N i ^ 2))ˣ

/-- Taxi secret key in the generalized per-coordinate lpRide variant (Remark 1, `rem:n`). -/
@[ext]
structure GenTaxiSecretKey {ω : ℕ} (N : Fin ω → ℕ) where
  /-- Per-coordinate `E'_i(1)`. -/
  encOne : (i : Fin ω) → (ZMod (N i ^ 2))ˣ
  /-- Per-coordinate `g_i^(ε_i) * E'_i(1)`. -/
  blindedEps : (i : Fin ω) → (ZMod (N i ^ 2))ˣ
  /-- Per-coordinate `g_i^(ξ_i) * E'_i(1)`. -/
  blindedXi : (i : Fin ω) → (ZMod (N i ^ 2))ˣ

/-- Ride request in the generalized per-coordinate lpRide variant (Remark 1, `rem:n`). -/
@[ext]
structure GenRideRequest {ω : ℕ} (N : Fin ω → ℕ) (Zone : Type*) where
  /-- Positive blinded ciphertext vector `ĉ_u^+`. -/
  cPlus : (i : Fin ω) → (ZMod (N i ^ 2))ˣ
  /-- Negative blinded ciphertext vector `ĉ_u^-`. -/
  cMinus : (i : Fin ω) → (ZMod (N i ^ 2))ˣ
  /-- Zone identifier `z_u`. -/
  zone : Zone

/-- Rider key generation for the generalized per-coordinate lpRide variant. -/
def GenLpRideSystem.riderKeyGen {ω : ℕ} (sys : GenLpRideSystem ω)
    (r₀ rEps rXi : (i : Fin ω) → (ZMod (sys.kp i).N)ˣ) :
    GenRiderSecretKey (fun i => (sys.kp i).N) where
  encNegOne i := (sys.kp i).encrypt (-1) (r₀ i)
  blindedEps i := (sys.g i ^ (sys.eps i).val)⁻¹ * (sys.kp i).encrypt (-1) (rEps i)
  blindedXi i := (sys.g i ^ (sys.xi i).val)⁻¹ * (sys.kp i).encrypt (-1) (rXi i)

/-- Taxi key generation for the generalized per-coordinate lpRide variant. -/
def GenLpRideSystem.taxiKeyGen {ω : ℕ} (sys : GenLpRideSystem ω)
    (r₀ rEps rXi : (i : Fin ω) → (ZMod (sys.kp i).N)ˣ) :
    GenTaxiSecretKey (fun i => (sys.kp i).N) where
  encOne i := (sys.kp i).encrypt 1 (r₀ i)
  blindedEps i := sys.g i ^ (sys.eps i).val * (sys.kp i).encrypt 1 (rEps i)
  blindedXi i := sys.g i ^ (sys.xi i).val * (sys.kp i).encrypt 1 (rXi i)

/-- Ride request generation for the generalized per-coordinate lpRide variant. -/
def genReqGen {ω : ℕ} {N : Fin ω → ℕ} {Zone : Type*} (c : Fin ω → ℕ)
    (sk : GenRiderSecretKey N) (zone : Zone) : GenRideRequest N Zone where
  cPlus i := sk.blindedEps i * sk.encNegOne i ^ (-(c i : ℤ) - 1)
  cMinus i := sk.blindedXi i * sk.encNegOne i ^ ((c i : ℤ) - 1)
  zone := zone

/-- Computable taxi-key recovery from a rider key in the generalized variant (Remark 1). -/
def genRecoverTaxiKeyFromRider {ω : ℕ} (pk : Fin ω → ModifiedPaillierPublicKey)
    (skU : GenRiderSecretKey (fun i => (pk i).N)) :
    GenTaxiSecretKey (fun i => (pk i).N) where
  encOne i := forge (pk i) 1
  blindedEps i := (skU.blindedEps i * (forge (pk i) (-1))⁻¹)⁻¹ * forge (pk i) 1
  blindedXi i := (skU.blindedXi i * (forge (pk i) (-1))⁻¹)⁻¹ * forge (pk i) 1

/-- Computable rider-key recovery from a taxi key in the generalized variant (Remark 1). -/
def genRecoverRiderKeyFromTaxi {ω : ℕ} (pk : Fin ω → ModifiedPaillierPublicKey)
    (skT : GenTaxiSecretKey (fun i => (pk i).N)) :
    GenRiderSecretKey (fun i => (pk i).N) where
  encNegOne i := forge (pk i) (-1)
  blindedEps i := (skT.blindedEps i * (forge (pk i) 1)⁻¹)⁻¹ * forge (pk i) (-1)
  blindedXi i := (skT.blindedXi i * (forge (pk i) 1)⁻¹)⁻¹ * forge (pk i) (-1)

/-- Computable location recovery from a rider key in the generalized variant (Remark 1). -/
def genRecoverLocFromRider {ω : ℕ} {Zone : Type*} (pk : Fin ω → ModifiedPaillierPublicKey)
    (skU : GenRiderSecretKey (fun i => (pk i).N))
    (req : GenRideRequest (fun i => (pk i).N) Zone) (i : Fin ω) : ZMod (pk i).N :=
  decrypt (pk i)
    (((skU.blindedEps i * (forge (pk i) (-1))⁻¹)⁻¹ * req.cPlus i : (ZMod ((pk i).N ^ 2))ˣ) :
      ZMod ((pk i).N ^ 2))

/-- Computable location recovery from a taxi key in the generalized variant (Remark 1). -/
def genRecoverLocFromTaxi {ω : ℕ} {Zone : Type*} (pk : Fin ω → ModifiedPaillierPublicKey)
    (skT : GenTaxiSecretKey (fun i => (pk i).N))
    (req : GenRideRequest (fun i => (pk i).N) Zone) (i : Fin ω) : ZMod (pk i).N :=
  decrypt (pk i)
    (((skT.blindedEps i * (forge (pk i) 1)⁻¹) * req.cPlus i : (ZMod ((pk i).N ^ 2))ˣ) :
      ZMod ((pk i).N ^ 2))

/-- **Remark 1 (`rem:n`, rider key identity)**: In the generalized per-coordinate variant, all
rider secret keys are identical. -/
theorem remark_n_riders_identical {ω : ℕ} (sys : GenLpRideSystem ω)
    (r₀ rEps rXi r'₀ r'Eps r'Xi : (i : Fin ω) → (ZMod (sys.kp i).N)ˣ) :
    sys.riderKeyGen r₀ rEps rXi = sys.riderKeyGen r'₀ r'Eps r'Xi := by
  ext i : 2
  · exact lemma_det (sys.kp i) (-1) (r₀ i) (r'₀ i)
  · simp only [GenLpRideSystem.riderKeyGen, lemma_det (sys.kp i) (-1) (rEps i) (r'Eps i)]
  · simp only [GenLpRideSystem.riderKeyGen, lemma_det (sys.kp i) (-1) (rXi i) (r'Xi i)]

/-- **Remark 1 (`rem:n`, taxi key identity)**: In the generalized per-coordinate variant, all
taxi secret keys are identical. -/
theorem remark_n_taxis_identical {ω : ℕ} (sys : GenLpRideSystem ω)
    (r₀ rEps rXi r'₀ r'Eps r'Xi : (i : Fin ω) → (ZMod (sys.kp i).N)ˣ) :
    sys.taxiKeyGen r₀ rEps rXi = sys.taxiKeyGen r'₀ r'Eps r'Xi := by
  ext i : 2
  · exact lemma_det (sys.kp i) 1 (r₀ i) (r'₀ i)
  · simp only [GenLpRideSystem.taxiKeyGen, lemma_det (sys.kp i) 1 (rEps i) (r'Eps i)]
  · simp only [GenLpRideSystem.taxiKeyGen, lemma_det (sys.kp i) 1 (rXi i) (r'Xi i)]

/-- **Remark 1 (`rem:n`, rider-to-taxi key recovery)**: The key-recovery attack applies verbatim
to the generalized per-coordinate variant. -/
theorem remark_n_recover_taxi_from_rider {ω : ℕ} (sys : GenLpRideSystem ω)
    (r₀ rEps rXi r'₀ r'Eps r'Xi : (i : Fin ω) → (ZMod (sys.kp i).N)ˣ) :
    genRecoverTaxiKeyFromRider sys.pk (sys.riderKeyGen r₀ rEps rXi) =
      sys.taxiKeyGen r'₀ r'Eps r'Xi := by
  ext i : 2
  · simp only [genRecoverTaxiKeyFromRider, GenLpRideSystem.taxiKeyGen, GenLpRideSystem.pk,
      cor_encm]
  · simp only [genRecoverTaxiKeyFromRider, GenLpRideSystem.riderKeyGen,
      GenLpRideSystem.taxiKeyGen, GenLpRideSystem.pk, cor_encm, mul_inv_cancel_right, inv_inv]
  · simp only [genRecoverTaxiKeyFromRider, GenLpRideSystem.riderKeyGen,
      GenLpRideSystem.taxiKeyGen, GenLpRideSystem.pk, cor_encm, mul_inv_cancel_right, inv_inv]

/-- **Remark 1 (`rem:n`, taxi-to-rider key recovery)**: A taxi recovers every rider key in the
generalized per-coordinate variant. -/
theorem remark_n_recover_rider_from_taxi {ω : ℕ} (sys : GenLpRideSystem ω)
    (r₀ rEps rXi r'₀ r'Eps r'Xi : (i : Fin ω) → (ZMod (sys.kp i).N)ˣ) :
    genRecoverRiderKeyFromTaxi sys.pk (sys.taxiKeyGen r₀ rEps rXi) =
      sys.riderKeyGen r'₀ r'Eps r'Xi := by
  ext i : 2
  · simp only [genRecoverRiderKeyFromTaxi, GenLpRideSystem.riderKeyGen, GenLpRideSystem.pk,
      cor_encm]
  · simp only [genRecoverRiderKeyFromTaxi, GenLpRideSystem.taxiKeyGen,
      GenLpRideSystem.riderKeyGen, GenLpRideSystem.pk, cor_encm, mul_inv_cancel_right]
  · simp only [genRecoverRiderKeyFromTaxi, GenLpRideSystem.taxiKeyGen,
      GenLpRideSystem.riderKeyGen, GenLpRideSystem.pk, cor_encm, mul_inv_cancel_right]

/-- **Remark 1 (`rem:n`, rider location recovery from rider)**: Any rider recovers any target
rider's coordinates in the generalized per-coordinate variant. -/
theorem remark_n_recover_loc_from_rider {ω : ℕ} {Zone : Type*} (sys : GenLpRideSystem ω)
    (cTarget : Fin ω → ℕ) (zTarget : Zone)
    (rAtt₀ rAttEps rAttXi rTgt₀ rTgtEps rTgtXi : (i : Fin ω) → (ZMod (sys.kp i).N)ˣ)
    (i : Fin ω) :
    genRecoverLocFromRider sys.pk (sys.riderKeyGen rAtt₀ rAttEps rAttXi)
        (genReqGen cTarget (sys.riderKeyGen rTgt₀ rTgtEps rTgtXi) zTarget) i =
      (cTarget i : ZMod (sys.kp i).N) := by
  unfold genRecoverLocFromRider genReqGen GenLpRideSystem.riderKeyGen GenLpRideSystem.pk
  dsimp only
  rw [cor_encm, cor_encm, cor_encm, mul_inv_cancel_right, inv_inv, mul_assoc, ← forge_mul_int,
    ← forge_add, ← mul_assoc, mul_inv_cancel, one_mul, decrypt_forge]
  push_cast
  ring

/-- **Remark 1 (`rem:n`, rider location recovery from taxi)**: Any taxi recovers any target
rider's coordinates in the generalized per-coordinate variant. -/
theorem remark_n_recover_loc_from_taxi {ω : ℕ} {Zone : Type*} (sys : GenLpRideSystem ω)
    (cTarget : Fin ω → ℕ) (zTarget : Zone)
    (rAtt₀ rAttEps rAttXi rTgt₀ rTgtEps rTgtXi : (i : Fin ω) → (ZMod (sys.kp i).N)ˣ)
    (i : Fin ω) :
    genRecoverLocFromTaxi sys.pk (sys.taxiKeyGen rAtt₀ rAttEps rAttXi)
        (genReqGen cTarget (sys.riderKeyGen rTgt₀ rTgtEps rTgtXi) zTarget) i =
      (cTarget i : ZMod (sys.kp i).N) := by
  unfold genRecoverLocFromTaxi genReqGen GenLpRideSystem.taxiKeyGen GenLpRideSystem.riderKeyGen
    GenLpRideSystem.pk
  dsimp only
  rw [cor_encm, cor_encm, cor_encm, mul_inv_cancel_right, mul_assoc, ← forge_mul_int,
    ← forge_add, ← mul_assoc, mul_inv_cancel, one_mul, decrypt_forge]
  push_cast
  ring

/-! ### Remark 2: Disguised RSP vs. Non-Colluding RSP -/

/-- **Remark 2 (disguised RSP as rider)**: If the RSP registers as a rider (obtaining a single
rider secret key), it learns all rider keys, all taxi keys, and all riders' locations. -/
theorem remark_rsp_disguised_as_rider {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (cTarget : Fin ω → ℕ) (zTarget : Zone)
    (rRsp rR rT : (ZMod sys.kp.N)ˣ)
    (rRspEps rRspXi rREps rRXi rTEps rTXi : Fin ω → (ZMod sys.kp.N)ˣ) :
    let skRsp := sys.riderKeyGen rRsp rRspEps rRspXi
    skRsp = sys.riderKeyGen rR rREps rRXi ∧
      recoverTaxiKeyFromRider sys.pk skRsp = sys.taxiKeyGen rT rTEps rTXi ∧
      ∀ i, recoverRiderLocFromRider sys.pk skRsp
          (reqGen cTarget (sys.riderKeyGen rR rREps rRXi) zTarget) i =
        (cTarget i : ZMod sys.kp.N) := by
  refine ⟨lemma_skid_riders_identical sys rRsp rR rRspEps rRspXi rREps rRXi,
    lemma_skid_recover_taxi_from_rider sys rRsp rT rRspEps rRspXi rTEps rTXi,
    fun i => (lemma_locr_from_rider sys cTarget zTarget rRsp rR rRspEps rRspXi rREps rRXi i).1⟩

/-- **Remark 2 (disguised RSP as taxi)**: If the RSP registers as a taxi (obtaining a single
taxi secret key), it learns all taxi keys, all rider keys, and all riders' locations. -/
theorem remark_rsp_disguised_as_taxi {ω : ℕ} {Zone : Type*} (sys : LpRideSystem ω)
    (cTarget : Fin ω → ℕ) (zTarget : Zone)
    (rRsp rR rT : (ZMod sys.kp.N)ˣ)
    (rRspEps rRspXi rREps rRXi rTEps rTXi : Fin ω → (ZMod sys.kp.N)ˣ) :
    let skRsp := sys.taxiKeyGen rRsp rRspEps rRspXi
    skRsp = sys.taxiKeyGen rT rTEps rTXi ∧
      recoverRiderKeyFromTaxi sys.pk skRsp = sys.riderKeyGen rR rREps rRXi ∧
      ∀ i, recoverRiderLocFromTaxi sys.pk skRsp
          (reqGen cTarget (sys.riderKeyGen rR rREps rRXi) zTarget) i =
        (cTarget i : ZMod sys.kp.N) := by
  refine ⟨lemma_skid_taxis_identical sys rRsp rT rRspEps rRspXi rTEps rTXi,
    lemma_skid_recover_rider_from_taxi sys rRsp rR rRspEps rRspXi rREps rRXi,
    fun i => (lemma_locr_from_taxi sys cTarget zTarget rRsp rR rRspEps rRspXi rREps rRXi i).1⟩

/-- Whenever `gcd(L(g ^ λ mod N^2), N) = 1`, the modified Paillier encryption base
`g_p ^ λ = forgeBase pk` lies in the cyclic subgroup generated by `g`. -/
theorem forgeBase_mem_zpowers_of_coprime (kp : ModifiedPaillierKeyPair)
    (g : (ZMod (kp.N ^ 2))ˣ)
    (hg : Nat.Coprime
      (paillierL kp.N ((g ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2))) kp.N) :
    ∃ s : ℕ, g ^ s = forgeBase kp.pk := by
  have : NeZero kp.N := kp.neZero_N
  set k := paillierL kp.N ((g ^ kp.lambda : (ZMod (kp.N ^ 2))ˣ) : ZMod (kp.N ^ 2))
  have hgpow : g ^ kp.lambda = Cslib.Crypto.Paillier.oneAddUnit kp.N ^ k :=
    unit_eq_oneAddUnit_pow_paillierL kp.one_lt_N (g ^ kp.lambda) (kp.castHom_unit_pow_lambda g)
  have hu : IsUnit (k : ZMod kp.N) := (ZMod.isUnit_iff_coprime k kp.N).mpr hg
  set kInv := (k : ZMod kp.N)⁻¹.val
  have hmulMod : (k * kInv) % kp.N = 1 := by
    have hmul : (k : ZMod kp.N) * (k : ZMod kp.N)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    have hcast : ((k * kInv : ℕ) : ZMod kp.N) = (1 : ℕ) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hmul, Nat.cast_one]
    have h := (ZMod.natCast_eq_natCast_iff' (k * kInv) 1 kp.N).mp hcast
    rwa [Nat.mod_eq_of_lt kp.one_lt_N] at h
  refine ⟨kp.lambda * (kInv * kp.mu⁻¹.val), ?_⟩
  rw [pow_mul, hgpow, ← pow_mul, ← mul_assoc, pow_mul,
    Cslib.Crypto.Paillier.oneAddUnit_pow_mod, hmulMod, pow_one,
    forgeBase_eq_oneAddUnit_pow kp.pk]

/-- **Remark 2 (algebraic shift invariance for a non-colluding RSP)**: If `g` generates
`forgeBase pk` (which holds whenever `gcd(L(g^λ mod N^2), N) = 1`), then for any shift
`δ : Fin ω → ZMod N` of the rider's location, there exist shifted blinding elements
`bEps', bXi'` in the subgroup generated by `g` and shifted taxi randomizers `r₁', r₂'` yielding
the exact same ride-request and taxi-update ciphertexts observed by a non-colluding RSP. -/
theorem remark_rsp_noncolluding_shift_invariance {ω : ℕ} (sys : LpRideSystem ω)
    (hg : ∃ s : ℕ, sys.g ^ s = forgeBase sys.kp.pk)
    (cRider cTaxi r₁ r₂ δ : Fin ω → ZMod sys.kp.N) :
    ∃ (bEps' bXi' : Fin ω → (ZMod (sys.kp.N ^ 2))ˣ) (r₁' r₂' : Fin ω → ZMod sys.kp.N),
      (∀ i, ∃ e : ℤ, sys.g ^ e = bEps' i) ∧
      (∀ i, ∃ e : ℤ, sys.g ^ e = bXi' i) ∧
      (∀ i, (bEps' i)⁻¹ * forge sys.kp.pk (cRider i + δ i) =
        (sys.epsBlind i)⁻¹ * forge sys.kp.pk (cRider i)) ∧
      (∀ i, (bXi' i)⁻¹ * forge sys.kp.pk (-(cRider i + δ i)) =
        (sys.xiBlind i)⁻¹ * forge sys.kp.pk (-cRider i)) ∧
      (∀ i, bXi' i * forge sys.kp.pk (cTaxi i + r₁' i) =
        sys.xiBlind i * forge sys.kp.pk (cTaxi i + r₁ i)) ∧
      (∀ i, bEps' i * forge sys.kp.pk (-cTaxi i + r₂' i) =
        sys.epsBlind i * forge sys.kp.pk (-cTaxi i + r₂ i)) := by
  obtain ⟨s, hs⟩ := hg
  refine ⟨fun i => sys.epsBlind i * forge sys.kp.pk (δ i),
    fun i => sys.xiBlind i * forge sys.kp.pk (-δ i),
    fun i => r₁ i + δ i, fun i => r₂ i - δ i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨((sys.eps i).val : ℤ) + (s : ℤ) * ((δ i).val : ℤ), ?_⟩
    rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, hs,
      ← forge_eq_forgeBase_pow]
    rfl
  · intro i
    refine ⟨((sys.xi i).val : ℤ) + (s : ℤ) * ((-δ i).val : ℤ), ?_⟩
    rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, hs,
      ← forge_eq_forgeBase_pow]
    rfl
  · intro i
    rw [mul_inv, forge_add, mul_mul_mul_comm, inv_mul_cancel, mul_one]
  · intro i
    have hneg : -(cRider i + δ i) = -cRider i + (-δ i) := by ring
    rw [mul_inv, hneg, forge_add, mul_mul_mul_comm, inv_mul_cancel, mul_one]
  · intro i
    rw [mul_assoc, ← forge_add]
    congr 2
    ring
  · intro i
    rw [mul_assoc, ← forge_add]
    congr 2
    ring

end Papers.arxiv_2105_04351
