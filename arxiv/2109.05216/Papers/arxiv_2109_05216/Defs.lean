module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanru Chen, Jinguang Han, Jiguo Li, Liquan
   Chen, Song Li, "A Privacy-Preserving Logistics Information System with Traceability",
   arXiv:2109.05216, https://arxiv.org/abs/2109.05216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# PPLIST Definitions, Construction, and Core Algebraic Properties

This module formalizes the preliminaries, complexity assumptions, and eight-algorithm PPLIST
construction from Sections 2.1–2.3 and 3.2 of Chen, Han, Li, Chen, and Li,
*"A Privacy-Preserving Logistics Information System with Traceability"* (`arXiv:2109.05216`),
built on canonical `CslibFrontier` pairing-group, Diffie–Hellman, discrete-logarithm, and
Sigma-protocol carriers under standard Lean axioms.

Following `Cslib.Crypto.PairingGroupFamily`, cyclic prime-order groups `G₁ = P.G₀.Carrier d`,
`G₂ = P.G₁.Carrier d`, and `Gₜ = P.GT.Carrier d` of prime order `q = P.G₀.order d` are written
additively as `ZMod q`-modules: exponentiation `g ^ a` is `a • g`, multiplication `u · v` is
`u + v`, division `u / v` is `u - v`, and the identity element is `0`.

## Main definitions

* `Papers.arxiv_2109_05216.Negligible`: direct recall of `Cslib.Crypto.Negligible` (§2.1).
* `Papers.arxiv_2109_05216.CoCDHAssumption`: direct recall of
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH` (Definition 1, `main.tex:178-179`).
* `Papers.arxiv_2109_05216.DLAssumption`: direct recall of
  `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog` (Definition 2, `main.tex:180-181`).
* `Papers.arxiv_2109_05216.coCdhPMFGame`, `Papers.arxiv_2109_05216.dlPMFGame`: fixed-group
  PMF-level co-CDH and `G₂`-DL games in the paper's exact tuple order.
* `Papers.arxiv_2109_05216.Pseudonym`, `Papers.arxiv_2109_05216.KeyPair`: pseudonym and
  secret/public key-pair carriers.
* `Papers.arxiv_2109_05216.keyGen`, `Papers.arxiv_2109_05216.userPseudonym`,
  `Papers.arxiv_2109_05216.publicKeyAggregation`, `Papers.arxiv_2109_05216.singleStationSign`,
  `Papers.arxiv_2109_05216.signAggregation`, `Papers.arxiv_2109_05216.userOwnershipSigma`,
  `Papers.arxiv_2109_05216.verify`, `Papers.arxiv_2109_05216.trace`: the eight PPLIST
  algorithms (§2.3, §3.2, `main.tex:277-298`).

## Main results

* `Papers.arxiv_2109_05216.pair_eq_zero_iff`: non-degeneracy of the bilinear pairing on
  non-identity elements (§2.1, `main.tex:172`).
* `Papers.arxiv_2109_05216.coCdhPMFGame_eval_eq_coCdhExperiment` and
  `Papers.arxiv_2109_05216.dlPMFGame_eval_eq_dlExperiment`: exact equivalence with `CslibFrontier`
  fixed-group co-CDH and DL experiments.
* `Papers.arxiv_2109_05216.verify_honest_sign`: multi-signature verification correctness (§3.2).
* `Papers.arxiv_2109_05216.trace_honest`: traceability correctness recovering `Yᵤ = xᵤ • g₂`.
* `Papers.arxiv_2109_05216.userOwnershipSigma_complete`,
  `Papers.arxiv_2109_05216.userOwnershipSigma_specialSoundness`,
  `Papers.arxiv_2109_05216.userOwnershipSigma_specialHVZK`: completeness, 2-special soundness,
  and special honest-verifier zero-knowledge for `User-Ownership-Verify` (§3.2, `main.tex:290-296`).
* `Papers.arxiv_2109_05216.extract_cocdh_from_fork`: algebraic co-CDH extraction from two valid
  multi-signatures whose aggregation weights differ only at the challenge station (§4,
  `main.tex:343`).
-/

public section

namespace Papers.arxiv_2109_05216

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped ENNReal NNReal

/-! ### Preliminaries and Complexity Assumptions (§2.1–§2.2) -/

/-- Negligible function (§2.1, `main.tex:176`), recalling `Cslib.Crypto.Negligible`. -/
abbrev Negligible (ε : ℕ → ℝ≥0) : Prop :=
  Cslib.Crypto.Negligible ε

/-- Asymptotic co-Computational Diffie–Hellman assumption (Definition 1, `main.tex:178-179`) on a
pairing group family `P`, recalling `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH`. -/
abbrev CoCDHAssumption (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  P.G₀.CoCDH P.G₁ setup

/-- Asymptotic Discrete Logarithm assumption on `G₂` (Definition 2, `main.tex:180-181`), recalling
`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog` on the companion family `P.G₁.toFamily`. -/
abbrev DLAssumption (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  P.G₁.toFamily.DiscreteLog setup

/-- Canonical `Fintype` instance on `P.G₁.Carrier d` via the bijection `α ↦ α • g₂`. -/
@[instance_reducible]
noncomputable def fintypeG₁ (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Fintype (P.G₁.Carrier d) :=
  Fintype.ofBijective _ (P.G₁.toFamily.smul_generator_bijective d)

/-- Non-degeneracy of the bilinear pairing (§2.1, `main.tex:172`): `e(u, v) = 0` iff `u = 0` or
`v = 0`. In particular, `e(u, v) ≠ 0` whenever `u ≠ 0` and `v ≠ 0`. -/
theorem pair_eq_zero_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u : P.G₀.Carrier d) (v : P.G₁.Carrier d) :
    P.pair d u v = 0 ↔ u = 0 ∨ v = 0 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨a, rfl⟩ := P.G₀.smul_generator_surjective d u
  obtain ⟨b, hb⟩ := P.G₁.toFamily.smul_generator_surjective d v
  let b' : ZMod (P.G₀.order d) := b
  have hv : v = b' • P.G₁.generator d := hb.symm
  rw [hv, P.pair_smul_generator_smul_generator]
  have hgt : ∀ c : ZMod (P.G₀.order d), c • P.GT.generator d = 0 ↔ c = 0 := fun c => by
    constructor
    · intro hc
      exact P.GT.toFamily.smul_generator_injective d (by simpa using hc)
    · rintro rfl; simp
  have hg₀ : a • P.G₀.generator d = 0 ↔ a = 0 := by
    constructor
    · intro ha; exact P.G₀.smul_generator_injective d (by simpa using ha)
    · rintro rfl; simp
  have hg₁ : b' • P.G₁.generator d = 0 ↔ b' = 0 := by
    constructor
    · intro hb0; exact P.G₁.toFamily.smul_generator_injective d (by simpa using hb0)
    · intro hb0; rw [hb0, zero_smul]
  rw [hgt, hg₀, hg₁, mul_eq_zero]

/-- Fixed-group PMF-level co-CDH game in the paper's exact argument order (Definition 1,
`main.tex:178-179`): sample `α, β ← ZMod q`, pass `(α • g₁, β • g₁, β • g₂)` to `A`, and accept iff
`A` outputs `(α * β) • g₁`. -/
@[expose]
noncomputable def coCdhPMFGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    (A : P.G₀.Carrier d → P.G₀.Carrier d → P.G₁.Carrier d → PMF (P.G₀.Carrier d)) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
      (A (α • P.G₀.generator d) (β • P.G₀.generator d) (β • P.G₁.generator d)).map fun z =>
        decide (z = (α * β) • P.G₀.generator d)

/-- Advantage of a PMF-level co-CDH adversary in `coCdhPMFGame`. -/
@[expose]
noncomputable def coCdhPMFAdvantage (P : PairingGroupFamily) (d : P.G₀.Desc)
    (A : P.G₀.Carrier d → P.G₀.Carrier d → P.G₁.Carrier d → PMF (P.G₀.Carrier d)) : ℝ≥0 :=
  Game.succProbability (coCdhPMFGame P d A)

/-- Real-valued characterization of `coCdhPMFAdvantage`. -/
theorem coCdhPMFAdvantage_coe (P : PairingGroupFamily) (d : P.G₀.Desc)
    (A : P.G₀.Carrier d → P.G₀.Carrier d → P.G₁.Carrier d → PMF (P.G₀.Carrier d)) :
    (coCdhPMFAdvantage P d A : ℝ) = (coCdhPMFGame P d A true).toReal := by
  simp only [coCdhPMFAdvantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]

/-- Pointwise monotonicity into `coCdhPMFGame` over uniform challenges `(α, β)`. -/
theorem bind_le_coCdhPMFGame_true (P : PairingGroupFamily) (d : P.G₀.Desc)
    (A : P.G₀.Carrier d → P.G₀.Carrier d → P.G₁.Carrier d → PMF (P.G₀.Carrier d))
    (f : ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF Bool)
    (hf : ∀ α β, f α β true ≤
      ((A (α • P.G₀.generator d) (β • P.G₀.generator d) (β • P.G₁.generator d)).map fun z =>
        decide (z = (α * β) • P.G₀.generator d)) true) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β => f α β) true ≤
      coCdhPMFGame P d A true := by
  unfold coCdhPMFGame
  exact Probability.PMF.bind_apply_mono_on_support _ _ fun α _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun β _ => hf α β

/-- For any `ProbComp` adversary `B`, `coCdhPMFGame` with arguments `(g₁^α, g₁^β, g₂^β)` equals
`Cslib.Crypto.coCdhExperiment` (with `(g₁^β, g₂^β, g₁^α)`). -/
theorem coCdhPMFGame_eval_eq_coCdhExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (B : P.G₀.Carrier d → P.G₁.Carrier d → P.G₀.Carrier d → ProbComp (P.G₀.Carrier d)) :
    coCdhPMFGame P d (fun a b₁ b₂ => ProbComp.eval (B b₁ b₂ a)) =
      ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d) B) := by
  simp only [coCdhPMFGame, coCdhExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun β _ =>
    PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  simp only [PMF.map, mul_comm α β]
  rfl

/-- Fixed-group PMF-level Discrete Logarithm game in `G₂` (Definition 2, `main.tex:180-181`): sample
`x ← ZMod q`, pass `x • g₂` to `A`, and accept iff `A` outputs `x`. -/
@[expose]
noncomputable def dlPMFGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    (A : P.G₁.Carrier d → PMF (ZMod (P.G₀.order d))) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    (A (x • P.G₁.generator d)).map fun guess => decide (guess = x)

/-- Advantage of a PMF-level `G₂`-DL adversary in `dlPMFGame`. -/
@[expose]
noncomputable def dlPMFAdvantage (P : PairingGroupFamily) (d : P.G₀.Desc)
    (A : P.G₁.Carrier d → PMF (ZMod (P.G₀.order d))) : ℝ≥0 :=
  Game.succProbability (dlPMFGame P d A)

/-- Real-valued characterization of `dlPMFAdvantage`. -/
theorem dlPMFAdvantage_coe (P : PairingGroupFamily) (d : P.G₀.Desc)
    (A : P.G₁.Carrier d → PMF (ZMod (P.G₀.order d))) :
    (dlPMFAdvantage P d A : ℝ) = (dlPMFGame P d A true).toReal := by
  simp only [dlPMFAdvantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]

/-- Pointwise monotonicity into `dlPMFGame` over uniform challenge exponent `x`. -/
theorem bind_le_dlPMFGame_true (P : PairingGroupFamily) (d : P.G₀.Desc)
    (A : P.G₁.Carrier d → PMF (ZMod (P.G₀.order d)))
    (f : ZMod (P.G₀.order d) → PMF Bool)
    (hf : ∀ x, f x true ≤
      ((A (x • P.G₁.generator d)).map fun guess => decide (guess = x)) true) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind f) true ≤ dlPMFGame P d A true := by
  unfold dlPMFGame
  exact Probability.PMF.bind_apply_mono_on_support _ _ fun x _ => hf x

/-- For any `ProbComp` adversary `B`, `dlPMFGame` equals `Cslib.Crypto.dlExperiment` in `G₂`. -/
theorem dlPMFGame_eval_eq_dlExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (B : P.G₁.Carrier d → ProbComp (ZMod (P.G₀.order d))) :
    dlPMFGame P d (fun y => ProbComp.eval (B y)) =
      ProbComp.eval (dlExperiment (P.G₀.order d) (P.G₁.generator d) B) := by
  simp only [dlPMFGame, dlExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
  rfl

/-! ### PPLIST Scheme Carriers and Algorithms (§2.3, §3.2) -/

/-- A user pseudonym `(C₁, C₂) ∈ G₂ × G₂` (§3.2, `main.tex:287`). -/
@[ext]
structure Pseudonym (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- First ElGamal component `C₁ = k • g₂`. -/
  c₁ : P.G₁.Carrier d
  /-- Second ElGamal component `C₂ = k • Yₜ + xᵤ • g₂`. -/
  c₂ : P.G₁.Carrier d

instance (P : PairingGroupFamily) (d : P.G₀.Desc) : DecidableEq (Pseudonym P d) := fun p q =>
  decidable_of_iff (p.c₁ = q.c₁ ∧ p.c₂ = q.c₂) ⟨fun ⟨h1, h2⟩ => Pseudonym.ext h1 h2,
    fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- A secret/public key pair `(x, Y) ∈ ZMod q × G₂` for a station, user, or trace party (§3.2,
`main.tex:281-286`). -/
@[ext]
structure KeyPair (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Secret exponent `x ∈ ZMod q`. -/
  sk : ZMod (P.G₀.order d)
  /-- Public key `Y ∈ G₂`. -/
  pk : P.G₁.Carrier d

/-- Validity predicate for a key pair: `pk = sk • g₂`. -/
def KeyPair.IsValid {P : PairingGroupFamily} {d : P.G₀.Desc} (kp : KeyPair P d) : Prop :=
  kp.pk = kp.sk • P.G₁.generator d

/-- Uniform key-generation algorithm shared by `Station-Key-Generation`, `User-Key-Generation`, and
`Trace-Key-Generation` (§3.2, `main.tex:281-286`): sample `x ← ZMod q` and return `(x, x • g₂)`. -/
noncomputable def keyGen (P : PairingGroupFamily) (d : P.G₀.Desc) : PMF (KeyPair P d) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun x => ⟨x, x • P.G₁.generator d⟩

/-- Every key pair in the support of `keyGen` is valid. -/
theorem keyGen_isValid (P : PairingGroupFamily) (d : P.G₀.Desc) {kp : KeyPair P d}
    (hkp : kp ∈ (keyGen P d).support) : kp.IsValid := by
  unfold keyGen at hkp
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkp
  rfl

/-- `User-Pseudonym` (§3.2, `main.tex:287`): given `H₃`, user secret key `xᵤ`, trace-party public
key `Yₜ`, and product information `m`, set `k = H₃(xᵤ, m)` and return `(k • g₂, k • Yₜ + xᵤ • g₂)`.
-/
@[expose, simps]
def userPseudonym {M : Type*} (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H₃ : ZMod (P.G₀.order d) × M → ZMod (P.G₀.order d))
    (xᵤ : ZMod (P.G₀.order d)) (yₜ : P.G₁.Carrier d) (m : M) : Pseudonym P d :=
  let k := H₃ (xᵤ, m)
  ⟨k • P.G₁.generator d, k • yₜ + xᵤ • P.G₁.generator d⟩

/-- `Public-Key-Aggregation` (§3.2, `main.tex:288`): given `H₂` and selected station public keys
`agY`, compute `YA = ∑ Y ∈ agY, H₂(Y, agY) • Y`. -/
@[expose]
def publicKeyAggregation (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (agY : Finset (P.G₁.Carrier d)) : P.G₁.Carrier d :=
  ∑ y ∈ agY, H₂ (y, agY) • y

/-- `publicKeyAggregation` on a singleton station set `{y}`. -/
@[simp]
theorem publicKeyAggregation_singleton (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (y : P.G₁.Carrier d) :
    publicKeyAggregation P d H₂ {y} = H₂ (y, {y}) • y := by
  simp only [publicKeyAggregation, Finset.sum_singleton]

/-- Splitting `publicKeyAggregation` at a member `y₀ ∈ agY`. -/
theorem publicKeyAggregation_erase_add (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    {agY : Finset (P.G₁.Carrier d)} {y₀ : P.G₁.Carrier d} (hmem : y₀ ∈ agY) :
    publicKeyAggregation P d H₂ agY =
      H₂ (y₀, agY) • y₀ + ∑ y ∈ agY.erase y₀, H₂ (y, agY) • y := by
  unfold publicKeyAggregation
  rw [← Finset.add_sum_erase _ _ hmem]

/-- `Single-Station-Sign` (§3.2, `main.tex:289`): station with secret key `xₛ` signs `(ps, m)` under
selected station set `agY`, outputting `(H₂(xₛ • g₂, agY) * xₛ) • H₁(ps, m)`. -/
def singleStationSign {M : Type*} (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H₁ : Pseudonym P d × M → P.G₀.Carrier d)
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (xₛ : ZMod (P.G₀.order d)) (agY : Finset (P.G₁.Carrier d))
    (ps : Pseudonym P d) (m : M) : P.G₀.Carrier d :=
  (H₂ (xₛ • P.G₁.generator d, agY) * xₛ) • H₁ (ps, m)

/-- `Sign-Aggregation` (§3.2, `main.tex:289`): aggregate individual station signatures into
`σ = ∑ i ∈ s, sigs i`. -/
def signAggregation {ι : Type*} (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : Finset ι) (sigs : ι → P.G₀.Carrier d) : P.G₀.Carrier d :=
  ∑ i ∈ s, sigs i

/-- `Verify` (§3.2, `main.tex:297`): check the pairing equation
`e(σ, -g₂) + e(h₁, YA) = 0`, where `h₁ = H₁(C₁ ‖ C₂ ‖ m)`. -/
def verify (P : PairingGroupFamily) (d : P.G₀.Desc)
    (σ : P.G₀.Carrier d) (h₁ : P.G₀.Carrier d) (ya : P.G₁.Carrier d) : Bool :=
  decide (P.pair d σ (-P.G₁.generator d) + P.pair d h₁ ya = 0)

/-- `Trace` (§3.2, `main.tex:298`): verify the signature; if valid, recover `Yᵤ = C₂ - xₜ • C₁`,
otherwise return `none` (`⊥`). -/
def trace (P : PairingGroupFamily) (d : P.G₀.Desc)
    (σ : P.G₀.Carrier d) (xₜ : ZMod (P.G₀.order d)) (ps : Pseudonym P d)
    (h₁ : P.G₀.Carrier d) (ya : P.G₁.Carrier d) : Option (P.G₁.Carrier d) :=
  if verify P d σ h₁ ya then some (ps.c₂ - xₜ • ps.c₁) else none

/-! ### Correctness and Algebraic Properties of `Verify` and `Trace` -/

/-- `verify` accepts iff `e(σ, g₂) = e(h₁, ya)`. -/
theorem verify_eq_true_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (σ h₁ : P.G₀.Carrier d) (ya : P.G₁.Carrier d) :
    verify P d σ h₁ ya = true ↔ P.pair d σ (P.G₁.generator d) = P.pair d h₁ ya := by
  rw [verify, decide_eq_true_eq, map_neg, neg_add_eq_zero, eq_comm]

/-- When `ya = a • g₂`, `verify` accepts iff `σ = a • h₁`. -/
theorem verify_eq_smul_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (σ h₁ : P.G₀.Carrier d) (a : ZMod (P.G₀.order d)) :
    verify P d σ h₁ (a • P.G₁.generator d) = true ↔ σ = a • h₁ := by
  rw [verify_eq_true_iff, map_smul, ← LinearMap.map_smul₂]
  exact (P.pair_right_generator_injective d).eq_iff

/-- `trace` returns `some y` iff `verify` accepts and `C₂ - xₜ • C₁ = y`. -/
theorem trace_eq_some_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (σ : P.G₀.Carrier d) (xₜ : ZMod (P.G₀.order d)) (ps : Pseudonym P d)
    (h₁ : P.G₀.Carrier d) (ya y : P.G₁.Carrier d) :
    trace P d σ xₜ ps h₁ ya = some y ↔
      verify P d σ h₁ ya = true ∧ ps.c₂ - xₜ • ps.c₁ = y := by
  unfold trace
  split_ifs with hv <;> simp [hv]

/-- **Multi-signature correctness** (§3.2, `main.tex:288-289, 297`): for any finite set of selected
stations with distinct public keys `Yᵢ = xᵢ • g₂`, aggregating their individual signatures passes
`verify` against `publicKeyAggregation`. -/
theorem verify_honest_sign {ι M : Type*} (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H₁ : Pseudonym P d × M → P.G₀.Carrier d)
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (s : Finset ι) (x : ι → ZMod (P.G₀.order d))
    (hinj : Set.InjOn (fun i => x i • P.G₁.generator d) s)
    (ps : Pseudonym P d) (m : M) :
    let agY := s.image (fun i => x i • P.G₁.generator d)
    let ya := publicKeyAggregation P d H₂ agY
    let σ := signAggregation P d s (fun i => singleStationSign P d H₁ H₂ (x i) agY ps m)
    verify P d σ (H₁ (ps, m)) ya = true := by
  classical
  intro agY ya σ
  have hya : ya = (∑ i ∈ s, H₂ (x i • P.G₁.generator d, agY) * x i) • P.G₁.generator d := by
    dsimp only [ya, publicKeyAggregation, agY]
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h), Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul]
  have hσ : σ = (∑ i ∈ s, H₂ (x i • P.G₁.generator d, agY) * x i) • H₁ (ps, m) := by
    dsimp only [σ, signAggregation, singleStationSign]
    rw [Finset.sum_smul]
  rw [hya, verify_eq_smul_iff, hσ]

/-- **Traceability correctness** (§3.2, `main.tex:287, 298`): for any honestly generated pseudonym
of user `(xᵤ, xᵤ • g₂)` under trace key `(xₜ, xₜ • g₂)` and any verifying signature `σ`, `trace`
recovers `some (xᵤ • g₂)`. -/
theorem trace_honest {M : Type*} (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H₃ : ZMod (P.G₀.order d) × M → ZMod (P.G₀.order d))
    (xᵤ xₜ : ZMod (P.G₀.order d)) (m : M)
    (σ h₁ : P.G₀.Carrier d) (ya : P.G₁.Carrier d)
    (hver : verify P d σ h₁ ya = true) :
    trace P d σ xₜ (userPseudonym P d H₃ xᵤ (xₜ • P.G₁.generator d) m) h₁ ya =
      some (xᵤ • P.G₁.generator d) := by
  simp only [trace, hver, ↓reduceIte, userPseudonym, smul_smul, mul_comm xₜ,
    add_sub_cancel_left]

/-- **Ownership-relation traceability**: if `(C₁, C₂)` satisfies the ownership witness relation
`C₁ = k • g₂` and `C₂ = k • (xₜ • g₂) + xᵤ • g₂`, then `C₂ - xₜ • C₁ = xᵤ • g₂`. -/
theorem trace_of_ownership_relation (P : PairingGroupFamily) (d : P.G₀.Desc)
    (xₜ k xᵤ : ZMod (P.G₀.order d)) (ps : Pseudonym P d)
    (hc₁ : ps.c₁ = k • P.G₁.generator d)
    (hc₂ : ps.c₂ = k • (xₜ • P.G₁.generator d) + xᵤ • P.G₁.generator d) :
    ps.c₂ - xₜ • ps.c₁ = xᵤ • P.G₁.generator d := by
  rw [hc₁, hc₂, smul_smul, smul_smul, mul_comm xₜ k, add_sub_cancel_left]

/-- **Algebraic co-CDH extraction from forked multi-signatures** (§4, `main.tex:343`): given two
valid signatures `σ₁, σ₂` for the same hash target `α • g₁` and station set `agY` containing
`yⱼ = β • g₂`, under weight maps `H₂, H₂'` agreeing on `agY \ {yⱼ}` with
`H₂(yⱼ, agY) ≠ H₂'(yⱼ, agY)`, we recover `(α * β) • g₁ = (hⱼ - hⱼ')⁻¹ • (σ₁ - σ₂)`. -/
theorem extract_cocdh_from_fork (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d)) (agY : Finset (P.G₁.Carrier d))
    (H₂ H₂' : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (σ₁ σ₂ : P.G₀.Carrier d)
    (hmem : β • P.G₁.generator d ∈ agY)
    (hagree : ∀ y ∈ agY, y ≠ β • P.G₁.generator d → H₂ (y, agY) = H₂' (y, agY))
    (hne : H₂ (β • P.G₁.generator d, agY) ≠ H₂' (β • P.G₁.generator d, agY))
    (hv₁ : verify P d σ₁ (α • P.G₀.generator d) (publicKeyAggregation P d H₂ agY) = true)
    (hv₂ : verify P d σ₂ (α • P.G₀.generator d) (publicKeyAggregation P d H₂' agY) = true) :
    (H₂ (β • P.G₁.generator d, agY) - H₂' (β • P.G₁.generator d, agY))⁻¹ • (σ₁ - σ₂) =
      (α * β) • P.G₀.generator d := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let yⱼ := β • P.G₁.generator d
  have hdiff_ya :
      publicKeyAggregation P d H₂ agY - publicKeyAggregation P d H₂' agY =
        ((H₂ (yⱼ, agY) - H₂' (yⱼ, agY)) * β) • P.G₁.generator d := by
    simp only [publicKeyAggregation, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest :
        ∑ y ∈ agY.erase yⱼ, (H₂ (y, agY) • y - H₂' (y, agY) • y) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [hagree y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy), sub_self]
    rw [hrest, add_zero, ← sub_smul, mul_smul]
  have hpair :
      P.pair d (σ₁ - σ₂) (P.G₁.generator d) =
        P.pair d (((H₂ (yⱼ, agY) - H₂' (yⱼ, agY)) * (α * β)) • P.G₀.generator d)
          (P.G₁.generator d) := by
    rw [verify_eq_true_iff] at hv₁ hv₂
    calc P.pair d (σ₁ - σ₂) (P.G₁.generator d)
        = P.pair d σ₁ (P.G₁.generator d) - P.pair d σ₂ (P.G₁.generator d) := by
            simp only [map_sub, LinearMap.sub_apply]
      _ = P.pair d (α • P.G₀.generator d) (publicKeyAggregation P d H₂ agY) -
            P.pair d (α • P.G₀.generator d) (publicKeyAggregation P d H₂' agY) := by
            rw [hv₁, hv₂]
      _ = P.pair d (α • P.G₀.generator d)
            (publicKeyAggregation P d H₂ agY - publicKeyAggregation P d H₂' agY) := by
            rw [← map_sub]
      _ = P.pair d (α • P.G₀.generator d)
            (((H₂ (yⱼ, agY) - H₂' (yⱼ, agY)) * β) • P.G₁.generator d) := by
            rw [hdiff_ya]
      _ = P.pair d (((H₂ (yⱼ, agY) - H₂' (yⱼ, agY)) * (α * β)) • P.G₀.generator d)
            (P.G₁.generator d) := by
            rw [P.pair_smul_generator_smul_generator, map_smul, LinearMap.smul_apply,
              P.pair_generator]
            congr 1
            ring
  have hσ : σ₁ - σ₂ = ((H₂ (yⱼ, agY) - H₂' (yⱼ, agY)) * (α * β)) • P.G₀.generator d :=
    P.pair_right_generator_injective d hpair
  rw [hσ, smul_smul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]

/-! ### `User-Ownership-Verify` Sigma Protocol (§3.2, `main.tex:290-296`) -/

/-- The `ZMod q`-linear map `(k, xᵤ) ↦ (k • g₂, k • Yₜ + xᵤ • g₂)` defining the pseudonym
ownership relation in `User-Ownership-Verify` (§3.2, `main.tex:290-296`). -/
@[expose]
def ownershipLinearMap (P : PairingGroupFamily) (d : P.G₀.Desc) (yₜ : P.G₁.Carrier d) :
    (ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) →ₗ[ZMod (P.G₀.order d)]
      (P.G₁.Carrier d × P.G₁.Carrier d) where
  toFun w := (w.1 • P.G₁.generator d, w.1 • yₜ + w.2 • P.G₁.generator d)
  map_add' w₁ w₂ := by
    ext
    · simp only [Prod.fst_add, add_smul]
    · simp only [Prod.fst_add, Prod.snd_add, add_smul]
      abel
  map_smul' c w := by
    ext
    · simp only [Prod.smul_fst, RingHom.id_apply, smul_eq_mul, smul_smul]
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, smul_add, smul_smul]

/-- Evaluation of `ownershipLinearMap`. -/
@[simp]
theorem ownershipLinearMap_apply (P : PairingGroupFamily) (d : P.G₀.Desc)
    (yₜ : P.G₁.Carrier d) (w : ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) :
    ownershipLinearMap P d yₜ w =
      (w.1 • P.G₁.generator d, w.1 • yₜ + w.2 • P.G₁.generator d) := rfl

/-- The negation embedding `c ↦ -c` on `ZMod q`, matching the paper's sign convention
`r₁ = v₁ - c · k`, `r₂ = v₂ - c · xᵤ` (`main.tex:294`). -/
@[expose]
def negChallengeEmb (q : ℕ) : ZMod q ↪ ZMod q :=
  ⟨Neg.neg, neg_injective⟩

/-- Ownership witness relation for statement `(Yₜ, (C₁, C₂))`: `(k, xᵤ)` satisfies
`C₁ = k • g₂` and `C₂ = k • Yₜ + xᵤ • g₂`. -/
@[expose]
def OwnershipRelation (P : PairingGroupFamily) (d : P.G₀.Desc)
    (w : ZMod (P.G₀.order d) × ZMod (P.G₀.order d))
    (stmt : P.G₁.Carrier d × (P.G₁.Carrier d × P.G₁.Carrier d)) : Prop :=
  stmt.2.1 = w.1 • P.G₁.generator d ∧ stmt.2.2 = w.1 • stmt.1 + w.2 • P.G₁.generator d

/-- The `User-Ownership-Verify` 3-move Sigma protocol (§3.2, `main.tex:290-296`), built directly on
`Cslib.Crypto.Protocols.SigmaProtocol.linear`:
* Commit: `(v₁, v₂) ← ZMod q × ZMod q`, `V₁ = v₁ • g₂`, `V₂ = v₁ • Yₜ + v₂ • g₂`.
* Challenge: `c ← ZMod q`.
* Respond: `r₁ = v₁ - c * k`, `r₂ = v₂ - c * xᵤ`.
* Verify: `V₁ = r₁ • g₂ + c • C₁` and `V₂ = r₁ • Yₜ + r₂ • g₂ + c • C₂`. -/
noncomputable def userOwnershipSigma (P : PairingGroupFamily) (d : P.G₀.Desc) :
    SigmaProtocol
      (ZMod (P.G₀.order d) × ZMod (P.G₀.order d))
      (P.G₁.Carrier d × (P.G₁.Carrier d × P.G₁.Carrier d))
      (P.G₁.Carrier d × P.G₁.Carrier d)
      (ZMod (P.G₀.order d))
      (ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) :=
  SigmaProtocol.linear
    (fun stmt => ownershipLinearMap P d stmt.1)
    Prod.snd
    (negChallengeEmb (P.G₀.order d))

/-- Characterization of `userOwnershipSigma` acceptance matching the exact verification equations
`V₁ = r₁ • g₂ + c • C₁` and `V₂ = r₁ • Yₜ + r₂ • g₂ + c • C₂` (`main.tex:295`). -/
theorem userOwnershipSigma_accepts_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (yₜ c₁ c₂ v₁ v₂ : P.G₁.Carrier d) (c r₁ r₂ : ZMod (P.G₀.order d)) :
    (userOwnershipSigma P d).Accepts (yₜ, (c₁, c₂)) (v₁, v₂) c (r₁, r₂) ↔
      v₁ = r₁ • P.G₁.generator d + c • c₁ ∧
        v₂ = r₁ • yₜ + r₂ • P.G₁.generator d + c • c₂ := by
  simp only [userOwnershipSigma, SigmaProtocol.linear_accepts_iff, ownershipLinearMap_apply,
    negChallengeEmb, Function.Embedding.coeFn_mk, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    neg_smul, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, add_assoc, neg_add_cancel, add_zero],
      by rw [h2, add_assoc, neg_add_cancel, add_zero]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, add_assoc, add_neg_cancel, add_zero],
      by rw [h2, add_assoc, add_neg_cancel, add_zero]⟩

private theorem ownershipRelation_iff_linear (P : PairingGroupFamily) (d : P.G₀.Desc)
    (w : ZMod (P.G₀.order d) × ZMod (P.G₀.order d))
    (stmt : P.G₁.Carrier d × (P.G₁.Carrier d × P.G₁.Carrier d)) :
    ownershipLinearMap P d stmt.1 w = stmt.2 ↔ OwnershipRelation P d w stmt := by
  rcases stmt with ⟨yₜ, c₁, c₂⟩
  simp only [ownershipLinearMap_apply, OwnershipRelation, Prod.mk.injEq, eq_comm]

/-- **Completeness of `User-Ownership-Verify`** (§3.2, `main.tex:290-296`). -/
theorem userOwnershipSigma_complete (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (userOwnershipSigma P d).Complete (OwnershipRelation P d) :=
  (SigmaProtocol.linear_complete _ _ _).mono fun w stmt h =>
    (ownershipRelation_iff_linear P d w stmt).mpr h

/-- **2-Special soundness of `User-Ownership-Verify`** (§3.2, `main.tex:290-296`; used in the
rewinding step of Theorem 2, `main.tex:398`): two accepting transcripts with the same commitment
and distinct challenges extract `(k, xᵤ)` satisfying `OwnershipRelation`. -/
theorem userOwnershipSigma_specialSoundness (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (userOwnershipSigma P d).SpecialSoundness (OwnershipRelation P d)
      (SigmaProtocol.linearExtract (negChallengeEmb (P.G₀.order d))) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro stmt t c r c' r' hne hacc hacc'
  exact (ownershipRelation_iff_linear P d _ stmt).mp
    (SigmaProtocol.linear_specialSoundness
      (fun s : P.G₁.Carrier d × (P.G₁.Carrier d × P.G₁.Carrier d) =>
        ownershipLinearMap P d s.1)
      Prod.snd (negChallengeEmb (P.G₀.order d)) stmt t c r c' r' hne hacc hacc')

/-- **Special honest-verifier zero-knowledge of `User-Ownership-Verify`** (§3.2,
`main.tex:290-296`). -/
theorem userOwnershipSigma_specialHVZK (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (userOwnershipSigma P d).SpecialHVZK (OwnershipRelation P d)
      (SigmaProtocol.linearSimulate (fun stmt => ownershipLinearMap P d stmt.1) Prod.snd
        (negChallengeEmb (P.G₀.order d))) :=
  (SigmaProtocol.linear_specialHVZK _ _ _).mono fun w stmt h =>
    (ownershipRelation_iff_linear P d w stmt).mpr h

end Papers.arxiv_2109_05216
