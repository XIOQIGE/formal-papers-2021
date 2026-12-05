/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph J. Kearney, Carlos A. Perez-Delgado,
   "Vulnerability of Blockchain Technologies to Quantum Attacks", arXiv:2105.01815,
   https://arxiv.org/abs/2105.01815v1, DOI: https://doi.org/10.1016/j.array.2021.100065. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import CslibFrontier.Crypto.Computational.PedersenCommitment
import Papers.arxiv_2105_01815.SignatureAttacks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pedersen Commitments, Confidential Transactions, and zk-SNARK Trusted Setup

Formalizes the privacy-cryptocurrency commitment analysis (Monero, Beam, Grin) and the ZCash
zk-SNARK trusted-setup ("greater public key") ceremony analysis from Joseph J. Kearney and
Carlos A. Perez-Delgado, *Vulnerability of Blockchain Technologies to Quantum Attacks*
(`arXiv:2105.01815`, Sections 5.4 and 5.5):

* **Pedersen commitments and confidential transaction balance (`main.tex:216, 226, 232, 238`)**:
  reuses `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit` and `pedersenScheme` to prove
  homomorphic value-balance conservation, explicit binding forgery and arbitrary coin inflation
  when a quantum discrete-logarithm attack finds $xG = H$ or $yH = G$, classical binding security
  under `DiscreteLog`, and unconditional perfect hiding against computationally unbounded
  adversaries (clarifying the binding-vs.-hiding distinction in `main.tex:232`).
* **ZCash zk-SNARK trusted-setup ceremony (`main.tex:257, 289, 306`)**: models both additive and
  multiplicative $m$-party ceremonies generating a global public parameter $P = s \cdot G$,
  proving classical 1-of-$m$ honesty security (uniform distribution of $P$ and tight reduction to
  the honest participant's discrete logarithm even if $m - 1$ participants collude) alongside
  complete bypass by a quantum discrete-logarithm oracle from $P$ alone.

## Main definitions

* `Papers.«arxiv-2105.01815».additiveCeremonySecret`, `additiveCeremonyPubKey`: additive $m$-party
  trusted-setup ceremony secret and global public parameter.
* `Papers.«arxiv-2105.01815».multCeremonySecret`, `multCeremonyPubKey`: multiplicative $m$-party
  trusted-setup ceremony secret and global public parameter.

## Main results

* `Papers.«arxiv-2105.01815».confidentialTx_commit_balance_iff`,
  `Papers.«arxiv-2105.01815».confidentialTx_value_balance_of_blinding_eq`: homomorphic balance
  characterization and value conservation in confidential transactions.
* `Papers.«arxiv-2105.01815».pedersen_dlog_forges_opening`,
  `Papers.«arxiv-2105.01815».pedersen_dlog_forges_inflation_balance`,
  `Papers.«arxiv-2105.01815».pedersen_classical_binding_reduces_to_dlog`: discrete-log break of
  Pedersen binding enabling arbitrary equivocation and inflation, alongside classical binding-to-DL
  security recall.
* `Papers.«arxiv-2105.01815».pedersen_commit_every_message_compatible`,
  `Papers.«arxiv-2105.01815».pedersen_perfect_hiding_against_unbounded_adversary`: formalization
  note showing Pedersen commitments remain perfectly hiding even when `xG = H` is known.
* `Papers.«arxiv-2105.01815».additiveCeremony_uniform_of_one_honest`,
  `Papers.«arxiv-2105.01815».additiveCeremony_dlog_iff_honest_shard`,
  `Papers.«arxiv-2105.01815».multCeremony_dlog_iff_honest_shard`: 1-of-$m$ classical security.
* `Papers.«arxiv-2105.01815».additiveCeremony_quantum_dlog_bypass`,
  `Papers.«arxiv-2105.01815».multCeremony_quantum_dlog_bypass`: quantum Shor attack bypasses the
  trusted-setup ceremony without needing any participant shard.
-/

namespace Papers.arxiv_2105_01815

open Cslib Cslib.Crypto Cslib.Probability Finset

/-! ### Pedersen Commitments and Confidential Transactions (Monero, Beam, Grin) -/

/-- Homomorphic aggregation of Pedersen commitments over any finite index set
(`main.tex:226, 238`). -/
theorem sum_pedersenCommit {ι : Type*} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) (s : Finset ι) (v b : ι → ZMod (F.order d)) :
    ∑ i ∈ s, F.pedersenCommit d h (v i) (b i) =
      F.pedersenCommit d h (∑ i ∈ s, v i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha, ih, F.pedersenCommit_add]

/-- Input and output Pedersen commitment sums match if and only if the Pedersen commitment to the
net value difference and net blinding difference is the group identity (`main.tex:226, 238`). -/
theorem confidentialTx_commit_balance_iff {ι κ : Type*} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) (sIn : Finset ι) (sOut : Finset κ)
    (vIn bIn : ι → ZMod (F.order d)) (vOut bOut : κ → ZMod (F.order d)) :
    (∑ i ∈ sIn, F.pedersenCommit d h (vIn i) (bIn i) =
        ∑ j ∈ sOut, F.pedersenCommit d h (vOut j) (bOut j)) ↔
      F.pedersenCommit d h (∑ i ∈ sIn, vIn i - ∑ j ∈ sOut, vOut j)
        (∑ i ∈ sIn, bIn i - ∑ j ∈ sOut, bOut j) = 0 := by
  rw [sum_pedersenCommit, sum_pedersenCommit, F.pedersenCommit_sub, sub_eq_zero]

/-- **Confidential transaction value conservation (`main.tex:226, 238`)**: when input and output
Pedersen commitments sum to the same group element and the blinding factors balance, total input
value equals total output value modulo `F.order d`. -/
theorem confidentialTx_value_balance_of_blinding_eq {ι κ : Type*} (F : PrimeOrderGroupFamily)
    (d : F.Desc) (h : F.Carrier d) (sIn : Finset ι) (sOut : Finset κ)
    (vIn bIn : ι → ZMod (F.order d)) (vOut bOut : κ → ZMod (F.order d))
    (hcomm : ∑ i ∈ sIn, F.pedersenCommit d h (vIn i) (bIn i) =
      ∑ j ∈ sOut, F.pedersenCommit d h (vOut j) (bOut j))
    (hblind : ∑ i ∈ sIn, bIn i = ∑ j ∈ sOut, bOut j) :
    ∑ i ∈ sIn, vIn i = ∑ j ∈ sOut, vOut j := by
  have hzero := (confidentialTx_commit_balance_iff F d h sIn sOut vIn bIn vOut bOut).mp hcomm
  rw [hblind, sub_self] at hzero
  have hzero' : (∑ i ∈ sIn, vIn i - ∑ j ∈ sOut, vOut j) • F.generator d =
      (0 : ZMod (F.order d)) • F.generator d := by
    simpa only [PrimeOrderGroupFamily.pedersenCommit, zero_smul, add_zero] using hzero
  exact sub_eq_zero.mp (F.smul_generator_injective d hzero')

/-- **Quantum discrete-logarithm break of Pedersen binding (`main.tex:232`, `xG = H`)**: knowing a
nonzero discrete logarithm `x` with `x • G = H` allows opening any Pedersen commitment `(m₀, r₀)`
to any chosen value `m₁` via blinding `r₁ = r₀ + x⁻¹ * (m₀ - m₁)`. -/
theorem pedersen_dlog_forges_opening (F : PrimeOrderGroupFamily) (d : F.Desc)
    {x : ZMod (F.order d)} (hx : x ≠ 0) (m₀ r₀ m₁ : ZMod (F.order d)) :
    F.pedersenCommit d (x • F.generator d) m₁ (r₀ + x⁻¹ * (m₀ - m₁)) =
      F.pedersenCommit d (x • F.generator d) m₀ r₀ := by
  rw [F.pedersenCommit_smul_generator_eq_iff]
  have hmul : x⁻¹ * (m₀ - m₁) * x = m₀ - m₁ := by
    rw [mul_comm (x⁻¹), mul_assoc, inv_mul_cancel₀ hx, mul_one]
  linear_combination hmul

/-- **Dual discrete-logarithm break of Pedersen binding (`main.tex:232`, `yH = G`)**: knowing `y`
with `y • H = G` allows opening any Pedersen commitment `(m₀, r₀)` to any chosen value `m₁` via
blinding `r₁ = r₀ + y * (m₀ - m₁)`. -/
theorem pedersen_inv_dlog_forges_opening (F : PrimeOrderGroupFamily) (d : F.Desc)
    {h : F.Carrier d} {y : ZMod (F.order d)} (hy : y • h = F.generator d)
    (m₀ r₀ m₁ : ZMod (F.order d)) :
    F.pedersenCommit d h m₁ (r₀ + y * (m₀ - m₁)) =
      F.pedersenCommit d h m₀ r₀ := by
  simp only [PrimeOrderGroupFamily.pedersenCommit, add_smul]
  rw [mul_comm y (m₀ - m₁), mul_smul, hy]
  calc
    m₁ • F.generator d + (r₀ • h + (m₀ - m₁) • F.generator d)
      = (m₁ • F.generator d + (m₀ - m₁) • F.generator d) + r₀ • h := by abel
    _ = (m₁ + (m₀ - m₁)) • F.generator d + r₀ • h := by rw [← add_smul]
    _ = m₀ • F.generator d + r₀ • h := by rw [show m₁ + (m₀ - m₁) = m₀ by ring]

/-- **Undetectable coin inflation under broken Pedersen binding (`main.tex:232`)**: given `x ≠ 0`
with `x • G = H`, for any desired net value inflation `Δ`, setting the excess blinding factor to
`δ = -(x⁻¹ * Δ)` yields a zero commitment `pedersenCommit d (x • G) Δ δ = 0`. -/
theorem pedersen_dlog_forges_inflation_balance (F : PrimeOrderGroupFamily) (d : F.Desc)
    {x : ZMod (F.order d)} (hx : x ≠ 0) (Δ : ZMod (F.order d)) :
    F.pedersenCommit d (x • F.generator d) Δ (-(x⁻¹ * Δ)) = 0 := by
  rw [F.pedersenCommit_smul_generator]
  have hzero : Δ + -(x⁻¹ * Δ) * x = 0 := by
    have hmul : x⁻¹ * Δ * x = Δ := by
      rw [mul_comm (x⁻¹), mul_assoc, inv_mul_cancel₀ hx, mul_one]
    linear_combination -hmul
  rw [hzero, zero_smul]

/-- **Classical binding security reduces tightly to discrete logarithm (`main.tex:232`)**: recall
of `PrimeOrderGroupFamily.succProbability_pedersenBindingGame_le_discreteLogGame`. -/
theorem pedersen_classical_binding_reduces_to_dlog (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool →
      ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) :
    Game.succProbability
        (F.pedersenScheme.bindingGame (F.pedersenKeyDist setup) adversary n) ≤
      Game.succProbability (F.discreteLogGame setup (F.pedersenToDLAdversary adversary) n) :=
  F.succProbability_pedersenBindingGame_le_discreteLogGame setup adversary n

/-- **Formalization note on `main.tex:232` (every amount is compatible with every Pedersen
commitment)**: given any commitment `C`, any key `h = x • G` with `x ≠ 0` (even when `x` is known
to a quantum attacker), and *every* candidate amount `m : ZMod (F.order d)`, there exists a
unique blinding factor `r` producing `F.pedersenCommit d h m r = C`. Hence breaking `xG = H`
breaks Pedersen *binding* (enabling inflation), not Pedersen *hiding* of committed values from `C`
alone. -/
theorem pedersen_commit_every_message_compatible (F : PrimeOrderGroupFamily) (d : F.Desc)
    {x : ZMod (F.order d)} (hx : x ≠ 0) (C : F.Carrier d) (m : ZMod (F.order d)) :
    ∃! r : ZMod (F.order d), F.pedersenCommit d (x • F.generator d) m r = C := by
  obtain ⟨c, rfl⟩ := F.smul_generator_surjective d C
  refine ⟨(c - m) * x⁻¹, ?_, ?_⟩
  · dsimp only
    rw [F.pedersenCommit_smul_generator, mul_assoc, inv_mul_cancel₀ hx, mul_one, add_sub_cancel]
  · intro r hr
    have heq : m + r * x = c := by
      rw [F.pedersenCommit_smul_generator] at hr
      exact F.smul_generator_injective d hr
    have hrx : r * x = c - m := by linear_combination heq
    calc
      r = r * x * x⁻¹ := by rw [mul_inv_cancel_right₀ hx]
      _ = (c - m) * x⁻¹ := by rw [hrx]

/-- **Unconditional perfect hiding of Pedersen commitments (`main.tex:232` formalization note)**:
at any non-identity key `h ≠ 0`, every (even computationally unbounded / quantum) adversary has
exact hiding advantage `0` in `F.pedersenScheme.hidingForKey`. Direct recall of
`Cslib.Crypto.PrimeOrderGroupFamily.advantage_pedersenHidingForKey_eq_zero`. -/
theorem pedersen_perfect_hiding_against_unbounded_adversary (F : PrimeOrderGroupFamily)
    (d : F.Desc) {h : F.Carrier d} (hh : h ≠ 0)
    (adversary : Encryption.WordAdversary) (n : ℕ) :
    Game.advantage (F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary false n)
      (F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary true n) = 0 :=
  F.advantage_pedersenHidingForKey_eq_zero d hh adversary n

/-! ### ZCash zk-SNARK Trusted-Setup Ceremony ("Greater Public Key", `main.tex:257, 289, 306`) -/

/-- Combined global secret $s = \sum_i s_i$ of an additive $m$-party trusted-setup ceremony
(`main.tex:257`). -/
def additiveCeremonySecret {q m : ℕ} (shards : Fin m → ZMod q) : ZMod q :=
  ∑ i : Fin m, shards i

/-- Evaluation of `additiveCeremonySecret` as the finite sum of participant shards. -/
theorem additiveCeremonySecret_eq_sum {q m : ℕ} (shards : Fin m → ZMod q) :
    additiveCeremonySecret shards = ∑ i : Fin m, shards i := by
  rfl

/-- Global public parameter ("greater public key") $P = (\sum_i s_i) \cdot G$ of an additive
$m$-party trusted-setup ceremony (`main.tex:257`). -/
def additiveCeremonyPubKey (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (shards : Fin m → ZMod (F.order d)) : F.Carrier d :=
  additiveCeremonySecret shards • F.generator d

/-- Combined global secret $s = \prod_i s_i$ of a multiplicative (powers-of-tau) $m$-party
trusted-setup ceremony (`main.tex:257`). -/
def multCeremonySecret {q m : ℕ} (shards : Fin m → (ZMod q)ˣ) : (ZMod q)ˣ :=
  ∏ i : Fin m, shards i

/-- Global public parameter $P = (\prod_i s_i) \cdot G$ of a multiplicative $m$-party
trusted-setup ceremony (`main.tex:257`). -/
def multCeremonyPubKey (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (shards : Fin m → (ZMod (F.order d))ˣ) : F.Carrier d :=
  (multCeremonySecret shards : ZMod (F.order d)) • F.generator d

/-- **1-of-$m$ honesty uniformity of an additive ceremony (`main.tex:257`)**: if a single honest
participant `i₀` draws their shard uniformly at random while all other `m - 1` participants use
arbitrary fixed (possibly colluding) shards, the resulting global public key is uniformly
distributed over the prime-order group `F.Carrier d`. -/
theorem additiveCeremony_uniform_of_one_honest (F : PrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (shards : Fin m → ZMod (F.order d)) (i₀ : Fin m) :
    (PMF.uniformOfFintype (ZMod (F.order d))).map
        (fun s ↦ additiveCeremonyPubKey F d (Function.update shards i₀ s)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d) := by
  have hsum : ∀ s : ZMod (F.order d),
      additiveCeremonyPubKey F d (Function.update shards i₀ s) =
        s • F.generator d + (∑ j ∈ univ.erase i₀, shards j) • F.generator d := by
    intro s
    unfold additiveCeremonyPubKey additiveCeremonySecret
    rw [← add_smul, ← add_sum_erase _ _ (mem_univ i₀), Function.update_self]
    congr 2
    refine sum_congr rfl fun j hj ↦ ?_
    exact Function.update_of_ne (mem_erase.mp hj).1 s shards
  have hbind := F.uniform_smul_generator_add d
    ((∑ j ∈ univ.erase i₀, shards j) • F.generator d) PMF.pure
  simpa only [hsum, PMF.map, Function.comp_def] using hbind

/-- **Classical 1-of-$m$ reduction to discrete logarithm (additive ceremony, `main.tex:257`)**:
even given all $m - 1$ colluding shards `{shards j | j ≠ i₀}`, a scalar `s` is the global ceremony
secret if and only if `s - ∑_{j ≠ i₀} shards j` is the discrete logarithm of the honest
participant's public contribution `shards i₀ • G`. -/
theorem additiveCeremony_dlog_iff_honest_shard (F : PrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (shards : Fin m → ZMod (F.order d)) (i₀ : Fin m) (s : ZMod (F.order d)) :
    s • F.generator d = additiveCeremonyPubKey F d shards ↔
      (s - ∑ j ∈ univ.erase i₀, shards j) • F.generator d = shards i₀ • F.generator d := by
  unfold additiveCeremonyPubKey additiveCeremonySecret
  rw [(F.smul_generator_injective d).eq_iff, (F.smul_generator_injective d).eq_iff,
    ← add_sum_erase _ _ (mem_univ i₀), sub_eq_iff_eq_add]

/-- **Classical 1-of-$m$ reduction to discrete log (multiplicative ceremony, `main.tex:257`)**:
even given all $m - 1$ colluding nonzero shards `{shards j | j ≠ i₀}`, a scalar `s` is the global
ceremony secret if and only if `s * (∏_{j ≠ i₀} shards j)⁻¹` is the discrete logarithm of the
honest participant's contribution `shards i₀ • G`. -/
theorem multCeremony_dlog_iff_honest_shard (F : PrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (shards : Fin m → (ZMod (F.order d))ˣ) (i₀ : Fin m) (s : ZMod (F.order d)) :
    s • F.generator d = multCeremonyPubKey F d shards ↔
      (s * ((∏ j ∈ univ.erase i₀, shards j)⁻¹ : (ZMod (F.order d))ˣ)) • F.generator d =
        (shards i₀ : ZMod (F.order d)) • F.generator d := by
  unfold multCeremonyPubKey multCeremonySecret
  rw [(F.smul_generator_injective d).eq_iff, (F.smul_generator_injective d).eq_iff,
    ← mul_prod_erase _ _ (mem_univ i₀), Units.val_mul]
  set u : (ZMod (F.order d))ˣ := ∏ j ∈ univ.erase i₀, shards j
  constructor
  · intro hs
    rw [hs, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  · intro hs
    calc
      s = s * (u⁻¹ : (ZMod (F.order d))ˣ) * (u : ZMod (F.order d)) := by
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      _ = (shards i₀ : ZMod (F.order d)) * (u : ZMod (F.order d)) := by rw [hs]

/-- **Quantum Shor attack completely bypasses an additive trusted-setup ceremony
(`main.tex:289, 306`)**: a discrete-logarithm oracle recovers the exact global ceremony secret
directly from the published greater public key `additiveCeremonyPubKey F d shards`, regardless of
the ceremony size `m` and without access to any participant shard. -/
theorem additiveCeremony_quantum_dlog_bypass (F : PrimeOrderGroupFamily) (d : F.Desc)
    {oracle : F.Carrier d → ZMod (F.order d)} (hO : IsDLogOracle F d oracle)
    {m : ℕ} (shards : Fin m → ZMod (F.order d)) :
    oracle (additiveCeremonyPubKey F d shards) = additiveCeremonySecret shards :=
  dlogOracle_smul_generator hO (additiveCeremonySecret shards)

/-- **Quantum Shor attack completely bypasses a multiplicative trusted-setup ceremony
(`main.tex:289, 306`)**: a discrete-logarithm oracle recovers the exact global ceremony secret
directly from `multCeremonyPubKey F d shards`, independent of `m` and participant shards. -/
theorem multCeremony_quantum_dlog_bypass (F : PrimeOrderGroupFamily) (d : F.Desc)
    {oracle : F.Carrier d → ZMod (F.order d)} (hO : IsDLogOracle F d oracle)
    {m : ℕ} (shards : Fin m → (ZMod (F.order d))ˣ) :
    oracle (multCeremonyPubKey F d shards) = (multCeremonySecret shards : ZMod (F.order d)) :=
  dlogOracle_smul_generator hO (multCeremonySecret shards : ZMod (F.order d))

end Papers.arxiv_2105_01815
