module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Siew, Kun Guo, Desmond Cai, Lingxiang
   Li, Tony Q. S. Quek, "Let's Share VMs: Optimal Placement and Pricing across Base Stations in
   MEC Systems", arXiv:2101.06129 (v1), https://arxiv.org/abs/2101.06129. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# MEC Network System Model and Primal Decomposition (`MPP`, `NP`, `VP`)

Formalizes the Multi-Access Edge Computing (MEC) virtual-machine (VM) placement and pricing system
model, the joint Migration and Pricing for Profit maximization problem (`MPP`), and its primal
decomposition into the normalized pricing slave problem (`NP` / `NP-k`) and VM placement master
problem (`VP`), together with structural baseline comparisons (collaborative vs. non-collaborative
base stations, dynamic vs. uniform pricing, and monotonicity in user valuations and requests).

## Main declarations

- `Papers.arxiv_2101_06129.MECNetwork`: Multi-Access Edge Computing network with $K$ base
  stations, total VM budget $V$, finite user sets $U_k$, integer VM requests $r_{k,i}$, and
  normalized valuations $u_{k,i} \in [0, 1]$.
- `Papers.arxiv_2101_06129.vmConfigFinset`, `Papers.arxiv_2101_06129.VmConfig`: the finite
  configuration space $\mathbb{V} = \{\mathbf{v} \in \mathbb{N}^K \mid \sum_{k=1}^K v_k = V\}$
  and its cardinality $\binom{V + K - 1}{K - 1}$.
- `Papers.arxiv_2101_06129.bsDemand`, `Papers.arxiv_2101_06129.bsRevenue`,
  `Papers.arxiv_2101_06129.mppRevenue`: base-station VM demand, realized revenue, and network
  objective of `MPP`.
- `Papers.arxiv_2101_06129.bsOptRev`, `Papers.arxiv_2101_06129.npOptRev`,
  `Papers.arxiv_2101_06129.vpOptRev`: optimal values of `NP-k`, `NP`, and `VP`.
- `Papers.arxiv_2101_06129.isGreatest_bsRevenue_Icc`,
  `Papers.arxiv_2101_06129.isGreatest_np_mppRevenue`,
  `Papers.arxiv_2101_06129.isGreatest_vpOptRev`,
  `Papers.arxiv_2101_06129.isGreatest_mppRevenue_eq_vpOptRev`: exact primal decomposition
  equivalence between `MPP` and `VP` via `NP`.
- `Papers.arxiv_2101_06129.uniformPricingOptRev`,
  `Papers.arxiv_2101_06129.mppRevenue_uniform_le_uniformPricingOptRev`,
  `Papers.arxiv_2101_06129.isGreatest_uniformPricingOptRev`,
  `Papers.arxiv_2101_06129.uniformPricingOptRev_le_vpOptRev`,
  `Papers.arxiv_2101_06129.npOptRev_le_vpOptRev`,
  `Papers.arxiv_2101_06129.avg_npOptRev_le_vpOptRev`,
  `Papers.arxiv_2101_06129.avg_uniform_mppRevenue_le_vpOptRev`,
  `Papers.arxiv_2101_06129.vpOptRev_mono_val`: baseline dominance and monotonicity laws.
- `Papers.arxiv_2101_06129.simReq_apply`, `Papers.arxiv_2101_06129.simVal_apply`,
  `Papers.arxiv_2101_06129.sectionVISimNetwork`,
  `Papers.arxiv_2101_06129.sectionVISimNetwork_totalVMs`,
  `Papers.arxiv_2101_06129.sectionVISimNetwork_users`,
  `Papers.arxiv_2101_06129.sectionVISimNetwork_req`,
  `Papers.arxiv_2101_06129.sectionVISimNetwork_val`,
  `Papers.arxiv_2101_06129.sampleMECNetwork`,
  `Papers.arxiv_2101_06129.sampleMECNetwork_totalVMs`,
  `Papers.arxiv_2101_06129.sampleMECNetwork_users`,
  `Papers.arxiv_2101_06129.sampleMECNetwork_req`,
  `Papers.arxiv_2101_06129.sampleMECNetwork_val`,
  `Papers.arxiv_2101_06129.sectionVISimNetwork_vpOptRev_pos`: concrete Section VII and sample
  MEC network witnesses and evaluation API.

## Source correspondence

- `main.tex` (`arXiv:2101.06129v1`):
  - Section III (``): `MECNetwork`, `vmConfigFinset`, `VmConfig`,
    `bsDemand`, `bsRevenue`.
  - Equation (1) (`\textbf{MPP}`): `mppRevenue`, `isGreatest_mppRevenue_eq_vpOptRev`.
  - Equation (2) (``, `\textbf{NP}`) and Equation (13)
    (``, `\textbf{NP-k}`): `bsOptRev`, `npOptRev`, `isGreatest_bsRevenue_Icc`,
    `isGreatest_np_mppRevenue`.
  - Equation (3) (`\textbf{VP}`): `vpOptRev`, `isGreatest_vpOptRev`.
  - Section VII (``): `uniformPricingOptRev`,
    `uniformPricingOptRev_le_vpOptRev`, `npOptRev_le_vpOptRev`, `vpOptRev_mono_val`.

## Formalization Notes

None in Section III (``). Note that Section III prose once writes
`u_{k,i} > p_k` where user payoff `\pi_{k,i} = u_{k,i} - p_k \ge 0` and all formal objectives
(Equations (1), (2), (13), (14), (15) and Algorithms 1–2) use `u_{k,i} \ge p_k`.
-/

@[expose] public section

namespace Papers.arxiv_2101_06129

open scoped BigOperators
open Finset

/-! ### 1. MEC Network Carrier and VM Configuration Space -/

/-- A Multi-Access Edge Computing (MEC) network with `K` base stations, total VM supply `totalVMs`,
finite user sets `users k`, per-user VM requests `req k i`, and normalized willingness to pay
`val k i ∈ [0, 1]`. -/
@[ext]
structure MECNetwork (K : ℕ) where
  /-- Total number of VMs shared across the network. -/
  totalVMs : ℕ
  /-- Ambient type of users at base station `k`. -/
  User : Fin K → Type
  /-- Fintype evidence for users at base station `k`. -/
  [fintypeUser : ∀ k, Fintype (User k)]
  /-- Decidable equality for users at base station `k`. -/
  [decidableEqUser : ∀ k, DecidableEq (User k)]
  /-- Finite set of users associated with base station `k`. -/
  users : ∀ k, Finset (User k)
  /-- Number of VMs requested by user `i` at base station `k`. -/
  req : ∀ k, User k → ℕ
  /-- Normalized willingness to pay of user `i` at base station `k`. -/
  val : ∀ k, User k → ℝ
  /-- User valuations are nonnegative. -/
  val_nonneg : ∀ k, ∀ i ∈ users k, 0 ≤ val k i
  /-- User valuations are normalized to `[0, 1]`. -/
  val_le_one : ∀ k, ∀ i ∈ users k, val k i ≤ 1

/-- `Fintype` instance on user types `net.User k` of a `MECNetwork`. -/
instance instFintypeMECNetworkUser {K : ℕ} (net : MECNetwork K) (k : Fin K) :
    Fintype (net.User k) :=
  net.fintypeUser k

/-- `DecidableEq` instance on user types `net.User k` of a `MECNetwork`. -/
instance instDecidableEqMECNetworkUser {K : ℕ} (net : MECNetwork K) (k : Fin K) :
    DecidableEq (net.User k) :=
  net.decidableEqUser k

/-- The finite set of valid VM placement configurations across `K` base stations with total VM
budget `V`, consisting of vectors `v : Fin K → ℕ` summing to `V`. -/
def vmConfigFinset (K V : ℕ) : Finset (Fin K → ℕ) :=
  Finset.piAntidiag Finset.univ V

/-- Definitional expansion of `vmConfigFinset`. -/
lemma vmConfigFinset_def (K V : ℕ) :
    vmConfigFinset K V = Finset.piAntidiag Finset.univ V :=
  rfl

/-- Membership in `vmConfigFinset K V` is equivalent to `∑ k : Fin K, v k = V`. -/
@[simp, grind =]
lemma mem_vmConfigFinset {K V : ℕ} {v : Fin K → ℕ} :
    v ∈ vmConfigFinset K V ↔ ∑ k : Fin K, v k = V := by
  simp [vmConfigFinset_def]

/-- Type of valid VM placement configurations across `K` base stations with total supply `V`. -/
abbrev VmConfig (K V : ℕ) : Type :=
  ↥(vmConfigFinset K V)

/-- When `0 < K`, the placement configuration space `vmConfigFinset K V` is nonempty, witnessed by
placing all `V` VMs at base station `0`. -/
theorem vmConfigFinset_nonempty (K V : ℕ) (hK : 0 < K) :
    (vmConfigFinset K V).Nonempty := by
  refine ⟨fun k : Fin K ↦ if k.val = 0 then V else 0, ?_⟩
  rw [mem_vmConfigFinset]
  let k₀ : Fin K := ⟨0, hK⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hzero : ∀ k ∈ Finset.univ.erase k₀, (if k.val = 0 then V else 0) = 0 := by
    intro k hk
    have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
    have hval : k.val ≠ 0 := fun h ↦ hne (Fin.ext h)
    simp [hval]
  simp [k₀, Finset.sum_congr rfl hzero]

/-- Nonemptiness instance on `VmConfig K V` when `0 < K`. -/
scoped instance instNonemptyVmConfig (K V : ℕ) [NeZero K] : Nonempty (VmConfig K V) :=
  (vmConfigFinset_nonempty K V (NeZero.pos K)).to_subtype

/-- Cardinality of `vmConfigFinset K V` equals `(V + K - 1).choose (K - 1)` when `0 < K`. -/
theorem card_vmConfigFinset (K V : ℕ) (hK : 0 < K) :
    (vmConfigFinset K V).card = (V + K - 1).choose (K - 1) := by
  have hmap := congrArg Finset.card
    (Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin K)) V)
  rw [Finset.card_map, ← Fintype.card_coe] at hmap
  have hsym : Fintype.card ↥((Finset.univ : Finset (Fin K)).sym V) =
      Fintype.card (Sym (Fin K) V) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun x ↦ Finset.mem_sym_iff.mpr fun a _ ↦
      Finset.mem_univ a)
  rw [hsym, Sym.card_sym_eq_choose, Fintype.card_fin] at hmap
  rw [vmConfigFinset_def, ← hmap, add_comm K V]
  rw [Nat.choose_symm_of_eq_add (by omega : V + K - 1 = V + (K - 1))]

/-- Fintype cardinality of `VmConfig K V` equals `(V + K - 1).choose (K - 1)` when `0 < K`. -/
theorem fintype_card_vmConfig (K V : ℕ) (hK : 0 < K) :
    Fintype.card (VmConfig K V) = (V + K - 1).choose (K - 1) := by
  rw [Fintype.card_coe, card_vmConfigFinset K V hK]

/-! ### 2. Demand, Base-Station Revenue, and Joint Objective (`MPP`) -/

section Revenue

variable {ι : Type*}

/-- Total VM demand at a base station for user set `U`, request profile `r`, valuation profile `u`,
and posted unit VM price `p`: `∑ i ∈ U, r i * 1_{u i ≥ p}`. -/
noncomputable def bsDemand (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (p : ℝ) : ℝ :=
  ∑ i ∈ U, if p ≤ u i then (r i : ℝ) else 0

/-- Definitional expansion of `bsDemand`. -/
lemma bsDemand_def (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (p : ℝ) :
    bsDemand U r u p = ∑ i ∈ U, if p ≤ u i then (r i : ℝ) else 0 :=
  rfl

/-- Base-station demand is always nonnegative. -/
lemma bsDemand_nonneg (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (p : ℝ) :
    0 ≤ bsDemand U r u p := by
  rw [bsDemand_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases h : p ≤ u i
  · simp [h]
  · simp [h]

/-- Base-station demand is antitone in the posted price `p`. -/
lemma bsDemand_anti (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    bsDemand U r u p₂ ≤ bsDemand U r u p₁ := by
  rw [bsDemand_def, bsDemand_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h2 : p₂ ≤ u i
  · have h1 : p₁ ≤ u i := hp.trans h2
    simp [h1, h2]
  · by_cases h1 : p₁ ≤ u i
    · simp [h1, h2]
    · simp [h1, h2]

/-- Base-station demand vanishes when `p` strictly exceeds every user valuation in `U`. -/
lemma bsDemand_eq_zero_of_lt {U : Finset ι} (r : ι → ℕ) {u : ι → ℝ} {p : ℝ}
    (hp : ∀ i ∈ U, u i < p) :
    bsDemand U r u p = 0 := by
  rw [bsDemand_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hnot : ¬ p ≤ u i := not_le_of_gt (hp i hi)
  simp [hnot]

/-- Realized revenue at a base station with supply `v` and posted price `p`:
`p * min (bsDemand U r u p) v`. -/
noncomputable def bsRevenue (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (p : ℝ) : ℝ :=
  p * min (bsDemand U r u p) (v : ℝ)

/-- Definitional expansion of `bsRevenue`. -/
lemma bsRevenue_def (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (p : ℝ) :
    bsRevenue U r u v p = p * min (bsDemand U r u p) (v : ℝ) :=
  rfl

/-- Base-station revenue is nonnegative whenever `0 ≤ p`. -/
lemma bsRevenue_nonneg (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ bsRevenue U r u v p := by
  rw [bsRevenue_def]
  exact mul_nonneg hp (le_min (bsDemand_nonneg U r u p) (Nat.cast_nonneg v))

/-- Base-station revenue is nonpositive whenever `p ≤ 0`. -/
lemma bsRevenue_nonpos (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) {p : ℝ} (hp : p ≤ 0) :
    bsRevenue U r u v p ≤ 0 := by
  rw [bsRevenue_def]
  exact mul_nonpos_of_nonpos_of_nonneg hp (le_min (bsDemand_nonneg U r u p) (Nat.cast_nonneg v))

/-- Base-station revenue at price `0` is `0`. -/
@[simp, grind =]
lemma bsRevenue_zero (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) :
    bsRevenue U r u v 0 = 0 := by
  simp [bsRevenue_def]

/-- Base-station revenue at supply `0` is `0`. -/
@[simp, grind =]
lemma bsRevenue_supply_zero (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (p : ℝ) :
    bsRevenue U r u 0 p = 0 := by
  simp [bsRevenue_def, min_eq_right (bsDemand_nonneg U r u p)]

/-- Base-station revenue vanishes when `p` strictly exceeds every user valuation in `U`. -/
lemma bsRevenue_eq_zero_of_lt {U : Finset ι} (r : ι → ℕ) {u : ι → ℝ} (v : ℕ) {p : ℝ}
    (hp : ∀ i ∈ U, u i < p) :
    bsRevenue U r u v p = 0 := by
  rw [bsRevenue_def, bsDemand_eq_zero_of_lt r hp, min_eq_left (Nat.cast_nonneg v), mul_zero]

/-- Base-station revenue is monotone in the allocated VM supply `v`. -/
lemma bsRevenue_mono_supply (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) {v₁ v₂ : ℕ} (hv : v₁ ≤ v₂)
    {p : ℝ} (hp : 0 ≤ p) :
    bsRevenue U r u v₁ p ≤ bsRevenue U r u v₂ p := by
  rw [bsRevenue_def, bsRevenue_def]
  exact mul_le_mul_of_nonneg_left (min_le_min_left _ (Nat.cast_le.mpr hv)) hp

/-- Base-station revenue is monotone in user valuations `u` for nonnegative prices. -/
lemma bsRevenue_mono_val (U : Finset ι) (r : ι → ℕ) {u₁ u₂ : ι → ℝ}
    (hu : ∀ i ∈ U, u₁ i ≤ u₂ i) (v : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    bsRevenue U r u₁ v p ≤ bsRevenue U r u₂ v p := by
  rw [bsRevenue_def, bsRevenue_def]
  refine mul_le_mul_of_nonneg_left (min_le_min_right _ ?_) hp
  rw [bsDemand_def, bsDemand_def]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  by_cases h1 : p ≤ u₁ i
  · have h2 : p ≤ u₂ i := h1.trans (hu i hi)
    simp [h1, h2]
  · by_cases h2 : p ≤ u₂ i
    · simp [h1, h2]
    · simp [h1, h2]

/-- Base-station revenue is monotone in user VM requests `r` for nonnegative prices. -/
lemma bsRevenue_mono_req (U : Finset ι) {r₁ r₂ : ι → ℕ} (hr : ∀ i ∈ U, r₁ i ≤ r₂ i)
    (u : ι → ℝ) (v : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    bsRevenue U r₁ u v p ≤ bsRevenue U r₂ u v p := by
  rw [bsRevenue_def, bsRevenue_def]
  refine mul_le_mul_of_nonneg_left (min_le_min_right _ ?_) hp
  rw [bsDemand_def, bsDemand_def]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  by_cases h : p ≤ u i
  · simp [h, hr i hi]
  · simp [h]

/-- Finite candidate price set `{0} ∪ U.image u` at a base station, used to define the exact
optimal revenue `bsOptRev`. -/
noncomputable def candidatePrices (U : Finset ι) (u : ι → ℝ) : Finset ℝ :=
  insert 0 (U.image u)

/-- Definitional expansion of `candidatePrices`. -/
lemma candidatePrices_def (U : Finset ι) (u : ι → ℝ) :
    candidatePrices U u = insert 0 (U.image u) :=
  rfl

/-- `0` always belongs to `candidatePrices U u`. -/
@[simp]
lemma zero_mem_candidatePrices (U : Finset ι) (u : ι → ℝ) :
    (0 : ℝ) ∈ candidatePrices U u :=
  Finset.mem_insert_self 0 _

/-- Every user valuation `u i` (`i ∈ U`) belongs to `candidatePrices U u`. -/
lemma val_mem_candidatePrices {U : Finset ι} (u : ι → ℝ) {i : ι} (hi : i ∈ U) :
    u i ∈ candidatePrices U u :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem u hi)

/-- Optimal revenue of the base-station normalized pricing subproblem `NP-k`. -/
noncomputable def bsOptRev (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) : ℝ :=
  (candidatePrices U u).sup' (Finset.insert_nonempty 0 _) (bsRevenue U r u v)

/-- Definitional expansion of `bsOptRev`. -/
lemma bsOptRev_def (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) :
    bsOptRev U r u v =
      (candidatePrices U u).sup' (Finset.insert_nonempty 0 _) (bsRevenue U r u v) :=
  rfl

/-- `bsOptRev` is always nonnegative. -/
lemma bsOptRev_nonneg (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) :
    0 ≤ bsOptRev U r u v := by
  calc
    (0 : ℝ) = bsRevenue U r u v 0 := (bsRevenue_zero U r u v).symm
    _ ≤ bsOptRev U r u v :=
      Finset.le_sup' (bsRevenue U r u v) (zero_mem_candidatePrices U u)

/-- Every price `p ∈ candidatePrices U u` achieves revenue at most `bsOptRev U r u v`. -/
lemma bsRevenue_le_bsOptRev_of_mem {U : Finset ι} (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) {p : ℝ}
    (hp : p ∈ candidatePrices U u) :
    bsRevenue U r u v p ≤ bsOptRev U r u v :=
  Finset.le_sup' (bsRevenue U r u v) hp

/-- Key dominance lemma: for any real price `p : ℝ`, there exists `p* ∈ candidatePrices U u`
such that `bsRevenue U r u v p ≤ bsRevenue U r u v p*`. -/
theorem exists_candidatePrice_ge_bsRevenue (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ)
    (p : ℝ) :
    ∃ pStar ∈ candidatePrices U u, bsRevenue U r u v p ≤ bsRevenue U r u v pStar := by
  by_cases hp0 : p ≤ 0
  · refine ⟨0, zero_mem_candidatePrices U u, ?_⟩
    rw [bsRevenue_zero]
    exact bsRevenue_nonpos U r u v hp0
  · push Not at hp0
    let S := U.filter (fun i ↦ p ≤ u i)
    by_cases hS : S.Nonempty
    · let pStar := (S.image u).min' (hS.image u)
      have hpStar_mem_img : pStar ∈ S.image u := Finset.min'_mem (S.image u) (hS.image u)
      obtain ⟨i₀, hi₀S, hi₀_eq⟩ := Finset.mem_image.mp hpStar_mem_img
      have hi₀U : i₀ ∈ U := (Finset.mem_filter.mp hi₀S).1
      have hp_le : p ≤ pStar := hi₀_eq ▸ (Finset.mem_filter.mp hi₀S).2
      have hpStar_cand : pStar ∈ candidatePrices U u :=
        hi₀_eq ▸ val_mem_candidatePrices u hi₀U
      have hdem : bsDemand U r u pStar = bsDemand U r u p := by
        rw [bsDemand_def, bsDemand_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiff : pStar ≤ u i ↔ p ≤ u i := by
          refine ⟨fun h ↦ hp_le.trans h, fun h ↦ ?_⟩
          exact Finset.min'_le (S.image u) (u i)
            (Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨hi, h⟩))
        by_cases h : p ≤ u i
        · simp [h, hiff.mpr h]
        · have h' : ¬ pStar ≤ u i := fun hps ↦ h (hiff.mp hps)
          simp [h, h']
      refine ⟨pStar, hpStar_cand, ?_⟩
      rw [bsRevenue_def, bsRevenue_def, hdem]
      exact mul_le_mul_of_nonneg_right hp_le
        (le_min (bsDemand_nonneg U r u p) (Nat.cast_nonneg v))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hlt : ∀ i ∈ U, u i < p := by
        intro i hi
        by_contra hle
        push Not at hle
        have him : i ∈ S := Finset.mem_filter.mpr ⟨hi, hle⟩
        rw [hS] at him
        exact Finset.notMem_empty i him
      refine ⟨0, zero_mem_candidatePrices U u, ?_⟩
      rw [bsRevenue_zero]
      exact (bsRevenue_eq_zero_of_lt r v hlt).le

/-- Every real price `p : ℝ` yields revenue at most `bsOptRev U r u v`. -/
theorem bsRevenue_le_bsOptRev (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (p : ℝ) :
    bsRevenue U r u v p ≤ bsOptRev U r u v := by
  obtain ⟨pStar, hpStar, hle⟩ := exists_candidatePrice_ge_bsRevenue U r u v p
  exact hle.trans (bsRevenue_le_bsOptRev_of_mem r u v hpStar)

/-- When user valuations lie in `[0, 1]`, `bsOptRev U r u v` is the exact maximum (`IsGreatest`) of
`bsRevenue U r u v` over `p ∈ Set.Icc 0 1`. -/
theorem isGreatest_bsRevenue_Icc (U : Finset ι) (r : ι → ℕ) {u : ι → ℝ}
    (hu0 : ∀ i ∈ U, 0 ≤ u i) (hu1 : ∀ i ∈ U, u i ≤ 1) (v : ℕ) :
    IsGreatest ((bsRevenue U r u v) '' Set.Icc 0 1) (bsOptRev U r u v) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨pStar, hpStar, hmax⟩ := Finset.exists_mem_eq_sup'
      (Finset.insert_nonempty 0 (U.image u)) (bsRevenue U r u v)
    refine ⟨pStar, ?_, hmax.symm.trans (bsOptRev_def U r u v).symm⟩
    rcases Finset.mem_insert.mp hpStar with rfl | himg
    · exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg
      exact ⟨hu0 i hi, hu1 i hi⟩
  · rintro _ ⟨p, _, rfl⟩
    exact bsRevenue_le_bsOptRev U r u v p

/-- For arbitrary valuations `u : ι → ℝ`, `bsOptRev U r u v` is the global maximum (`IsGreatest`)
of `bsRevenue U r u v` over `p ∈ Set.univ`. -/
theorem isGreatest_bsRevenue_univ (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) :
    IsGreatest ((bsRevenue U r u v) '' Set.univ) (bsOptRev U r u v) := by
  obtain ⟨pStar, _, hmax⟩ := Finset.exists_mem_eq_sup'
    (Finset.insert_nonempty 0 (U.image u)) (bsRevenue U r u v)
  refine ⟨⟨pStar, Set.mem_univ pStar, hmax.symm.trans (bsOptRev_def U r u v).symm⟩, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact bsRevenue_le_bsOptRev U r u v p

/-- `bsOptRev` is monotone in the allocated VM supply `v`. -/
lemma bsOptRev_mono_supply (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) {v₁ v₂ : ℕ} (hv : v₁ ≤ v₂) :
    bsOptRev U r u v₁ ≤ bsOptRev U r u v₂ := by
  obtain ⟨pStar, _, hmax⟩ := (isGreatest_bsRevenue_univ U r u v₁).1
  rw [← hmax]
  by_cases hp0 : 0 ≤ pStar
  · exact (bsRevenue_mono_supply U r u hv hp0).trans (bsRevenue_le_bsOptRev U r u v₂ pStar)
  · push Not at hp0
    exact (bsRevenue_nonpos U r u v₁ hp0.le).trans (bsOptRev_nonneg U r u v₂)

/-- `bsOptRev` is monotone in user valuations `u`. -/
lemma bsOptRev_mono_val (U : Finset ι) (r : ι → ℕ) {u₁ u₂ : ι → ℝ}
    (hu : ∀ i ∈ U, u₁ i ≤ u₂ i) (v : ℕ) :
    bsOptRev U r u₁ v ≤ bsOptRev U r u₂ v := by
  obtain ⟨pStar, _, hmax⟩ := (isGreatest_bsRevenue_univ U r u₁ v).1
  rw [← hmax]
  by_cases hp0 : 0 ≤ pStar
  · exact (bsRevenue_mono_val U r hu v hp0).trans (bsRevenue_le_bsOptRev U r u₂ v pStar)
  · push Not at hp0
    exact (bsRevenue_nonpos U r u₁ v hp0.le).trans (bsOptRev_nonneg U r u₂ v)

/-- `bsOptRev` is monotone in user VM requests `r`. -/
lemma bsOptRev_mono_req (U : Finset ι) {r₁ r₂ : ι → ℕ} (hr : ∀ i ∈ U, r₁ i ≤ r₂ i)
    (u : ι → ℝ) (v : ℕ) :
    bsOptRev U r₁ u v ≤ bsOptRev U r₂ u v := by
  obtain ⟨pStar, _, hmax⟩ := (isGreatest_bsRevenue_univ U r₁ u v).1
  rw [← hmax]
  by_cases hp0 : 0 ≤ pStar
  · exact (bsRevenue_mono_req U hr u v hp0).trans (bsRevenue_le_bsOptRev U r₂ u v pStar)
  · push Not at hp0
    exact (bsRevenue_nonpos U r₁ u v hp0.le).trans (bsOptRev_nonneg U r₂ u v)

end Revenue

/-! ### 3. Primal Decomposition of `MPP` into `NP` and `VP` -/

section PrimalDecomposition

variable {K : ℕ}

/-- Total network revenue of the joint Migration and Pricing for Profit maximization problem (`MPP`)
at VM placement `v : Fin K → ℕ` and base-station price vector `p : Fin K → ℝ`. -/
noncomputable def mppRevenue (net : MECNetwork K) (v : Fin K → ℕ) (p : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, bsRevenue (net.users k) (net.req k) (net.val k) (v k) (p k)

/-- Definitional expansion of `mppRevenue`. -/
lemma mppRevenue_def (net : MECNetwork K) (v : Fin K → ℕ) (p : Fin K → ℝ) :
    mppRevenue net v p =
      ∑ k : Fin K, bsRevenue (net.users k) (net.req k) (net.val k) (v k) (p k) :=
  rfl

/-- Optimal revenue `Φ*_v` of the normalized pricing slave problem `NP` for a fixed placement
configuration `v : Fin K → ℕ`. -/
noncomputable def npOptRev (net : MECNetwork K) (v : Fin K → ℕ) : ℝ :=
  ∑ k : Fin K, bsOptRev (net.users k) (net.req k) (net.val k) (v k)

/-- Definitional expansion of `npOptRev`. -/
lemma npOptRev_def (net : MECNetwork K) (v : Fin K → ℕ) :
    npOptRev net v = ∑ k : Fin K, bsOptRev (net.users k) (net.req k) (net.val k) (v k) :=
  rfl

/-- `npOptRev net v` is always nonnegative. -/
lemma npOptRev_nonneg (net : MECNetwork K) (v : Fin K → ℕ) :
    0 ≤ npOptRev net v :=
  Finset.sum_nonneg fun k _ ↦ bsOptRev_nonneg (net.users k) (net.req k) (net.val k) (v k)

/-- Every price vector `p : Fin K → ℝ` satisfies `mppRevenue net v p ≤ npOptRev net v`. -/
theorem mppRevenue_le_npOptRev (net : MECNetwork K) (v : Fin K → ℕ) (p : Fin K → ℝ) :
    mppRevenue net v p ≤ npOptRev net v := by
  rw [mppRevenue_def, npOptRev_def]
  exact Finset.sum_le_sum fun k _ ↦
    bsRevenue_le_bsOptRev (net.users k) (net.req k) (net.val k) (v k) (p k)

/-- For any fixed VM placement `v : Fin K → ℕ`, `npOptRev net v` is the exact maximum
(`IsGreatest`) of `mppRevenue net v p` over normalized price vectors `p : Fin K → Set.Icc 0 1`. -/
theorem isGreatest_np_mppRevenue (net : MECNetwork K) (v : Fin K → ℕ) :
    IsGreatest
      {r : ℝ | ∃ p : Fin K → ℝ, (∀ k, p k ∈ Set.Icc (0 : ℝ) 1) ∧ mppRevenue net v p = r}
      (npOptRev net v) := by
  have hk : ∀ k : Fin K, ∃ pk ∈ Set.Icc (0 : ℝ) 1,
      bsRevenue (net.users k) (net.req k) (net.val k) (v k) pk =
        bsOptRev (net.users k) (net.req k) (net.val k) (v k) := by
    intro k
    obtain ⟨pk, hpk_mem, hpk_eq⟩ := (isGreatest_bsRevenue_Icc (net.users k) (net.req k)
      (net.val_nonneg k) (net.val_le_one k) (v k)).1
    exact ⟨pk, hpk_mem, hpk_eq⟩
  choose p hp_mem hp_eq using hk
  refine ⟨⟨p, hp_mem, ?_⟩, ?_⟩
  · rw [mppRevenue_def, npOptRev_def]
    exact Finset.sum_congr rfl fun k _ ↦ hp_eq k
  · rintro _ ⟨q, _, rfl⟩
    exact mppRevenue_le_npOptRev net v q

/-- Optimal objective value of the VM placement master problem `VP` when `0 < K`. -/
noncomputable def vpOptRev (net : MECNetwork K) (hK : 0 < K) : ℝ :=
  (vmConfigFinset K net.totalVMs).sup' (vmConfigFinset_nonempty K net.totalVMs hK)
    (npOptRev net)

/-- Definitional expansion of `vpOptRev`. -/
lemma vpOptRev_def (net : MECNetwork K) (hK : 0 < K) :
    vpOptRev net hK =
      (vmConfigFinset K net.totalVMs).sup' (vmConfigFinset_nonempty K net.totalVMs hK)
        (npOptRev net) :=
  rfl

/-- `vpOptRev net hK` is the exact maximum (`IsGreatest`) of `npOptRev net v` over
`v ∈ vmConfigFinset K net.totalVMs`. -/
theorem isGreatest_vpOptRev (net : MECNetwork K) (hK : 0 < K) :
    IsGreatest ((npOptRev net) '' (vmConfigFinset K net.totalVMs : Set (Fin K → ℕ)))
      (vpOptRev net hK) := by
  obtain ⟨vStar, hvStar_mem, hvStar_eq⟩ := Finset.exists_mem_eq_sup'
    (vmConfigFinset_nonempty K net.totalVMs hK) (npOptRev net)
  refine ⟨⟨vStar, hvStar_mem, hvStar_eq.symm.trans (vpOptRev_def net hK).symm⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [vpOptRev_def]
  exact Finset.le_sup' (npOptRev net) hv

/-- Exact primal decomposition theorem: the global maximum (`IsGreatest`) of the joint `MPP`
objective `mppRevenue net v p` over all feasible VM placements `v ∈ vmConfigFinset K net.totalVMs`
and normalized prices `p k ∈ [0, 1]` equals `vpOptRev net hK`. -/
theorem isGreatest_mppRevenue_eq_vpOptRev (net : MECNetwork K) (hK : 0 < K) :
    IsGreatest
      {r : ℝ | ∃ v ∈ vmConfigFinset K net.totalVMs,
        ∃ p : Fin K → ℝ, (∀ k, p k ∈ Set.Icc (0 : ℝ) 1) ∧ mppRevenue net v p = r}
      (vpOptRev net hK) := by
  obtain ⟨vStar, hvStar_mem, hvStar_eq⟩ := (isGreatest_vpOptRev net hK).1
  obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ := (isGreatest_np_mppRevenue net vStar).1
  refine ⟨⟨vStar, hvStar_mem, pStar, hpStar_mem, hpStar_eq.trans hvStar_eq⟩, ?_⟩
  rintro _ ⟨v, hv, p, _, rfl⟩
  exact (mppRevenue_le_npOptRev net v p).trans
    ((isGreatest_vpOptRev net hK).2 ⟨v, hv, rfl⟩)

/-! ### 4. Baseline Comparisons (Uniform Pricing and Non-Collaborative Placements) -/

/-- Optimal network revenue under cooperative VM placement paired with a uniform network-wide
price `p ∈ candidatePrices`: `max_{v ∈ V} max_p mppRevenue net v (fun _ ↦ p)`. -/
noncomputable def uniformPricingOptRev (net : MECNetwork K) (hK : 0 < K) : ℝ :=
  (vmConfigFinset K net.totalVMs).sup' (vmConfigFinset_nonempty K net.totalVMs hK)
    (fun v ↦ (Finset.univ.biUnion fun k ↦ candidatePrices (net.users k) (net.val k)).sup'
      ⟨0, Finset.mem_biUnion.mpr ⟨⟨0, hK⟩, Finset.mem_univ _,
        zero_mem_candidatePrices _ _⟩⟩
      (fun p ↦ mppRevenue net v (fun _ ↦ p)))

/-- Definitional expansion of `uniformPricingOptRev`. -/
lemma uniformPricingOptRev_def (net : MECNetwork K) (hK : 0 < K) :
    uniformPricingOptRev net hK =
      (vmConfigFinset K net.totalVMs).sup' (vmConfigFinset_nonempty K net.totalVMs hK)
        (fun v ↦ (Finset.univ.biUnion fun k ↦ candidatePrices (net.users k) (net.val k)).sup'
          ⟨0, Finset.mem_biUnion.mpr ⟨⟨0, hK⟩, Finset.mem_univ _,
            zero_mem_candidatePrices _ _⟩⟩
          (fun p ↦ mppRevenue net v (fun _ ↦ p))) :=
  rfl

/-- Every feasible placement `v ∈ vmConfigFinset K net.totalVMs` and arbitrary uniform price
`p : ℝ` achieves revenue `mppRevenue net v (fun _ ↦ p) ≤ uniformPricingOptRev net hK`. -/
theorem mppRevenue_uniform_le_uniformPricingOptRev (net : MECNetwork K) (hK : 0 < K)
    {v : Fin K → ℕ} (hv : v ∈ vmConfigFinset K net.totalVMs) (p : ℝ) :
    mppRevenue net v (fun _ ↦ p) ≤ uniformPricingOptRev net hK := by
  classical
  let P : Finset ℝ := Finset.univ.biUnion fun k ↦ candidatePrices (net.users k) (net.val k)
  have hP : P.Nonempty :=
    ⟨0, Finset.mem_biUnion.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, zero_mem_candidatePrices _ _⟩⟩
  have hmem_le : ∀ q ∈ P, mppRevenue net v (fun _ ↦ q) ≤ uniformPricingOptRev net hK := by
    intro q hq
    rw [uniformPricingOptRev_def]
    exact (Finset.le_sup' (fun x ↦ mppRevenue net v (fun _ ↦ x)) hq).trans
      (Finset.le_sup'
        (fun w ↦ P.sup' hP (fun x ↦ mppRevenue net w (fun _ ↦ x))) hv)
  have h0_mem : (0 : ℝ) ∈ P :=
    Finset.mem_biUnion.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, zero_mem_candidatePrices _ _⟩
  by_cases hp0 : p ≤ 0
  · have hle0 : mppRevenue net v (fun _ ↦ p) ≤ mppRevenue net v (fun _ ↦ 0) := by
      rw [mppRevenue_def, mppRevenue_def]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [bsRevenue_zero]
      exact bsRevenue_nonpos (net.users k) (net.req k) (net.val k) (v k) hp0
    exact hle0.trans (hmem_le 0 h0_mem)
  · push Not at hp0
    let S : Finset ℝ :=
      (Finset.univ.biUnion fun k ↦ (net.users k).image (net.val k)).filter (fun u ↦ p ≤ u)
    by_cases hS : S.Nonempty
    · let pStar := S.min' hS
      have hpStar_mem : pStar ∈ S := Finset.min'_mem S hS
      rw [Finset.mem_filter, Finset.mem_biUnion] at hpStar_mem
      obtain ⟨⟨k₀, _, hk₀_img⟩, hp_le⟩ := hpStar_mem
      have hpStar_P : pStar ∈ P := Finset.mem_biUnion.mpr
        ⟨k₀, Finset.mem_univ k₀, Finset.mem_insert_of_mem hk₀_img⟩
      have hle_star : mppRevenue net v (fun _ ↦ p) ≤ mppRevenue net v (fun _ ↦ pStar) := by
        rw [mppRevenue_def, mppRevenue_def]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hdem : bsDemand (net.users k) (net.req k) (net.val k) pStar =
            bsDemand (net.users k) (net.req k) (net.val k) p := by
          rw [bsDemand_def, bsDemand_def]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiff : pStar ≤ net.val k i ↔ p ≤ net.val k i := by
            refine ⟨fun h ↦ hp_le.trans h, fun h ↦ Finset.min'_le S (net.val k i) ?_⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ hi⟩, h⟩
          by_cases hpi : p ≤ net.val k i
          · simp [hpi, hiff.mpr hpi]
          · have hps : ¬ pStar ≤ net.val k i := fun h ↦ hpi (hiff.mp h)
            simp [hpi, hps]
        rw [bsRevenue_def, bsRevenue_def, hdem]
        exact mul_le_mul_of_nonneg_right hp_le
          (le_min (bsDemand_nonneg (net.users k) (net.req k) (net.val k) p)
            (Nat.cast_nonneg (v k)))
      exact hle_star.trans (hmem_le pStar hpStar_P)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hlt : ∀ k : Fin K, ∀ i ∈ net.users k, net.val k i < p := by
        intro k i hi
        by_contra hle
        push Not at hle
        have him : net.val k i ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ hi⟩, hle⟩
        rw [hS] at him
        exact Finset.notMem_empty _ him
      have heq0 : mppRevenue net v (fun _ ↦ p) = mppRevenue net v (fun _ ↦ 0) := by
        rw [mppRevenue_def, mppRevenue_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [bsRevenue_zero]
        exact bsRevenue_eq_zero_of_lt (net.req k) (v k) (hlt k)
      exact heq0.le.trans (hmem_le 0 h0_mem)

/-- `uniformPricingOptRev net hK` is the exact global maximum (`IsGreatest`) of uniform-price
network revenue over all feasible placements `v ∈ vmConfigFinset K net.totalVMs` and normalized
prices `p ∈ Set.Icc 0 1`. -/
theorem isGreatest_uniformPricingOptRev (net : MECNetwork K) (hK : 0 < K) :
    IsGreatest
      {r : ℝ | ∃ v ∈ vmConfigFinset K net.totalVMs,
        ∃ p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧ mppRevenue net v (fun _ ↦ p) = r}
      (uniformPricingOptRev net hK) := by
  let P : Finset ℝ := Finset.univ.biUnion fun k ↦ candidatePrices (net.users k) (net.val k)
  have hP : P.Nonempty :=
    ⟨0, Finset.mem_biUnion.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, zero_mem_candidatePrices _ _⟩⟩
  obtain ⟨vStar, hvStar_mem, hvStar_eq⟩ := Finset.exists_mem_eq_sup'
    (vmConfigFinset_nonempty K net.totalVMs hK)
    (fun v ↦ P.sup' hP (fun p ↦ mppRevenue net v (fun _ ↦ p)))
  obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ := Finset.exists_mem_eq_sup'
    hP (fun p ↦ mppRevenue net vStar (fun _ ↦ p))
  refine ⟨⟨vStar, hvStar_mem, pStar, ?_, ?_⟩, ?_⟩
  · rw [Finset.mem_biUnion] at hpStar_mem
    obtain ⟨k, _, hcand⟩ := hpStar_mem
    rw [candidatePrices_def] at hcand
    rcases Finset.mem_insert.mp hcand with rfl | himg
    · exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg
      exact ⟨net.val_nonneg k i hi, net.val_le_one k i hi⟩
  · exact hpStar_eq.symm.trans (hvStar_eq.symm.trans (uniformPricingOptRev_def net hK).symm)
  · rintro _ ⟨v, hv, p, _, rfl⟩
    exact mppRevenue_uniform_le_uniformPricingOptRev net hK hv p

/-- Joint VM placement with base-station-specific optimal pricing (`vpOptRev`) always achieves at
least as much revenue as cooperative VM placement with uniform pricing (`uniformPricingOptRev`). -/
theorem uniformPricingOptRev_le_vpOptRev (net : MECNetwork K) (hK : 0 < K) :
    uniformPricingOptRev net hK ≤ vpOptRev net hK := by
  rw [uniformPricingOptRev_def, vpOptRev_def]
  refine Finset.sup'_le _ _ fun v hv ↦ ?_
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  exact (mppRevenue_le_npOptRev net v (fun _ ↦ p)).trans (Finset.le_sup' (npOptRev net) hv)

/-- Joint optimal VM placement (`vpOptRev`) dominates the revenue `npOptRev net v₀` of any
fixed non-collaborative base-station VM allocation `v₀ ∈ vmConfigFinset K net.totalVMs`. -/
theorem npOptRev_le_vpOptRev (net : MECNetwork K) (hK : 0 < K) {v₀ : Fin K → ℕ}
    (hv₀ : v₀ ∈ vmConfigFinset K net.totalVMs) :
    npOptRev net v₀ ≤ vpOptRev net hK := by
  rw [vpOptRev_def]
  exact Finset.le_sup' (npOptRev net) hv₀

/-- The average revenue across all non-collaborative VM placements is at most `vpOptRev net hK`. -/
theorem avg_npOptRev_le_vpOptRev (net : MECNetwork K) (hK : 0 < K) :
    (∑ v ∈ vmConfigFinset K net.totalVMs, npOptRev net v) /
      ((vmConfigFinset K net.totalVMs).card : ℝ) ≤ vpOptRev net hK := by
  have hpos : (0 : ℝ) < (vmConfigFinset K net.totalVMs).card :=
    Nat.cast_pos.mpr (vmConfigFinset_nonempty K net.totalVMs hK).card_pos
  rw [div_le_iff₀ hpos]
  calc
    ∑ v ∈ vmConfigFinset K net.totalVMs, npOptRev net v
        ≤ ∑ _v ∈ vmConfigFinset K net.totalVMs, vpOptRev net hK :=
          Finset.sum_le_sum fun v hv ↦ npOptRev_le_vpOptRev net hK hv
    _ = vpOptRev net hK * ((vmConfigFinset K net.totalVMs).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For any uniform price `p : ℝ`, the average revenue across all non-collaborative VM placements
is at most `uniformPricingOptRev net hK` (and hence at most `vpOptRev net hK`). -/
theorem avg_uniform_mppRevenue_le_vpOptRev (net : MECNetwork K) (hK : 0 < K) (p : ℝ) :
    (∑ v ∈ vmConfigFinset K net.totalVMs, mppRevenue net v (fun _ ↦ p)) /
      ((vmConfigFinset K net.totalVMs).card : ℝ) ≤ vpOptRev net hK := by
  have hpos : (0 : ℝ) < (vmConfigFinset K net.totalVMs).card :=
    Nat.cast_pos.mpr (vmConfigFinset_nonempty K net.totalVMs hK).card_pos
  have hunif :
      (∑ v ∈ vmConfigFinset K net.totalVMs, mppRevenue net v (fun _ ↦ p)) /
        ((vmConfigFinset K net.totalVMs).card : ℝ) ≤ uniformPricingOptRev net hK := by
    rw [div_le_iff₀ hpos]
    calc
      ∑ v ∈ vmConfigFinset K net.totalVMs, mppRevenue net v (fun _ ↦ p)
          ≤ ∑ _v ∈ vmConfigFinset K net.totalVMs, uniformPricingOptRev net hK :=
            Finset.sum_le_sum fun v hv ↦
              mppRevenue_uniform_le_uniformPricingOptRev net hK hv p
      _ = uniformPricingOptRev net hK * ((vmConfigFinset K net.totalVMs).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hunif.trans (uniformPricingOptRev_le_vpOptRev net hK)

/-- Monotonicity of `vpOptRev` with respect to user valuations under user-type equivalences across
base stations: raising valuations never decreases optimal network revenue. -/
theorem vpOptRev_mono_val (net₁ net₂ : MECNetwork K) (hK : 0 < K)
    (hV : net₁.totalVMs = net₂.totalVMs)
    (e : ∀ k, net₁.User k ≃ net₂.User k)
    (husers : ∀ k, (net₁.users k).map (e k).toEmbedding = net₂.users k)
    (hreq : ∀ k i, net₁.req k i = net₂.req k (e k i))
    (hval : ∀ k i, i ∈ net₁.users k → net₁.val k i ≤ net₂.val k (e k i)) :
    vpOptRev net₁ hK ≤ vpOptRev net₂ hK := by
  rw [vpOptRev_def, vpOptRev_def, hV]
  refine Finset.sup'_le _ _ fun v hv ↦ ?_
  have hnp : npOptRev net₁ v ≤ npOptRev net₂ v := by
    rw [npOptRev_def, npOptRev_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ := (isGreatest_bsRevenue_Icc (net₁.users k) (net₁.req k)
      (net₁.val_nonneg k) (net₁.val_le_one k) (v k)).1
    have hdem : bsDemand (net₁.users k) (net₁.req k) (net₁.val k) pStar ≤
        bsDemand (net₂.users k) (net₂.req k) (net₂.val k) pStar := by
      rw [bsDemand_def, bsDemand_def, ← husers k, Finset.sum_map]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Equiv.toEmbedding_apply, ← hreq k i]
      by_cases h1 : pStar ≤ net₁.val k i
      · have h2 : pStar ≤ net₂.val k (e k i) := h1.trans (hval k i hi)
        simp [h1, h2]
      · by_cases h2 : pStar ≤ net₂.val k (e k i)
        · simp [h1, h2]
        · simp [h1, h2]
    have hrev : bsRevenue (net₁.users k) (net₁.req k) (net₁.val k) (v k) pStar ≤
        bsRevenue (net₂.users k) (net₂.req k) (net₂.val k) (v k) pStar := by
      rw [bsRevenue_def, bsRevenue_def]
      exact mul_le_mul_of_nonneg_left (min_le_min_right _ hdem) hpStar_mem.1
    exact hpStar_eq.symm.trans_le
      (hrev.trans (bsRevenue_le_bsOptRev (net₂.users k) (net₂.req k) (net₂.val k) (v k) pStar))
  exact hnp.trans (Finset.le_sup' (npOptRev net₂) hv)

end PrimalDecomposition

/-! ### 5. Concrete Intended-Domain MEC Network Witnesses -/

/-- Per-base-station user counts `(2, 0, 2, 4, 0)` for the Section VII simulation network. -/
def simUserCount : Fin 5 → ℕ := ![2, 0, 2, 4, 0]

/-- User VM requests for the Section VII simulation network. -/
def simReq (k : Fin 5) (i : Fin (simUserCount k)) : ℕ :=
  match k.val, i.val with
  | 0, 0 => 2
  | 0, 1 => 1
  | 2, 0 => 3
  | 2, 1 => 1
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 2
  | 3, 3 => 1
  | _, _ => 0

/-- User valuations for the Section VII simulation network. -/
noncomputable def simVal (k : Fin 5) (i : Fin (simUserCount k)) : ℝ :=
  match k.val, i.val with
  | 0, 0 => 4 / 5
  | 0, 1 => 3 / 5
  | 2, 0 => 9 / 10
  | 2, 1 => 1 / 2
  | 3, 0 => 1
  | 3, 1 => 4 / 5
  | 3, 2 => 7 / 10
  | 3, 3 => 2 / 5
  | _, _ => 0

/-- Evaluation of `simReq` on concrete indices. -/
lemma simReq_apply (k : Fin 5) (i : Fin (simUserCount k)) :
    simReq k i =
      match k.val, i.val with
      | 0, 0 => 2
      | 0, 1 => 1
      | 2, 0 => 3
      | 2, 1 => 1
      | 3, 0 => 3
      | 3, 1 => 2
      | 3, 2 => 2
      | 3, 3 => 1
      | _, _ => 0 :=
  rfl

/-- Evaluation of `simVal` on concrete indices. -/
lemma simVal_apply (k : Fin 5) (i : Fin (simUserCount k)) :
    simVal k i =
      match k.val, i.val with
      | 0, 0 => 4 / 5
      | 0, 1 => 3 / 5
      | 2, 0 => 9 / 10
      | 2, 1 => 1 / 2
      | 3, 0 => 1
      | 3, 1 => 4 / 5
      | 3, 2 => 7 / 10
      | 3, 3 => 2 / 5
      | _, _ => 0 :=
  rfl

/-- Concrete 5-base-station, 10-VM MEC network matching the simulation setup in Section VII
(`(2, 0, 2, 4, 0)` users across the 5 base stations, requests in `{1, 2, 3}`, valuations in
`[0, 1]`). -/
noncomputable def sectionVISimNetwork : MECNetwork 5 where
  totalVMs := 10
  User k := Fin (simUserCount k)
  users _ := Finset.univ
  req := simReq
  val := simVal
  val_nonneg k i _ := by
    fin_cases k <;> fin_cases i <;> norm_num [simVal]
  val_le_one k i _ := by
    fin_cases k <;> fin_cases i <;> norm_num [simVal]

/-- Total VM supply of `sectionVISimNetwork` is `10`. -/
lemma sectionVISimNetwork_totalVMs : sectionVISimNetwork.totalVMs = 10 := rfl

/-- User set of `sectionVISimNetwork` at base station `k` is `Finset.univ`. -/
lemma sectionVISimNetwork_users (k : Fin 5) : sectionVISimNetwork.users k = Finset.univ := rfl

/-- Request count of `sectionVISimNetwork` at base station `k` and user `i`. -/
lemma sectionVISimNetwork_req (k : Fin 5) (i : sectionVISimNetwork.User k) :
    sectionVISimNetwork.req k i = simReq k i := rfl

/-- Valuation of `sectionVISimNetwork` at base station `k` and user `i`. -/
lemma sectionVISimNetwork_val (k : Fin 5) (i : sectionVISimNetwork.User k) :
    sectionVISimNetwork.val k i = simVal k i := rfl

/-- Concrete non-degenerate 3-base-station, 6-VM MEC network where every base station has at least
two active users with positive demands and distinct positive valuations in `(0, 1]`. -/
noncomputable def sampleMECNetwork : MECNetwork 3 where
  totalVMs := 6
  User _ := Fin 3
  users _ := Finset.univ
  req
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 2
    | ⟨0, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨2, _⟩ => 2
    | ⟨2, _⟩, ⟨0, _⟩ => 2
    | ⟨2, _⟩, ⟨1, _⟩ => 1
    | ⟨2, _⟩, ⟨2, _⟩ => 1
  val
    | ⟨0, _⟩, ⟨0, _⟩ => 9 / 10
    | ⟨0, _⟩, ⟨1, _⟩ => 7 / 10
    | ⟨0, _⟩, ⟨2, _⟩ => 2 / 5
    | ⟨1, _⟩, ⟨0, _⟩ => 4 / 5
    | ⟨1, _⟩, ⟨1, _⟩ => 3 / 5
    | ⟨1, _⟩, ⟨2, _⟩ => 3 / 10
    | ⟨2, _⟩, ⟨0, _⟩ => 1
    | ⟨2, _⟩, ⟨1, _⟩ => 3 / 4
    | ⟨2, _⟩, ⟨2, _⟩ => 1 / 2
  val_nonneg k i _ := by
    fin_cases k <;> fin_cases i <;> norm_num
  val_le_one k i _ := by
    fin_cases k <;> fin_cases i <;> norm_num

/-- Total VM supply of `sampleMECNetwork` is `6`. -/
lemma sampleMECNetwork_totalVMs : sampleMECNetwork.totalVMs = 6 := rfl

/-- User set of `sampleMECNetwork` at base station `k` is `Finset.univ`. -/
lemma sampleMECNetwork_users (k : Fin 3) : sampleMECNetwork.users k = Finset.univ := rfl

/-- Request count of `sampleMECNetwork` at base station `k` and user `i`. -/
lemma sampleMECNetwork_req (k : Fin 3) (i : sampleMECNetwork.User k) :
    sampleMECNetwork.req k i =
      match k, i with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨1, _⟩ => 2
      | ⟨0, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨2, _⟩ => 2
      | ⟨2, _⟩, ⟨0, _⟩ => 2
      | ⟨2, _⟩, ⟨1, _⟩ => 1
      | ⟨2, _⟩, ⟨2, _⟩ => 1 := by
  fin_cases k <;> fin_cases i <;> rfl

/-- Valuation of `sampleMECNetwork` at base station `k` and user `i`. -/
lemma sampleMECNetwork_val (k : Fin 3) (i : sampleMECNetwork.User k) :
    sampleMECNetwork.val k i =
      match k, i with
      | ⟨0, _⟩, ⟨0, _⟩ => 9 / 10
      | ⟨0, _⟩, ⟨1, _⟩ => 7 / 10
      | ⟨0, _⟩, ⟨2, _⟩ => 2 / 5
      | ⟨1, _⟩, ⟨0, _⟩ => 4 / 5
      | ⟨1, _⟩, ⟨1, _⟩ => 3 / 5
      | ⟨1, _⟩, ⟨2, _⟩ => 3 / 10
      | ⟨2, _⟩, ⟨0, _⟩ => 1
      | ⟨2, _⟩, ⟨1, _⟩ => 3 / 4
      | ⟨2, _⟩, ⟨2, _⟩ => 1 / 2 := by
  fin_cases k <;> fin_cases i <;> rfl

/-- Non-vacuity witness: `sectionVISimNetwork` achieves strictly positive optimal network revenue
`vpOptRev`. -/
theorem sectionVISimNetwork_vpOptRev_pos :
    0 < vpOptRev sectionVISimNetwork (by omega) ∧
      (vmConfigFinset 5 sectionVISimNetwork.totalVMs).Nonempty := by
  let v₀ : Fin 5 → ℕ := ![3, 0, 3, 4, 0]
  have hv₀ : v₀ ∈ vmConfigFinset 5 sectionVISimNetwork.totalVMs := by
    rw [mem_vmConfigFinset]
    simp [v₀, sectionVISimNetwork, Fin.sum_univ_five]
  let k₀ : Fin 5 := ⟨0, by omega⟩
  let i₀ : Fin (simUserCount k₀) := ⟨0, by decide⟩
  have hdem : (2 : ℝ) ≤ bsDemand (sectionVISimNetwork.users k₀)
      (sectionVISimNetwork.req k₀) (sectionVISimNetwork.val k₀) (4 / 5) := by
    rw [bsDemand_def]
    refine le_trans ?_ (Finset.single_le_sum
      (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀))
    have hval0 : sectionVISimNetwork.val k₀ i₀ = 4 / 5 := by
      simp [sectionVISimNetwork, simVal, k₀, i₀]
    have hreq0 : sectionVISimNetwork.req k₀ i₀ = 2 := by
      simp [sectionVISimNetwork, simReq, k₀, i₀]
    rw [hval0, hreq0]
    norm_num
  have hrev : 0 < bsRevenue (sectionVISimNetwork.users k₀)
      (sectionVISimNetwork.req k₀) (sectionVISimNetwork.val k₀) (v₀ k₀) (4 / 5) := by
    rw [bsRevenue_def]
    have hv0_k0 : (v₀ k₀ : ℝ) = 3 := by simp [v₀, k₀]
    rw [hv0_k0]
    have hmin : (2 : ℝ) ≤ min (bsDemand (sectionVISimNetwork.users k₀)
        (sectionVISimNetwork.req k₀) (sectionVISimNetwork.val k₀) (4 / 5)) 3 :=
      le_min hdem (by norm_num)
    exact mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hmin)
  have hnp : 0 < npOptRev sectionVISimNetwork v₀ := by
    rw [npOptRev_def]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun k : Fin 5 ↦ bsOptRev (sectionVISimNetwork.users k) (sectionVISimNetwork.req k)
        (sectionVISimNetwork.val k) (v₀ k))
      (fun k _ ↦ bsOptRev_nonneg _ _ _ _) (Finset.mem_univ k₀))
    exact hrev.trans_le (bsRevenue_le_bsOptRev _ _ _ _ _)
  exact ⟨hnp.trans_le (npOptRev_le_vpOptRev sectionVISimNetwork (by omega) hv₀), ⟨v₀, hv₀⟩⟩

end Papers.arxiv_2101_06129
