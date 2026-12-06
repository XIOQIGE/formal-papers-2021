module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.AffineHash
public import CslibFrontier.Foundations.Data.BitString.BlockPower
public import CslibFrontier.Foundations.Data.BitString.WordCount
public import CslibFrontier.Probability.BitString.AffineHash
public import CslibFrontier.Probability.BitString.AffineHash.Word
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial & Probabilistic Core for the Private-Coin Collapse Protocol

Reusable finite-counting inequalities and word-level affine-hash primitives supporting the
4-message private-coin interactive proof in `InteractiveCollapse.lean`:

* `bernoulli_step_pow_ge`: exact integer Bernoulli bound `2 ^ L * (K + u) ^ m ≤ (K + u + 1) ^ m`
  for `u < K` and `m ≥ 2 * K * L`.
* `chebyshev_iid_real` and `markov_iid_nat`: finite-product concentration inequalities on
  `Fin S → α`.
* `slbPowerTrial` / `slbPowerAmplified`: amplified Goldwasser–Sipser set lower bound verifier
  on a power set `S ^ k` with `2 * R` independent affine hashes, with completeness, soundness,
  and plain polynomial-time certificate.
* `productHash_collision_card_le` and `productHash_recover_card_le`: completeness (pairwise
  independence) and soundness (pigeonhole injectivity) for a single affine hash of a secret
  product tuple `W ∈ Ω`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.BitString Cslib.BitString.LinearHash Cslib.Probability
open Turing.MultiTapeTM

/-! ### Integer Bernoulli growth bound -/

/-- For `u < K` (so `K + u < 2 * K`), `(K + u + 1) ^ (2 * K) ≥ 2 * (K + u) ^ (2 * K)`. -/
theorem two_mul_pow_le_succ_pow {K u : ℕ} (hu : u < K) :
    2 * (K + u) ^ (2 * K) ≤ (K + u + 1) ^ (2 * K) := by
  have hbase : ∀ n : ℕ, (K + u) ^ n + n * (K + u) ^ (n - 1) ≤ (K + u + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel] at ih ⊢
        calc (K + u) ^ (n + 2) + (n + 2) * (K + u) ^ (n + 1)
            = (K + u) * ((K + u) ^ (n + 1) + (n + 1) * (K + u) ^ n) + (K + u) ^ (n + 1) := by
              ring
          _ ≤ (K + u) * (K + u + 1) ^ (n + 1) + (K + u + 1) ^ (n + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ ih)
                (Nat.pow_le_pow_left (Nat.le_succ _) (n + 1))
          _ = (K + u + 1) ^ (n + 2) := by ring
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · omega
  · have hpos : 1 ≤ 2 * K := by omega
    have h1 := hbase (2 * K)
    have h2 : (K + u) ^ (2 * K) ≤ 2 * K * (K + u) ^ (2 * K - 1) := by
      have hpow : (K + u) ^ (2 * K) = (K + u) * (K + u) ^ (2 * K - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hpow]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- Exact integer Bernoulli bound: if `u < K` and `2 * K * L ≤ m`, then
`2 ^ L * (K + u) ^ m ≤ (K + u + 1) ^ m`. -/
theorem bernoulli_step_pow_ge {K u L m : ℕ} (hu : u < K) (hm : 2 * K * L ≤ m) :
    2 ^ L * (K + u) ^ m ≤ (K + u + 1) ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hL : 2 ^ L * (K + u) ^ (2 * K * L) ≤ (K + u + 1) ^ (2 * K * L) := by
    calc 2 ^ L * (K + u) ^ (2 * K * L)
        = (2 * (K + u) ^ (2 * K)) ^ L := by rw [mul_pow, ← pow_mul]
      _ ≤ ((K + u + 1) ^ (2 * K)) ^ L := Nat.pow_le_pow_left (two_mul_pow_le_succ_pow hu) L
      _ = (K + u + 1) ^ (2 * K * L) := by rw [← pow_mul]
  calc 2 ^ L * (K + u) ^ (2 * K * L + r)
      = (2 ^ L * (K + u) ^ (2 * K * L)) * (K + u) ^ r := by rw [pow_add]; ring
    _ ≤ (K + u + 1) ^ (2 * K * L) * (K + u + 1) ^ r :=
        Nat.mul_le_mul hL (Nat.pow_le_pow_left (Nat.le_succ _) r)
    _ = (K + u + 1) ^ (2 * K * L + r) := (pow_add _ _ _).symm

/-! ### Finite-product Markov and Chebyshev bounds -/

/-- Finite-set Markov inequality in natural-number counts. -/
theorem card_filter_le_of_sum_le {α : Type*} [Fintype α] (f : α → ℕ) (t : ℕ) :
    t * #{a : α | t ≤ f a} ≤ ∑ a : α, f a := by
  calc t * #{a : α | t ≤ f a}
      = ∑ _a ∈ univ.filter (fun a : α => t ≤ f a), t := by simp [mul_comm]
    _ ≤ ∑ a ∈ univ.filter (fun a : α => t ≤ f a), f a :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ ≤ ∑ a : α, f a := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Sum of an i.i.d. coordinate sum over `Fin S → α`. -/
theorem sum_pi_sum_eq {α : Type*} [Fintype α] {S : ℕ} (f : α → ℝ) :
    ∑ ω : Fin S → α, (∑ i : Fin S, f (ω i)) =
      (S : ℝ) * (Fintype.card α : ℝ) ^ (S - 1) * (∑ a : α, f a) := by
  rcases S with _ | S
  · simp
  · rw [sum_comm]
    have hcoord : ∀ i : Fin (S + 1),
        ∑ ω : Fin (S + 1) → α, f (ω i) = (Fintype.card α : ℝ) ^ S * (∑ a : α, f a) := by
      intro i
      let e : (Fin (S + 1) → α) ≃ α × (Fin S → α) :=
        (Equiv.piCongrLeft' (fun _ => α) (Equiv.swap i 0)).symm.trans
          (Fin.consEquiv (fun _ => α)).symm
      have hswap : ∀ ω : Fin (S + 1) → α, (e ω).1 = ω i := by
        intro ω
        simp [e, Fin.consEquiv]
      calc ∑ ω : Fin (S + 1) → α, f (ω i)
          = ∑ ω : Fin (S + 1) → α, f (e ω).1 := by simp [hswap]
        _ = ∑ p : α × (Fin S → α), f p.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ a : α, ∑ _rest : Fin S → α, f a := Fintype.sum_prod_type _
        _ = (Fintype.card α : ℝ) ^ S * (∑ a : α, f a) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_sum]
    simp only [hcoord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.add_sub_cancel, mul_assoc]

/-- Sum of squared deviations of an i.i.d. sum over `Fin S → α` when `∑ a, g a = 0`. -/
theorem sum_pi_sq_sum_zero {α : Type*} [Fintype α] {S : ℕ} (g : α → ℝ)
    (hzero : ∑ a : α, g a = 0) :
    ∑ ω : Fin S → α, (∑ i : Fin S, g (ω i)) ^ 2 =
      (S : ℝ) * (Fintype.card α : ℝ) ^ (S - 1) * (∑ a : α, g a ^ 2) := by
  rcases S with _ | S
  · simp
  · have hexp : ∀ ω : Fin (S + 1) → α,
        (∑ i : Fin (S + 1), g (ω i)) ^ 2 =
          ∑ i : Fin (S + 1), ∑ j : Fin (S + 1), g (ω i) * g (ω j) := by
      intro ω
      rw [sq, sum_mul_sum]
    simp_rw [hexp]
    rw [sum_comm]
    have houter : ∀ i : Fin (S + 1),
        ∑ ω : Fin (S + 1) → α, ∑ j : Fin (S + 1), g (ω i) * g (ω j) =
          (Fintype.card α : ℝ) ^ S * (∑ a : α, g a ^ 2) := by
      intro i
      rw [sum_comm]
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
        let e : (Fin (S + 1) → α) ≃ α × (Fin S → α) :=
          (Equiv.piCongrLeft' (fun _ => α) (Equiv.swap i 0)).symm.trans
            (Fin.consEquiv (fun _ => α)).symm
        have hswap : ∀ ω : Fin (S + 1) → α, (e ω).1 = ω i := by
          intro ω; simp [e, Fin.consEquiv]
        calc ∑ ω : Fin (S + 1) → α, g (ω i) ^ 2
            = ∑ ω : Fin (S + 1) → α, g (e ω).1 ^ 2 := by simp [hswap]
          _ = ∑ p : α × (Fin S → α), g p.1 ^ 2 := Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = ∑ a : α, ∑ _rest : Fin S → α, g a ^ 2 := Fintype.sum_prod_type _
          _ = (Fintype.card α : ℝ) ^ S * (∑ a : α, g a ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_sum]
      · intro j _ hji
        let σ : Fin (S + 1) ≃ Fin (S + 1) := Equiv.swap j 0
        have hσj : σ j = 0 := Equiv.swap_apply_left j 0
        have hσi0 : σ i ≠ 0 := by
          intro h0
          exact hji (σ.injective (h0.trans hσj.symm)).symm
        let e1 : (Fin (S + 1) → α) ≃ α × (Fin S → α) :=
          (Equiv.piCongrLeft' (fun _ => α) σ).symm.trans (Fin.consEquiv (fun _ => α)).symm
        have he1j : ∀ ω : Fin (S + 1) → α, (e1 ω).1 = ω j := by
          intro ω
          simp [e1, Fin.consEquiv, σ]
        let i' : Fin S := (σ i).pred hσi0
        have he1i : ∀ ω : Fin (S + 1) → α, (e1 ω).2 i' = ω i := by
          intro ω
          simp [e1, Fin.consEquiv, Fin.tail, i', σ]
        calc ∑ ω : Fin (S + 1) → α, g (ω i) * g (ω j)
            = ∑ ω : Fin (S + 1) → α, g ((e1 ω).2 i') * g (e1 ω).1 := by
                simp [he1i, he1j]
          _ = ∑ p : α × (Fin S → α), g (p.2 i') * g p.1 :=
                Fintype.sum_equiv e1 _ _ (fun _ => rfl)
          _ = ∑ a : α, ∑ rest : Fin S → α, g (rest i') * g a := Fintype.sum_prod_type _
          _ = (∑ rest : Fin S → α, g (rest i')) * (∑ a : α, g a) := by
                simp_rw [← sum_mul, ← mul_sum]
          _ = 0 := by rw [hzero, mul_zero]
      · intro hi; exact absurd (mem_univ i) hi
    simp only [houter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.add_sub_cancel, mul_assoc]

/-- Finite-product Chebyshev inequality for `f : α → ℝ` bounded in `[0, M]` on `Fin S → α`.
Let `μ = (∑ a, f a) / |α|`. For any `ε > 0` and `S > 0`, the number of tuples `ω : Fin S → α`
with `|∑ i, f (ω i) - S * μ| ≥ S * ε` is at most `(M ^ 2 / (S * ε ^ 2)) * |α| ^ S`. -/
theorem chebyshev_iid_real {α : Type*} [Fintype α] [Nonempty α] {S : ℕ} (hS : 0 < S)
    (f : α → ℝ) (M : ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ M) {ε : ℝ} (hε : 0 < ε) :
    (#{ω : Fin S → α | (S : ℝ) * ε ≤ |(∑ i : Fin S, f (ω i)) -
        (S : ℝ) * ((∑ a : α, f a) / Fintype.card α)|} : ℝ) ≤
      M ^ 2 / ((S : ℝ) * ε ^ 2) * (Fintype.card α : ℝ) ^ S := by
  set N : ℝ := (Fintype.card α : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := α))
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  set μ : ℝ := (∑ a : α, f a) / N
  set g : α → ℝ := fun a => f a - μ
  have hμ_ge : 0 ≤ μ := div_nonneg (sum_nonneg fun a _ => (hf a).1) hNpos.le
  have hμ_le : μ ≤ M := by
    rw [div_le_iff₀ hNpos]
    calc ∑ a : α, f a ≤ ∑ _a : α, M := sum_le_sum fun a _ => (hf a).2
      _ = M * N := by simp [N, mul_comm]
  have hzero : ∑ a : α, g a = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    have hNeq : (Fintype.card α : ℝ) = N := rfl
    rw [hNeq]
    unfold μ
    field_simp
    ring
  have hg_sq : ∀ a, g a ^ 2 ≤ M ^ 2 := by
    intro a
    have h1 : -M ≤ g a := by dsimp [g]; linarith [(hf a).1, hμ_le]
    have h2 : g a ≤ M := by dsimp [g]; linarith [(hf a).2, hμ_ge]
    nlinarith
  have hvar : ∑ a : α, g a ^ 2 ≤ N * M ^ 2 := by
    calc ∑ a : α, g a ^ 2 ≤ ∑ _a : α, M ^ 2 := sum_le_sum fun a _ => hg_sq a
      _ = N * M ^ 2 := by simp [N]
  have hsum_sq : ∑ ω : Fin S → α, ((∑ i : Fin S, f (ω i)) - (S : ℝ) * μ) ^ 2 ≤
      (S : ℝ) * N ^ S * M ^ 2 := by
    have hrew : ∀ ω : Fin S → α,
        (∑ i : Fin S, f (ω i)) - (S : ℝ) * μ = ∑ i : Fin S, g (ω i) := by
      intro ω
      simp [g, sum_sub_distrib]
    simp_rw [hrew]
    rw [sum_pi_sq_sum_zero g hzero]
    have hpow : N ^ (S - 1) * N = N ^ S := by
      rw [← pow_succ, Nat.sub_add_cancel hS]
    calc (S : ℝ) * N ^ (S - 1) * (∑ a : α, g a ^ 2)
        ≤ (S : ℝ) * N ^ (S - 1) * (N * M ^ 2) := by gcongr
      _ = (S : ℝ) * (N ^ (S - 1) * N) * M ^ 2 := by ring
      _ = (S : ℝ) * N ^ S * M ^ 2 := by rw [hpow]
  set bad := univ.filter fun ω : Fin S → α =>
    (S : ℝ) * ε ≤ |(∑ i : Fin S, f (ω i)) - (S : ℝ) * μ|
  have hmark : ((S : ℝ) * ε) ^ 2 * (#bad : ℝ) ≤
      ∑ ω : Fin S → α, ((∑ i : Fin S, f (ω i)) - (S : ℝ) * μ) ^ 2 := by
    calc ((S : ℝ) * ε) ^ 2 * (#bad : ℝ)
        = ∑ _ω ∈ bad, ((S : ℝ) * ε) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ ω ∈ bad, ((∑ i : Fin S, f (ω i)) - (S : ℝ) * μ) ^ 2 := by
          refine sum_le_sum fun ω hω => ?_
          have hge : (S : ℝ) * ε ≤ |(∑ i : Fin S, f (ω i)) - (S : ℝ) * μ| := (mem_filter.mp hω).2
          have hpos : 0 ≤ (S : ℝ) * ε := by positivity
          have hsq : ((S : ℝ) * ε) ^ 2 ≤ |(∑ i : Fin S, f (ω i)) - (S : ℝ) * μ| ^ 2 :=
            sq_le_sq' (by linarith) hge
          simpa [sq_abs] using hsq
      _ ≤ ∑ ω : Fin S → α, ((∑ i : Fin S, f (ω i)) - (S : ℝ) * μ) ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hden : 0 < ((S : ℝ) * ε) ^ 2 := by positivity
  have hdiv : (#bad : ℝ) ≤ ((S : ℝ) * N ^ S * M ^ 2) / ((S : ℝ) * ε) ^ 2 := by
    rw [le_div_iff₀ hden, mul_comm]
    exact hmark.trans hsum_sq
  refine hdiv.trans_eq ?_
  field_simp

/-- Finite-product Markov inequality on `Fin S → α` for `f : α → ℕ`. -/
theorem markov_iid_nat {α : Type*} [Fintype α] {S : ℕ} (_hS : 0 < S) (f : α → ℕ) (t : ℕ) :
    t * #{ω : Fin S → α | t ≤ ∑ i : Fin S, f (ω i)} ≤
      S * (Fintype.card α) ^ (S - 1) * (∑ a : α, f a) := by
  have h1 := card_filter_le_of_sum_le (fun ω : Fin S → α => ∑ i : Fin S, f (ω i)) t
  have h2 : (∑ ω : Fin S → α, ∑ i : Fin S, f (ω i) : ℕ) =
      S * (Fintype.card α) ^ (S - 1) * (∑ a : α, f a) := by
    have hr := sum_pi_sum_eq (S := S) (fun a : α => (f a : ℝ))
    exact_mod_cast hr
  omega

/-! ### Amplified Set Lower Bound on Power Sets `S ^ k` -/

/-- A single trial of the power-set lower bound test: checks that a candidate `k`-block word
`cand` of width `D` has every block accepted by `memTest` and hashes to zero under an `m`-bit
affine hash with seed `seed`. -/
@[expose] def slbPowerTrial (k D m : ℕ) (memTest : List Bool → Bool)
    (seed cand : List Bool) : Bool :=
  (listRows k D cand).all memTest && hashZero m (k * D) seed cand

/-- Amplified power-set lower bound test: runs `2 * R` trials with fixed-slot hash seeds of
stride `seedStride` and witnesses of stride `witStride`, accepting iff strictly more than `R`
trials succeed (or immediately accepting if `m = 0` and at least one single witness passes). -/
@[expose] def slbPowerAmplified (R k D m seedStride witStride : ℕ)
    (memTest : List Bool → Bool) (seeds wits : List Bool) : Bool :=
  if m = 0 then
    memTest (listRow D 0 wits)
  else
    decide (R < ((List.range (2 * R)).filter fun i =>
      slbPowerTrial k D m memTest (listRow seedStride i seeds) (listRow witStride i wits)).length)

theorem slbPowerAmplified_eq (R k D m seedStride witStride : ℕ)
    (memTest : List Bool → Bool) (seeds wits : List Bool) :
    slbPowerAmplified R k D m seedStride witStride memTest seeds wits =
      if m = 0 then
        memTest (listRow D 0 wits)
      else
        decide (R < ((List.range (2 * R)).filter fun i =>
          slbPowerTrial k D m memTest
            (listRow seedStride i seeds) (listRow witStride i wits)).length) := rfl

/-- Plain polynomial-time certificate for `slbPowerTrial`. -/
theorem computableInPolyTime_slbPowerTrial {α : Type} {enc : α ↪ List Bool}
    {k D m : α → ℕ} {seed cand : α → List Bool} {memTest : α × List Bool → Bool}
    (hk : ComputableInPolyTime k enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hseed : ComputableInPolyTime seed enc encBits)
    (hcand : ComputableInPolyTime cand enc encBits)
    (hmem : ComputableInPolyTime memTest (encPair enc encBits) encBool) :
    ComputableInPolyTime
      (fun a => slbPowerTrial (k a) (D a) (m a) (fun w => memTest (a, w)) (seed a) (cand a))
      enc encBool := by
  have hrows := ComputableInPolyTime.bitsRowsWithInput hk hD hcand
  have hall := ComputableInPolyTime.allWith hmem ComputableInPolyTime.id' hrows
  have hhz := computableInPolyTime_hashZero hm (ComputableInPolyTime.unary_mul' hk hD) hseed hcand
  exact ComputableInPolyTime.bool_and' hall hhz

/-- Plain polynomial-time certificate for `slbPowerAmplified`. -/
theorem computableInPolyTime_slbPowerAmplified {α : Type} {enc : α ↪ List Bool}
    {R k D m seedStride witStride : α → ℕ} {seeds wits : α → List Bool}
    {memTest : α × List Bool → Bool}
    (hR : ComputableInPolyTime R enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hss : ComputableInPolyTime seedStride enc encUnary)
    (hws : ComputableInPolyTime witStride enc encUnary)
    (hseeds : ComputableInPolyTime seeds enc encBits)
    (hwits : ComputableInPolyTime wits enc encBits)
    (hmem : ComputableInPolyTime memTest (encPair enc encBits) encBool) :
    ComputableInPolyTime
      (fun a => slbPowerAmplified (R a) (k a) (D a) (m a) (seedStride a) (witStride a)
        (fun w => memTest (a, w)) (seeds a) (wits a))
      enc encBool := by
  have hcond : ComputableInPolyTime (fun a => decide (m a = 0)) enc encBool :=
    ComputableInPolyTime.unary_eq' hm (ComputableInPolyTime.const 0)
  have hzero : ComputableInPolyTime (fun a => memTest (a, listRow (D a) 0 (wits a)))
      enc encBool :=
    hmem.comp (ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.bitsRowWithInput hD (ComputableInPolyTime.const 0) hwits))
  have hrange : ComputableInPolyTime (fun a => List.range (2 * R a)) enc (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hR)
  have hfst := ComputableInPolyTime.fst enc encUnary
  have hsnd := ComputableInPolyTime.snd enc encUnary
  have htrial : ComputableInPolyTime
      (fun p : α × ℕ => slbPowerTrial (k p.1) (D p.1) (m p.1) (fun w => memTest (p.1, w))
        (listRow (seedStride p.1) p.2 (seeds p.1)) (listRow (witStride p.1) p.2 (wits p.1)))
      (encPair enc encUnary) encBool := by
    have hmem' : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => memTest (q.1.1, q.2))
        (encPair (encPair enc encUnary) encBits) encBool :=
      hmem.comp ((hfst.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    exact computableInPolyTime_slbPowerTrial (hk.comp hfst) (hD.comp hfst) (hm.comp hfst)
      (ComputableInPolyTime.bitsRowWithInput (hss.comp hfst) hsnd (hseeds.comp hfst))
      (ComputableInPolyTime.bitsRowWithInput (hws.comp hfst) hsnd (hwits.comp hfst)) hmem'
  have hcnt : ComputableInPolyTime
      (fun a => (List.range (2 * R a)).countP fun i =>
        slbPowerTrial (k a) (D a) (m a) (fun w => memTest (a, w))
          (listRow (seedStride a) i (seeds a)) (listRow (witStride a) i (wits a)))
      enc encUnary :=
    ComputableInPolyTime.countPWith htrial ComputableInPolyTime.id' hrange
  have hgt : ComputableInPolyTime
      (fun a => decide (R a < (List.range (2 * R a)).countP fun i =>
        slbPowerTrial (k a) (D a) (m a) (fun w => memTest (a, w))
          (listRow (seedStride a) i (seeds a)) (listRow (witStride a) i (wits a))))
      enc encBool :=
    ComputableInPolyTime.unary_lt' hR hcnt
  exact (ComputableInPolyTime.ite hcond hzero hgt).of_enc_eq fun a => by
    by_cases hm0 : m a = 0
    · simp [slbPowerAmplified, hm0]
    · simp only [slbPowerAmplified, hm0, ↓reduceIte, decide_false, Bool.false_eq_true,
        List.countP_eq_length_filter]

/-- `slbPowerTrial` depends on `cand` only through its `k * D`-bit view `ofList (k * D) cand`. -/
theorem slbPowerTrial_eq_ofList (k D m : ℕ) (memTest : List Bool → Bool) (seed cand : List Bool) :
    slbPowerTrial k D m memTest seed cand =
      slbPowerTrial k D m memTest seed (List.ofFn (BitString.ofList (k * D) cand)) := by
  have hrows : listRows k D cand = listRows k D (List.ofFn (BitString.ofList (k * D) cand)) := by
    rw [listRows_ofFn]
    unfold listRows
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hi : i < k := by simpa using hi1
    change listRow D i cand = List.ofFn (BitString.block (BitString.ofList (k * D) cand) ⟨i, hi⟩)
    rw [listRow_eq_ofFn D ⟨i, hi⟩ cand]
  have hhz : hashZero m (k * D) seed cand =
      hashZero m (k * D) seed (List.ofFn (BitString.ofList (k * D) cand)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [hashZero_eq_true_iff, ofList_ofFn]
  simp only [slbPowerTrial, hrows, hhz]

/-- Exact characterization of when a witness `cand` passes `slbPowerTrial` on a seed `seed`. -/
theorem exists_slbPowerTrial_iff {k D m : ℕ} (memTest : List Bool → Bool) (seed : List Bool) :
    (∃ cand : BitString (k * D), slbPowerTrial k D m memTest seed (List.ofFn cand) = true) ↔
      (0 : BitString m) ∈ (BitString.blockPower (univ.filter fun w : BitString D =>
        memTest (List.ofFn w) = true) k).image
        (LinearHash.affineHash (unpackAffineSeed m (k * D) seed)) := by
  simp only [slbPowerTrial, Bool.and_eq_true, List.all_eq_true, hashZero_eq_true_iff,
    ofList_ofFn, mem_image, BitString.mem_blockPower, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨cand, hall, h0⟩
    refine ⟨cand, fun i => ?_, h0⟩
    have hmem : List.ofFn (BitString.block cand i) ∈ listRows k D (List.ofFn cand) := by
      rw [listRows_ofFn, List.mem_ofFn]
      exact ⟨i, rfl⟩
    exact hall _ hmem
  · rintro ⟨cand, hblocks, h0⟩
    refine ⟨cand, ?_, h0⟩
    intro row hrow
    rw [listRows_ofFn, List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    exact hblocks i

private theorem unpackAffineSeed_take_prefix (m n : ℕ) (word : List Bool) :
    unpackAffineSeed m n (word.take (m * n + m)) = unpackAffineSeed m n word := by
  apply Prod.ext
  · funext i
    apply List.ofFn_injective
    rw [ofFn_unpackAffineSeed_fst, ofFn_unpackAffineSeed_fst, List.take_take,
      Nat.min_eq_left (Nat.le_add_right _ _)]
  · apply List.ofFn_injective
    rw [ofFn_unpackAffineSeed_snd, ofFn_unpackAffineSeed_snd, listRow_zero, listRow_zero]
    congr 1
    ext j
    simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hlt : m * n + j.val < m * n + m := Nat.add_lt_add_left j.isLt (m * n)
    rw [List.getElem?_take_of_lt hlt]

private theorem ofList_ofList_prefix {a b : ℕ} (hab : a ≤ b) (cand : BitString a) :
    BitString.ofList a (List.ofFn (BitString.ofList b (List.ofFn cand))) = cand := by
  ext j
  have hlt : j.val < b := lt_of_lt_of_le j.isLt hab
  simp [BitString.ofList, List.getD_eq_getElem?_getD, hlt, j.isLt]

private theorem ofFn_fin_val (n : ℕ) : (List.ofFn fun i : Fin n => i.val) = List.range n := by
  refine List.ext_getElem (by simp) fun i hi1 _ => ?_
  simp

/-- Completeness of `slbPowerAmplified`: if `S = {w : BitString D | memTest w = true}` satisfies
`4 * 2 ^ m ≤ #S ^ k` with `0 < m`, `m * (k * D) + m ≤ seedStride`, `k * D ≤ witStride`, and
`R = 6 * e`, then at most a `2 ^ (-e)` fraction of `(2 * R * seedStride)`-bit seed tapes fail
to admit a `(2 * R * witStride)`-bit witness tape accepted by `slbPowerAmplified`. -/
theorem slbPowerAmplified_completeness {e R k D m seedStride witStride : ℕ}
    (hR : R = 6 * e) (hm : 0 < m)
    (hss : m * (k * D) + m ≤ seedStride) (hws : k * D ≤ witStride)
    (memTest : List Bool → Bool)
    (hS : 4 * 2 ^ m ≤ (#(univ.filter fun w : BitString D => memTest (List.ofFn w) = true)) ^ k) :
    2 ^ e * #{seeds : BitString (2 * R * seedStride) |
        ¬ ∃ wits : BitString (2 * R * witStride),
          slbPowerAmplified R k D m seedStride witStride memTest
            (List.ofFn seeds) (List.ofFn wits) = true} ≤
      2 ^ (2 * R * seedStride) := by
  set S : Finset (BitString D) := univ.filter fun w : BitString D => memTest (List.ofFn w) = true
  set Sk : Finset (BitString (k * D)) := BitString.blockPower S k
  have hSk_card : 4 * Fintype.card (BitString m) ≤ #Sk := by
    rw [BitString.card_blockPower, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact hS
  set hit : BitString seedStride → Prop := fun s =>
    (0 : BitString m) ∈ Sk.image (LinearHash.affineHash (unpackAffineSeed m (k * D) (List.ofFn s)))
  have hhit_ge : 2 * 2 ^ seedStride ≤ 3 * #{s : BitString seedStride | hit s} := by
    have hmiss_raw : 4 * #{r : BitString (m * (k * D) + m) |
        (0 : BitString m) ∉ Sk.image (LinearHash.affineHash (affineSeedEquiv m (k * D) r))} ≤
        2 ^ (m * (k * D) + m) := by
      have hpi := (isPairwiseIndependentHash_affineHash m (k * D)).comp_seedEquiv
        (affineSeedEquiv m (k * D))
      simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
        hpi.four_mul_card_filter_notMem_image_le hSk_card 0
    have hmiss_pad : 4 * #{s : BitString seedStride | ¬ hit s} ≤ 2 ^ seedStride := by
      have htake : ∀ s : BitString seedStride,
          (¬ hit s) ↔ (0 : BitString m) ∉ Sk.image
            (LinearHash.affineHash
              (unpackAffineSeed m (k * D) ((List.ofFn s).take (m * (k * D) + m)))) := by
        intro s
        simp only [hit, unpackAffineSeed_take_prefix]
      simp_rw [htake]
      rw [BitString.card_filter_take hss (fun u =>
        (0 : BitString m) ∉ Sk.image (LinearHash.affineHash (unpackAffineSeed m (k * D) u)))]
      have hpow : 2 ^ seedStride =
          2 ^ (seedStride - (m * (k * D) + m)) * 2 ^ (m * (k * D) + m) := by
        rw [← pow_add, Nat.sub_add_cancel hss]
      rw [hpow]
      simp_rw [← affineSeedEquiv_apply]
      calc 4 * (2 ^ (seedStride - (m * (k * D) + m)) *
              #{r : BitString (m * (k * D) + m) | (0 : BitString m) ∉
                Sk.image (LinearHash.affineHash (affineSeedEquiv m (k * D) r))})
          = 2 ^ (seedStride - (m * (k * D) + m)) *
              (4 * #{r : BitString (m * (k * D) + m) | (0 : BitString m) ∉
                Sk.image (LinearHash.affineHash (affineSeedEquiv m (k * D) r))}) := by ring
        _ ≤ 2 ^ (seedStride - (m * (k * D) + m)) * 2 ^ (m * (k * D) + m) :=
            Nat.mul_le_mul_left _ hmiss_raw
    exact BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le hit hmiss_pad
  have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le hR hit hhit_ge
  refine Nat.le_trans (Nat.mul_le_mul_left _ (card_le_card fun seeds hseeds => ?_)) hmaj
  rw [mem_filter] at hseeds ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hgt
  push Not at hgt
  apply hseeds.2
  have hex : ∀ i : Fin (2 * R), ∃ w : BitString witStride,
      hit (BitString.block seeds i) →
        slbPowerTrial k D m memTest (List.ofFn (BitString.block seeds i)) (List.ofFn w) = true := by
    intro i
    by_cases hi : hit (BitString.block seeds i)
    · obtain ⟨cand, hcand⟩ := (exists_slbPowerTrial_iff memTest _).mpr hi
      refine ⟨BitString.ofList witStride (List.ofFn cand), fun _ => ?_⟩
      rw [slbPowerTrial_eq_ofList, ofList_ofList_prefix hws cand]
      exact hcand
    · exact ⟨fun _ => false, fun h => absurd h hi⟩
  choose f hf using hex
  refine ⟨BitString.blocksEquiv.symm f, ?_⟩
  simp only [slbPowerAmplified, hm.ne', ↓reduceIte, decide_eq_true_eq]
  have hcard_le : #{i : Fin (2 * R) | hit (BitString.block seeds i)} ≤
      ((List.range (2 * R)).filter fun i =>
        slbPowerTrial k D m memTest (listRow seedStride i (List.ofFn seeds))
          (listRow witStride i (List.ofFn (BitString.blocksEquiv.symm f)))).length := by
    have hcount : ((List.range (2 * R)).filter fun i =>
        slbPowerTrial k D m memTest (listRow seedStride i (List.ofFn seeds))
          (listRow witStride i (List.ofFn (BitString.blocksEquiv.symm f)))).length =
        #{i : Fin (2 * R) | slbPowerTrial k D m memTest
          (List.ofFn (BitString.block seeds i)) (List.ofFn (f i)) = true} := by
      rw [← List.countP_eq_length_filter, ← ofFn_fin_val, List.countP_ofFn]
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      have hsr : listRow seedStride i.val (List.ofFn seeds) =
          List.ofFn (BitString.block seeds i) := by
        rw [listRow_eq_ofFn seedStride i (List.ofFn seeds), BitString.ofList_ofFn]
      have hwr : listRow witStride i.val (List.ofFn (BitString.blocksEquiv.symm f)) =
          List.ofFn (f i) := by
        rw [listRow_eq_ofFn witStride i (List.ofFn (BitString.blocksEquiv.symm f)),
          BitString.ofList_ofFn, BitString.block_blocksEquiv_symm]
      rw [hsr, hwr]
    rw [hcount]
    exact card_le_card fun i hi => by
      rw [mem_filter] at hi ⊢
      exact ⟨mem_univ _, hf i hi.2⟩
  omega

/-- Soundness of `slbPowerAmplified`: if `S = {w : BitString D | memTest w = true}` satisfies
`4 * #S ^ k ≤ 2 ^ m` with `0 < m`, `m * (k * D) + m ≤ seedStride`, and `R = 6 * e`, then at most
a `2 ^ (-e)` fraction of `(2 * R * seedStride)`-bit seed tapes admit ANY witness string `wits`
accepted by `slbPowerAmplified`. -/
theorem slbPowerAmplified_soundness {e R k D m seedStride witStride : ℕ}
    (hR : R = 6 * e) (hm : 0 < m)
    (hss : m * (k * D) + m ≤ seedStride)
    (memTest : List Bool → Bool)
    (hS : 4 * (#(univ.filter fun w : BitString D => memTest (List.ofFn w) = true)) ^ k ≤ 2 ^ m) :
    let _ := Classical.decPred fun seeds : BitString (2 * R * seedStride) =>
      ∃ wits : List Bool,
        slbPowerAmplified R k D m seedStride witStride memTest (List.ofFn seeds) wits = true
    2 ^ e * #{seeds : BitString (2 * R * seedStride) |
        ∃ wits : List Bool,
          slbPowerAmplified R k D m seedStride witStride memTest
            (List.ofFn seeds) wits = true} ≤
      2 ^ (2 * R * seedStride) := by
  classical
  set S : Finset (BitString D) := univ.filter fun w : BitString D => memTest (List.ofFn w) = true
  set Sk : Finset (BitString (k * D)) := BitString.blockPower S k
  have hSk_card : 4 * #Sk ≤ Fintype.card (BitString m) := by
    rw [BitString.card_blockPower, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact hS
  set miss : BitString seedStride → Prop := fun s =>
    (0 : BitString m) ∉ Sk.image (LinearHash.affineHash (unpackAffineSeed m (k * D) (List.ofFn s)))
  have hmiss_ge : 2 * 2 ^ seedStride ≤ 3 * #{s : BitString seedStride | miss s} := by
    have hhit_raw : 4 * #{r : BitString (m * (k * D) + m) |
        (0 : BitString m) ∈ Sk.image (LinearHash.affineHash (affineSeedEquiv m (k * D) r))} ≤
        2 ^ (m * (k * D) + m) := by
      have hpi := (isPairwiseIndependentHash_affineHash m (k * D)).comp_seedEquiv
        (affineSeedEquiv m (k * D))
      simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
        hpi.four_mul_card_filter_mem_image_le hSk_card 0
    have hhit_pad : 4 * #{s : BitString seedStride | ¬ miss s} ≤ 2 ^ seedStride := by
      have htake : ∀ s : BitString seedStride,
          (¬ miss s) ↔ (0 : BitString m) ∈ Sk.image
            (LinearHash.affineHash
              (unpackAffineSeed m (k * D) ((List.ofFn s).take (m * (k * D) + m)))) := by
        intro s
        simp only [miss, not_not, unpackAffineSeed_take_prefix]
      simp_rw [htake]
      rw [BitString.card_filter_take hss (fun u =>
        (0 : BitString m) ∈ Sk.image (LinearHash.affineHash (unpackAffineSeed m (k * D) u)))]
      have hpow : 2 ^ seedStride =
          2 ^ (seedStride - (m * (k * D) + m)) * 2 ^ (m * (k * D) + m) := by
        rw [← pow_add, Nat.sub_add_cancel hss]
      rw [hpow]
      simp_rw [← affineSeedEquiv_apply]
      calc 4 * (2 ^ (seedStride - (m * (k * D) + m)) *
              #{r : BitString (m * (k * D) + m) | (0 : BitString m) ∈
                Sk.image (LinearHash.affineHash (affineSeedEquiv m (k * D) r))})
          = 2 ^ (seedStride - (m * (k * D) + m)) *
              (4 * #{r : BitString (m * (k * D) + m) | (0 : BitString m) ∈
                Sk.image (LinearHash.affineHash (affineSeedEquiv m (k * D) r))}) := by ring
        _ ≤ 2 ^ (seedStride - (m * (k * D) + m)) * 2 ^ (m * (k * D) + m) :=
            Nat.mul_le_mul_left _ hhit_raw
    exact BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le miss hhit_pad
  have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le hR miss hmiss_ge
  refine Nat.le_trans (Nat.mul_le_mul_left _ (card_le_card fun seeds hseeds => ?_)) hmaj
  rw [mem_filter] at hseeds ⊢
  refine ⟨mem_univ _, ?_⟩
  obtain ⟨wits, hwits⟩ := hseeds.2
  simp only [slbPowerAmplified, hm.ne', ↓reduceIte, decide_eq_true_eq] at hwits
  have hhit_le : ((List.range (2 * R)).filter fun i =>
      slbPowerTrial k D m memTest (listRow seedStride i (List.ofFn seeds))
        (listRow witStride i wits)).length ≤
      #{i : Fin (2 * R) | ¬ miss (BitString.block seeds i)} := by
    rw [← List.countP_eq_length_filter, ← ofFn_fin_val, List.countP_ofFn]
    refine card_le_card fun i hi => ?_
    rw [mem_filter] at hi ⊢
    refine ⟨mem_univ _, ?_⟩
    have hsr : listRow seedStride i.val (List.ofFn seeds) =
        List.ofFn (BitString.block seeds i) := by
      rw [listRow_eq_ofFn seedStride i (List.ofFn seeds), BitString.ofList_ofFn]
    have htr : slbPowerTrial k D m memTest (List.ofFn (BitString.block seeds i))
        (List.ofFn (BitString.ofList (k * D) (listRow witStride i.val wits))) = true := by
      rw [← slbPowerTrial_eq_ofList, ← hsr]
      exact hi.2
    have hmem := (exists_slbPowerTrial_iff memTest (List.ofFn (BitString.block seeds i))).mp
      ⟨BitString.ofList (k * D) (listRow witStride i.val wits), htr⟩
    simp only [miss, not_not]
    exact hmem
  have hsum : #{i : Fin (2 * R) | miss (BitString.block seeds i)} +
      #{i : Fin (2 * R) | ¬ miss (BitString.block seeds i)} = 2 * R := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  omega

/-! ### Single Product Affine Hash (Completeness & Soundness) -/

/-- Completeness for a single pairwise-independent affine hash on a set `Ω ⊆ BitString L`:
for a fixed `W ∈ Ω`, the fraction of affine hash seeds of length `M * L + M` for which some
other `W' ∈ Ω \ {W}` collides with `W` is at most `#Ω / 2 ^ M`. -/
theorem productHash_collision_card_le {L M : ℕ} (Ω : Finset (BitString L)) (W : BitString L) :
    2 ^ M * #{r : BitString (M * L + M) |
        ∃ W' ∈ Ω, W' ≠ W ∧
          LinearHash.affineHash (affineSeedEquiv M L r) W' =
            LinearHash.affineHash (affineSeedEquiv M L r) W} ≤
      #Ω * 2 ^ (M * L + M) := by
  have hpi := (isPairwiseIndependentHash_affineHash M L).comp_seedEquiv (affineSeedEquiv M L)
  have hunion : #{r : BitString (M * L + M) |
        ∃ W' ∈ Ω, W' ≠ W ∧
          LinearHash.affineHash (affineSeedEquiv M L r) W' =
            LinearHash.affineHash (affineSeedEquiv M L r) W} ≤
      ∑ W' ∈ Ω.erase W, #{r : BitString (M * L + M) |
        LinearHash.affineHash (affineSeedEquiv M L r) W' =
          LinearHash.affineHash (affineSeedEquiv M L r) W} := by
    calc #{r : BitString (M * L + M) |
            ∃ W' ∈ Ω, W' ≠ W ∧
              LinearHash.affineHash (affineSeedEquiv M L r) W' =
                LinearHash.affineHash (affineSeedEquiv M L r) W}
        ≤ #(Ω.erase W |>.biUnion fun W' => univ.filter fun r : BitString (M * L + M) =>
            LinearHash.affineHash (affineSeedEquiv M L r) W' =
              LinearHash.affineHash (affineSeedEquiv M L r) W) := by
          refine card_le_card fun r hr => ?_
          rw [mem_filter] at hr
          obtain ⟨W', hW'Ω, hne, heq⟩ := hr.2
          exact mem_biUnion.mpr ⟨W', mem_erase.mpr ⟨hne, hW'Ω⟩, mem_filter.mpr ⟨mem_univ _, heq⟩⟩
      _ ≤ ∑ W' ∈ Ω.erase W, #{r : BitString (M * L + M) |
            LinearHash.affineHash (affineSeedEquiv M L r) W' =
              LinearHash.affineHash (affineSeedEquiv M L r) W} :=
          card_biUnion_le
  have hpair : ∀ W' ∈ Ω.erase W,
      2 ^ M * #{r : BitString (M * L + M) |
        LinearHash.affineHash (affineSeedEquiv M L r) W' =
          LinearHash.affineHash (affineSeedEquiv M L r) W} =
        2 ^ (M * L + M) := by
    intro W' hW'
    have hne : W' ≠ W := (mem_erase.mp hW').1
    have hsplit : #{r : BitString (M * L + M) |
          LinearHash.affineHash (affineSeedEquiv M L r) W' =
            LinearHash.affineHash (affineSeedEquiv M L r) W} =
        ∑ y : BitString M, #{r : BitString (M * L + M) |
          LinearHash.affineHash (affineSeedEquiv M L r) W' = y ∧
            LinearHash.affineHash (affineSeedEquiv M L r) W = y} := by
      rw [← card_biUnion]
      · congr 1
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨fun h => ⟨LinearHash.affineHash (affineSeedEquiv M L r) W, h, rfl⟩,
          fun ⟨y, h1, h2⟩ => h1.trans h2.symm⟩
      · intro y₁ _ y₂ _ hne_y
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rw [mem_filter] at hr1 hr2
        exact hne_y (hr1.2.2.symm.trans hr2.2.2)
    have heach : ∀ y : BitString M,
        2 ^ (2 * M) * #{r : BitString (M * L + M) |
          LinearHash.affineHash (affineSeedEquiv M L r) W' = y ∧
            LinearHash.affineHash (affineSeedEquiv M L r) W = y} = 2 ^ (M * L + M) := by
      intro y
      have hd := hpi.dens_filter_apply_eq_and_apply_eq hne y y
      rw [dens_eq_card_div_card] at hd
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hd
      have hpos1 : (0 : ℚ≥0) < (2 ^ (M * L + M) : ℕ) := by positivity
      have hpos2 : (0 : ℚ≥0) < ((2 ^ M : ℕ) : ℚ≥0) ^ 2 := by positivity
      have hmul : (#{r : BitString (M * L + M) |
            LinearHash.affineHash (affineSeedEquiv M L r) W' = y ∧
              LinearHash.affineHash (affineSeedEquiv M L r) W = y} : ℚ≥0) *
            ((2 ^ M : ℕ) : ℚ≥0) ^ 2 =
          (2 ^ (M * L + M) : ℕ) := by
        rw [div_eq_iff hpos1.ne'] at hd
        have := congrArg (fun q : ℚ≥0 => q * ((2 ^ M : ℕ) : ℚ≥0) ^ 2) hd
        rw [mul_right_comm, inv_mul_cancel₀ hpos2.ne', one_mul] at this
        exact this
      have hnat : #{r : BitString (M * L + M) |
            LinearHash.affineHash (affineSeedEquiv M L r) W' = y ∧
              LinearHash.affineHash (affineSeedEquiv M L r) W = y} * (2 ^ M) ^ 2 =
          2 ^ (M * L + M) := by
        exact_mod_cast hmul
      rw [← pow_mul, mul_comm M 2, mul_comm] at hnat
      exact hnat
    have hsum_eq : 2 ^ (2 * M) * #{r : BitString (M * L + M) |
          LinearHash.affineHash (affineSeedEquiv M L r) W' =
            LinearHash.affineHash (affineSeedEquiv M L r) W} =
        2 ^ M * 2 ^ (M * L + M) := by
      rw [hsplit, mul_sum]
      simp_rw [heach]
      simp [Fintype.card_fin, Fintype.card_bool]
    have h2M : 2 ^ (2 * M) = 2 ^ M * 2 ^ M := by rw [← pow_add, two_mul]
    rw [h2M, mul_assoc] at hsum_eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ M) hsum_eq
  calc 2 ^ M * #{r : BitString (M * L + M) |
          ∃ W' ∈ Ω, W' ≠ W ∧
            LinearHash.affineHash (affineSeedEquiv M L r) W' =
              LinearHash.affineHash (affineSeedEquiv M L r) W}
      ≤ 2 ^ M * ∑ W' ∈ Ω.erase W, #{r : BitString (M * L + M) |
          LinearHash.affineHash (affineSeedEquiv M L r) W' =
            LinearHash.affineHash (affineSeedEquiv M L r) W} :=
        Nat.mul_le_mul_left _ hunion
    _ = ∑ W' ∈ Ω.erase W, 2 ^ M * #{r : BitString (M * L + M) |
          LinearHash.affineHash (affineSeedEquiv M L r) W' =
            LinearHash.affineHash (affineSeedEquiv M L r) W} :=
        mul_sum _ _ _
    _ = #(Ω.erase W) * 2 ^ (M * L + M) := by
        rw [sum_congr rfl hpair, sum_const, smul_eq_mul]
    _ ≤ #Ω * 2 ^ (M * L + M) := Nat.mul_le_mul_right _ (card_erase_le)

/-- Soundness for any deterministic recovery map `recov : BitString M → BitString L` given an
`M`-bit hash value `h W`: at most `2 ^ M` elements `W ∈ Ω` can satisfy `recov (h W) = W`. -/
theorem productHash_recover_card_le {L M : ℕ} (Ω : Finset (BitString L))
    (h : BitString L → BitString M) (recov : BitString M → BitString L) :
    #{W ∈ Ω | recov (h W) = W} ≤ 2 ^ M := by
  have hinj : Set.InjOn h (Ω.filter fun W => recov (h W) = W : Set (BitString L)) := by
    intro W₁ h₁ W₂ h₂ heq
    simp only [mem_coe, mem_filter] at h₁ h₂
    rw [← h₁.2, heq, h₂.2]
  calc #{W ∈ Ω | recov (h W) = W}
      ≤ #(univ : Finset (BitString M)) :=
        card_le_card_of_injOn h (fun _ _ => mem_univ _) hinj
    _ = 2 ^ M := by simp [Fintype.card_fin, Fintype.card_bool]

end Papers.lipics_itcs_2021_29
