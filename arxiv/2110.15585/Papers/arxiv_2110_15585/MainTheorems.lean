module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucien Lapierre, Petr Lisonek,
   "Non-existence results for vectorial bent functions with Dillon exponent", arXiv:2110.15585
   (v1), https://arxiv.org/abs/2110.15585. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15585.Background
public import Papers.arxiv_2110_15585.PolynomialSystem

import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-!
# Main Non-Existence and Coefficient-Characterization Theorems

This module formalizes the main results of Section 2 of `arXiv:2110.15585v1` (*Non-existence
results for vectorial bent functions with Dillon exponent* by Lucien Lapierre and Petr Lisoněk).
All declarations reside in `namespace Papers.arxiv_2110_15585` and are proved under standard
Lean axioms.

## Main declarations

- `two_pow_three_mul_sub_one_eq_mul`, `two_pow_three_mul_sub_one_div`,
  `two_pow_two_mul_add_two_pow_add_one_eq`, `two_pow_sub_one_dvd_three_mul`,
  `coprime_three_two_pow_sub_one_of_odd`, `pow_two_pow_sub_one_eq_one_and_mem_range_of_odd`:
  cyclic primitive-element argument showing that for a degree-$3$ extension $M / K$ of odd binary
  degree $k = [K : \mathbb{F}_2]$, any $a \in M^\times$ satisfying $a^{2^k - 1} \in K$ must
  satisfy $a^{2^k - 1} = 1$ and $a \in K$.
- `not_isBent_dillonMonomial_three_mul_odd_of_mem_subfield`,
  `not_isBent_dillonMonomial_three_mul_odd`,
  `not_isBent_dillonMonomial_three_mul_odd_galoisField`: non-existence of vectorial bent Dillon
  monomials $x \mapsto \mathrm{Tr}_{L/K}(a x^{2^{3k} - 1})$ from $\mathbb{F}_{2^{6k}}$ to
  $\mathbb{F}_{2^k}$ for odd $k \ge 3$.
- `pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_isBent`,
  `pow_two_pow_sub_one_mem_subfield_and_cube_eq_one_of_isBent`,
  `pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_isBent_galoisField`: necessary condition
  $a^{3(2^k - 1)} + 1 = 0$ (equivalently $a^{2^k - 1} \in K$ is a cube root of unity) for even
  $k = [K : \mathbb{F}_2]$ and $a \in \mathbb{F}_{2^{3k}}^\times$.
- `nonvacuity_thm_6k_k_odd_three`, `nonvacuity_thm_4mtom_four`: joint-hypothesis non-vacuity
  witnesses on concrete `GaloisField` towers.
-/

public section

namespace Papers.arxiv_2110_15585

open FiniteField

/-! ### 1. Cyclic Primitive-Element Step for Odd Degree $k$ -/

section CyclicStep

/-- Factorization $2^{3k} - 1 = (2^k - 1)(2^{2k} + 2^k + 1)$ in `ℕ`. -/
theorem two_pow_three_mul_sub_one_eq_mul (k : ℕ) :
    2 ^ (3 * k) - 1 = (2 ^ k - 1) * (2 ^ (2 * k) + 2 ^ k + 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h3 : 1 ≤ (2 ^ k) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hpow2k : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
  have hpow3k : 2 ^ (3 * k) = (2 ^ k) ^ 3 := by rw [← pow_mul, mul_comm 3 k]
  rw [hpow2k, hpow3k]
  zify [h1, h3]
  ring

/-- Quotient identity $(2^{3k} - 1) / (2^k - 1) = 2^{2k} + 2^k + 1$ for $1 \le k$. -/
theorem two_pow_three_mul_sub_one_div {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ (3 * k) - 1) / (2 ^ k - 1) = 2 ^ (2 * k) + 2 ^ k + 1 := by
  have h2 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [two_pow_three_mul_sub_one_eq_mul k, Nat.mul_div_cancel_left _ (by omega)]

/-- Quotient remainder decomposition $2^{2k} + 2^k + 1 = (2^k + 2)(2^k - 1) + 3$ for
$1 \le k$. -/
theorem two_pow_two_mul_add_two_pow_add_one_eq {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k) + 2 ^ k + 1 = (2 ^ k + 2) * (2 ^ k - 1) + 3 := by
  have h2 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hpow2k : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
  rw [hpow2k]
  zify [show 1 ≤ 2 ^ k by omega]
  ring

/-- From $(2^k - 1) \mid s (2^{2k} + 2^k + 1)$ ($1 \le k$), deduce $(2^k - 1) \mid 3 s$. -/
theorem two_pow_sub_one_dvd_three_mul {k s : ℕ} (hk : 1 ≤ k)
    (hdvd : 2 ^ k - 1 ∣ s * (2 ^ (2 * k) + 2 ^ k + 1)) :
    2 ^ k - 1 ∣ 3 * s := by
  rw [two_pow_two_mul_add_two_pow_add_one_eq hk, mul_add, mul_comm s 3] at hdvd
  have hleft : 2 ^ k - 1 ∣ s * ((2 ^ k + 2) * (2 ^ k - 1)) := by
    rw [← mul_assoc]
    exact dvd_mul_left _ _
  exact (Nat.dvd_add_right hleft).mp hdvd

/-- Whenever $k$ is odd, $\gcd(3, 2^k - 1) = 1$. -/
theorem coprime_three_two_pow_sub_one_of_odd {k : ℕ} (hk : Odd k) :
    Nat.Coprime 3 (2 ^ k - 1) := by
  rcases hk with ⟨r, rfl⟩
  have h4 : 4 ≡ 1 [MOD 3] := by decide
  have h4r : 4 ^ r ≡ 1 [MOD 3] := by simpa using h4.pow r
  have hpow : 2 ^ (2 * r + 1) ≡ 2 [MOD 3] := by
    rw [pow_add, pow_one, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm]
    simpa using (Nat.ModEq.refl 2).mul h4r
  have hpos : 1 ≤ 2 ^ (2 * r + 1) := Nat.one_le_two_pow
  have hnot : ¬ 3 ∣ 2 ^ (2 * r + 1) - 1 := by
    intro hdvd
    have hsub : 2 ^ (2 * r + 1) - 1 ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have hadd := hsub.add_right 1
    rw [Nat.sub_add_cancel hpos, zero_add] at hadd
    have h12 : 1 ≡ 2 [MOD 3] := hadd.symm.trans hpow
    have hval : 1 % 3 = 2 % 3 := h12
    revert hval
    decide
  exact Nat.prime_three.coprime_iff_not_dvd.mpr hnot

private lemma exists_nat_pow_eq_of_mem_zpowers {G : Type*} [Group G] {α : G}
    (hord : 0 < orderOf α) {u : G} (hu : u ∈ Subgroup.zpowers α) :
    ∃ j : ℕ, α ^ j = u := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  let N : ℕ := orderOf α
  have hN_pos : (0 : ℤ) < N := Int.natCast_pos.mpr hord
  let r : ℤ := n % (N : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg n (ne_of_gt hN_pos)
  refine ⟨r.toNat, ?_⟩
  have hdiv : (N : ℤ) * (n / (N : ℤ)) + r = n := Int.mul_ediv_add_emod n (N : ℤ)
  have hpowN : α ^ (N : ℤ) = 1 := by
    rw [zpow_natCast]
    exact pow_orderOf_eq_one α
  calc
    α ^ r.toNat = α ^ (r.toNat : ℤ) := (zpow_natCast α r.toNat).symm
    _ = α ^ r := by rw [Int.toNat_of_nonneg hr_nonneg]
    _ = (α ^ (N : ℤ)) ^ (n / (N : ℤ)) * α ^ r := by rw [hpowN, one_zpow, one_mul]
    _ = α ^ ((N : ℤ) * (n / (N : ℤ)) + r) := by rw [zpow_add, zpow_mul]
    _ = α ^ n := by rw [Int.mul_ediv_add_emod]

/-- Cyclic primitive-element argument for odd $k = [K : \mathbb{F}_2]$ and $[M : K] = 3$:
if $a \in M^\times$ satisfies $a^{2^k - 1} \in K$, then $a^{2^k - 1} = 1$ and $a \in K$. -/
theorem pow_two_pow_sub_one_eq_one_and_mem_range_of_odd {K M : Type*} [Field K] [Finite K]
    [CharP K 2] [Field M] [Finite M] [CharP M 2] [Algebra K M]
    (hk_odd : Odd (binaryDegree K)) (hKM : Module.finrank K M = 3) {a : M} (ha : a ≠ 0)
    (hmem : a ^ (2 ^ binaryDegree K - 1) ∈ Set.range (algebraMap K M)) :
    a ^ (2 ^ binaryDegree K - 1) = 1 ∧ a ∈ Set.range (algebraMap K M) := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite Kˣ
  let _ := Fintype.ofFinite Mˣ
  let k := binaryDegree K
  have hk_pos : 0 < k := binaryDegree_pos K
  have hk_ge1 : 1 ≤ k := hk_pos
  have hdegM : binaryDegree M = 3 * k := by
    rw [binaryDegree_eq_mul_finrank K M, hKM, mul_comm]
  let d := 2 ^ k - 1
  let N := 2 ^ (3 * k) - 1
  let q := N / d
  have h1_le_2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1_le_22k : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have hd_pos : 0 < d := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk_ge1
    dsimp only [d]
    omega
  have hq_eq : q = 2 ^ (2 * k) + 2 ^ k + 1 := two_pow_three_mul_sub_one_div hk_ge1
  have hN_eq : N = d * q := by
    rw [hq_eq]
    exact two_pow_three_mul_sub_one_eq_mul k
  have hq_pos : 0 < q := by
    rw [hq_eq]
    omega
  have hN_pos : 0 < N := by
    rw [hN_eq]
    exact Nat.mul_pos hd_pos hq_pos
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Mˣ)
  have hcardM : Fintype.card Mˣ = N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card,
      card_eq_two_pow_binaryDegree M, hdegM]
  have hordα : orderOf α = N := by
    rw [← hcardM, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hα
  have hord_pos : 0 < orderOf α := hordα ▸ hN_pos
  have hαN : α ^ N = 1 := by
    rw [← hordα]
    exact pow_orderOf_eq_one α
  let au : Mˣ := Units.mk0 a ha
  obtain ⟨j, hj⟩ := exists_nat_pow_eq_of_mem_zpowers hord_pos (hα au)
  have hcardK : Fintype.card Kˣ = d := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card,
      card_eq_two_pow_binaryDegree K]
  let ι : Kˣ →* Mˣ := Units.map (algebraMap K M : K →* M)
  have hsubfield_rep : ∀ y : Kˣ, ∃ i : ℕ, i < d ∧ ι y = α ^ (i * q) := by
    intro y
    obtain ⟨r, hr⟩ := exists_nat_pow_eq_of_mem_zpowers hord_pos (hα (ι y))
    have hyd : y ^ d = 1 := by
      rw [← hcardK]
      exact pow_card_eq_one
    have hpowd : α ^ (r * d) = 1 := by
      rw [pow_mul, hr, ← map_pow, hyd, map_one]
    have hdvd_ord : orderOf α ∣ r * d := orderOf_dvd_of_pow_eq_one hpowd
    rw [hordα, hN_eq, mul_comm d q] at hdvd_ord
    have hq_dvd_r : q ∣ r := Nat.dvd_of_mul_dvd_mul_right hd_pos hdvd_ord
    obtain ⟨i₀, rfl⟩ := hq_dvd_r
    refine ⟨i₀ % d, Nat.mod_lt _ hd_pos, ?_⟩
    rw [← hr]
    have hsplit : q * i₀ = N * (i₀ / d) + (i₀ % d) * q := by
      calc
        q * i₀ = q * (d * (i₀ / d) + i₀ % d) := by rw [Nat.div_add_mod i₀ d]
        _ = (d * q) * (i₀ / d) + (i₀ % d) * q := by ring
        _ = N * (i₀ / d) + (i₀ % d) * q := by rw [hN_eq]
    rw [hsplit, pow_add, pow_mul, hαN, one_pow, one_mul]
  obtain ⟨z, hz⟩ := hmem
  have hz0 : z ≠ 0 := fun h0 ↦ pow_ne_zero d ha (by rw [← hz, h0, map_zero])
  let zu : Kˣ := Units.mk0 z hz0
  have hι_zu : ι zu = au ^ d := by
    ext
    simpa [ι, zu, au, Units.val_pow_eq_pow_val] using hz
  obtain ⟨s, hs_lt, hs⟩ := hsubfield_rep zu
  have hα_eq : α ^ (j * d) = α ^ (s * q) := by
    rw [pow_mul, hj, ← hι_zu, hs]
  have hmod : j * d ≡ s * q [MOD N] := by
    rw [← hordα]
    exact pow_eq_pow_iff_modEq.mp hα_eq
  have hdvd_N_diff : (N : ℤ) ∣ (s * q : ℤ) - (j * d : ℤ) := by
    exact_mod_cast (Nat.modEq_iff_dvd.mp hmod)
  have hd_dvd_N : (d : ℤ) ∣ (N : ℤ) := by
    refine ⟨q, ?_⟩
    exact_mod_cast hN_eq
  have hd_dvd_diff : (d : ℤ) ∣ (s * q : ℤ) - (j * d : ℤ) := hd_dvd_N.trans hdvd_N_diff
  have hd_dvd_jd : (d : ℤ) ∣ (j * d : ℤ) := dvd_mul_left (d : ℤ) (j : ℤ)
  have hd_dvd_sq_int : (d : ℤ) ∣ ((s * q : ℕ) : ℤ) := by
    have hadd := dvd_add hd_dvd_diff hd_dvd_jd
    simpa [sub_add_cancel] using hadd
  have hd_dvd_sq : d ∣ s * q := Int.ofNat_dvd.mp hd_dvd_sq_int
  rw [hq_eq] at hd_dvd_sq
  have hd_dvd_3s : d ∣ 3 * s := two_pow_sub_one_dvd_three_mul hk_ge1 hd_dvd_sq
  have hcop : Nat.Coprime 3 d := coprime_three_two_pow_sub_one_of_odd hk_odd
  have hd_dvd_s : d ∣ s := hcop.symm.dvd_of_dvd_mul_left hd_dvd_3s
  have hs_zero : s = 0 := Nat.eq_zero_of_dvd_of_lt hd_dvd_s hs_lt
  have hau_d : au ^ d = 1 := by
    rw [← hι_zu, hs, hs_zero, zero_mul, pow_zero]
  have ha_d : a ^ d = 1 := by
    simpa [au, Units.val_pow_eq_pow_val] using congrArg Units.val hau_d
  refine ⟨ha_d, ?_⟩
  have ha_fix : a ^ 2 ^ k = a := by
    rw [← Nat.sub_add_cancel h1_le_2k, pow_add, pow_one, ha_d, one_mul]
  exact mem_range_algebraMap_iff_pow_two_pow_eq_self.mpr ha_fix

end CyclicStep

/-! ### 2. Non-Existence for Odd Output Degree $k \ge 3$ -/

section OddDegreeNonExistence

/-- Non-existence of vectorial bent Dillon monomials
$x \mapsto \mathrm{Tr}_{L/K}(a x^{2^{3k} - 1})$ when $k = [K : \mathbb{F}_2]$ is odd,
$k \ge 3$, $[M : K] = 3$, $[L : M] = 2$, and $a \in M^\times$. -/
theorem not_isBent_dillonMonomial_three_mul_odd_of_mem_subfield {K M L : Type*} [Field K]
    [Finite K] [CharP K 2] [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (hk_odd : Odd (binaryDegree K)) (hk_ge : 3 ≤ binaryDegree K) (hKM : Module.finrank K M = 3)
    (hML : Module.finrank M L = 2) {a : M} (ha : a ≠ 0) :
    ¬ IsBent (dillonMonomial K (binaryDegree M) (algebraMap M L a)) := by
  let _ := Fintype.ofFinite M
  intro hbent
  have hcoset : ∀ u ∈ unitCoset K a, binaryKloostermanSum M u = 0 :=
    (isBent_dillonMonomial_iff_forall_unitCoset hML ha).mp hbent
  have hk2 : 2 ≤ binaryDegree K := by omega
  have hdegM : binaryDegree M = 3 * binaryDegree K := by
    rw [binaryDegree_eq_mul_finrank K M, hKM, mul_comm]
  have hmem : a ^ (2 ^ binaryDegree K - 1) ∈ Set.range (algebraMap K M) :=
    pow_two_pow_sub_one_mem_range_of_kloostermanCoset hk2 hdegM ha hcoset
  obtain ⟨_, ha_mem⟩ := pow_two_pow_sub_one_eq_one_and_mem_range_of_odd hk_odd hKM ha hmem
  obtain ⟨a0, ha0⟩ := ha_mem
  have ha0_ne : a0 ≠ 0 := fun h0 ↦ ha (by rw [← ha0, h0, map_zero])
  have hKa : binaryKloostermanSum M a = 0 := hcoset a (self_mem_unitCoset K a)
  have hzero : IsKloostermanZero M (algebraMap K M a0) := by
    rw [isKloostermanZero_iff, ha0]
    exact ⟨ha, hKa⟩
  have hres := kloostermanZero_not_in_subfield (by omega : 1 < Module.finrank K M) ha0_ne hzero
  have hdeg4 : binaryDegree M = 4 := hres.1
  omega

/-- Non-existence of vectorial bent Dillon monomials
$x \mapsto \mathrm{Tr}_{L/K}(a x^{2^{3k} - 1})$ when $k = [K : \mathbb{F}_2]$ is odd,
$k \ge 3$, $[M : K] = 3$, $[L : M] = 2$, and $a \in L^\times$ is arbitrary. -/
theorem not_isBent_dillonMonomial_three_mul_odd {K M L : Type*} [Field K] [Finite K] [CharP K 2]
    [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2] [Algebra K M]
    [Algebra M L] [Algebra K L] [IsScalarTower K M L] (hk_odd : Odd (binaryDegree K))
    (hk_ge : 3 ≤ binaryDegree K) (hKM : Module.finrank K M = 3) (hML : Module.finrank M L = 2)
    {a : L} (ha : a ≠ 0) :
    ¬ IsBent (dillonMonomial K (binaryDegree M) a) := by
  obtain ⟨a', ha'0, hiff⟩ := exists_mem_subfield_isBent_dillonMonomial_iff (K := K) hML ha
  rw [hiff]
  exact not_isBent_dillonMonomial_three_mul_odd_of_mem_subfield hk_odd hk_ge hKM hML ha'0

/-- Concrete `GaloisField` specialization of non-existence for odd $k \ge 3$ over the canonical
tower $\mathrm{GF}(2^k) \subseteq \mathrm{GF}(2^{3k}) \subseteq \mathrm{GF}(2^{6k})$. -/
theorem not_isBent_dillonMonomial_three_mul_odd_galoisField {k : ℕ} (hk_odd : Odd k)
    (hk_ge : 3 ≤ k) {a : GaloisField 2 (6 * k)} (ha : a ≠ 0) :
    let _ : Fact (0 < 3 * k) := ⟨by omega⟩
    let _ : Fact (0 < 6 * k) := ⟨by omega⟩
    let _ := galoisFieldTowerAlgebra (dvd_mul_left k 3) (show 3 * k ∣ 6 * k from ⟨2, by ring⟩)
    let _ : Fintype (GaloisField 2 (6 * k)) := Fintype.ofFinite _
    ¬ IsBent (dillonMonomial (GaloisField 2 k) (3 * k) a) := by
  intro _ _ _ _
  let _ : Fact (0 < k) := ⟨by omega⟩
  let _ := galoisFieldAlgebra (dvd_mul_left k 3)
  let _ := galoisFieldAlgebra (show 3 * k ∣ 6 * k from ⟨2, by ring⟩)
  have _ := galoisField_isScalarTower (dvd_mul_left k 3) (show 3 * k ∣ 6 * k from ⟨2, by ring⟩)
  have hdegK : binaryDegree (GaloisField 2 k) = k := binaryDegree_galoisField
  have hdegM : binaryDegree (GaloisField 2 (3 * k)) = 3 * k := binaryDegree_galoisField
  have hKM : Module.finrank (GaloisField 2 k) (GaloisField 2 (3 * k)) = 3 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 k) (GaloisField 2 (3 * k))
    rw [hdegK, hdegM] at hmul
    have hmul' : k * 3 = k * Module.finrank (GaloisField 2 k) (GaloisField 2 (3 * k)) := by
      rw [mul_comm]
      exact hmul
    exact (Nat.mul_left_cancel Fact.out hmul').symm
  have hML : Module.finrank (GaloisField 2 (3 * k)) (GaloisField 2 (6 * k)) = 2 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 (3 * k)) (GaloisField 2 (6 * k))
    rw [hdegM, binaryDegree_galoisField] at hmul
    have hmul' : (3 * k) * 2 =
        (3 * k) * Module.finrank (GaloisField 2 (3 * k)) (GaloisField 2 (6 * k)) := by
      omega
    exact (Nat.mul_left_cancel (show 0 < 3 * k by omega) hmul').symm
  have hres := not_isBent_dillonMonomial_three_mul_odd (hdegK.symm ▸ hk_odd) (hdegK.symm ▸ hk_ge)
    hKM hML ha
  rwa [hdegM] at hres

end OddDegreeNonExistence

/-! ### 3. Coefficient Characterization for Even Degree $k$ -/

section EvenDegreeCharacterization

/-- Necessary algebraic condition for bentness when $k = [K : \mathbb{F}_2]$ is even,
$[M : K] = 3$, $[L : M] = 2$, and $a \in M^\times$: if
$x \mapsto \mathrm{Tr}_{L/K}(a x^{2^{3k} - 1})$ is bent, then $a^{3(2^k - 1)} + 1 = 0$. -/
theorem pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_isBent {K M L : Type*} [Field K]
    [Finite K] [CharP K 2] [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (hk_even : Even (binaryDegree K)) (hKM : Module.finrank K M = 3)
    (hML : Module.finrank M L = 2) {a : M} (ha : a ≠ 0)
    (hbent : IsBent (dillonMonomial K (binaryDegree M) (algebraMap M L a))) :
    a ^ (3 * (2 ^ binaryDegree K - 1)) + 1 = 0 := by
  let _ := Fintype.ofFinite M
  have hk_pos : 0 < binaryDegree K := binaryDegree_pos K
  rcases hk_even with ⟨r, hr⟩
  have hk2 : 2 ≤ binaryDegree K := by omega
  have hdegM : binaryDegree M = 3 * binaryDegree K := by
    rw [binaryDegree_eq_mul_finrank K M, hKM, mul_comm]
  have hcoset := (isBent_dillonMonomial_iff_forall_unitCoset hML ha).mp hbent
  exact pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_kloostermanCoset hk2 hdegM ha hcoset

/-- Under the same even-degree bentness hypotheses, $a^{2^k - 1}$ lies in the subfield $K$ and
satisfies $(a^{2^k - 1})^3 = 1$. -/
theorem pow_two_pow_sub_one_mem_subfield_and_cube_eq_one_of_isBent {K M L : Type*} [Field K]
    [Finite K] [CharP K 2] [Field M] [Finite M] [CharP M 2] [Field L] [Fintype L] [CharP L 2]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (hk_even : Even (binaryDegree K)) (hKM : Module.finrank K M = 3)
    (hML : Module.finrank M L = 2) {a : M} (ha : a ≠ 0)
    (hbent : IsBent (dillonMonomial K (binaryDegree M) (algebraMap M L a))) :
    a ^ (2 ^ binaryDegree K - 1) ∈ Set.range (algebraMap K M) ∧
      (a ^ (2 ^ binaryDegree K - 1)) ^ 3 = 1 := by
  let _ := Fintype.ofFinite M
  have hk_pos : 0 < binaryDegree K := binaryDegree_pos K
  rcases hk_even with ⟨r, hr⟩
  have hk2 : 2 ≤ binaryDegree K := by omega
  have hdegM : binaryDegree M = 3 * binaryDegree K := by
    rw [binaryDegree_eq_mul_finrank K M, hKM, mul_comm]
  have hcoset := (isBent_dillonMonomial_iff_forall_unitCoset hML ha).mp hbent
  have hmem := pow_two_pow_sub_one_mem_range_of_kloostermanCoset hk2 hdegM ha hcoset
  have hzero := pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_isBent ⟨r, hr⟩ hKM hML ha hbent
  have h2 : (2 : M) = 0 := CharP.cast_eq_zero M 2
  refine ⟨hmem, ?_⟩
  rw [← pow_mul, mul_comm (2 ^ binaryDegree K - 1) 3]
  linear_combination hzero - h2

/-- Concrete `GaloisField` specialization of the even-degree coefficient characterization over
$\mathrm{GF}(2^k) \subseteq \mathrm{GF}(2^{3k}) \subseteq \mathrm{GF}(2^{6k})$. -/
theorem pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_isBent_galoisField {k : ℕ}
    [Fact (0 < k)] (hk_even : Even k) {a : GaloisField 2 (3 * k)} (ha : a ≠ 0) :
    let _ : Fact (0 < 3 * k) := ⟨Nat.mul_pos (by decide) Fact.out⟩
    let _ : Fact (0 < 6 * k) := ⟨Nat.mul_pos (by decide) Fact.out⟩
    let _ := galoisFieldAlgebra (show 3 * k ∣ 6 * k from ⟨2, by ring⟩)
    let _ := galoisFieldTowerAlgebra (dvd_mul_left k 3) (show 3 * k ∣ 6 * k from ⟨2, by ring⟩)
    let _ : Fintype (GaloisField 2 (6 * k)) := Fintype.ofFinite _
    IsBent (dillonMonomial (GaloisField 2 k) (3 * k)
        (algebraMap (GaloisField 2 (3 * k)) (GaloisField 2 (6 * k)) a)) →
      a ^ (3 * (2 ^ k - 1)) + 1 = 0 := by
  intro _ _ _ _ _ hbent
  let _ := galoisFieldAlgebra (dvd_mul_left k 3)
  have _ := galoisField_isScalarTower (dvd_mul_left k 3) (show 3 * k ∣ 6 * k from ⟨2, by ring⟩)
  have hdegK : binaryDegree (GaloisField 2 k) = k := binaryDegree_galoisField
  have hdegM : binaryDegree (GaloisField 2 (3 * k)) = 3 * k := binaryDegree_galoisField
  have hKM : Module.finrank (GaloisField 2 k) (GaloisField 2 (3 * k)) = 3 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 k) (GaloisField 2 (3 * k))
    rw [hdegK, hdegM] at hmul
    have hmul' : k * 3 = k * Module.finrank (GaloisField 2 k) (GaloisField 2 (3 * k)) := by
      rw [mul_comm]
      exact hmul
    exact (Nat.mul_left_cancel Fact.out hmul').symm
  have hML : Module.finrank (GaloisField 2 (3 * k)) (GaloisField 2 (6 * k)) = 2 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 (3 * k)) (GaloisField 2 (6 * k))
    rw [hdegM, binaryDegree_galoisField] at hmul
    have hmul' : (3 * k) * 2 =
        (3 * k) * Module.finrank (GaloisField 2 (3 * k)) (GaloisField 2 (6 * k)) := by
      omega
    exact (Nat.mul_left_cancel (Nat.mul_pos (by decide) Fact.out) hmul').symm
  have hres := pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_isBent
    (hdegK.symm ▸ hk_even) hKM hML ha (by rwa [hdegM])
  rwa [hdegK] at hres

end EvenDegreeCharacterization

/-! ### 4. Joint-Hypothesis Non-Vacuity Checks on Concrete `GaloisField` Towers -/

section NonVacuity

/-- Joint-hypothesis non-vacuity check for `not_isBent_dillonMonomial_three_mul_odd` on the
concrete tower $\mathrm{GF}(2^3) \subseteq \mathrm{GF}(2^9) \subseteq \mathrm{GF}(2^{18})$
with $a = 1$. -/
theorem nonvacuity_thm_6k_k_odd_three :
    let _ : Fact (0 < 3) := ⟨by decide⟩
    let _ : Fact (0 < 9) := ⟨by decide⟩
    let _ : Fact (0 < 18) := ⟨by decide⟩
    let _ := galoisFieldAlgebra (show 3 ∣ 9 from by decide)
    let _ := galoisFieldAlgebra (show 9 ∣ 18 from by decide)
    let _ := galoisFieldTowerAlgebra (show 3 ∣ 9 from by decide) (show 9 ∣ 18 from by decide)
    let _ : Fintype (GaloisField 2 9) := Fintype.ofFinite _
    let _ : Fintype (GaloisField 2 18) := Fintype.ofFinite _
    Odd (binaryDegree (GaloisField 2 3)) ∧
      3 ≤ binaryDegree (GaloisField 2 3) ∧
      Module.finrank (GaloisField 2 3) (GaloisField 2 9) = 3 ∧
      Module.finrank (GaloisField 2 9) (GaloisField 2 18) = 2 ∧
      IsScalarTower (GaloisField 2 3) (GaloisField 2 9) (GaloisField 2 18) ∧
      (1 : GaloisField 2 18) ≠ 0 ∧
      ¬ IsBent (dillonMonomial (GaloisField 2 3) (binaryDegree (GaloisField 2 9))
        (1 : GaloisField 2 18)) := by
  intro _ _ _ _ _ _ _ _
  have hst : IsScalarTower (GaloisField 2 3) (GaloisField 2 9) (GaloisField 2 18) :=
    galoisField_isScalarTower (show 3 ∣ 9 from by decide) (show 9 ∣ 18 from by decide)
  have hdeg3 : binaryDegree (GaloisField 2 3) = 3 := binaryDegree_galoisField
  have hdeg9 : binaryDegree (GaloisField 2 9) = 9 := binaryDegree_galoisField
  have hdeg18 : binaryDegree (GaloisField 2 18) = 18 := binaryDegree_galoisField
  have hodd : Odd (binaryDegree (GaloisField 2 3)) := hdeg3.symm ▸ ⟨1, by decide⟩
  have hge3 : 3 ≤ binaryDegree (GaloisField 2 3) := by omega
  have hKM : Module.finrank (GaloisField 2 3) (GaloisField 2 9) = 3 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 3) (GaloisField 2 9)
    rw [hdeg3, hdeg9] at hmul
    omega
  have hML : Module.finrank (GaloisField 2 9) (GaloisField 2 18) = 2 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 9) (GaloisField 2 18)
    rw [hdeg9, hdeg18] at hmul
    omega
  have h1 : (1 : GaloisField 2 18) ≠ 0 := one_ne_zero
  exact ⟨hodd, hge3, hKM, hML, hst, h1,
    not_isBent_dillonMonomial_three_mul_odd hodd hge3 hKM hML h1⟩

/-- Joint-hypothesis non-vacuity check for `not_isBent_dillonMonomial_half` on the concrete
tower $\mathrm{GF}(2^2) \subseteq \mathrm{GF}(2^4) \subseteq \mathrm{GF}(2^8)$ with $a = 1$. -/
theorem nonvacuity_thm_4mtom_four :
    let _ : Fact (0 < 2) := ⟨by decide⟩
    let _ : Fact (0 < 4) := ⟨by decide⟩
    let _ : Fact (0 < 8) := ⟨by decide⟩
    let _ := galoisFieldAlgebra (show 2 ∣ 4 from by decide)
    let _ := galoisFieldAlgebra (show 4 ∣ 8 from by decide)
    let _ := galoisFieldTowerAlgebra (show 2 ∣ 4 from by decide) (show 4 ∣ 8 from by decide)
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
    let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite _
    Module.finrank (GaloisField 2 2) (GaloisField 2 4) = 2 ∧
      Module.finrank (GaloisField 2 4) (GaloisField 2 8) = 2 ∧
      IsScalarTower (GaloisField 2 2) (GaloisField 2 4) (GaloisField 2 8) ∧
      4 ≤ binaryDegree (GaloisField 2 4) ∧
      (1 : GaloisField 2 8) ≠ 0 ∧
      ¬ IsBent (dillonMonomial (GaloisField 2 2) (binaryDegree (GaloisField 2 4))
        (1 : GaloisField 2 8)) := by
  intro _ _ _ _ _ _ _ _
  have hst : IsScalarTower (GaloisField 2 2) (GaloisField 2 4) (GaloisField 2 8) :=
    galoisField_isScalarTower (show 2 ∣ 4 from by decide) (show 4 ∣ 8 from by decide)
  have hdeg2 : binaryDegree (GaloisField 2 2) = 2 := binaryDegree_galoisField
  have hdeg4 : binaryDegree (GaloisField 2 4) = 4 := binaryDegree_galoisField
  have hdeg8 : binaryDegree (GaloisField 2 8) = 8 := binaryDegree_galoisField
  have hKM : Module.finrank (GaloisField 2 2) (GaloisField 2 4) = 2 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 2) (GaloisField 2 4)
    rw [hdeg2, hdeg4] at hmul
    omega
  have hML : Module.finrank (GaloisField 2 4) (GaloisField 2 8) = 2 := by
    have hmul := binaryDegree_eq_mul_finrank (GaloisField 2 4) (GaloisField 2 8)
    rw [hdeg4, hdeg8] at hmul
    omega
  have hm4 : 4 ≤ binaryDegree (GaloisField 2 4) := by omega
  have h1 : (1 : GaloisField 2 8) ≠ 0 := one_ne_zero
  exact ⟨hKM, hML, hst, hm4, h1,
    not_isBent_dillonMonomial_half hKM hML hm4 h1⟩

end NonVacuity

end Papers.arxiv_2110_15585

end
