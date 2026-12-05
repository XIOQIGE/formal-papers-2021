module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ulas, "Some observations and
   speculations on partitions into $d$-th powers", arXiv:2102.05355,
   https://arxiv.org/abs/2102.05355, DOI: https://doi.org/10.1017/S0004972721000034. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05355.EulerProducts

/-!
# Congruences and Partition Identities for Restricted $d$-th Power Partitions

Formalization of Section 2 of Maciej Ulas (*Some observations and speculations on partitions into
$d$-th powers*, `arXiv:2102.05355`), covering Frobenius power-series congruences, modulo-$p_1$ and
modulo-$p_2$ generating-series reciprocity, parity and convolution congruences, Chinese Remainder
Theorem congruences (including the disproof of the literal printed CRT system and its sharp
repair), Andrews' identity $A_{2, p_2}(n) = D_{p_2}(n)$, and a joint intended-domain non-vacuity
witness.

## Main declarations

- Frobenius identity: `Papers.arxiv_2102_05355.powerSeries_expand_prime_pow_eq_pow`,
  `Papers.arxiv_2102_05355.prime_dvd_coeff_expand_sub_pow`.
- Generating-series reciprocity & parity/convolution congruences:
  `Papers.arxiv_2102_05355.powPartitionASeries_mul_powPartitionCSeries_zmod`,
  `Papers.arxiv_2102_05355.powPartitionASeries_mul_powPartitionCSeries_swap_zmod`,
  `Papers.arxiv_2102_05355.powPartitionASeries_two_eq_powPartitionBSeries`,
  `Papers.arxiv_2102_05355.powPartitionA_two_congr_powPartitionB`,
  `Papers.arxiv_2102_05355.sum_powPartitionA_mul_powPartitionC_congr_zero`.
- CRT congruences & printed-system note:
  `Papers.arxiv_2102_05355.erratum_remark_crt_system_inconsistent`,
  `Papers.arxiv_2102_05355.exists_crt_idempotents`,
  `Papers.arxiv_2102_05355.crt_idempotents_unique`,
  `Papers.arxiv_2102_05355.prime_mul_dvd_coeff_powPartitionASeries_crt`,
  `Papers.arxiv_2102_05355.powPartitionASeries_zmod_mul_eq_crt_inv`,
  `Papers.arxiv_2102_05355.sum_powPartitionA_mul_powPartitionC_crt`,
  `Papers.arxiv_2102_05355.sum_Iic_powPartitionA_mul_powPartitionC_crt`.
- Andrews' identity & joint witness:
  `Papers.arxiv_2102_05355.coeff_powPartitionDSeries_eq_coeff_prod`,
  `Papers.arxiv_2102_05355.powPartitionASeries_two_eq_powPartitionDSeries`,
  `Papers.arxiv_2102_05355.powPartitionA_two_eq_powPartitionD`,
  `Papers.arxiv_2102_05355.intended_domain_congruences_witness`.

## Source correspondence

Source file: `main.tex` (``, lines 95–160):
- `` (lines 95–134): `powPartitionASeries_mul_powPartitionCSeries_zmod`,
  `powPartitionASeries_two_eq_powPartitionBSeries`, `powPartitionA_two_congr_powPartitionB`,
  `sum_powPartitionA_mul_powPartitionC_congr_zero`.
- Remark on CRT congruences (lines 136–155):
  `powPartitionASeries_mul_powPartitionCSeries_swap_zmod`,
  `erratum_remark_crt_system_inconsistent`, `exists_crt_idempotents`,
  `crt_idempotents_unique`, `prime_mul_dvd_coeff_powPartitionASeries_crt`,
  `powPartitionASeries_zmod_mul_eq_crt_inv`,
  `sum_powPartitionA_mul_powPartitionC_crt`, `sum_Iic_powPartitionA_mul_powPartitionC_crt`.
- Remark on Andrews' identity (lines 157–160): `coeff_powPartitionDSeries_eq_coeff_prod`,
  `powPartitionASeries_two_eq_powPartitionDSeries`, `powPartitionA_two_eq_powPartitionD`.

## Formalization notes

In `main.tex` (line 147), there is a minor typographical
discrepancy in the CRT congruence system defining $b$, which is printed as
$b \equiv 0 \pmod{p_1},\; b \equiv 1 \pmod{p_1}$ instead of
$b \equiv 0 \pmod{p_1},\; b \equiv 1 \pmod{p_2}$ for distinct primes $p_1 \neq p_2$.
`erratum_remark_crt_system_inconsistent` proves inconsistency of the literal printed system,
while `exists_crt_idempotents`, `crt_idempotents_unique`,
`powPartitionASeries_zmod_mul_eq_crt_inv`, and `sum_powPartitionA_mul_powPartitionC_crt`
establish existence, uniqueness modulo $p_1 p_2$, and the repaired CRT congruences. See
`Papers/arxiv_2102_05355/README.md` (`## Formalization Notes`) for details.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology
open Combinatorics

namespace Papers.arxiv_2102_05355

/-! ### Private power-series divisibility helpers -/

private lemma pow_inj_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (fun k : ℕ ↦ k ^ d) :=
  (Nat.pow_left_strictMono (by omega)).injective

private lemma self_le_pow_of_one_le {k d : ℕ} (hd : 1 ≤ d) : k ≤ k ^ d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact le_trans (by simp) (Nat.pow_le_pow_right hk hd)

private noncomputable def subUnit (R : Type*) [CommRing R] (m : ℕ) : (PowerSeries R)ˣ :=
  PowerSeries.oneSubXPowUnit R (max m 1) (by omega)

private lemma subUnit_eq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    subUnit R m = PowerSeries.oneSubXPowUnit R m hm := by
  ext1; simp [subUnit, Nat.max_eq_left (Nat.pos_of_ne_zero hm)]

private lemma X_pow_dvd_oneSubXPowUnit_sub_one (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (PowerSeries.X : PowerSeries R) ^ m ∣
      ((PowerSeries.oneSubXPowUnit R m hm : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
  have h := PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) m hm (-1)
  rwa [zpow_neg_one, inv_inv] at h

private lemma X_pow_dvd_subUnit_sub_one (R : Type*) [CommRing R] (m : ℕ) :
    (PowerSeries.X : PowerSeries R) ^ m ∣
      ((subUnit R m : (PowerSeries R)ˣ) : PowerSeries R) - 1 :=
  (pow_dvd_pow _ (Nat.le_max_left m 1)).trans (X_pow_dvd_oneSubXPowUnit_sub_one R (max m 1) _)

private lemma X_pow_dvd_unit_inv_sub_one {R : Type*} [CommRing R] {u : (PowerSeries R)ˣ} {N : ℕ}
    (hu : (PowerSeries.X : PowerSeries R) ^ N ∣ (u : PowerSeries R) - 1) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
  have heq : ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) - 1 =
      -((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * ((u : PowerSeries R) - 1) := by
    have hinv : ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * (u : PowerSeries R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) - 1
        = ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) -
            ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * (u : PowerSeries R) := by rw [hinv]
      _ = -((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * ((u : PowerSeries R) - 1) := by ring
  rw [heq]; exact dvd_mul_of_dvd_right hu _

private lemma X_pow_dvd_unit_zpow_sub_one {R : Type*} [CommRing R] {u : (PowerSeries R)ˣ} {N : ℕ}
    (hu : (PowerSeries.X : PowerSeries R) ^ N ∣ (u : PowerSeries R) - 1) (c : ℤ) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ ((u ^ c : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
  have hpow : ∀ k : ℕ,
      (PowerSeries.X : PowerSeries R) ^ N ∣ ((u ^ k : (PowerSeries R)ˣ) : PowerSeries R) - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul]
      have heq : ((u ^ k : (PowerSeries R)ˣ) : PowerSeries R) * (u : PowerSeries R) - 1 =
          (((u ^ k : (PowerSeries R)ˣ) : PowerSeries R) - 1) * (u : PowerSeries R) +
            ((u : PowerSeries R) - 1) := by ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_left ih _) hu
  cases c with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow k
  | negSucc k => rw [zpow_negSucc]; exact X_pow_dvd_unit_inv_sub_one (hpow (k + 1))

private lemma X_pow_succ_dvd_iff_coeff_eq {R : Type*} [CommRing R] {f g : PowerSeries R} {n : ℕ} :
    (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣ f - g ↔
      ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g := by
  rw [PowerSeries.X_pow_dvd_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk0 := h k (Nat.lt_succ_of_le hk); rw [map_sub, sub_eq_zero] at hk0; exact hk0
  · rw [map_sub, sub_eq_zero]; exact h k (Nat.lt_succ_iff.mp hk)

private lemma X_pow_dvd_sub_self (R : Type*) [CommRing R] (N : ℕ) (f : PowerSeries R) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ f - f := by rw [sub_self]; exact dvd_zero _

private lemma X_pow_dvd_mul_sub_mul {R : Type*} [CommRing R] {f₁ g₁ f₂ g₂ : PowerSeries R} {N : ℕ}
    (h₁ : (PowerSeries.X : PowerSeries R) ^ N ∣ f₁ - g₁)
    (h₂ : (PowerSeries.X : PowerSeries R) ^ N ∣ f₂ - g₂) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ f₁ * f₂ - g₁ * g₂ := by
  have heq : f₁ * f₂ - g₁ * g₂ = (f₁ - g₁) * f₂ + g₁ * (f₂ - g₂) := by ring
  rw [heq]; exact dvd_add (dvd_mul_of_dvd_left h₁ f₂) (dvd_mul_of_dvd_right h₂ g₁)

private lemma X_pow_dvd_prod_sub_one {ι : Type*} {R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → PowerSeries R) {N : ℕ}
    (hf : ∀ i ∈ s, (PowerSeries.X : PowerSeries R) ^ N ∣ f i - 1) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ (∏ i ∈ s, f i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using X_pow_dvd_mul_sub_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma X_pow_succ_dvd_prod_filter_sub_prod_ratio (R : Type*) [CommRing R]
    (u : ℕ → (PowerSeries R)ˣ)
    (hu : ∀ m : ℕ, (PowerSeries.X : PowerSeries R) ^ m ∣ (u m : PowerSeries R) - 1)
    {d q n N : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) (hn : n ≤ N) (e : ℤ) :
    (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
      (∏ k ∈ (Finset.range N).filter (fun k ↦ ¬ q ∣ (k + 1)),
        (((u ((k + 1) ^ d) ^ e : (PowerSeries R)ˣ) : PowerSeries R))) -
      (∏ k ∈ Finset.range N,
        (((u ((k + 1) ^ d) ^ e * u ((q * (k + 1)) ^ d) ^ (-e) :
          (PowerSeries R)ˣ) : PowerSeries R))) := by
  let s_ndvd := (Finset.range N).filter fun k ↦ ¬ q ∣ (k + 1)
  let s_dvd := (Finset.range N).filter fun k ↦ q ∣ (k + 1)
  let s_small := (Finset.range N).filter fun k ↦ q * (k + 1) ≤ N
  let s_large := (Finset.range N).filter fun k ↦ ¬ q * (k + 1) ≤ N
  let u_num : ℕ → (PowerSeries R)ˣ := fun k ↦ u ((k + 1) ^ d) ^ e
  let u_den : ℕ → (PowerSeries R)ˣ := fun k ↦ u ((q * (k + 1)) ^ d) ^ (-e)
  have hprod_right :
      (∏ k ∈ Finset.range N, ((u_num k * u_den k : (PowerSeries R)ˣ) : PowerSeries R)) =
        (∏ k ∈ Finset.range N, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) *
          (∏ k ∈ Finset.range N, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ Units.val_mul _ _
  have hsplit_num :
      (∏ k ∈ Finset.range N, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) =
        (∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) *
          (∏ k ∈ s_ndvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) :=
    (Finset.prod_filter_mul_prod_filter_not (Finset.range N) (fun k ↦ q ∣ (k + 1)) _).symm
  have hsplit_den :
      (∏ k ∈ Finset.range N, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) =
        (∏ k ∈ s_small, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) *
          (∏ k ∈ s_large, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) :=
    (Finset.prod_filter_mul_prod_filter_not (Finset.range N) (fun k ↦ q * (k + 1) ≤ N) _).symm
  have hcancel :
      (∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) *
        (∏ k ∈ s_small, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) = 1 := by
    have hbij :
        (∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) =
          ∏ j ∈ s_small, ((u_num (q * (j + 1) - 1) : (PowerSeries R)ˣ) : PowerSeries R) := by
      refine (Finset.prod_bij (fun j _ ↦ q * (j + 1) - 1) ?_ ?_ ?_ ?_).symm
      · intro j hj; have hle : q * (j + 1) ≤ N := (Finset.mem_filter.mp hj).2
        have hpos : 0 < q * (j + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j)
        rw [Finset.mem_filter, Finset.mem_range]; refine ⟨by omega, ?_⟩
        rw [Nat.sub_add_cancel hpos]; exact dvd_mul_right q (j + 1)
      · intro j₁ _ j₂ _ h
        have hpos₁ : 0 < q * (j₁ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j₁)
        have hpos₂ : 0 < q * (j₂ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j₂)
        have heq : q * (j₁ + 1) = q * (j₂ + 1) := by omega
        have hj := Nat.mul_left_cancel (by omega : 0 < q) heq; omega
      · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; obtain ⟨j, hj⟩ := hk.2
        have hjpos : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simp at hj
          · exact hj0
        have hjN : j - 1 < N := by have : j ≤ q * j := Nat.le_mul_of_pos_left j (by omega); omega
        have hsmall : q * (j - 1 + 1) ≤ N := by rw [Nat.sub_add_cancel hjpos, ← hj]; omega
        refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hsmall⟩, ?_⟩
        rw [Nat.sub_add_cancel hjpos, ← hj]; simp
      · intro _ _; rfl
    rw [hbij, ← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun j hj ↦ ?_
    have hpos : 0 < q * (j + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j)
    rw [← Units.val_mul]
    have hu_eq : u ((q * (j + 1) - 1 + 1) ^ d) = u ((q * (j + 1)) ^ d) := by
      congr 2; exact Nat.sub_add_cancel hpos
    have hu_prod : u_num (q * (j + 1) - 1) * u_den j = 1 := by
      simp only [u_num, u_den, hu_eq, ← zpow_add, add_neg_cancel, zpow_zero]
    rw [hu_prod, Units.val_one]
  have hdvd_large :
      (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣
        (∏ k ∈ s_large, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) - 1 := by
    refine X_pow_dvd_prod_sub_one s_large _ fun k hk ↦ ?_
    have hgt : N < q * (k + 1) := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
    have hle : n + 1 ≤ (q * (k + 1)) ^ d :=
      (Nat.succ_le_succ hn).trans ((Nat.succ_le_of_lt hgt).trans (self_le_pow_of_one_le hd))
    exact (pow_dvd_pow (PowerSeries.X : PowerSeries R) hle).trans
      (X_pow_dvd_unit_zpow_sub_one (hu ((q * (k + 1)) ^ d)) (-e))
  set P_ndvd := ∏ k ∈ s_ndvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)
  set P_large := ∏ k ∈ s_large, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)
  have hprod_rearr :
      (∏ k ∈ Finset.range N, ((u_num k * u_den k : (PowerSeries R)ˣ) : PowerSeries R)) =
        P_ndvd * P_large := by
    rw [hprod_right, hsplit_num, hsplit_den]
    calc ((∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) * P_ndvd) *
          ((∏ k ∈ s_small, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R)) * P_large)
        = ((∏ k ∈ s_dvd, ((u_num k : (PowerSeries R)ˣ) : PowerSeries R)) *
            (∏ k ∈ s_small, ((u_den k : (PowerSeries R)ˣ) : PowerSeries R))) *
            (P_ndvd * P_large) := by ring
      _ = P_ndvd * P_large := by rw [hcancel, one_mul]
  rw [hprod_rearr]
  simpa using dvd_neg.mpr (X_pow_dvd_mul_sub_mul (X_pow_dvd_sub_self R (n + 1) P_ndvd) hdvd_large)

/-! ### Frobenius / Freshman's dream power-series identity -/

private lemma expand_congr_nat (R : Type*) [CommRing R] {m n : ℕ} (h : m = n) (hm : m ≠ 0)
    (hn : n ≠ 0) (f : PowerSeries R) :
    PowerSeries.expand m hm f = PowerSeries.expand n hn f := by subst h; rfl

private lemma expand_prime_pow_iter (R : Type*) [CommRing R] {p : ℕ} (hp : p ≠ 0) (k : ℕ)
    (f : PowerSeries R) :
    PowerSeries.expand (p ^ k) (pow_ne_zero k hp) f = ((PowerSeries.expand p hp ^ k) f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [expand_congr_nat R (pow_succ' p k) (pow_ne_zero (k + 1) hp)
        (mul_ne_zero hp (pow_ne_zero k hp)),
      PowerSeries.expand_mul (hq := pow_ne_zero k hp), ih, pow_succ', AlgHom.mul_apply]

/-- **Frobenius / Freshman's dream identity on `PowerSeries (ZMod p)`**: for any prime `p`
(`Fact p.Prime`), `k : ℕ`, and `f : PowerSeries (ZMod p)`,
$\mathrm{expand}_{p^k}(f) = f^{p^k}$. -/
theorem powerSeries_expand_prime_pow_eq_pow {p : ℕ} [Fact p.Prime] (k : ℕ)
    (f : PowerSeries (ZMod p)) :
    PowerSeries.expand (p ^ k) (pow_ne_zero k (Fact.out : p.Prime).ne_zero) f = f ^ (p ^ k) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [expand_prime_pow_iter (ZMod p) hp k f]
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  simpa only [hcard] using FiniteField.PowerSeries.expand_card_pow_apply k f

/-- **Integer Frobenius power-series divisibility**: for any prime `p`, `k : ℕ`, and
`f : PowerSeries ℤ`, every coefficient of $\mathrm{expand}_{p^k}(f) - f^{p^k}$ is divisible by
`p`. -/
theorem prime_dvd_coeff_expand_sub_pow {p : ℕ} (hp : Nat.Prime p) (k n : ℕ) (f : PowerSeries ℤ) :
    (p : ℤ) ∣ PowerSeries.coeff n
      (PowerSeries.expand (p ^ k) (pow_ne_zero k hp.ne_zero) f - f ^ (p ^ k)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmap : PowerSeries.map (Int.castRingHom (ZMod p))
      (PowerSeries.expand (p ^ k) (pow_ne_zero k hp.ne_zero) f - f ^ (p ^ k)) = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand,
      powerSeries_expand_prime_pow_eq_pow k (PowerSeries.map (Int.castRingHom (ZMod p)) f),
      sub_self]
  have hcoeff := congrArg (PowerSeries.coeff n) hmap
  rwa [PowerSeries.coeff_map, map_zero] at hcoeff

/-! ### Generating-series congruences and Theorem 2.1 -/

private lemma oneSubXPowUnit_prime_mul_pow_zmod {p d m : ℕ} [Fact p.Prime] (hm : m ≠ 0) :
    PowerSeries.oneSubXPowUnit (ZMod p) ((p * m) ^ d)
        (pow_ne_zero d (mul_ne_zero (Fact.out : p.Prime).ne_zero hm)) =
      (PowerSeries.oneSubXPowUnit (ZMod p) (m ^ d) (pow_ne_zero d hm)) ^ (p ^ d) := by
  ext1
  rw [PowerSeries.val_oneSubXPowUnit, Units.val_pow_eq_pow_val, PowerSeries.val_oneSubXPowUnit]
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hexp : (1 - PowerSeries.X ^ ((p * m) ^ d) : PowerSeries (ZMod p)) =
      PowerSeries.expand (p ^ d) (pow_ne_zero d hp) (1 - PowerSeries.X ^ (m ^ d)) := by
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    congr 2; rw [mul_pow, mul_comm]
  rw [hexp, powerSeries_expand_prime_pow_eq_pow d]

private lemma oneSubXPowUnit_prime_mul_mul_pow_zmod {p q d k : ℕ} [Fact p.Prime]
    (hq : q ≠ 0) (hk : k ≠ 0) :
    PowerSeries.oneSubXPowUnit (ZMod p) ((p * q * k) ^ d)
        (pow_ne_zero d (mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero hq) hk)) =
      (PowerSeries.oneSubXPowUnit (ZMod p) ((q * k) ^ d)
        (pow_ne_zero d (mul_ne_zero hq hk))) ^ (p ^ d) := by
  have hassoc : (p * q * k) ^ d = (p * (q * k)) ^ d := by rw [mul_assoc]
  have hu_eq :
      PowerSeries.oneSubXPowUnit (ZMod p) ((p * q * k) ^ d)
          (pow_ne_zero d (mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero hq) hk)) =
        PowerSeries.oneSubXPowUnit (ZMod p) ((p * (q * k)) ^ d)
          (pow_ne_zero d (mul_ne_zero (Fact.out : p.Prime).ne_zero (mul_ne_zero hq hk))) := by
    ext1; simp [hassoc]
  rw [hu_eq]; exact oneSubXPowUnit_prime_mul_pow_zmod (mul_ne_zero hq hk)

/-- **Generating-series reciprocity modulo $p_1$**: for any prime $p_1$, $1 \le d$, $2 \le p_2$
with $p_1 \nmid p_2$,
$\mathcal{A}_{p_1, p_2}(X) \cdot \mathcal{C}_{p_1, p_2}(X) = 1$ in
$(\mathbb{Z}/p_1\mathbb{Z})\llbracket X \rrbracket$. -/
theorem powPartitionASeries_mul_powPartitionCSeries_zmod {d p₁ p₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) (hndvd : ¬ p₁ ∣ p₂) :
    powPartitionASeries (ZMod p₁) d p₁ p₂ * powPartitionCSeries (ZMod p₁) d p₁ p₂ = 1 := by
  have : Fact p₁.Prime := ⟨hp₁⟩
  have hcop : Nat.Coprime p₁ p₂ := hp₁.coprime_iff_not_dvd.mpr hndvd
  let termA : ℕ → PowerSeries (ZMod p₁) := fun k ↦
    (((PowerSeries.oneSubXPowUnit (ZMod p₁) ((p₁ * (k + 1)) ^ d)
          (pow_ne_zero d (mul_ne_zero hp₁.ne_zero (Nat.succ_ne_zero k)))) *
        (PowerSeries.oneSubXPowUnit (ZMod p₁) ((p₂ * (k + 1)) ^ d)
          (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
        (PowerSeries.oneSubXPowUnit (ZMod p₁) ((k + 1) ^ d)
          (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ *
        (PowerSeries.oneSubXPowUnit (ZMod p₁) ((p₁ * p₂ * (k + 1)) ^ d)
          (pow_ne_zero d (mul_ne_zero (mul_ne_zero hp₁.ne_zero (by omega))
            (Nat.succ_ne_zero k))))⁻¹ : (PowerSeries (ZMod p₁))ˣ) : PowerSeries (ZMod p₁))
  let termC : ℕ → PowerSeries (ZMod p₁) := fun k ↦
    (((PowerSeries.oneSubXPowUnit (ZMod p₁) ((p₂ * (k + 1)) ^ d)
          (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) ^ (p₁ ^ d - 1) *
        (PowerSeries.oneSubXPowUnit (ZMod p₁) ((k + 1) ^ d)
          (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ ^ (p₁ ^ d - 1) : (PowerSeries (ZMod p₁))ˣ) :
      PowerSeries (ZMod p₁))
  ext n
  have hdvdA : (PowerSeries.X : PowerSeries (ZMod p₁)) ^ (n + 1) ∣
      powPartitionASeries (ZMod p₁) d p₁ p₂ - ∏ k ∈ Finset.range n, termA k :=
    X_pow_succ_dvd_iff_coeff_eq.mpr fun j hj ↦
      coeff_powPartitionASeries_eq_coeff_prod (ZMod p₁) hd hp₁.two_le hp₂ hcop hj
  have hdvdC : (PowerSeries.X : PowerSeries (ZMod p₁)) ^ (n + 1) ∣
      powPartitionCSeries (ZMod p₁) d p₁ p₂ - ∏ k ∈ Finset.range n, termC k :=
    X_pow_succ_dvd_iff_coeff_eq.mpr fun j hj ↦
      coeff_powPartitionCSeries_eq_coeff_prod (ZMod p₁) hd hp₂ hj
  have hprod_one : (∏ k ∈ Finset.range n, termA k) * (∏ k ∈ Finset.range n, termC k) = 1 := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun k _ ↦ ?_
    dsimp only [termA, termC]; rw [← Units.val_mul]
    have hpow_sub : p₁ ^ d - 1 + 1 = p₁ ^ d := Nat.sub_add_cancel (Nat.one_le_pow d p₁ hp₁.pos)
    let u₁ := PowerSeries.oneSubXPowUnit (ZMod p₁) ((k + 1) ^ d)
      (pow_ne_zero d (Nat.succ_ne_zero k))
    let u₂ := PowerSeries.oneSubXPowUnit (ZMod p₁) ((p₂ * (k + 1)) ^ d)
      (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))
    have hu_one : u₁ ^ (p₁ ^ d) * u₂ * u₁⁻¹ * (u₂ ^ (p₁ ^ d))⁻¹ *
        (u₂ ^ (p₁ ^ d - 1) * u₁⁻¹ ^ (p₁ ^ d - 1)) = 1 := by
      calc u₁ ^ (p₁ ^ d) * u₂ * u₁⁻¹ * (u₂ ^ (p₁ ^ d))⁻¹ *
            (u₂ ^ (p₁ ^ d - 1) * u₁⁻¹ ^ (p₁ ^ d - 1))
          = (u₁ ^ (p₁ ^ d) * (u₁⁻¹ ^ (p₁ ^ d - 1) * u₁⁻¹)) *
              ((u₂ ^ (p₁ ^ d - 1) * u₂) * (u₂ ^ (p₁ ^ d))⁻¹) := by ac_rfl
        _ = (u₁ ^ (p₁ ^ d) * u₁⁻¹ ^ (p₁ ^ d - 1 + 1)) *
              (u₂ ^ (p₁ ^ d - 1 + 1) * (u₂ ^ (p₁ ^ d))⁻¹) := by rw [← pow_succ u₁⁻¹, ← pow_succ u₂]
        _ = (u₁ ^ (p₁ ^ d) * (u₁ ^ (p₁ ^ d))⁻¹) * (u₂ ^ (p₁ ^ d) * (u₂ ^ (p₁ ^ d))⁻¹) := by
              rw [hpow_sub, inv_pow]
        _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_one]
    rw [oneSubXPowUnit_prime_mul_pow_zmod (Nat.succ_ne_zero k),
      oneSubXPowUnit_prime_mul_mul_pow_zmod (by omega) (Nat.succ_ne_zero k), hu_one, Units.val_one]
  have hdvd_prod := X_pow_dvd_mul_sub_mul hdvdA hdvdC
  rw [hprod_one] at hdvd_prod
  exact X_pow_succ_dvd_iff_coeff_eq.mp hdvd_prod n le_rfl

/-- Generating-series equality $\mathcal{A}_{2, p_2}(X) = \mathcal{B}_{2, p_2}(X)$ over
$\mathbb{Z}/2\mathbb{Z}$ for $1 \le d$ and odd $p_2 \ge 2$. -/
theorem powPartitionASeries_two_eq_powPartitionBSeries {d p₂ : ℕ}
    (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) (hodd : Odd p₂) :
    powPartitionASeries (ZMod 2) d 2 p₂ = powPartitionBSeries (ZMod 2) d 2 p₂ := by
  have h2prime : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨h2prime⟩
  have hndvd : ¬ 2 ∣ p₂ := Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hodd)
  have hcop : Nat.Coprime 2 p₂ := h2prime.coprime_iff_not_dvd.mpr hndvd
  ext n
  rw [coeff_powPartitionASeries_eq_coeff_prod (ZMod 2) hd le_rfl hp₂ hcop le_rfl,
    coeff_powPartitionBSeries_eq_coeff_prod (ZMod 2) hd hp₂ le_rfl]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hsub_add : ∀ (m : ℕ) (hm : m ≠ 0),
      PowerSeries.oneSubXPowUnit (ZMod 2) m hm = oneAddXPowUnit (ZMod 2) m hm := fun m hm ↦ by
    ext1; rw [PowerSeries.val_oneSubXPowUnit, val_oneAddXPowUnit]; ext j; simp [CharTwo.sub_eq_add]
  have hpow_sub : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel (Nat.one_le_pow d 2 (by decide))
  let v₁ := oneAddXPowUnit (ZMod 2) ((k + 1) ^ d) (pow_ne_zero d (Nat.succ_ne_zero k))
  let v₂ := oneAddXPowUnit (ZMod 2) ((p₂ * (k + 1)) ^ d)
    (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))
  have hv_eq :
      v₁ ^ (2 ^ d) * v₂ * v₁⁻¹ * (v₂ ^ (2 ^ d))⁻¹ =
        v₁ ^ (2 ^ d - 1) * v₂⁻¹ ^ (2 ^ d - 1) := by
    calc v₁ ^ (2 ^ d) * v₂ * v₁⁻¹ * (v₂ ^ (2 ^ d))⁻¹
        = (v₁ ^ (2 ^ d - 1 + 1) * v₁⁻¹) * (v₂ * (v₂ ^ (2 ^ d - 1 + 1))⁻¹) := by
            rw [hpow_sub]; ac_rfl
      _ = (v₁ ^ (2 ^ d - 1) * (v₁ * v₁⁻¹)) * ((v₂ * v₂⁻¹) * v₂⁻¹ ^ (2 ^ d - 1)) := by
            rw [pow_succ v₁, pow_succ' v₂, mul_inv, inv_pow]
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = v₁ ^ (2 ^ d - 1) * v₂⁻¹ ^ (2 ^ d - 1) := by
            rw [mul_inv_cancel, mul_inv_cancel, mul_one, one_mul]
  rw [oneSubXPowUnit_prime_mul_pow_zmod (Nat.succ_ne_zero k),
    oneSubXPowUnit_prime_mul_mul_pow_zmod (by omega) (Nat.succ_ne_zero k),
    hsub_add ((k + 1) ^ d) _, hsub_add ((p₂ * (k + 1)) ^ d) _]
  exact congrArg Units.val hv_eq

/-- **Parity congruence for $A_{2, p_2}(n)$ and $B_{2, p_2}(n)$**: for `1 ≤ d`, `2 ≤ p₂`,
`Odd p₂`, and all `n : ℕ`, $A_{2, p_2}(n) \equiv B_{2, p_2}(n) \pmod{2}$. -/
theorem powPartitionA_two_congr_powPartitionB {d p₂ n : ℕ}
    (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) (hodd : Odd p₂) :
    powPartitionA d 2 p₂ n ≡ powPartitionB d 2 p₂ n [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using congrArg (PowerSeries.coeff n)
    (powPartitionASeries_two_eq_powPartitionBSeries hd hp₂ hodd)

/-- **Convolution congruence modulo $p_1$**: for any prime $p_1$, $1 \le d$, $2 \le p_2$ with
$p_1 \nmid p_2$, and $1 \le n$,
$\sum_{i=0}^n A_{p_1, p_2}(i)\, C_{p_1, p_2}(n - i) \equiv 0 \pmod{p_1}$. -/
theorem sum_powPartitionA_mul_powPartitionC_congr_zero {d p₁ p₂ n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hp₁ : Nat.Prime p₁) (hp₂ : 2 ≤ p₂) (hndvd : ¬ p₁ ∣ p₂) :
    (∑ i ∈ Finset.range (n + 1), powPartitionA d p₁ p₂ i * powPartitionC d p₁ p₂ (n - i)) ≡
      0 [MOD p₁] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero]
  have h := congrArg (PowerSeries.coeff n)
    (powPartitionASeries_mul_powPartitionCSeries_zmod hp₁ hd hp₂ hndvd)
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (powPartitionASeries (ZMod p₁) d p₁ p₂) *
        PowerSeries.coeff j (powPartitionCSeries (ZMod p₁) d p₁ p₂)) n,
    PowerSeries.coeff_one, ite_eq_right (by omega : n ≠ 0)] at h
  simpa [Nat.cast_sum, Nat.cast_mul] using h

/-! ### Chinese Remainder Theorem congruence and printed-system note -/

/-- **Generating-series reciprocity modulo $p_2$**: for any prime $p_2$, $1 \le d$, $2 \le p_1$
with $p_2 \nmid p_1$,
$\mathcal{A}_{p_1, p_2}(X) \cdot \mathcal{C}_{p_2, p_1}(X) = 1$ in
$(\mathbb{Z}/p_2\mathbb{Z})\llbracket X \rrbracket$. -/
theorem powPartitionASeries_mul_powPartitionCSeries_swap_zmod {d p₁ p₂ : ℕ}
    (hp₂ : Nat.Prime p₂) (hd : 1 ≤ d) (hp₁ : 2 ≤ p₁) (hndvd : ¬ p₂ ∣ p₁) :
    powPartitionASeries (ZMod p₂) d p₁ p₂ * powPartitionCSeries (ZMod p₂) d p₂ p₁ = 1 := by
  rw [powPartitionASeries_comm]
  exact powPartitionASeries_mul_powPartitionCSeries_zmod hp₂ hd hp₁ hndvd

/-- **Literal printed CRT-system disproof**: the literal congruence system
$b \equiv 0 \pmod{p_1},\; b \equiv 1 \pmod{p_1}$ printed in the remark on Chinese Remainder
Theorem congruences has no integer solution $b$ for any prime $p_1$. -/
theorem erratum_remark_crt_system_inconsistent {p₁ : ℕ} (hp₁ : Nat.Prime p₁) (b : ℤ) :
    ¬ (b ≡ 0 [ZMOD (p₁ : ℤ)] ∧ b ≡ 1 [ZMOD (p₁ : ℤ)]) := by
  rintro ⟨h0, h1⟩
  have hdvd : (p₁ : ℤ) ∣ 1 - 0 := Int.modEq_iff_dvd.mp (h0.symm.trans h1)
  have hle : (p₁ : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdvd
  have hp2 : (2 : ℤ) ≤ (p₁ : ℤ) := Int.ofNat_le.mpr hp₁.two_le; omega

/-- Constructive existence of Chinese Remainder Theorem idempotents $a, b \in \mathbb{Z}$
satisfying $a \equiv 1 \pmod{p_1}$, $a \equiv 0 \pmod{p_2}$, $b \equiv 0 \pmod{p_1}$, and
$b \equiv 1 \pmod{p_2}$ for distinct primes $p_1 \neq p_2$. -/
theorem exists_crt_idempotents {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) : ∃ a b : ℤ, a ≡ 1 [ZMOD (p₁ : ℤ)] ∧ a ≡ 0 [ZMOD (p₂ : ℤ)] ∧
      b ≡ 0 [ZMOD (p₁ : ℤ)] ∧ b ≡ 1 [ZMOD (p₂ : ℤ)] := by
  have hcop : IsCoprime (p₁ : ℤ) (p₂ : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp₁ hp₂).mpr hne)
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨v * (p₂ : ℤ), u * (p₁ : ℤ), ?_, ?_, ?_, ?_⟩
  · refine Int.modEq_iff_dvd.mpr ⟨u, ?_⟩; linarith
  · exact Int.modEq_zero_iff_dvd.mpr ⟨v, by ring⟩
  · exact Int.modEq_zero_iff_dvd.mpr ⟨u, by ring⟩
  · refine Int.modEq_iff_dvd.mpr ⟨v, ?_⟩; linarith

/-- **Uniqueness of Chinese Remainder Theorem idempotents**: for distinct primes $p_1 \neq p_2$,
any two pairs $(a, b)$ and $(a', b')$ satisfying $a \equiv a' \equiv 1 \pmod{p_1}$,
$a \equiv a' \equiv 0 \pmod{p_2}$, $b \equiv b' \equiv 0 \pmod{p_1}$, and
$b \equiv b' \equiv 1 \pmod{p_2}$ agree modulo $p_1 p_2$. -/
theorem crt_idempotents_unique {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) {a a' b b' : ℤ}
    (ha₁ : a ≡ 1 [ZMOD (p₁ : ℤ)]) (ha₂ : a ≡ 0 [ZMOD (p₂ : ℤ)])
    (ha₁' : a' ≡ 1 [ZMOD (p₁ : ℤ)]) (ha₂' : a' ≡ 0 [ZMOD (p₂ : ℤ)])
    (hb₁ : b ≡ 0 [ZMOD (p₁ : ℤ)]) (hb₂ : b ≡ 1 [ZMOD (p₂ : ℤ)])
    (hb₁' : b' ≡ 0 [ZMOD (p₁ : ℤ)]) (hb₂' : b' ≡ 1 [ZMOD (p₂ : ℤ)]) :
    a ≡ a' [ZMOD ((p₁ : ℤ) * (p₂ : ℤ))] ∧ b ≡ b' [ZMOD ((p₁ : ℤ) * (p₂ : ℤ))] := by
  have hcop : IsCoprime (p₁ : ℤ) (p₂ : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp₁ hp₂).mpr hne)
  refine ⟨Int.modEq_iff_dvd.mpr (hcop.mul_dvd ?_ ?_), Int.modEq_iff_dvd.mpr (hcop.mul_dvd ?_ ?_)⟩
  · exact Int.modEq_iff_dvd.mp (ha₁.trans ha₁'.symm)
  · exact Int.modEq_iff_dvd.mp (ha₂.trans ha₂'.symm)
  · exact Int.modEq_iff_dvd.mp (hb₁.trans hb₁'.symm)
  · exact Int.modEq_iff_dvd.mp (hb₂.trans hb₂'.symm)

/-- **Generating-series CRT divisibility modulo $p_1 p_2$**: for distinct primes $p_1 \neq p_2$,
$1 \le d$, and CRT idempotents $a, b \in \mathbb{Z}$ with $a \equiv 1 \pmod{p_1}$,
$a \equiv 0 \pmod{p_2}$, $b \equiv 0 \pmod{p_1}$, and $b \equiv 1 \pmod{p_2}$, every coefficient
of $\mathcal{A}_{p_1, p_2}(X)\mathcal{C}_{p_1, p_2}(X)\mathcal{C}_{p_2, p_1}(X) -
(a\,\mathcal{C}_{p_2, p_1}(X) + b\,\mathcal{C}_{p_1, p_2}(X))$
in $\mathbb{Z}\llbracket X \rrbracket$ is divisible by $p_1 p_2$. -/
theorem prime_mul_dvd_coeff_powPartitionASeries_crt {d p₁ p₂ n : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) (hd : 1 ≤ d)
    {a b : ℤ} (ha₁ : a ≡ 1 [ZMOD (p₁ : ℤ)]) (ha₂ : a ≡ 0 [ZMOD (p₂ : ℤ)])
    (hb₁ : b ≡ 0 [ZMOD (p₁ : ℤ)]) (hb₂ : b ≡ 1 [ZMOD (p₂ : ℤ)]) :
    (p₁ : ℤ) * (p₂ : ℤ) ∣ PowerSeries.coeff n
      (powPartitionASeries ℤ d p₁ p₂ * powPartitionCSeries ℤ d p₁ p₂ *
          powPartitionCSeries ℤ d p₂ p₁ -
        (PowerSeries.C a * powPartitionCSeries ℤ d p₂ p₁ +
          PowerSeries.C b * powPartitionCSeries ℤ d p₁ p₂)) := by
  let F : PowerSeries ℤ :=
    powPartitionASeries ℤ d p₁ p₂ * powPartitionCSeries ℤ d p₁ p₂ *
      powPartitionCSeries ℤ d p₂ p₁ -
      (PowerSeries.C a * powPartitionCSeries ℤ d p₂ p₁ +
        PowerSeries.C b * powPartitionCSeries ℤ d p₁ p₂)
  have hcop_nat : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hndvd₁ : ¬ p₁ ∣ p₂ := hp₁.coprime_iff_not_dvd.mp hcop_nat
  have hndvd₂ : ¬ p₂ ∣ p₁ := hp₂.coprime_iff_not_dvd.mp hcop_nat.symm
  have hmap_C : ∀ {q : ℕ} (c : ℤ) (r : ZMod q), (c : ZMod q) = r →
      PowerSeries.map (Int.castRingHom (ZMod q)) (PowerSeries.C c) = PowerSeries.C r := by
    intro q c r hcr; ext j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]; split_ifs <;> simp [hcr]
  have hdvd₁ : (p₁ : ℤ) ∣ PowerSeries.coeff n F := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : PowerSeries.map (Int.castRingHom (ZMod p₁)) F = 0 := by
      simp only [F, map_sub, map_mul, map_add, map_powPartitionASeries, map_powPartitionCSeries]
      rw [hmap_C a 1 (by simpa using (ZMod.intCast_eq_intCast_iff a 1 p₁).mpr ha₁),
        hmap_C b 0 (by simpa using (ZMod.intCast_eq_intCast_iff b 0 p₁).mpr hb₁),
        map_one, map_zero, one_mul, zero_mul, add_zero,
        powPartitionASeries_mul_powPartitionCSeries_zmod hp₁ hd hp₂.two_le hndvd₁, one_mul,
        sub_self]
    have hc := congrArg (PowerSeries.coeff n) hmap; rwa [PowerSeries.coeff_map, map_zero] at hc
  have hdvd₂ : (p₂ : ℤ) ∣ PowerSeries.coeff n F := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : PowerSeries.map (Int.castRingHom (ZMod p₂)) F = 0 := by
      simp only [F, map_sub, map_mul, map_add, map_powPartitionASeries, map_powPartitionCSeries]
      rw [hmap_C a 0 (by simpa using (ZMod.intCast_eq_intCast_iff a 0 p₂).mpr ha₂),
        hmap_C b 1 (by simpa using (ZMod.intCast_eq_intCast_iff b 1 p₂).mpr hb₂),
        map_one, map_zero, zero_mul, one_mul, zero_add,
        powPartitionASeries_comm (ZMod p₂) d p₁ p₂, mul_right_comm,
        powPartitionASeries_mul_powPartitionCSeries_zmod hp₂ hd hp₁.two_le hndvd₂, one_mul,
        sub_self]
    have hc := congrArg (PowerSeries.coeff n) hmap; rwa [PowerSeries.coeff_map, map_zero] at hc
  have hcop : IsCoprime (p₁ : ℤ) (p₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_nat
  exact hcop.mul_dvd hdvd₁ hdvd₂

/-- **Generating-series CRT inverse identity modulo $p_1 p_2$**: for distinct primes
$p_1 \neq p_2$, $1 \le d$, and CRT idempotents $a, b \in \mathbb{Z}$ with
$a \equiv 1 \pmod{p_1}$, $a \equiv 0 \pmod{p_2}$, $b \equiv 0 \pmod{p_1}$, and
$b \equiv 1 \pmod{p_2}$,
$\mathcal{A}_{p_1, p_2}(X) = a\,\mathcal{C}_{p_1, p_2}(X)^{-1} +
b\,\mathcal{C}_{p_2, p_1}(X)^{-1}$ in $(\mathbb{Z}/p_1 p_2\mathbb{Z})\llbracket X \rrbracket$.
-/
theorem powPartitionASeries_zmod_mul_eq_crt_inv {d p₁ p₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) (hd : 1 ≤ d)
    {a b : ℤ} (ha₁ : a ≡ 1 [ZMOD (p₁ : ℤ)]) (ha₂ : a ≡ 0 [ZMOD (p₂ : ℤ)])
    (hb₁ : b ≡ 0 [ZMOD (p₁ : ℤ)]) (hb₂ : b ≡ 1 [ZMOD (p₂ : ℤ)]) :
    powPartitionASeries (ZMod (p₁ * p₂)) d p₁ p₂ =
      PowerSeries.C (a : ZMod (p₁ * p₂)) *
        (((isUnit_powPartitionCSeries (ZMod (p₁ * p₂)) d p₁ p₂).unit⁻¹ :
          ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) +
      PowerSeries.C (b : ZMod (p₁ * p₂)) *
        (((isUnit_powPartitionCSeries (ZMod (p₁ * p₂)) d p₂ p₁).unit⁻¹ :
          ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) := by
  let u₁ := (isUnit_powPartitionCSeries (ZMod (p₁ * p₂)) d p₁ p₂).unit
  let u₂ := (isUnit_powPartitionCSeries (ZMod (p₁ * p₂)) d p₂ p₁).unit
  have hu₁ : (u₁ : (ZMod (p₁ * p₂))⟦X⟧) = powPartitionCSeries (ZMod (p₁ * p₂)) d p₁ p₂ :=
    (isUnit_powPartitionCSeries (ZMod (p₁ * p₂)) d p₁ p₂).unit_spec
  have hu₂ : (u₂ : (ZMod (p₁ * p₂))⟦X⟧) = powPartitionCSeries (ZMod (p₁ * p₂)) d p₂ p₁ :=
    (isUnit_powPartitionCSeries (ZMod (p₁ * p₂)) d p₂ p₁).unit_spec
  have hcleared :
      powPartitionASeries (ZMod (p₁ * p₂)) d p₁ p₂ * (u₁ : (ZMod (p₁ * p₂))⟦X⟧) *
          (u₂ : (ZMod (p₁ * p₂))⟦X⟧) =
        PowerSeries.C (a : ZMod (p₁ * p₂)) * (u₂ : (ZMod (p₁ * p₂))⟦X⟧) +
          PowerSeries.C (b : ZMod (p₁ * p₂)) * (u₁ : (ZMod (p₁ * p₂))⟦X⟧) := by
    rw [hu₁, hu₂, ← sub_eq_zero]
    have hmap :
        PowerSeries.map (Int.castRingHom (ZMod (p₁ * p₂)))
          (powPartitionASeries ℤ d p₁ p₂ * powPartitionCSeries ℤ d p₁ p₂ *
              powPartitionCSeries ℤ d p₂ p₁ -
            (PowerSeries.C a * powPartitionCSeries ℤ d p₂ p₁ +
              PowerSeries.C b * powPartitionCSeries ℤ d p₁ p₂)) = 0 := by
      ext n
      rw [PowerSeries.coeff_map, map_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p₁ * p₂)).mpr <| by
        simpa [Nat.cast_mul] using
          prime_mul_dvd_coeff_powPartitionASeries_crt (n := n) hp₁ hp₂ hne hd ha₁ ha₂ hb₁ hb₂
    simpa [map_sub, map_mul, map_add, map_powPartitionASeries, map_powPartitionCSeries,
      PowerSeries.map_C] using hmap
  have h1 : (u₁ : (ZMod (p₁ * p₂))⟦X⟧) *
      ((u₁⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : (u₂ : (ZMod (p₁ * p₂))⟦X⟧) *
      ((u₂⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc powPartitionASeries (ZMod (p₁ * p₂)) d p₁ p₂
      = (powPartitionASeries (ZMod (p₁ * p₂)) d p₁ p₂ * (u₁ : (ZMod (p₁ * p₂))⟦X⟧) *
          (u₂ : (ZMod (p₁ * p₂))⟦X⟧)) *
          ((u₁⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) *
          ((u₂⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) := by
          calc powPartitionASeries (ZMod (p₁ * p₂)) d p₁ p₂
              = powPartitionASeries (ZMod (p₁ * p₂)) d p₁ p₂ *
                  ((u₁ : (ZMod (p₁ * p₂))⟦X⟧) *
                    ((u₁⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧)) *
                  ((u₂ : (ZMod (p₁ * p₂))⟦X⟧) *
                    ((u₂⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧)) := by
                  rw [h1, h2, mul_one, mul_one]
            _ = _ := by ring
    _ = (PowerSeries.C (a : ZMod (p₁ * p₂)) * (u₂ : (ZMod (p₁ * p₂))⟦X⟧) +
          PowerSeries.C (b : ZMod (p₁ * p₂)) * (u₁ : (ZMod (p₁ * p₂))⟦X⟧)) *
          ((u₁⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) *
          ((u₂⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) := by rw [hcleared]
    _ = PowerSeries.C (a : ZMod (p₁ * p₂)) *
          ((u₁⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) *
          ((u₂ : (ZMod (p₁ * p₂))⟦X⟧) *
            ((u₂⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧)) +
        PowerSeries.C (b : ZMod (p₁ * p₂)) *
          ((u₂⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) *
          ((u₁ : (ZMod (p₁ * p₂))⟦X⟧) *
            ((u₁⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧)) := by ring
    _ = PowerSeries.C (a : ZMod (p₁ * p₂)) *
          ((u₁⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) +
        PowerSeries.C (b : ZMod (p₁ * p₂)) *
          ((u₂⁻¹ : ((ZMod (p₁ * p₂))⟦X⟧)ˣ) : (ZMod (p₁ * p₂))⟦X⟧) := by
          rw [h1, h2, mul_one, mul_one]

/-- **Repaired Chinese Remainder Theorem congruence**: for distinct primes $p_1 \neq p_2$,
$1 \le d$, and integers $a, b$ satisfying $a \equiv 1 \pmod{p_1}$, $a \equiv 0 \pmod{p_2}$,
$b \equiv 0 \pmod{p_1}$, and $b \equiv 1 \pmod{p_2}$,
$$\sum_{i_1 + i_2 + i_3 = n} A_{p_1, p_2}(i_1) C_{p_1, p_2}(i_2) C_{p_2, p_1}(i_3)
  \equiv a\, C_{p_2, p_1}(n) + b\, C_{p_1, p_2}(n) \pmod{p_1 p_2}.$$ -/
theorem sum_powPartitionA_mul_powPartitionC_crt {d p₁ p₂ n : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) (hd : 1 ≤ d)
    {a b : ℤ} (ha₁ : a ≡ 1 [ZMOD (p₁ : ℤ)]) (ha₂ : a ≡ 0 [ZMOD (p₂ : ℤ)])
    (hb₁ : b ≡ 0 [ZMOD (p₁ : ℤ)]) (hb₂ : b ≡ 1 [ZMOD (p₂ : ℤ)]) :
    (∑ x ∈ Finset.antidiagonal n,
        (powPartitionA d p₁ p₂ x.1 : ℤ) * (∑ y ∈ Finset.antidiagonal x.2,
            (powPartitionC d p₁ p₂ y.1 : ℤ) * (powPartitionC d p₂ p₁ y.2 : ℤ))) ≡
      a * (powPartitionC d p₂ p₁ n : ℤ) + b * (powPartitionC d p₁ p₂ n : ℤ)
        [ZMOD ((p₁ : ℤ) * (p₂ : ℤ))] := by
  have hdvd₁₂ := prime_mul_dvd_coeff_powPartitionASeries_crt (d := d) (n := n)
    hp₁ hp₂ hne hd ha₁ ha₂ hb₁ hb₂
  have hcoeff :
      PowerSeries.coeff n
        (powPartitionASeries ℤ d p₁ p₂ * powPartitionCSeries ℤ d p₁ p₂ *
            powPartitionCSeries ℤ d p₂ p₁ -
          (PowerSeries.C a * powPartitionCSeries ℤ d p₂ p₁ +
            PowerSeries.C b * powPartitionCSeries ℤ d p₁ p₂)) =
        (∑ x ∈ Finset.antidiagonal n,
            (powPartitionA d p₁ p₂ x.1 : ℤ) *
              (∑ y ∈ Finset.antidiagonal x.2,
                (powPartitionC d p₁ p₂ y.1 : ℤ) * (powPartitionC d p₂ p₁ y.2 : ℤ))) -
          (a * (powPartitionC d p₂ p₁ n : ℤ) + b * (powPartitionC d p₁ p₂ n : ℤ)) := by
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul, coeff_powPartitionCSeries]; congr 1
    rw [mul_assoc, PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coeff_powPartitionASeries, PowerSeries.coeff_mul]; congr 1
    refine Finset.sum_congr rfl fun y _ ↦ by simp
  rw [hcoeff] at hdvd₁₂; exact Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hdvd₁₂)

/-- **Triple-index `Finset.Iic` form of the repaired CRT congruence**. -/
theorem sum_Iic_powPartitionA_mul_powPartitionC_crt {d p₁ p₂ n : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) (hd : 1 ≤ d)
    {a b : ℤ} (ha₁ : a ≡ 1 [ZMOD (p₁ : ℤ)]) (ha₂ : a ≡ 0 [ZMOD (p₂ : ℤ)])
    (hb₁ : b ≡ 0 [ZMOD (p₁ : ℤ)]) (hb₂ : b ≡ 1 [ZMOD (p₂ : ℤ)]) :
    (∑ x ∈ (Finset.Iic n ×ˢ Finset.Iic n ×ˢ Finset.Iic n).filter (fun x ↦ x.1 + x.2.1 + x.2.2 = n),
        (powPartitionA d p₁ p₂ x.1 : ℤ) * (powPartitionC d p₁ p₂ x.2.1 : ℤ) *
          (powPartitionC d p₂ p₁ x.2.2 : ℤ)) ≡
      a * (powPartitionC d p₂ p₁ n : ℤ) + b * (powPartitionC d p₁ p₂ n : ℤ)
        [ZMOD ((p₁ : ℤ) * (p₂ : ℤ))] := by
  have hsum_eq :
      (∑ x ∈ (Finset.Iic n ×ˢ Finset.Iic n ×ˢ Finset.Iic n).filter
          (fun x ↦ x.1 + x.2.1 + x.2.2 = n),
          (powPartitionA d p₁ p₂ x.1 : ℤ) * (powPartitionC d p₁ p₂ x.2.1 : ℤ) *
            (powPartitionC d p₂ p₁ x.2.2 : ℤ)) =
        ∑ x ∈ Finset.antidiagonal n,
          (powPartitionA d p₁ p₂ x.1 : ℤ) *
            (∑ y ∈ Finset.antidiagonal x.2,
              (powPartitionC d p₁ p₂ y.1 : ℤ) * (powPartitionC d p₂ p₁ y.2 : ℤ)) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [← Finset.sum_sigma (Finset.antidiagonal n) (fun x ↦ Finset.antidiagonal x.2)
      (fun z : Σ x : ℕ × ℕ, ℕ × ℕ ↦
        (powPartitionA d p₁ p₂ z.1.1 : ℤ) * (powPartitionC d p₁ p₂ z.2.1 : ℤ) *
          (powPartitionC d p₂ p₁ z.2.2 : ℤ))]
    refine Finset.sum_bij (fun x _ ↦ ⟨(x.1, x.2.1 + x.2.2), (x.2.1, x.2.2)⟩) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
      exact ⟨by dsimp; omega, rfl⟩
    · intro x₁ _ x₂ _ h
      have h1 := congrArg (fun z : Σ x : ℕ × ℕ, ℕ × ℕ ↦ z.1.1) h
      have h2 := congrArg (fun z : Σ x : ℕ × ℕ, ℕ × ℕ ↦ z.2.1) h
      have h3 := congrArg (fun z : Σ x : ℕ × ℕ, ℕ × ℕ ↦ z.2.2) h
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ hz
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hz; dsimp at hz
      have hmem_iic :
          (a, b, c) ∈ (Finset.Iic n ×ˢ Finset.Iic n ×ˢ Finset.Iic n).filter
            (fun x ↦ x.1 + x.2.1 + x.2.2 = n) := by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
        exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
      refine ⟨(a, b, c), hmem_iic, ?_⟩; ext <;> simp [hz.2]
    · intro _ _; rfl
  rw [hsum_eq]; exact sum_powPartitionA_mul_powPartitionC_crt hp₁ hp₂ hne hd ha₁ ha₂ hb₁ hb₂

/-! ### Andrews' identity $A_{2, p_2}(n) = D_{p_2}(n)$ -/

private noncomputable def boundedGeomPoly (R : Type*) [CommRing R] (m q : ℕ) : PowerSeries R :=
  ∑ r ∈ Finset.range q, (PowerSeries.X : PowerSeries R) ^ (r * m)

private lemma coeff_boundedGeomPoly (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (q j : ℕ) :
    PowerSeries.coeff j (boundedGeomPoly R m q) = if m ∣ j ∧ j / m < q then 1 else 0 := by
  rw [boundedGeomPoly, map_sum]; simp_rw [PowerSeries.coeff_X_pow]
  by_cases hj : m ∣ j ∧ j / m < q
  · rw [ite_eq_left hj]; obtain ⟨r, hr_eq⟩ := hj.1
    have hr_lt : r < q := by
      rw [hr_eq, Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hm)] at hj; exact hj.2
    rw [Finset.sum_eq_single r]
    · simp [hr_eq, mul_comm]
    · intro s _ hsr; rw [ite_eq_right]; intro h
      exact hsr (Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) (by linarith [hr_eq]))
    · intro hr_not; exact absurd (Finset.mem_range.mpr hr_lt) hr_not
  · rw [ite_eq_right hj]; refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [ite_eq_right]; intro h; apply hj
    obtain ⟨r', hr'⟩ : ∃ r', j = m * r' := ⟨r, by rw [h, mul_comm]⟩
    refine ⟨⟨r', hr'⟩, ?_⟩; subst h
    rw [mul_comm, Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hm)]
    exact Finset.mem_range.mp hr

private lemma boundedGeomPoly_mul_oneSubXPowUnit (R : Type*) [CommRing R]
    (m q : ℕ) (hm : m ≠ 0) (hq : q ≠ 0) :
    boundedGeomPoly R m q *
      ((PowerSeries.oneSubXPowUnit R m hm : (PowerSeries R)ˣ) : PowerSeries R) =
      ((PowerSeries.oneSubXPowUnit R (q * m) (mul_ne_zero hq hm) : (PowerSeries R)ˣ) :
        PowerSeries R) := by
  rw [boundedGeomPoly, PowerSeries.val_oneSubXPowUnit, PowerSeries.val_oneSubXPowUnit]
  have hpow : ∀ r : ℕ, (PowerSeries.X : PowerSeries R) ^ (r * m) =
      ((PowerSeries.X : PowerSeries R) ^ m) ^ r := fun r ↦ by rw [← pow_mul, mul_comm]
  simp_rw [hpow]
  calc (∑ r ∈ Finset.range q, ((PowerSeries.X : PowerSeries R) ^ m) ^ r) *
        (1 - PowerSeries.X ^ m)
      = -((∑ r ∈ Finset.range q, ((PowerSeries.X : PowerSeries R) ^ m) ^ r) *
          (PowerSeries.X ^ m - 1)) := by ring
    _ = -(((PowerSeries.X : PowerSeries R) ^ m) ^ q - 1) := by rw [geom_sum_mul]
    _ = 1 - ((PowerSeries.X : PowerSeries R) ^ m) ^ q := by ring

private lemma sum_finset_sum_replicate (s : Finset ℕ) (l w : ℕ → ℕ) :
    (∑ k ∈ s, Multiset.replicate (l k) (w k)).sum = ∑ k ∈ s, w k * l k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      mul_comm, ih, Finset.sum_insert ha]

private lemma count_finset_sum_replicate {s : Finset ℕ} {l w : ℕ → ℕ}
    (hw_inj : Function.Injective w) {k : ℕ} (hk : k ∈ s) :
    (∑ j ∈ s, Multiset.replicate (l j) (w j)).count (w k) = l k := by
  rw [Multiset.count_sum', Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; rw [Multiset.count_replicate, ite_eq_right]; intro h; exact hjk (hw_inj h)
  · intro hnot; exact absurd hk hnot

/-- **Finite-cutoff product formula for $\mathcal{D}_{p_2}(X)$**: for `1 ≤ d`, `2 ≤ p₂`, and
`n ≤ N`, the `n`-th coefficient of `powPartitionDSeries` equals the `n`-th coefficient of
$\prod_{k < N,\; \mathrm{Odd}(k + 1)} \sum_{r = 0}^{p_2^d - 1} X^{r (k + 1)^d}$. -/
theorem coeff_powPartitionDSeries_eq_coeff_prod (R : Type*) [CommRing R]
    {d p₂ n N : ℕ} (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) (hn : n ≤ N) :
    PowerSeries.coeff n (powPartitionDSeries R d p₂) = PowerSeries.coeff n
        (∏ k ∈ (Finset.range N).filter (fun k ↦ Odd (k + 1)),
          ∑ r ∈ Finset.range (p₂ ^ d), (PowerSeries.X : PowerSeries R) ^ (r * (k + 1) ^ d)) := by
  let s : Finset ℕ := (Finset.range N).filter fun k ↦ Odd (k + 1)
  let wt : ℕ → ℕ+ := fun k ↦ ⟨(k + 1) ^ d, pow_pos (Nat.succ_pos k) d⟩
  let basePoly : PowerSeries R := boundedGeomPoly R 1 (p₂ ^ d)
  have hexp_eq :
      (∏ k ∈ s, ∑ r ∈ Finset.range (p₂ ^ d), (PowerSeries.X : PowerSeries R) ^ (r * (k + 1) ^ d)) =
        ∏ k ∈ s, PowerSeries.expand (wt k) (wt k).ne_zero basePoly := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [basePoly, boundedGeomPoly, mul_one, map_sum, map_pow, PowerSeries.expand_X,
      ← pow_mul, mul_comm, wt, PNat.mk_coe]
  rw [hexp_eq, PowerSeries.coeff_prod_expand s wt (fun _ ↦ basePoly) n, coeff_powPartitionDSeries,
    powPartitionD_def]
  have hterm :
      (∑ l ∈ s.weightedFinsuppAntidiag wt n, ∏ k ∈ s, PowerSeries.coeff (l k) basePoly) =
        (#((s.weightedFinsuppAntidiag wt n).filter fun l ↦ ∀ k ∈ s, l k < p₂ ^ d) : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlt : ∀ k ∈ s, l k < p₂ ^ d
    · rw [ite_eq_left hlt, Nat.cast_one]
      refine Finset.prod_eq_one fun k hk ↦ ?_; simp [basePoly, coeff_boundedGeomPoly, hlt k hk]
    · rw [ite_eq_right hlt, Nat.cast_zero]
      push Not at hlt; obtain ⟨k₀, hk₀s, hk₀_ge⟩ := hlt
      refine Finset.prod_eq_zero hk₀s ?_
      simp [basePoly, coeff_boundedGeomPoly, not_lt.mpr hk₀_ge]
  rw [hterm]; congr 1
  have hmem_s : ∀ {p : Nat.Partition n},
      p ∈ Nat.Partition.restricted n (IsOddPowPart d) →
      ∀ {m : ℕ}, m ∈ p.parts → ∃ k ∈ s, (k + 1) ^ d = m := by
    intro p hp m hm; obtain ⟨j, hjodd, rfl⟩ := (Finset.mem_filter.mp hp).2 m hm
    have hjpos : 0 < j := hjodd.pos
    have hjN : j ≤ N :=
      (self_le_pow_of_one_le hd).trans ((Nat.Partition.le_of_mem_parts hm).trans hn)
    refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rwa [Nat.sub_add_cancel hjpos]
    · rw [Nat.sub_add_cancel hjpos]
  refine Finset.card_bij
    (fun p hp ↦ Finsupp.onFinset s (fun k ↦ p.parts.count ((k + 1) ^ d)) fun k hk ↦ by
      have hmem : (k + 1) ^ d ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hk)
      obtain ⟨j, hjs, hjeq⟩ := hmem_s (Finset.mem_inter.mp hp).1 hmem
      obtain rfl : j = k := by have := pow_inj_of_one_le hd hjeq; omega
      exact hjs) ?_ ?_ ?_
  · intro p hp; obtain ⟨hp_odd, hp_cnt⟩ := Finset.mem_inter.mp hp
    rw [Finset.mem_filter, Finset.mem_weightedFinsuppAntidiag]
    refine ⟨⟨Finsupp.support_onFinset_subset, ?_⟩, fun k _ ↦ ?_⟩
    · simp only [Finsupp.onFinset_apply, wt, PNat.mk_coe]
      have hsum_parts :
          (∑ k ∈ s, (k + 1) ^ d * p.parts.count ((k + 1) ^ d)) =
            ∑ m ∈ p.parts.toFinset, m * p.parts.count m := by
        refine Finset.sum_bij_ne_zero (fun k _ _ ↦ (k + 1) ^ d) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
        · intro k _ hne; exact Multiset.mem_toFinset.mpr
            (Multiset.count_pos.mp (Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)))
        · intro k₁ _ _ k₂ _ _ h; have hk := pow_inj_of_one_le hd h; omega
        · intro m hm _; obtain ⟨k, hks, hkeq⟩ := hmem_s hp_odd (Multiset.mem_toFinset.mp hm)
          exact ⟨k, hks, by rw [hkeq]; exact ‹m * p.parts.count m ≠ 0›, hkeq⟩
      have hms : (∑ m ∈ p.parts.toFinset, m * p.parts.count m) = p.parts.sum := by
        have h := Finset.sum_multiset_map_count p.parts (fun x : ℕ ↦ x)
        simpa [smul_eq_mul, mul_comm] using h.symm
      rw [hsum_parts, hms, p.parts_sum]
    · simp only [Finsupp.onFinset_apply]
      by_cases hmem : (k + 1) ^ d ∈ p.parts
      · exact (Finset.mem_filter.mp hp_cnt).2 ((k + 1) ^ d) hmem
      · rw [Multiset.count_eq_zero.mpr hmem]; exact pow_pos (by omega) d
  · intro p₁ hp₁ p₂ hp₂ h; ext1; rw [Multiset.ext]; intro m
    by_cases hm : ∃ k ∈ s, (k + 1) ^ d = m
    · obtain ⟨k, _, rfl⟩ := hm
      simpa [Finsupp.onFinset_apply] using congrArg (fun f : ℕ →₀ ℕ ↦ f k) h
    · have hnot₁ : m ∉ p₁.parts := fun hmem ↦ hm (hmem_s (Finset.mem_inter.mp hp₁).1 hmem)
      have hnot₂ : m ∉ p₂.parts := fun hmem ↦ hm (hmem_s (Finset.mem_inter.mp hp₂).1 hmem)
      rw [Multiset.count_eq_zero.mpr hnot₁, Multiset.count_eq_zero.mpr hnot₂]
  · intro l hl; rw [Finset.mem_filter, Finset.mem_weightedFinsuppAntidiag] at hl
    let p : Nat.Partition n :=
      { parts := ∑ k ∈ s, Multiset.replicate (l k) ((k + 1) ^ d)
        parts_pos := fun {m} hm ↦ by
          rw [Multiset.mem_sum] at hm; obtain ⟨k, _, hm⟩ := hm
          rw [(Multiset.mem_replicate.mp hm).2]; exact pow_pos (Nat.succ_pos k) d
        parts_sum := by rw [sum_finset_sum_replicate]; exact hl.1.2 }
    have hw_inj : Function.Injective (fun j : ℕ ↦ (j + 1) ^ d) :=
      fun j₁ j₂ h ↦ by have := pow_inj_of_one_le hd h; omega
    refine ⟨p, Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, p]
      intro m hm; rw [Multiset.mem_sum] at hm; obtain ⟨k, hks, hm⟩ := hm
      rw [(Multiset.mem_replicate.mp hm).2]; exact ⟨k + 1, (Finset.mem_filter.mp hks).2, rfl⟩
    · simp only [Nat.Partition.countRestricted, Finset.mem_filter, Finset.mem_univ, true_and, p]
      intro m hm; rw [Multiset.mem_sum] at hm; obtain ⟨k, hks, hm⟩ := hm
      rw [(Multiset.mem_replicate.mp hm).2, count_finset_sum_replicate hw_inj hks]
      exact hl.2 k hks
    · ext k; simp only [Finsupp.onFinset_apply, p]
      by_cases hks : k ∈ s
      · exact count_finset_sum_replicate hw_inj hks
      · have hzero : l k = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hks (hl.1.1 hmem)
        rw [hzero, Multiset.count_eq_zero.mpr]; intro hmem
        rw [Multiset.mem_sum] at hmem; obtain ⟨j, hjs, hmem⟩ := hmem
        have hkj : k = j := hw_inj (Multiset.mem_replicate.mp hmem).2
        subst hkj; exact hks hjs

/-- **Generating-series form of Andrews' identity**: over any commutative ring `R`, for `1 ≤ d`,
`2 ≤ p₂`, and `Odd p₂`, $\mathcal{A}_{2, p_2}(X) = \mathcal{D}_{p_2}(X)$ in
$R\llbracket X \rrbracket$. -/
theorem powPartitionASeries_two_eq_powPartitionDSeries (R : Type*) [CommRing R]
    {d p₂ : ℕ} (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) (hodd : Odd p₂) :
    powPartitionASeries R d 2 p₂ = powPartitionDSeries R d p₂ := by
  ext n; have hcop : Nat.Coprime 2 p₂ := Nat.coprime_two_left.mpr hodd
  rw [coeff_powPartitionASeries_eq_coeff_prod R hd le_rfl hp₂ hcop le_rfl,
    coeff_powPartitionDSeries_eq_coeff_prod R hd hp₂ le_rfl]
  let s_odd : Finset ℕ := (Finset.range n).filter fun k ↦ Odd (k + 1)
  have hodd_filter : ((Finset.range n).filter fun k ↦ ¬ 2 ∣ (k + 1)) = s_odd := by
    ext k; simp [s_odd, Nat.odd_iff, Nat.two_dvd_ne_zero]
  let u₂ : ℕ → (PowerSeries R)ˣ := fun m ↦ subUnit R (p₂ ^ d * m)
  have hu₂ : ∀ m : ℕ, (PowerSeries.X : PowerSeries R) ^ m ∣ (u₂ m : PowerSeries R) - 1 := fun m ↦
    (pow_dvd_pow _ (Nat.le_mul_of_pos_left m (pow_pos (by omega) d))).trans
      (X_pow_dvd_subUnit_sub_one R _)
  have hdvd₁ :=
    X_pow_succ_dvd_prod_filter_sub_prod_ratio R (subUnit R) (X_pow_dvd_subUnit_sub_one R)
      (d := d) (q := 2) (n := n) (N := n) hd le_rfl le_rfl (-1)
  have hdvd₂ := X_pow_succ_dvd_prod_filter_sub_prod_ratio R u₂ hu₂
    (d := d) (q := 2) (n := n) (N := n) hd le_rfl le_rfl 1
  rw [hodd_filter] at hdvd₁ hdvd₂
  have hsu_eq : ∀ {m : ℕ} (hm : m ≠ 0), PowerSeries.oneSubXPowUnit R m hm = subUnit R m :=
    fun hm ↦ (subUnit_eq hm).symm
  have hsplitA :
      (∏ k ∈ Finset.range n,
        (((PowerSeries.oneSubXPowUnit R ((2 * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by decide) (Nat.succ_ne_zero k)))) *
            (PowerSeries.oneSubXPowUnit R ((p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (by omega) (Nat.succ_ne_zero k)))) *
            (PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
              (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ *
            (PowerSeries.oneSubXPowUnit R ((2 * p₂ * (k + 1)) ^ d)
              (pow_ne_zero d (mul_ne_zero (mul_ne_zero (by decide) (by omega))
                (Nat.succ_ne_zero k))))⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) =
        (∏ k ∈ Finset.range n,
          (((subUnit R ((k + 1) ^ d) ^ (-1 : ℤ) * subUnit R ((2 * (k + 1)) ^ d) ^ (-(-1 : ℤ)) :
              (PowerSeries R)ˣ) : PowerSeries R))) *
        (∏ k ∈ Finset.range n,
          (((u₂ ((k + 1) ^ d) ^ (1 : ℤ) * u₂ ((2 * (k + 1)) ^ d) ^ (-(1 : ℤ)) :
              (PowerSeries R)ˣ) : PowerSeries R))) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Units.val_mul]; congr 1; dsimp only [u₂]
    rw [hsu_eq, hsu_eq, hsu_eq, hsu_eq, neg_neg, zpow_one, zpow_one, zpow_neg_one, zpow_neg_one]
    have hp2_1 : p₂ ^ d * (k + 1) ^ d = (p₂ * (k + 1)) ^ d := (mul_pow p₂ (k + 1) d).symm
    have hp2_2 : p₂ ^ d * (2 * (k + 1)) ^ d = (2 * p₂ * (k + 1)) ^ d := by
      rw [← mul_pow]; congr 1; ring
    rw [hp2_1, hp2_2]; ac_rfl
  have hodd_mul :
      (∏ k ∈ s_odd, (((subUnit R ((k + 1) ^ d) ^ (-1 : ℤ) : (PowerSeries R)ˣ) : PowerSeries R))) *
        (∏ k ∈ s_odd, (((u₂ ((k + 1) ^ d) ^ (1 : ℤ) : (PowerSeries R)ˣ) : PowerSeries R))) =
        ∏ k ∈ s_odd, boundedGeomPoly R ((k + 1) ^ d) (p₂ ^ d) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk_ne : (k + 1) ^ d ≠ 0 := pow_ne_zero d (Nat.succ_ne_zero k)
    have hq_ne : p₂ ^ d ≠ 0 := pow_ne_zero d (by omega)
    have hgeom := boundedGeomPoly_mul_oneSubXPowUnit R ((k + 1) ^ d) (p₂ ^ d) hk_ne hq_ne
    dsimp only [u₂]
    rw [subUnit_eq hk_ne, subUnit_eq (mul_ne_zero hq_ne hk_ne), zpow_neg_one, zpow_one,
      ← hgeom, mul_comm, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hdvd_comb := X_pow_dvd_mul_sub_mul hdvd₁ hdvd₂
  rw [hodd_mul, ← hsplitA] at hdvd_comb
  exact (X_pow_succ_dvd_iff_coeff_eq.mp hdvd_comb n le_rfl).symm

/-- **Andrews' identity**: for `1 ≤ d`, `2 ≤ p₂`, `Odd p₂`, and all `n : ℕ`,
$A_{2, p_2}(n) = D_{p_2}(n)$. -/
theorem powPartitionA_two_eq_powPartitionD {d p₂ n : ℕ}
    (hd : 1 ≤ d) (hp₂ : 2 ≤ p₂) (hodd : Odd p₂) :
    powPartitionA d 2 p₂ n = powPartitionD d p₂ n :=
  Nat.cast_injective (R := ℤ) <| by
    simpa using congrArg (PowerSeries.coeff n)
      (powPartitionASeries_two_eq_powPartitionDSeries ℤ hd hp₂ hodd)

/-! ### Joint intended-domain non-vacuity witness -/

/-- **Joint intended-domain non-vacuity witness**: verifies non-triviality and joint satisfaction
of the parity congruence ($p_1 = 2, p_2 = 3$), the modulo-$p_1$ convolution congruence
($p_1 = 3, p_2 = 2$), the repaired Chinese Remainder Theorem congruence ($p_1 = 3, p_2 = 2$,
$a = 4, b = 3$), and Andrews' identity ($A_{2, 3}(n) = D_3(n)$) for $d = 2$. -/
theorem intended_domain_congruences_witness :
    (1 ≤ 2 ∧ 2 ≤ 3 ∧ Odd 3 ∧
      powPartitionA 2 2 3 9 = 1 ∧ powPartitionD 2 3 9 = 1 ∧
      powPartitionA 2 2 3 9 = powPartitionD 2 3 9 ∧
      powPartitionA 2 2 3 1 ≡ powPartitionB 2 2 3 1 [MOD 2]) ∧
    (1 ≤ 2 ∧ Nat.Prime 3 ∧ 3 ≤ 3 ∧ 2 ≤ 2 ∧ ¬ 3 ∣ 2 ∧
      (∑ i ∈ Finset.range 2, powPartitionA 2 3 2 i * powPartitionC 2 3 2 (1 - i)) ≡ 0 [MOD 3]) ∧
    ((4 : ℤ) ≡ 1 [ZMOD 3] ∧ (4 : ℤ) ≡ 0 [ZMOD 2] ∧ (3 : ℤ) ≡ 0 [ZMOD 3] ∧ (3 : ℤ) ≡ 1 [ZMOD 2] ∧
      (∑ x ∈ Finset.antidiagonal 1, (powPartitionA 2 3 2 x.1 : ℤ) * (∑ y ∈ Finset.antidiagonal x.2,
              (powPartitionC 2 3 2 y.1 : ℤ) * (powPartitionC 2 2 3 y.2 : ℤ))) ≡
        (4 : ℤ) * (powPartitionC 2 2 3 1 : ℤ) + (3 : ℤ) * (powPartitionC 2 3 2 1 : ℤ)
          [ZMOD (3 * 2 : ℤ)]) := by
  refine ⟨⟨by decide, by decide, by decide, powPartition_two_three_small_values.2.2.2.1,
      powPartitionD_two_three_nine, powPartitionA_two_eq_powPartitionD (by decide) (by decide)
        (by decide), powPartitionA_two_congr_powPartitionB (by decide) (by decide) (by decide)⟩,
    ⟨by decide, by decide, by decide, by decide, by decide,
      sum_powPartitionA_mul_powPartitionC_congr_zero (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩,
    ⟨by decide, by decide, by decide, by decide,
      sum_powPartitionA_mul_powPartitionC_crt (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩⟩

end Papers.arxiv_2102_05355
