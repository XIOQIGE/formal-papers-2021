module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Roman'kov, "Multiparty secret
   sharing based on hidden multipliers", arXiv:2108.06967, https://arxiv.org/abs/2108.06967.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2108_06967.HiddenMultiplier

import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Multiparty Secret Sharing Schemes: Versions 1 and 2 (Section 4)

Formalization of Section 4 (`sec:4`, `main.tex:207-270`) of Vitaly Roman'kov,
*Multiparty secret sharing based on hidden multipliers* (`arXiv:2108.06967`).

## Main definitions

* `Papers.arxiv_2108_06967.version1Ciphertext` and `Papers.arxiv_2108_06967.version1Eval`:
  ciphertext construction and coalition exponentiation for Version 1 (`main.tex:213-235`).
* `Papers.arxiv_2108_06967.version2Ciphertext` and `Papers.arxiv_2108_06967.version2Eval`:
  ciphertext construction and coalition exponentiation for Version 2 (`main.tex:246-270`).

## Main results

* `Papers.arxiv_2108_06967.foldl_pow_eq_pow_prod`: sequential coalition exponentiation in any
  order equals exponentiation by the product of the coalition's shares.
* `Papers.arxiv_2108_06967.not_mem_of_coprime_exponent_factor`: general coprime-exponent
  obstruction preventing an unqualified coalition from cancelling a missing hidden multiplier.
* `Papers.arxiv_2108_06967.version1_recover_sub_one`,
  `Papers.arxiv_2108_06967.version1_recover_add_one`,
  `Papers.arxiv_2108_06967.version1_unqualified_not_mem`,
  `Papers.arxiv_2108_06967.version1_nonmonotone_sub_one`, and
  `Papers.arxiv_2108_06967.version1_nonmonotone_add_one`: correctness for exact qualified
  coalitions, failure of coalitions missing a member, and non-monotonicity under outsider
  interference in Version 1.
* `Papers.arxiv_2108_06967.exists_version2_shares`,
  `Papers.arxiv_2108_06967.version2_step`,
  `Papers.arxiv_2108_06967.version2_recover`,
  `Papers.arxiv_2108_06967.version2_unqualified_not_mem`, and
  `Papers.arxiv_2108_06967.version2_recover_iff_accessStructure`: CRT existence of Version 2
  shares, single-step factor elimination with order preservation of remaining multipliers,
  monotone correctness, unqualified failure, and exact match with
  `Cslib.Crypto.Protocols.SecretSharing.AccessStructure.ofSets {Q}`.
-/

public section

namespace Papers.arxiv_2108_06967

/-- Sequential exponentiation by a list of share exponents equals a single exponentiation by
their product (`main.tex:225, 260, 334`). -/
theorem foldl_pow_eq_pow_prod {ι G : Type*} [Monoid G] (s : ι → ℕ) (L : List ι) (c : G) :
    L.foldl (fun acc j ↦ acc ^ s j) c = c ^ (L.map s).prod := by
  induction L generalizing c with
  | nil => simp only [List.foldl_nil, List.map_nil, List.prod_nil, pow_one]
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, pow_mul]

/-- Coprime-exponent obstruction: in a commutative group `G`, if `v ≠ 1` has `v ^ a = 1`, `y` and
every element of `F` have `b`-th power `1`, and `a` is coprime to both `b` and `e`, then
`(v * y) ^ e ∉ F`. -/
theorem not_mem_of_coprime_exponent_factor {G : Type*} [CommGroup G]
    {F : Subgroup G} {v y : G} {a b e : ℕ}
    (hv_ne : v ≠ 1) (hv_pow : v ^ a = 1) (hy_pow : y ^ b = 1)
    (hF_pow : ∀ m ∈ F, m ^ b = 1)
    (hab : Nat.Coprime a b) (hae : Nat.Coprime a e) :
    (v * y) ^ e ∉ F := by
  intro hmem
  have h1 : ((v * y) ^ e) ^ b = 1 := hF_pow _ hmem
  have hv_eb : v ^ (e * b) = 1 := by
    calc v ^ (e * b)
        = (v ^ e) ^ b * (y ^ b) ^ e := by rw [pow_mul, hy_pow, one_pow, mul_one]
      _ = (v ^ e) ^ b * (y ^ e) ^ b := by rw [pow_right_comm y b e]
      _ = ((v * y) ^ e) ^ b := by rw [← mul_pow, ← mul_pow]
      _ = 1 := h1
  have hd1 : orderOf v ∣ a := orderOf_dvd_of_pow_eq_one hv_pow
  have hd2 : orderOf v ∣ e * b := orderOf_dvd_of_pow_eq_one hv_eb
  have hcop : Nat.Coprime a (e * b) := hae.mul_right hab
  have hdg : orderOf v ∣ Nat.gcd a (e * b) := Nat.dvd_gcd hd1 hd2
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdg
  exact hv_ne (orderOf_eq_one_iff.mp hdg)

private lemma prod_pow_eq_one_of_dvd {ι G : Type*} [CommMonoid G]
    {s : Finset ι} {f : ι → G} {t : ι → ℕ} {e : ℕ}
    (hf : ∀ i ∈ s, f i ^ t i = 1) (hdvd : ∀ i ∈ s, t i ∣ e) :
    (∏ i ∈ s, f i) ^ e = 1 := by
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one (fun i hi ↦ ?_)
  rcases hdvd i hi with ⟨k, hk⟩
  rw [hk, pow_mul, hf i hi, one_pow]

/-! ### Version 1 (`main.tex:213-235`) -/

/-- Version 1 ciphertext (`main.tex:224`): for a target coalition `Q`, hidden multipliers `v i`
(`i ∈ Q`), and secret `m`, Alice transmits `(∏ i ∈ Q, v i) * m ^ (∏ i ∈ Qᶜ, t i)`. -/
def version1Ciphertext {ι G : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid G]
    (t : ι → ℕ) (Q : Finset ι) (v : ι → G) (m : G) : G :=
  (∏ i ∈ Q, v i) * m ^ (∏ i ∈ Qᶜ, t i)

/-- For the grand coalition `Finset.univ`, the Version 1 ciphertext simplifies to
`(∏ i, v i) * m`. -/
theorem version1Ciphertext_univ {ι G : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid G]
    (t : ι → ℕ) (v : ι → G) (m : G) :
    version1Ciphertext t Finset.univ v m = (∏ i, v i) * m := by
  unfold version1Ciphertext
  simp only [Finset.compl_univ, Finset.prod_empty, pow_one]

/-- Coalition evaluation in Version 1 (`main.tex:225`): members of `C` raise `c` sequentially to
their shares `t j`, producing `c ^ (∏ j ∈ C, t j)`. -/
def version1Eval {ι G : Type*} [Monoid G] (t : ι → ℕ) (C : Finset ι) (c : G) : G :=
  c ^ (∏ j ∈ C, t j)

/-- Version 1 recovery for `d = t - 1` (`main.tex:225-226`): the exact qualified coalition `Q`
recovers `m`. -/
theorem version1_recover_sub_one {ι G : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid G]
    {t : ι → ℕ} {d : ℕ} {Q : Finset ι} {v : ι → G} {m : G}
    (hd : d + 1 = ∏ i, t i) (hv : ∀ i ∈ Q, v i ^ t i = 1) (hm : m ^ d = 1) :
    version1Eval t Q (version1Ciphertext t Q v m) = m := by
  unfold version1Eval version1Ciphertext
  rw [mul_pow]
  have hv1 : (∏ i ∈ Q, v i) ^ (∏ j ∈ Q, t j) = 1 :=
    prod_pow_eq_one_of_dvd hv (fun i hi ↦ Finset.dvd_prod_of_mem t hi)
  have hprod : (∏ i ∈ Qᶜ, t i) * (∏ j ∈ Q, t j) = ∏ i, t i := by
    rw [mul_comm]
    exact Finset.prod_mul_prod_compl Q t
  rw [hv1, one_mul, ← pow_mul, hprod, ← hd, pow_succ, hm, one_mul]

/-- Version 1 recovery for `d = t + 1` (`main.tex:227-229`): the exact qualified coalition `Q`
obtains `m⁻¹` and recovers `m` by inversion. -/
theorem version1_recover_add_one {ι G : Type*} [Fintype ι] [DecidableEq ι] [CommGroup G]
    {t : ι → ℕ} {d : ℕ} {Q : Finset ι} {v : ι → G} {m : G}
    (hd : d = (∏ i, t i) + 1) (hv : ∀ i ∈ Q, v i ^ t i = 1) (hm : m ^ d = 1) :
    version1Eval t Q (version1Ciphertext t Q v m) = m⁻¹ ∧
    (version1Eval t Q (version1Ciphertext t Q v m))⁻¹ = m := by
  have hinv : version1Eval t Q (version1Ciphertext t Q v m) = m⁻¹ := by
    unfold version1Eval version1Ciphertext
    rw [mul_pow]
    have hv1 : (∏ i ∈ Q, v i) ^ (∏ j ∈ Q, t j) = 1 :=
      prod_pow_eq_one_of_dvd hv (fun i hi ↦ Finset.dvd_prod_of_mem t hi)
    have hprod : (∏ i ∈ Qᶜ, t i) * (∏ j ∈ Q, t j) = ∏ i, t i := by
      rw [mul_comm]
      exact Finset.prod_mul_prod_compl Q t
    rw [hv1, one_mul, ← pow_mul, hprod]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, ← hd, hm]
  exact ⟨hinv, by rw [hinv, inv_inv]⟩

/-- Failure of coalitions missing a member in Version 1 (`main.tex:232`):
if `i₀ ∈ Q \ C` and `v i₀ ≠ 1`, then coalition `C` cannot eliminate `v i₀` and its output does not
even belong to the secret subgroup `F` (so it differs from both `m` and `m⁻¹`). -/
theorem version1_unqualified_not_mem {ι G : Type*} [Fintype ι] [DecidableEq ι] [CommGroup G]
    {t : ι → ℕ} {d : ℕ} {F : Subgroup G} {Q C : Finset ι} {v : ι → G} {m : G} {i₀ : ι}
    (ht_cop : Pairwise (fun i j ↦ Nat.Coprime (t i) (t j)))
    (hd_cop : ∀ i, Nat.Coprime (t i) d)
    (hv : ∀ i ∈ Q, v i ^ t i = 1) (hF : ∀ x ∈ F, x ^ d = 1) (hm : m ∈ F)
    (hi₀Q : i₀ ∈ Q) (hi₀C : i₀ ∉ C) (hv₀ : v i₀ ≠ 1) :
    version1Eval t C (version1Ciphertext t Q v m) ∉ F := by
  unfold version1Eval version1Ciphertext
  have hsplit : (∏ i ∈ Q, v i) * m ^ (∏ i ∈ Qᶜ, t i) =
      v i₀ * ((∏ i ∈ Q.erase i₀, v i) * m ^ (∏ i ∈ Qᶜ, t i)) := by
    rw [← Finset.mul_prod_erase Q v hi₀Q, mul_assoc]
  rw [hsplit]
  set b := d * ∏ i ∈ Q.erase i₀, t i
  refine not_mem_of_coprime_exponent_factor (a := t i₀) (b := b) hv₀ (hv i₀ hi₀Q) ?_ ?_ ?_ ?_
  · rw [mul_pow]
    have h1 : (∏ i ∈ Q.erase i₀, v i) ^ b = 1 :=
      prod_pow_eq_one_of_dvd (fun i hi ↦ hv i (Finset.mem_of_mem_erase hi))
        (fun i hi ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem t hi) d)
    have h2 : (m ^ (∏ i ∈ Qᶜ, t i)) ^ b = 1 := by
      rw [← pow_mul, show (∏ i ∈ Qᶜ, t i) * b = d * ((∏ i ∈ Qᶜ, t i) * ∏ i ∈ Q.erase i₀, t i)
        by simp only [b]; ring, pow_mul, hF m hm, one_pow]
    rw [h1, h2, mul_one]
  · intro x hx
    simp only [b, pow_mul, hF x hx, one_pow]
  · refine (hd_cop i₀).mul_right ?_
    exact Nat.Coprime.prod_right (fun i hi ↦ ht_cop (Finset.ne_of_mem_erase hi).symm)
  · exact Nat.Coprime.prod_right (fun j hj ↦ ht_cop (fun h ↦ hi₀C (h ▸ hj)))

private lemma version1_outsider_exp_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ι → ℕ} {Q C : Finset ι}
    (hQC : Q ⊂ C) (hQ : Q.Nonempty) (ht2 : ∀ i, 2 ≤ t i) :
    2 ≤ ∏ j ∈ C \ Q, t j ∧ 2 * (∏ j ∈ C \ Q, t j) ≤ ∏ i, t i := by
  have hE : (C \ Q).Nonempty := Finset.sdiff_nonempty.mpr (Finset.not_subset.mpr
    (let ⟨x, hxC, hxQ⟩ := Finset.exists_of_ssubset hQC; ⟨x, hxC, hxQ⟩))
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨q₀, hq₀⟩ := hQ
  have ht1 : ∀ i, 1 ≤ t i := fun i ↦ by have := ht2 i; omega
  have hk2 : 2 ≤ ∏ j ∈ C \ Q, t j := by
    calc 2 ≤ t e₀ := ht2 e₀
      _ ≤ ∏ j ∈ C \ Q, t j := Finset.single_le_prod (fun j _ ↦ ht1 j) he₀
  have hq2 : 2 ≤ ∏ j ∈ Q, t j := by
    calc 2 ≤ t q₀ := ht2 q₀
      _ ≤ ∏ j ∈ Q, t j := Finset.single_le_prod (fun j _ ↦ ht1 j) hq₀
  have hprod_C : (∏ j ∈ Q, t j) * (∏ j ∈ C \ Q, t j) = ∏ j ∈ C, t j := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQC.subset]
  have hC_le : ∏ j ∈ C, t j ≤ ∏ i, t i :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ C) (fun i _ _ ↦ ht1 i)
  refine ⟨hk2, ?_⟩
  calc 2 * (∏ j ∈ C \ Q, t j)
      ≤ (∏ j ∈ Q, t j) * (∏ j ∈ C \ Q, t j) := Nat.mul_le_mul_right _ hq2
    _ = ∏ j ∈ C, t j := hprod_C
    _ ≤ ∏ i, t i := hC_le

/-- Non-monotonicity of Version 1 for `d = t - 1` (`main.tex:234`):
if any outside participant interferes (`Q ⊂ C`, with `Q` nonempty and all `t i ≥ 2`), a secret `m`
of maximal order `d` is NOT recovered by `C`. -/
theorem version1_nonmonotone_sub_one {ι G : Type*} [Fintype ι] [DecidableEq ι] [CommGroup G]
    {t : ι → ℕ} {d : ℕ} {Q C : Finset ι} {v : ι → G} {m : G}
    (hd : d + 1 = ∏ i, t i) (hQC : Q ⊂ C) (hQ : Q.Nonempty) (ht2 : ∀ i, 2 ≤ t i)
    (hv : ∀ i ∈ Q, v i ^ t i = 1) (hm : orderOf m = d) :
    version1Eval t C (version1Ciphertext t Q v m) ≠ m := by
  have hm_pow : m ^ d = 1 := hm ▸ pow_orderOf_eq_one m
  have hprod_C : ∏ j ∈ C, t j = (∏ j ∈ Q, t j) * (∏ j ∈ C \ Q, t j) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQC.subset]
  have heval : version1Eval t C (version1Ciphertext t Q v m) = m ^ (∏ j ∈ C \ Q, t j) := by
    change (version1Ciphertext t Q v m) ^ (∏ j ∈ C, t j) = _
    rw [hprod_C, pow_mul]
    exact congrArg (· ^ (∏ j ∈ C \ Q, t j)) (version1_recover_sub_one hd hv hm_pow)
  rw [heval]
  obtain ⟨hk2, hk_bound⟩ := version1_outsider_exp_bounds hQC hQ ht2
  set k := ∏ j ∈ C \ Q, t j
  intro hEq
  have hsub : m ^ (k - 1) = 1 := by
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    have : m ^ (k - 1) * m = 1 * m := by
      rw [← pow_succ, hk1, hEq, one_mul]
    exact mul_right_cancel this
  have hdvd : d ∣ k - 1 := hm ▸ orderOf_dvd_of_pow_eq_one hsub
  have hle : d ≤ k - 1 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Non-monotonicity of Version 1 for `d = t + 1` (`main.tex:234`):
if any outside participant interferes (`Q ⊂ C`, with `Q` nonempty and all `t i ≥ 2`), a secret `m`
of maximal order `d` is NOT recovered by `C`. -/
theorem version1_nonmonotone_add_one {ι G : Type*} [Fintype ι] [DecidableEq ι] [CommGroup G]
    {t : ι → ℕ} {d : ℕ} {Q C : Finset ι} {v : ι → G} {m : G}
    (hd : d = (∏ i, t i) + 1) (hQC : Q ⊂ C) (hQ : Q.Nonempty) (ht2 : ∀ i, 2 ≤ t i)
    (hv : ∀ i ∈ Q, v i ^ t i = 1) (hm : orderOf m = d) :
    (version1Eval t C (version1Ciphertext t Q v m))⁻¹ ≠ m := by
  have hm_pow : m ^ d = 1 := hm ▸ pow_orderOf_eq_one m
  have hprod_C : ∏ j ∈ C, t j = (∏ j ∈ Q, t j) * (∏ j ∈ C \ Q, t j) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQC.subset]
  have heval : (version1Eval t C (version1Ciphertext t Q v m))⁻¹ = m ^ (∏ j ∈ C \ Q, t j) := by
    change ((version1Ciphertext t Q v m) ^ (∏ j ∈ C, t j))⁻¹ = _
    rw [hprod_C, pow_mul]
    change ((version1Eval t Q (version1Ciphertext t Q v m)) ^ (∏ j ∈ C \ Q, t j))⁻¹ = _
    rw [(version1_recover_add_one hd hv hm_pow).1, inv_pow, inv_inv]
  rw [heval]
  obtain ⟨hk2, hk_bound⟩ := version1_outsider_exp_bounds hQC hQ ht2
  set k := ∏ j ∈ C \ Q, t j
  intro hEq
  have hsub : m ^ (k - 1) = 1 := by
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    have : m ^ (k - 1) * m = 1 * m := by
      rw [← pow_succ, hk1, hEq, one_mul]
    exact mul_right_cancel this
  have hdvd : d ∣ k - 1 := hm ▸ orderOf_dvd_of_pow_eq_one hsub
  have hle : d ≤ k - 1 := Nat.le_of_dvd (by omega) hdvd
  omega

/-! ### Version 2 (`main.tex:246-270`) -/

private lemma coprime_of_modEq_one {a m : ℕ} (h : a ≡ 1 [MOD m]) : Nat.Coprime a m := by
  rw [Nat.Coprime, ← Nat.dvd_one]
  have hd1 : Nat.gcd a m ∣ a := Nat.gcd_dvd_left a m
  have hd2 : Nat.gcd a m ∣ m := Nat.gcd_dvd_right a m
  exact Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hd2).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd1))

private lemma exists_version2_shares_aux :
    ∀ (n : ℕ) {d M : ℕ} (t : Fin n → ℕ),
      Nat.Coprime d M →
      Pairwise (fun i j ↦ Nat.Coprime (t i) (t j)) →
      (∀ i, Nat.Coprime (t i) d) →
      (∀ i, Nat.Coprime (t i) M) →
      ∃ t' : Fin n → ℕ,
        (∀ i, t i * t' i ≡ 1 [MOD d]) ∧
        Pairwise (fun i j ↦ Nat.Coprime (t i * t' i) (t j * t' j)) ∧
        (∀ i, Nat.Coprime (t i * t' i) d) ∧
        (∀ i, Nat.Coprime (t i * t' i) M)
  | 0, _, _, _, _, _, _, _ =>
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, d, M, t, hdM, ht_cop, ht_d, ht_M => by
    let B : ℕ := M * ∏ i : Fin n, t i.succ
    have hdB : Nat.Coprime d B := by
      refine hdM.mul_right ?_
      exact Nat.Coprime.prod_right (fun i _ ↦ (ht_d i.succ).symm)
    obtain ⟨u, hu⟩ := exists_decrypt_exp (ht_d 0).symm
    set crt := Nat.chineseRemainder hdB u 1
    let t0' : ℕ := crt.1
    have ht0'_d : t 0 * t0' ≡ 1 [MOD d] :=
      (Nat.ModEq.mul_left (t 0) crt.2.1).trans hu
    have ht0'_B : t0' ≡ 1 [MOD B] := crt.2.2
    have ht0'_cop_B : Nat.Coprime t0' B := coprime_of_modEq_one ht0'_B
    have htilde0_cop_d : Nat.Coprime (t 0 * t0') d := coprime_of_modEq_one ht0'_d
    have htilde0_cop_M : Nat.Coprime (t 0 * t0') M :=
      (ht_M 0).mul_left (ht0'_cop_B.coprime_dvd_right (dvd_mul_right M _))
    have htilde0_cop_succ : ∀ i : Fin n, Nat.Coprime (t 0 * t0') (t i.succ) := fun i ↦ by
      have ht_ne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have hdvd_B : t i.succ ∣ B :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j : Fin n ↦ t j.succ) (Finset.mem_univ i))
          M
      exact (ht_cop ht_ne).mul_left (ht0'_cop_B.coprime_dvd_right hdvd_B)
    have hdM' : Nat.Coprime d (M * (t 0 * t0')) := hdM.mul_right htilde0_cop_d.symm
    have htail_cop : Pairwise (fun i j : Fin n ↦ Nat.Coprime (t i.succ) (t j.succ)) :=
      fun i j hij ↦ ht_cop (fun h ↦ hij (Fin.succ_injective _ h))
    have htail_M' : ∀ i : Fin n, Nat.Coprime (t i.succ) (M * (t 0 * t0')) :=
      fun i ↦ (ht_M i.succ).mul_right (htilde0_cop_succ i).symm
    obtain ⟨t'_tail, hmod_tail, hpair_tail, hd_tail, hM'_tail⟩ :=
      exists_version2_shares_aux n (d := d) (M := M * (t 0 * t0')) (fun i ↦ t i.succ)
        hdM' htail_cop (fun i ↦ ht_d i.succ) htail_M'
    refine ⟨Fin.cons t0' t'_tail, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ht0'_d
      · intro j; exact hmod_tail j
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
      · exact absurd rfl hij
      · exact ((hM'_tail j').coprime_dvd_right (dvd_mul_left _ M)).symm
      · exact (hM'_tail i').coprime_dvd_right (dvd_mul_left _ M)
      · exact hpair_tail (fun h ↦ hij (congrArg Fin.succ h))
    · intro i
      refine Fin.cases htilde0_cop_d hd_tail i
    · intro i
      refine Fin.cases htilde0_cop_M (fun j ↦ (hM'_tail j).coprime_dvd_right (dvd_mul_right M _)) i

/-- Existence of Version 2 reusable shares (`main.tex:249`):
given any `d` and pairwise coprime positive integers `t 0, ..., t (n - 1)` all coprime to `d`,
there exist `t' 0, ..., t' (n - 1)` such that the shares `t i * t' i` satisfy
`t i * t' i ≡ 1 [MOD d]`, are pairwise coprime, and are all coprime to `d`. -/
theorem exists_version2_shares {n d : ℕ} {t : Fin n → ℕ}
    (ht_cop : Pairwise (fun i j ↦ Nat.Coprime (t i) (t j)))
    (ht_d : ∀ i, Nat.Coprime (t i) d) :
    ∃ t' : Fin n → ℕ,
      (∀ i, t i * t' i ≡ 1 [MOD d]) ∧
      Pairwise (fun i j ↦ Nat.Coprime (t i * t' i) (t j * t' j)) ∧
      (∀ i, Nat.Coprime (t i * t' i) d) := by
  obtain ⟨t', h1, h2, h3, _⟩ :=
    exists_version2_shares_aux n (d := d) (M := 1) t (Nat.coprime_one_right d) ht_cop ht_d
      (fun i ↦ Nat.coprime_one_right (t i))
  exact ⟨t', h1, h2, h3⟩

/-- Version 2 ciphertext (`main.tex:259`): `(∏ i ∈ Q, v i) * m`. -/
def version2Ciphertext {ι G : Type*} [CommMonoid G] (Q : Finset ι) (v : ι → G) (m : G) : G :=
  (∏ i ∈ Q, v i) * m

/-- Coalition evaluation in Version 2 (`main.tex:260`): members of `C` raise `c` sequentially to
their shares `tTilde j`, producing `c ^ (∏ j ∈ C, tTilde j)`. -/
def version2Eval {ι G : Type*} [Monoid G] (tTilde : ι → ℕ) (C : Finset ι) (c : G) : G :=
  c ^ (∏ j ∈ C, tTilde j)

/-- Single-step factor elimination in Version 2 (`main.tex:263-265`):
raising `c = (∏ i ∈ Q, v i) * m` to `tTilde i₁` (`i₁ ∈ Q`) removes `v i₁`, leaves `m` unchanged,
and preserves the exact multiplicative order of every remaining hidden multiplier `v i`
(`i ∈ Q.erase i₁`). -/
theorem version2_step {ι G : Type*} [DecidableEq ι] [CommMonoid G]
    {t tTilde : ι → ℕ} {d : ℕ} {Q : Finset ι} {v : ι → G} {m : G} {i₁ : ι}
    (hi₁ : i₁ ∈ Q) (hv₁ : v i₁ ^ t i₁ = 1) (hdvd₁ : t i₁ ∣ tTilde i₁)
    (hmod₁ : tTilde i₁ ≡ 1 [MOD d]) (hm : m ^ d = 1)
    (hv_rem : ∀ i ∈ Q.erase i₁, v i ^ t i = 1 ∧ Nat.Coprime (t i) (tTilde i₁)) :
    (version2Ciphertext Q v m) ^ tTilde i₁ = (∏ i ∈ Q.erase i₁, v i ^ tTilde i₁) * m ∧
    ∀ i ∈ Q.erase i₁, orderOf (v i ^ tTilde i₁) = orderOf (v i) := by
  refine ⟨?_, ?_⟩
  · unfold version2Ciphertext
    rw [mul_pow, ← Finset.mul_prod_erase Q v hi₁, mul_pow]
    rcases hdvd₁ with ⟨k, hk⟩
    have hv1_kill : v i₁ ^ tTilde i₁ = 1 := by rw [hk, pow_mul, hv₁, one_pow]
    rw [hv1_kill, one_mul, ← Finset.prod_pow, pow_eq_self_of_modEq_one hm hmod₁]
  · intro i hi
    obtain ⟨hvi, hcop⟩ := hv_rem i hi
    have hord_dvd : orderOf (v i) ∣ t i := orderOf_dvd_of_pow_eq_one hvi
    exact (hcop.coprime_dvd_left hord_dvd).orderOf_pow

/-- Monotone recovery in Version 2 (`main.tex:266-269`):
every coalition `C` containing the qualified coalition `Q` (`Q ⊆ C`) recovers `m`. -/
theorem version2_recover {ι G : Type*} [CommMonoid G]
    {t tTilde : ι → ℕ} {d : ℕ} {Q C : Finset ι} {v : ι → G} {m : G}
    (hQC : Q ⊆ C) (hv : ∀ i ∈ Q, v i ^ t i = 1) (hdvd : ∀ i ∈ Q, t i ∣ tTilde i)
    (hmod : ∀ j ∈ C, tTilde j ≡ 1 [MOD d]) (hm : m ^ d = 1) :
    version2Eval tTilde C (version2Ciphertext Q v m) = m := by
  unfold version2Eval version2Ciphertext
  rw [mul_pow]
  have hv1 : (∏ i ∈ Q, v i) ^ (∏ j ∈ C, tTilde j) = 1 :=
    prod_pow_eq_one_of_dvd hv (fun i hi ↦
      dvd_trans (hdvd i hi) (Finset.dvd_prod_of_mem tTilde (hQC hi)))
  have hprod_mod : (∏ j ∈ C, tTilde j) ≡ 1 [MOD d] := by
    have := Finset.prod_induction (p := fun x ↦ x ≡ 1 [MOD d]) (f := tTilde) (s := C)
      (fun a b ha hb ↦ by simpa only [mul_one] using ha.mul hb)
      rfl hmod
    exact this
  rw [hv1, one_mul, pow_eq_self_of_modEq_one hm hprod_mod]

/-- Failure of unqualified coalitions in Version 2 (`main.tex:269`):
if `i₀ ∈ Q \ C` and `v i₀ ≠ 1`, then coalition `C`'s output does not belong to `F` (so it differs
from `m`). -/
theorem version2_unqualified_not_mem {ι G : Type*} [CommGroup G]
    {t tTilde : ι → ℕ} {d : ℕ} {F : Subgroup G} {Q C : Finset ι} {v : ι → G} {m : G} {i₀ : ι}
    (ht_cop : ∀ i ∈ Q, i ≠ i₀ → Nat.Coprime (t i₀) (t i))
    (hd_cop : Nat.Coprime (t i₀) d)
    (hshare_cop : ∀ j ∈ C, Nat.Coprime (t i₀) (tTilde j))
    (hv : ∀ i ∈ Q, v i ^ t i = 1) (hF : ∀ x ∈ F, x ^ d = 1) (hm : m ∈ F)
    (hi₀Q : i₀ ∈ Q) (hv₀ : v i₀ ≠ 1) :
    version2Eval tTilde C (version2Ciphertext Q v m) ∉ F := by
  classical
  unfold version2Eval version2Ciphertext
  have hsplit : (∏ i ∈ Q, v i) * m = v i₀ * ((∏ i ∈ Q.erase i₀, v i) * m) := by
    rw [← Finset.mul_prod_erase Q v hi₀Q, mul_assoc]
  rw [hsplit]
  set b := d * ∏ i ∈ Q.erase i₀, t i
  refine not_mem_of_coprime_exponent_factor (a := t i₀) (b := b) hv₀ (hv i₀ hi₀Q) ?_ ?_ ?_ ?_
  · rw [mul_pow]
    have h1 : (∏ i ∈ Q.erase i₀, v i) ^ b = 1 :=
      prod_pow_eq_one_of_dvd (fun i hi ↦ hv i (Finset.mem_of_mem_erase hi))
        (fun i hi ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem t hi) d)
    have h2 : m ^ b = 1 := by simp only [b, pow_mul, hF m hm, one_pow]
    rw [h1, h2, mul_one]
  · intro x hx
    simp only [b, pow_mul, hF x hx, one_pow]
  · refine hd_cop.mul_right ?_
    exact Nat.Coprime.prod_right (fun i hi ↦
      ht_cop i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
  · exact Nat.Coprime.prod_right hshare_cop

/-- Access-structure characterization of Version 2 (`main.tex:269`), bridged to
`Cslib.Crypto.Protocols.SecretSharing.AccessStructure.ofSets`:
with pairwise coprime shares `tTilde i` (`t i ∣ tTilde i`, `tTilde i ≡ 1 [MOD d]`) and nontrivial
multipliers `v i ≠ 1` (`i ∈ Q`), a coalition `C` recovers `m` if and only if `C` is authorized in
`AccessStructure.ofSets {Q}`, whose unique minimal authorized coalition is `Q`. -/
theorem version2_recover_iff_accessStructure {ι G : Type*} [CommGroup G]
    {t tTilde : ι → ℕ} {d : ℕ} {F : Subgroup G} {Q C : Finset ι} {v : ι → G} {m : G}
    (htilde_cop : Pairwise (fun i j ↦ Nat.Coprime (tTilde i) (tTilde j)))
    (hdvd : ∀ i, t i ∣ tTilde i) (hmod : ∀ i, tTilde i ≡ 1 [MOD d])
    (hd_cop : ∀ i, Nat.Coprime (t i) d)
    (hv : ∀ i ∈ Q, v i ^ t i = 1) (hv_ne : ∀ i ∈ Q, v i ≠ 1)
    (hF : ∀ x ∈ F, x ^ d = 1) (hm : m ∈ F) :
    (version2Eval tTilde C (version2Ciphertext Q v m) = m ↔
      (Cslib.Crypto.Protocols.SecretSharing.AccessStructure.ofSets {Q}).authorized C) ∧
    ((Cslib.Crypto.Protocols.SecretSharing.AccessStructure.ofSets {Q}).IsMinimalAuthorized C ↔
      C = Q) := by
  classical
  refine ⟨?_, ?_⟩
  · simp only [Cslib.Crypto.Protocols.SecretSharing.AccessStructure.ofSets_authorized_iff,
      Set.mem_singleton_iff, exists_eq_left]
    constructor
    · intro hrec
      by_contra hnot
      obtain ⟨i₀, hi₀Q, hi₀C⟩ := Finset.not_subset.mp hnot
      have hnotmem : version2Eval tTilde C (version2Ciphertext Q v m) ∉ F :=
        version2_unqualified_not_mem
          (fun i _ hne ↦ ((htilde_cop hne.symm).coprime_dvd_left (hdvd i₀)).coprime_dvd_right
            (hdvd i))
          (hd_cop i₀)
          (fun j hj ↦ (htilde_cop (fun h : i₀ = j ↦ hi₀C (h ▸ hj))).coprime_dvd_left (hdvd i₀))
          hv hF hm hi₀Q (hv_ne i₀ hi₀Q)
      rw [hrec] at hnotmem
      exact hnotmem hm
    · intro hQC
      exact version2_recover hQC hv (fun i _ ↦ hdvd i) (fun j _ ↦ hmod j) (hF m hm)
  · simp only [Cslib.Crypto.Protocols.SecretSharing.AccessStructure.IsMinimalAuthorized,
      Cslib.Crypto.Protocols.SecretSharing.AccessStructure.ofSets_authorized_iff,
      Set.mem_singleton_iff, exists_eq_left]
    constructor
    · rintro ⟨hQC, hmin⟩
      by_contra hne
      exact hmin Q (Finset.ssubset_iff_subset_ne.mpr ⟨hQC, Ne.symm hne⟩) Finset.Subset.rfl
    · rintro rfl
      exact ⟨Finset.Subset.rfl, fun T hT hQT ↦ not_lt_of_ge hQT hT⟩

end Papers.arxiv_2108_06967
