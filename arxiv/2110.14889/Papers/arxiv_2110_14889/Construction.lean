module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, "The Kakeya Set Conjecture for
   $\mathbb{Z}/N\mathbb{Z}$ for general $N$", arXiv:2110.14889,
   https://arxiv.org/abs/2110.14889, DOI: https://doi.org/10.19086/aic.2024.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2110_14889.CRTGeometry

import Mathlib.Data.Fintype.Pi

/-!
# Small Kakeya Set Constructions over Prime-Power and Composite Moduli

Formalizes Section 6 (`\label{sec:const}`, `body.tex:641-678`), Theorem 1.11 (`\label{thm:con}`,
`body.tex:92-95`), and Corollary 1.12 (`\label{cor:con}`, `body.tex:101-107`) of Manik Dhar, *"The
Kakeya Set Conjecture for $\mathbb{Z}/N\mathbb{Z}$ for general $N$"* (`arXiv:2110.14889v3`), under
standard Lean axioms (see `Papers.arxiv_2110_14889.TruncPolyConstruction` for Comment 6.3 over
$\mathbb{F}_q[x]/\langle x^k \rangle$):

- **Statement 6.2** (`\label{stat:Ex}`, `body.tex:661-664`): for any base $q \ge 2$, scale
  $s \in \mathbb{N}$, and $k = (q^{s+1} - 1)/(q - 1)$, constructs the sequence
  `kakeyaCoeffSeq q s` of entries in $\{0, \dots, q^s - 1\}$ such that every
  $t' \in \{0, \dots, q^s - 1\}$ first appears at an index $\beta$ with $\beta + s < k$ and
  $c_{\beta + i} \equiv t' \pmod{q^{s - i}}$ for all $0 \le i < s$
  (`exists_kakeyaCoeffSeq_modEq`).
- **Claim 6.1** (`body.tex:649-676`): constructs $g : \mathbb{Z}/p^k\mathbb{Z} \to
  \mathbb{Z}/p^k\mathbb{Z}$ (`kakeyaCompressionMap`) such that for every
  $t \in \mathbb{Z}/p^k\mathbb{Z}$, the image of $x \mapsto tx - g(x)$ has cardinality at most
  $p^{k - s} \le p^k / (k(1 - p^{-1}))$ (`card_image_sub_kakeyaCompressionMap_le`,
  `exists_kakeyaCompressionMap_bound`).
- **Theorem 1.11** (`\label{thm:con}`, `body.tex:92-95`, `642-678`): constructs a Kakeya set
  $S \subseteq (\mathbb{Z}/p^k\mathbb{Z})^n$ of size at most
  $\frac{p^{kn}}{k^{n-1}}(1 - 1/p)^{-n}$ (`exists_small_kakeya_primePow`,
  `exists_small_kakeya_primePow_chain`, `exists_small_kakeya_primePow_of_ge_three`, and
  `small_kakeya_nondegenerate_witness`) by partitioning projective directions by their first
  unit coordinate and compressing non-unit coordinates via a shifted map.
- **Corollary 1.12** (`\label{cor:con}`, `body.tex:101-107`): combines prime-power Kakeya sets via
  `exists_isKakeya_prod_moduli` to construct small Kakeya sets over $\mathbb{Z}/N\mathbb{Z}$ for
  $N = p_1^{k_1} \cdots p_r^{k_r}$ (`exists_small_kakeya_general`,
  `exists_small_kakeya_general_of_ge_three`).

## Main declarations

- `kakeyaCoeffSeq`, `kakeyaCoeffSeq_lt`, `exists_kakeyaCoeffSeq_modEq`
- `geom_len_eq_sum`, `le_geom_len`, `sum_digits_lt`, `digit_of_sum_digits`
- `card_biUnion_piFinset_bound`, `scale_bound_real`, `geom_kakeya_bound_real`,
  `geom_kakeya_chain_real`
- `kakeyaCompressionMap`, `card_image_sub_kakeyaCompressionMap_le`,
  `exists_kakeyaCompressionMap_bound`
- `exists_small_kakeya_primePow`, `exists_small_kakeya_primePow_chain`,
  `exists_small_kakeya_primePow_of_ge_three`, `small_kakeya_nondegenerate_witness`
- `geom_kakeya_chain_real_counterexample`, `card_ge_of_uniform_lines`,
  `exists_small_kakeya_primePow_chain_counterexample`
- `exists_small_kakeya_general`, `exists_small_kakeya_general_of_ge_three`

## Source correspondence

- Statement 6.2 (`\label{stat:Ex}`, `body.tex:661-664`): `kakeyaCoeffSeq`,
  `exists_kakeyaCoeffSeq_modEq`
- Claim 6.1 (`body.tex:649-676`): `kakeyaCompressionMap`,
  `card_image_sub_kakeyaCompressionMap_le`, `exists_kakeyaCompressionMap_bound`
- Theorem 1.11 (`\label{thm:con}`, `body.tex:92-95`, `642-678`): `exists_small_kakeya_primePow`,
  `exists_small_kakeya_primePow_chain`, `exists_small_kakeya_primePow_of_ge_three`,
  `small_kakeya_nondegenerate_witness`
- Corollary 1.12 (`\label{cor:con}`, `body.tex:101-107`): `exists_small_kakeya_general`,
  `exists_small_kakeya_general_of_ge_three`

## Formalization Notes

In the inductive step of Section 6 (`body.tex:677`), non-unit first coordinates of projective
directions in $(\mathbb{Z}/p^k\mathbb{Z})^n$ are written as $0$ rather than multiples of $p$.
Moreover, because non-unit coordinates
contribute factors of $p^{k - s - 1}$ rather than $1$, the intermediate sum
$\sum_{i=1}^{n} \frac{p^{ki}}{(k(1 - 1/p))^{i-1}}$ in `body.tex:645` does not upper-bound
$|S|$ in general (`geom_kakeya_chain_real_counterexample` at $q = 3, s = 1, n = 2$, and
`exists_small_kakeya_primePow_chain_counterexample` showing that every Kakeya set in
$(\mathbb{Z}/2^7\mathbb{Z})^2$ has cardinality at least $4916 > 33664/7$). Partitioning
projective directions by their first unit coordinate and compressing earlier non-unit coordinates
via a shifted map establishes the repaired two-step chain
$|S| \le \sum_{i=0}^{n-1} \frac{p^{kn}}{(k(1 - 1/p))^{n-1} p^i} \le$
$\frac{p^{kn}}{k^{n-1}}(1 - 1/p)^{-n}$ (`exists_small_kakeya_primePow_chain`) and the stated
bound $|S| \le \frac{p^{kn}}{k^{n-1}}(1 - 1/p)^{-n}$ of Theorem 1.11 and Corollary 1.12 for all
primes $p \ge 2$ and scales $s \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2110_14889

open Finset

/-! ### Base-$q$ Digit Reversal and the Coefficient Sequence -/

private lemma geom_sum_mul_pred {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    (∑ j ∈ Finset.range (s + 1), q ^ j) * (q - 1) = q ^ (s + 1) - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpos : 1 ≤ q ^ (s + 1) := Nat.one_le_pow _ _ (by omega)
    have hle : q ^ (s + 1) ≤ q ^ (s + 1) * q := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_sub, mul_one, ← pow_succ] at *; omega

/-- Geometric series length identity $(q^{s+1} - 1)/(q - 1) = \sum_{j=0}^s q^j$ for $q \ge 2$. -/
theorem geom_len_eq_sum {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    (q ^ (s + 1) - 1) / (q - 1) = ∑ j ∈ Finset.range (s + 1), q ^ j := by
  rw [← geom_sum_mul_pred hq s, Nat.mul_div_cancel _ (by omega)]

/-- Lower bound $s + 1 \le (q^{s+1} - 1)/(q - 1)$ for $q \ge 2$. -/
theorem le_geom_len {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    s + 1 ≤ (q ^ (s + 1) - 1) / (q - 1) := by
  rw [geom_len_eq_sum hq s]
  exact (by simp : s + 1 = ∑ _j ∈ Finset.range (s + 1), 1).trans_le
    (Finset.sum_le_sum fun j _ ↦ Nat.one_le_pow j q (by omega))

/-- Strict upper bound $\sum_{j=0}^{s-1} d_j q^j < q^s$ for base-$q$ digits $d_j < q$. -/
theorem sum_digits_lt {q : ℕ} (hq : 1 ≤ q) (s : ℕ) (d : ℕ → ℕ) (hd : ∀ j < s, d j < q) :
    ∑ j ∈ Finset.range s, d j * q ^ j < q ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hlow := ih fun j hj ↦ hd j (by omega)
    have htop : d s * q ^ s ≤ (q - 1) * q ^ s :=
      Nat.mul_le_mul_right (q ^ s) (by have := hd s (by omega); omega)
    have hcomb : q ^ s + (q - 1) * q ^ s = q ^ s * q := by
      have hpos : 1 ≤ q ^ s := Nat.one_le_pow s q hq
      have hle : q ^ s ≤ q * q ^ s := Nat.le_mul_of_pos_left _ hq
      rw [Nat.sub_mul, one_mul, mul_comm q (q ^ s)] at *; omega
    omega

private lemma sum_digits_eq (q s : ℕ) :
    ∀ {m : ℕ}, m < q ^ s → ∑ j ∈ Finset.range s, ((m / q ^ j) % q) * q ^ j = m := by
  induction s with
  | zero => intro m hm; simp at hm; simp [hm]
  | succ s ih =>
    intro m hm; rw [Finset.sum_range_succ']
    have hdiv_lt : m / q < q ^ s := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hm)
    have htail : (∑ i ∈ Finset.range s, ((m / q ^ (i + 1)) % q) * q ^ (i + 1)) =
        (∑ i ∈ Finset.range s, (((m / q) / q ^ i) % q) * q ^ i) * q := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_assoc, mul_comm q (q ^ i), ← mul_assoc]
    rw [htail, ih hdiv_lt]; simp only [pow_zero, Nat.div_one, mul_one]
    rw [mul_comm (m / q) q, Nat.div_add_mod]

/-- Extraction of the $i$-th base-$q$ digit from a finite digit expansion. -/
theorem digit_of_sum_digits {q : ℕ} (hq : 1 ≤ q) {s : ℕ} (d : ℕ → ℕ)
    (hd : ∀ j < s, d j < q) {i : ℕ} (hi : i < s) :
    ((∑ j ∈ Finset.range s, d j * q ^ j) / q ^ i) % q = d i := by
  have hrs : Finset.range s = Finset.range (i + (1 + (s - 1 - i))) :=
    congrArg Finset.range (by omega)
  let low := ∑ j ∈ Finset.range i, d j * q ^ j
  let high := d i + q * ∑ r ∈ Finset.range (s - 1 - i), d (i + 1 + r) * q ^ r
  have hsplit : (∑ j ∈ Finset.range s, d j * q ^ j) = low + high * q ^ i := by
    rw [hrs, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
    change low + (d (i + 0) * q ^ (i + 0) +
      ∑ x ∈ Finset.range (s - 1 - i), d (i + (1 + x)) * q ^ (i + (1 + x))) = _
    have hrem : (∑ x ∈ Finset.range (s - 1 - i), d (i + (1 + x)) * q ^ (i + (1 + x))) =
        (q * ∑ r ∈ Finset.range (s - 1 - i), d (i + 1 + r) * q ^ r) * q ^ i := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show i + (1 + r) = i + 1 + r by omega, pow_add, pow_add, pow_one]; ring
    rw [hrem]; dsimp only [high]; rw [Nat.add_zero, add_mul]
  have hlow : low < q ^ i := sum_digits_lt hq i d fun j hj ↦ hd j (by omega)
  rw [hsplit, Nat.add_mul_div_right _ _ (Nat.pow_pos hq), Nat.div_eq_of_lt hlow, zero_add]
  dsimp only [high]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd i hi)]

private def digitRev (q s m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range s, ((m / q ^ (s - 1 - j)) % q) * q ^ j

private lemma digitRev_lt {q : ℕ} (hq : 2 ≤ q) (s m : ℕ) : digitRev q s m < q ^ s :=
  sum_digits_lt (by omega) s _ fun _ _ ↦ Nat.mod_lt _ (by omega)

private lemma digitRev_involutive {q : ℕ} (hq : 2 ≤ q) {s m : ℕ} (hm : m < q ^ s) :
    digitRev q s (digitRev q s m) = m := by
  unfold digitRev; refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans (sum_digits_eq q s hm)
  have hj' := Finset.mem_range.mp hj
  rw [digit_of_sum_digits (by omega) (fun l ↦ (m / q ^ (s - 1 - l)) % q)
    (fun _ _ ↦ Nat.mod_lt _ (by omega)) (by omega : s - 1 - j < s),
    show s - 1 - (s - 1 - j) = j by omega]

private lemma digitRev_modEq_of_div_eq {q s i m₁ m₂ : ℕ} (hi : i ≤ s)
    (hdiv : m₁ / q ^ i = m₂ / q ^ i) :
    digitRev q s m₁ ≡ digitRev q s m₂ [MOD q ^ (s - i)] := by
  change digitRev q s m₁ % q ^ (s - i) = digitRev q s m₂ % q ^ (s - i)
  have hsplit : ∀ m : ℕ, digitRev q s m % q ^ (s - i) =
      (∑ j ∈ Finset.range (s - i), ((m / q ^ (s - 1 - j)) % q) * q ^ j) % q ^ (s - i) := by
    intro m
    have hrs : Finset.range s = Finset.range ((s - i) + i) := congrArg Finset.range (by omega)
    unfold digitRev; rw [hrs, Finset.sum_range_add]
    obtain ⟨t, ht⟩ : q ^ (s - i) ∣
        ∑ r ∈ Finset.range i, ((m / q ^ (s - 1 - (s - i + r))) % q) * q ^ (s - i + r) :=
      Finset.dvd_sum fun r _ ↦ by
        rw [pow_add]; exact dvd_mul_of_dvd_right (dvd_mul_right (q ^ (s - i)) (q ^ r)) _
    rw [ht, Nat.add_mul_mod_self_left]
  rw [hsplit m₁, hsplit m₂]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < s - i := Finset.mem_range.mp hj
  rw [show s - 1 - j = i + (s - 1 - j - i) by omega, pow_add,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]

private def blockMult (q s m : ℕ) : ℕ :=
  if m = 0 then s + 1 else 1 + ((Finset.Ico 1 s).filter fun i ↦ q ^ i ∣ m).card

private lemma blockMult_pos (q s m : ℕ) : 1 ≤ blockMult q s m := by
  unfold blockMult; split_ifs <;> omega

private lemma blockMult_ge_of_pow_dvd {q s i m : ℕ} (hi : i < s) (hdvd : q ^ i ∣ m) :
    i + 1 ≤ blockMult q s m := by
  unfold blockMult; split_ifs
  · omega
  · have hsub : Finset.Ico 1 (i + 1) ⊆ (Finset.Ico 1 s).filter fun u ↦ q ^ u ∣ m := fun u hu ↦ by
      rw [Finset.mem_Ico] at hu
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hu.1, by omega⟩, (pow_dvd_pow q (by omega)).trans hdvd⟩
    have hcard := Finset.card_le_card hsub; rw [Nat.card_Ico] at hcard; omega

private lemma pow_sub_one_div_pow {q s i : ℕ} (hq : 2 ≤ q) (hi : i ≤ s) :
    (q ^ s - 1) / q ^ i = q ^ (s - i) - 1 := by
  have hqi : 1 ≤ q ^ i := Nat.one_le_pow i q (by omega)
  have hqsi : 1 ≤ q ^ (s - i) := Nat.one_le_pow (s - i) q (by omega)
  have hle_pow : q ^ i ≤ q ^ s := Nat.pow_le_pow_right (by omega) hi
  have hpow : q ^ (s - i) * q ^ i = q ^ s := by rw [← pow_add, Nat.sub_add_cancel hi]
  have hdecomp : q ^ s - 1 = (q ^ i - 1) + (q ^ (s - i) - 1) * q ^ i := by
    rw [Nat.sub_mul, one_mul, hpow]; omega
  rw [hdecomp, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

private lemma sum_blockMult_eq {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    ∑ m ∈ Finset.range (q ^ s), blockMult q s m = (q ^ (s + 1) - 1) / (q - 1) := by
  rw [geom_len_eq_sum hq s]
  have hqs_pos : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
  have hrange : Finset.range (q ^ s) = insert 0 (Finset.Ioc 0 (q ^ s - 1)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : blockMult q s 0 = s + 1 := by simp [blockMult]
  have hpos_sum : ∑ m ∈ Finset.Ioc 0 (q ^ s - 1), blockMult q s m =
      (q ^ s - 1) + ∑ i ∈ Finset.Ico 1 s, (q ^ (s - i) - 1) := by
    have hrew : ∑ m ∈ Finset.Ioc 0 (q ^ s - 1), blockMult q s m =
        ∑ m ∈ Finset.Ioc 0 (q ^ s - 1), (1 + ((Finset.Ico 1 s).filter fun i ↦ q ^ i ∣ m).card) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_Ioc] at hm; simp [blockMult, show m ≠ 0 by omega]
    rw [hrew, Finset.sum_add_distrib, show ∑ _m ∈ Finset.Ioc 0 (q ^ s - 1), 1 = q ^ s - 1 by simp]
    congr 1
    calc
      ∑ m ∈ Finset.Ioc 0 (q ^ s - 1), ((Finset.Ico 1 s).filter fun i ↦ q ^ i ∣ m).card
        = ∑ m ∈ Finset.Ioc 0 (q ^ s - 1), ∑ i ∈ Finset.Ico 1 s, if q ^ i ∣ m then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ i ∈ Finset.Ico 1 s, ∑ m ∈ Finset.Ioc 0 (q ^ s - 1), if q ^ i ∣ m then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.Ico 1 s, ((Finset.Ioc 0 (q ^ s - 1)).filter fun m ↦ q ^ i ∣ m).card :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ i ∈ Finset.Ico 1 s, (q ^ s - 1) / q ^ i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.Ioc_filter_dvd_card_eq_div (q ^ s - 1) (q ^ i)
      _ = ∑ i ∈ Finset.Ico 1 s, (q ^ (s - i) - 1) :=
          Finset.sum_congr rfl fun i hi ↦
            pow_sub_one_div_pow hq (by rw [Finset.mem_Ico] at hi; omega)
  rw [h0, hpos_sum]
  have hmerge : (q ^ s - 1) + ∑ i ∈ Finset.Ico 1 s, (q ^ (s - i) - 1) =
      ∑ i ∈ Finset.range s, (q ^ (s - i) - 1) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have hrs : Finset.range s = insert 0 (Finset.Ico 1 s) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrs, Finset.sum_insert (by simp), Nat.sub_zero]
  change s + 1 + ((q ^ s - 1) + ∑ i ∈ Finset.Ico 1 s, (q ^ (s - i) - 1)) = _
  rw [hmerge]
  calc
    s + 1 + ∑ i ∈ Finset.range s, (q ^ (s - i) - 1)
      = 1 + (∑ _i ∈ Finset.range s, 1 + ∑ i ∈ Finset.range s, (q ^ (s - i) - 1)) := by
          simp [add_left_comm, add_assoc]
    _ = 1 + ∑ i ∈ Finset.range s, q ^ (s - 1 - i + 1) := by
          rw [← Finset.sum_add_distrib]; congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi; rw [← show s - i = s - 1 - i + 1 by omega]
          have := Nat.one_le_pow (s - i) q (by omega); omega
    _ = ∑ j ∈ Finset.range (s + 1), q ^ j := by
          rw [Finset.sum_range_reflect (fun j ↦ q ^ (j + 1)) s, add_comm, ← pow_zero q]
          exact (Finset.sum_range_succ' (fun j ↦ q ^ j) s).symm

private def blockStart (q s idx : ℕ) : ℕ :=
  ∑ t ∈ Finset.range idx, blockMult q s (q ^ s - 1 - t)

private lemma blockStart_succ (q s idx : ℕ) :
    blockStart q s (idx + 1) = blockStart q s idx + blockMult q s (q ^ s - 1 - idx) :=
  Finset.sum_range_succ _ idx

private lemma blockStart_strictMono (q s : ℕ) : StrictMono (blockStart q s) :=
  strictMono_nat_of_lt_succ fun idx ↦ by
    rw [blockStart_succ]; have := blockMult_pos q s (q ^ s - 1 - idx); omega

private lemma blockStart_mono (q s : ℕ) {a b : ℕ} (hab : a ≤ b) :
    blockStart q s a ≤ blockStart q s b := (blockStart_strictMono q s).monotone hab

private lemma blockStart_full {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    blockStart q s (q ^ s) = (q ^ (s + 1) - 1) / (q - 1) := by
  unfold blockStart; rw [Finset.sum_range_reflect (blockMult q s) (q ^ s)]
  exact sum_blockMult_eq hq s

private lemma exists_blockIdx {q s pos : ℕ} (h : pos < blockStart q s (q ^ s)) :
    ∃ idx, pos < blockStart q s (idx + 1) :=
  ⟨q ^ s, h.trans_le (blockStart_mono q s (Nat.le_add_right _ 1))⟩

private noncomputable def blockIdx (q s pos : ℕ) (h : pos < blockStart q s (q ^ s)) : ℕ :=
  Nat.find (exists_blockIdx h)

private lemma blockIdx_spec {q : ℕ} (hq : 2 ≤ q) {s pos : ℕ}
    (h : pos < blockStart q s (q ^ s)) :
    blockIdx q s pos h < q ^ s ∧
      blockStart q s (blockIdx q s pos h) ≤ pos ∧
      pos < blockStart q s (blockIdx q s pos h + 1) := by
  have hqs : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
  have hupper : blockIdx q s pos h < q ^ s := by
    have hle : blockIdx q s pos h ≤ q ^ s - 1 :=
      Nat.find_min' (exists_blockIdx h) (by rwa [show q ^ s - 1 + 1 = q ^ s by omega])
    omega
  have hge : blockStart q s (blockIdx q s pos h) ≤ pos := by
    rcases Nat.eq_zero_or_pos (blockIdx q s pos h) with h0 | hpos
    · simp [h0, blockStart]
    · have hmin := Nat.find_min (exists_blockIdx h)
        (by omega : blockIdx q s pos h - 1 < blockIdx q s pos h)
      rw [show blockIdx q s pos h - 1 + 1 = blockIdx q s pos h by omega] at hmin; omega
  exact ⟨hupper, hge, Nat.find_spec (exists_blockIdx h)⟩

/-- The digit-reversal block sequence $c_0, \dots, c_{k-1} \in \{0, \dots, q^s - 1\}$ for base
$q \ge 2$ and length $k = (q^{s+1} - 1)/(q - 1)$. -/
noncomputable def kakeyaCoeffSeq (q s pos : ℕ) : ℕ :=
  if h : pos < blockStart q s (q ^ s) then digitRev q s (q ^ s - 1 - blockIdx q s pos h) else 0

/-- Every entry of `kakeyaCoeffSeq q s` lies in $\{0, \dots, q^s - 1\}$ for $q \ge 2$. -/
theorem kakeyaCoeffSeq_lt {q : ℕ} (hq : 2 ≤ q) (s pos : ℕ) :
    kakeyaCoeffSeq q s pos < q ^ s := by
  unfold kakeyaCoeffSeq; split_ifs; exacts [digitRev_lt hq s _, Nat.pow_pos (by omega)]

/-- For any $q \ge 2$, $s \in \mathbb{N}$, and $t' < q^s$, there is a smallest index $\beta$ with
`kakeyaCoeffSeq q s β = t'`, satisfying $\beta + s < (q^{s+1} - 1)/(q - 1)$ and
`kakeyaCoeffSeq q s (β + i) ≡ t' [MOD q ^ (s - i)]` for every $0 \le i < s$. -/
theorem exists_kakeyaCoeffSeq_modEq {q : ℕ} (hq : 2 ≤ q) (s : ℕ) {t' : ℕ} (ht' : t' < q ^ s) :
    ∃ β : ℕ,
      β + s < (q ^ (s + 1) - 1) / (q - 1) ∧
      kakeyaCoeffSeq q s β = t' ∧
      (∀ j < β, kakeyaCoeffSeq q s j ≠ t') ∧
      (∀ i < s, kakeyaCoeffSeq q s (β + i) ≡ t' [MOD q ^ (s - i)]) := by
  have hqs : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
  let m := digitRev q s t'
  have hm_lt : m < q ^ s := digitRev_lt hq s t'
  have hm_rev : digitRev q s m = t' := digitRev_involutive hq ht'
  let idx := q ^ s - 1 - m
  have hidx_sub : q ^ s - 1 - idx = m := by omega
  let β := blockStart q s idx
  have hβ_bound : β + s < blockStart q s (q ^ s) := by
    have hlast : blockStart q s (q ^ s) = blockStart q s (q ^ s - 1) + (s + 1) := by
      conv_lhs => rw [show q ^ s = (q ^ s - 1) + 1 by omega, blockStart_succ]
      rw [show q ^ s - 1 - (q ^ s - 1) = 0 by omega]; simp [blockMult]
    have hmono : β ≤ blockStart q s (q ^ s - 1) := blockStart_mono q s (by omega)
    omega
  refine ⟨β, by rwa [← blockStart_full hq s], ?_, ?_, ?_⟩
  · have hβ_lt : β < blockStart q s (q ^ s) := by omega
    obtain ⟨_, hlo', hhi'⟩ := blockIdx_spec hq hβ_lt
    have hhi : β < blockStart q s (idx + 1) := by
      rw [blockStart_succ, hidx_sub]; have := blockMult_pos q s m; omega
    have hb_eq : blockIdx q s β hβ_lt = idx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := blockStart_mono q s (by omega : blockIdx q s β hβ_lt + 1 ≤ idx); omega
      · have := blockStart_mono q s (by omega : idx + 1 ≤ blockIdx q s β hβ_lt); omega
    simp [kakeyaCoeffSeq, hβ_lt, hb_eq, hidx_sub, hm_rev]
  · intro j hj heq
    have hj_lt : j < blockStart q s (q ^ s) := by omega
    obtain ⟨_, hj_lo, _⟩ := blockIdx_spec hq hj_lt
    have hj_idx_lt : blockIdx q s j hj_lt < idx := by
      by_contra! hge; have := blockStart_mono q s hge; omega
    simp only [kakeyaCoeffSeq, hj_lt, ↓reduceDIte] at heq
    have hinj := congrArg (digitRev q s) heq
    rw [digitRev_involutive hq (by omega)] at hinj
    change q ^ s - 1 - blockIdx q s j hj_lt = m at hinj; omega
  · intro i hi
    have hpos_lt : β + i < blockStart q s (q ^ s) := by omega
    obtain ⟨hidx'_lt, hidx'_lo, hidx'_hi⟩ := blockIdx_spec hq hpos_lt
    let idx' := blockIdx q s (β + i) hpos_lt
    change blockStart q s idx' ≤ β + i at hidx'_lo
    change β + i < blockStart q s (idx' + 1) at hidx'_hi
    let m' := q ^ s - 1 - idx'
    have hidx_le : idx ≤ idx' := by
      by_contra! hlt; have := blockStart_mono q s (by omega : idx' + 1 ≤ idx); omega
    have hm'_le : m' ≤ m := by dsimp only [m', idx, idx'] at *; omega
    let m₀ := (m / q ^ i) * q ^ i
    have hm₀_le : m₀ ≤ m := Nat.div_mul_le_self m (q ^ i)
    have hm₀_le_m' : m₀ ≤ m' := by
      by_contra! hlt_m'
      let idx₀ := q ^ s - 1 - m₀
      have h1 : β ≤ blockStart q s idx₀ := blockStart_mono q s (by dsimp only [idx, idx₀]; omega)
      have h2 : blockStart q s (idx₀ + 1) = blockStart q s idx₀ + blockMult q s m₀ := by
        rw [blockStart_succ, show q ^ s - 1 - idx₀ = m₀ by dsimp only [idx₀]; omega]
      have h3 : blockStart q s (idx₀ + 1) ≤ blockStart q s idx' :=
        blockStart_mono q s (by dsimp only [idx₀, m', idx'] at *; omega)
      have h4 : i + 1 ≤ blockMult q s m₀ :=
        blockMult_ge_of_pow_dvd hi (dvd_mul_left (q ^ i) (m / q ^ i))
      omega
    have hdiv_eq : m' / q ^ i = m / q ^ i := by
      have hd1 : m / q ^ i ≤ m' / q ^ i := by
        have := Nat.div_le_div_right hm₀_le_m' (c := q ^ i)
        rwa [Nat.mul_div_cancel _ (Nat.pow_pos (by omega))] at this
      have hd2 : m' / q ^ i ≤ m / q ^ i := Nat.div_le_div_right hm'_le
      omega
    simp only [kakeyaCoeffSeq, hpos_lt, ↓reduceDIte]
    rw [← hm_rev]; exact digitRev_modEq_of_div_eq (by omega) hdiv_eq

/-! ### Shared Finite-Product and Geometric Real Bounds -/

private lemma prod_fin_split {n : ℕ} (r : Fin n) (A B : ℕ) :
    (∏ j : Fin n, if j < r then A else if j = r then 1 else B) =
      A ^ r.1 * B ^ (n - 1 - r.1) := by
  have hfn : (∏ j : Fin n, if j < r then A else if j = r then 1 else B) =
      ∏ j ∈ Finset.range n, if j < r.1 then A else if j = r.1 then 1 else B := by
    refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
      (Fin.prod_univ_eq_prod_range (fun j ↦ if j < r.1 then A else if j = r.1 then 1 else B) n)
    simp only [Fin.lt_def, Fin.ext_iff]
  have hrn : Finset.range n = Finset.range (r.1 + (1 + (n - 1 - r.1))) :=
    congrArg Finset.range (by omega)
  rw [hfn, hrn, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_one]
  have h1 : (∏ x ∈ Finset.range r.1,
      if x < r.1 then A else if x = r.1 then 1 else B) = A ^ r.1 :=
    (Finset.prod_congr rfl (g := fun _ ↦ A) fun x hx ↦ by
      simp [Finset.mem_range.mp hx]).trans (by simp)
  have h2 : (if r.1 + 0 < r.1 then A else if r.1 + 0 = r.1 then 1 else B) = 1 := by simp
  have h3 : (∏ x ∈ Finset.range (n - 1 - r.1),
      if r.1 + (1 + x) < r.1 then A else if r.1 + (1 + x) = r.1 then 1 else B) =
      B ^ (n - 1 - r.1) :=
    (Finset.prod_congr rfl (g := fun _ ↦ B) fun x _ ↦ by
      have : ¬ r.1 + (1 + x) < r.1 := by omega
      have : r.1 + (1 + x) ≠ r.1 := by omega
      simp only [*, ↓reduceIte]).trans (by simp)
  rw [h1, h2, h3, one_mul]

/-- Cardinality upper bound for the union over first unit coordinate $r$ of product fibers
over $U$. -/
theorem card_biUnion_piFinset_bound {R : Type*} [DecidableEq R] {n : ℕ}
    (U : Finset R) (shiftFib fullFib : R → Finset R) (A B : ℕ)
    (hshift : ∀ t ∈ U, (shiftFib t).card ≤ A) (hfull : ∀ t ∈ U, (fullFib t).card ≤ B) :
    (Finset.univ.biUnion fun r : Fin n ↦
      U.biUnion fun t ↦ Fintype.piFinset fun j : Fin n ↦
        if j < r then shiftFib t else if j = r then {t} else fullFib t).card ≤
      ∑ i ∈ Finset.range n, U.card * A ^ i * B ^ (n - 1 - i) := by
  calc
    _ ≤ ∑ r : Fin n, (U.biUnion fun t ↦ Fintype.piFinset fun j : Fin n ↦
          if j < r then shiftFib t else if j = r then {t} else fullFib t).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r : Fin n, U.card * A ^ r.1 * B ^ (n - 1 - r.1) := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum
          (g := fun _ ↦ A ^ r.1 * B ^ (n - 1 - r.1)) fun t ht ↦ ?_).trans_eq
          (by simp [mul_assoc])
        rw [Fintype.card_piFinset, ← prod_fin_split r A B]
        refine Finset.prod_le_prod fun j _ ↦ ?_
        split_ifs; exacts [hshift t ht, by simp, hfull t ht]
    _ = ∑ i ∈ Finset.range n, U.card * A ^ i * B ^ (n - 1 - i) :=
        Fin.sum_univ_eq_sum_range (fun i ↦ U.card * A ^ i * B ^ (n - 1 - i)) n

/-- For $q \ge 2$ and $k = (q^{s+1} - 1)/(q - 1)$, $k(1 - q^{-1}) > 0$ and
$q^{k-s} \le q^k / (k(1 - q^{-1}))$. -/
theorem scale_bound_real {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    let k := (q ^ (s + 1) - 1) / (q - 1)
    0 < (k : ℝ) * (1 - (q : ℝ)⁻¹) ∧
      ((q ^ (k - s) : ℕ) : ℝ) ≤ ((q ^ k : ℕ) : ℝ) / ((k : ℝ) * (1 - (q : ℝ)⁻¹)) := by
  intro k
  have hk_ge : s + 1 ≤ k := le_geom_len hq s
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hprod_pos : 0 < (k : ℝ) * (1 - (q : ℝ)⁻¹) :=
    mul_pos (by exact_mod_cast (by omega : 0 < k))
      (sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr (by exact_mod_cast (by omega : 1 < q)))))
  refine ⟨hprod_pos, ?_⟩
  have hkmul_nat : k * (q - 1) ≤ q ^ (s + 1) := by
    dsimp only [k]; rw [geom_len_eq_sum hq s, geom_sum_mul_pred hq s]; omega
  have hkmul_real : ((k : ℝ) * (1 - (q : ℝ)⁻¹)) * (q : ℝ) ≤ (q : ℝ) ^ s * (q : ℝ) := by
    have hcast : (k : ℝ) * ((q : ℝ) - 1) ≤ (q : ℝ) ^ (s + 1) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ q)] using (Nat.cast_le (α := ℝ)).mpr hkmul_nat
    have hlhs : ((k : ℝ) * (1 - (q : ℝ)⁻¹)) * (q : ℝ) = (k : ℝ) * ((q : ℝ) - 1) := by
      rw [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ hq_pos.ne']
    rwa [hlhs, ← pow_succ]
  have hks_le : (k : ℝ) * (1 - (q : ℝ)⁻¹) ≤ (q : ℝ) ^ s := le_of_mul_le_mul_right hkmul_real hq_pos
  rw [Nat.cast_pow, Nat.cast_pow, le_div_iff₀ hprod_pos]
  exact (mul_le_mul_of_nonneg_left hks_le (by positivity)).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel (by omega)])

private lemma geom_inv_sum_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((q : ℝ)⁻¹) ^ i) ≤ (1 - (q : ℝ)⁻¹)⁻¹ := by
  let r : ℝ := (q : ℝ)⁻¹
  have h1mr : 0 < 1 - r :=
    sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr (by exact_mod_cast (by omega : 1 < q))))
  have htel : ∀ m : ℕ, (∑ i ∈ Finset.range m, r ^ i) * (1 - r) = 1 - r ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  have hle1 : (∑ i ∈ Finset.range n, r ^ i) * (1 - r) ≤ 1 := by
    rw [htel n]; have := pow_nonneg (by positivity : 0 ≤ r) n; linarith
  exact (le_div_iff₀ h1mr).mpr hle1 |>.trans_eq (one_div _)

private lemma fiber_term_real {q : ℕ} (hq : 2 ≤ q) (s : ℕ) {n i : ℕ} (hi : i < n) :
    let k := (q ^ (s + 1) - 1) / (q - 1)
    ((q ^ k * (q ^ (k - s - 1)) ^ i * (q ^ (k - s)) ^ (n - 1 - i) : ℕ) : ℝ) =
      (q : ℝ) ^ k * ((q : ℝ) ^ (k - s)) ^ (n - 1) * ((q : ℝ)⁻¹) ^ i := by
  intro k
  have hk_ge : s + 1 ≤ k := le_geom_len hq s
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  apply mul_right_cancel₀ (pow_ne_zero i hq_pos.ne')
  have hnat : (q ^ (k - s - 1)) ^ i * (q ^ (k - s)) ^ (n - 1 - i) * q ^ i =
      (q ^ (k - s)) ^ (n - 1) := by
    rw [mul_right_comm, ← mul_pow, ← pow_succ, show k - s - 1 + 1 = k - s by omega, ← pow_add,
      show i + (n - 1 - i) = n - 1 by omega]
  have hlhs : ((q ^ k * (q ^ (k - s - 1)) ^ i * (q ^ (k - s)) ^ (n - 1 - i) : ℕ) : ℝ) *
      (q : ℝ) ^ i = (q : ℝ) ^ k * ((q : ℝ) ^ (k - s)) ^ (n - 1) := by
    simpa [mul_assoc] using congrArg (Nat.cast (R := ℝ)) (congrArg (q ^ k * ·) hnat)
  rw [hlhs, mul_assoc (_ * _), ← mul_pow, inv_mul_cancel₀ hq_pos.ne', one_pow, mul_one]

/-- Repaired two-step inequality for the inductive Kakeya fiber bound (`body.tex:627, 658`):
$C \le \sum_{i=0}^{n-1} \frac{q^{kn}}{(k(1 - 1/q))^{n-1} q^i} \le \frac{q^{kn}}{k^{n-1}}(1 -
  1/q)^{-n}$. -/
theorem geom_kakeya_chain_real {q : ℕ} (hq : 2 ≤ q) (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {C : ℕ} (hC : C ≤ ∑ i ∈ Finset.range n,
      q ^ ((q ^ (s + 1) - 1) / (q - 1)) *
        (q ^ (((q ^ (s + 1) - 1) / (q - 1)) - s - 1)) ^ i *
        (q ^ (((q ^ (s + 1) - 1) / (q - 1)) - s)) ^ (n - 1 - i)) :
    let k := (q ^ (s + 1) - 1) / (q - 1)
    (C : ℝ) ≤
      (∑ i ∈ Finset.range n,
        ((q ^ (k * n) : ℕ) : ℝ) / (((k : ℝ) * (1 - 1 / (q : ℝ))) ^ (n - 1) * (q : ℝ) ^ i)) ∧
    (∑ i ∈ Finset.range n,
        ((q ^ (k * n) : ℕ) : ℝ) / (((k : ℝ) * (1 - 1 / (q : ℝ))) ^ (n - 1) * (q : ℝ) ^ i)) ≤
      ((q ^ (k * n) : ℕ) : ℝ) / (k : ℝ) ^ (n - 1) * (1 - 1 / (q : ℝ)) ^ (-(n : ℝ)) := by
  intro k
  have hk_ge : s + 1 ≤ k := le_geom_len hq s
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let r : ℝ := (q : ℝ)⁻¹
  have h1mr : 0 < 1 - r :=
    sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr (by exact_mod_cast (by omega : 1 < q))))
  obtain ⟨_, hscale⟩ := scale_bound_real hq s
  rw [Nat.cast_pow, Nat.cast_pow] at hscale
  have hpow_le : ((q : ℝ) ^ (k - s)) ^ (n - 1) ≤ ((q : ℝ) ^ k / ((k : ℝ) * (1 - r))) ^ (n - 1) :=
    pow_le_pow_left₀ (by positivity) hscale (n - 1)
  have hexp1 : (q : ℝ) ^ k * (q : ℝ) ^ (k * (n - 1)) = (q : ℝ) ^ (k * n) := by
    rw [← pow_add, show k + k * (n - 1) = k * (n - 1 + 1) by ring, Nat.sub_add_cancel hn]
  have hterm_le : ∀ i ∈ Finset.range n,
      ((q ^ k * (q ^ (k - s - 1)) ^ i * (q ^ (k - s)) ^ (n - 1 - i) : ℕ) : ℝ) ≤
        ((q ^ (k * n) : ℕ) : ℝ) / (((k : ℝ) * (1 - 1 / (q : ℝ))) ^ (n - 1) * (q : ℝ) ^ i) := by
    intro i hi; rw [fiber_term_real hq s (Finset.mem_range.mp hi)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      (by positivity)).trans_eq ?_
    rw [Nat.cast_pow, div_pow, ← pow_mul, one_div]; dsimp only [r]; rw [inv_pow, ← hexp1]; ring
  have hmid_eq : (∑ i ∈ Finset.range n,
      ((q ^ (k * n) : ℕ) : ℝ) / (((k : ℝ) * (1 - 1 / (q : ℝ))) ^ (n - 1) * (q : ℝ) ^ i)) =
      ((q ^ (k * n) : ℕ) : ℝ) / ((k : ℝ) * (1 - r)) ^ (n - 1) * ∑ i ∈ Finset.range n, r ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [one_div]; dsimp only [r]; rw [inv_pow]; ring
  have hrpow : (1 - 1 / (q : ℝ)) ^ (-(n : ℝ)) = ((1 - r) ^ n)⁻¹ := by
    rw [one_div, show (q : ℝ)⁻¹ = r from rfl, Real.rpow_neg h1mr.le, Real.rpow_natCast]
  have hsum_cast : ((∑ i ∈ Finset.range n,
      q ^ k * (q ^ (k - s - 1)) ^ i * (q ^ (k - s)) ^ (n - 1 - i) : ℕ) : ℝ) =
      ∑ i ∈ Finset.range n,
        ((q ^ k * (q ^ (k - s - 1)) ^ i * (q ^ (k - s)) ^ (n - 1 - i) : ℕ) : ℝ) :=
    Nat.cast_sum _ _
  refine ⟨(Nat.cast_le.mpr hC).trans (hsum_cast ▸ Finset.sum_le_sum hterm_le), ?_⟩
  rw [hmid_eq]
  refine (mul_le_mul_of_nonneg_left (geom_inv_sum_le hq n) (by positivity)).trans_eq ?_
  dsimp only [r]
  have hexp2 : (1 - (q : ℝ)⁻¹) ^ (n - 1) * (1 - (q : ℝ)⁻¹) = (1 - (q : ℝ)⁻¹) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [mul_pow, hrpow, ← hexp2, mul_inv]; ring

/-- Upper bound on the inductive Kakeya fiber sum in terms of
$\frac{q^{kn}}{k^{n-1}}(1 - 1/q)^{-n}$. -/
theorem geom_kakeya_bound_real {q : ℕ} (hq : 2 ≤ q) (s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {C : ℕ} (hC : C ≤ ∑ i ∈ Finset.range n,
      q ^ ((q ^ (s + 1) - 1) / (q - 1)) *
        (q ^ (((q ^ (s + 1) - 1) / (q - 1)) - s - 1)) ^ i *
        (q ^ (((q ^ (s + 1) - 1) / (q - 1)) - s)) ^ (n - 1 - i)) :
    let k := (q ^ (s + 1) - 1) / (q - 1)
    (C : ℝ) ≤ ((q ^ (k * n) : ℕ) : ℝ) / (k : ℝ) ^ (n - 1) * (1 - 1 / (q : ℝ)) ^ (-(n : ℝ)) :=
  (geom_kakeya_chain_real hq s hn hC).1.trans (geom_kakeya_chain_real hq s hn hC).2

/-! ### Small Kakeya Sets over $\mathbb{Z}/p^k\mathbb{Z}$ -/

/-- The $p$-adic digit-weighted compression map $g : \mathbb{Z}/p^k\mathbb{Z} \to
\mathbb{Z}/p^k\mathbb{Z}$ for $k = (p^{s+1} - 1)/(p - 1)$. -/
noncomputable def kakeyaCompressionMap (p s : ℕ)
    (u : ZMod (p ^ ((p ^ (s + 1) - 1) / (p - 1)))) :
    ZMod (p ^ ((p ^ (s + 1) - 1) / (p - 1))) :=
  let k := (p ^ (s + 1) - 1) / (p - 1)
  ∑ j ∈ Finset.range k, ((((u.val / p ^ j) % p) * kakeyaCoeffSeq p s j * p ^ j : ℕ) : ZMod (p ^ k))

private noncomputable def kakeyaShiftMap (p s w : ℕ) :
    ZMod (p ^ ((p ^ (s + 1) - 1) / (p - 1))) :=
  let k := (p ^ (s + 1) - 1) / (p - 1)
  (p : ZMod (p ^ k)) * ∑ j ∈ Finset.range (k - 1),
    ((((w / p ^ j) % p) * kakeyaCoeffSeq p s j * p ^ j : ℕ) : ZMod (p ^ k))

private noncomputable def intLinearForm (q s m t_val w : ℕ) : ℤ :=
  (t_val : ℤ) * (w : ℤ) -
    ∑ j ∈ Finset.range m, (((w / q ^ j) % q : ℕ) : ℤ) * (kakeyaCoeffSeq q s j : ℤ) * (q : ℤ) ^ j

private lemma intLinearForm_diff_dvd {q : ℕ} (hq : 2 ≤ q) (s m t_val : ℕ) :
    ∃ β : ℕ, β + s < (q ^ (s + 1) - 1) / (q - 1) ∧
      ∀ {w : ℕ}, w < q ^ m → β + s ≤ m →
        ((q : ℤ) ^ (β + s)) ∣
          (intLinearForm q s m t_val w - intLinearForm q s m t_val (w % q ^ β)) := by
  obtain ⟨β, hβ_lt, _, _, hβ_mod⟩ :=
    exists_kakeyaCoeffSeq_modEq hq s (Nat.mod_lt t_val (Nat.pow_pos (by omega)))
  refine ⟨β, hβ_lt, fun {w} hw hβm ↦ ?_⟩
  let r := w % q ^ β
  have hr_lt : r < q ^ m :=
    (Nat.mod_lt _ (Nat.pow_pos (by omega))).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hexpand : ∀ {x : ℕ}, x < q ^ m → intLinearForm q s m t_val x = ∑ j ∈ Finset.range m,
      ((t_val : ℤ) - (kakeyaCoeffSeq q s j : ℤ)) * (((x / q ^ j) % q : ℕ) : ℤ) * (q : ℤ) ^ j := by
    intro x hx; unfold intLinearForm
    have hx_eq : (x : ℤ) = ∑ j ∈ Finset.range m, (((x / q ^ j) % q : ℕ) : ℤ) * (q : ℤ) ^ j := by
      simpa using congrArg (Nat.cast (R := ℤ)) (sum_digits_eq q m hx).symm
    conv_lhs => rw [hx_eq]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand hw, hexpand hr_lt, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ ↦ ?_
  have hsub_term :
      ((t_val : ℤ) - (kakeyaCoeffSeq q s j : ℤ)) * (((w / q ^ j) % q : ℕ) : ℤ) * (q : ℤ) ^ j -
        ((t_val : ℤ) - (kakeyaCoeffSeq q s j : ℤ)) * (((r / q ^ j) % q : ℕ) : ℤ) * (q : ℤ) ^ j =
      ((t_val : ℤ) - (kakeyaCoeffSeq q s j : ℤ)) *
        ((((w / q ^ j) % q : ℕ) : ℤ) - (((r / q ^ j) % q : ℕ) : ℤ)) * (q : ℤ) ^ j := by ring
  rw [hsub_term]
  by_cases hjβ : j < β
  · have hw_eq : w = r + (q * (q ^ (β - 1 - j) * (w / q ^ β))) * q ^ j := by
      calc
        w = q ^ β * (w / q ^ β) + r := (Nat.div_add_mod w (q ^ β)).symm
        _ = (q * q ^ (β - 1 - j) * q ^ j) * (w / q ^ β) + r := by
              rw [← pow_succ', ← pow_add, show β - 1 - j + 1 + j = β by omega]
        _ = r + (q * (q ^ (β - 1 - j) * (w / q ^ β))) * q ^ j := by ring
    have hdig_eq : (w / q ^ j) % q = (r / q ^ j) % q := by
      conv_lhs => rw [hw_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
        Nat.add_mul_mod_self_left]
    rw [hdig_eq, sub_self, mul_zero, zero_mul]; exact dvd_zero _
  · by_cases hjs : j < β + s
    · let i := j - β
      have hmodN : kakeyaCoeffSeq q s (β + i) ≡ t_val [MOD q ^ (s - i)] :=
        (hβ_mod i (by omega)).trans (Nat.mod_mod_of_dvd t_val (pow_dvd_pow q (by omega)))
      have hmodZ : (kakeyaCoeffSeq q s j : ℤ) ≡ (t_val : ℤ) [ZMOD ((q ^ (s - i) : ℕ) : ℤ)] := by
        rw [show j = β + i by omega]; exact Int.natCast_modEq_iff.mpr hmodN
      obtain ⟨u, hu⟩ : ((q : ℤ) ^ (s - i)) ∣ ((t_val : ℤ) - (kakeyaCoeffSeq q s j : ℤ)) := by
        simpa using hmodZ.dvd
      exact ⟨u * ((((w / q ^ j) % q : ℕ) : ℤ) - (((r / q ^ j) % q : ℕ) : ℤ)), by
        rw [hu, show (q : ℤ) ^ (β + s) = (q : ℤ) ^ (s - i) * (q : ℤ) ^ j by
          rw [← pow_add, show s - i + j = β + s by omega]]; ring⟩
    · obtain ⟨u, hu⟩ : (q : ℤ) ^ (β + s) ∣ (q : ℤ) ^ j := pow_dvd_pow _ (by omega)
      exact ⟨((t_val : ℤ) - (kakeyaCoeffSeq q s j : ℤ)) *
        ((((w / q ^ j) % q : ℕ) : ℤ) - (((r / q ^ j) % q : ℕ) : ℤ)) * u, by rw [hu]; ring⟩

private lemma card_zmod_image_of_pow_dvd {p k M β u : ℕ} (hp : 2 ≤ p)
    (hu : u ≤ k) (F : ℕ → ℤ) (hdvd : ∀ w < p ^ M, ((p : ℤ) ^ u) ∣ (F w - F (w % p ^ β))) :
    ((Finset.range (p ^ M)).image fun w ↦ (F w : ZMod (p ^ k))).card ≤ p ^ β * p ^ (k - u) := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
  let grid := Finset.range (p ^ β) ×ˢ Finset.range (p ^ (k - u))
  let recon : ℕ × ℕ → ZMod (p ^ k) := fun rq ↦
    (F rq.1 : ZMod (p ^ k)) + ((p ^ u * rq.2 : ℕ) : ZMod (p ^ k))
  have hsub : ((Finset.range (p ^ M)).image fun w ↦ (F w : ZMod (p ^ k))) ⊆ grid.image recon := by
    intro z hz; rw [Finset.mem_image] at hz ⊢; obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨d, hd⟩ := hdvd w (Finset.mem_range.mp hw)
    let dZ : ZMod (p ^ k) := (d : ZMod (p ^ k))
    let q_rem := dZ.val % p ^ (k - u)
    refine ⟨(w % p ^ β, q_rem), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.mod_lt _ (Nat.pow_pos (by omega))),
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by omega)))⟩, ?_⟩
    dsimp only [recon]
    have hd_cast : (F w : ZMod (p ^ k)) - (F (w % p ^ β) : ZMod (p ^ k)) =
        ((p ^ u : ℕ) : ZMod (p ^ k)) * dZ := by
      simpa [dZ] using congrArg (Int.cast (R := ZMod (p ^ k))) hd
    have hmul_eq : ((p ^ u : ℕ) : ZMod (p ^ k)) * dZ = ((p ^ u * q_rem : ℕ) : ZMod (p ^ k)) := by
      have hdZ : dZ = ((dZ.val : ℕ) : ZMod (p ^ k)) := (ZMod.natCast_zmod_val dZ).symm
      have hpow_mul : p ^ u * dZ.val = (dZ.val / p ^ (k - u)) * p ^ k + p ^ u * q_rem := by
        conv_lhs => rw [← Nat.div_add_mod dZ.val (p ^ (k - u))]
        rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hu, mul_comm (p ^ k)]
      rw [hdZ, ← Nat.cast_mul, hpow_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
        mul_zero, zero_add]
    rw [hmul_eq] at hd_cast; linear_combination -hd_cast
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp [grid]))

/-- For any prime $p$, $s \in \mathbb{N}$, $k = (p^{s+1} - 1)/(p - 1)$, and
$t \in \mathbb{Z}/p^k\mathbb{Z}$, the image of $u \mapsto tu - g(u)$ under `kakeyaCompressionMap`
has cardinality at most $p^{k - s}$. -/
theorem card_image_sub_kakeyaCompressionMap_le {p : ℕ} (hp : p.Prime) (s : ℕ)
    (t : ZMod (p ^ ((p ^ (s + 1) - 1) / (p - 1)))) :
    let k := (p ^ (s + 1) - 1) / (p - 1)
    have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
    (Finset.univ.image fun u : ZMod (p ^ k) ↦ t * u - kakeyaCompressionMap p s u).card ≤
      p ^ (k - s) := by
  intro k
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  obtain ⟨β, hβ_lt, hdvd⟩ := intLinearForm_diff_dvd hp.two_le s k t.val
  have hsub : (Finset.univ.image fun u : ZMod (p ^ k) ↦ t * u - kakeyaCompressionMap p s u) ⊆
      (Finset.range (p ^ k)).image (fun w ↦ (intLinearForm p s k t.val w : ZMod (p ^ k))) := by
    intro z hz; rw [Finset.mem_image] at hz ⊢; obtain ⟨u, _, rfl⟩ := hz
    refine ⟨u.val, Finset.mem_range.mpr (ZMod.val_lt u), ?_⟩
    dsimp only [k]; unfold intLinearForm kakeyaCompressionMap; dsimp only
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  calc
    (Finset.univ.image fun u : ZMod (p ^ k) ↦ t * u - kakeyaCompressionMap p s u).card
      ≤ ((Finset.range (p ^ k)).image
          fun w ↦ (intLinearForm p s k t.val w : ZMod (p ^ k))).card := Finset.card_le_card hsub
    _ ≤ p ^ β * p ^ (k - (β + s)) :=
        card_zmod_image_of_pow_dvd hp.two_le (by omega) _ fun w hw ↦ hdvd hw (by omega)
    _ = p ^ (k - s) := by rw [← pow_add, show β + (k - (β + s)) = k - s by omega]

/-- There exists $g : \mathbb{Z}/p^k\mathbb{Z} \to \mathbb{Z}/p^k\mathbb{Z}$ such that for every
$t \in \mathbb{Z}/p^k\mathbb{Z}$, the image of $x \mapsto tx - g(x)$ has size at most
$p^k / (k(1 - p^{-1}))$. -/
theorem exists_kakeyaCompressionMap_bound {p : ℕ} (hp : p.Prime) (s : ℕ) :
    let k := (p ^ (s + 1) - 1) / (p - 1)
    have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
    ∃ g : ZMod (p ^ k) → ZMod (p ^ k), ∀ t : ZMod (p ^ k),
      ((Finset.univ.image fun x : ZMod (p ^ k) ↦ t * x - g x).card : ℝ) ≤
        ((p ^ k : ℕ) : ℝ) / ((k : ℝ) * (1 - (p : ℝ)⁻¹)) := by
  intro k; have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  exact ⟨kakeyaCompressionMap p s, fun t ↦
    ((Nat.cast_le (α := ℝ)).mpr (card_image_sub_kakeyaCompressionMap_le hp s t)).trans
      (scale_bound_real hp.two_le s).2⟩

private lemma card_image_sub_kakeyaShiftMap_le {p : ℕ} (hp : p.Prime) (s : ℕ)
    (t : ZMod (p ^ ((p ^ (s + 1) - 1) / (p - 1)))) :
    let k := (p ^ (s + 1) - 1) / (p - 1)
    ((Finset.range (p ^ (k - 1))).image fun w ↦
      t * ((p * w : ℕ) : ZMod (p ^ k)) - kakeyaShiftMap p s w).card ≤ p ^ (k - s - 1) := by
  intro k; have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  obtain ⟨β, hβ_lt, hdvd⟩ := intLinearForm_diff_dvd hp.two_le s (k - 1) t.val
  let F : ℕ → ℤ := fun w ↦ (p : ℤ) * intLinearForm p s (k - 1) t.val w
  have hdvdF : ∀ w < p ^ (k - 1), ((p : ℤ) ^ (1 + β + s)) ∣ (F w - F (w % p ^ β)) := by
    intro w hw; obtain ⟨d, hd⟩ := hdvd hw (by omega)
    exact ⟨d, by dsimp only [F]; rw [← mul_sub, hd, show 1 + β + s =
      (β + s) + 1 by omega, pow_succ]; ring⟩
  have himg_eq : ((Finset.range (p ^ (k - 1))).image fun w ↦
      t * ((p * w : ℕ) : ZMod (p ^ k)) - kakeyaShiftMap p s w) =
      (Finset.range (p ^ (k - 1))).image fun w ↦ (F w : ZMod (p ^ k)) := by
    refine Finset.image_congr fun w _ ↦ ?_
    dsimp only [F, k]; unfold intLinearForm kakeyaShiftMap; dsimp only
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]; ring
  rw [himg_eq]
  exact (card_zmod_image_of_pow_dvd hp.two_le (by omega) F hdvdF).trans_eq
    (by rw [← pow_add, show β + (k - (1 + β + s)) = k - s - 1 by omega])

private lemma exists_small_kakeya_primePow_nat {p : ℕ} (hp : p.Prime) (s n : ℕ) :
    let k := (p ^ (s + 1) - 1) / (p - 1)
    have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
    ∃ S : Finset (Fin n → ZMod (p ^ k)),
      IsKakeya (p ^ k) n S ∧
        S.card ≤ ∑ i ∈ Finset.range n,
          p ^ k * (p ^ (k - s - 1)) ^ i * (p ^ (k - s)) ^ (n - 1 - i) := by
  intro k; classical
  have hk_ge : s + 1 ≤ k := le_geom_len hp.two_le s
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  let fullFib : ZMod (p ^ k) → Finset (ZMod (p ^ k)) := fun t ↦
    Finset.univ.image fun u : ZMod (p ^ k) ↦ t * u - kakeyaCompressionMap p s u
  let shiftFib : ZMod (p ^ k) → Finset (ZMod (p ^ k)) := fun t ↦
    (Finset.range (p ^ (k - 1))).image fun w ↦
      t * ((p * w : ℕ) : ZMod (p ^ k)) - kakeyaShiftMap p s w
  let piece : Fin n → Finset (Fin n → ZMod (p ^ k)) := fun r ↦
    Finset.univ.biUnion fun t : ZMod (p ^ k) ↦
      Fintype.piFinset fun j : Fin n ↦
        if j < r then shiftFib t else if j = r then {t} else fullFib t
  let S : Finset (Fin n → ZMod (p ^ k)) := Finset.univ.biUnion piece
  refine ⟨S, ?_, ?_⟩
  · rw [isKakeya_iff]; intro d
    have hex_unit : ∃ idx : ℕ, ∃ hidx : idx < n, IsUnit (d.rep ⟨idx, hidx⟩) := by
      obtain ⟨i, hi⟩ := (isUnimodular_primePow_iff hp (by omega) d.rep).mp d.rep_isUnimodular
      exact ⟨i.1, i.2, hi⟩
    obtain ⟨hr_lt, cu, hcu⟩ := Nat.find_spec hex_unit
    let r : Fin n := ⟨Nat.find hex_unit, hr_lt⟩
    let v : Fin n → ZMod (p ^ k) := cu⁻¹ • d.rep
    have hv_uni : IsUnimodular (p ^ k) n v :=
      (isUnimodular_units_smul cu⁻¹ (u := d.rep)).mpr d.rep_isUnimodular
    have hmk_v : ProjectiveSpaceZMod.mk v hv_uni = d :=
      (ProjectiveSpaceZMod.mk_units_smul cu⁻¹ d.rep d.rep_isUnimodular).trans
        (ProjectiveSpaceZMod.mk_rep d)
    have hv_r : v r = 1 := by
      change (cu⁻¹ : (ZMod (p ^ k))ˣ) * d.rep r = 1; rw [← hcu, Units.inv_mul]
    have hv_lt : ∀ j : Fin n, j < r →
        (v j).val / p < p ^ (k - 1) ∧ ((p * ((v j).val / p) : ℕ) : ZMod (p ^ k)) = v j := by
      intro j hj
      have hnot_v : ¬ IsUnit (v j) := fun hjv ↦ Nat.find_min hex_unit hj ⟨j.2, by
        have heq : d.rep j = (cu : ZMod (p ^ k)) * v j := by
          change d.rep j = (cu : ZMod (p ^ k)) * ((cu⁻¹ : (ZMod (p ^ k))ˣ) * d.rep j)
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        rw [heq]; exact cu.isUnit.mul hjv⟩
      have hnot_cop : ¬ Nat.Coprime (v j).val (p ^ k) := by
        rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      have hdvd_p : p ∣ (v j).val :=
        hp.dvd_iff_not_coprime.mpr fun hcp ↦ hnot_cop (hcp.symm.pow_right k)
      have hval_lt : (v j).val < p * p ^ (k - 1) :=
        (ZMod.val_lt (v j)).trans_eq (by rw [← pow_succ', show k - 1 + 1 = k by omega])
      exact ⟨Nat.div_lt_of_lt_mul hval_lt,
        by rw [Nat.mul_div_cancel' hdvd_p, ZMod.natCast_zmod_val]⟩
    refine ⟨fun j ↦ if j < r then -kakeyaShiftMap p s ((v j).val / p)
      else if j = r then 0 else -kakeyaCompressionMap p s (v j), ?_⟩
    rw [← hmk_v, projectiveLine_mk]; intro x hx; obtain ⟨t, rfl⟩ := mem_affineLine_iff.mp hx
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩⟩
    by_cases hjr : j < r
    · simp only [hjr, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      obtain ⟨hw_lt, hw_eq⟩ := hv_lt j hjr
      exact Finset.mem_image.mpr ⟨(v j).val / p, Finset.mem_range.mpr hw_lt, by rw [hw_eq]; ring⟩
    · by_cases hjeq : j = r
      · subst hjeq; simp [hv_r]
      · simp only [hjr, hjeq, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.mem_image.mpr ⟨v j, Finset.mem_univ _, by ring⟩
  · simpa [S, piece, ZMod.card] using card_biUnion_piFinset_bound (n := n) Finset.univ
      shiftFib fullFib (p ^ (k - s - 1)) (p ^ (k - s))
      (fun t _ ↦ card_image_sub_kakeyaShiftMap_le hp s t)
      (fun t _ ↦ card_image_sub_kakeyaCompressionMap_le hp s t)

/-- For any prime $p$, scale $s \in \mathbb{N}$, dimension $1 \le n$, and
$k = (p^{s+1} - 1)/(p - 1)$, there exists a Kakeya set $S \subseteq (\mathbb{Z}/p^k\mathbb{Z})^n$
satisfying $|S| \le \frac{p^{kn}}{k^{n-1}}(1 - 1/p)^{-n}$. -/
theorem exists_small_kakeya_primePow {p : ℕ} (hp : p.Prime) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let k := (p ^ (s + 1) - 1) / (p - 1)
    have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
    ∃ S : Finset (Fin n → ZMod (p ^ k)),
      IsKakeya (p ^ k) n S ∧
        (S.card : ℝ) ≤ ((p ^ (k * n) : ℕ) : ℝ) / (k : ℝ) ^ (n - 1) *
          (1 - 1 / (p : ℝ)) ^ (-(n : ℝ)) := by
  intro k; obtain ⟨S, hS_kak, hS_nat⟩ := exists_small_kakeya_primePow_nat hp s n
  exact ⟨S, hS_kak, geom_kakeya_bound_real hp.two_le s hn hS_nat⟩

/-- Repaired two-step inequality for Theorem 1.11 (`body.tex:627, 658`): for any prime $p$,
scale $s \in \mathbb{N}$, dimension $1 \le n$, and $k = (p^{s+1} - 1)/(p - 1)$, there exists a
Kakeya set $S \subseteq (\mathbb{Z}/p^k\mathbb{Z})^n$ satisfying
$|S| \le \sum_{i=0}^{n-1} \frac{p^{kn}}{(k(1 - 1/p))^{n-1} p^i} \le \frac{p^{kn}}{k^{n-1}}(1 -
  1/p)^{-n}$. -/
theorem exists_small_kakeya_primePow_chain {p : ℕ} (hp : p.Prime) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let k := (p ^ (s + 1) - 1) / (p - 1)
    have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
    ∃ S : Finset (Fin n → ZMod (p ^ k)),
      IsKakeya (p ^ k) n S ∧
        (S.card : ℝ) ≤
          (∑ i ∈ Finset.range n,
            ((p ^ (k * n) : ℕ) : ℝ) /
              (((k : ℝ) * (1 - 1 / (p : ℝ))) ^ (n - 1) * (p : ℝ) ^ i)) ∧
        (∑ i ∈ Finset.range n,
            ((p ^ (k * n) : ℕ) : ℝ) /
              (((k : ℝ) * (1 - 1 / (p : ℝ))) ^ (n - 1) * (p : ℝ) ^ i)) ≤
          ((p ^ (k * n) : ℕ) : ℝ) / (k : ℝ) ^ (n - 1) *
            (1 - 1 / (p : ℝ)) ^ (-(n : ℝ)) := by
  intro k; obtain ⟨S, hS_kak, hS_nat⟩ := exists_small_kakeya_primePow_nat hp s n
  exact ⟨S, hS_kak, geom_kakeya_chain_real hp.two_le s hn hS_nat⟩

/-- Specialization of `exists_small_kakeya_primePow` under the hypotheses $p \ge 3$ and
$1 \le s, n$. -/
theorem exists_small_kakeya_primePow_of_ge_three {p s n : ℕ} (hp : p.Prime)
    (_hp3 : 3 ≤ p) (_hs : 1 ≤ s) (hn : 1 ≤ n) :
    let k := (p ^ (s + 1) - 1) / (p - 1)
    have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
    ∃ S : Finset (Fin n → ZMod (p ^ k)),
      IsKakeya (p ^ k) n S ∧
        (S.card : ℝ) ≤ ((p ^ (k * n) : ℕ) : ℝ) / (k : ℝ) ^ (n - 1) *
          (1 - 1 / (p : ℝ)) ^ (-(n : ℝ)) :=
  exists_small_kakeya_primePow hp s hn

/-- Non-degenerate witness for Theorem 1.11 at $p = 3$, $s = 1$, $n = 2$ ($k = 4$). -/
theorem small_kakeya_nondegenerate_witness :
    ∃ S : Finset (Fin 2 → ZMod (3 ^ 4)),
      IsKakeya (3 ^ 4) 2 S ∧
        (S.card : ℝ) ≤ ((3 ^ (4 * 2) : ℕ) : ℝ) / (4 : ℝ) ^ (2 - 1) *
          (1 - 1 / (3 : ℝ)) ^ (-(2 : ℝ)) ∧ S ≠ Finset.univ ∧ S.Nonempty := by
  obtain ⟨S, hS_kak, hS_card⟩ :=
    exists_small_kakeya_primePow (by decide : Nat.Prime 3) 1 (by omega : 1 ≤ 2)
  change IsKakeya (3 ^ 4) 2 S at hS_kak
  change (S.card : ℝ) ≤ ((3 ^ (4 * 2) : ℕ) : ℝ) / (4 : ℝ) ^ (2 - 1) *
      (1 - 1 / (3 : ℝ)) ^ (-(2 : ℝ)) at hS_card
  refine ⟨S, hS_kak, hS_card, ?_, ?_⟩
  · intro huniv
    have hcard : (S.card : ℝ) = 6561 := by simp [huniv, ZMod.card]
    have h23 : (1 - 1 / (3 : ℝ)) ^ (-(2 : ℝ)) = 9 / 4 := by
      rw [show (1 - 1 / (3 : ℝ)) = (2 / 3 : ℝ) by norm_num,
        show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [hcard, h23] at hS_card; norm_num at hS_card
  · let d₀ : ProjectiveSpaceZMod (3 ^ 4) 2 :=
      ProjectiveSpaceZMod.mk (Pi.single 0 1) (isUnimodular_single (by decide) 0)
    obtain ⟨a, ha⟩ := (isKakeya_iff.mp hS_kak) d₀
    exact ⟨a, ha (by rw [projectiveLine_mk, mem_affineLine_iff]; exact ⟨0, by simp⟩)⟩

/-- Counterexample showing that Dhar's intermediate sum
$\sum_{i=0}^{n-1} \frac{q^{k(i+1)}}{(k(1 - 1/q))^i}$ (`body.tex:627`) fails to upper-bound the
inductive fiber sum at $q = 3, s = 1, n = 2$ ($k = 4$), where $C = 2916 > 20331/8$. -/
theorem geom_kakeya_chain_real_counterexample :
    let q : ℕ := 3
    let s : ℕ := 1
    let n : ℕ := 2
    let k : ℕ := (q ^ (s + 1) - 1) / (q - 1)
    let C : ℕ := 2916
    C ≤ ∑ i ∈ Finset.range n,
      q ^ k * (q ^ (k - s - 1)) ^ i * (q ^ (k - s)) ^ (n - 1 - i) ∧
    (∑ i ∈ Finset.range n,
      ((q ^ (k * (i + 1)) : ℕ) : ℝ) / ((k : ℝ) * (1 - 1 / (q : ℝ))) ^ i) < (C : ℝ) := by
  refine ⟨by decide, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num

/-- Cauchy--Schwarz cardinality lower bound for a finite set $S$ containing $m$ lines of uniform
size $L_{\mathrm{card}}$ whose ordered distinct pairwise intersections sum to at most $I$. -/
theorem card_ge_of_uniform_lines {V : Type*} [DecidableEq V]
    {S : Finset V} {m Lcard I : ℕ} (L : Fin m → Finset V)
    (hsub : ∀ idx, L idx ⊆ S) (hcard : ∀ idx, (L idx).card = Lcard)
    (hinter : (∑ idx : Fin m, ∑ idx' ∈ Finset.univ.erase idx, (L idx ∩ L idx').card) ≤ I) :
    ((m * Lcard : ℕ) : ℝ) ^ 2 ≤ ((I + m * Lcard : ℕ) : ℝ) * (S.card : ℝ) := by
  classical
  let r : V → ℕ := fun x ↦ (Finset.univ.filter fun idx : Fin m ↦ x ∈ L idx).card
  have hr_sum : ∑ x ∈ S, r x = m * Lcard := by
    calc
      ∑ x ∈ S, r x = ∑ x ∈ S, ∑ idx : Fin m, if x ∈ L idx then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ idx : Fin m, ∑ x ∈ S, if x ∈ L idx then 1 else 0 := Finset.sum_comm
      _ = ∑ idx : Fin m, (S ∩ L idx).card :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      _ = m * Lcard := by simp [Finset.inter_eq_right.mpr (hsub _), hcard]
  have hr_pairs : ∑ x ∈ S, r x * (r x - 1) =
      ∑ idx : Fin m, ∑ idx' ∈ Finset.univ.erase idx, (L idx ∩ L idx').card := by
    have hpt : ∀ x ∈ S, r x * (r x - 1) =
        ∑ idx : Fin m, ∑ idx' ∈ Finset.univ.erase idx, if x ∈ L idx ∩ L idx' then 1 else 0 := by
      intro x _
      let Fx := Finset.univ.filter fun idx : Fin m ↦ x ∈ L idx
      have hrow : ∀ idx : Fin m,
          (∑ idx' ∈ Finset.univ.erase idx, if x ∈ L idx ∩ L idx' then 1 else 0) =
            if idx ∈ Fx then (Fx.erase idx).card else 0 := fun idx ↦ by
        by_cases h : idx ∈ Fx
        · have hx : x ∈ L idx := (Finset.mem_filter.mp h).2
          have hsub_e : Fx.erase idx =
              (Finset.univ.erase idx).filter fun idx' : Fin m ↦ x ∈ L idx ∩ L idx' := by
            ext idx'
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, Finset.mem_inter,
              true_and, Fx]
            tauto
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, hsub_e, Finset.card_filter]
        · have hx : x ∉ L idx := fun hm ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h]
          exact Finset.sum_eq_zero fun idx' _ ↦
            ite_eq_right_iff.mpr fun hm ↦ absurd (Finset.mem_inter.mp hm).1 hx
      have hfilt : (Finset.univ.filter fun idx : Fin m ↦ idx ∈ Fx) = Fx := by ext; simp
      rw [Finset.sum_congr rfl fun idx _ ↦ hrow idx, ← Finset.sum_filter, hfilt]
      calc
        r x * (r x - 1) = ∑ _idx ∈ Fx, (Fx.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ idx ∈ Fx, (Fx.erase idx).card :=
            Finset.sum_congr rfl fun idx hidx ↦ (Finset.card_erase_of_mem hidx).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx' _ ↦ ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans (hsub idx))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x ↦ (r x : ℝ)) (fun _ ↦ (1 : ℝ))
  have hlhs : (∑ x ∈ S, (r x : ℝ) * 1) ^ 2 = ((m * Lcard : ℕ) : ℝ) ^ 2 := by
    simp only [mul_one, ← Nat.cast_sum, hr_sum]
  have hrhs : (∑ x ∈ S, (r x : ℝ) ^ 2) ≤ ((I + m * Lcard : ℕ) : ℝ) := by
    have hterm : ∀ x ∈ S, r x ^ 2 = r x * (r x - 1) + r x := fun x _ ↦ by
      rcases Nat.eq_zero_or_pos (r x) with h0 | hp
      · simp [h0]
      · zify [hp]; ring
    have hnat : ∑ x ∈ S, r x ^ 2 ≤ I + m * Lcard := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hr_pairs, hr_sum]
      exact Nat.add_le_add_right hinter _
    exact_mod_cast hnat
  rw [hlhs] at hcs
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hrhs (by positivity))

/-- Determinant $\gcd$ of the $192$ canonical projective directions in
$(\mathbb{Z}/128\mathbb{Z})^2$. -/
def detGcd128 (m₁ m₂ : ℕ) : ℕ :=
  let u₁ : ZMod 128 := if m₁ < 128 then 1 else ((2 * (m₁ - 128) : ℕ) : ZMod 128)
  let v₁ : ZMod 128 := if m₁ < 128 then (m₁ : ZMod 128) else 1
  let u₂ : ZMod 128 := if m₂ < 128 then 1 else ((2 * (m₂ - 128) : ℕ) : ZMod 128)
  let v₂ : ZMod 128 := if m₂ < 128 then (m₂ : ZMod 128) else 1
  Nat.gcd (u₁ * v₂ - v₁ * u₂).val 128

private lemma gcd_zmod128_le (z : ZMod 128) (t : ℤ)
    (ht : (t : ZMod 128) = z) : Nat.gcd z.val 128 ≤ Nat.gcd t.natAbs 128 := by
  have hd1 : (Nat.gcd z.val 128 : ℤ) ∣ (z.val : ℤ) := by exact_mod_cast Nat.gcd_dvd_left _ _
  have hd2 : (Nat.gcd z.val 128 : ℤ) ∣ (128 : ℤ) := by exact_mod_cast Nat.gcd_dvd_right _ _
  have h0 : (((t - (z.val : ℤ)) : ℤ) : ZMod 128) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ht, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mp h0
  refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
    (Nat.dvd_gcd (Int.natCast_dvd.mp ?_) (Nat.gcd_dvd_right _ _))
  rw [eq_add_of_sub_eq' hq]; exact dvd_add hd1 (dvd_mul_of_dvd_left hd2 q)

private lemma odd_zmod128_gcd_eq_one (z : ZMod 128) (t : ℤ)
    (ht : (t : ZMod 128) = z) (ht_odd : Odd t) : Nat.gcd z.val 128 = 1 := by
  have h0 : (((t - (z.val : ℤ)) : ℤ) : ZMod 128) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ht, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mp h0
  obtain ⟨r, rfl⟩ := ht_odd
  have hval_odd : z.val % 2 = 1 := by omega
  exact ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hval_odd)).pow_right 7).gcd_eq_one

private lemma gcd_zmod128_eq_natAbs (z : ZMod 128) (t : ℤ)
    (ht : (t : ZMod 128) = z) : Nat.gcd z.val 128 = Nat.gcd t.natAbs 128 := by
  have h0 : (((t - (z.val : ℤ)) : ℤ) : ZMod 128) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ht, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mp h0
  refine le_antisymm (gcd_zmod128_le z t ht) ?_
  refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
    (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
  have hd1 : (Nat.gcd t.natAbs 128 : ℤ) ∣ t := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd2 : (Nat.gcd t.natAbs 128 : ℤ) ∣ (128 : ℤ) := by exact_mod_cast Nat.gcd_dvd_right _ _
  have hzv : (z.val : ℤ) = t - 128 * q := by push_cast at hq; linarith
  have hz_dvd : ((Nat.gcd t.natAbs 128 : ℕ) : ℤ) ∣ ((z.val : ℕ) : ℤ) := by
    rw [hzv]; exact dvd_sub hd1 (dvd_mul_of_dvd_left hd2 q)
  exact_mod_cast hz_dvd

private lemma gcd_xor_eq_gcd_natAbs :
    ∀ (k a b : ℕ), Nat.gcd (a ^^^ b) (2 ^ k) = Nat.gcd ((b : ℤ) - (a : ℤ)).natAbs (2 ^ k)
  | 0, _, _ => by simp
  | k + 1, a, b => by
    have hdiv : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
      simpa using Nat.xor_div_two_pow (a := a) (b := b) (n := 1)
    have hbit : ((a ^^^ b) % 2 = 1) ↔ (a % 2 ≠ b % 2) := by
      have hm : (a ^^^ b) % 2 = a % 2 ^^^ b % 2 := by
        simpa using Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
      rw [hm]
      have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
      have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
      interval_cases a % 2 <;> interval_cases b % 2 <;> simp
    rcases Nat.even_or_odd' a with ⟨a₀, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨b₀, rfl | rfl⟩
    · have hmod0 : (2 * a₀ ^^^ 2 * b₀) % 2 = 0 := by
        have : ¬ ((2 * a₀ ^^^ 2 * b₀) % 2 = 1) := by rw [hbit]; omega
        omega
      have hx_eq : 2 * a₀ ^^^ 2 * b₀ = 2 * (a₀ ^^^ b₀) := by
        rw [← Nat.div_add_mod (2 * a₀ ^^^ 2 * b₀) 2, hdiv, hmod0, add_zero]
        simp
      have habs : (((2 * b₀ : ℕ) : ℤ) - ((2 * a₀ : ℕ) : ℤ)).natAbs =
          2 * ((b₀ : ℤ) - (a₀ : ℤ)).natAbs := by
        rw [show ((2 * b₀ : ℕ) : ℤ) - ((2 * a₀ : ℕ) : ℤ) = (2 : ℤ) * ((b₀ : ℤ) - (a₀ : ℤ)) by
          push_cast; ring, Int.natAbs_mul]; simp
      rw [hx_eq, habs, pow_succ', Nat.gcd_mul_left, Nat.gcd_mul_left,
        gcd_xor_eq_gcd_natAbs k a₀ b₀]
    · have hmod1 : (2 * a₀ ^^^ (2 * b₀ + 1)) % 2 = 1 := hbit.mpr (by omega)
      have hodd_x : Odd (2 * a₀ ^^^ (2 * b₀ + 1)) := Nat.odd_iff.mpr hmod1
      have hodd_i : Odd (((2 * b₀ + 1 : ℕ) : ℤ) - ((2 * a₀ : ℕ) : ℤ)) :=
        ⟨(b₀ : ℤ) - (a₀ : ℤ), by push_cast; ring⟩
      rw [((Nat.coprime_two_right.mpr hodd_x).pow_right (k + 1)).gcd_eq_one,
        ((Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hodd_i)).pow_right (k + 1)).gcd_eq_one]
    · have hmod1 : ((2 * a₀ + 1) ^^^ 2 * b₀) % 2 = 1 := hbit.mpr (by omega)
      have hodd_x : Odd ((2 * a₀ + 1) ^^^ 2 * b₀) := Nat.odd_iff.mpr hmod1
      have hodd_i : Odd (((2 * b₀ : ℕ) : ℤ) - ((2 * a₀ + 1 : ℕ) : ℤ)) :=
        ⟨(b₀ : ℤ) - (a₀ : ℤ) - 1, by push_cast; ring⟩
      rw [((Nat.coprime_two_right.mpr hodd_x).pow_right (k + 1)).gcd_eq_one,
        ((Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hodd_i)).pow_right (k + 1)).gcd_eq_one]
    · have hmod0 : ((2 * a₀ + 1) ^^^ (2 * b₀ + 1)) % 2 = 0 := by
        have : ¬ (((2 * a₀ + 1) ^^^ (2 * b₀ + 1)) % 2 = 1) := by rw [hbit]; omega
        omega
      have hx_eq : (2 * a₀ + 1) ^^^ (2 * b₀ + 1) = 2 * (a₀ ^^^ b₀) := by
        rw [← Nat.div_add_mod ((2 * a₀ + 1) ^^^ (2 * b₀ + 1)) 2, hdiv, hmod0, add_zero,
          show (2 * a₀ + 1) / 2 = a₀ by omega, show (2 * b₀ + 1) / 2 = b₀ by omega]
      have habs : (((2 * b₀ + 1 : ℕ) : ℤ) - ((2 * a₀ + 1 : ℕ) : ℤ)).natAbs =
          2 * ((b₀ : ℤ) - (a₀ : ℤ)).natAbs := by
        rw [show ((2 * b₀ + 1 : ℕ) : ℤ) - ((2 * a₀ + 1 : ℕ) : ℤ) =
          (2 : ℤ) * ((b₀ : ℤ) - (a₀ : ℤ)) by push_cast; ring, Int.natAbs_mul]; simp
      rw [hx_eq, habs, pow_succ', Nat.gcd_mul_left, Nat.gcd_mul_left,
        gcd_xor_eq_gcd_natAbs k a₀ b₀]

/-- Equivalence between `detGcd128` and the XOR-based gcd formula modulo `128`. -/
theorem detGcd128_eq_xor (m₁ m₂ : ℕ) :
    detGcd128 m₁ m₂ = Nat.gcd (if m₁ < 128 then
      (if m₂ < 128 then m₁ ^^^ m₂ else 1)
    else (if m₂ < 128 then 1 else 2 * ((m₁ - 128) ^^^ (m₂ - 128)))) 128 := by
  by_cases hm₁ : m₁ < 128 <;> by_cases hm₂ : m₂ < 128
  · simp only [detGcd128, hm₁, hm₂, ↓reduceIte, one_mul, mul_one]
    rw [gcd_zmod128_eq_natAbs _ ((m₂ : ℤ) - (m₁ : ℤ)) (by push_cast; ring)]
    simpa [show (2 ^ 7 : ℕ) = 128 by norm_num] using (gcd_xor_eq_gcd_natAbs 7 m₁ m₂).symm
  · simp only [detGcd128, hm₁, hm₂, ↓reduceIte, one_mul]
    rw [odd_zmod128_gcd_eq_one _ (1 - (m₁ : ℤ) * (2 * ((m₂ - 128 : ℕ) : ℤ)))
      (by push_cast; ring) ⟨-(m₁ : ℤ) * ((m₂ - 128 : ℕ) : ℤ), by ring⟩]
    simp
  · simp only [detGcd128, hm₁, hm₂, ↓reduceIte, mul_one]
    rw [odd_zmod128_gcd_eq_one _ ((2 * ((m₁ - 128 : ℕ) : ℤ)) * (m₂ : ℤ) - 1)
      (by push_cast; ring) ⟨((m₁ - 128 : ℕ) : ℤ) * (m₂ : ℤ) - 1, by ring⟩]
    simp
  · simp only [detGcd128, hm₁, hm₂, ↓reduceIte, mul_one, one_mul]
    rw [gcd_zmod128_eq_natAbs _ (2 * ((m₁ - 128 : ℕ) : ℤ) - 2 * ((m₂ - 128 : ℕ) : ℤ))
      (by push_cast; ring)]
    have habs : (2 * ((m₁ - 128 : ℕ) : ℤ) - 2 * ((m₂ - 128 : ℕ) : ℤ)).natAbs =
        2 * (((m₂ - 128 : ℕ) : ℤ) - ((m₁ - 128 : ℕ) : ℤ)).natAbs := by
      rw [show 2 * ((m₁ - 128 : ℕ) : ℤ) - 2 * ((m₂ - 128 : ℕ) : ℤ) =
        -(2 : ℤ) * (((m₂ - 128 : ℕ) : ℤ) - ((m₁ - 128 : ℕ) : ℤ)) by ring, Int.natAbs_mul,
        (by decide : (-(2 : ℤ)).natAbs = 2)]
    rw [habs,
      show Nat.gcd (2 * (((m₂ - 128 : ℕ) : ℤ) - ((m₁ - 128 : ℕ) : ℤ)).natAbs) 128 =
        2 * Nat.gcd (((m₂ - 128 : ℕ) : ℤ) - ((m₁ - 128 : ℕ) : ℤ)).natAbs (2 ^ 6) from
        Nat.gcd_mul_left 2 _ 64,
      show Nat.gcd (2 * ((m₁ - 128) ^^^ (m₂ - 128))) 128 =
        2 * Nat.gcd ((m₁ - 128) ^^^ (m₂ - 128)) (2 ^ 6) from
        Nat.gcd_mul_left 2 _ 64]
    exact congrArg (2 * ·) (gcd_xor_eq_gcd_natAbs 6 (m₁ - 128) (m₂ - 128)).symm

private lemma sum_gcd_natAbs_sub_le (k : ℕ) :
    ∀ a : ℕ, a < 2 ^ k → (∑ b ∈ Finset.range (2 ^ k),
      if b = a then 0 else Nat.gcd ((b : ℤ) - (a : ℤ)).natAbs (2 ^ k)) ≤
      k * 2 ^ (k - 1) := by
  induction k with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp
  | succ k ih =>
    intro a ha
    have hsplit : Finset.range (2 ^ (k + 1)) =
        (Finset.range (2 ^ k)).image (2 * ·) ∪ (Finset.range (2 ^ k)).image (2 * · + 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; rcases Nat.even_or_odd' x with ⟨u, rfl | rfl⟩
        · exact Or.inl ⟨u, by rw [pow_succ'] at hx; omega, rfl⟩
        · exact Or.inr ⟨u, by rw [pow_succ'] at hx; omega, rfl⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> rw [pow_succ'] <;> omega
    have hdisj : Disjoint ((Finset.range (2 ^ k)).image (2 * ·))
        ((Finset.range (2 ^ k)).image (2 * · + 1)) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h2; omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun u _ v _ h ↦ by omega), Finset.sum_image (fun u _ v _ h ↦ by omega)]
    have heven_sum : ∀ c a₀ : ℕ, (∑ u ∈ Finset.range (2 ^ k),
        if 2 * u + c = 2 * a₀ + c then 0 else
          Nat.gcd (((2 * u + c : ℕ) : ℤ) - ((2 * a₀ + c : ℕ) : ℤ)).natAbs (2 ^ (k + 1))) =
        2 * ∑ u ∈ Finset.range (2 ^ k),
          (if u = a₀ then 0 else Nat.gcd ((u : ℤ) - (a₀ : ℤ)).natAbs (2 ^ k)) := fun c a₀ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u = a₀
      · subst hu; simp
      · have hne2 : 2 * u + c ≠ 2 * a₀ + c := by omega
        simp only [hu, hne2, ↓reduceIte]
        have habs : (((2 * u + c : ℕ) : ℤ) - ((2 * a₀ + c : ℕ) : ℤ)).natAbs =
            2 * ((u : ℤ) - (a₀ : ℤ)).natAbs := by
          rw [show (((2 * u + c : ℕ) : ℤ) - ((2 * a₀ + c : ℕ) : ℤ)) =
            (2 : ℤ) * ((u : ℤ) - (a₀ : ℤ)) by push_cast; ring, Int.natAbs_mul]; simp
        rw [habs, pow_succ', Nat.gcd_mul_left]
    have hstep : ∀ M : ℕ, M ≤ 2 * (k * 2 ^ (k - 1)) →
        2 ^ k + M ≤ (k + 1) * 2 ^ (k + 1 - 1) := fun M hM ↦ by
      rcases k with _ | k'
      · simp at hM ⊢; omega
      · have h2eq : 2 * ((k' + 1) * 2 ^ (k' + 1 - 1)) = (k' + 1) * 2 ^ (k' + 1) := by
          rw [show k' + 1 - 1 = k' by omega, pow_succ' 2 k']; ring
        have h2eq2 : (k' + 1 + 1) * 2 ^ (k' + 1 + 1 - 1) =
            (k' + 1) * 2 ^ (k' + 1) + 2 ^ (k' + 1) := by
          rw [show k' + 1 + 1 - 1 = k' + 1 by omega]; ring
        omega
    rcases Nat.even_or_odd' a with ⟨a₀, rfl | rfl⟩
    · have ha₀ : a₀ < 2 ^ k := by rw [pow_succ'] at ha; omega
      have heven : (∑ u ∈ Finset.range (2 ^ k), if 2 * u = 2 * a₀ then 0 else
          Nat.gcd (((2 * u : ℕ) : ℤ) - ((2 * a₀ : ℕ) : ℤ)).natAbs (2 ^ (k + 1))) ≤
          2 * (k * 2 ^ (k - 1)) := by
        simpa using (heven_sum 0 a₀).le.trans (Nat.mul_le_mul_left 2 (ih a₀ ha₀))
      have hodd : (∑ u ∈ Finset.range (2 ^ k), if 2 * u + 1 = 2 * a₀ then 0 else
          Nat.gcd (((2 * u + 1 : ℕ) : ℤ) - ((2 * a₀ : ℕ) : ℤ)).natAbs (2 ^ (k + 1))) = 2 ^ k := by
        have hterm : ∀ u ∈ Finset.range (2 ^ k),
            (if 2 * u + 1 = 2 * a₀ then 0 else
              Nat.gcd (((2 * u + 1 : ℕ) : ℤ) - ((2 * a₀ : ℕ) : ℤ)).natAbs (2 ^ (k + 1))) = 1 := by
          intro u _
          have hne : 2 * u + 1 ≠ 2 * a₀ := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          have hodd_int : Odd (((2 * u + 1 : ℕ) : ℤ) - ((2 * a₀ : ℕ) : ℤ)) :=
            ⟨(u : ℤ) - (a₀ : ℤ), by push_cast; ring⟩
          exact ((Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hodd_int)).pow_right
            (k + 1)).gcd_eq_one
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [hodd, add_comm]; exact hstep _ heven
    · have ha₀ : a₀ < 2 ^ k := by rw [pow_succ'] at ha; omega
      have heven : (∑ u ∈ Finset.range (2 ^ k), if 2 * u + 1 = 2 * a₀ + 1 then 0 else
          Nat.gcd (((2 * u + 1 : ℕ) : ℤ) - ((2 * a₀ + 1 : ℕ) : ℤ)).natAbs (2 ^ (k + 1))) ≤
          2 * (k * 2 ^ (k - 1)) :=
        (heven_sum 1 a₀).le.trans (Nat.mul_le_mul_left 2 (ih a₀ ha₀))
      have hodd : (∑ u ∈ Finset.range (2 ^ k), if 2 * u = 2 * a₀ + 1 then 0 else
          Nat.gcd (((2 * u : ℕ) : ℤ) - ((2 * a₀ + 1 : ℕ) : ℤ)).natAbs (2 ^ (k + 1))) = 2 ^ k := by
        have hterm : ∀ u ∈ Finset.range (2 ^ k),
            (if 2 * u = 2 * a₀ + 1 then 0 else
              Nat.gcd (((2 * u : ℕ) : ℤ) - ((2 * a₀ + 1 : ℕ) : ℤ)).natAbs (2 ^ (k + 1))) = 1 := by
          intro u _
          have hne : 2 * u ≠ 2 * a₀ + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          have hodd_int : Odd (((2 * u : ℕ) : ℤ) - ((2 * a₀ + 1 : ℕ) : ℤ)) :=
            ⟨(u : ℤ) - (a₀ : ℤ) - 1, by push_cast; ring⟩
          exact ((Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hodd_int)).pow_right
            (k + 1)).gcd_eq_one
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [hodd]; exact hstep _ heven

/-- Ordered distinct pairwise determinant-$\gcd$ sum across the $192$ directions in
$(\mathbb{Z}/128\mathbb{Z})^2$ is at most $98304$. -/
theorem detGcd128_sum_fin_le :
    (∑ m₁ : Fin 192, ∑ m₂ ∈ Finset.univ.erase m₁, detGcd128 m₁.1 m₂.1) ≤ 98304 := by
  have h128 : ∀ a : ℕ, a < 128 → (∑ b ∈ Finset.range 128, if b = a then 0 else
      Nat.gcd ((b : ℤ) - (a : ℤ)).natAbs 128) ≤ 448 :=
    fun a ha ↦ (sum_gcd_natAbs_sub_le 7 a ha).trans_eq (by norm_num)
  have h64 : ∀ a : ℕ, a < 64 → (∑ b ∈ Finset.range 64, if b = a then 0 else
      Nat.gcd (2 * ((b : ℤ) - (a : ℤ)).natAbs) 128) ≤ 384 := fun a ha ↦ by
    calc
      _ = ∑ b ∈ Finset.range 64,
          2 * (if b = a then 0 else Nat.gcd ((b : ℤ) - (a : ℤ)).natAbs 64) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hb : b = a
            · simp [hb]
            · simp only [hb, ↓reduceIte]
              rw [show (128 : ℕ) = 2 * 64 by norm_num, Nat.gcd_mul_left]
      _ = 2 * ∑ b ∈ Finset.range 64,
          (if b = a then 0 else Nat.gcd ((b : ℤ) - (a : ℤ)).natAbs 64) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (6 * 2 ^ (6 - 1)) := Nat.mul_le_mul_left 2 (sum_gcd_natAbs_sub_le 6 a ha)
      _ = 384 := by norm_num
  have hrow : ∀ m₁ : Fin 192, (∑ m₂ ∈ Finset.univ.erase m₁, detGcd128 m₁.1 m₂.1) ≤ 512 := by
    intro m₁
    have hsplit : (∑ m₂ ∈ Finset.univ.erase m₁, detGcd128 m₁.1 m₂.1) =
        (∑ b ∈ Finset.range 128, if b = m₁.1 then 0 else detGcd128 m₁.1 b) +
        ∑ c ∈ Finset.range 64, if 128 + c = m₁.1 then 0 else detGcd128 m₁.1 (128 + c) := by
      have herase : (∑ m₂ ∈ Finset.univ.erase m₁, detGcd128 m₁.1 m₂.1) =
          ∑ m₂ : Fin 192, if m₂ = m₁ then 0 else detGcd128 m₁.1 m₂.1 := by
        have hfilt : Finset.univ.erase m₁ = Finset.univ.filter (fun m₂ : Fin 192 ↦ m₂ ≠ m₁) := by
          ext x; simp [Finset.mem_erase, Finset.mem_filter]
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        by_cases hm : m₂ = m₁ <;> simp [hm]
      have hfin : (∑ m₂ : Fin 192, if m₂ = m₁ then 0 else detGcd128 m₁.1 m₂.1) =
          ∑ x ∈ Finset.range 192, if x = m₁.1 then 0 else detGcd128 m₁.1 x := by
        rw [← Fin.sum_univ_eq_sum_range (fun x ↦ if x = m₁.1 then 0 else detGcd128 m₁.1 x) 192]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        simp [Fin.ext_iff]
      rw [herase, hfin]
      have h192 : (192 : ℕ) = 128 + 64 := rfl
      conv_lhs => arg 1; rw [h192]
      rw [Finset.sum_range_add]
    rw [hsplit]
    by_cases hm₁ : m₁.1 < 128
    · have hA : (∑ b ∈ Finset.range 128, if b = m₁.1 then 0 else detGcd128 m₁.1 b) ≤ 448 := by
        refine (Finset.sum_le_sum fun b hb ↦ ?_).trans (h128 m₁.1 hm₁)
        by_cases hbm : b = m₁.1
        · simp [hbm]
        · simp only [hbm, ↓reduceIte, detGcd128, hm₁, Finset.mem_range.mp hb, one_mul, mul_one]
          exact gcd_zmod128_le _ ((b : ℤ) - (m₁.1 : ℤ)) (by push_cast; ring)
      have hB : (∑ c ∈ Finset.range 64, if 128 + c = m₁.1 then 0 else detGcd128 m₁.1 (128 + c)) ≤
          64 := by
        have hle : ∀ c ∈ Finset.range 64,
            (if 128 + c = m₁.1 then 0 else detGcd128 m₁.1 (128 + c)) ≤ 1 := by
          intro c _
          have hm1_lt : (m₁ : ℕ) < 128 := hm₁
          have hne : 128 + c ≠ m₁.1 := by omega
          have hlt : ¬ (128 + c < 128) := by omega
          have hsub : 128 + c - 128 = c := by omega
          simp only [hne, ↓reduceIte, detGcd128, hm1_lt, hlt, one_mul, hsub]
          have hodd1 : Odd (1 - (m₁.1 : ℤ) * (2 * (c : ℤ))) :=
            ⟨-(m₁.1 : ℤ) * (c : ℤ), by ring⟩
          exact (odd_zmod128_gcd_eq_one _ (1 - (m₁.1 : ℤ) * (2 * (c : ℤ)))
            (by push_cast; ring) hodd1).le
        exact (Finset.sum_le_sum hle).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one])
      exact Nat.add_le_add hA hB
    · have hA : (∑ b ∈ Finset.range 128, if b = m₁.1 then 0 else detGcd128 m₁.1 b) ≤ 128 := by
        have hle : ∀ b ∈ Finset.range 128,
            (if b = m₁.1 then 0 else detGcd128 m₁.1 b) ≤ 1 := by
          intro b hb
          have hb_lt : b < 128 := Finset.mem_range.mp hb
          have hne : b ≠ m₁.1 := by omega
          simp only [hne, ↓reduceIte, detGcd128, hm₁, hb_lt, mul_one]
          have hodd2 : Odd ((2 * ((m₁.1 - 128 : ℕ) : ℤ)) * (b : ℤ) - 1) :=
            ⟨((m₁.1 - 128 : ℕ) : ℤ) * (b : ℤ) - 1, by ring⟩
          exact (odd_zmod128_gcd_eq_one _ ((2 * ((m₁.1 - 128 : ℕ) : ℤ)) * (b : ℤ) - 1)
            (by push_cast; ring) hodd2).le
        exact (Finset.sum_le_sum hle).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one])
      have hB : (∑ c ∈ Finset.range 64, if 128 + c = m₁.1 then 0 else detGcd128 m₁.1 (128 + c)) ≤
          384 := by
        refine (Finset.sum_le_sum fun c _ ↦ ?_).trans (h64 (m₁.1 - 128) (by omega))
        by_cases hcm : 128 + c = m₁.1
        · simp only [hcm, ↓reduceIte]; exact Nat.zero_le _
        · have hm1_ge : 128 ≤ (m₁ : ℕ) := Nat.le_of_not_lt hm₁
          have hne' : c ≠ m₁.1 - 128 := by omega
          have hlt' : ¬ (128 + c < 128) := by omega
          have hsub : 128 + c - 128 = c := by omega
          simp only [hcm, hne', ↓reduceIte]
          have hdet_eq : detGcd128 m₁.1 (128 + c) =
              Nat.gcd (((2 * (m₁.1 - 128) : ℕ) : ZMod 128) - ((2 * c : ℕ) : ZMod 128)).val 128 := by
            simp only [detGcd128, hm₁, hlt', ↓reduceIte, mul_one, one_mul, hsub]
          rw [hdet_eq]
          have hcast_sub : (((2 * (m₁.1 - 128) : ℕ) : ZMod 128) - ((2 * c : ℕ) : ZMod 128)) =
              (((2 : ℤ) * ((m₁.1 - 128 : ℕ) : ℤ) - (2 : ℤ) * (c : ℤ) : ℤ) : ZMod 128) := by
            push_cast; ring
          have habs_eq : ((2 : ℤ) * ((m₁.1 - 128 : ℕ) : ℤ) - (2 : ℤ) * (c : ℤ)).natAbs =
              2 * ((c : ℤ) - ((m₁.1 - 128 : ℕ) : ℤ)).natAbs := by
            rw [show (2 : ℤ) * ((m₁.1 - 128 : ℕ) : ℤ) - (2 : ℤ) * (c : ℤ) =
              -(2 : ℤ) * ((c : ℤ) - ((m₁.1 - 128 : ℕ) : ℤ)) by ring, Int.natAbs_mul,
              (by decide : (-(2 : ℤ)).natAbs = 2)]
          rw [← habs_eq]
          exact gcd_zmod128_le _ _ hcast_sub.symm
      exact Nat.add_le_add hA hB
  exact (Finset.sum_le_sum fun m₁ _ ↦ hrow m₁).trans_eq (by simp)

private lemma isKakeya_eq_mod {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] (h : M₁ = M₂)
    {T : Finset (Fin n → ZMod M₂)} (hT : IsKakeya M₂ n T) :
    ∃ T' : Finset (Fin n → ZMod M₁), IsKakeya M₁ n T' ∧ T'.card = T.card := by
  subst h
  exact ⟨T, hT, rfl⟩

/-- Counterexample showing that Dhar's claimed bound
$|S| \le \sum_{i=0}^{n-1} \frac{p^{k(i+1)}}{(k(1 - 1/p))^i}$ (`body.tex:627`) fails for every
Kakeya set $S \subseteq (\mathbb{Z}/2^7\mathbb{Z})^2$ ($p = 2, s = 2, n = 2, k = 7$), since every
such $S$ has cardinality at least $4916 > 33664/7$. -/
theorem exists_small_kakeya_primePow_chain_counterexample :
    let p : ℕ := 2
    let s : ℕ := 2
    let n : ℕ := 2
    let k : ℕ := (p ^ (s + 1) - 1) / (p - 1)
    ∀ S : Finset (Fin n → ZMod (p ^ k)), IsKakeya (p ^ k) n S →
      (∑ i ∈ Finset.range n,
        ((p ^ (k * (i + 1)) : ℕ) : ℝ) / ((k : ℝ) * (1 - 1 / (p : ℝ))) ^ i) < (S.card : ℝ) := by
  intro p s n k S hS
  have hk7 : k = 7 := by decide
  have hpk128 : p ^ k = 128 := by decide
  obtain ⟨S', hS', hScard⟩ := isKakeya_eq_mod hpk128.symm hS
  rw [← hScard]
  let dirVec : Fin 192 → Fin 2 → ZMod 128 := fun m ↦
    if m.1 < 128 then ![1, (m.1 : ZMod 128)] else ![((2 * (m.1 - 128) : ℕ) : ZMod 128), 1]
  have huni : ∀ m : Fin 192, IsUnimodular (2 ^ 7) 2 (dirVec m) := fun m ↦ by
    rw [isUnimodular_primePow_iff (by decide : Nat.Prime 2) (by omega : 1 ≤ 7)]
    by_cases hm : m.1 < 128
    · refine ⟨0, ?_⟩
      change IsUnit (dirVec m 0)
      simp only [dirVec, hm, ↓reduceIte, Matrix.cons_val_zero]
      exact isUnit_one
    · refine ⟨1, ?_⟩
      change IsUnit (dirVec m 1)
      simp only [dirVec, hm, ↓reduceIte, Matrix.cons_val_one]
      exact isUnit_one
  let dir : Fin 192 → ProjectiveSpaceZMod (2 ^ 7) 2 :=
    fun m ↦ ProjectiveSpaceZMod.mk (dirVec m) (huni m)
  choose a ha using isKakeya_iff.mp hS'
  let L : Fin 192 → Finset (Fin 2 → ZMod (2 ^ 7)) := fun m ↦ projectiveLine (a (dir m)) (dir m)
  have hinter_pair : ∀ m₁ m₂ : Fin 192, (L m₁ ∩ L m₂).card ≤ detGcd128 m₁.1 m₂.1 := by
    intro m₁ m₂
    rcases (L m₁ ∩ L m₂).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · simp [hemp]
    obtain ⟨hx₀1, hx₀2⟩ := Finset.mem_inter.mp hx₀
    have hL_eq : ∀ m, L m = affineLine (a (dir m)) (dirVec m) := fun m ↦ projectiveLine_mk _ _ _
    rw [hL_eq] at hx₀1 hx₀2
    obtain ⟨t₀, ht₀⟩ := mem_affineLine_iff.mp hx₀1
    obtain ⟨s₀, hs₀⟩ := mem_affineLine_iff.mp hx₀2
    let det : ZMod 128 := dirVec m₁ 0 * dirVec m₂ 1 - dirVec m₁ 1 * dirVec m₂ 0
    let kerFin : Finset (ZMod 128) := Finset.univ.filter fun δ : ZMod 128 ↦ δ * det = 0
    have hker_card : kerFin.card ≤ Nat.gcd det.val 128 := by
      let g := Nat.gcd det.val 128
      have hg_dvd : g ∣ 128 := Nat.gcd_dvd_right _ _
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      have hsub_k : kerFin ⊆ (Finset.range g).image fun q ↦ (((128 / g) * q : ℕ) : ZMod 128) := by
        intro δ hδ
        have hv := congrArg ZMod.val (Finset.mem_filter.mp hδ).2
        rw [ZMod.val_mul, ZMod.val_zero] at hv
        have hdvd128 : 128 ∣ δ.val * det.val := Nat.dvd_of_mod_eq_zero hv
        have hmul_dvd : (128 / g) * g ∣ (δ.val * (det.val / g)) * g := by
          have h128_eq : (128 / g) * g = 128 := Nat.div_mul_cancel hg_dvd
          have hdet_eq : (det.val / g) * g = det.val := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
          rw [h128_eq, mul_assoc, hdet_eq]
          exact hdvd128
        have hcop_symm : Nat.Coprime (128 / g) (det.val / g) :=
          (Nat.coprime_div_gcd_div_gcd hg_pos).symm
        obtain ⟨q, hq⟩ : (128 / g) ∣ δ.val :=
          hcop_symm.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right hg_pos hmul_dvd)
        have hq_lt : q < g := by
          by_contra! hge
          have h128 : 128 ≤ (128 / g) * q :=
            (Nat.div_mul_cancel hg_dvd).symm.trans_le (Nat.mul_le_mul_left _ hge)
          have := ZMod.val_lt δ; omega
        exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq_lt, by rw [← hq,
          ZMod.natCast_zmod_val]⟩
      exact (Finset.card_le_card hsub_k).trans (Finset.card_image_le.trans_eq (by simp [g]))
    have hmap_sub : (L m₁ ∩ L m₂) ⊆ kerFin.image fun δ ↦ a (dir m₁) + (t₀ + δ) • dirVec m₁ := by
      intro x hx; obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx; rw [hL_eq] at hx1 hx2
      obtain ⟨t, rfl⟩ := mem_affineLine_iff.mp hx1; obtain ⟨s, hs⟩ := mem_affineLine_iff.mp hx2
      refine Finset.mem_image.mpr ⟨t - t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hdiff : (t - t₀) • dirVec m₁ = (s - s₀) • dirVec m₂ := by
          ext i; have hi1 := congrFun hs i; have hi0 := congrFun (ht₀.trans hs₀.symm) i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi0 ⊢
          calc
            (t - t₀) * dirVec m₁ i = (a (dir m₁) i + t * dirVec m₁ i) -
                (a (dir m₁) i + t₀ * dirVec m₁ i) := by ring
            _ = (a (dir m₂) i + s * dirVec m₂ i) - (a (dir m₂) i + s₀ * dirVec m₂ i) := by
                rw [hi1, hi0]
            _ = (s - s₀) * dirVec m₂ i := by ring
        have h0 := congrFun hdiff 0; have h1 := congrFun hdiff 1
        simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
        dsimp only [det]
        calc
          (t - t₀) * (dirVec m₁ 0 * dirVec m₂ 1 - dirVec m₁ 1 * dirVec m₂ 0)
            = ((t - t₀) * dirVec m₁ 0) * dirVec m₂ 1 -
                ((t - t₀) * dirVec m₁ 1) * dirVec m₂ 0 := by ring
          _ = ((s - s₀) * dirVec m₂ 0) * dirVec m₂ 1 -
                ((s - s₀) * dirVec m₂ 1) * dirVec m₂ 0 := by rw [h0, h1]
          _ = 0 := by ring
      · rw [add_sub_cancel]
    have hdet_eq : detGcd128 m₁.1 m₂.1 = Nat.gcd det.val 128 := by
      dsimp only [detGcd128, det, dirVec]
      by_cases hm₁ : m₁.1 < 128 <;> by_cases hm₂ : m₂.1 < 128
      · simp only [hm₁, hm₂, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      · simp only [hm₁, hm₂, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      · simp only [hm₁, hm₂, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      · simp only [hm₁, hm₂, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hdet_eq]; exact (Finset.card_le_card hmap_sub).trans (Finset.card_image_le.trans hker_card)
  have hinter_sum : (∑ m₁ : Fin 192, ∑ m₂ ∈ Finset.univ.erase m₁, (L m₁ ∩ L m₂).card) ≤ 98304 :=
    (Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ hinter_pair m₁ m₂).trans
      detGcd128_sum_fin_le
  have hcs := card_ge_of_uniform_lines L (fun m ↦ ha (dir m))
    (fun m ↦ card_projectiveLine (a (dir m)) (dir m)) hinter_sum
  have hlhs_eq : (∑ i ∈ Finset.range n,
      ((p ^ (k * (i + 1)) : ℕ) : ℝ) / ((k : ℝ) * (1 - 1 / (p : ℝ))) ^ i) = 33664 / 7 := by
    have hn2 : n = 2 := rfl
    have hp2 : p = 2 := rfl
    rw [hn2, hk7, hp2, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hcs' : ((192 * 128 : ℕ) : ℝ) ^ 2 ≤ ((98304 + 192 * 128 : ℕ) : ℝ) * (S'.card : ℝ) := hcs
  norm_num at hcs'
  rw [hlhs_eq]
  linarith

/-! ### Small Kakeya Sets over $\mathbb{Z}/N\mathbb{Z}$ -/

/-- For distinct primes $p_0, \dots, p_{r-1}$, scales $s_0, \dots, s_{r-1} \in \mathbb{N}$,
dimension $1 \le n$, $k_i = (p_i^{s_i+1} - 1)/(p_i - 1)$, and $N = \prod_i p_i^{k_i}$, there
exists a Kakeya set $S \subseteq (\mathbb{Z}/N\mathbb{Z})^n$ satisfying
$|S| \le \frac{N^n}{\prod_i k_i^{n-1}} \prod_i (1 - 1/p_i)^{-n}$. -/
theorem exists_small_kakeya_general {r n : ℕ} (p s : Fin r → ℕ)
    (hp : ∀ i : Fin r, (p i).Prime) (hdist : Function.Injective p) (hn : 1 ≤ n) :
    let k : Fin r → ℕ := fun i ↦ (p i ^ (s i + 1) - 1) / (p i - 1)
    let N : ℕ := ∏ i : Fin r, p i ^ k i
    have : NeZero N :=
      ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.ne_of_gt (Nat.pow_pos (hp i).pos)⟩
    ∃ S : Finset (Fin n → ZMod N),
      IsKakeya N n S ∧
        (S.card : ℝ) ≤ ((N : ℝ) ^ n / ∏ i : Fin r, (k i : ℝ) ^ (n - 1)) *
          ∏ i : Fin r, (1 - 1 / (p i : ℝ)) ^ (-(n : ℝ)) := by
  intro k N
  let M : Fin r → ℕ := fun i ↦ p i ^ k i
  have hM_ne : ∀ i : Fin r, NeZero (M i) := fun i ↦ ⟨Nat.ne_of_gt (Nat.pow_pos (hp i).pos)⟩
  have hcop : Pairwise fun i j : Fin r ↦ Nat.Coprime (M i) (M j) := fun i j hij ↦
    (((Nat.coprime_primes (hp i) (hp j)).mpr (hdist.ne hij)).pow_left (k i)).pow_right (k j)
  choose Si hSi_kak hSi_card using fun i ↦ exists_small_kakeya_primePow (hp i) (s i) hn
  obtain ⟨S, hS_kak, hS_card⟩ := exists_isKakeya_prod_moduli M hcop Si hSi_kak
  refine ⟨S, hS_kak, ?_⟩
  have hN_pow : (∏ i : Fin r, ((p i ^ (k i * n) : ℕ) : ℝ)) = (N : ℝ) ^ n := by
    dsimp only [N]; rw [Nat.cast_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_pow, Nat.cast_pow, pow_mul]
  calc
    (S.card : ℝ) = ∏ i : Fin r, ((Si i).card : ℝ) := by rw [hS_card, Nat.cast_prod]
    _ ≤ ∏ i : Fin r, (((p i ^ (k i * n) : ℕ) : ℝ) / (k i : ℝ) ^ (n - 1) *
          (1 - 1 / (p i : ℝ)) ^ (-(n : ℝ))) := by gcongr with i; exact hSi_card i
    _ = ((N : ℝ) ^ n / ∏ i : Fin r, (k i : ℝ) ^ (n - 1)) *
          ∏ i : Fin r, (1 - 1 / (p i : ℝ)) ^ (-(n : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, hN_pow]

/-- Specialization of `exists_small_kakeya_general` under the hypotheses $p_i \ge 3$ and
$1 \le s_i, n$. -/
theorem exists_small_kakeya_general_of_ge_three {r n : ℕ} (p s : Fin r → ℕ)
    (hp : ∀ i : Fin r, (p i).Prime) (_hp3 : ∀ i : Fin r, 3 ≤ p i)
    (hdist : Function.Injective p) (_hs : ∀ i : Fin r, 1 ≤ s i) (hn : 1 ≤ n) :
    let k : Fin r → ℕ := fun i ↦ (p i ^ (s i + 1) - 1) / (p i - 1)
    let N : ℕ := ∏ i : Fin r, p i ^ k i
    have : NeZero N :=
      ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.ne_of_gt (Nat.pow_pos (hp i).pos)⟩
    ∃ S : Finset (Fin n → ZMod N),
      IsKakeya N n S ∧
        (S.card : ℝ) ≤ ((N : ℝ) ^ n / ∏ i : Fin r, (k i : ℝ) ^ (n - 1)) *
          ∏ i : Fin r, (1 - 1 / (p i : ℝ)) ^ (-(n : ℝ)) :=
  exists_small_kakeya_general p s hp hdist hn

end Papers.arxiv_2110_14889
