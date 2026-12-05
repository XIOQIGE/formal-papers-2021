module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Racicot, Giovanni Rosso, "Domination
   in Kn\"odel Graphs", arXiv:2102.00505, https://arxiv.org/abs/2102.00505, DOI:
   https://doi.org/10.46298/dmtcs.7158. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.KnodelGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.KnodelGraph.Domination
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on the Domination Number of Knödel Graphs

Formalization under standard Lean axioms of Section 2 of Jesse Racicot and Giovanni Rosso,
*Domination in Knödel graphs* (`arXiv:2102.00505`, `Discrete Math. Theor. Comput. Sci.` 24(1),
2022).

## Main declarations

- `Papers.«arxiv-2102.00505».IsPrimitiveRootMod`,
  `Papers.«arxiv-2102.00505».isPrimitiveRootMod_def`,
  `Papers.«arxiv-2102.00505».isPrimitiveRootMod_iff`,
  `Papers.«arxiv-2102.00505».isPrimitiveRootMod_iff_isPrimitiveRoot`,
  `Papers.«arxiv-2102.00505».isPrimitiveRootMod_prime_iff`:
  Definition 2.1 (primitive root modulo `n`) and its `IsPrimitiveRoot` equivalence API.
- `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_div_of_prime_dvd`,
  `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_div_of_prime_dvd'`:
  Theorem 1 (`γ(W_n) ≤ n / p` when `n` is even, `p ≤ ⌈log₂ n⌉` is an odd prime dividing `n`,
  and `2` is a primitive root modulo `p`).
- `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_eq_div_of_clog_eq_prime`,
  `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_eq_div_of_clog_eq_prime'`:
  Harutyunyan–Liestman theorem (`γ(W_n) = n / p` when `⌈log₂ n⌉ = p`).
- `Papers.«arxiv-2102.00505».not_forall_even_knodelGraph_dominationNumber_le_div_four_rat`,
  `Papers.«arxiv-2102.00505».not_forall_four_dvd_knodelGraph_dominationNumber_le_div_four`,
  `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_div_four_of_eight_dvd`,
  `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_div_four_add_one`:
  refutations of the universal quarter bound (at `n = 6` and `n = 12`) and sharp repaired bounds.
- `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_div_lt_div_four_rat`,
  `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_div_lt_div_four`,
  `Papers.«arxiv-2102.00505».four_mul_dominationNumber_knodelGraph_lt`:
  Corollary (`γ(W_n) ≤ n / p < n / 4` when `3 < p ≤ ⌈log₂ n⌉`).
- `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_two_mul_div_primePow`,
  `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_two_mul_div_primePow'`,
  `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_min_primePow_prime`,
  `Papers.«arxiv-2102.00505».dominationNumber_knodelGraph_le_min_of_le_factorization`:
  Theorem 2 (`γ(W_n) ≤ 2n / p^k` for `k ≥ 2` and `φ(p^k) < ⌈log₂ n⌉`), combined prime-power
  bound `min (2n / p_h^{e_h}) (n / p_l)`, and non-vacuity witnesses at `(n = 20, p = 5)` and
  `(n = 72, p = 3, k = 2)`.

## Source correspondence

- `Knodel_graph.tex`, Section 2 (`\label{sec:upperbounds}`),
  Definition 2.1 (`\label{def:prim root}`), Harutyunyan–Liestman Theorem
  (`\label{thm: KnodelOriginal}`), Theorem 1 (`\label{thm:1}`), Corollary, Theorem 2
  (`\label{thm:2}`), and the combined prime-power bound.

## Formalization notes

- In Section 2 (unlabeled theorem following Theorem 1), the bound $\gamma(KG_n) \leq n/4$ is
  stated for arbitrary even $n$. This fails for even $n \equiv 2, 4, 6 \pmod 8$ (for instance
  $\gamma(KG_6) = 2 > 6/4$ and $\gamma(KG_{12}) = 4 > 12/4$, where $4 \mid 12$). It holds
  whenever $8 \mid n$ ($n \geq 8$), and $\gamma(KG_n) \leq \lfloor n/4 \rfloor + 1$ holds for
  all even $n \geq 6$.
-/

@[expose] public section

namespace Papers.arxiv_2102_00505

open SimpleGraph (knodelGraph)

/-! ### 1. Definition 2.1: Primitive Root Modulo `n` -/

section PrimitiveRootMod

/-- For `n > 1` and `a : ℤ` coprime to `n`, `a` is a **primitive root modulo `n`** if the
multiplicative order of `(a : ZMod n)` equals Euler's totient `n.totient`. -/
def IsPrimitiveRootMod (a : ℤ) (n : ℕ) : Prop :=
  1 < n ∧ IsCoprime a (n : ℤ) ∧ orderOf (a : ZMod n) = n.totient

/-- Definitional unfolding of `IsPrimitiveRootMod`. -/
theorem isPrimitiveRootMod_def (a : ℤ) (n : ℕ) :
    IsPrimitiveRootMod a n ↔
      1 < n ∧ IsCoprime a (n : ℤ) ∧ orderOf (a : ZMod n) = n.totient :=
  Iff.rfl

/-- Characterization of `IsPrimitiveRootMod`. -/
@[simp, grind =]
theorem isPrimitiveRootMod_iff {a : ℤ} {n : ℕ} :
    IsPrimitiveRootMod a n ↔
      1 < n ∧ IsCoprime a (n : ℤ) ∧ orderOf (a : ZMod n) = n.totient :=
  Iff.rfl

/-- For `1 < n`, `IsPrimitiveRootMod a n` is equivalent to `IsPrimitiveRoot (a : ZMod n) n.totient`.
-/
theorem isPrimitiveRootMod_iff_isPrimitiveRoot {a : ℤ} {n : ℕ} (hn : 1 < n) :
    IsPrimitiveRootMod a n ↔ IsPrimitiveRoot (a : ZMod n) n.totient := by
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  refine ⟨fun ⟨_, _, hord⟩ ↦ ?_, fun h ↦ ⟨hn, ?_, h.eq_orderOf.symm⟩⟩
  · rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [← hord, pow_orderOf_eq_one]
    · rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hl
  · have hunit : IsUnit (a : ZMod n) := h.isUnit hpos.ne'
    have hcop : IsCoprime (n : ℤ) a := (ZMod.isUnit_intCast_iff_isCoprime a n).mp hunit
    exact isCoprime_comm.mp hcop

/-- For a prime `p`, `IsPrimitiveRootMod a p` is equivalent to
`IsPrimitiveRoot (a : ZMod p) (p - 1)`. -/
theorem isPrimitiveRootMod_prime_iff {a : ℤ} {p : ℕ} (hp : p.Prime) :
    IsPrimitiveRootMod a p ↔ IsPrimitiveRoot (a : ZMod p) (p - 1) := by
  rw [isPrimitiveRootMod_iff_isPrimitiveRoot hp.one_lt, Nat.totient_prime hp]

end PrimitiveRootMod

/-! ### 2. Modular Arithmetic and Half-Modulus Constructions -/

section Helpers

private lemma clog_two_eq_log_two_add_one_of_odd_prime_dvd {n p : ℕ}
    (hn0 : 0 < n) (hp : p.Prime) (hp_odd : Odd p) (hdvd : p ∣ n) :
    Nat.clog 2 n = Nat.log 2 n + 1 := by
  have hnot_pow : ∀ a : ℕ, n ≠ 2 ^ a := by
    rintro a rfl
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    have hp_ge : 2 ≤ p := hp.two_le
    have hpeq : p = 2 := by omega
    rw [hpeq] at hp_odd
    exact (by decide : ¬ Odd 2) hp_odd
  have hlt1 : 2 ^ Nat.log 2 n < n :=
    lt_of_le_of_ne (Nat.pow_log_le_self 2 hn0.ne') (Ne.symm (hnot_pow _))
  have hlt2 : n ≤ 2 ^ (Nat.log 2 n + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self one_lt_two n)
  have h1 : Nat.log 2 n < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt1
  have h2 : Nat.clog 2 n ≤ Nat.log 2 n + 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hlt2
  omega

private lemma exists_pow_lt_totient_modEq {m b : ℕ} (hm : 1 < m)
    (hprim : IsPrimitiveRoot (2 : ZMod m) m.totient) (hcop : Nat.Coprime b m) :
    ∃ i < m.totient, 2 ^ i ≡ b [MOD m] := by
  have : NeZero m := ⟨by omega⟩
  have hpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨u, hu⟩ := hprim.isUnit hpos.ne'
  have hord : orderOf u = m.totient := by
    rw [← orderOf_units, hu, hprim.eq_orderOf]
  have hinj : Function.Injective (fun i : Fin m.totient ↦ u ^ i.val) := by
    intro i j hij
    have hi : i.val ∈ Set.Iio (orderOf u) := by simp [hord]
    have hj : j.val ∈ Set.Iio (orderOf u) := by simp [hord]
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj hij)
  have hbij : Function.Bijective (fun i : Fin m.totient ↦ u ^ i.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_fin, ZMod.card_units_eq_totient]⟩
  obtain ⟨i, hi⟩ := hbij.2 (ZMod.unitOfCoprime b hcop)
  refine ⟨i.val, i.isLt, ?_⟩
  have hval := congrArg Units.val hi
  rw [Units.val_pow_eq_pow_val, hu, ZMod.coe_unitOfCoprime] at hval
  exact (ZMod.natCast_eq_natCast_iff (2 ^ i.val) b m).mp (by simpa using hval)

private def blockSet (m q c : ℕ) (hc : c < m) : Finset (Fin (m * q)) :=
  (Finset.range q).attach.image fun k ↦
    ⟨k.1 * m + c, by
      have hk : k.1 < q := Finset.mem_range.mp k.2
      calc
        k.1 * m + c < k.1 * m + m := Nat.add_lt_add_left hc _
        _ = (k.1 + 1) * m := by ring
        _ ≤ q * m := Nat.mul_le_mul_right m hk
        _ = m * q := Nat.mul_comm q m⟩

private lemma card_blockSet_le (m q c : ℕ) (hc : c < m) :
    (blockSet m q c hc).card ≤ q :=
  Finset.card_image_le.trans (by simp)

private lemma mk_mem_blockSet (m q c : ℕ) (hc : c < m) {k : ℕ} (hk : k < q) :
    (⟨k * m + c, by
      calc
        k * m + c < k * m + m := Nat.add_lt_add_left hc _
        _ = (k + 1) * m := by ring
        _ ≤ q * m := Nat.mul_le_mul_right m hk
        _ = m * q := Nat.mul_comm q m⟩ : Fin (m * q)) ∈ blockSet m q c hc :=
  Finset.mem_image.mpr ⟨⟨k, Finset.mem_range.mpr hk⟩, Finset.mem_attach _ _, rfl⟩

private lemma mod_ne_of_notMem_blockSet {m q c : ℕ} (hm : 0 < m) (hc : c < m)
    {x : Fin (m * q)} (hx : x ∉ blockSet m q c hc) : x.val % m ≠ c := by
  intro hmod
  have hxlt : x.val < q * m := Nat.mul_comm m q ▸ x.isLt
  have hdiv : x.val / m < q := (Nat.div_lt_iff_lt_mul hm).mpr hxlt
  have hdm := Nat.div_add_mod x.val m
  have hmul : (x.val / m) * m = m * (x.val / m) := Nat.mul_comm _ _
  have hval : x.val = (x.val / m) * m + c := by omega
  have hmem := mk_mem_blockSet m q c hc hdiv
  have heq : (⟨(x.val / m) * m + c, by
      calc
        (x.val / m) * m + c < (x.val / m) * m + m := Nat.add_lt_add_left hc _
        _ = (x.val / m + 1) * m := by ring
        _ ≤ q * m := Nat.mul_le_mul_right m hdiv
        _ = m * q := Nat.mul_comm q m⟩ : Fin (m * q)) = x := Fin.ext hval.symm
  rw [heq] at hmem
  exact hx hmem

private lemma exists_blockSet_modEq {m q c : ℕ} (hm : 1 < m) (hq : 0 < q) (hc : c < m)
    (hprim : IsPrimitiveRoot (2 : ZMod m) m.totient)
    (x : Fin (m * q)) (hcop : Nat.Coprime (c + x.val + 1) m) :
    ∃ y ∈ blockSet m q c hc, ∃ t ∈ Finset.Icc 1 m.totient,
      y.val + x.val ≡ 2 ^ (t - 1) - 1 [MOD m * q] := by
  obtain ⟨i, hi_lt, hmod⟩ := exists_pow_lt_totient_modEq hm hprim hcop
  have hpow_ge : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hdvd_z : (m : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) - ((c + x.val + 1 : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
  obtain ⟨d, hd⟩ := hdvd_z
  let k' : ℕ := (d.emod (q : ℤ)).toNat
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hk'_nonneg : 0 ≤ d.emod (q : ℤ) := Int.emod_nonneg d hq_pos.ne'
  have hk'_lt : k' < q := by
    have hlt := Int.emod_lt_of_pos d hq_pos
    exact_mod_cast (show ((d.emod (q : ℤ)).toNat : ℤ) < (q : ℤ) by
      rw [Int.toNat_of_nonneg hk'_nonneg]; exact hlt)
  have hk'_cast : (k' : ℤ) = d.emod (q : ℤ) := Int.toNat_of_nonneg hk'_nonneg
  have hed : (q : ℤ) * (d / (q : ℤ)) + (k' : ℤ) = d :=
    hk'_cast ▸ Int.mul_ediv_add_emod d (q : ℤ)
  refine ⟨⟨k' * m + c, _⟩, mk_mem_blockSet m q c hc hk'_lt, i + 1,
    Finset.mem_Icc.mpr ⟨by omega, hi_lt⟩, ?_⟩
  rw [Nat.add_sub_cancel, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  refine ⟨d / (q : ℤ), ?_⟩
  have h1 : (((2 ^ i - 1 : ℕ) : ℤ)) = (2 ^ i : ℕ) - 1 := by omega
  have h2 : (((k' * m + c + x.val : ℕ) : ℤ)) =
      (k' : ℤ) * (m : ℤ) + ((c + x.val + 1 : ℕ) : ℤ) - 1 := by
    push_cast; ring
  have h3 : (((m * q : ℕ) : ℤ)) = (q : ℤ) * (m : ℤ) := by push_cast; ring
  rw [h1, h2, h3]
  have hsub : d - (k' : ℤ) = (q : ℤ) * (d / (q : ℤ)) := by linarith
  calc
    ((2 ^ i : ℕ) : ℤ) - 1 - ((k' : ℤ) * (m : ℤ) + ((c + x.val + 1 : ℕ) : ℤ) - 1)
      = (((2 ^ i : ℕ) : ℤ) - ((c + x.val + 1 : ℕ) : ℤ)) - (k' : ℤ) * (m : ℤ) := by ring
    _ = (d - (k' : ℤ)) * (m : ℤ) := by rw [hd]; ring
    _ = ((q : ℤ) * (d / (q : ℤ))) * (m : ℤ) := by rw [hsub]
    _ = (q : ℤ) * (m : ℤ) * (d / (q : ℤ)) := by ring

end Helpers

/-! ### 3. Theorem 1 and Harutyunyan–Liestman Theorem -/

section TheoremOneAndOriginal

/-- **Odd-prime divisor upper bound**: if `n` is even and has an odd prime factor
`p ≤ ⌈log₂ n⌉` such that `2` is a primitive root modulo `p`, then `γ(W_n) ≤ n / p`. -/
theorem dominationNumber_knodelGraph_le_div_of_prime_dvd
    {n p : ℕ} (hn : Even n) (hp : p.Prime) (hp_odd : Odd p)
    (hdvd : p ∣ n) (hlog : p ≤ Nat.clog 2 n) (hprim : IsPrimitiveRootMod 2 p) :
    (knodelGraph n).dominationNumber ≤ n / p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hn0 : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, Nat.clog_zero_right] at hlog
    omega
  have hclog : Nat.clog 2 n = Nat.log 2 n + 1 :=
    clog_two_eq_log_two_add_one_of_odd_prime_dvd hn0 hp hp_odd hdvd
  have hmlog : p - 1 ≤ Nat.log 2 n := by omega
  have hcop2p : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hp_odd
  have h2pdvd : 2 * p ∣ n := hcop2p.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hn) hdvd
  obtain ⟨q, hnq⟩ := h2pdvd
  have hq0 : 0 < q := by
    by_contra! hq0
    have hq_eq : q = 0 := by omega
    rw [hq_eq, mul_zero] at hnq
    omega
  have hn_eq : n = 2 * (p * q) := by rw [hnq]; ring
  have hdiv_eq : n / p = 2 * q := by
    rw [show n = p * (2 * q) by rw [hnq]; ring, Nat.mul_div_right _ hp.pos]
  have hprim' : IsPrimitiveRoot (2 : ZMod p) (p - 1) :=
    by simpa using (isPrimitiveRootMod_prime_iff hp).mp hprim
  have hprim_tot : IsPrimitiveRoot (2 : ZMod p) p.totient := by
    rwa [Nat.totient_prime hp]
  let U : Finset (Fin (p * q)) := blockSet p q 0 hp.pos
  let W : Finset (Fin (p * q)) := blockSet p q (p - 1) (by omega)
  have hW : ∀ v : Fin (p * q), v ∉ W →
      ∃ u ∈ U, ∃ t ∈ Finset.Icc 1 (p - 1), u.val + v.val ≡ 2 ^ (t - 1) - 1 [MOD p * q] := by
    intro v hv
    have hmod : v.val % p ≠ p - 1 := mod_ne_of_notMem_blockSet hp.pos (by omega) hv
    have hnot_dvd : ¬ p ∣ (0 + v.val + 1) := by
      intro hd
      have h0 : (v.val + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hd)
      have hlt : v.val % p < p := Nat.mod_lt _ hp.pos
      rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt] at h0
      have hlt2 : v.val % p + 1 ≤ p := by omega
      rcases lt_or_eq_of_le hlt2 with hlt' | heq
      · rw [Nat.mod_eq_of_lt hlt'] at h0
        omega
      · omega
    obtain ⟨u, hu, t, ht, hmod_eq⟩ := exists_blockSet_modEq hp.one_lt hq0 hp.pos hprim_tot v
      ((hp.coprime_iff_not_dvd.mpr hnot_dvd).symm)
    rw [Nat.totient_prime hp] at ht
    exact ⟨u, hu, t, ht, hmod_eq⟩
  have hU : ∀ u : Fin (p * q), u ∉ U →
      ∃ v ∈ W, ∃ t ∈ Finset.Icc 1 (p - 1), u.val + v.val ≡ 2 ^ (t - 1) - 1 [MOD p * q] := by
    intro u hu
    have hmod : u.val % p ≠ 0 := mod_ne_of_notMem_blockSet hp.pos hp.pos hu
    have hnot_dvd : ¬ p ∣ ((p - 1) + u.val + 1) := by
      intro hd
      have hsum : (p - 1) + u.val + 1 = u.val + p := by omega
      rw [hsum] at hd
      have hdp : p ∣ u.val := (Nat.dvd_add_left (dvd_refl p)).mp hd
      exact hmod (Nat.mod_eq_zero_of_dvd hdp)
    obtain ⟨v, hv, t, ht, hmod_eq⟩ := exists_blockSet_modEq hp.one_lt hq0 (by omega) hprim_tot u
      ((hp.coprime_iff_not_dvd.mpr hnot_dvd).symm)
    rw [Nat.totient_prime hp] at ht
    exact ⟨v, hv, t, ht, by simpa [Nat.add_comm] using hmod_eq⟩
  have hle := SimpleGraph.dominationNumber_knodelGraph_le_of_halfModulus
    (by simpa [hn_eq] using hmlog) hW hU
  have hUcard : U.card ≤ q := card_blockSet_le p q 0 hp.pos
  have hWcard : W.card ≤ q := card_blockSet_le p q (p - 1) (by omega)
  rw [hdiv_eq, hn_eq]
  omega

/-- **Odd-prime divisor upper bound** (`IsPrimitiveRoot` variant): if `n` is even and has an odd
prime factor `p ≤ ⌈log₂ n⌉` with `IsPrimitiveRoot (2 : ZMod p) (p - 1)`, then `γ(W_n) ≤ n / p`.
-/
theorem dominationNumber_knodelGraph_le_div_of_prime_dvd'
    {n p : ℕ} (hn : Even n) (hp : p.Prime) (hp_odd : Odd p)
    (hdvd : p ∣ n) (hlog : p ≤ Nat.clog 2 n)
    (hprim : IsPrimitiveRoot (2 : ZMod p) (p - 1)) :
    (knodelGraph n).dominationNumber ≤ n / p :=
  dominationNumber_knodelGraph_le_div_of_prime_dvd hn hp hp_odd hdvd hlog
    ((isPrimitiveRootMod_prime_iff hp).mpr (by simpa using hprim))

/-- **Harutyunyan–Liestman exact domination theorem**: if `n` is even, `⌈log₂ n⌉ = p` for an odd
prime `p` dividing `n`, and `2` is a primitive root modulo `p`, then `γ(W_n) = n / p`. -/
theorem dominationNumber_knodelGraph_eq_div_of_clog_eq_prime
    {n p : ℕ} (hn : Even n) (hlog : Nat.clog 2 n = p) (hp : p.Prime)
    (hp_odd : Odd p) (hdvd : p ∣ n) (hprim : IsPrimitiveRootMod 2 p) :
    (knodelGraph n).dominationNumber = n / p := by
  have hle : (knodelGraph n).dominationNumber ≤ n / p :=
    dominationNumber_knodelGraph_le_div_of_prime_dvd hn hp hp_odd hdvd hlog.symm.le hprim
  have hn0 : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, Nat.clog_zero_right] at hlog
    exact hp.ne_zero hlog.symm
  have hclog : Nat.clog 2 n = Nat.log 2 n + 1 :=
    clog_two_eq_log_two_add_one_of_odd_prime_dvd hn0 hp hp_odd hdvd
  have hberge := SimpleGraph.ceil_div_log_le_dominationNumber_knodelGraph hn
  have hdiv_le : n / p ≤ (n + Nat.log 2 n) / (Nat.log 2 n + 1) := by
    rw [← hlog, hclog]
    exact Nat.div_le_div_right (Nat.le_add_right n _)
  exact le_antisymm hle (hdiv_le.trans hberge)

/-- **Harutyunyan–Liestman exact domination theorem** (`IsPrimitiveRoot` variant). -/
theorem dominationNumber_knodelGraph_eq_div_of_clog_eq_prime'
    {n p : ℕ} (hn : Even n) (hlog : Nat.clog 2 n = p) (hp : p.Prime)
    (hp_odd : Odd p) (hdvd : p ∣ n) (hprim : IsPrimitiveRoot (2 : ZMod p) (p - 1)) :
    (knodelGraph n).dominationNumber = n / p :=
  dominationNumber_knodelGraph_eq_div_of_clog_eq_prime hn hlog hp hp_odd hdvd
    ((isPrimitiveRootMod_prime_iff hp).mpr (by simpa using hprim))

end TheoremOneAndOriginal

/-! ### 4. Unlabeled Quarter-Bound Claim: Counterexamples and Sharp Repaired Bounds -/

section QuarterBound

/-- Counterexample at `n = 6` to the unlabeled quarter bound in Section 2: `γ(W_6) = 2 > 6 / 4`.
-/
theorem knodelGraph_six_dominationNumber_gt_div_four_rat :
    (6 : ℚ) / 4 < ((knodelGraph 6).dominationNumber : ℚ) := by
  rw [SimpleGraph.knodelGraph_six_dominationNumber]
  norm_num

/-- Counterexample at `n = 12` (where `4 ∣ 12`) to the unlabeled quarter bound in Section 2:
`γ(W_{12}) = 4 > 3 = 12 / 4`. -/
theorem knodelGraph_twelve_dominationNumber_gt_div_four :
    12 / 4 < (knodelGraph 12).dominationNumber := by
  rw [SimpleGraph.knodelGraph_twelve_dominationNumber]
  decide

/-- Refutation of the universal rational quarter bound `γ(W_n) ≤ n / 4` over all even `n ≥ 6`
(witnessed at `n = 6`). -/
theorem not_forall_even_knodelGraph_dominationNumber_le_div_four_rat :
    ¬ ∀ n : ℕ, Even n → 6 ≤ n → ((knodelGraph n).dominationNumber : ℚ) ≤ (n : ℚ) / 4 := by
  intro h
  have h6 := h 6 (by decide) (by decide)
  have hgt := knodelGraph_six_dominationNumber_gt_div_four_rat
  linarith

/-- Refutation of the universal natural-number quarter bound `γ(W_n) ≤ n / 4` even when
restricted to `4 ∣ n` and `n ≥ 6` (witnessed at `n = 12`). -/
theorem not_forall_four_dvd_knodelGraph_dominationNumber_le_div_four :
    ¬ ∀ n : ℕ, Even n → 6 ≤ n → 4 ∣ n → (knodelGraph n).dominationNumber ≤ n / 4 := by
  intro h
  have h12 := h 12 (by decide) (by decide) (by decide)
  have hgt := knodelGraph_twelve_dominationNumber_gt_div_four
  omega

/-- Sharp repaired quarter bound when `8 ∣ n` (`n ≥ 8`): `γ(W_n) ≤ n / 4`. -/
theorem dominationNumber_knodelGraph_le_div_four_of_eight_dvd
    {n : ℕ} (hdvd : 8 ∣ n) (hn8 : 8 ≤ n) :
    (knodelGraph n).dominationNumber ≤ n / 4 :=
  SimpleGraph.dominationNumber_knodelGraph_le_div_four_of_eight_dvd hdvd hn8

/-- Sharp repaired general quarter-plus-one bound for all even `n ≥ 6`: `γ(W_n) ≤ n / 4 + 1`. -/
theorem dominationNumber_knodelGraph_le_div_four_add_one
    {n : ℕ} (hn : Even n) (hn6 : 6 ≤ n) :
    (knodelGraph n).dominationNumber ≤ n / 4 + 1 :=
  SimpleGraph.dominationNumber_knodelGraph_le_div_four_add_one hn hn6

end QuarterBound

/-! ### 5. Corollary of Theorem 1 -/

section CorollaryOne

private lemma two_mul_le_two_pow_sub_one {p : ℕ} (hp : 5 ≤ p) : 2 * p ≤ 2 ^ (p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction k with
  | zero => decide
  | succ k ih =>
      have hk : 5 ≤ k + 5 := by omega
      have hih := ih hk
      have hpow : 2 ^ (k + 1 + 5 - 1) = 2 * 2 ^ (k + 5 - 1) := by
        rw [show k + 1 + 5 - 1 = (k + 5 - 1) + 1 by omega, pow_succ']
      omega

private lemma prime_five_le_of_three_lt {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 5 ≤ p := by
  rcases (by omega : p = 4 ∨ 5 ≤ p) with rfl | hp5
  · exact absurd hp (by decide)
  · exact hp5

private lemma knodelGraph_corollary_decomp {n p : ℕ} (hn : Even n) (hp : p.Prime)
    (hp3 : 3 < p) (hdvd : p ∣ n) (hlog : p ≤ Nat.clog 2 n) :
    ∃ m : ℕ, 2 ≤ m ∧ n = 2 * p * m := by
  have hp5 : 5 ≤ p := prime_five_le_of_three_lt hp hp3
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hp_odd
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hn) hdvd
  have hn_eq : n = 2 * p * m := by rw [hm, mul_assoc]
  refine ⟨m, ?_, hn_eq⟩
  by_contra! hm2
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · have hn0 : n = 0 := by omega
    rw [hn0, Nat.clog_zero_right] at hlog
    omega
  · rw [mul_one] at hn_eq
    have hclog_le : Nat.clog 2 n ≤ p - 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (hn_eq ▸ two_mul_le_two_pow_sub_one hp5)
    omega

/-- **Strict quarter-domination corollary** (natural-number division form): if `n` is even and
has a prime factor `p` with `3 < p ≤ ⌈log₂ n⌉` such that `2` is a primitive root modulo `p`, then
`γ(W_n) ≤ n / p < n / 4`. -/
theorem dominationNumber_knodelGraph_le_div_lt_div_four
    {n p : ℕ} (hn : Even n) (hp : p.Prime) (hp3 : 3 < p)
    (hdvd : p ∣ n) (hlog : p ≤ Nat.clog 2 n) (hprim : IsPrimitiveRootMod 2 p) :
    (knodelGraph n).dominationNumber ≤ n / p ∧ n / p < n / 4 := by
  have hp5 : 5 ≤ p := prime_five_le_of_three_lt hp hp3
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hle := dominationNumber_knodelGraph_le_div_of_prime_dvd hn hp hp_odd hdvd hlog hprim
  refine ⟨hle, ?_⟩
  obtain ⟨m, hm2, rfl⟩ := knodelGraph_corollary_decomp hn hp hp3 hdvd hlog
  have hdiv_p : (2 * p * m) / p = 2 * m := by
    rw [show 2 * p * m = p * (2 * m) by ring, Nat.mul_div_right _ hp.pos]
  have hmul_le : 4 * (2 * m + 1) ≤ 2 * p * m := by
    have h1 : 10 * m ≤ 2 * p * m := by
      have := Nat.mul_le_mul_right m (by omega : 10 ≤ 2 * p)
      simpa [Nat.mul_assoc] using this
    omega
  have hdiv_4 : 2 * m + 1 ≤ (2 * p * m) / 4 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by simpa [Nat.mul_comm] using hmul_le)
  omega

/-- **Strict quarter-domination corollary** (rational form): if `n` is even and has a prime factor
`p` with `3 < p ≤ ⌈log₂ n⌉` such that `2` is a primitive root modulo `p`, then
`γ(W_n) ≤ (n : ℚ) / p < (n : ℚ) / 4`. -/
theorem dominationNumber_knodelGraph_le_div_lt_div_four_rat
    {n p : ℕ} (hn : Even n) (hp : p.Prime) (hp3 : 3 < p)
    (hdvd : p ∣ n) (hlog : p ≤ Nat.clog 2 n) (hprim : IsPrimitiveRootMod 2 p) :
    ((knodelGraph n).dominationNumber : ℚ) ≤ (n : ℚ) / p ∧ (n : ℚ) / p < (n : ℚ) / 4 := by
  have hp5 : 5 ≤ p := prime_five_le_of_three_lt hp hp3
  obtain ⟨hle, _⟩ := dominationNumber_knodelGraph_le_div_lt_div_four hn hp hp3 hdvd hlog hprim
  obtain ⟨m, hm2, rfl⟩ := knodelGraph_corollary_decomp hn hp hp3 hdvd hlog
  have hn_pos : (0 : ℚ) < ((2 * p * m : ℕ) : ℚ) := by positivity
  have hp_pos : (p : ℚ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · have hcast : (((2 * p * m) / p : ℕ) : ℚ) = ((2 * p * m : ℕ) : ℚ) / (p : ℚ) :=
      Nat.cast_div hdvd hp_pos
    rw [← hcast]
    exact_mod_cast hle
  · exact div_lt_div_of_pos_left hn_pos (by positivity) (by exact_mod_cast (by omega : 4 < p))

/-- **Strict quarter-domination corollary** (strict product form): `4 * γ(W_n) < n`. -/
theorem four_mul_dominationNumber_knodelGraph_lt
    {n p : ℕ} (hn : Even n) (hp : p.Prime) (hp3 : 3 < p)
    (hdvd : p ∣ n) (hlog : p ≤ Nat.clog 2 n) (hprim : IsPrimitiveRootMod 2 p) :
    4 * (knodelGraph n).dominationNumber < n := by
  obtain ⟨hle, hlt⟩ := dominationNumber_knodelGraph_le_div_lt_div_four hn hp hp3 hdvd hlog hprim
  have h1 : 4 * (knodelGraph n).dominationNumber ≤ 4 * (n / p) := Nat.mul_le_mul_left 4 hle
  have h2 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
  linarith

end CorollaryOne

/-! ### 6. Prime-Power Upper Bound, Combined Bound, and Non-Vacuity Witnesses -/

section TheoremTwoAndCombined

private lemma coprime_or_coprime_add_of_not_dvd {p k h : ℕ} (hp : p.Prime)
    (hp_not_dvd : ¬ p ∣ h) (z : ℕ) :
    Nat.Coprime z (p ^ k) ∨ Nat.Coprime (z + h) (p ^ k) := by
  by_cases hz : p ∣ z
  · refine Or.inr ((hp.coprime_iff_not_dvd.mpr fun hdiv ↦ hp_not_dvd ?_).symm.pow_right k)
    exact (Nat.dvd_add_right hz).mp hdiv
  · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hz).symm.pow_right k)

/-- **Prime-power divisor upper bound**: if `n` is even, `p` is an odd prime, `k ≥ 2`,
`φ(p^k) < ⌈log₂ n⌉`, `p^k ∣ n`, and `2` is a primitive root modulo `p^k`, then
`γ(W_n) ≤ 2n / p^k`. -/
theorem dominationNumber_knodelGraph_le_two_mul_div_primePow
    {n p k : ℕ} (hn : Even n) (hp : p.Prime) (hp_odd : Odd p) (hk : 2 ≤ k)
    (hlog : (p ^ k).totient < Nat.clog 2 n) (hdvd : p ^ k ∣ n)
    (hprim : IsPrimitiveRootMod 2 (p ^ k)) :
    (knodelGraph n).dominationNumber ≤ 2 * n / p ^ k := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases (by omega : p = 2 ∨ 3 ≤ p) with rfl | hp3
    · exact absurd hp_odd (by decide)
    · exact hp3
  have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hpk_odd : Odd (p ^ k) := hp_odd.pow
  have hn0 : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, Nat.clog_zero_right] at hlog
    omega
  have hpdvdn : p ∣ n := (dvd_pow_self p (by omega)).trans hdvd
  have hclog : Nat.clog 2 n = Nat.log 2 n + 1 :=
    clog_two_eq_log_two_add_one_of_odd_prime_dvd hn0 hp hp_odd hpdvdn
  have hmlog : (p ^ k).totient ≤ Nat.log 2 n := by omega
  have hcop2pk : Nat.Coprime 2 (p ^ k) :=
    Nat.coprime_two_left.mpr hpk_odd
  obtain ⟨q, hnq⟩ := hcop2pk.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hn) hdvd
  have hq0 : 0 < q := by
    by_contra! hq0
    have hq_eq : q = 0 := by omega
    rw [hq_eq, mul_zero] at hnq
    omega
  have hn_eq : n = 2 * (p ^ k * q) := by rw [hnq]; ring
  have hdiv_eq : 2 * n / p ^ k = 4 * q := by
    rw [show 2 * n = p ^ k * (4 * q) by rw [hnq]; ring, Nat.mul_div_right _ (by omega)]
  have hprim_tot : IsPrimitiveRoot (2 : ZMod (p ^ k)) (p ^ k).totient := by
    simpa using (isPrimitiveRootMod_iff_isPrimitiveRoot hpk_gt).mp hprim
  let m := p ^ k
  have hm0 : 0 < m := by omega
  let h := (m - 1) / 2
  have hm_eq : m = 2 * h + 1 := by
    obtain ⟨t, ht⟩ := hpk_odd
    dsimp [m, h]
    omega
  have hh_lt : h < m := by omega
  have h2h_lt : 2 * h < m := by omega
  have hp_not_dvd_h : ¬ p ∣ h := fun hdiv ↦ by
    have h1 : p ∣ m := dvd_pow_self p (by omega)
    have h2 : p ∣ 1 := by
      rw [show 1 = m - 2 * h by omega]
      exact Nat.dvd_sub h1 (dvd_mul_of_dvd_right hdiv 2)
    exact hp.not_dvd_one h2
  let U : Finset (Fin (m * q)) := blockSet m q 0 hm0 ∪ blockSet m q h hh_lt
  let W : Finset (Fin (m * q)) := blockSet m q h hh_lt ∪ blockSet m q (2 * h) h2h_lt
  have hW : ∀ v : Fin (m * q), v ∉ W →
      ∃ u ∈ U, ∃ t ∈ Finset.Icc 1 m.totient, u.val + v.val ≡ 2 ^ (t - 1) - 1 [MOD m * q] := by
    intro v _
    rcases coprime_or_coprime_add_of_not_dvd hp hp_not_dvd_h (v.val + 1) with hcop | hcop
    · have hcop' : Nat.Coprime (0 + v.val + 1) m := by simpa [m] using hcop
      obtain ⟨u, hu, t, ht, hmod⟩ :=
        exists_blockSet_modEq hpk_gt hq0 hm0 hprim_tot v hcop'
      exact ⟨u, Finset.mem_union_left _ hu, t, ht, hmod⟩
    · have hcop' : Nat.Coprime (h + v.val + 1) m := by
        have hsum : h + v.val + 1 = v.val + 1 + h := by ring
        rw [hsum]
        exact hcop
      obtain ⟨u, hu, t, ht, hmod⟩ :=
        exists_blockSet_modEq hpk_gt hq0 hh_lt hprim_tot v hcop'
      exact ⟨u, Finset.mem_union_right _ hu, t, ht, hmod⟩
  have hU : ∀ u : Fin (m * q), u ∉ U →
      ∃ v ∈ W, ∃ t ∈ Finset.Icc 1 m.totient, u.val + v.val ≡ 2 ^ (t - 1) - 1 [MOD m * q] := by
    intro u _
    rcases coprime_or_coprime_add_of_not_dvd hp hp_not_dvd_h (u.val + h + 1) with hcop | hcop
    · have hcop' : Nat.Coprime (h + u.val + 1) m := by
        have hsum : h + u.val + 1 = u.val + h + 1 := by ring
        rw [hsum]
        exact hcop
      obtain ⟨v, hv, t, ht, hmod⟩ :=
        exists_blockSet_modEq hpk_gt hq0 hh_lt hprim_tot u hcop'
      exact ⟨v, Finset.mem_union_left _ hv, t, ht, by simpa [Nat.add_comm] using hmod⟩
    · have hcop' : Nat.Coprime (2 * h + u.val + 1) m := by
        have hsum : 2 * h + u.val + 1 = u.val + h + 1 + h := by ring
        rw [hsum]
        exact hcop
      obtain ⟨v, hv, t, ht, hmod⟩ :=
        exists_blockSet_modEq hpk_gt hq0 h2h_lt hprim_tot u hcop'
      exact ⟨v, Finset.mem_union_right _ hv, t, ht, by simpa [Nat.add_comm] using hmod⟩
  have hle := SimpleGraph.dominationNumber_knodelGraph_le_of_halfModulus
    (by simpa [m, hn_eq] using hmlog) hW hU
  dsimp [m] at hle
  have hUcard : U.card ≤ 2 * q := by
    calc
      U.card ≤ (blockSet m q 0 hm0).card + (blockSet m q h hh_lt).card :=
        Finset.card_union_le _ _
      _ ≤ q + q := Nat.add_le_add (card_blockSet_le m q 0 hm0) (card_blockSet_le m q h hh_lt)
      _ = 2 * q := by omega
  have hWcard : W.card ≤ 2 * q := by
    calc
      W.card ≤ (blockSet m q h hh_lt).card + (blockSet m q (2 * h) h2h_lt).card :=
        Finset.card_union_le _ _
      _ ≤ q + q := Nat.add_le_add (card_blockSet_le m q h hh_lt)
        (card_blockSet_le m q (2 * h) h2h_lt)
      _ = 2 * q := by omega
  rw [hdiv_eq, hn_eq]
  omega

/-- **Prime-power divisor upper bound** (`IsPrimitiveRoot` variant). -/
theorem dominationNumber_knodelGraph_le_two_mul_div_primePow'
    {n p k : ℕ} (hn : Even n) (hp : p.Prime) (hp_odd : Odd p) (hk : 2 ≤ k)
    (hlog : (p ^ k).totient < Nat.clog 2 n) (hdvd : p ^ k ∣ n)
    (hprim : IsPrimitiveRoot (2 : ZMod (p ^ k)) (p ^ k).totient) :
    (knodelGraph n).dominationNumber ≤ 2 * n / p ^ k := by
  have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  exact dominationNumber_knodelGraph_le_two_mul_div_primePow hn hp hp_odd hk hlog hdvd
    ((isPrimitiveRootMod_iff_isPrimitiveRoot hpk_gt).mpr (by simpa using hprim))

/-- **Combined Prime-Power and Prime Bound**: when `n` is even, `p_l` satisfies the odd-prime
divisor hypotheses, and `p_h ^ e_h` (`e_h ≥ 2`) satisfies the prime-power divisor hypotheses, we
have `γ(W_n) ≤ min (2n / p_h^{e_h}) (n / p_l)`. -/
theorem dominationNumber_knodelGraph_le_min_primePow_prime
    {n p_l p_h e_h : ℕ} (hn : Even n)
    (hp_l : p_l.Prime) (hp_l_odd : Odd p_l) (hdvd_l : p_l ∣ n)
    (hlog_l : p_l ≤ Nat.clog 2 n) (hprim_l : IsPrimitiveRootMod 2 p_l)
    (hp_h : p_h.Prime) (hp_h_odd : Odd p_h) (he_h : 2 ≤ e_h)
    (hlog_h : (p_h ^ e_h).totient < Nat.clog 2 n) (hdvd_h : p_h ^ e_h ∣ n)
    (hprim_h : IsPrimitiveRootMod 2 (p_h ^ e_h)) :
    (knodelGraph n).dominationNumber ≤ min (2 * n / p_h ^ e_h) (n / p_l) :=
  le_min
    (dominationNumber_knodelGraph_le_two_mul_div_primePow
      hn hp_h hp_h_odd he_h hlog_h hdvd_h hprim_h)
    (dominationNumber_knodelGraph_le_div_of_prime_dvd hn hp_l hp_l_odd hdvd_l hlog_l hprim_l)

/-- **Combined Prime-Power Bound via Prime Factorization**: variant expressing `p_h ^ e_h ∣ n` via
`e_h ≤ n.factorization p_h` for `n = 2^{k_1} p_2^{k_2} ⋯ p_j^{k_j}`. -/
theorem dominationNumber_knodelGraph_le_min_of_le_factorization
    {n p_l p_h e_h : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hp_l : p_l.Prime) (hp_l_odd : Odd p_l) (hdvd_l : p_l ∣ n)
    (hlog_l : p_l ≤ Nat.clog 2 n) (hprim_l : IsPrimitiveRootMod 2 p_l)
    (hp_h : p_h.Prime) (hp_h_odd : Odd p_h) (he_h : 2 ≤ e_h)
    (hlog_h : (p_h ^ e_h).totient < Nat.clog 2 n) (he_le : e_h ≤ n.factorization p_h)
    (hprim_h : IsPrimitiveRootMod 2 (p_h ^ e_h)) :
    (knodelGraph n).dominationNumber ≤ min (2 * n / p_h ^ e_h) (n / p_l) :=
  dominationNumber_knodelGraph_le_min_primePow_prime hn hp_l hp_l_odd hdvd_l hlog_l hprim_l
    hp_h hp_h_odd he_h hlog_h ((hp_h.pow_dvd_iff_le_factorization hn0).mpr he_le) hprim_h

/-- `2` is a primitive root modulo `5`. -/
theorem isPrimitiveRootMod_two_five : IsPrimitiveRootMod 2 5 := by
  rw [isPrimitiveRootMod_prime_iff (by decide : Nat.Prime 5), IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  have hdecomp : l = 4 * (l / 4) + l % 4 := (Nat.div_add_mod l 4).symm
  have h24 : (2 : ZMod 5) ^ 4 = 1 := by decide
  rw [hdecomp, pow_add, pow_mul] at hl
  simp only [Int.cast_ofNat, h24, one_pow, one_mul] at hl
  have hrem : l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  rcases hrem with h | h | h <;> rw [h] at hl <;> exact absurd hl (by decide)

/-- Non-vacuity benchmark for the exact prime-ceiling, odd-prime divisor, and strict
quarter-domination bounds at `(n = 20, p = 5)`: `⌈log₂ 20⌉ = 5`, `5 ∣ 20`, `2` is a primitive
root modulo `5`, `γ(W_{20}) = 4`, and `4 * γ(W_{20}) = 16 < 20`. -/
theorem knodelGraph_twenty_dominationNumber_witness :
    (knodelGraph 20).dominationNumber = 4 ∧
      ((knodelGraph 20).dominationNumber : ℚ) ≤ (20 : ℚ) / 5 ∧
      (20 : ℚ) / 5 < (20 : ℚ) / 4 ∧
      4 * (knodelGraph 20).dominationNumber < 20 := by
  have heq : (knodelGraph 20).dominationNumber = 20 / 5 :=
    dominationNumber_knodelGraph_eq_div_of_clog_eq_prime
      (by decide) (by decide) (by decide) (by decide) (by decide) isPrimitiveRootMod_two_five
  have hrat := dominationNumber_knodelGraph_le_div_lt_div_four_rat
    (by decide : Even 20) (by decide : Nat.Prime 5) (by decide : 3 < 5)
    (by decide : 5 ∣ 20) (by decide : 5 ≤ Nat.clog 2 20) isPrimitiveRootMod_two_five
  have hlt := four_mul_dominationNumber_knodelGraph_lt
    (by decide : Even 20) (by decide : Nat.Prime 5) (by decide : 3 < 5)
    (by decide : 5 ∣ 20) (by decide : 5 ≤ Nat.clog 2 20) isPrimitiveRootMod_two_five
  exact ⟨by simpa using heq, hrat.1, hrat.2, hlt⟩

/-- Non-vacuity benchmark for the prime-power divisor and combined prime-power bounds at
`(n = 72, p = 3, k = 2)`: `φ(9) = 6 < 7 = ⌈log₂ 72⌉`, `9 ∣ 72`, `2` is a primitive root modulo
`9`, and `γ(W_{72}) ≤ 2 * 72 / 9 = 16` (strictly tighter than `72 / 3 = 24`). -/
theorem knodelGraph_seventytwo_dominationNumber_witness :
    IsPrimitiveRootMod 2 (3 ^ 2) ∧
      (knodelGraph 72).dominationNumber ≤ 2 * 72 / 3 ^ 2 ∧
      (knodelGraph 72).dominationNumber ≤ min (2 * 72 / 3 ^ 2) (72 / 3) := by
  have hprim3 : IsPrimitiveRootMod 2 3 :=
    (isPrimitiveRootMod_prime_iff (by decide : Nat.Prime 3)).mpr
      (by simpa using SimpleGraph.isPrimitiveRoot_two_zmod_three)
  have hprim9 : IsPrimitiveRootMod 2 (3 ^ 2) :=
    (isPrimitiveRootMod_iff_isPrimitiveRoot (by decide : 1 < 3 ^ 2)).mpr
      (by simpa using SimpleGraph.isPrimitiveRoot_two_zmod_nine)
  have h2 := dominationNumber_knodelGraph_le_two_mul_div_primePow
    (by decide : Even 72) (by decide : Nat.Prime 3) (by decide : Odd 3) (by decide : 2 ≤ 2)
    (by decide : (3 ^ 2).totient < Nat.clog 2 72) (by decide : 3 ^ 2 ∣ 72) hprim9
  have hmin := dominationNumber_knodelGraph_le_min_primePow_prime
    (by decide : Even 72)
    (by decide : Nat.Prime 3) (by decide : Odd 3) (by decide : 3 ∣ 72)
    (by decide : 3 ≤ Nat.clog 2 72) hprim3
    (by decide : Nat.Prime 3) (by decide : Odd 3) (by decide : 2 ≤ 2)
    (by decide : (3 ^ 2).totient < Nat.clog 2 72) (by decide : 3 ^ 2 ∣ 72) hprim9
  exact ⟨hprim9, h2, hmin⟩

end TheoremTwoAndCombined

end Papers.arxiv_2102_00505
