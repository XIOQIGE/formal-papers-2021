module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Bingze, Li Qiong, Mao Haokun, Chen Nan,
   "An efficient hybrid hash based privacy amplification algorithm for quantum key
   distribution", arXiv:2105.13678, https://arxiv.org/abs/2105.13678. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.HashFamily
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2105_13678.EntropyAndHashing
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MMH, MH, Mersenne Reduction, and the MMH-MH Privacy Amplification Algorithm

This module formalizes the hash families and algorithm in Sections 2 and 3.1 of Yan, Li, Mao, and
Chen (`arXiv:2105.13678`, `main.tex`):

- Section 2.1 (`main.tex:171-180`): Multi-linear Modular Hashing (`mmhEval`) over `Z_p^k → Z_p`
  and its `1 / p`-Δ-universality / two-universality (`mmh_isTwoUniversal`).
- Section 2.2 (`main.tex:183-193`): Modular Arithmetic Hashing (`MHKey`, `mhEval`) over
  `Z_{2^α} → Z_{2^β}` and its exact `1 / 2^β`-universality / two-universality
  (`mh_isTwoUniversal`).
- Section 3.1 (`main.tex:199-255`): Mersenne prime modular reduction (`mersenne_modEq`,
  `mersenne_mod_eq_of_lt`, `mersenne_mod_eq_ite`, and `mersenne_literal_eq_counterexample`),
  base-`2^γ` block splitting (`splitBlocksEquiv`, `validInputEquiv`), Algorithm 1
  (`mmhMHAlgorithm1`), and `(1 / p + 1 / 2^β)`-universality of the composite MMH-MH hash family
  (`mmhMH_isUniversalHash`, `mmhMH_mersenne_isUniversalHash`).
-/

public section

namespace Papers.arxiv_2105_13678

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Section 2.1: Multi-linear Modular Hashing (MMH) -/

section MMH

/-- Equations (1)–(2) (`main.tex:175-177`): Multi-linear Modular Hashing `g_a(x) = ∑ i, a_i * x_i`
in `ZMod p`. -/
def mmhEval (p k : ℕ) (a x : Fin k → ZMod p) : ZMod p :=
  ∑ i : Fin k, a i * x i

/-- Evaluating MMH at the zero key always yields `0`. -/
theorem mmhEval_zero_left (p k : ℕ) (x : Fin k → ZMod p) :
    mmhEval p k 0 x = 0 := by
  simp [mmhEval]

/-- For prime `p` and any nonzero MMH key `a ≠ 0`, `g_a` maps the uniform input distribution on
`Z_p^k` to the uniform distribution on `Z_p`. -/
theorem mmhEval_map_uniform_of_ne_zero {p k : ℕ} [Fact p.Prime] {a : Fin k → ZMod p}
    (ha : a ≠ 0) :
    (PMF.uniformOfFintype (Fin k → ZMod p)).map (mmhEval p k a) =
      PMF.uniformOfFintype (ZMod p) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, a i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have hcomm : mmhEval p k a = fun x => ∑ i : Fin k, x i * a i := by
    funext x
    simp only [mmhEval, mul_comm]
  rw [hcomm]
  exact uniformOfFintype_map_linearComb hi₀

/-- Section 2.1 (`main.tex:179`): for prime `p`, the MMH family over `ZMod p` is
`1 / p`-Δ-universal under a uniform key `a ∈ (ZMod p)^k`. -/
theorem mmh_isDeltaUniversalHash (p k : ℕ) [Fact p.Prime] :
    IsDeltaUniversalHash (PMF.uniformOfFintype (Fin k → ZMod p)) (mmhEval p k)
      (Fintype.card (ZMod p) : ℝ≥0∞)⁻¹ := by
  intro x₁ x₂ hne d
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, x₁ i₀ - x₂ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun i => sub_eq_zero.mp (h i))
  have hset : {a : Fin k → ZMod p | mmhEval p k a x₁ - mmhEval p k a x₂ = d} =
      {a : Fin k → ZMod p | ∑ i : Fin k, a i * (x₁ i - x₂ i) = d} := by
    ext a
    simp only [Set.mem_ofPred_eq, mmhEval, ← Finset.sum_sub_distrib, mul_sub]
  rw [hset, toOuterMeasure_uniform_linearComb_eq (d := fun i => x₁ i - x₂ i) (i₀ := i₀) hi₀ d,
    one_div]

/-- Section 2.1 (`main.tex:179`): for prime `p`, the MMH family is two-universal, i.e.,
`1 / |ZMod p|`-universal (`δ = 1 / p`). -/
theorem mmh_isTwoUniversal (p k : ℕ) [Fact p.Prime] :
    IsTwoUniversal (PMF.uniformOfFintype (Fin k → ZMod p)) (mmhEval p k) :=
  (mmh_isDeltaUniversalHash p k).isTwoUniversal

/-- Section 2.1 (`main.tex:179`): explicit `1 / p` collision probability bound for MMH. -/
theorem mmh_isUniversalHash (p k : ℕ) [Fact p.Prime] :
    IsUniversalHash (PMF.uniformOfFintype (Fin k → ZMod p)) (mmhEval p k) (p : ℝ≥0∞)⁻¹ := by
  simpa only [IsTwoUniversal, ZMod.card] using mmh_isTwoUniversal p k

end MMH

/-! ### Section 2.2: Modular Arithmetic Hashing (MH) -/

section MH

/-- Equation (3) (`main.tex:187`): key space `{ (b, c) ∈ Z_{2^α}^2 | gcd(b, 2) = 1 }` for
Modular Arithmetic Hashing. -/
@[ext]
structure MHKey (α : ℕ) where
  /-- Odd multiplier `b ∈ Z_{2^α}`. -/
  b : ZMod (2 ^ α)
  /-- Additive shift `c ∈ Z_{2^α}`. -/
  c : ZMod (2 ^ α)
  /-- Oddness condition `gcd(b, 2) = 1`. -/
  gcd_b_two : Nat.gcd b.val 2 = 1
deriving DecidableEq

/-- Canonical equivalence `MHKey α ≃ Fin (2 ^ (α - 1)) × ZMod (2 ^ α)` for `0 < α`, pairing
the odd multiplier `b = 2 * k + 1` with the additive shift `c`. -/
def mhKeyEquiv (α : ℕ) (hα : 0 < α) : MHKey α ≃ Fin (2 ^ (α - 1)) × ZMod (2 ^ α) where
  toFun key :=
    (⟨key.b.val / 2, by
      have hlt : key.b.val < 2 ^ α := ZMod.val_lt key.b
      have hpow : 2 ^ α = 2 * 2 ^ (α - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hα]
      omega⟩, key.c)
  invFun kc :=
    { b := ((2 * kc.1.val + 1 : ℕ) : ZMod (2 ^ α))
      c := kc.2
      gcd_b_two := by
        have hpow : 2 ^ α = 2 * 2 ^ (α - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hα]
        have hlt : 2 * kc.1.val + 1 < 2 ^ α := by
          have hk := kc.1.isLt
          omega
        rw [ZMod.val_natCast_of_lt hlt]
        have hodd : Odd (2 * kc.1.val + 1) := ⟨kc.1.val, rfl⟩
        exact hodd.coprime_two_right }
  left_inv key := by
    ext
    · have hmod : key.b.val % 2 = 1 := by
        have hne : key.b.val % 2 ≠ 0 := by
          intro h0
          have h2 : 2 ∣ key.b.val := Nat.dvd_of_mod_eq_zero h0
          have hdvd : 2 ∣ Nat.gcd key.b.val 2 := Nat.dvd_gcd h2 dvd_rfl
          rw [key.gcd_b_two] at hdvd
          omega
        omega
      have heq : 2 * (key.b.val / 2) + 1 = key.b.val := by omega
      simp [heq]
    · rfl
  right_inv kc := by
    have hpow : 2 ^ α = 2 * 2 ^ (α - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hα]
    have hlt : 2 * kc.1.val + 1 < 2 ^ α := by
      have hk := kc.1.isLt
      omega
    ext
    · simp only [ZMod.val_natCast_of_lt hlt]
      omega
    · rfl

/-- `MHKey α` is finite for every `α`. -/
instance instFintypeMHKey (α : ℕ) : Fintype (MHKey α) :=
  Fintype.ofEquiv {p : ZMod (2 ^ α) × ZMod (2 ^ α) // Nat.gcd p.1.val 2 = 1}
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun k => ⟨(k.b, k.c), k.gcd_b_two⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `MHKey α` is nonempty whenever `α ≠ 0` (witnessed by `b = 1, c = 0`). -/
instance instNonemptyMHKey (α : ℕ) [NeZero α] : Nonempty (MHKey α) :=
  ⟨(mhKeyEquiv α (Nat.pos_of_ne_zero (NeZero.ne α))).symm (⟨0, by positivity⟩, 0)⟩

/-- Cardinality of the MH key space: `|MHKey α| = 2^(α - 1) * 2^α` for `0 < α`. -/
theorem card_mhKey {α : ℕ} (hα : 0 < α) :
    Fintype.card (MHKey α) = 2 ^ (α - 1) * 2 ^ α := by
  rw [Fintype.card_congr (mhKeyEquiv α hα), Fintype.card_prod, Fintype.card_fin, ZMod.card]

/-- Equation (4) (`main.tex:189-191`): Modular Arithmetic Hashing
`h_{b,c}(x) = ⌊(b * x + c mod 2^α) / 2^(α - β)⌋ ∈ Z_{2^β}`. -/
def mhEval (α β : ℕ) (key : MHKey α) (x : ZMod (2 ^ α)) : ZMod (2 ^ β) :=
  (((key.b * x + key.c).val / 2 ^ (α - β) : ℕ) : ZMod (2 ^ β))

/-- For `β ≤ α`, the integer quotient `(b * x + c).val / 2^(α - β)` is already `< 2^β`, so
casting to `ZMod (2^β)` performs no further wrap-around. -/
theorem mhEval_val {α β : ℕ} (hβ : β ≤ α) (key : MHKey α) (x : ZMod (2 ^ α)) :
    (mhEval α β key x).val = (key.b * x + key.c).val / 2 ^ (α - β) := by
  rw [mhEval, ZMod.val_natCast_of_lt]
  have hlt : (key.b * x + key.c).val < 2 ^ α := ZMod.val_lt _
  have hmul : 2 ^ α = 2 ^ (α - β) * 2 ^ β := by
    rw [← pow_add, Nat.sub_add_cancel hβ]
  exact Nat.div_lt_of_lt_mul (by rw [← hmul]; exact hlt)

/-- Sum of the first `E` odd natural numbers equals `E ^ 2`. -/
private theorem sum_range_two_mul_add_one (E : ℕ) :
    ∑ r ∈ Finset.range E, (2 * r + 1) = E ^ 2 := by
  induction E with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- An odd residue modulo `2 * K` reduces cleanly: `(2 * Q + 1) % (2 * K) = 2 * (Q % K) + 1`. -/
private theorem two_mul_add_one_mod (Q K : ℕ) (hK : 0 < K) :
    (2 * Q + 1) % (2 * K) = 2 * (Q % K) + 1 := by
  conv_lhs => rw [← Nat.div_add_mod Q K]
  rw [show 2 * (K * (Q / K) + Q % K) + 1 = 2 * K * (Q / K) + (2 * (Q % K) + 1) by ring,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt Q hK; omega)]

/-- Fiber-size bound: for odd `z'`, at most `2^s` indices `k < 2^s * 2^j` satisfy
`(k * z' + c) % 2^j = r`. -/
private theorem card_filter_linear_mod_le {n s j z' c r : ℕ}
    (hn : n ≤ 2 ^ s * 2 ^ j) (hz' : Odd z') :
    (Finset.univ.filter fun k : Fin n => (k.val * z' + c) % 2 ^ j = r).card ≤ 2 ^ s := by
  have hcop : Nat.gcd (2 ^ j) z' = 1 :=
    Nat.Coprime.pow_left j (Nat.coprime_comm.mp hz'.coprime_two_right)
  calc
    (Finset.univ.filter fun k : Fin n => (k.val * z' + c) % 2 ^ j = r).card
        ≤ (Finset.range (2 ^ s)).card := by
          refine Finset.card_le_card_of_injOn (fun k => k.val / 2 ^ j) (fun k _ => ?_) ?_
          · exact Finset.mem_coe.2 (Finset.mem_range.2
              (Nat.div_lt_of_lt_mul (k.isLt.trans_le (hn.trans_eq (mul_comm _ _)))))
          · intro k₁ hk₁ k₂ hk₂ hdiv
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk₁ hk₂
            have hmod : k₁.val ≡ k₂.val [MOD 2 ^ j] :=
              Nat.ModEq.cancel_right_of_coprime hcop
                (Nat.ModEq.add_right_cancel' c (hk₁.trans hk₂.symm))
            apply Fin.ext
            rw [← Nat.div_add_mod k₁.val (2 ^ j), ← Nat.div_add_mod k₂.val (2 ^ j)]
            exact congrArg₂ (· + ·) (congrArg (2 ^ j * ·) hdiv) hmod
    _ = 2 ^ s := Finset.card_range _

/-- Exact count of residues `u < 2^α` whose block quotient mod `2^(α - β)` is preserved under
shifting by `t < 2^(α - β)`: there are exactly `2^β * (2^(α - β) - t)` such residues. -/
private theorem card_shift_div_eq_of_lt {α β t : ℕ} (hβpos : 0 < β) (hβα : β < α)
    (ht : t < 2 ^ (α - β)) :
    (Finset.univ.filter fun u : Fin (2 ^ α) =>
        (u.val + t) % 2 ^ α / 2 ^ (α - β) = u.val / 2 ^ (α - β)).card =
      2 ^ β * (2 ^ (α - β) - t) := by
  set M := 2 ^ β
  set P := 2 ^ (α - β)
  set N := 2 ^ α
  have hPpos : 0 < P := by positivity
  have hMge2 : 2 ≤ M := by
    have : 2 ^ 1 ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) hβpos
    simpa [M] using this
  have hN : N = M * P := by
    dsimp only [N, M, P]
    rw [← pow_add, Nat.add_sub_cancel' hβα.le]
  let e : Fin M × Fin P ≃ Fin N :=
    { toFun := fun qr =>
        ⟨qr.1.val * P + qr.2.val, by
          have h1 : qr.1.val + 1 ≤ M := qr.1.isLt
          have h2 : qr.2.val < P := qr.2.isLt
          have h3 : qr.1.val * P + P ≤ M * P := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right P h1
          omega⟩
      invFun := fun u =>
        (⟨u.val / P, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN]; exact u.isLt)⟩,
          ⟨u.val % P, Nat.mod_lt u.val hPpos⟩)
      left_inv := fun ⟨q, r⟩ => by
        ext
        · change (q.val * P + r.val) / P = q.val
          rw [mul_comm, Nat.mul_add_div hPpos, Nat.div_eq_of_lt r.isLt, add_zero]
        · change (q.val * P + r.val) % P = r.val
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun u => by
        ext
        change u.val / P * P + u.val % P = u.val
        rw [mul_comm, Nat.div_add_mod] }
  have hiff (qr : Fin M × Fin P) :
      ((e qr).val + t) % N / P = (e qr).val / P ↔ qr.2.val + t < P := by
    have hq_div : (e qr).val / P = qr.1.val := by
      change (qr.1.val * P + qr.2.val) / P = qr.1.val
      rw [mul_comm, Nat.mul_add_div hPpos, Nat.div_eq_of_lt qr.2.isLt, add_zero]
    rw [hq_div]
    constructor
    · intro heq
      by_contra hge
      push Not at hge
      have hr : qr.2.val < P := qr.2.isLt
      have hrem : qr.2.val + t - P < P := by omega
      have hremN : qr.2.val + t - P < N :=
        hrem.trans_le (hN ▸ Nat.le_mul_of_pos_left P (by omega))
      have hdecomp : (e qr).val + t = (qr.1.val + 1) * P + (qr.2.val + t - P) := by
        change qr.1.val * P + qr.2.val + t = _
        have : (qr.1.val + 1) * P = qr.1.val * P + P := Nat.succ_mul _ _
        omega
      by_cases hlast : qr.1.val + 1 < M
      · have hltN : (e qr).val + t < N := by
          have : (qr.1.val + 1) * P + P ≤ M * P := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right P hlast
          omega
        rw [Nat.mod_eq_of_lt hltN, hdecomp, mul_comm (qr.1.val + 1) P,
          Nat.mul_add_div hPpos, Nat.div_eq_of_lt hrem, add_zero] at heq
        omega
      · have hqeq : qr.1.val + 1 = M := by have := qr.1.isLt; omega
        have hmodN : ((e qr).val + t) % N = qr.2.val + t - P := by
          rw [hdecomp, hqeq, ← hN, Nat.add_mod_left, Nat.mod_eq_of_lt hremN]
        rw [hmodN, Nat.div_eq_of_lt hrem] at heq
        omega
    · intro hltP
      have hltN : (e qr).val + t < N := by
        change qr.1.val * P + qr.2.val + t < N
        have : qr.1.val * P + P ≤ M * P := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right P qr.1.isLt
        omega
      rw [Nat.mod_eq_of_lt hltN]
      change (qr.1.val * P + qr.2.val + t) / P = qr.1.val
      rw [add_assoc, mul_comm, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hltP, add_zero]
  have hcard_eq :
      (Finset.univ.filter fun u : Fin N => (u.val + t) % N / P = u.val / P).card =
        (Finset.univ.filter fun qr : Fin M × Fin P => qr.2.val + t < P).card := by
    refine Finset.card_bij (fun u _ => e.symm u) (fun u hu => ?_)
      (fun u₁ _ u₂ _ h => e.symm.injective h)
      (fun qr hqr => ⟨e qr, ?_, e.symm_apply_apply qr⟩)
    · rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _,
        (hiff (e.symm u)).mp (by simpa only [Equiv.apply_symm_apply] using hu.2)⟩
    · rw [Finset.mem_filter] at hqr ⊢
      exact ⟨Finset.mem_univ _, (hiff qr).mpr hqr.2⟩
  rw [hcard_eq]
  have hprod :
      (Finset.univ.filter fun qr : Fin M × Fin P => qr.2.val + t < P) =
        Finset.univ ×ˢ (Finset.univ.filter fun r : Fin P => r.val + t < P) := by
    ext ⟨q, r⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hsub :
      (Finset.univ.filter fun r : Fin P => r.val + t < P).card =
        (Finset.range (P - t)).card := by
    refine Finset.card_bij (fun r _ => r.val) (fun r hr => ?_) (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩, ?_, rfl⟩)
    · rw [Finset.mem_filter] at hr
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hm
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
  rw [hsub, Finset.card_range]

/-- Exact count when `2^α - 2^(α - β) < t < 2^α`: by symmetry `u ↦ (u + t) % 2^α`, there are
`2^β * (2^(α - β) - (2^α - t))` colliding shifts. -/
private theorem card_shift_div_eq_of_gt {α β t : ℕ} (hβpos : 0 < β) (hβα : β < α)
    (ht_lt : t < 2 ^ α) (ht_gt : 2 ^ α - 2 ^ (α - β) < t) :
    (Finset.univ.filter fun u : Fin (2 ^ α) =>
        (u.val + t) % 2 ^ α / 2 ^ (α - β) = u.val / 2 ^ (α - β)).card =
      2 ^ β * (2 ^ (α - β) - (2 ^ α - t)) := by
  set N := 2 ^ α
  set P := 2 ^ (α - β)
  set t' := N - t
  have hNpos : 0 < N := by positivity
  have ht'_lt : t' < P := by omega
  have hbij :
      (Finset.univ.filter fun u : Fin N => (u.val + t) % N / P = u.val / P).card =
        (Finset.univ.filter fun v : Fin N => (v.val + t') % N / P = v.val / P).card := by
    refine Finset.card_bij
      (fun u _ => ⟨(u.val + t) % N, Nat.mod_lt _ hNpos⟩)
      (fun u hu => ?_)
      (fun u₁ _ u₂ _ h => ?_)
      (fun v hv => ⟨⟨(v.val + t') % N, Nat.mod_lt _ hNpos⟩, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hback : ((u.val + t) % N + t') % N = u.val := by
        rw [Nat.mod_add_mod, add_assoc, show t + t' = N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt u.isLt]
      simpa only [hback] using hu.2.symm
    · have hval : (u₁.val + t) % N = (u₂.val + t) % N := congrArg Fin.val h
      have h1 : ((u₁.val + t) % N + t') % N = u₁.val := by
        rw [Nat.mod_add_mod, add_assoc, show t + t' = N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt u₁.isLt]
      have h2 : ((u₂.val + t) % N + t') % N = u₂.val := by
        rw [Nat.mod_add_mod, add_assoc, show t + t' = N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt u₂.isLt]
      exact Fin.ext (by rw [← h1, hval, h2])
    · rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hfwd : ((v.val + t') % N + t) % N = v.val := by
        rw [Nat.mod_add_mod, add_assoc, show t' + t = N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt v.isLt]
      simpa only [hfwd] using hv.2.symm
    · ext
      change ((v.val + t') % N + t) % N = v.val
      rw [Nat.mod_add_mod, add_assoc, show t' + t = N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt v.isLt]
  rw [hbij]
  exact card_shift_div_eq_of_lt hβpos hβα ht'_lt

/-- Zero collisions when `2^(α - β) ≤ t ≤ 2^α - 2^(α - β)`. -/
private theorem card_shift_div_eq_zero {α β t : ℕ} (ht_lo : 2 ^ (α - β) ≤ t)
    (ht_hi : t ≤ 2 ^ α - 2 ^ (α - β)) :
    (Finset.univ.filter fun u : Fin (2 ^ α) =>
        (u.val + t) % 2 ^ α / 2 ^ (α - β) = u.val / 2 ^ (α - β)).card = 0 := by
  set N := 2 ^ α
  set P := 2 ^ (α - β)
  have hPpos : 0 < P := by positivity
  have hPN : P ≤ N := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le α β)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ heq
  have h1 := Nat.div_add_mod u.val P
  have h2 := Nat.div_add_mod ((u.val + t) % N) P
  have h3 := Nat.mod_lt u.val hPpos
  have h4 := Nat.mod_lt ((u.val + t) % N) hPpos
  have hu : u.val < N := u.isLt
  rw [heq] at h2
  generalize P * (u.val / P) = A at h1 h2
  rcases lt_or_ge (u.val + t) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h2 h4
    omega
  · have hsub_lt : u.val + t - N < N := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2 h4
    omega

/-- Combined collision count for any shift `t < 2^α` when `0 < β < α`. -/
private def shiftCollCount (α β t : ℕ) : ℕ :=
  if t < 2 ^ (α - β) then 2 ^ β * (2 ^ (α - β) - t)
  else if 2 ^ α - 2 ^ (α - β) < t then 2 ^ β * (2 ^ (α - β) - (2 ^ α - t))
  else 0

private theorem card_shift_div_eq_shiftCollCount {α β t : ℕ} (hβpos : 0 < β) (hβα : β < α)
    (ht : t < 2 ^ α) :
    (Finset.univ.filter fun u : Fin (2 ^ α) =>
        (u.val + t) % 2 ^ α / 2 ^ (α - β) = u.val / 2 ^ (α - β)).card =
      shiftCollCount α β t := by
  unfold shiftCollCount
  split_ifs with h1 h2
  · exact card_shift_div_eq_of_lt hβpos hβα h1
  · exact card_shift_div_eq_of_gt hβpos hβα ht h2
  · exact card_shift_div_eq_zero (not_lt.mp h1) (not_lt.mp h2)

/-- Exact sum of `shiftCollCount` over odd residues `2^s * (2*r + 1)` for `r < 2^j`, weighted by
`2^s`, is at most `2^(α - 1) * 2^(α - β)`. -/
private theorem mul_sum_shiftCollCount_le {α β s j : ℕ} (hβpos : 0 < β) (hβα : β < α)
    (hαeq : α = s + 1 + j) :
    2 ^ s * ∑ r ∈ Finset.range (2 ^ j), shiftCollCount α β (2 ^ s * (2 * r + 1)) ≤
      2 ^ (α - 1) * 2 ^ (α - β) := by
  set S := 2 ^ s
  set J := 2 ^ j
  set P := 2 ^ (α - β)
  set N := 2 ^ α
  have hN : N = S * (2 * J) := by
    dsimp only [N, S, J]
    rw [hαeq, pow_add, pow_add, pow_one]
    ring
  rcases le_or_gt (α - β) s with hle | hlt
  · have hPS : P ≤ S := Nat.pow_le_pow_right (by norm_num) hle
    have hzero : ∀ r ∈ Finset.range J, shiftCollCount α β (S * (2 * r + 1)) = 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      have h1 : S ≤ S * (2 * r + 1) := Nat.le_mul_of_pos_right S (by omega)
      have h2 : S * (2 * r + 1) + S ≤ N := by
        rw [hN, ← Nat.mul_add_one]
        exact Nat.mul_le_mul_left S (by omega)
      unfold shiftCollCount
      have hn1 : ¬ S * (2 * r + 1) < 2 ^ (α - β) := by dsimp only [P] at hPS; omega
      have hn2 : ¬ 2 ^ α - 2 ^ (α - β) < S * (2 * r + 1) := by dsimp only [P, N] at hPS h2; omega
      simp [hn1, hn2]
    rw [Finset.sum_eq_zero hzero, mul_zero]
    exact Nat.zero_le _
  · set E := 2 ^ (α - β - s - 1)
    have hPE : P = S * (2 * E) := by
      dsimp only [P, S, E]
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have h2EJ : 2 * E ≤ J := by
      dsimp only [E, J]
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hdisj : Disjoint (Finset.range E) (Finset.Ico (J - E) J) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rw [Finset.mem_range] at hr1
      rw [Finset.mem_Ico] at hr2
      omega
    have hsub : Finset.range E ∪ Finset.Ico (J - E) J ⊆ Finset.range J := by
      intro r hr
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hr
      rw [Finset.mem_range]
      omega
    have hout : ∀ r ∈ Finset.range J, r ∉ Finset.range E ∪ Finset.Ico (J - E) J →
        shiftCollCount α β (S * (2 * r + 1)) = 0 := by
      intro r hr hnot
      rw [Finset.mem_range] at hr
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hnot
      push Not at hnot
      have hrE : E ≤ r := hnot.1
      have hrJE : r < J - E := by
        have := hnot.2
        omega
      have h1 : P ≤ S * (2 * r + 1) := by
        rw [hPE]
        exact Nat.mul_le_mul_left S (by omega)
      have h2 : S * (2 * r + 1) + P ≤ N := by
        rw [hPE, hN, ← mul_add]
        exact Nat.mul_le_mul_left S (by omega)
      unfold shiftCollCount
      have hn1 : ¬ S * (2 * r + 1) < 2 ^ (α - β) := by dsimp only [P] at h1; omega
      have hn2 : ¬ 2 ^ α - 2 ^ (α - β) < S * (2 * r + 1) := by dsimp only [P, N] at h2; omega
      simp [hn1, hn2]
    have hsum_split :
        ∑ r ∈ Finset.range J, shiftCollCount α β (S * (2 * r + 1)) =
          ∑ r ∈ Finset.range E, shiftCollCount α β (S * (2 * r + 1)) +
            ∑ r ∈ Finset.Ico (J - E) J, shiftCollCount α β (S * (2 * r + 1)) := by
      rw [← Finset.sum_union hdisj]
      exact (Finset.sum_subset hsub hout).symm
    have hlow :
        ∑ r ∈ Finset.range E, shiftCollCount α β (S * (2 * r + 1)) =
          ∑ r ∈ Finset.range E, (2 ^ β * P - 2 ^ β * S * (2 * r + 1)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hltP : S * (2 * r + 1) < 2 ^ (α - β) := by
        change S * (2 * r + 1) < P
        rw [hPE]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      unfold shiftCollCount
      simp only [hltP, ↓reduceIte]
      change 2 ^ β * (P - S * (2 * r + 1)) = 2 ^ β * P - 2 ^ β * S * (2 * r + 1)
      rw [Nat.mul_sub_left_distrib, mul_assoc]
    have hhigh :
        ∑ r ∈ Finset.Ico (J - E) J, shiftCollCount α β (S * (2 * r + 1)) =
          ∑ r ∈ Finset.range E, (2 ^ β * P - 2 ^ β * S * (2 * r + 1)) := by
      refine Finset.sum_bij (fun r _ => J - 1 - r) (fun r hr => ?_)
        (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun r' hr' => ⟨J - 1 - r', ?_, ?_⟩) (fun r hr => ?_)
      · rw [Finset.mem_Ico] at hr
        rw [Finset.mem_range]
        omega
      · rw [Finset.mem_Ico] at hr₁ hr₂
        omega
      · rw [Finset.mem_range] at hr'
        rw [Finset.mem_Ico]
        omega
      · rw [Finset.mem_range] at hr'
        omega
      · rw [Finset.mem_Ico] at hr
        have hdiff : 2 ^ α - S * (2 * r + 1) = S * (2 * (J - 1 - r) + 1) := by
          change N - S * (2 * r + 1) = _
          rw [hN, ← Nat.mul_sub_left_distrib]
          congr 1
          omega
        have hgeP : ¬ S * (2 * r + 1) < 2 ^ (α - β) := by
          have : P ≤ S * (2 * r + 1) := by
            rw [hPE]
            exact Nat.mul_le_mul_left S (by omega)
          dsimp only [P] at this
          omega
        have hgtNP : 2 ^ α - 2 ^ (α - β) < S * (2 * r + 1) := by
          have hleN : S * (2 * r + 1) ≤ N := by
            rw [hN]
            exact Nat.mul_le_mul_left S (by omega)
          have hltP' : N - S * (2 * r + 1) < P := by
            have hd' : N - S * (2 * r + 1) = S * (2 * (J - 1 - r) + 1) := hdiff
            rw [hd', hPE]
            exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
          dsimp only [N, P] at hleN hltP'
          omega
        unfold shiftCollCount
        simp only [hgeP, hgtNP, ↓reduceIte, hdiff]
        change 2 ^ β * (P - S * (2 * (J - 1 - r) + 1)) =
          2 ^ β * P - 2 ^ β * S * (2 * (J - 1 - r) + 1)
        rw [Nat.mul_sub_left_distrib, mul_assoc]
    have hsum_half :
        ∑ r ∈ Finset.range E, (2 ^ β * P - 2 ^ β * S * (2 * r + 1)) =
          2 ^ β * (E ^ 2 * S) := by
      have hle_term (r : ℕ) (hr : r ∈ Finset.range E) :
          2 ^ β * S * (2 * r + 1) ≤ 2 ^ β * P := by
        rw [Finset.mem_range] at hr
        rw [hPE, mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left S (by omega))
      have hadd :
          ∑ r ∈ Finset.range E, (2 ^ β * P - 2 ^ β * S * (2 * r + 1)) +
            ∑ r ∈ Finset.range E, (2 ^ β * S * (2 * r + 1)) =
          ∑ _r ∈ Finset.range E, (2 ^ β * P) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hle_term r hr)
      rw [← Finset.mul_sum, sum_range_two_mul_add_one, Finset.sum_const, Finset.card_range,
        smul_eq_mul] at hadd
      have hgoal : E * (2 ^ β * P) =
          2 ^ β * (E ^ 2 * S) + 2 ^ β * S * E ^ 2 := by
        rw [hPE]
        ring
      rw [hgoal] at hadd
      exact Nat.add_right_cancel hadd
    rw [hsum_split, hlow, hhigh, hsum_half]
    have htarget :
        S * (2 ^ β * (E ^ 2 * S) + 2 ^ β * (E ^ 2 * S)) = 2 ^ (α - 1) * P := by
      have hpow : 2 ^ β * S * E = 2 ^ (α - 1) := by
        dsimp only [S, E]
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc
        S * (2 ^ β * (E ^ 2 * S) + 2 ^ β * (E ^ 2 * S))
            = (2 ^ β * S * E) * (S * (2 * E)) := by ring
        _ = 2 ^ (α - 1) * P := by rw [hpow, hPE]
    exact le_of_eq htarget

/-- Exact collision count for MH on distinct inputs `x ≠ y` when `0 < β < α`:
at most `2^(α - 1) * 2^(α - β)` of the `2^(α - 1) * 2^α` keys cause `h_{b,c}(x) = h_{b,c}(y)`. -/
private theorem card_filter_mhEval_eq_le {α β : ℕ} (hβpos : 0 < β) (hβα : β < α)
    {x y : ZMod (2 ^ α)} (hxy : x ≠ y) :
    (Finset.univ.filter fun key : MHKey α => mhEval α β key x = mhEval α β key y).card ≤
      2 ^ (α - 1) * 2 ^ (α - β) := by
  have hαpos : 0 < α := hβpos.trans hβα
  let N := 2 ^ α
  let P := 2 ^ (α - β)
  have hNpos : 0 < N := by positivity
  -- Rewrite the key count via `mhKeyEquiv` as a sum over odd multipliers `k` and shifts `c`.
  have hkey_sum :
      (Finset.univ.filter fun key : MHKey α => mhEval α β key x = mhEval α β key y).card =
        ∑ k : Fin (2 ^ (α - 1)),
          (Finset.univ.filter fun c : ZMod N =>
            (((2 * k.val + 1 : ℕ) : ZMod N) * x + c).val / P =
              (((2 * k.val + 1 : ℕ) : ZMod N) * y + c).val / P).card := by
    have h1 :
        (Finset.univ.filter fun key : MHKey α => mhEval α β key x = mhEval α β key y).card =
          (Finset.univ.filter fun kc : Fin (2 ^ (α - 1)) × ZMod N =>
            mhEval α β ((mhKeyEquiv α hαpos).symm kc) x =
              mhEval α β ((mhKeyEquiv α hαpos).symm kc) y).card := by
      refine Finset.card_bij (fun key _ => mhKeyEquiv α hαpos key) (fun key hkey => ?_)
        (fun _ _ _ _ h => (mhKeyEquiv α hαpos).injective h)
        (fun kc hkc => ⟨(mhKeyEquiv α hαpos).symm kc, ?_, Equiv.apply_symm_apply _ _⟩)
      · rw [Finset.mem_filter] at hkey ⊢
        exact ⟨Finset.mem_univ _, by simpa only [Equiv.symm_apply_apply] using hkey.2⟩
      · rw [Finset.mem_filter] at hkc ⊢
        exact ⟨Finset.mem_univ _, hkc.2⟩
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have heq :
        mhEval α β ((mhKeyEquiv α hαpos).symm (k, c)) x =
          mhEval α β ((mhKeyEquiv α hαpos).symm (k, c)) y ↔
        (((2 * k.val + 1 : ℕ) : ZMod N) * x + c).val / P =
          (((2 * k.val + 1 : ℕ) : ZMod N) * y + c).val / P := by
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        simpa only [mhEval_val hβα.le, mhKeyEquiv, Equiv.coe_fn_symm_mk] using hv
      · intro h
        apply ZMod.val_injective
        simpa only [mhEval_val hβα.le, mhKeyEquiv, Equiv.coe_fn_symm_mk] using h
    simp [heq]
  -- For each odd multiplier `k`, reindex `c ↦ u = b * y + c` to reduce to `shiftCollCount`.
  have hinner (k : Fin (2 ^ (α - 1))) :
      (Finset.univ.filter fun c : ZMod N =>
          (((2 * k.val + 1 : ℕ) : ZMod N) * x + c).val / P =
            (((2 * k.val + 1 : ℕ) : ZMod N) * y + c).val / P).card =
        shiftCollCount α β (((2 * k.val + 1) * (x - y).val) % N) := by
    set b : ZMod N := ((2 * k.val + 1 : ℕ) : ZMod N)
    set t : ℕ := ((2 * k.val + 1) * (x - y).val) % N
    have ht_lt : t < N := Nat.mod_lt _ hNpos
    have hbt : (b * (x - y)).val = t := by
      dsimp only [b, t]
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    have hbij :
        (Finset.univ.filter fun c : ZMod N => (b * x + c).val / P = (b * y + c).val / P).card =
          (Finset.univ.filter fun u : Fin N => (u.val + t) % N / P = u.val / P).card := by
      refine Finset.card_bij
        (fun c _ => ⟨(b * y + c).val, ZMod.val_lt _⟩)
        (fun c hc => ?_)
        (fun c₁ _ c₂ _ h => ?_)
        (fun u hu => ⟨(u.val : ZMod N) - b * y, ?_, ?_⟩)
      · rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsum : ((b * y + c).val + t) % N = (b * x + c).val := by
          rw [← hbt, ← ZMod.val_add]
          congr 1
          ring
        simpa only [hsum] using hc.2
      · have hval : (b * y + c₁).val = (b * y + c₂).val := congrArg Fin.val h
        have heq := ZMod.val_injective N hval
        exact add_left_cancel heq
      · rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hby : (b * y + ((u.val : ZMod N) - b * y)).val = u.val := by
          rw [add_sub_cancel, ZMod.val_natCast_of_lt u.isLt]
        have hbx : (b * x + ((u.val : ZMod N) - b * y)).val = (u.val + t) % N := by
          have : b * x + ((u.val : ZMod N) - b * y) = (u.val : ZMod N) + b * (x - y) := by ring
          rw [this, ZMod.val_add, ZMod.val_natCast_of_lt u.isLt, hbt]
        simpa only [hby, hbx] using hu.2
      · ext
        change (b * y + ((u.val : ZMod N) - b * y)).val = u.val
        rw [add_sub_cancel, ZMod.val_natCast_of_lt u.isLt]
    rw [hbij]
    exact card_shift_div_eq_shiftCollCount hβpos hβα ht_lt
  rw [hkey_sum]
  simp_rw [hinner]
  -- Factor `(x - y).val = 2^s * z'` with `z'` odd.
  have hd_pos : 0 < (x - y).val := by
    have hne0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hval0 : (x - y).val ≠ 0 := fun h0 => hne0 ((ZMod.val_eq_zero _).mp h0)
    omega
  obtain ⟨s, z', hz', hz⟩ := Nat.exists_eq_two_pow_mul_odd hd_pos.ne'
  have hs : s < α := by
    have h1 : 2 ^ s ≤ (x - y).val := hz ▸ Nat.le_mul_of_pos_right _ hz'.pos
    have h2 : (x - y).val < 2 ^ α := ZMod.val_lt _
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (h1.trans_lt h2)
  obtain ⟨c', hc'⟩ := hz'
  set j := α - s - 1
  have hαeq : α = s + 1 + j := by omega
  have hNsj : N = 2 ^ s * (2 * 2 ^ j) := by
    dsimp only [N]
    rw [hαeq, pow_add, pow_add, pow_one]
    ring
  have hpow1 : 2 ^ (α - 1) = 2 ^ s * 2 ^ j := by
    rw [← pow_add]
    congr 1
    omega
  have hkey_mod (k : Fin (2 ^ (α - 1))) :
      ((2 * k.val + 1) * (x - y).val) % N =
        2 ^ s * (2 * ((k.val * z' + c') % 2 ^ j) + 1) := by
    rw [hz, hNsj,
      show (2 * k.val + 1) * (2 ^ s * z') = 2 ^ s * (2 * (k.val * z' + c') + 1) by
        rw [hc']; ring,
      Nat.mul_mod_mul_left, two_mul_add_one_mod _ _ (by positivity)]
  simp_rw [hkey_mod]
  let f : Fin (2 ^ (α - 1)) → ℕ := fun k => (k.val * z' + c') % 2 ^ j
  calc
    ∑ k : Fin (2 ^ (α - 1)), shiftCollCount α β (2 ^ s * (2 * f k + 1))
        = ∑ r ∈ Finset.range (2 ^ j),
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (α - 1)) => f k = r),
              shiftCollCount α β (2 ^ s * (2 * f k + 1)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := f)
            (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)))]
    _ = ∑ r ∈ Finset.range (2 ^ j),
          (Finset.univ.filter (fun k : Fin (2 ^ (α - 1)) => f k = r)).card *
            shiftCollCount α β (2 ^ s * (2 * r + 1)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2],
            Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ r ∈ Finset.range (2 ^ j),
          2 ^ s * shiftCollCount α β (2 ^ s * (2 * r + 1)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact Nat.mul_le_mul_right _ (card_filter_linear_mod_le hpow1.le ⟨c', hc'⟩)
    _ = 2 ^ s * ∑ r ∈ Finset.range (2 ^ j), shiftCollCount α β (2 ^ s * (2 * r + 1)) := by
          rw [← Finset.mul_sum]
    _ ≤ 2 ^ (α - 1) * 2 ^ (α - β) := mul_sum_shiftCollCount_le hβpos hβα hαeq

/-- Section 2.2 (`main.tex:193`): Modular Arithmetic Hashing `h_{b,c} : Z_{2^α} → Z_{2^β}` is
two-universal (i.e., `1 / 2^β`-universal) for all `α ≠ 0` and `β ≤ α` (in particular, all
`0 < β < α`). -/
theorem mh_isTwoUniversal {α β : ℕ} [NeZero α] (hβα : β ≤ α) :
    IsTwoUniversal (PMF.uniformOfFintype (MHKey α)) (mhEval α β) := by
  have hα : 0 < α := Nat.pos_of_ne_zero (NeZero.ne α)
  rcases Nat.eq_zero_or_pos β with rfl | hβpos
  · intro x y _
    simpa only [ZMod.card, pow_zero, Nat.cast_one, inv_one] using
      toOuterMeasure_le_one (PMF.uniformOfFintype (MHKey α))
        {i | mhEval α 0 i x = mhEval α 0 i y}
  · rcases hβα.eq_or_lt with hEq | hβlt
    · -- Bijection case `β = α`: distinct inputs never collide.
      subst hEq
      intro x y hxy
      have hempty : {key : MHKey β | mhEval β β key x = mhEval β β key y} = ∅ := by
        ext key
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hv : (key.b * x + key.c).val = (key.b * y + key.c).val := by
          have := congrArg ZMod.val h
          simpa only [mhEval_val le_rfl, Nat.sub_self, pow_zero, Nat.div_one] using this
        have hmul : key.b * (x - y) = 0 := by
          have := add_right_cancel (ZMod.val_injective (2 ^ β) hv)
          rw [mul_sub, sub_eq_zero]
          exact this
        have hcop : Nat.Coprime key.b.val (2 ^ β) :=
          Nat.Coprime.pow_right β key.gcd_b_two
        have hdvd : 2 ^ β ∣ key.b.val * (x - y).val := by
          have h0 : (key.b.val * (x - y).val) % 2 ^ β = 0 := by
            have := congrArg ZMod.val hmul
            simpa only [ZMod.val_mul, ZMod.val_zero] using this
          exact Nat.dvd_of_mod_eq_zero h0
        have hdvd2 : 2 ^ β ∣ (x - y).val := hcop.symm.dvd_of_dvd_mul_left hdvd
        have hval0 : (x - y).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (ZMod.val_lt _)
        exact hxy (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hval0))
      rw [hempty]
      simp
    · -- Main case `0 < β < α`.
      have h := IsUniversalHash.of_card_le (ι := MHKey α) (hash := mhEval α β)
        (c := 2 ^ (α - 1) * 2 ^ (α - β))
        (fun x y hxy => card_filter_mhEval_eq_le hβpos hβlt hxy)
      convert h using 1
      rw [ZMod.card, card_mhKey hα, ← one_div]
      push_cast
      have hne1 : (2 : ℝ≥0∞) ^ β ≠ 0 := by positivity
      have hnt1 : (2 : ℝ≥0∞) ^ β ≠ ⊤ := ENNReal.pow_ne_top (by simp)
      have hne2 : (2 : ℝ≥0∞) ^ (α - 1) * (2 : ℝ≥0∞) ^ α ≠ 0 := by positivity
      have hnt2 : (2 : ℝ≥0∞) ^ (α - 1) * (2 : ℝ≥0∞) ^ α ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.pow_ne_top (by simp))
      rw [ENNReal.div_eq_div_iff hne2 hnt2 hne1 hnt1]
      have hpow : (2 : ℝ≥0∞) ^ α = (2 : ℝ≥0∞) ^ β * (2 : ℝ≥0∞) ^ (α - β) := by
        rw [← pow_add, Nat.add_sub_cancel' hβlt.le]
      rw [hpow]
      ring

/-- Section 2.2 (`main.tex:193`): explicit `1 / 2^β` collision probability bound for MH. -/
theorem mh_isUniversalHash {α β : ℕ} [NeZero α] (hβα : β ≤ α) :
    IsUniversalHash (PMF.uniformOfFintype (MHKey α)) (mhEval α β)
      ((2 ^ β : ℕ) : ℝ≥0∞)⁻¹ := by
  simpa only [IsTwoUniversal, ZMod.card] using mh_isTwoUniversal hβα

end MH

/-! ### Section 3.1: Mersenne Reduction, Block Splitting, and Algorithm 1 -/

section MersenneAndMMHMH

/-- Section 3.1 (`main.tex:223`): the `γ`-th Mersenne number `M_γ = 2^γ - 1`. -/
@[expose] def mersenne (γ : ℕ) : ℕ :=
  2 ^ γ - 1

/-- Explicit formula `mersenne γ = 2 ^ γ - 1`. -/
theorem mersenne_eq (γ : ℕ) : mersenne γ = 2 ^ γ - 1 :=
  rfl

/-- `mersenne γ` is nonzero whenever `0 < γ`. -/
theorem mersenne_pos {γ : ℕ} (hγ : 0 < γ) : 0 < mersenne γ := by
  unfold mersenne
  have : 2 ^ 1 ≤ 2 ^ γ := Nat.pow_le_pow_right (by norm_num) hγ
  omega

/-- `NeZero (mersenne γ)` instance for `γ ≠ 0`. -/
instance instNeZeroMersenne (γ : ℕ) [NeZero γ] : NeZero (mersenne γ) :=
  ⟨(mersenne_pos (Nat.pos_of_ne_zero (NeZero.ne γ))).ne'⟩

/-- `NeZero (mersenne γ)` instance helper for `0 < γ`. -/
theorem mersenne_neZero {γ : ℕ} (hγ : 0 < γ) : NeZero (mersenne γ) :=
  ⟨(mersenne_pos hγ).ne'⟩

/-- Section 3.1 (`main.tex:224-226`, congruence repair): for every `γ` and `x : ℕ`,
`x ≡ ⌊x / 2^γ⌋ + (x mod 2^γ) [MOD M_γ]`. -/
theorem mersenne_modEq (γ x : ℕ) :
    x ≡ x / 2 ^ γ + x % 2 ^ γ [MOD mersenne γ] := by
  have h1 : 1 ≤ 2 ^ γ := Nat.one_le_pow γ 2 (by norm_num)
  have hdecomp : x = mersenne γ * (x / 2 ^ γ) + (x / 2 ^ γ + x % 2 ^ γ) := by
    have hdm := Nat.div_add_mod x (2 ^ γ)
    unfold mersenne
    have hmul : (2 ^ γ - 1) * (x / 2 ^ γ) + x / 2 ^ γ = 2 ^ γ * (x / 2 ^ γ) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
    omega
  rw [Nat.ModEq]
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod]

/-- Section 3.1 (`main.tex:224-226`, exact equality condition): when
`⌊x / 2^γ⌋ + (x mod 2^γ) < M_γ`, the simplified formula equals `x mod M_γ` exactly. -/
theorem mersenne_mod_eq_of_lt {γ x : ℕ}
    (hlt : x / 2 ^ γ + x % 2 ^ γ < mersenne γ) :
    x % mersenne γ = x / 2 ^ γ + x % 2 ^ γ := by
  rw [mersenne_modEq γ x, Nat.mod_eq_of_lt hlt]

/-- Section 3.1 (`main.tex:224-226`, single-subtraction reduction): for any product `x < 2^γ * M_γ`
(in particular `x = a_i * x_i` with `a_i, x_i < M_γ`), the sum `s = ⌊x / 2^γ⌋ + (x mod 2^γ)`
lies in `[0, 2 * M_γ)`, so `x mod M_γ` is either `s` or `s - M_γ`. -/
theorem mersenne_mod_eq_ite {γ x : ℕ} (hx : x < 2 ^ γ * mersenne γ) :
    x % mersenne γ =
      if x / 2 ^ γ + x % 2 ^ γ < mersenne γ then x / 2 ^ γ + x % 2 ^ γ
      else x / 2 ^ γ + x % 2 ^ γ - mersenne γ := by
  have hq : x / 2 ^ γ < mersenne γ := Nat.div_lt_of_lt_mul hx
  have hr : x % 2 ^ γ < 2 ^ γ := Nat.mod_lt x (by positivity)
  have h2pow : 2 ^ γ = mersenne γ + 1 := by
    unfold mersenne
    have : 1 ≤ 2 ^ γ := Nat.one_le_pow γ 2 (by norm_num)
    omega
  rw [mersenne_modEq γ x]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hge : mersenne γ ≤ x / 2 ^ γ + x % 2 ^ γ := not_lt.mp hlt
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

/-- Counterexample to the unqualified equality `x mod M_γ = ⌊x / 2^γ⌋ + (x mod 2^γ)` stated in
Section 3.1 (`main.tex:224-226`): for the Mersenne prime `M_2 = 3` (`γ = 2`) and `x = 3`,
`3 mod 3 = 0 ≠ 3 = ⌊3 / 4⌋ + (3 mod 4)`. -/
theorem mersenne_literal_eq_counterexample :
    Nat.Prime (mersenne 2) ∧ 3 % mersenne 2 ≠ 3 / 2 ^ 2 + 3 % 2 ^ 2 := by
  decide

/-- Natural-number base-`B` reassembly of `k` digits. -/
private def joinNat (k B : ℕ) (xs : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, xs i * B ^ i.val

private theorem joinNat_lt {k B : ℕ} {xs : Fin k → ℕ} (hxs : ∀ i, xs i < B) :
    joinNat k B xs < B ^ k := by
  induction k with
  | zero => simp [joinNat]
  | succ k ih =>
    unfold joinNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc]
    have htail : ∑ i : Fin k, xs i.succ * B * B ^ i.val =
        B * joinNat k B (fun i => xs i.succ) := by
      unfold joinNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [htail]
    have hih : joinNat k B (fun i => xs i.succ) < B ^ k := ih (fun i => hxs i.succ)
    have h0 : xs 0 < B := hxs 0
    have hpow : B ^ (k + 1) = B * B ^ k := pow_succ' B k
    have hle : B * (joinNat k B (fun i => xs i.succ) + 1) ≤ B * B ^ k :=
      Nat.mul_le_mul_left B hih
    have hmul : B * (joinNat k B (fun i => xs i.succ) + 1) =
        B * joinNat k B (fun i => xs i.succ) + B := Nat.mul_add_one _ _
    omega

private theorem joinNat_div_mod {k B : ℕ} (hB : 0 < B) {xs : Fin k → ℕ}
    (hxs : ∀ i, xs i < B) (i : Fin k) :
    (joinNat k B xs / B ^ i.val) % B = xs i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have hsplit : joinNat (k + 1) B xs = xs 0 + B * joinNat k B (fun j => xs j.succ) := by
      unfold joinNat
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hsplit]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hxs 0)]
    · rw [hsplit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hxs 0), zero_add]
      exact ih (fun j => hxs j.succ) j

private theorem joinNat_splitNat {k B : ℕ} (n : ℕ) :
    joinNat k B (fun i => (n / B ^ i.val) % B) = n % B ^ k := by
  induction k generalizing n with
  | zero => simp [joinNat, Nat.mod_one]
  | succ k ih =>
    have hsplit :
        joinNat (k + 1) B (fun i => (n / B ^ i.val) % B) =
          n % B + B * joinNat k B (fun j => ((n / B) / B ^ j.val) % B) := by
      unfold joinNat
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ',
        ← Nat.div_div_eq_div_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, ih (n / B), pow_succ']
    have hdm := Nat.div_add_mod (n % (B * B ^ k)) B
    have hmod : (n % (B * B ^ k)) % B = n % B := Nat.mod_mod_of_dvd n (dvd_mul_right B (B ^ k))
    have hdiv : (n % (B * B ^ k)) / B = n / B % B ^ k := Nat.mod_mul_right_div_self n B (B ^ k)
    rw [hmod, hdiv] at hdm
    omega

/-- Algorithm 1, Line 1 (`main.tex:240`): split an input `x ∈ Z_{2^(k*γ)}` into `k` blocks in
`Z_{2^γ}` in base `2^γ`. -/
def splitBlocks (k γ : ℕ) (x : ZMod (2 ^ (k * γ))) : Fin k → ZMod (2 ^ γ) :=
  fun i => ((x.val / (2 ^ γ) ^ i.val : ℕ) : ZMod (2 ^ γ))

/-- Inverse of `splitBlocks`: reassemble `k` blocks in `Z_{2^γ}` into `Z_{2^(k*γ)}`. -/
def joinBlocks (k γ : ℕ) (xs : Fin k → ZMod (2 ^ γ)) : ZMod (2 ^ (k * γ)) :=
  ((∑ i : Fin k, (xs i).val * (2 ^ γ) ^ i.val : ℕ) : ZMod (2 ^ (k * γ)))

/-- Base-`2^γ` block decomposition is an equivalence `Z_{2^(k*γ)} ≃ (Fin k → Z_{2^γ})`. -/
def splitBlocksEquiv (k γ : ℕ) : ZMod (2 ^ (k * γ)) ≃ (Fin k → ZMod (2 ^ γ)) where
  toFun := splitBlocks k γ
  invFun := joinBlocks k γ
  left_inv x := by
    apply ZMod.val_injective
    have hpow : (2 ^ γ) ^ k = 2 ^ (k * γ) := by rw [← pow_mul, mul_comm]
    have hval_split (i : Fin k) :
        (splitBlocks k γ x i).val = (x.val / (2 ^ γ) ^ i.val) % 2 ^ γ := by
      simp [splitBlocks, ZMod.val_natCast]
    have hsum :
        (∑ i : Fin k, (splitBlocks k γ x i).val * (2 ^ γ) ^ i.val) = x.val := by
      simp_rw [hval_split]
      change joinNat k (2 ^ γ) (fun i => (x.val / (2 ^ γ) ^ i.val) % 2 ^ γ) = x.val
      rw [joinNat_splitNat, hpow, Nat.mod_eq_of_lt (ZMod.val_lt x)]
    simp only [joinBlocks, hsum, ZMod.val_natCast_of_lt (ZMod.val_lt x)]
  right_inv xs := by
    funext i
    apply ZMod.val_injective
    have hpow : (2 ^ γ) ^ k = 2 ^ (k * γ) := by rw [← pow_mul, mul_comm]
    have hlt : joinNat k (2 ^ γ) (fun j => (xs j).val) < 2 ^ (k * γ) := by
      rw [← hpow]
      exact joinNat_lt (fun j => ZMod.val_lt (xs j))
    have hval : (joinBlocks k γ xs).val = joinNat k (2 ^ γ) (fun j => (xs j).val) :=
      ZMod.val_natCast_of_lt hlt
    simp only [splitBlocks, ZMod.val_natCast, hval]
    exact joinNat_div_mod (by positivity) (fun j => ZMod.val_lt (xs j)) i

/-- Algorithm 1, Line 3 (`main.tex:242`): validity predicate requiring no block `x_i` to equal
`2^γ - 1 = M_γ` (blocks equal to `2^γ - 1` are cast away and reloaded). -/
def IsValidMMHInput (k γ : ℕ) (x : ZMod (2 ^ (k * γ))) : Prop :=
  ∀ i : Fin k, (splitBlocks k γ x i).val ≠ mersenne γ

/-- Computable decidability of the Algorithm 1 block validity predicate. -/
instance instDecidableIsValidMMHInput (k γ : ℕ) (x : ZMod (2 ^ (k * γ))) :
    Decidable (IsValidMMHInput k γ x) :=
  inferInstanceAs (Decidable (∀ i : Fin k, (splitBlocks k γ x i).val ≠ mersenne γ))

/-- The all-zero input `0 ∈ Z_{2^(k*γ)}` is valid for Algorithm 1 whenever `0 < γ`. -/
theorem isValidMMHInput_zero (k γ : ℕ) (hγ : 0 < γ) :
    IsValidMMHInput k γ 0 := by
  intro i
  have hval : (splitBlocks k γ 0 i).val = 0 := by
    simp [splitBlocks]
  rw [hval]
  exact (mersenne_pos hγ).ne

/-- Equivalence between valid Algorithm 1 inputs `{ x ∈ Z_{2^(k*γ)} | ∀ i, x_i ≠ 2^γ - 1 }` and
field vectors `Fin k → ZMod (M_γ)` (for `0 < γ`). -/
def validInputEquiv (k γ : ℕ) (hγ : 0 < γ) :
    {x : ZMod (2 ^ (k * γ)) // IsValidMMHInput k γ x} ≃ (Fin k → ZMod (mersenne γ)) where
  toFun x := fun i => ((splitBlocks k γ x.1 i).val : ZMod (mersenne γ))
  invFun v :=
    ⟨joinBlocks k γ (fun i => ((v i).val : ZMod (2 ^ γ))), by
      let : NeZero (mersenne γ) := mersenne_neZero hγ
      have h1 : 1 ≤ 2 ^ γ := Nat.one_le_pow γ 2 (by norm_num)
      intro i
      have hlt_m : (v i).val < mersenne γ := ZMod.val_lt (v i)
      have hlt_pow : (v i).val < 2 ^ γ := by
        have hm : mersenne γ = 2 ^ γ - 1 := rfl
        omega
      have hback : splitBlocks k γ (joinBlocks k γ (fun j => ((v j).val : ZMod (2 ^ γ)))) i =
          ((v i).val : ZMod (2 ^ γ)) :=
        congrFun ((splitBlocksEquiv k γ).right_inv _) i
      rw [hback, ZMod.val_natCast_of_lt hlt_pow]
      exact hlt_m.ne⟩
  left_inv x := by
    let : NeZero (mersenne γ) := mersenne_neZero hγ
    apply Subtype.ext
    have hblock :
        (fun i : Fin k => ((((splitBlocks k γ x.1 i).val : ZMod (mersenne γ)).val : ℕ) :
            ZMod (2 ^ γ))) = splitBlocks k γ x.1 := by
      funext i
      have hlt_pow : (splitBlocks k γ x.1 i).val < 2 ^ γ := ZMod.val_lt _
      have hne : (splitBlocks k γ x.1 i).val ≠ mersenne γ := x.2 i
      have hlt_m : (splitBlocks k γ x.1 i).val < mersenne γ := by
        have hm : mersenne γ = 2 ^ γ - 1 := rfl
        omega
      rw [ZMod.val_natCast_of_lt hlt_m, ZMod.natCast_zmod_val]
    change joinBlocks k γ _ = x.1
    rw [hblock]
    exact (splitBlocksEquiv k γ).left_inv x.1
  right_inv v := by
    let : NeZero (mersenne γ) := mersenne_neZero hγ
    have h1 : 1 ≤ 2 ^ γ := Nat.one_le_pow γ 2 (by norm_num)
    funext i
    have hlt_m : (v i).val < mersenne γ := ZMod.val_lt (v i)
    have hlt_pow : (v i).val < 2 ^ γ := by
      have hm : mersenne γ = 2 ^ γ - 1 := rfl
      omega
    have hback : splitBlocks k γ (joinBlocks k γ (fun j => ((v j).val : ZMod (2 ^ γ)))) i =
        ((v i).val : ZMod (2 ^ γ)) :=
      congrFun ((splitBlocksEquiv k γ).right_inv _) i
    change ((splitBlocks k γ (joinBlocks k γ (fun j => ((v j).val : ZMod (2 ^ γ)))) i).val :
        ZMod (mersenne γ)) = v i
    rw [hback, ZMod.val_natCast_of_lt hlt_pow, ZMod.natCast_zmod_val]

/-- Canonical lift of a prime-field digest `y ∈ ZMod p` into `ZMod (2^α)` via its canonical
representative `y.val`. -/
def embedZMod (p α : ℕ) (y : ZMod p) : ZMod (2 ^ α) :=
  (y.val : ZMod (2 ^ α))

/-- When `p ≤ 2^α` (for example `p = M_γ = 2^γ - 1 < 2^γ`), `embedZMod p α` is injective. -/
theorem embedZMod_injective {p α : ℕ} [NeZero p] (hp : p ≤ 2 ^ α) :
    Function.Injective (embedZMod p α) := by
  intro y₁ y₂ h
  have hv := congrArg ZMod.val h
  rw [embedZMod, embedZMod, ZMod.val_natCast_of_lt ((ZMod.val_lt y₁).trans_le hp),
    ZMod.val_natCast_of_lt ((ZMod.val_lt y₂).trans_le hp)] at hv
  exact ZMod.val_injective p hv

/-- The composite MMH-MH hash function (`main.tex:248-251`) on `Z_p^k → Z_{2^β}`:
first apply `g_a ∈ MMH`, embed `y ∈ Z_p` into `Z_{2^α}`, then apply `h_{b,c} ∈ MH`. -/
def mmhMHEval (p k α β : ℕ) (key : (Fin k → ZMod p) × MHKey α)
    (x : Fin k → ZMod p) : ZMod (2 ^ β) :=
  mhEval α β key.2 (embedZMod p α (mmhEval p k key.1 x))

/-- Algorithm 1 (`main.tex:232-255`, `\label{alg1}`): complete MMH-MH PA procedure on raw
`(k * γ)`-bit inputs with Mersenne modulus `p = M_γ = 2^γ - 1`. Returns `none` when any block
equals `2^γ - 1` (reload branch) and `some z` with `z = h_{b,c}(g_a(x)) ∈ Z_{2^β}` otherwise. -/
def mmhMHAlgorithm1 (k γ β : ℕ) (hγ : 0 < γ)
    (key : (Fin k → ZMod (mersenne γ)) × MHKey γ) (x : ZMod (2 ^ (k * γ))) :
    Option (ZMod (2 ^ β)) :=
  if hx : IsValidMMHInput k γ x then
    some (mmhMHEval (mersenne γ) k γ β key (validInputEquiv k γ hγ ⟨x, hx⟩))
  else
    none

/-- On valid inputs, Algorithm 1 agrees with `mmhMHEval` via `validInputEquiv`. -/
theorem mmhMHAlgorithm1_of_valid {k γ β : ℕ} (hγ : 0 < γ)
    (key : (Fin k → ZMod (mersenne γ)) × MHKey γ) {x : ZMod (2 ^ (k * γ))}
    (hx : IsValidMMHInput k γ x) :
    mmhMHAlgorithm1 k γ β hγ key x =
      some (mmhMHEval (mersenne γ) k γ β key (validInputEquiv k γ hγ ⟨x, hx⟩)) := by
  simp [mmhMHAlgorithm1, hx]

/-- On inputs containing a block equal to `2^γ - 1`, Algorithm 1 triggers the reload branch
(`none`). -/
theorem mmhMHAlgorithm1_of_not_valid {k γ β : ℕ} (hγ : 0 < γ)
    (key : (Fin k → ZMod (mersenne γ)) × MHKey γ) {x : ZMod (2 ^ (k * γ))}
    (hx : ¬ IsValidMMHInput k γ x) :
    mmhMHAlgorithm1 k γ β hγ key x = none := by
  simp [mmhMHAlgorithm1, hx]

/-- Section 3.1–3.2 (`main.tex:248-251, 291-302`): for any prime `p ≤ 2^α` and `β ≤ α` (`α ≠ 0`),
the composite MMH-MH hash family is `(1 / p + 1 / 2^β)`-universal. -/
theorem mmhMH_isUniversalHash {p k α β : ℕ} [Fact p.Prime] [NeZero α] (hβα : β ≤ α)
    (hp : p ≤ 2 ^ α) :
    IsUniversalHash (PMF.uniformOfFintype ((Fin k → ZMod p) × MHKey α))
      (mmhMHEval p k α β) ((p : ℝ≥0∞)⁻¹ + ((2 ^ β : ℕ) : ℝ≥0∞)⁻¹) := by
  have h1 := mmh_isUniversalHash p k
  have h2 : IsUniversalHash (PMF.uniformOfFintype (MHKey α))
      (fun key y => mhEval α β key (embedZMod p α y)) ((2 ^ β : ℕ) : ℝ≥0∞)⁻¹ :=
    (mh_isUniversalHash hβα).precompose (embedZMod_injective hp)
  exact lemma2_comp_uniform h1 h2

/-- Specialization of `mmhMH_isUniversalHash` to Mersenne prime parameters `p = M_γ = 2^γ - 1`
and `α = γ` as specified in Algorithm 1 (`main.tex:237-238`). -/
theorem mmhMH_mersenne_isUniversalHash {k γ β : ℕ} [NeZero γ] (hprime : (mersenne γ).Prime)
    (hβγ : β ≤ γ) :
    IsUniversalHash (PMF.uniformOfFintype ((Fin k → ZMod (mersenne γ)) × MHKey γ))
      (mmhMHEval (mersenne γ) k γ β)
      ((mersenne γ : ℝ≥0∞)⁻¹ + ((2 ^ β : ℕ) : ℝ≥0∞)⁻¹) := by
  let : Fact (mersenne γ).Prime := ⟨hprime⟩
  exact mmhMH_isUniversalHash hβγ (Nat.sub_le (2 ^ γ) 1)

end MersenneAndMMHMH

end Papers.arxiv_2105_13678

end
