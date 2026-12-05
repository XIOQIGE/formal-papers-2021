module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import CslibFrontier.Computability.Streaming.MultiPass
import Papers.arxiv_2102_08476.GapHamming53
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.3: `Ω(m / ε^2)` Space Lower Bound for `(1 + ε)`-Approximate `UC` and `MC`

This module completes Section 5.3 (`main.tex:565-570`) of McGregor, Tench, and Vu
(arXiv:2102.08476), proving that any `p`-pass randomized streaming algorithm achieving a
`(1 + ε)`-approximation to `Max Unique Coverage` or `Max Coverage` (already for `k = 2`) with
error at most `1 / 3` requires `Ω(m / (p * ε^2))` bits of space.

The proof reduces two-sided `OR_{m'}(GHD_d)` (`GapHamming53.lean`) to `k = 2` `Max Coverage` and
`Max Unique Coverage` via:
1. **Deterministic two-sided to one-sided padding**: padding each `d`-bit vector with
   `s = ⌊√d / 128⌋ + 1` fixed opposing bits and emitting both unflipped and negated copies turns
   `|signDot| ≤ √d / 128` into `2 * agree ≤ D` for all pairs, and `|signDot| ≥ √d / 64` into
   `2 * agree ≥ D + √d / 200` for at least one pair.
2. **Deterministic Walsh–Hadamard pairwise-independent set family**: assigning distinct nonzero
   vectors in `Fin L → ZMod 2` to each pair guarantees exact cardinalities for all single sets,
   cross-index pairs, and same-index pairs simultaneously for `MC` and `UC`.
3. **Multi-pass streaming simulation (`Cslib.Streaming.MultiPass.toProtocol`)** combined with
   `or_twoSidedGHD_pub_lower_bound`.

## Main results

* `Papers.arxiv_2102_08476.corollary_lower_bound_approx_uc`: Section 5.3 Corollary
  (`main.tex:568-570`), `Ω(m / (p * ε^2))` lower bound for `(1 + ε)`-approximate `UC` (set output).
* `Papers.arxiv_2102_08476.corollary_lower_bound_approx_uc_val`: value-estimation variant
  for `UC`.
* `Papers.arxiv_2102_08476.corollary_lower_bound_approx_mc`: Assadi's `Ω(m / (p * ε^2))` lower
  bound for `(1 + ε)`-approximate `MC` (`main.tex:566`, set output).
* `Papers.arxiv_2102_08476.corollary_lower_bound_approx_mc_val`: value-estimation variant
  for `MC`.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Streaming Cslib.Communication Cslib.Probability
open scoped ENNReal

/-! ### `ZMod 2` Inner Products and Walsh–Hadamard Fiber Cardinalities -/

section WalshHadamard

/-- Inner product modulo `2` on `Fin L → ZMod 2`. -/
private def dot2 {L : ℕ} (v b : Fin L → ZMod 2) : ZMod 2 :=
  ∑ l : Fin L, v l * b l

private theorem dot2_add_right {L : ℕ} (v b₁ b₂ : Fin L → ZMod 2) :
    dot2 v (b₁ + b₂) = dot2 v b₁ + dot2 v b₂ := by
  simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot2_smul_right {L : ℕ} (v : Fin L → ZMod 2) (c : ZMod 2) (b : Fin L → ZMod 2) :
    dot2 v (c • b) = c * dot2 v b := by
  simp only [dot2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private theorem zmod2_add_self (c : ZMod 2) : c + c = 0 := by
  fin_cases c <;> decide

private theorem zmod2_ne_iff_eq_add_one (a b : ZMod 2) : a ≠ b ↔ a = b + 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- Basis vector `e_l : Fin L → ZMod 2` with `1` at coordinate `l` and `0` elsewhere. -/
private def basis2 {L : ℕ} (l : Fin L) : Fin L → ZMod 2 :=
  fun i => if i = l then 1 else 0

private theorem dot2_basis2 {L : ℕ} (v : Fin L → ZMod 2) (l : Fin L) :
    dot2 v (basis2 l) = v l := by
  simp [dot2, basis2]

/-- Every nonzero linear functional `b ↦ dot2 v b` on `Fin L → ZMod 2` (`1 ≤ L`) has fibers of
exact size `2 ^ (L - 1)`. -/
private theorem card_filter_dot2_eq {L : ℕ} (hL : 1 ≤ L) {v : Fin L → ZMod 2} (hv : v ≠ 0)
    (c : ZMod 2) :
    (Finset.univ.filter fun b : Fin L → ZMod 2 => dot2 v b = c).card = 2 ^ (L - 1) := by
  have hex : ∃ l : Fin L, v l = 1 := by
    by_contra h
    push Not at h
    apply hv
    funext l
    rcases zmod2_eq_zero_or_one (v l) with h0 | h1
    · exact h0
    · exact absurd h1 (h l)
  obtain ⟨l₀, hl₀⟩ := hex
  let F (a : ZMod 2) : Finset (Fin L → ZMod 2) :=
    Finset.univ.filter fun b => dot2 v b = a
  have hbij : (F 0).card = (F 1).card := by
    refine Finset.card_bij (fun b _ => b + basis2 l₀) ?_ ?_ ?_
    · intro b hb
      simp only [F, mem_filter, mem_univ, true_and] at hb ⊢
      rw [dot2_add_right, dot2_basis2, hb, hl₀, zero_add]
    · intro b₁ _ b₂ _ h
      have h' := congrArg (· + basis2 l₀) h
      have hcancel (b : Fin L → ZMod 2) : b + basis2 l₀ + basis2 l₀ = b := by
        funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
      rwa [hcancel, hcancel] at h'
    · intro b hb
      refine ⟨b + basis2 l₀, ?_, ?_⟩
      · simp only [F, mem_filter, mem_univ, true_and] at hb ⊢
        rw [dot2_add_right, dot2_basis2, hb, hl₀]
        decide
      · funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
  have hpart : (F 0).card + (F 1).card = 2 ^ L := by
    have hunion : F 0 ∪ F 1 = Finset.univ := by
      ext b; simp only [F, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact zmod2_eq_zero_or_one (dot2 v b)
    have hdisj : Disjoint (F 0) (F 1) := by
      rw [Finset.disjoint_left]
      intro b h0 h1
      simp only [F, mem_filter, mem_univ, true_and] at h0 h1
      have : (0 : ZMod 2) = 1 := h0.symm.trans h1
      exact absurd this (by decide)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ, mul_comm]
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> change (F _).card = 2 ^ (L - 1) <;> omega

/-- Two distinct nonzero vectors `v₁, v₂ : Fin L → ZMod 2` admit dual vectors `e₁, e₂` with
`dot2 v₁ e₁ = 1`, `dot2 v₂ e₁ = 0`, `dot2 v₁ e₂ = 0`, `dot2 v₂ e₂ = 1`. -/
private theorem exists_dual_vectors {L : ℕ} {v₁ v₂ : Fin L → ZMod 2}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) :
    ∃ e₁ e₂ : Fin L → ZMod 2,
      dot2 v₁ e₁ = 1 ∧ dot2 v₂ e₁ = 0 ∧ dot2 v₁ e₂ = 0 ∧ dot2 v₂ e₂ = 1 := by
  have hdiff : ∃ l : Fin L, v₁ l ≠ v₂ l := by
    by_contra h; push Not at h; exact hne (funext h)
  have hne0 (v : Fin L → ZMod 2) (hv : v ≠ 0) : ∃ l : Fin L, v l = 1 := by
    by_contra h; push Not at h; apply hv; funext l
    rcases zmod2_eq_zero_or_one (v l) with h0 | h1
    · exact h0
    · exact absurd h1 (h l)
  by_cases h10 : ∃ l₁ : Fin L, v₁ l₁ = 1 ∧ v₂ l₁ = 0
  · obtain ⟨l₁, hl₁1, hl₁2⟩ := h10
    by_cases h01 : ∃ l₂ : Fin L, v₁ l₂ = 0 ∧ v₂ l₂ = 1
    · obtain ⟨l₂, hl₂1, hl₂2⟩ := h01
      exact ⟨basis2 l₁, basis2 l₂, by simp [dot2_basis2, hl₁1, hl₁2, hl₂1, hl₂2]⟩
    · obtain ⟨l₂, hl₂⟩ := hne0 v₂ hv₂
      have hl₂1 : v₁ l₂ = 1 := by
        rcases zmod2_eq_zero_or_one (v₁ l₂) with h0 | h1
        · exact absurd ⟨l₂, h0, hl₂⟩ h01
        · exact h1
      refine ⟨basis2 l₁, basis2 l₁ + basis2 l₂, ?_, ?_, ?_, ?_⟩
      · simp [dot2_basis2, hl₁1]
      · simp [dot2_basis2, hl₁2]
      · rw [dot2_add_right, dot2_basis2, dot2_basis2, hl₁1, hl₂1]; decide
      · rw [dot2_add_right, dot2_basis2, dot2_basis2, hl₁2, hl₂]; decide
  · obtain ⟨l₀, hl₀⟩ := hdiff
    have h01 : ∃ l₂ : Fin L, v₁ l₂ = 0 ∧ v₂ l₂ = 1 := by
      rcases zmod2_eq_zero_or_one (v₁ l₀) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (v₂ l₀) with h2 | h2
      · exact absurd (h1.trans h2.symm) hl₀
      · exact ⟨l₀, h1, h2⟩
      · exact absurd ⟨l₀, h1, h2⟩ h10
      · exact absurd (h1.trans h2.symm) hl₀
    obtain ⟨l₂, hl₂1, hl₂2⟩ := h01
    obtain ⟨l₁, hl₁1⟩ := hne0 v₁ hv₁
    have hl₁2 : v₂ l₁ = 1 := by
      rcases zmod2_eq_zero_or_one (v₂ l₁) with h0 | h1
      · exact absurd ⟨l₁, hl₁1, h0⟩ h10
      · exact h1
    refine ⟨basis2 l₁ + basis2 l₂, basis2 l₂, ?_, ?_, ?_, ?_⟩
    · rw [dot2_add_right, dot2_basis2, dot2_basis2, hl₁1, hl₂1]; decide
    · rw [dot2_add_right, dot2_basis2, dot2_basis2, hl₁2, hl₂2]; decide
    · simp [dot2_basis2, hl₂1]
    · simp [dot2_basis2, hl₂2]

/-- Pairwise independence of distinct nonzero Walsh functionals on `Fin L → ZMod 2` (`2 ≤ L`):
every joint fiber `{b | dot2 v₁ b = c₁ ∧ dot2 v₂ b = c₂}` has exact size `2 ^ (L - 2)`. -/
private theorem card_filter_dot2_pair_eq {L : ℕ} (hL : 2 ≤ L) {v₁ v₂ : Fin L → ZMod 2}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) (c₁ c₂ : ZMod 2) :
    (Finset.univ.filter fun b : Fin L → ZMod 2 => dot2 v₁ b = c₁ ∧ dot2 v₂ b = c₂).card =
      2 ^ (L - 2) := by
  obtain ⟨e₁, e₂, h11, h21, h12, h22⟩ := exists_dual_vectors hv₁ hv₂ hne
  let F (a₁ a₂ : ZMod 2) : Finset (Fin L → ZMod 2) :=
    Finset.univ.filter fun b => dot2 v₁ b = a₁ ∧ dot2 v₂ b = a₂
  have hshift (a₁ a₂ : ZMod 2) : (F 0 0).card = (F a₁ a₂).card := by
    let shift : Fin L → ZMod 2 := a₁ • e₁ + a₂ • e₂
    have hshift_self (b : Fin L → ZMod 2) : b + shift + shift = b := by
      funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
    have hdot1 (b : Fin L → ZMod 2) : dot2 v₁ (b + shift) = dot2 v₁ b + a₁ := by
      simp [shift, dot2_add_right, dot2_smul_right, h11, h12]
    have hdot2 (b : Fin L → ZMod 2) : dot2 v₂ (b + shift) = dot2 v₂ b + a₂ := by
      simp [shift, dot2_add_right, dot2_smul_right, h21, h22]
    refine Finset.card_bij (fun b _ => b + shift) ?_ ?_ ?_
    · intro b hb
      simp only [F, mem_filter, mem_univ, true_and] at hb ⊢
      rw [hdot1, hdot2, hb.1, hb.2, zero_add, zero_add]
      exact ⟨rfl, rfl⟩
    · intro b₁ _ b₂ _ h
      have h' := congrArg (· + shift) h
      rwa [hshift_self, hshift_self] at h'
    · intro b hb
      refine ⟨b + shift, ?_, hshift_self b⟩
      simp only [F, mem_filter, mem_univ, true_and] at hb ⊢
      rw [hdot1, hdot2, hb.1, hb.2, zmod2_add_self, zmod2_add_self]
      exact ⟨rfl, rfl⟩
  have hsum : ∑ p : ZMod 2 × ZMod 2, (F p.1 p.2).card = 2 ^ L := by
    have htot : (Finset.univ : Finset (Fin L → ZMod 2)).card = 2 ^ L := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← htot, ← Finset.card_biUnion]
    · congr 1
      ext b; simp [F]
    · intro p₁ _ p₂ _ hp
      rw [Function.onFun, Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [F, mem_filter, mem_univ, true_and] at hb₁ hb₂
      apply hp
      exact Prod.ext (hb₁.1.symm.trans hb₂.1) (hb₁.2.symm.trans hb₂.2)
  have hsum4 : ∑ p : ZMod 2 × ZMod 2, (F p.1 p.2).card = 4 * (F 0 0).card := by
    have hconst : ∀ p : ZMod 2 × ZMod 2, (F p.1 p.2).card = (F 0 0).card :=
      fun p => (hshift p.1 p.2).symm
    simp_rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      ZMod.card]
    norm_num
  have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := by
    calc 2 ^ L = 2 ^ (2 + (L - 2)) := by rw [show 2 + (L - 2) = L by omega]
      _ = 4 * 2 ^ (L - 2) := by rw [pow_add]; norm_num
  have h00 : (F 0 0).card = 2 ^ (L - 2) := by omega
  change (F c₁ c₂).card = 2 ^ (L - 2)
  rw [← hshift c₁ c₂, h00]

/-- Binary code of index `r = (i, flip) : Fin m' × Bool` in `{1, ..., 2 * m'}`. -/
private def pairCode {m' : ℕ} (r : Fin m' × Bool) : ℕ :=
  2 * r.1.val + (if r.2 then 1 else 0) + 1

private theorem pairCode_pos {m' : ℕ} (r : Fin m' × Bool) : 1 ≤ pairCode r := by
  unfold pairCode; omega

private theorem pairCode_le {m' : ℕ} (r : Fin m' × Bool) : pairCode r ≤ 2 * m' := by
  unfold pairCode
  have := r.1.isLt
  split_ifs <;> omega

private theorem pairCode_injective {m' : ℕ} : Function.Injective (pairCode (m' := m')) := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  simp only [pairCode] at h
  cases b₁ <;> cases b₂ <;> simp at h
  · exact Prod.ext (Fin.ext (by omega)) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) rfl

/-- Nonzero Walsh vector in `Fin L → ZMod 2` assigned to pair `r : Fin m' × Bool`. -/
private def walshVec {m' L : ℕ} (r : Fin m' × Bool) : Fin L → ZMod 2 :=
  fun l => if Nat.testBit (pairCode r) l.val then 1 else 0

private theorem walshVec_ne_zero {m' L : ℕ} (hL : 2 * m' + 1 ≤ 2 ^ L) (r : Fin m' × Bool) :
    walshVec (L := L) r ≠ 0 := by
  intro h
  have hzero : pairCode r = 0 := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.zero_testBit]
    by_cases hk : k < L
    · have hk0 := congrFun h ⟨k, hk⟩
      simp only [walshVec, Pi.zero_apply] at hk0
      by_cases htb : Nat.testBit (pairCode r) k = true
      · simp only [htb, ↓reduceIte] at hk0; exact absurd hk0 (by decide)
      · exact Bool.eq_false_iff.mpr htb
    · have hlt : pairCode r < 2 ^ k := by
        have h1 : pairCode r < 2 ^ L := lt_of_le_of_lt (pairCode_le r) (by omega)
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Nat.testBit_eq_false_of_lt hlt
  have := pairCode_pos r
  omega

private theorem walshVec_injective {m' L : ℕ} (hL : 2 * m' + 1 ≤ 2 ^ L) :
    Function.Injective (walshVec (m' := m') (L := L)) := by
  intro r₁ r₂ h
  apply pairCode_injective
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < L
  · have hk_eq := congrFun h ⟨k, hk⟩
    simp only [walshVec] at hk_eq
    cases hb₁ : Nat.testBit (pairCode r₁) k <;> cases hb₂ : Nat.testBit (pairCode r₂) k
    · rfl
    · simp [hb₁, hb₂] at hk_eq
    · simp [hb₁, hb₂] at hk_eq
    · rfl
  · have hlt₁ : pairCode r₁ < 2 ^ k := by
      have h1 : pairCode r₁ < 2 ^ L := lt_of_le_of_lt (pairCode_le r₁) (by omega)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hlt₂ : pairCode r₂ < 2 ^ k := by
      have h2 : pairCode r₂ < 2 ^ L := lt_of_le_of_lt (pairCode_le r₂) (by omega)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt hlt₁, Nat.testBit_eq_false_of_lt hlt₂]

end WalshHadamard

/-! ### Deterministic Two-Sided → One-Sided Padding and Coverage Reduction -/

section PaddingAndWalshReduction

/-- Padding length `s = ⌊√d / 128⌋ + 1` turning two-sided `|signDot| ≤ √d / 128` vs
`|signDot| ≥ √d / 64` into one-sided `2 * agree ≤ D` vs `2 * agree ≥ D + √d / 200`. -/
private noncomputable def padLen (d : ℕ) : ℕ :=
  Nat.floor ((1 / 128 : ℝ) * Real.sqrt d) + 1

private theorem padLen_gt {d : ℕ} : (1 / 128 : ℝ) * Real.sqrt d < (padLen d : ℝ) := by
  unfold padLen
  push_cast
  exact Nat.lt_floor_add_one _

private theorem padLen_le {d : ℕ} : (padLen d : ℝ) ≤ (1 / 128 : ℝ) * Real.sqrt d + 1 := by
  unfold padLen
  push_cast
  linarith [Nat.floor_le (by positivity : 0 ≤ (1 / 128 : ℝ) * Real.sqrt d)]

/-- Alice's padded `(d + s)`-bit vector: copies `u` on `< d` and appends `true` on `≥ d`. -/
private def padA {d s : ℕ} (u : Fin d → Bool) : Fin (d + s) → Bool :=
  fun t => if h : t.val < d then u ⟨t.val, h⟩ else true

/-- Bob's padded `(d + s)`-bit vector: copies `v` (or `!v` when `flip = true`) on `< d` and
appends `false` on `≥ d`. -/
private def padB {d s : ℕ} (flip : Bool) (v : Fin d → Bool) : Fin (d + s) → Bool :=
  fun t => if h : t.val < d then (if flip then !(v ⟨t.val, h⟩) else v ⟨t.val, h⟩) else false

/-- Number of coordinates where two Boolean vectors of length `D` agree. -/
private def agreeCount {D : ℕ} (u v : Fin D → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin D => u t = v t).card

private theorem signDot_eq_two_mul_agree_sub {d : ℕ} (u v : Fin d → Bool) :
    signDot u v = 2 * (agreeCount u v : ℤ) - (d : ℤ) :=
  signDot_eq_two_mul_card_sub u v

private theorem two_mul_agreeCount_pad {d s : ℕ} (flip : Bool) (u v : Fin d → Bool) :
    2 * (agreeCount (padA (s := s) u) (padB (s := s) flip v) : ℤ) =
      (d : ℤ) + (if flip then -signDot u v else signDot u v) := by
  have hcard : agreeCount (padA (s := s) u) (padB (s := s) flip v) =
      (Finset.univ.filter fun t : Fin d =>
        u t = (if flip then !(v t) else v t)).card := by
    unfold agreeCount
    refine Finset.card_bij (fun t ht => ⟨t.1, ?_⟩) ?_ ?_ ?_
    · by_contra hge
      have hmem := (mem_filter.mp ht).2
      simp only [padA, padB, hge, ↓reduceDIte] at hmem
      exact Bool.noConfusion hmem
    · intro t ht
      have hmem := (mem_filter.mp ht).2
      have hlt : t.val < d := by
        by_contra hge
        simp only [padA, padB, hge, ↓reduceDIte] at hmem
        exact Bool.noConfusion hmem
      simp only [mem_filter, mem_univ, true_and]
      simpa [padA, padB, hlt] using hmem
    · intro t₁ _ t₂ _ h
      exact Fin.ext (congrArg (Fin.val (n := d)) h)
    · intro t ht
      have hmem := (mem_filter.mp ht).2
      refine ⟨⟨t.1, by omega⟩, ?_, Fin.ext rfl⟩
      rw [mem_filter]
      exact ⟨mem_univ _, by simpa only [padA, padB, t.2, ↓reduceDIte] using hmem⟩
  rw [hcard]
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsd := signDot_eq_two_mul_agree_sub u v
    unfold agreeCount at hsd
    linarith
  · simp only [↓reduceIte]
    have hcomp : (Finset.univ.filter fun t : Fin d => u t = !(v t)).card +
        agreeCount u v = d := by
      unfold agreeCount
      have h1 : ∀ t : Fin d,
          (if u t = !(v t) then (1 : ℕ) else 0) + (if u t = v t then 1 else 0) = 1 := by
        intro t; cases u t <;> cases v t <;> decide
      have hsum := Finset.sum_congr rfl fun t (_ : t ∈ (Finset.univ : Finset (Fin d))) => h1 t
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Finset.sum_const,
        nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum
      simpa only [Nat.cast_id] using hsum
    have hsd := signDot_eq_two_mul_agree_sub u v
    omega

/-- Universe of the deterministic Walsh–Hadamard gadget: `Fin D × (Fin L → ZMod 2)`. -/
private abbrev WalshUniv (D L : ℕ) : Type :=
  Fin D × (Fin L → ZMod 2)

/-- A single Walsh–Hadamard set defined by nonzero functional `v` and Boolean bit vector `w`:
`{(t, b) | dot2 v b = (if w t then 1 else 0)}`. -/
private def walshSet {D L : ℕ} (v : Fin L → ZMod 2) (w : Fin D → Bool) :
    Finset (WalshUniv D L) :=
  Finset.univ.filter fun p => dot2 v p.2 = (if w p.1 then 1 else 0)

private theorem pairwiseDisjoint_map_prod_slice {ι β : Type*}
    (s : Finset ι) (f : ι → Finset β) :
    (s : Set ι).PairwiseDisjoint fun t =>
      (f t).map ⟨fun b => (t, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
  intro t₁ _ t₂ _ ht
  rw [Function.onFun, Finset.disjoint_left]
  intro ⟨t, b⟩ h₁ h₂
  simp only [mem_map] at h₁ h₂
  obtain ⟨_, _, h1⟩ := h₁
  obtain ⟨_, _, h2⟩ := h₂
  exact ht ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)

private theorem card_walshSet {D L : ℕ} (hL : 2 ≤ L) {v : Fin L → ZMod 2} (hv : v ≠ 0)
    (w : Fin D → Bool) :
    (walshSet v w).card = 2 * D * 2 ^ (L - 2) := by
  have hslice : walshSet v w =
      Finset.univ.biUnion fun t : Fin D =>
        (Finset.univ.filter fun b : Fin L → ZMod 2 =>
          dot2 v b = (if w t then 1 else 0)).map
            ⟨fun b => (t, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨t, b⟩
    simp only [walshSet, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
    exact ⟨fun h => ⟨t, b, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩
  rw [hslice, Finset.card_biUnion (pairwiseDisjoint_map_prod_slice _ _)]
  simp_rw [Finset.card_map, card_filter_dot2_eq (by omega : 1 ≤ L) hv]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hpow : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]; ring

private theorem card_walshSet_inter_ne {D L : ℕ} (hL : 2 ≤ L) {v₁ v₂ : Fin L → ZMod 2}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) (w₁ w₂ : Fin D → Bool) :
    (walshSet v₁ w₁ ∩ walshSet v₂ w₂).card = D * 2 ^ (L - 2) := by
  have hslice : walshSet v₁ w₁ ∩ walshSet v₂ w₂ =
      Finset.univ.biUnion fun t : Fin D =>
        (Finset.univ.filter fun b : Fin L → ZMod 2 =>
          dot2 v₁ b = (if w₁ t then 1 else 0) ∧ dot2 v₂ b = (if w₂ t then 1 else 0)).map
            ⟨fun b => (t, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨t, b⟩
    simp only [mem_inter, walshSet, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
    exact ⟨fun h => ⟨t, b, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩
  rw [hslice, Finset.card_biUnion (pairwiseDisjoint_map_prod_slice _ _)]
  simp_rw [Finset.card_map, card_filter_dot2_pair_eq hL hv₁ hv₂ hne]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- For same Walsh vector `v` and flipped Bob vector `fun t => !(w₂ t)`, the intersection
`walshSet v w₁ ∩ walshSet v (fun t => !(w₂ t))` has size `(D - agreeCount w₁ w₂) * 2 ^ (L - 1)`. -/
private theorem card_walshSet_inter_same {D L : ℕ} (hL : 2 ≤ L) {v : Fin L → ZMod 2}
    (hv : v ≠ 0) (w₁ w₂ : Fin D → Bool) :
    (walshSet v w₁ ∩ walshSet v (fun t => !(w₂ t))).card =
      2 * (D - agreeCount w₁ w₂) * 2 ^ (L - 2) := by
  have hslice : walshSet v w₁ ∩ walshSet v (fun t => !(w₂ t)) =
      (Finset.univ.filter fun t : Fin D => w₁ t ≠ w₂ t).biUnion fun t =>
        (Finset.univ.filter fun b : Fin L → ZMod 2 =>
          dot2 v b = (if w₁ t then 1 else 0)).map
            ⟨fun b => (t, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨t, b⟩
    simp only [mem_inter, walshSet, mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨t, ?_, b, h1, rfl⟩
      intro heq
      rw [heq] at h1
      cases hwt : w₂ t <;> simp only [hwt] at h1 h2
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact absurd (h1.symm.trans h2) (by decide)
    · rintro ⟨t', hne, b', hb', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨hb', ?_⟩
      have hbw : (!(w₂ t')) = w₁ t' := by
        cases h1 : w₁ t' <;> cases h2 : w₂ t' <;> simp_all
      simpa only [hbw] using hb'
  rw [hslice, Finset.card_biUnion (pairwiseDisjoint_map_prod_slice _ _)]
  simp_rw [Finset.card_map, card_filter_dot2_eq (by omega : 1 ≤ L) hv]
  rw [Finset.sum_const, smul_eq_mul]
  have hne_card : (Finset.univ.filter fun t : Fin D => w₁ t ≠ w₂ t).card =
      D - agreeCount w₁ w₂ := by
    unfold agreeCount
    have h1 : ∀ t : Fin D,
        (if w₁ t ≠ w₂ t then (1 : ℕ) else 0) + (if w₁ t = w₂ t then 1 else 0) = 1 := by
      intro t; by_cases h : w₁ t = w₂ t <;> simp [h]
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ (Finset.univ : Finset (Fin D))) => h1 t
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum
    have hadd : (Finset.univ.filter fun t : Fin D => w₁ t ≠ w₂ t).card +
        (Finset.univ.filter fun t : Fin D => w₁ t = w₂ t).card = D := by
      simpa only [Nat.cast_id] using hsum
    omega
  have hpow : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega, pow_succ, mul_comm]
  rw [hne_card, hpow]; ring

private theorem card_covered_pair {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) :
    (covered ({S₁, S₂} : Finset (Finset α))).card = S₁.card + S₂.card - (S₁ ∩ S₂).card := by
  have hcov : covered ({S₁, S₂} : Finset (Finset α)) = S₁ ∪ S₂ := by
    ext x; simp [mem_covered]
  rw [hcov]
  have hu := Finset.card_union_add_card_inter S₁ S₂
  omega

private theorem card_uniquelyCovered_pair {α : Type*} [DecidableEq α]
    {S₁ S₂ : Finset α} (hne : S₁ ≠ S₂) :
    (uniquelyCovered ({S₁, S₂} : Finset (Finset α))).card =
      S₁.card + S₂.card - 2 * (S₁ ∩ S₂).card := by
  have huc : uniquelyCovered ({S₁, S₂} : Finset (Finset α)) = (S₁ \ S₂) ∪ (S₂ \ S₁) := by
    ext x
    rw [mem_uniquelyCovered_iff_existsUnique]
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨S, ⟨rfl | rfl, hxS⟩, huniq⟩
      · left; exact ⟨hxS, fun hx2 => hne (huniq S₂ ⟨Or.inr rfl, hx2⟩).symm⟩
      · right; exact ⟨hxS, fun hx1 => hne (huniq S₁ ⟨Or.inl rfl, hx1⟩)⟩
    · rintro (⟨hx1, hx2⟩ | ⟨hx2, hx1⟩)
      · refine ⟨S₁, ⟨Or.inl rfl, hx1⟩, ?_⟩
        rintro S ⟨rfl | rfl, hxS⟩
        · rfl
        · exact absurd hxS hx2
      · refine ⟨S₂, ⟨Or.inr rfl, hx2⟩, ?_⟩
        rintro S ⟨rfl | rfl, hxS⟩
        · exact absurd hxS hx1
        · rfl
  rw [huc, Finset.card_union_of_disjoint]
  · have h1 := Finset.card_sdiff_add_card_inter S₁ S₂
    have h2 := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm] at h2
    omega
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1

/-- Transporting `maxCoverage` across a bijection `e : α ≃ β` preserves its exact value. -/
private theorem maxCoverage_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (k : ℕ) (S : Finset (Finset α)) :
    maxCoverage k (S.image (Finset.map e.toEmbedding)) = maxCoverage k S := by
  let f : Finset α ↪ Finset β := ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩
  have hcov_map (C : Finset (Finset α)) :
      (covered (C.image f)).card = (covered C).card := by
    have heq : covered (C.image f) = (covered C).map e.toEmbedding := by
      ext y
      simp only [mem_covered, mem_image, mem_map, f, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨T, ⟨A, hAC, rfl⟩, hy⟩
        obtain ⟨x, hxA, rfl⟩ := mem_map.mp hy
        exact ⟨x, ⟨A, hAC, hxA⟩, rfl⟩
      · rintro ⟨x, ⟨A, hAC, hxA⟩, rfl⟩
        exact ⟨A.map e.toEmbedding, ⟨A, hAC, rfl⟩, mem_map.mpr ⟨x, hxA, rfl⟩⟩
    rw [heq, Finset.card_map]
  apply le_antisymm
  · obtain ⟨C', hC'sub, hC'card, hC'eq⟩ :=
      exists_opt_maxCoverage k (S.image (Finset.map e.toEmbedding))
    let C : Finset (Finset α) := C'.image (Finset.map e.symm.toEmbedding)
    have hCsub : C ⊆ S := by
      intro A hA
      obtain ⟨T, hTC', rfl⟩ := mem_image.mp hA
      obtain ⟨A₀, hA₀S, rfl⟩ := mem_image.mp (hC'sub hTC')
      have hinv : (A₀.map e.toEmbedding).map e.symm.toEmbedding = A₀ := by
        ext x; simp
      rwa [hinv]
    have hCcard : C.card ≤ k := Finset.card_image_le.trans hC'card
    have hCimg : C.image f = C' := by
      ext T
      simp only [C, f, mem_image, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨A, ⟨T', hT'C', rfl⟩, rfl⟩
        have hinv : (T'.map e.symm.toEmbedding).map e.toEmbedding = T' := by
          ext y; simp
        rwa [hinv]
      · intro hT
        refine ⟨T.map e.symm.toEmbedding, ⟨T, hT, rfl⟩, ?_⟩
        ext y; simp
    rw [← hC'eq, ← hCimg, hcov_map C]
    exact card_covered_le_maxCoverage hCsub hCcard
  · obtain ⟨C, hCsub, hCcard, hCeq⟩ := exists_opt_maxCoverage k S
    rw [← hCeq, ← hcov_map C]
    refine card_covered_le_maxCoverage ?_ (Finset.card_image_le.trans hCcard)
    intro T hT
    obtain ⟨A, hAC, rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A, hCsub hAC, rfl⟩

/-- Transporting `maxUniqueCoverage` across a bijection `e : α ≃ β` preserves its exact value. -/
private theorem maxUniqueCoverage_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (k : ℕ) (S : Finset (Finset α)) :
    maxUniqueCoverage k (S.image (Finset.map e.toEmbedding)) = maxUniqueCoverage k S := by
  let f : Finset α ↪ Finset β := ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩
  have huc_map (C : Finset (Finset α)) :
      (uniquelyCovered (C.image f)).card = (uniquelyCovered C).card := by
    have heq : uniquelyCovered (C.image f) = (uniquelyCovered C).map e.toEmbedding := by
      ext y
      rw [mem_uniquelyCovered_iff_existsUnique, mem_map]
      constructor
      · rintro ⟨T, ⟨hT, hyT⟩, huniq⟩
        obtain ⟨A, hAC, rfl⟩ := mem_image.mp hT
        obtain ⟨x, hxA, rfl⟩ := mem_map.mp hyT
        refine ⟨x, ?_, rfl⟩
        rw [mem_uniquelyCovered_iff_existsUnique]
        refine ⟨A, ⟨hAC, hxA⟩, fun A' ⟨hA'C, hxA'⟩ => ?_⟩
        have heqT := huniq (f A') ⟨mem_image.mpr ⟨A', hA'C, rfl⟩, mem_map.mpr ⟨x, hxA', rfl⟩⟩
        exact f.injective heqT
      · rintro ⟨x, hx, rfl⟩
        rw [mem_uniquelyCovered_iff_existsUnique] at hx
        obtain ⟨A, ⟨hAC, hxA⟩, huniq⟩ := hx
        refine ⟨f A, ⟨mem_image.mpr ⟨A, hAC, rfl⟩, mem_map.mpr ⟨x, hxA, rfl⟩⟩, ?_⟩
        rintro T ⟨hT, hyT⟩
        obtain ⟨A', hA'C, rfl⟩ := mem_image.mp hT
        have hxA' : x ∈ A' := by simpa [f] using hyT
        exact congrArg f (huniq A' ⟨hA'C, hxA'⟩)
    rw [heq, Finset.card_map]
  apply le_antisymm
  · obtain ⟨C', hC'sub, hC'card, hC'eq⟩ :=
      exists_opt_maxUniqueCoverage k (S.image (Finset.map e.toEmbedding))
    let C : Finset (Finset α) := C'.image (Finset.map e.symm.toEmbedding)
    have hCsub : C ⊆ S := by
      intro A hA
      obtain ⟨T, hTC', rfl⟩ := mem_image.mp hA
      obtain ⟨A₀, hA₀S, rfl⟩ := mem_image.mp (hC'sub hTC')
      have hinv : (A₀.map e.toEmbedding).map e.symm.toEmbedding = A₀ := by
        ext x; simp
      rwa [hinv]
    have hCcard : C.card ≤ k := Finset.card_image_le.trans hC'card
    have hCimg : C.image f = C' := by
      ext T
      simp only [C, f, mem_image, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨A, ⟨T', hT'C', rfl⟩, rfl⟩
        have hinv : (T'.map e.symm.toEmbedding).map e.toEmbedding = T' := by
          ext y; simp
        rwa [hinv]
      · intro hT
        refine ⟨T.map e.symm.toEmbedding, ⟨T, hT, rfl⟩, ?_⟩
        ext y; simp
    rw [← hC'eq, ← hCimg, huc_map C]
    exact card_uniquelyCovered_le_maxUniqueCoverage hCsub hCcard
  · obtain ⟨C, hCsub, hCcard, hCeq⟩ := exists_opt_maxUniqueCoverage k S
    rw [← hCeq, ← huc_map C]
    refine card_uniquelyCovered_le_maxUniqueCoverage ?_ (Finset.card_image_le.trans hCcard)
    intro T hT
    obtain ⟨A, hAC, rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A, hCsub hAC, rfl⟩

/-- Alice's stream of `2 * m'` sets in `WalshUniv (d + padLen d) L`. -/
private noncomputable def aliceWalshStream {m' d L : ℕ} (x : Fin m' → Fin d → Bool) :
    List (Finset (WalshUniv (d + padLen d) L)) :=
  (Finset.univ : Finset (Fin m' × Bool)).toList.map fun r =>
    walshSet (walshVec (L := L) r) (padA (s := padLen d) (x r.1))

/-- Bob's stream of `2 * m'` sets in `WalshUniv (d + padLen d) L`. -/
private noncomputable def bobWalshStream {m' d L : ℕ} (y : Fin m' → Fin d → Bool) :
    List (Finset (WalshUniv (d + padLen d) L)) :=
  (Finset.univ : Finset (Fin m' × Bool)).toList.map fun r =>
    walshSet (walshVec (L := L) r) (fun t => !(padB (s := padLen d) r.2 (y r.1) t))

private theorem length_walshStream {m' d L : ℕ}
    (x y : Fin m' → Fin d → Bool) :
    (aliceWalshStream (L := L) x ++ bobWalshStream (L := L) y).length = 4 * m' := by
  simp only [List.length_append, aliceWalshStream, bobWalshStream, List.length_map,
    Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- Exact NO-instance upper bounds: on `TwoSidedGHD_NO x y`, simultaneously
`maxCoverage 2 ≤ 3 * D * 2 ^ (L - 2)` and `maxUniqueCoverage 2 ≤ 2 * D * 2 ^ (L - 2)`. -/
private theorem walshStream_no_bounds {m' d L : ℕ} (hL2 : 2 ≤ L) (hLpow : 2 * m' + 1 ≤ 2 ^ L)
    (x y : Fin m' → Fin d → Bool) (hno : TwoSidedGHD_NO x y) :
    let D := d + padLen d
    let S := (aliceWalshStream (L := L) x ++ bobWalshStream (L := L) y).toFinset
    maxCoverage 2 S ≤ 3 * D * 2 ^ (L - 2) ∧ maxUniqueCoverage 2 S ≤ 2 * D * 2 ^ (L - 2) := by
  intro D S
  have hmem_form {T : Finset (WalshUniv D L)} (hT : T ∈ S) :
      ∃ r : Fin m' × Bool,
        T = walshSet (walshVec (L := L) r) (padA (s := padLen d) (x r.1)) ∨
        T = walshSet (walshVec (L := L) r) (fun t => !(padB (s := padLen d) r.2 (y r.1) t)) := by
    simp only [S, List.mem_toFinset, List.mem_append, aliceWalshStream, bobWalshStream,
      List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hT
    rcases hT with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r, Or.inl rfl⟩
    · exact ⟨r, Or.inr rfl⟩
  have hcard_one {T : Finset (WalshUniv D L)} (hT : T ∈ S) :
      T.card = 2 * D * 2 ^ (L - 2) := by
    obtain ⟨r, rfl | rfl⟩ := hmem_form hT <;>
      exact card_walshSet hL2 (walshVec_ne_zero hLpow r) _
  have hagree_le (r : Fin m' × Bool) :
      2 * agreeCount (padA (s := padLen d) (x r.1)) (padB (s := padLen d) r.2 (y r.1)) ≤ D := by
    have hband : |(signDot (x r.1) (y r.1) : ℝ)| ≤ (1 / 128 : ℝ) * Real.sqrt d :=
      mem_bandSet.mp (hno r.1)
    have hpad := two_mul_agreeCount_pad (s := padLen d) r.2 (x r.1) (y r.1)
    have hreal : (2 * agreeCount (padA (s := padLen d) (x r.1))
        (padB (s := padLen d) r.2 (y r.1)) : ℝ) ≤ (D : ℝ) := by
      have h1 : (2 * (agreeCount (padA (s := padLen d) (x r.1))
          (padB (s := padLen d) r.2 (y r.1)) : ℤ) : ℝ) =
          (d : ℝ) + (if r.2 then -(signDot (x r.1) (y r.1) : ℝ)
            else (signDot (x r.1) (y r.1) : ℝ)) := by
        have hcast := congrArg (Int.cast (R := ℝ)) hpad
        cases hr2 : r.2 <;> rw [hr2] at hcast <;> simpa using hcast
      have h2 : (if r.2 then -(signDot (x r.1) (y r.1) : ℝ) else (signDot (x r.1) (y r.1) : ℝ)) ≤
          |(signDot (x r.1) (y r.1) : ℝ)| := by
        cases r.2 <;> simp [neg_le_abs, le_abs_self]
      have h3 : (D : ℝ) = (d : ℝ) + (padLen d : ℝ) := by simp [D]
      have h4 := padLen_gt (d := d)
      push_cast at h1 ⊢
      linarith
    exact_mod_cast hreal
  have hpair_bounds {T₁ T₂ : Finset (WalshUniv D L)} (h₁ : T₁ ∈ S) (h₂ : T₂ ∈ S)
      (hne : T₁ ≠ T₂) :
      (covered ({T₁, T₂} : Finset (Finset (WalshUniv D L)))).card ≤ 3 * D * 2 ^ (L - 2) ∧
      (uniquelyCovered ({T₁, T₂} : Finset (Finset (WalshUniv D L)))).card ≤
        2 * D * 2 ^ (L - 2) := by
    rw [card_covered_pair, card_uniquelyCovered_pair hne, hcard_one h₁, hcard_one h₂]
    obtain ⟨r₁, hr₁⟩ := hmem_form h₁
    obtain ⟨r₂, hr₂⟩ := hmem_form h₂
    by_cases hrr : r₁ = r₂
    · subst hrr
      have hinter : (T₁ ∩ T₂).card =
          2 * (D - agreeCount (padA (s := padLen d) (x r₁.1))
            (padB (s := padLen d) r₁.2 (y r₁.1))) * 2 ^ (L - 2) := by
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
        · exact absurd rfl hne
        · exact card_walshSet_inter_same hL2 (walshVec_ne_zero hLpow r₁) _ _
        · rw [Finset.inter_comm]
          exact card_walshSet_inter_same hL2 (walshVec_ne_zero hLpow r₁) _ _
        · exact absurd rfl hne
      rw [hinter]
      have hag := hagree_le r₁
      set a := agreeCount (padA (s := padLen d) (x r₁.1)) (padB (s := padLen d) r₁.2 (y r₁.1))
      set B4 := 2 ^ (L - 2)
      have haD : a ≤ D := by omega
      have hsub1 : 2 * D * B4 + 2 * D * B4 - 2 * (D - a) * B4 = (2 * D + 2 * a) * B4 := by
        have : 2 * (D - a) * B4 + (2 * D + 2 * a) * B4 = 2 * D * B4 + 2 * D * B4 := by
          zify [haD]; ring
        omega
      have hsub2 : 2 * D * B4 + 2 * D * B4 - 2 * (2 * (D - a) * B4) = 4 * a * B4 := by
        have : 2 * (2 * (D - a) * B4) + 4 * a * B4 = 2 * D * B4 + 2 * D * B4 := by
          zify [haD]; ring
        omega
      rw [hsub1, hsub2]
      exact ⟨Nat.mul_le_mul_right B4 (by omega), Nat.mul_le_mul_right B4 (by omega)⟩
    · have hvne : walshVec (L := L) r₁ ≠ walshVec (L := L) r₂ :=
        fun h => hrr (walshVec_injective hLpow h)
      have hinter : (T₁ ∩ T₂).card = D * 2 ^ (L - 2) := by
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;>
          exact card_walshSet_inter_ne hL2 (walshVec_ne_zero hLpow r₁)
            (walshVec_ne_zero hLpow r₂) hvne _ _
      rw [hinter]
      set B4 := 2 ^ (L - 2)
      set M := D * B4
      have h2M : 2 * D * B4 = 2 * M := by simp only [M]; ring
      have h3M : 3 * D * B4 = 3 * M := by simp only [M]; ring
      rw [h2M, h3M]
      constructor <;> omega
  have hcol_bounds (C : Finset (Finset (WalshUniv D L))) (hCsub : C ⊆ S) (hCcard : C.card ≤ 2) :
      (covered C).card ≤ 3 * D * 2 ^ (L - 2) ∧ (uniquelyCovered C).card ≤ 2 * D * 2 ^ (L - 2) := by
    have hcases : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hC : C = ∅ := Finset.card_eq_zero.mp h0
      subst hC; simp [covered_empty, uniquelyCovered_empty]
    · obtain ⟨T, rfl⟩ := Finset.card_eq_one.mp h1
      have hT : T ∈ S := hCsub (mem_singleton_self T)
      have hcov : (covered ({T} : Finset (Finset (WalshUniv D L)))).card = T.card := by
        simp [covered_singleton]
      have huc : (uniquelyCovered ({T} : Finset (Finset (WalshUniv D L)))).card = T.card := by
        have : uniquelyCovered ({T} : Finset (Finset (WalshUniv D L))) = T := by
          ext u; rw [mem_uniquelyCovered_iff_existsUnique]
          exact ⟨fun ⟨_, ⟨h1, h2⟩, _⟩ => by rw [mem_singleton.mp h1] at h2; exact h2,
            fun hu => ⟨T, ⟨mem_singleton_self T, hu⟩, fun _ ⟨h1, _⟩ => mem_singleton.mp h1⟩⟩
        rw [this]
      rw [hcov, huc, hcard_one hT]
      exact ⟨Nat.mul_le_mul_right _ (by omega), le_rfl⟩
    · obtain ⟨T₁, T₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
      exact hpair_bounds (hCsub (mem_insert_self _ _))
        (hCsub (mem_insert_of_mem (mem_singleton_self _))) hne
  constructor
  · obtain ⟨C, hCsub, hCcard, hCeq⟩ := exists_opt_maxCoverage 2 S
    rw [← hCeq]; exact (hcol_bounds C hCsub hCcard).1
  · obtain ⟨C, hCsub, hCcard, hCeq⟩ := exists_opt_maxUniqueCoverage 2 S
    rw [← hCeq]; exact (hcol_bounds C hCsub hCcard).2

/-- Exact YES-instance lower bounds: on `TwoSidedGHD_YES x y` with `d ≥ 1000000`, simultaneously
`maxCoverage 2 ≥ (3 * D + √d / 200) * 2 ^ (L - 2)` and
`maxUniqueCoverage 2 ≥ (2 * D + √d / 100) * 2 ^ (L - 2)`. -/
private theorem walshStream_yes_bounds {m' d L : ℕ} (hd : 1000000 ≤ d) (hL2 : 2 ≤ L)
    (hLpow : 2 * m' + 1 ≤ 2 ^ L) (x y : Fin m' → Fin d → Bool) (hyes : TwoSidedGHD_YES x y) :
    let D := d + padLen d
    let S := (aliceWalshStream (L := L) x ++ bobWalshStream (L := L) y).toFinset
    (3 * (D : ℝ) + (1 / 200 : ℝ) * Real.sqrt d) * ((2 ^ (L - 2) : ℕ) : ℝ) ≤
        (maxCoverage 2 S : ℝ) ∧
    (2 * (D : ℝ) + (1 / 100 : ℝ) * Real.sqrt d) * ((2 ^ (L - 2) : ℕ) : ℝ) ≤
        (maxUniqueCoverage 2 S : ℝ) := by
  intro D S
  obtain ⟨i, hi⟩ := hyes
  have hfar : (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot (x i) (y i) : ℝ)| := mem_farSet.mp hi
  let flip : Bool := decide (signDot (x i) (y i) < 0)
  let r : Fin m' × Bool := (i, flip)
  let T₁ : Finset (WalshUniv D L) := walshSet (walshVec (L := L) r) (padA (s := padLen d) (x i))
  let T₂ : Finset (WalshUniv D L) :=
    walshSet (walshVec (L := L) r) (fun t => !(padB (s := padLen d) flip (y i) t))
  have hT₁ : T₁ ∈ S := by
    simp only [S, List.mem_toFinset, List.mem_append, aliceWalshStream, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and]
    exact Or.inl ⟨r, rfl⟩
  have hT₂ : T₂ ∈ S := by
    simp only [S, List.mem_toFinset, List.mem_append, bobWalshStream, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and]
    exact Or.inr ⟨r, rfl⟩
  set a := agreeCount (padA (s := padLen d) (x i)) (padB (s := padLen d) flip (y i))
  have ha_ge : (D : ℝ) + (1 / 200 : ℝ) * Real.sqrt d ≤ 2 * (a : ℝ) := by
    have hpad := two_mul_agreeCount_pad (s := padLen d) flip (x i) (y i)
    have h1 : (2 * (a : ℤ) : ℝ) = (d : ℝ) + |(signDot (x i) (y i) : ℝ)| := by
      have hcast := congrArg (Int.cast (R := ℝ)) hpad
      by_cases hneg : signDot (x i) (y i) < 0
      · have hfl : flip = true := decide_eq_true hneg
        have habs : |(signDot (x i) (y i) : ℝ)| = -(signDot (x i) (y i) : ℝ) :=
          abs_of_neg (by exact_mod_cast hneg)
        dsimp only [a]
        rw [hfl] at hcast ⊢
        simpa [habs] using hcast
      · have hfl : flip = false := decide_eq_false hneg
        have habs : |(signDot (x i) (y i) : ℝ)| = (signDot (x i) (y i) : ℝ) :=
          abs_of_nonneg (by exact_mod_cast (not_lt.mp hneg))
        dsimp only [a]
        rw [hfl] at hcast ⊢
        simpa [habs] using hcast
    have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt d := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (1000000 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      linarith
    have hD : (D : ℝ) = (d : ℝ) + (padLen d : ℝ) := by simp [D]
    have hple := padLen_le (d := d)
    push_cast at h1
    linarith
  have ha_pos : 0 < a := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      have : 0 < D := by omega
      exact Nat.cast_pos.mpr this
    have : (0 : ℝ) < (a : ℝ) := by linarith [Real.sqrt_nonneg d]
    exact_mod_cast this
  have ha_le : a ≤ D := by
    unfold a agreeCount
    exact (Finset.card_filter_le _ _).trans_eq (by simp [D])
  have hT₁_card : T₁.card = 2 * D * 2 ^ (L - 2) :=
    card_walshSet hL2 (walshVec_ne_zero hLpow r) _
  have hT₂_card : T₂.card = 2 * D * 2 ^ (L - 2) :=
    card_walshSet hL2 (walshVec_ne_zero hLpow r) _
  have hinter : (T₁ ∩ T₂).card = 2 * (D - a) * 2 ^ (L - 2) :=
    card_walshSet_inter_same hL2 (walshVec_ne_zero hLpow r) _ _
  have hne : T₁ ≠ T₂ := by
    intro heq
    have h1 : (T₁ ∩ T₂).card = T₁.card := by rw [heq, Finset.inter_self]
    rw [hinter, hT₁_card] at h1
    have hB4 : 0 < 2 ^ (L - 2) := by positivity
    have h2 : 2 * (D - a) = 2 * D := Nat.eq_of_mul_eq_mul_right hB4 h1
    omega
  let C : Finset (Finset (WalshUniv D L)) := {T₁, T₂}
  have hCsub : C ⊆ S := by
    intro T hT
    simp only [C, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact hT₁
    · exact hT₂
  have hCcard : C.card ≤ 2 := by rw [Finset.card_pair hne]
  set B4 := 2 ^ (L - 2)
  have hcov_eq : (covered C).card = (2 * D + 2 * a) * B4 := by
    rw [card_covered_pair, hT₁_card, hT₂_card, hinter]
    have : 2 * (D - a) * B4 + (2 * D + 2 * a) * B4 = 2 * D * B4 + 2 * D * B4 := by
      zify [ha_le]; ring
    omega
  have huc_eq : (uniquelyCovered C).card = 4 * a * B4 := by
    rw [card_uniquelyCovered_pair hne, hT₁_card, hT₂_card, hinter]
    have : 2 * (2 * (D - a) * B4) + 4 * a * B4 = 2 * D * B4 + 2 * D * B4 := by
      zify [ha_le]; ring
    omega
  have hmc_ge : ((2 * D + 2 * a) * B4 : ℝ) ≤ (maxCoverage 2 S : ℝ) := by
    have hnat := card_covered_le_maxCoverage hCsub hCcard
    rw [hcov_eq] at hnat
    exact_mod_cast hnat
  have huc_ge : ((4 * a * B4 : ℕ) : ℝ) ≤ (maxUniqueCoverage 2 S : ℝ) := by
    have hnat := card_uniquelyCovered_le_maxUniqueCoverage hCsub hCcard
    rw [huc_eq] at hnat
    exact_mod_cast hnat
  have hB4_nn : (0 : ℝ) ≤ (B4 : ℝ) := Nat.cast_nonneg B4
  constructor
  · calc (3 * (D : ℝ) + (1 / 200 : ℝ) * Real.sqrt d) * (B4 : ℝ)
        ≤ (2 * (D : ℝ) + 2 * (a : ℝ)) * (B4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hB4_nn
      _ = ((2 * D + 2 * a) * B4 : ℝ) := by ring
      _ ≤ (maxCoverage 2 S : ℝ) := hmc_ge
  · calc (2 * (D : ℝ) + (1 / 100 : ℝ) * Real.sqrt d) * (B4 : ℝ)
        ≤ (4 * (a : ℝ)) * (B4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hB4_nn
      _ = ((4 * a * B4 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (maxUniqueCoverage 2 S : ℝ) := huc_ge

end PaddingAndWalshReduction

/-! ### Multi-Pass Simulation Bridge and Section 5.3 Main Corollaries -/

section MainCorollaries

/-- Concrete `TwoSidedGHD_NO` witness for any `m' ≥ 1, d ≥ 1000000`: Alice all-`true`, Bob
alternating `t % 2 = 0` (`|signDot| ≤ 1 ≤ √d / 128`). -/
private theorem exists_twoSidedGHD_NO {m' d : ℕ} (hd : 1000000 ≤ d) :
    ∃ x y : Fin m' → Fin d → Bool, TwoSidedGHD_NO x y := by
  refine ⟨fun _ _ => true, fun _ t => decide (t.val % 2 = 0), fun i => ?_⟩
  rw [mem_bandSet]
  have hsd_abs : |(signDot (fun _ : Fin d => true) (fun t => decide (t.val % 2 = 0)) : ℝ)| ≤ 1 := by
    rw [signDot_eq_two_mul_agree_sub]
    have hag : agreeCount (fun _ : Fin d => true) (fun t => decide (t.val % 2 = 0)) =
        (d + 1) / 2 := by
      unfold agreeCount
      have hfilt : (Finset.univ.filter fun t : Fin d => true = decide (t.val % 2 = 0)) =
          Finset.univ.filter fun t : Fin d => t.val % 2 = 0 := by
        ext t; simp [eq_comm]
      rw [hfilt]
      refine Finset.card_bij (fun t _ => (⟨t.1 / 2, by omega⟩ : Fin ((d + 1) / 2)))
        (fun _ _ => mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro t₁ h₁ t₂ h₂ heq
        have hm₁ : t₁.val % 2 = 0 := (mem_filter.mp h₁).2
        have hm₂ : t₂.val % 2 = 0 := (mem_filter.mp h₂).2
        have hdiv : t₁.val / 2 = t₂.val / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨2 * k.1, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp [mem_filter]
    rw [hag]
    have hdiff : (2 * ((d + 1) / 2 : ℤ) - (d : ℤ) = 0) ∨
        (2 * ((d + 1) / 2 : ℤ) - (d : ℤ) = 1) := by omega
    rcases hdiff with h0 | h1
    · have : ((2 * ((d + 1) / 2 : ℕ) - (d : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast h0
      rw [this]; norm_num
    · have : ((2 * ((d + 1) / 2 : ℕ) - (d : ℤ) : ℤ) : ℝ) = 1 := by exact_mod_cast h1
      rw [this]; norm_num
  have hsqrt : (1000 : ℝ) ≤ Real.sqrt d :=
    Real.le_sqrt_of_sq_le (by have : (1000000 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith)
  linarith

/-- Concrete `TwoSidedGHD_YES` witness for any `m' ≥ 1, d ≥ 1000000`: both all-`true`. -/
private theorem exists_twoSidedGHD_YES {m' d : ℕ} (hm' : 1 ≤ m') (hd : 1000000 ≤ d) :
    ∃ x y : Fin m' → Fin d → Bool, TwoSidedGHD_YES x y := by
  refine ⟨fun _ _ => true, fun _ _ => true, ⟨⟨0, hm'⟩, ?_⟩⟩
  rw [mem_farSet]
  have hsd : signDot (fun _ : Fin d => true) (fun _ : Fin d => true) = (d : ℤ) :=
    signDot_self _
  rw [hsd, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg d)]
  have hsqrt_le : Real.sqrt d ≤ (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  linarith

/-- Shared `p`-pass streaming lower-bound bridge from two-sided `OR_{m'}(GHD_d)` (`error ≤ 1 / 3`),
handling `b = 0` via constancy of 0-bit algorithms and `b ≥ 1` via `MultiPass.toProtocol` and
`or_twoSidedGHD_pub_lower_bound`. -/
private theorem multipass_twoSidedGHD_space_lower_bound {α β σ : Type*}
    {m m' d p b : ℕ} (hm' : 1 ≤ m') (hd : 1000000 ≤ d) (hp : 1 ≤ p)
    (μ : MultiPass.Randomized σ α β) (hsp : μ.SpaceLE p m b)
    (u : (Fin m' → Fin d → Bool) → List α)
    (v : (Fin m' → Fin d → Bool) → List α)
    (hlen : ∀ x y, (u x ++ v y).length ≤ m)
    (dec : β → Bool)
    (hno : ∀ x y, TwoSidedGHD_NO x y →
      (μ.toOuterMeasure {A | dec (A.run p (u x ++ v y)) = true}).toReal ≤ 1 / 3)
    (hyes : ∀ x y, TwoSidedGHD_YES x y →
      (μ.toOuterMeasure {A | dec (A.run p (u x ++ v y)) = false}).toReal ≤ 1 / 3) :
    (m' : ℝ) * (d : ℝ) ≤ 16000000 * (p : ℝ) * (b : ℝ) := by
  classical
  -- First exclude `b = 0`: every `0`-bit algorithm is constant across all streams of length `≤ m`
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hbz : b = 0 := by omega
    subst hbz
    obtain ⟨x₀, y₀, hN₀⟩ := exists_twoSidedGHD_NO (m' := m') hd
    obtain ⟨x₁, y₁, hY₁⟩ := exists_twoSidedGHD_YES hm' hd
    let s₀ := u x₀ ++ v y₀
    let s₁ := u x₁ ++ v y₁
    have hconst (A : MultiPass σ α β) (hA : A ∈ μ.support) : A.run p s₀ = A.run p s₁ := by
      obtain ⟨enc, henc⟩ := hsp A hA
      have hq₀ : A.stateFrom (A.passes s₀ (p - 1)) s₀ ∈ A.reachable p m :=
        A.stateFrom_mem_reachable (hlen x₀ y₀) (by omega) List.prefix_rfl
      have hq₁ : A.stateFrom (A.passes s₁ (p - 1)) s₁ ∈ A.reachable p m :=
        A.stateFrom_mem_reachable (hlen x₁ y₁) (by omega) List.prefix_rfl
      have henc_eq : enc (A.stateFrom (A.passes s₀ (p - 1)) s₀) =
          enc (A.stateFrom (A.passes s₁ (p - 1)) s₁) := by
        funext i; exact Fin.elim0 i
      have hq_eq : A.stateFrom (A.passes s₀ (p - 1)) s₀ =
          A.stateFrom (A.passes s₁ (p - 1)) s₁ := henc hq₀ hq₁ henc_eq
      have hrun (s : List α) :
          A.run p s = A.output (A.endPass (A.stateFrom (A.passes s (p - 1)) s)) := by
        rw [MultiPass.run]
        conv_lhs => rw [show p = (p - 1) + 1 by omega]
        rw [MultiPass.passes_succ, MultiPass.pass]
      rw [hrun s₀, hrun s₁, hq_eq]
    have hcover : μ.toOuterMeasure Set.univ ≤
        μ.toOuterMeasure {A | dec (A.run p s₀) = true} +
        μ.toOuterMeasure {A | dec (A.run p s₁) = false} := by
      calc μ.toOuterMeasure Set.univ
          = μ.toOuterMeasure μ.support := by
            rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
            refine tsum_congr fun A => ?_
            by_cases hA : A ∈ μ.support
            · simp [hA]
            · have hz : μ A = 0 := by simpa [PMF.mem_support_iff] using hA
              simp [hA, hz]
        _ ≤ μ.toOuterMeasure
              ({A | dec (A.run p s₀) = true} ∪ {A | dec (A.run p s₁) = false}) := by
            refine μ.toOuterMeasure.mono fun A hA => ?_
            cases hdec : dec (A.run p s₀)
            · right; simp only [Set.mem_ofPred_eq, ← hconst A hA, hdec]
            · left; simp only [Set.mem_ofPred_eq, hdec]
        _ ≤ μ.toOuterMeasure {A | dec (A.run p s₀) = true} +
              μ.toOuterMeasure {A | dec (A.run p s₁) = false} :=
            MeasureTheory.measure_union_le _ _
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top μ _, PMF.toOuterMeasure_ne_top μ _⟩)
      hcover
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top μ _) (PMF.toOuterMeasure_ne_top μ _)] at hto
    have huniv : (μ.toOuterMeasure Set.univ).toReal = 1 := by
      simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]
    rw [huniv] at hto
    linarith [hno x₀ y₀ hN₀, hyes x₁ y₁ hY₁]
  -- Convert `μ` into a public-coin two-party protocol of depth `≤ (2 * p - 1) * b + 1`
  let P : MultiPass σ α β → Protocol (Fin m' → Fin d → Bool) (Fin m' → Fin d → Bool) Bool :=
    fun A =>
      if h : A.SpaceLE p m b then A.toProtocol p m b h.choose u v dec
      else Protocol.output false
  let ρ : PublicCoin (Fin m' → Fin d → Bool) (Fin m' → Fin d → Bool) Bool := μ.map P
  have hdepth : ρ.depth ≤ (((2 * p - 1) * b + 1 : ℕ) : ℕ∞) :=
    PMF.maxCost_map_le_of_le Protocol.depth P μ fun A hA => by
      simp only [P, dite_eq_left (hsp A hA)]
      exact A.depth_toProtocol_le (by omega) m b _ u v dec
  have hρ_no : ∀ x y, TwoSidedGHD_NO x y →
      (ρ.toOuterMeasure {π | π.run x y ≠ false}).toReal ≤ 1 / 3 := by
    intro x y hN
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top μ _)
      (PMF.toOuterMeasure_mono μ fun A ⟨hA, hsupp⟩ => ?_)).trans (hno x y hN)
    have hs := hsp A hsupp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, dite_eq_left hs] at hA ⊢
    rw [A.run_toProtocol (by omega) hs.choose_spec u v dec (hlen x y)] at hA
    cases h : dec (A.run p (u x ++ v y)) <;> simp [h] at hA ⊢
  have hρ_yes : ∀ x y, TwoSidedGHD_YES x y →
      (ρ.toOuterMeasure {π | π.run x y ≠ true}).toReal ≤ 1 / 3 := by
    intro x y hY
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top μ _)
      (PMF.toOuterMeasure_mono μ fun A ⟨hA, hsupp⟩ => ?_)).trans (hyes x y hY)
    have hs := hsp A hsupp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, dite_eq_left hs] at hA ⊢
    rw [A.run_toProtocol (by omega) hs.choose_spec u v dec (hlen x y)] at hA
    cases h : dec (A.run p (u x ++ v y)) <;> simp [h] at hA ⊢
  have hghd := or_twoSidedGHD_pub_lower_bound hm' hd ρ hdepth hρ_no hρ_yes
  have hCle : ((2 * p - 1) * b + 1 : ℕ) ≤ 2 * p * b := by
    have : 1 ≤ b := hb1
    have h1 : (2 * p - 1) * b + b = 2 * p * b := by
      have : 2 * p - 1 + 1 = 2 * p := by omega
      calc (2 * p - 1) * b + b = (2 * p - 1 + 1) * b := by ring
        _ = 2 * p * b := by rw [this]
    omega
  have hCreal : (((2 * p - 1) * b + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) * (b : ℝ) := by
    exact_mod_cast hCle
  linarith

/-- Parameter calibration helper: given `0 < ε ≤ 1 / 700000`, picks `d = ⌊1 / (610 * ε)^2⌋`
satisfying `1000000 ≤ d`, `1 / (700 * ε)^2 ≤ d`, and the strict approximation gap inequalities for
both `MC` and `UC`. -/
private theorem exists_calibrated_dim {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 700000) :
    ∃ d : ℕ, 1000000 ≤ d ∧
      1 / (700 * ε) ^ 2 ≤ (d : ℝ) ∧
      (1 + ε) * (3 * ((d + padLen d : ℕ) : ℝ)) <
        3 * ((d + padLen d : ℕ) : ℝ) + (1 / 200 : ℝ) * Real.sqrt d ∧
      (1 + ε) * (2 * ((d + padLen d : ℕ) : ℝ)) <
        2 * ((d + padLen d : ℕ) : ℝ) + (1 / 100 : ℝ) * Real.sqrt d := by
  let x : ℝ := 1 / (610 * ε) ^ 2
  let d : ℕ := Nat.floor x
  have hx_ge : (1210000 : ℝ) ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ (by positivity)]
    have h610 : 610 * ε ≤ 610 / 700000 := by linarith
    have hsq : (610 * ε) ^ 2 ≤ (610 / 700000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h610 2
    nlinarith
  have hd_ge_R : x - 1 < (d : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  have hd_le_R : (d : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hd_ge : 1000000 ≤ d := by
    have : (1000000 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hd_700 : 1 / (700 * ε) ^ 2 ≤ (d : ℝ) := by
    have hfrac : 1 / (700 * ε) ^ 2 ≤ (3721 / 4900 : ℝ) * x := by
      dsimp only [x]
      have hε2 : ε ^ 2 ≠ 0 := by positivity
      field_simp [hε2]
      norm_num
    linarith
  have hsqrt_le : Real.sqrt d ≤ 1 / (610 * ε) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, one_pow]
    exact hd_le_R
  have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt d :=
    Real.le_sqrt_of_sq_le (by have : (1000000 : ℝ) ≤ d := Nat.cast_le.mpr hd_ge; linarith)
  have hD_le : ((d + padLen d : ℕ) : ℝ) ≤ (101 / 100 : ℝ) * (d : ℝ) := by
    push_cast
    have hple := padLen_le (d := d)
    have hsq_le : Real.sqrt d ≤ (d : ℝ) / 1000 := by
      have : Real.sqrt d * 1000 ≤ Real.sqrt d * Real.sqrt d :=
        mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg d)
      rw [Real.mul_self_sqrt (Nat.cast_nonneg d)] at this
      linarith
    linarith
  have hd_eq : (d : ℝ) = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt (Nat.cast_nonneg d)).symm
  have hεD : ε * (3 * ((d + padLen d : ℕ) : ℝ)) < (1 / 200 : ℝ) * Real.sqrt d := by
    have h1 : ε * (3 * ((d + padLen d : ℕ) : ℝ)) ≤
        ε * (303 / 100 : ℝ) * (Real.sqrt d * Real.sqrt d) := by
      rw [← hd_eq]
      have := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℝ) ≤ 3 * ε)
      linarith
    have h2 : ε * Real.sqrt d ≤ 1 / 610 := by
      have := mul_le_mul_of_nonneg_left hsqrt_le hε.le
      have hcancel : ε * (1 / (610 * ε)) = 1 / 610 := by field_simp [hε.ne']
      linarith
    have h3 : ε * (303 / 100 : ℝ) * (Real.sqrt d * Real.sqrt d) ≤
        (303 / 61000 : ℝ) * Real.sqrt d := by
      have := mul_le_mul_of_nonneg_right h2
        (by positivity : (0 : ℝ) ≤ (303 / 100 : ℝ) * Real.sqrt d)
      linarith
    have hsqrt_pos : 0 < Real.sqrt d := by linarith
    have h4 : (303 / 61000 : ℝ) * Real.sqrt d < (1 / 200 : ℝ) * Real.sqrt d :=
      mul_lt_mul_of_pos_right (by norm_num) hsqrt_pos
    linarith
  refine ⟨d, hd_ge, hd_700, by linarith, by linarith⟩

/-- Unified Walsh–Hadamard reduction from `OR_{m / 4}(GHD_d)` to a stream family on `Fin n` with
simultaneous `MC` and `UC` separation thresholds `T_mc` and `T_uc`. -/
private theorem walsh_stream_lower_bound {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 700000) :
    ∃ (n T_mc T_uc : ℕ), 1 ≤ n ∧
      ∀ {σ β : Type*} {b : ℕ} (μ : MultiPass.Randomized σ (Finset (Fin n)) β),
        μ.SpaceLE p m b →
        (∃ dec : β → Bool,
          (∀ s : List (Finset (Fin n)), s.length ≤ m →
            maxCoverage 2 s.toFinset ≤ T_mc → maxUniqueCoverage 2 s.toFinset ≤ T_uc →
            (μ.toOuterMeasure {A | dec (A.run p s) = true}).toReal ≤ 1 / 3) ∧
          (∀ s : List (Finset (Fin n)), s.length ≤ m →
            (1 + ε) * (T_mc : ℝ) < (maxCoverage 2 s.toFinset : ℝ) →
            (1 + ε) * (T_uc : ℝ) < (maxUniqueCoverage 2 s.toFinset : ℝ) →
            (μ.toOuterMeasure {A | dec (A.run p s) = false}).toReal ≤ 1 / 3)) →
        (m : ℝ) / ε ^ 2 ≤ 55000000000000 * (p : ℝ) * (b : ℝ) := by
  classical
  obtain ⟨d, hd, hd_700, hgap_mc, hgap_uc⟩ := exists_calibrated_dim hε hε_le
  let m' : ℕ := m / 4
  have hm' : 1 ≤ m' := by omega
  let L : ℕ := max 2 (Nat.clog 2 (2 * m' + 1))
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLpow : 2 * m' + 1 ≤ 2 ^ L :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) (2 * m' + 1)).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  let D : ℕ := d + padLen d
  let B4 : ℕ := 2 ^ (L - 2)
  have hB4_pos : (0 : ℝ) < (B4 : ℝ) := by positivity
  let n : ℕ := Fintype.card (WalshUniv D L)
  have hn1 : 1 ≤ n := by
    have : Nonempty (WalshUniv D L) := ⟨(⟨0, by omega⟩, fun _ => 0)⟩
    exact Fintype.card_pos
  let e : WalshUniv D L ≃ Fin n := Fintype.equivFin (WalshUniv D L)
  let u (x : Fin m' → Fin d → Bool) : List (Finset (Fin n)) :=
    (aliceWalshStream (L := L) x).map (Finset.map e.toEmbedding)
  let v (y : Fin m' → Fin d → Bool) : List (Finset (Fin n)) :=
    (bobWalshStream (L := L) y).map (Finset.map e.toEmbedding)
  have hlen (x y : Fin m' → Fin d → Bool) : (u x ++ v y).length ≤ m := by
    have h1 : (u x ++ v y).length =
        (aliceWalshStream (L := L) x ++ bobWalshStream (L := L) y).length := by
      simp [u, v, List.length_append]
    rw [h1, length_walshStream]; omega
  have htoFinset (x y : Fin m' → Fin d → Bool) :
      (u x ++ v y).toFinset =
        (aliceWalshStream (L := L) x ++ bobWalshStream (L := L) y).toFinset.image
          (Finset.map e.toEmbedding) := by
    ext T
    simp only [u, v, ← List.map_append, List.mem_toFinset, List.mem_map, Finset.mem_image]
  refine ⟨n, 3 * D * B4, 2 * D * B4, hn1, fun {_σ _β b} μ hsp ⟨dec, hno_s, hyes_s⟩ => ?_⟩
  have hbound := multipass_twoSidedGHD_space_lower_bound hm' hd hp μ hsp u v hlen dec
    (fun x y hno => by
      have hnb := walshStream_no_bounds hL2 hLpow x y hno
      refine hno_s _ (hlen x y) ?_ ?_
      · rw [htoFinset, maxCoverage_map_equiv]; exact hnb.1
      · rw [htoFinset, maxUniqueCoverage_map_equiv]; exact hnb.2)
    (fun x y hyes => by
      have hyb := walshStream_yes_bounds hd hL2 hLpow x y hyes
      refine hyes_s _ (hlen x y) ?_ ?_
      · rw [htoFinset, maxCoverage_map_equiv]
        have hmul := mul_lt_mul_of_pos_right hgap_mc hB4_pos
        have hrew : (1 + ε) * ((3 * D * B4 : ℕ) : ℝ) =
            (1 + ε) * (3 * (D : ℝ)) * (B4 : ℝ) := by push_cast; ring
        rw [hrew]; exact hmul.trans_le hyb.1
      · rw [htoFinset, maxUniqueCoverage_map_equiv]
        have hmul := mul_lt_mul_of_pos_right hgap_uc hB4_pos
        have hrew : (1 + ε) * ((2 * D * B4 : ℕ) : ℝ) =
            (1 + ε) * (2 * (D : ℝ)) * (B4 : ℝ) := by push_cast; ring
        rw [hrew]; exact hmul.trans_le hyb.2)
  have hm_le : (m : ℝ) ≤ 7 * (m' : ℝ) := by
    have : m ≤ 7 * m' := by omega
    exact_mod_cast this
  have hdiv : (m : ℝ) / ε ^ 2 ≤ 7 * 490000 * ((m' : ℝ) * (d : ℝ)) := by
    have h1 : 1 / ε ^ 2 ≤ 490000 * (d : ℝ) := by
      have h2 : 1 / (700 * ε) ^ 2 = (1 / ε ^ 2) / 490000 := by
        have hε2 : ε ^ 2 ≠ 0 := by positivity
        field_simp [hε2]; norm_num
      linarith
    calc (m : ℝ) / ε ^ 2 = (m : ℝ) * (1 / ε ^ 2) := by ring
      _ ≤ (7 * (m' : ℝ)) * (490000 * (d : ℝ)) :=
          mul_le_mul hm_le h1 (by positivity) (by positivity)
      _ = 7 * 490000 * ((m' : ℝ) * (d : ℝ)) := by ring
  nlinarith

/-- **Section 5.3 Corollary (`main.tex:568-570`, `Max Unique Coverage` — Set Output)**: Any
`p`-pass randomized streaming algorithm achieving a `(1 + ε)`-approximation to `Max Unique Coverage`
(already for `k = 2`) on streams of length at most `m` with error at most `1 / 3` requires
`Ω(m / (p * ε^2))` bits of space (`(m : ℝ) / ε ^ 2 ≤ 55000000000000 * p * b`). -/
theorem corollary_lower_bound_approx_uc {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 700000) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {σ : Type*} {b : ℕ}
        (μ : MultiPass.Randomized σ (Finset (Fin n)) (Finset (Finset (Fin n)))),
        μ.SpaceLE p m b →
        (∀ s : List (Finset (Fin n)), s.length ≤ m →
          (μ.toOuterMeasure {A |
            ¬MaxUniqueCoverageApproxRel 2 (1 + ε) (fun _ => True) s (A.run p s)}).toReal ≤
              1 / 3) →
        (m : ℝ) / ε ^ 2 ≤ 55000000000000 * (p : ℝ) * (b : ℝ) := by
  obtain ⟨n, _T_mc, T_uc, hn1, hmain⟩ := walsh_stream_lower_bound hm hp hε hε_le
  refine ⟨n, hn1, fun {_σ b} μ hsp hsol =>
    hmain μ hsp ⟨fun C => decide (T_uc < (uniquelyCovered C).card),
      fun s hlen _ huc => ?_, fun s hlen _ huc => ?_⟩⟩
  · refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro hR
    obtain ⟨hsub, hcard, _⟩ := hR trivial
    have hle := (card_uniquelyCovered_le_maxUniqueCoverage hsub hcard).trans huc
    have hdec : decide (T_uc < (uniquelyCovered (A.run p s)).card) = false :=
      decide_eq_false (not_lt.mpr hle)
    rw [hdec] at hA; exact Bool.noConfusion hA
  · refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro hR
    obtain ⟨_, _, happrox⟩ := hR trivial
    have hlt_R : (T_uc : ℝ) < ((uniquelyCovered (A.run p s)).card : ℝ) :=
      (mul_lt_mul_iff_right₀ (by linarith : (0 : ℝ) < 1 + ε)).mp (huc.trans_le happrox)
    have hdec : decide (T_uc < (uniquelyCovered (A.run p s)).card) = true :=
      decide_eq_true (by exact_mod_cast hlt_R)
    rw [hdec] at hA; exact Bool.noConfusion hA

/-- **Section 5.3 Corollary (`main.tex:568-570`, `Max Unique Coverage` — Value Estimation)**: Any
`p`-pass randomized streaming algorithm estimating the value of `Max Unique Coverage` (already for
`k = 2`) within a `(1 + ε)` factor with error at most `1 / 3` requires `Ω(m / (p * ε^2))` bits of
space (`(m : ℝ) / ε ^ 2 ≤ 55000000000000 * p * b`). -/
theorem corollary_lower_bound_approx_uc_val {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 700000) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {σ : Type*} {b : ℕ} (μ : MultiPass.Randomized σ (Finset (Fin n)) ℝ),
        μ.SpaceLE p m b →
        (∀ s : List (Finset (Fin n)), s.length ≤ m →
          (μ.toOuterMeasure {A |
            ¬MaxUniqueCoverageValApproxRel 2 (1 + ε) (fun _ => True) s (A.run p s)}).toReal ≤
              1 / 3) →
        (m : ℝ) / ε ^ 2 ≤ 55000000000000 * (p : ℝ) * (b : ℝ) := by
  classical
  obtain ⟨n, _T_mc, T_uc, hn1, hmain⟩ := walsh_stream_lower_bound hm hp hε hε_le
  refine ⟨n, hn1, fun {_σ b} μ hsp hsol => hmain μ hsp ⟨fun v => decide ((T_uc : ℝ) < v),
    fun s hlen _ huc => ?_, fun s hlen _ huc => ?_⟩⟩
  · refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro hR
    obtain ⟨_, hhi⟩ := hR trivial
    have hle : A.run p s ≤ (T_uc : ℝ) := hhi.trans (by exact_mod_cast huc)
    have hdec : decide ((T_uc : ℝ) < A.run p s) = false := decide_eq_false (not_lt.mpr hle)
    rw [hdec] at hA; exact Bool.noConfusion hA
  · refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro hR
    obtain ⟨hlo, _⟩ := hR trivial
    have hlt : (T_uc : ℝ) < A.run p s :=
      (mul_lt_mul_iff_right₀ (by linarith : (0 : ℝ) < 1 + ε)).mp (huc.trans_le hlo)
    have hdec : decide ((T_uc : ℝ) < A.run p s) = true := decide_eq_true hlt
    rw [hdec] at hA; exact Bool.noConfusion hA

/-- **Section 5.3 (`main.tex:566`, `Max Coverage` — Set Output, Assadi 2017)**: Any `p`-pass
randomized streaming algorithm achieving a `(1 + ε)`-approximation to `Max Coverage` (already for
`k = 2`) on streams of length at most `m` with error at most `1 / 3` requires `Ω(m / (p * ε^2))`
bits of space (`(m : ℝ) / ε ^ 2 ≤ 55000000000000 * p * b`). -/
theorem corollary_lower_bound_approx_mc {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 700000) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {σ : Type*} {b : ℕ}
        (μ : MultiPass.Randomized σ (Finset (Fin n)) (Finset (Finset (Fin n)))),
        μ.SpaceLE p m b →
        (∀ s : List (Finset (Fin n)), s.length ≤ m →
          (μ.toOuterMeasure {A |
            ¬MaxCoverageApproxRel 2 (1 + ε) (fun _ => True) s (A.run p s)}).toReal ≤
              1 / 3) →
        (m : ℝ) / ε ^ 2 ≤ 55000000000000 * (p : ℝ) * (b : ℝ) := by
  obtain ⟨n, T_mc, _T_uc, hn1, hmain⟩ := walsh_stream_lower_bound hm hp hε hε_le
  refine ⟨n, hn1, fun {_σ b} μ hsp hsol => hmain μ hsp ⟨fun C => decide (T_mc < (covered C).card),
    fun s hlen hmc _ => ?_, fun s hlen hmc _ => ?_⟩⟩
  · refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro hR
    obtain ⟨hsub, hcard, _⟩ := hR trivial
    have hle := (card_covered_le_maxCoverage hsub hcard).trans hmc
    have hdec : decide (T_mc < (covered (A.run p s)).card) = false :=
      decide_eq_false (not_lt.mpr hle)
    rw [hdec] at hA; exact Bool.noConfusion hA
  · refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro hR
    obtain ⟨_, _, happrox⟩ := hR trivial
    have hlt_R : (T_mc : ℝ) < ((covered (A.run p s)).card : ℝ) :=
      (mul_lt_mul_iff_right₀ (by linarith : (0 : ℝ) < 1 + ε)).mp (hmc.trans_le happrox)
    have hdec : decide (T_mc < (covered (A.run p s)).card) = true :=
      decide_eq_true (by exact_mod_cast hlt_R)
    rw [hdec] at hA; exact Bool.noConfusion hA

/-- **Section 5.3 (`main.tex:566`, `Max Coverage` — Value Estimation, Assadi 2017)**: Any `p`-pass
randomized streaming algorithm estimating the value of `Max Coverage` (already for `k = 2`) within
a `(1 + ε)` factor with error at most `1 / 3` requires `Ω(m / (p * ε^2))` bits of space
(`(m : ℝ) / ε ^ 2 ≤ 55000000000000 * p * b`). -/
theorem corollary_lower_bound_approx_mc_val {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 700000) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {σ : Type*} {b : ℕ} (μ : MultiPass.Randomized σ (Finset (Fin n)) ℝ),
        μ.SpaceLE p m b →
        (∀ s : List (Finset (Fin n)), s.length ≤ m →
          (μ.toOuterMeasure {A |
            ¬MaxCoverageValApproxRel 2 (1 + ε) (fun _ => True) s (A.run p s)}).toReal ≤
              1 / 3) →
        (m : ℝ) / ε ^ 2 ≤ 55000000000000 * (p : ℝ) * (b : ℝ) := by
  classical
  obtain ⟨n, T_mc, _T_uc, hn1, hmain⟩ := walsh_stream_lower_bound hm hp hε hε_le
  refine ⟨n, hn1, fun {_σ b} μ hsp hsol => hmain μ hsp ⟨fun v => decide ((T_mc : ℝ) < v),
    fun s hlen hmc _ => ?_, fun s hlen hmc _ => ?_⟩⟩
  · refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro hR
    obtain ⟨_, hhi⟩ := hR trivial
    have hle : A.run p s ≤ (T_mc : ℝ) := hhi.trans (by exact_mod_cast hmc)
    have hdec : decide ((T_mc : ℝ) < A.run p s) = false := decide_eq_false (not_lt.mpr hle)
    rw [hdec] at hA; exact Bool.noConfusion hA
  · refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsol s hlen)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro hR
    obtain ⟨hlo, _⟩ := hR trivial
    have hlt : (T_mc : ℝ) < A.run p s :=
      (mul_lt_mul_iff_right₀ (by linarith : (0 : ℝ) < 1 + ε)).mp (hmc.trans_le hlo)
    have hdec : decide ((T_mc : ℝ) < A.run p s) = true := decide_eq_true hlt
    rw [hdec] at hA; exact Bool.noConfusion hA

end MainCorollaries

end Papers.arxiv_2102_08476

end
