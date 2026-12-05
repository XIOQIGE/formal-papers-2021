module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2102_04651.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated Blow-Ups, Alternate Labelings, and Chebyshev Bounds

This module formalizes the one-dimensional iterated blow-up upper bound and the alternate
labeling and Chebyshev preliminaries for the lower bound of blurred Van der Waerden's theorem
in Rödl and Sales, *A blurred view of Van der Waerden type theorems* (`arXiv:2102.04651`,
`arXiv:2102.04651v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.04651».blowupArithProgSet`,
  `Papers.«arxiv-2102.04651».hasMonoApproxArithProg_blowupArithProgSet`,
  `Papers.«arxiv-2102.04651».approxVanDerWaerden_upper_bound`: the $r$-iterated base-$t$
  blow-up $B_r$, monochromatic $\mathrm{AP}_k(\varepsilon)$ forced under every $r$-coloring,
  and the upper bound $W_\varepsilon(k, r) \le 2 k^r / \varepsilon^{r - 1}$.
* `Papers.«arxiv-2102.04651».IsAlternateLabelingReal`,
  `Papers.«arxiv-2102.04651».alternateLabelingReal`,
  `Papers.«arxiv-2102.04651».dBlock`,
  `Papers.«arxiv-2102.04651».IsAlternateLabelingNat`,
  `Papers.«arxiv-2102.04651».isAlternateLabelingNat_of_block_pattern`: $(r - 1, 1; D)$-alternate
  labelings of $\mathbb{R}$ and $[r t D]$ and their $D$-block structure.
* `Papers.«arxiv-2102.04651».length_le_of_alternateLabeling_transversal`: length bound
  $\ell \le 3 r / \delta$ for $+1$-monochromatic transversals whose common difference avoids
  rational multiples of $r D$.
* `Papers.«arxiv-2102.04651».exists_dBlock_inter_card_ge`,
  `Papers.«arxiv-2102.04651».not_hasMonoApproxArithProg_two_warmup`: $D$-block concentration
  for $+1$-monochromatic $\mathrm{AP}_\ell(\varepsilon)$ progressions in $[r t D]$ and the
  resulting $r = 2$ lower bound warmup.
* `Papers.«arxiv-2102.04651».exists_abs_chebyshev_psi_sub_lt`,
  `Papers.«arxiv-2102.04651».lcm_Icc_upper_half_eq_lcmUpto`,
  `Papers.«arxiv-2102.04651».exists_exp_le_lcm_upper_half`: Chebyshev $\psi(x)$ error bound for
  $x \ge 10^8$ and the exponential lower bound on $\mathrm{lcm}(s/2 + 1, \dots, s)$.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`),
Section 2.1 and Section 2.2 preliminaries (lines 307–465 and 554–558):
* `\label{prop:upperboundwaerden}` and upper bound of `\label{th:approximatewaerden}`:
  `Papers.«arxiv-2102.04651».blowupArithProgSet`,
  `Papers.«arxiv-2102.04651».hasMonoApproxArithProg_blowupArithProgSet`,
  `Papers.«arxiv-2102.04651».approxVanDerWaerden_upper_bound`.
* `\label{lem:water}`:
  `Papers.«arxiv-2102.04651».IsAlternateLabelingReal`,
  `Papers.«arxiv-2102.04651».length_le_of_alternateLabeling_transversal`.
* `\label{prop:simplelowerbound}` and lines 449–452:
  `Papers.«arxiv-2102.04651».dBlock`,
  `Papers.«arxiv-2102.04651».IsAlternateLabelingNat`,
  `Papers.«arxiv-2102.04651».exists_dBlock_inter_card_ge`,
  `Papers.«arxiv-2102.04651».not_hasMonoApproxArithProg_two_warmup`.
* `\label{th:psi}`, `\label{eq:4}`, and lines 554–558:
  `Papers.«arxiv-2102.04651».exists_abs_chebyshev_psi_sub_lt`,
  `Papers.«arxiv-2102.04651».lcm_Icc_upper_half_eq_lcmUpto`,
  `Papers.«arxiv-2102.04651».exists_exp_le_lcm_upper_half`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

section BlowupUpperBound

/-- The `r`-iterated blow-up of `{0, ..., k - 1}` with base `t`, consisting of all base-`t`
sums `∑ i : Fin r, t ^ i.1 * (b i).1` for digit tuples `b : Fin r → Fin k`. -/
def blowupArithProgSet (t k r : ℕ) : Finset ℕ :=
  Finset.univ.image fun b : Fin r → Fin k ↦ ∑ i : Fin r, t ^ i.1 * (b i).1

/-- Definitional equality for `blowupArithProgSet`. -/
theorem blowupArithProgSet_def (t k r : ℕ) :
    blowupArithProgSet t k r =
      Finset.univ.image fun b : Fin r → Fin k ↦ ∑ i : Fin r, t ^ i.1 * (b i).1 := by rfl

/-- Membership characterization for `blowupArithProgSet`. -/
@[simp, grind =]
theorem mem_blowupArithProgSet {t k r x : ℕ} :
    x ∈ blowupArithProgSet t k r ↔
      ∃ b : Fin r → Fin k, ∑ i : Fin r, t ^ i.1 * (b i).1 = x := by
  rw [blowupArithProgSet_def]; simp

/-- The zero-fold blow-up `blowupArithProgSet t k 0` is `{0}`. -/
@[simp]
theorem blowupArithProgSet_zero (t k : ℕ) : blowupArithProgSet t k 0 = {0} := by
  ext x
  simp only [mem_blowupArithProgSet, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using h.symm, fun h ↦ ⟨Fin.elim0, by simp [h]⟩⟩

/-- Inductive decomposition of `blowupArithProgSet t k (r + 1)` into `k` translates of
`blowupArithProgSet t k r` by multiples of `t ^ r`. -/
theorem blowupArithProgSet_succ (t k r : ℕ) :
    blowupArithProgSet t k (r + 1) =
      (Finset.range k).biUnion fun u ↦
        (blowupArithProgSet t k r).image (· + u * t ^ r) := by
  ext x
  simp only [mem_blowupArithProgSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨(b (Fin.last r)).1, (b (Fin.last r)).2,
      ∑ i : Fin r, t ^ i.1 * (b (Fin.castSucc i)).1, ⟨fun i ↦ b (Fin.castSucc i), rfl⟩, ?_⟩
    rw [Fin.sum_univ_castSucc]; simp [Nat.mul_comm]
  · rintro ⟨u, hu, _, ⟨b₀, rfl⟩, rfl⟩
    exact ⟨Fin.snoc b₀ ⟨u, hu⟩, by rw [Fin.sum_univ_castSucc]; simp [Nat.mul_comm]⟩

/-- Diameter bound: every element of `blowupArithProgSet t k r` is at most
`(k - 1) * ∑ i ∈ Finset.range r, t ^ i`. -/
theorem le_of_mem_blowupArithProgSet {t k r x : ℕ}
    (hx : x ∈ blowupArithProgSet t k r) :
    x ≤ (k - 1) * ∑ i ∈ Finset.range r, t ^ i := by
  obtain ⟨b, rfl⟩ := mem_blowupArithProgSet.mp hx
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ t ^ j) r, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Nat.mul_comm (k - 1)]
  exact Nat.mul_le_mul_left (t ^ i.1) (by have := (b i).2; omega)

private theorem geom_sum_pred_mul_add_one {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    (t - 1) * (∑ i ∈ Finset.range r, t ^ i) + 1 = t ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.add_right_comm, ih, pow_succ]
    have hmul : t ^ r + (t - 1) * t ^ r = (1 + (t - 1)) * t ^ r := by ring
    rw [hmul, show 1 + (t - 1) = t by omega, Nat.mul_comm]

private theorem sum_pow_mul_lt_pow {t k : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) {r : ℕ}
    (b : Fin r → Fin k) :
    ∑ i : Fin r, t ^ i.1 * (b i).1 < t ^ r := by
  have hle := le_of_mem_blowupArithProgSet ((mem_blowupArithProgSet (t := t)).mpr ⟨b, rfl⟩)
  have hle2 : (k - 1) * ∑ i ∈ Finset.range r, t ^ i ≤ (t - 1) * ∑ i ∈ Finset.range r, t ^ i :=
    Nat.mul_le_mul_right _ (by omega)
  have hgeom := geom_sum_pred_mul_add_one (le_trans hk hkt) r
  omega

/-- Base-`t` uniqueness gives `(blowupArithProgSet t k r).card = k ^ r` whenever `k ≤ t`. -/
theorem card_blowupArithProgSet {t k : ℕ} (hkt : k ≤ t) (r : ℕ) :
    (blowupArithProgSet t k r).card = k ^ r := by
  by_cases hk0 : k = 0
  · subst hk0
    cases r with
    | zero => simp
    | succ r =>
      suffices blowupArithProgSet t 0 (r + 1) = ∅ by simp [this]
      ext x; simp only [mem_blowupArithProgSet, Finset.notMem_empty, iff_false]
      exact fun ⟨b, _⟩ ↦ Fin.elim0 (b 0)
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  rw [blowupArithProgSet_def, Finset.card_image_of_injective]
  · simp
  · induction r with
    | zero => exact fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i
    | succ r ih =>
      intro b₁ b₂ heq
      dsimp only at heq
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at heq
      have hlt₁ := sum_pow_mul_lt_pow hk hkt (fun i ↦ b₁ (Fin.castSucc i))
      have hlt₂ := sum_pow_mul_lt_pow hk hkt (fun i ↦ b₂ (Fin.castSucc i))
      have hlast_val : (b₁ (Fin.last r)).1 = (b₂ (Fin.last r)).1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h2 := Nat.mul_le_mul_left (t ^ r) (show (b₁ (Fin.last r)).1 + 1 ≤ _ from hlt)
          rw [Nat.mul_add, Nat.mul_one] at h2; omega
        · have h2 := Nat.mul_le_mul_left (t ^ r) (show (b₂ (Fin.last r)).1 + 1 ≤ _ from hgt)
          rw [Nat.mul_add, Nat.mul_one] at h2; omega
      have hsum_eq : ∑ i : Fin r, t ^ i.1 * (b₁ (Fin.castSucc i)).1 =
          ∑ i : Fin r, t ^ i.1 * (b₂ (Fin.castSucc i)).1 := by
        rw [hlast_val] at heq
        exact Nat.add_right_cancel heq
      have hinit := ih hsum_eq
      exact funext (Fin.lastCases (Fin.ext hlast_val) (fun j ↦ congrFun hinit j))

/-- Shifting `blowupArithProgSet t k r` upward by `1` embeds it into `Finset.Icc 1 N` whenever
`(k - 1) * (∑ i ∈ Finset.range r, t ^ i) + 1 ≤ N`. -/
theorem blowupArithProgSet_shift_subset_Icc {t k r N : ℕ}
    (hN : (k - 1) * (∑ i ∈ Finset.range r, t ^ i) + 1 ≤ N) :
    (blowupArithProgSet t k r).image (· + 1) ⊆ Finset.Icc 1 N := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hx_le := le_of_mem_blowupArithProgSet hx
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private def retractColor {r : ℕ} (hr : 1 ≤ r) (i₀ j : Fin (r + 1)) : Fin r :=
  if _ : j.1 < i₀.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩

private def liftColor {r : ℕ} (i₀ : Fin (r + 1)) (m : Fin r) : Fin (r + 1) :=
  if m.1 < i₀.1 then ⟨m.1, by omega⟩ else ⟨m.1 + 1, by omega⟩

private theorem liftColor_retractColor {r : ℕ} (hr : 1 ≤ r) {i₀ j : Fin (r + 1)}
    (hj : j ≠ i₀) :
    liftColor i₀ (retractColor hr i₀ j) = j := by
  apply Fin.ext
  have hjne : j.1 ≠ i₀.1 := fun h ↦ hj (Fin.ext h)
  by_cases hlt : j.1 < i₀.1 <;> simp [liftColor, retractColor, hlt]
  split_ifs <;> simp <;> omega

private theorem hasMonoApproxArithProg_blowup_aux {t k : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t)
    {ε : ℝ} (hε₀ : 0 < ε) (htε : (k : ℝ) ≤ ε * (t : ℝ)) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ c : ℕ → Fin r,
      HasMonoApproxArithProg ε k r (blowupArithProgSet t k r) c
  | 0, hr, _ => absurd hr (by omega)
  | 1, _, c => by
    have hB1 : blowupArithProgSet t k 1 = (Finset.range k).image (fun u ↦ 0 + u * 1) := by
      ext x; simp only [mem_blowupArithProgSet, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨b, h⟩ ↦ ⟨(b 0).1, (b 0).2, by simpa using h⟩,
        fun ⟨u, hu, h⟩ ↦ ⟨fun _ ↦ ⟨u, hu⟩, by simpa using h⟩⟩
    rw [hasMonoApproxArithProg_iff]
    refine ⟨0, blowupArithProgSet t k 1, Finset.Subset.refl _, ?_,
      fun x _ ↦ Subsingleton.elim (c x) 0⟩
    rw [hB1]; exact isApproxArithProg_of_arithProg hε₀ le_rfl
  | r + 2, _, c => by
    classical
    set r' := r + 1
    have hr' : 1 ≤ r' := by omega
    have ht2 : 2 ≤ t := le_trans hk hkt
    let B : Fin k → Finset ℕ := fun u ↦
      (blowupArithProgSet t k r').image (· + u.1 * t ^ r')
    have hB_sub : ∀ u : Fin k, B u ⊆ blowupArithProgSet t k (r' + 1) := fun u _ hz ↦ by
      rw [blowupArithProgSet_succ]
      exact Finset.mem_biUnion.mpr ⟨u.1, Finset.mem_range.mpr u.2, hz⟩
    by_cases homit : ∃ (u₀ : Fin k) (i₀ : Fin (r' + 1)), ∀ x ∈ B u₀, c x ≠ i₀
    · obtain ⟨u₀, i₀, homit⟩ := homit
      let c' : ℕ → Fin r' := fun y ↦ retractColor hr' i₀ (c (y + u₀.1 * t ^ r'))
      obtain ⟨m, Y, hYB, hYap, hYcol⟩ :=
        hasMonoApproxArithProg_iff.mp (hasMonoApproxArithProg_blowup_aux hk hkt hε₀ htε hr' c')
      rw [hasMonoApproxArithProg_iff]
      refine ⟨liftColor i₀ m, Y.image (· + u₀.1 * t ^ r'), ?_,
        hYap.image_add_right (u₀.1 * t ^ r'), ?_⟩
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact hB_sub u₀ (Finset.mem_image_of_mem _ (hYB hy))
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [← hYcol y hy]
        exact (liftColor_retractColor hr' (homit _ (Finset.mem_image_of_mem _ (hYB hy)))).symm
    · have hall : ∀ u : Fin k, ∃ x ∈ B u, c x = 0 := fun u ↦ by
        by_contra hno; exact homit ⟨u, 0, fun x hx hcx ↦ hno ⟨x, hx, hcx⟩⟩
      let xfn : Fin k → ℕ := fun u ↦ Classical.choose (hall u)
      have hxfn_mem : ∀ u : Fin k, xfn u ∈ B u := fun u ↦ (Classical.choose_spec (hall u)).1
      have hxfn_col : ∀ u : Fin k, c (xfn u) = 0 := fun u ↦ (Classical.choose_spec (hall u)).2
      let D : ℕ := (k - 1) * ∑ j ∈ Finset.range r', t ^ j
      have hD_lt_pow : D < t ^ r' := by
        have h1 : D ≤ (t - 1) * ∑ j ∈ Finset.range r', t ^ j :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 := geom_sum_pred_mul_add_one (by omega : 1 ≤ t) r'
        omega
      have hy_bound : ∀ u : Fin k, u.1 * t ^ r' ≤ xfn u ∧ xfn u ≤ D + u.1 * t ^ r' := by
        intro u
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hxfn_mem u)
        have hyD : y ≤ D := le_of_mem_blowupArithProgSet hy
        omega
      have hxfn_strict : StrictMono xfn := fun u v huv ↦ by
        have hu := (hy_bound u).2; have hv := (hy_bound v).1
        have hmul : (u.1 + 1) * t ^ r' ≤ v.1 * t ^ r' := Nat.mul_le_mul_right _ huv
        nlinarith
      let xEmb : Fin k ↪ ℕ := ⟨xfn, hxfn_strict.injective⟩
      rw [hasMonoApproxArithProg_iff]
      refine ⟨0, Finset.univ.map xEmb, ?_, ?_, ?_⟩
      · intro z hz; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz; exact hB_sub u (hxfn_mem u)
      · rw [isApproxArithProg_iff]
        refine ⟨xEmb, rfl, (D : ℝ) / 2, (t : ℝ) ^ r', by positivity, fun u ↦ ?_⟩
        have hlo : (u.1 : ℝ) * (t : ℝ) ^ r' ≤ (xfn u : ℝ) := by exact_mod_cast (hy_bound u).1
        have hhi : (xfn u : ℝ) ≤ (D : ℝ) + (u.1 : ℝ) * (t : ℝ) ^ r' := by
          exact_mod_cast (hy_bound u).2
        have habs_le : |(xfn u : ℝ) - ((D : ℝ) / 2 + (u.1 : ℝ) * (t : ℝ) ^ r')| ≤ (D : ℝ) / 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hsum_pos : (0 : ℝ) < ∑ j ∈ Finset.range r', (t : ℝ) ^ j := by
          rw [show r' = r + 1 from rfl, Finset.sum_range_succ']
          have hnn : (0 : ℝ) ≤ ∑ x ∈ Finset.range r, (t : ℝ) ^ (x + 1) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith [pow_zero (t : ℝ)]
        have hgeomR : ((t : ℝ) - 1) * (∑ j ∈ Finset.range r', (t : ℝ) ^ j) + 1 =
            (t : ℝ) ^ r' := by
          have hcast : (((t - 1) * (∑ j ∈ Finset.range r', t ^ j) + 1 : ℕ) : ℝ) =
              ((t ^ r' : ℕ) : ℝ) := by
            exact_mod_cast geom_sum_pred_mul_add_one (by omega : 1 ≤ t) r'
          push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hcast
          exact hcast
        have ht_sum : (t : ℝ) * (∑ j ∈ Finset.range r', (t : ℝ) ^ j) < 2 * (t : ℝ) ^ r' := by
          have ht2R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
          have hmul := mul_le_mul_of_nonneg_right (by linarith : (t : ℝ) ≤ 2 * ((t : ℝ) - 1))
            hsum_pos.le
          nlinarith
        have hDR : (D : ℝ) = ((k : ℝ) - 1) * ∑ j ∈ Finset.range r', (t : ℝ) ^ j := by
          simp only [D]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; rfl
        have h1 := mul_lt_mul_of_pos_right (by linarith : (k : ℝ) - 1 < ε * (t : ℝ)) hsum_pos
        have h2 := mul_lt_mul_of_pos_left ht_sum hε₀
        change |(xfn u : ℝ) - ((D : ℝ) / 2 + (u.1 : ℝ) * (t : ℝ) ^ r')| < ε * (t : ℝ) ^ r'
        linarith
      · intro z hz; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz; exact hxfn_col u

/-- Every `r`-coloring of the `r`-iterated blow-up `blowupArithProgSet ⌈k / ε⌉₊ k r` contains
a monochromatic `AP_k(ε)` whenever `1 ≤ r`, `1 ≤ k`, and `0 < ε ≤ 1`. -/
theorem hasMonoApproxArithProg_blowupArithProgSet {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (c : ℕ → Fin r) :
    HasMonoApproxArithProg ε k r (blowupArithProgSet (Nat.ceil ((k : ℝ) / ε)) k r) c := by
  set t := Nat.ceil ((k : ℝ) / ε)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [hasMonoApproxArithProg_iff]
    have h0mem : 0 ∈ blowupArithProgSet t 1 r :=
      mem_blowupArithProgSet.mpr ⟨fun _ ↦ ⟨0, by omega⟩, by simp⟩
    refine ⟨c 0, {0}, Finset.singleton_subset_iff.mpr h0mem,
      isApproxArithProg_singleton hε₀ 0, fun x hx ↦ ?_⟩
    rw [Finset.mem_singleton.mp hx]
  · have hdiv_ge : (k : ℝ) ≤ (k : ℝ) / ε := by
      rw [le_div_iff₀ hε₀]
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith
    have hkt : k ≤ t := by exact_mod_cast le_trans hdiv_ge (Nat.le_ceil _)
    have htε : (k : ℝ) ≤ ε * (t : ℝ) := by
      linarith [(div_le_iff₀ hε₀).mp (Nat.le_ceil ((k : ℝ) / ε))]
    exact hasMonoApproxArithProg_blowup_aux hk2 hkt hε₀ htε hr c

private theorem exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hneg : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_half_lt_two

/-- Explicit diameter upper bound `W_ε(k, r) ≤ (k - 1) * (∑_{i < r} ⌈k / ε⌉₊ ^ i) + 1` for
all `1 ≤ r`, `1 ≤ k`, and `0 < ε ≤ 1`. -/
theorem approxVanDerWaerden_le_diam_succ {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    approxVanDerWaerden ε k r ≤
      (k - 1) * (∑ i ∈ Finset.range r, (Nat.ceil ((k : ℝ) / ε)) ^ i) + 1 := by
  apply approxVanDerWaerden_le
  rw [isApproxArithProgRamsey_iff]
  intro c
  obtain ⟨i, Y, hYB, hYap, hYcol⟩ := hasMonoApproxArithProg_iff.mp
    (hasMonoApproxArithProg_blowupArithProgSet hr hk hε₀ hε₁ (fun x ↦ c (x + 1)))
  rw [hasMonoApproxArithProg_iff]
  refine ⟨i, Y.image (· + 1),
    (Finset.image_subset_image hYB).trans (blowupArithProgSet_shift_subset_Icc le_rfl),
    hYap.image_add_right 1, fun z hz ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  exact hYcol y hy

/-- Upper bound `W_ε(k, r) ≤ 2 * k ^ r / ε ^ (r - 1)` from the `r`-iterated blow-up
construction whenever `1 ≤ r`, `0 < ε ≤ 1 / 10`, and
`2 ^ r * r! * ε⁻¹ * (log (1 / (5 * ε))) ^ r ≤ k`. -/
theorem approxVanDerWaerden_upper_bound {r k : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 10)
    (hk : (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ *
      (Real.log (1 / (5 * ε))) ^ r ≤ (k : ℝ)) :
    (approxVanDerWaerden ε k r : ℝ) ≤ 2 * (k : ℝ) ^ r / ε ^ (r - 1) := by
  have h2le : (2 : ℝ) ≤ 1 / (5 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hlog_gt : (1 / 2 : ℝ) < Real.log (1 / (5 * ε)) :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) h2le)
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ r * (Real.log (1 / (5 * ε))) ^ r := by
    rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have hrfact : (r : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.self_le_factorial r
  have hr_eps_le_k : (r : ℝ) * ε⁻¹ ≤ (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hrfact (inv_nonneg.mpr hε₀.le)
    have h2 := mul_le_mul_of_nonneg_right hpow_ge
      (by positivity : 0 ≤ (Nat.factorial r : ℝ) * ε⁻¹)
    linarith
  have h10_le_k : (10 : ℝ) ≤ (k : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have heps10 : (10 : ℝ) ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε₀]; linarith
    nlinarith
  have hk10 : 10 ≤ k := by exact_mod_cast h10_le_k
  have hk1 : 1 ≤ k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set t := Nat.ceil ((k : ℝ) / ε)
  have hdiv_ge : (k : ℝ) ≤ (k : ℝ) / ε := by rw [le_div_iff₀ hε₀]; nlinarith
  have hkt : k ≤ t := by exact_mod_cast le_trans hdiv_ge (Nat.le_ceil _)
  have hW_diam := approxVanDerWaerden_le_diam_succ hr hk1 hε₀ (by linarith)
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hdiam_le : (k - 1) * (∑ i ∈ Finset.range (m + 1), t ^ i) + 1 ≤ k * t ^ m := by
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hle := Nat.add_le_add_right
      (Nat.mul_le_mul_right (∑ i ∈ Finset.range m, t ^ i) (by omega : k - 1 ≤ t - 1)) 1
    have hgeom := geom_sum_pred_mul_add_one (by omega : 1 ≤ t) m
    have hk_split : (k - 1) * t ^ m + t ^ m = k * t ^ m := by
      have : (k - 1) * t ^ m + 1 * t ^ m = (k - 1 + 1) * t ^ m := by ring
      simpa [show k - 1 + 1 = k by omega] using this
    omega
  have hW_le_R : (approxVanDerWaerden ε k (m + 1) : ℝ) ≤ (k : ℝ) * (t : ℝ) ^ m := by
    exact_mod_cast le_trans hW_diam hdiam_le
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | _
  · simp only [Nat.zero_add, Nat.sub_self, pow_zero, pow_one, div_one, mul_one] at hW_le_R ⊢
    linarith
  · simp only [Nat.add_sub_cancel]
    have ht_lt : (t : ℝ) ≤ ((k : ℝ) / ε) * (1 + ε / (k : ℝ)) := by
      have hceil : (t : ℝ) < (k : ℝ) / ε + 1 :=
        Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (k : ℝ) / ε)
      have hid : ((k : ℝ) / ε) * (1 + ε / (k : ℝ)) = (k : ℝ) / ε + 1 := by field_simp
      linarith
    have hpow_t : (t : ℝ) ^ m ≤ ((k : ℝ) / ε) ^ m * (1 + ε / (k : ℝ)) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) ht_lt m
    have hexp_bound : (1 + ε / (k : ℝ)) ^ m ≤ Real.exp ((m : ℝ) * (ε / (k : ℝ))) := by
      calc
        (1 + ε / (k : ℝ)) ^ m ≤ (Real.exp (ε / (k : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (ε / (k : ℝ))]) m
        _ = Real.exp ((m : ℝ) * (ε / (k : ℝ))) := by rw [← Real.exp_nat_mul]
    have hm_arg_le : (m : ℝ) * (ε / (k : ℝ)) ≤ 1 / 2 := by
      have hm_le_r : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hr_le_keps : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) * ε := by
        have h := mul_le_mul_of_nonneg_right hr_eps_le_k hε₀.le
        rwa [mul_assoc, inv_mul_cancel₀ hε₀.ne', mul_one] at h
      have hmul := mul_le_mul_of_nonneg_right (le_trans hm_le_r hr_le_keps)
        (by positivity : 0 ≤ ε / (k : ℝ))
      have hsq : ((k : ℝ) * ε) * (ε / (k : ℝ)) = ε ^ 2 := by field_simp
      rw [hsq] at hmul; nlinarith
    have hpow_lt_two : (1 + ε / (k : ℝ)) ^ m ≤ 2 :=
      le_trans hexp_bound (le_trans (Real.exp_le_exp.mpr hm_arg_le) exp_half_lt_two.le)
    calc
      (approxVanDerWaerden ε k (m + 1) : ℝ)
        ≤ (k : ℝ) * (t : ℝ) ^ m := hW_le_R
      _ ≤ (k : ℝ) * (((k : ℝ) / ε) ^ m * (1 + ε / (k : ℝ)) ^ m) :=
          mul_le_mul_of_nonneg_left hpow_t hkR_pos.le
      _ ≤ (k : ℝ) * (((k : ℝ) / ε) ^ m * 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_lt_two (by positivity)) hkR_pos.le
      _ = 2 * (k : ℝ) ^ (m + 1) / ε ^ m := by rw [div_pow, pow_succ]; ring

end BlowupUpperBound

section AlternateLabelingDefs

/-- An `(r - 1, 1; D)`-alternate labeling of `ℝ` is a periodic `±1`-labeling `χ : ℝ → ℤ`
with period `r * D` (`D > 0`) that assigns `+1` on `(i * r * D + m * D,
(i + (r - 1) / r) * r * D + m * D]` and `-1` on `((i + (r - 1) / r) * r * D + m * D,
(i + 1) * r * D + m * D]` for some integer shift `m : ℤ`. -/
def IsAlternateLabelingReal (r : ℕ) (D : ℝ) (χ : ℝ → ℤ) : Prop :=
  0 < D ∧ ∃ m : ℤ, ∀ x : ℝ,
    (∃ i : ℤ, (i : ℝ) * (r : ℝ) * D + (m : ℝ) * D < x ∧
      x ≤ ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D ∧ χ x = 1) ∨
    (∃ i : ℤ, ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D < x ∧
      x ≤ ((i : ℝ) + 1) * (r : ℝ) * D + (m : ℝ) * D ∧ χ x = -1)

/-- Definitional equality for `IsAlternateLabelingReal`. -/
theorem isAlternateLabelingReal_def (r : ℕ) (D : ℝ) (χ : ℝ → ℤ) :
    IsAlternateLabelingReal r D χ =
      (0 < D ∧ ∃ m : ℤ, ∀ x : ℝ,
        (∃ i : ℤ, (i : ℝ) * (r : ℝ) * D + (m : ℝ) * D < x ∧
          x ≤ ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D ∧ χ x = 1) ∨
        (∃ i : ℤ, ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D < x ∧
          x ≤ ((i : ℝ) + 1) * (r : ℝ) * D + (m : ℝ) * D ∧ χ x = -1)) := by rfl

/-- Characterization of `IsAlternateLabelingReal`. -/
@[simp, grind =]
theorem isAlternateLabelingReal_iff {r : ℕ} {D : ℝ} {χ : ℝ → ℤ} :
    IsAlternateLabelingReal r D χ ↔
      0 < D ∧ ∃ m : ℤ, ∀ x : ℝ,
        (∃ i : ℤ, (i : ℝ) * (r : ℝ) * D + (m : ℝ) * D < x ∧
          x ≤ ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D ∧ χ x = 1) ∨
        (∃ i : ℤ, ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D < x ∧
          x ≤ ((i : ℝ) + 1) * (r : ℝ) * D + (m : ℝ) * D ∧ χ x = -1) := by rfl

/-- Canonical `(r - 1, 1; D)`-alternate labeling of `ℝ` with integer shift `m : ℤ`. -/
noncomputable def alternateLabelingReal (r : ℕ) (D : ℝ) (m : ℤ) (x : ℝ) : ℤ :=
  let i : ℤ := ⌈(x - (m : ℝ) * D) / ((r : ℝ) * D)⌉ - 1
  if x ≤ ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D then 1 else -1

/-- Definitional equality for `alternateLabelingReal`. -/
theorem alternateLabelingReal_def (r : ℕ) (D : ℝ) (m : ℤ) (x : ℝ) :
    alternateLabelingReal r D m x =
      (let i : ℤ := ⌈(x - (m : ℝ) * D) / ((r : ℝ) * D)⌉ - 1
       if x ≤ ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D
       then 1 else -1) := by rfl

/-- The explicit function `alternateLabelingReal r D m` is an `(r - 1, 1; D)`-alternate
labeling of `ℝ` whenever `1 ≤ r` and `0 < D`. -/
theorem isAlternateLabelingReal_alternateLabelingReal {r : ℕ} (hr : 1 ≤ r) {D : ℝ}
    (hD : 0 < D) (m : ℤ) :
    IsAlternateLabelingReal r D (alternateLabelingReal r D m) := by
  rw [isAlternateLabelingReal_iff]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hP : 0 < (r : ℝ) * D := mul_pos hr_pos hD
  refine ⟨hD, m, fun x ↦ ?_⟩
  set z : ℝ := (x - (m : ℝ) * D) / ((r : ℝ) * D)
  set i : ℤ := ⌈z⌉ - 1
  have hi_lt : (i : ℝ) < z := by
    have h := Int.ceil_lt_add_one z
    simp only [i, Int.cast_sub, Int.cast_one]; linarith
  have hz_le : z ≤ (i : ℝ) + 1 := by
    have h := Int.le_ceil z
    simp only [i, Int.cast_sub, Int.cast_one]; linarith
  have hx_gt : (i : ℝ) * (r : ℝ) * D + (m : ℝ) * D < x := by
    linarith [(lt_div_iff₀ hP).mp hi_lt]
  have hx_le : x ≤ ((i : ℝ) + 1) * (r : ℝ) * D + (m : ℝ) * D := by
    linarith [(div_le_iff₀ hP).mp hz_le]
  rw [alternateLabelingReal_def]
  change _ ∨ _
  by_cases hcond : x ≤ ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D
  · left
    refine ⟨i, hx_gt, hcond, ?_⟩
    simp only [z, i] at hcond ⊢
    exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
  · right
    refine ⟨i, lt_of_not_ge hcond, hx_le, ?_⟩
    simp only [z, i] at hcond ⊢
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond

private theorem ceil_sub_one_eq_of_mem_period {r : ℕ} (hr : 1 ≤ r) {D : ℝ} (hD : 0 < D)
    (m i : ℤ) {x : ℝ}
    (hlo : (i : ℝ) * (r : ℝ) * D + (m : ℝ) * D < x)
    (hhi : x ≤ ((i : ℝ) + 1) * (r : ℝ) * D + (m : ℝ) * D) :
    ⌈(x - (m : ℝ) * D) / ((r : ℝ) * D)⌉ - 1 = i := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hP : 0 < (r : ℝ) * D := mul_pos hr_pos hD
  set z := (x - (m : ℝ) * D) / ((r : ℝ) * D)
  have hz_gt : (i : ℝ) < z := (lt_div_iff₀ hP).mpr (by linarith)
  have hz_le : z ≤ (i : ℝ) + 1 := (div_le_iff₀ hP).mpr (by linarith)
  have hlt : i < ⌈z⌉ := by exact_mod_cast lt_of_lt_of_le hz_gt (Int.le_ceil z)
  have hceil_le : ⌈z⌉ ≤ i + 1 := Int.ceil_le.mpr (by push_cast; exact hz_le)
  omega

private theorem alternateLabelingReal_eq_one_of_mem {r : ℕ} (hr : 1 ≤ r) {D : ℝ} (hD : 0 < D)
    (m i : ℤ) {x : ℝ}
    (hlo : (i : ℝ) * (r : ℝ) * D + (m : ℝ) * D < x)
    (hhi : x ≤ ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D) :
    alternateLabelingReal r D m x = 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsub_le : ((r : ℝ) - 1) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_right (add_le_add_left hsub_le (i : ℝ))
    (mul_pos hr_pos hD).le
  have hhi1 : x ≤ ((i : ℝ) + 1) * (r : ℝ) * D + (m : ℝ) * D := by linarith
  rw [alternateLabelingReal_def]; dsimp only
  rw [ceil_sub_one_eq_of_mem_period hr hD m i hlo hhi1]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hhi h

private theorem alternateLabelingReal_eq_neg_one_of_mem {r : ℕ} (hr : 1 ≤ r) {D : ℝ}
    (hD : 0 < D) (m i : ℤ) {x : ℝ}
    (hlo : ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * D + (m : ℝ) * D < x)
    (hhi : x ≤ ((i : ℝ) + 1) * (r : ℝ) * D + (m : ℝ) * D) :
    alternateLabelingReal r D m x = -1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnn : 0 ≤ ((r : ℝ) - 1) / (r : ℝ) := div_nonneg (by linarith) hr_pos.le
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith : (i : ℝ) ≤ (i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) (mul_pos hr_pos hD).le
  have hlo0 : (i : ℝ) * (r : ℝ) * D + (m : ℝ) * D < x := by linarith
  rw [alternateLabelingReal_def]; dsimp only
  rw [ceil_sub_one_eq_of_mem_period hr hD m i hlo0 hhi]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlo)

/-- The `i`-th discrete `D`-block `[i * D + 1, (i + 1) * D]` of length `D`. -/
def dBlock (D i : ℕ) : Finset ℕ :=
  Finset.Icc (i * D + 1) ((i + 1) * D)

/-- Definitional equality for `dBlock`. -/
theorem dBlock_def (D i : ℕ) :
    dBlock D i = Finset.Icc (i * D + 1) ((i + 1) * D) := by rfl

/-- Membership characterization for `dBlock`. -/
@[simp, grind =]
theorem mem_dBlock {D i x : ℕ} :
    x ∈ dBlock D i ↔ i * D + 1 ≤ x ∧ x ≤ (i + 1) * D := by
  rw [dBlock_def, Finset.mem_Icc]

/-- Every `D`-block `dBlock D i` has cardinality `D`. -/
@[simp]
theorem card_dBlock (D i : ℕ) : (dBlock D i).card = D := by
  rw [dBlock_def, Nat.card_Icc, Nat.succ_mul]; omega

/-- Distinct `D`-blocks are pairwise disjoint. -/
theorem disjoint_dBlock {D i j : ℕ} (hij : i ≠ j) :
    Disjoint (dBlock D i) (dBlock D j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_dBlock] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : (i + 1) * D ≤ j * D := Nat.mul_le_mul_right D hlt
    omega
  · have : (j + 1) * D ≤ i * D := Nat.mul_le_mul_right D hgt
    omega

/-- For `i < n`, `dBlock D i` is contained in `Finset.Icc 1 (n * D)`. -/
theorem dBlock_subset_Icc {D n i : ℕ} (hi : i < n) :
    dBlock D i ⊆ Finset.Icc 1 (n * D) := by
  intro x hx
  rw [mem_dBlock] at hx
  have : (i + 1) * D ≤ n * D := Nat.mul_le_mul_right D hi
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The first `n` discrete `D`-blocks partition `Finset.Icc 1 (n * D)`. -/
theorem biUnion_dBlock (D n : ℕ) :
    (Finset.range n).biUnion (dBlock D) = Finset.Icc 1 (n * D) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_dBlock, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, hlo, hhi⟩
    have : (i + 1) * D ≤ n * D := Nat.mul_le_mul_right D hi
    omega
  · rintro ⟨hx1, hxn⟩
    have hD : 1 ≤ D := by
      by_contra h0
      have hD0 : D = 0 := by omega
      subst hD0
      omega
    have hdiv := Nat.div_add_mod (x - 1) D
    rw [Nat.mul_comm] at hdiv
    have hmod := Nat.mod_lt (x - 1) hD
    refine ⟨(x - 1) / D, (Nat.div_lt_iff_lt_mul hD).mpr (by omega), by omega, ?_⟩
    rw [Nat.succ_mul]; omega

/-- An `(r - 1, 1; D)`-alternate labeling of the discrete interval `[1, r * t * D]` is the
restriction of an `(r - 1, 1; D)`-alternate labeling of `ℝ` to `Finset.Icc 1 (r * t * D)`. -/
def IsAlternateLabelingNat (r t D : ℕ) (χ' : ℕ → ℤ) : Prop :=
  ∃ χ : ℝ → ℤ, IsAlternateLabelingReal r (D : ℝ) χ ∧
    ∀ x ∈ Finset.Icc 1 (r * t * D), χ' x = χ (x : ℝ)

/-- Definitional equality for `IsAlternateLabelingNat`. -/
theorem isAlternateLabelingNat_def (r t D : ℕ) (χ' : ℕ → ℤ) :
    IsAlternateLabelingNat r t D χ' =
      (∃ χ : ℝ → ℤ, IsAlternateLabelingReal r (D : ℝ) χ ∧
        ∀ x ∈ Finset.Icc 1 (r * t * D), χ' x = χ (x : ℝ)) := by rfl

/-- Characterization of `IsAlternateLabelingNat`. -/
@[simp, grind =]
theorem isAlternateLabelingNat_iff {r t D : ℕ} {χ' : ℕ → ℤ} :
    IsAlternateLabelingNat r t D χ' ↔
      ∃ χ : ℝ → ℤ, IsAlternateLabelingReal r (D : ℝ) χ ∧
        ∀ x ∈ Finset.Icc 1 (r * t * D), χ' x = χ (x : ℝ) := by rfl

/-- Every periodic block coloring of `[1, r * t * D]` that assigns `-1` on `dBlock D (u * r + v)`
when `v = v₀` and `+1` when `v ≠ v₀` (`u < t`, `v : Fin r`) is an `(r - 1, 1; D)`-alternate
labeling of `[1, r * t * D]`. -/
theorem isAlternateLabelingNat_of_block_pattern {r t D : ℕ} (hr : 1 ≤ r) (hD : 1 ≤ D)
    (v₀ : Fin r) (χ' : ℕ → ℤ)
    (hχ' : ∀ u < t, ∀ v : Fin r, ∀ x ∈ dBlock D (u * r + v.1),
      χ' x = if v = v₀ then -1 else 1) :
    IsAlternateLabelingNat r t D χ' := by
  rw [isAlternateLabelingNat_iff]
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let m : ℤ := (v₀.1 : ℤ) + 1
  refine ⟨alternateLabelingReal r (D : ℝ) m,
    isAlternateLabelingReal_alternateLabelingReal hr hD_pos m, fun x hx ↦ ?_⟩
  rw [← biUnion_dBlock D (r * t), Finset.mem_biUnion] at hx
  obtain ⟨k, hk_mem, hxk⟩ := hx
  have hk_lt : k < t * r := by have := Finset.mem_range.mp hk_mem; nlinarith
  let u : ℕ := k / r
  let v : Fin r := ⟨k % r, Nat.mod_lt k hr⟩
  have hu_lt : u < t := (Nat.div_lt_iff_lt_mul hr).mpr hk_lt
  have hk_eq : u * r + v.1 = k := by
    have hdiv := Nat.div_add_mod k r; dsimp only [u, v]; nlinarith
  rw [← hk_eq] at hxk
  rw [hχ' u hu_lt v x hxk]
  obtain ⟨hx_lo, hx_hi⟩ := mem_dBlock.mp hxk
  have hxR_lo : ((u * r + v.1 : ℕ) : ℝ) * (D : ℝ) < (x : ℝ) := by
    have h1 : ((u * r + v.1 : ℕ) : ℝ) * (D : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx_lo
    linarith
  have hxR_hi : (x : ℝ) ≤ ((u * r + v.1 + 1 : ℕ) : ℝ) * (D : ℝ) := by exact_mod_cast hx_hi
  by_cases hv : v = v₀
  · subst hv
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; symm
    refine alternateLabelingReal_eq_neg_one_of_mem hr hD_pos m ((u : ℤ) - 1) ?_ ?_
    · have hid : ((((u : ℤ) - 1 : ℤ) : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * (D : ℝ) +
          (m : ℝ) * (D : ℝ) = ((u * r + v.1 : ℕ) : ℝ) * (D : ℝ) := by
        simp only [m]; push_cast; field_simp; ring
      linarith
    · have hid : ((((u : ℤ) - 1 : ℤ) : ℝ) + 1) * (r : ℝ) * (D : ℝ) + (m : ℝ) * (D : ℝ) =
          ((u * r + v.1 + 1 : ℕ) : ℝ) * (D : ℝ) := by simp only [m]; push_cast; ring
      linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]; symm
    rcases lt_or_gt_of_ne (fun h ↦ hv (Fin.ext h)) with hlt | hgt
    · refine alternateLabelingReal_eq_one_of_mem hr hD_pos m ((u : ℤ) - 1) ?_ ?_
      · have hv0_le : (v₀.1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast v₀.2
        have hv_nn : (0 : ℝ) ≤ (v.1 : ℝ) := by positivity
        have hle_left : (((u : ℤ) - 1 : ℤ) : ℝ) * (r : ℝ) * (D : ℝ) + (m : ℝ) * (D : ℝ) ≤
            ((u * r + v.1 : ℕ) : ℝ) * (D : ℝ) := by simp only [m]; push_cast; nlinarith
        linarith
      · have hv_le : (v.1 : ℝ) + 1 ≤ (v₀.1 : ℝ) := by exact_mod_cast hlt
        have hid : ((((u : ℤ) - 1 : ℤ) : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * (D : ℝ) +
            (m : ℝ) * (D : ℝ) = ((u : ℝ) * (r : ℝ) + (v₀.1 : ℝ)) * (D : ℝ) := by
          simp only [m]; push_cast; field_simp; ring
        rw [hid]; push_cast at hxR_hi; nlinarith
    · refine alternateLabelingReal_eq_one_of_mem hr hD_pos m (u : ℤ) ?_ ?_
      · have hv_ge : (v₀.1 : ℝ) + 1 ≤ (v.1 : ℝ) := by exact_mod_cast hgt
        have hle_left : ((u : ℤ) : ℝ) * (r : ℝ) * (D : ℝ) + (m : ℝ) * (D : ℝ) ≤
            ((u * r + v.1 : ℕ) : ℝ) * (D : ℝ) := by simp only [m]; push_cast; nlinarith
        linarith
      · have hv_lt : (v.1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast v.2
        have hv0_nn : (0 : ℝ) ≤ (v₀.1 : ℝ) := by positivity
        have hid : (((u : ℤ) : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * (D : ℝ) +
            (m : ℝ) * (D : ℝ) = ((u : ℝ) * (r : ℝ) + (r : ℝ) + (v₀.1 : ℝ)) * (D : ℝ) := by
          simp only [m]; push_cast; field_simp; ring
        rw [hid]; push_cast at hxR_hi; nlinarith

end AlternateLabelingDefs

section TransversalLengthBound

private theorem exists_mul_sub_int_mem_band {r : ℕ} (hr : 2 ≤ r) {δ β : ℝ}
    (hδ_non_res : ∀ (i : ℤ) (q : ℕ), 1 ≤ q → q ≤ r →
      ¬ ((i : ℝ) - δ < (q : ℝ) * β ∧ (q : ℝ) * β < (i : ℝ) + δ)) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ r ∧
      ∃ b : ℤ, δ ≤ |(s : ℝ) * β - (b : ℝ)| ∧
        |(s : ℝ) * β - (b : ℝ)| ≤ 1 / ((r : ℝ) + 1) := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  suffices hclose : ∃ s : ℕ, 1 ≤ s ∧ s ≤ r ∧
      ∃ b : ℤ, |(s : ℝ) * β - (b : ℝ)| ≤ 1 / ((r : ℝ) + 1) by
    obtain ⟨s, hs1, hsr, b, hb⟩ := hclose
    refine ⟨s, hs1, hsr, b, ?_, hb⟩
    by_contra hlt
    obtain ⟨h1, h2⟩ := abs_lt.mp (lt_of_not_ge hlt)
    exact hδ_non_res b s hs1 hsr ⟨by linarith, by linarith⟩
  let f : Fin r → ℝ := fun u ↦
    ((u.1 + 1 : ℕ) : ℝ) * β - (⌊((u.1 + 1 : ℕ) : ℝ) * β⌋ : ℝ)
  have hf_nn : ∀ u : Fin r, 0 ≤ f u := fun u ↦ sub_nonneg.mpr (Int.floor_le _)
  have hf_lt1 : ∀ u : Fin r, f u < 1 := fun u ↦ by
    dsimp only [f]; linarith [Int.lt_floor_add_one (((u.1 + 1 : ℕ) : ℝ) * β)]
  by_cases houter :
      ∃ u : Fin r, f u ≤ 1 / ((r : ℝ) + 1) ∨ (r : ℝ) / ((r : ℝ) + 1) ≤ f u
  · obtain ⟨u, hu | hu⟩ := houter
    · exact ⟨u.1 + 1, by omega, by omega, ⌊((u.1 + 1 : ℕ) : ℝ) * β⌋,
        by rwa [abs_of_nonneg (hf_nn u)]⟩
    · refine ⟨u.1 + 1, by omega, by omega, ⌊((u.1 + 1 : ℕ) : ℝ) * β⌋ + 1, ?_⟩
      have hdiff : ((u.1 + 1 : ℕ) : ℝ) * β - ((⌊((u.1 + 1 : ℕ) : ℝ) * β⌋ + 1 : ℤ) : ℝ) =
          f u - 1 := by dsimp only [f]; push_cast; ring
      rw [hdiff, abs_of_neg (by linarith [hf_lt1 u])]
      have hid : 1 - (r : ℝ) / ((r : ℝ) + 1) = 1 / ((r : ℝ) + 1) := by field_simp; ring
      linarith
  · have hinner : ∀ u : Fin r,
        1 < ((r : ℝ) + 1) * f u ∧ ((r : ℝ) + 1) * f u < (r : ℝ) := fun u ↦ by
      obtain ⟨h1, h2⟩ := not_or.mp (fun h ↦ houter ⟨u, h⟩)
      exact ⟨by linarith [(div_lt_iff₀ hr1_pos).mp (lt_of_not_ge h1)],
        by linarith [(lt_div_iff₀ hr1_pos).mp (lt_of_not_ge h2)]⟩
    let jfn : Fin r → ℤ := fun u ↦ ⌊((r : ℝ) + 1) * f u⌋
    have hj_bounds : ∀ u : Fin r, 1 ≤ jfn u ∧ jfn u ≤ (r : ℤ) - 1 := fun u ↦ by
      have h1 : (1 : ℤ) ≤ jfn u := Int.le_floor.mpr (by push_cast; linarith [(hinner u).1])
      have h2 : jfn u < (r : ℤ) := by
        by_contra hge
        have hr_le : (r : ℝ) ≤ (jfn u : ℝ) := by exact_mod_cast le_of_not_gt hge
        linarith [Int.floor_le (((r : ℝ) + 1) * f u), (hinner u).2]
      exact ⟨h1, by omega⟩
    let box : Fin r → Fin (r - 1) := fun u ↦ ⟨(jfn u - 1).toNat, by have := hj_bounds u; omega⟩
    have hcard_lt : Fintype.card (Fin (r - 1)) < Fintype.card (Fin r) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨u₁, u₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
    have hj_eq : jfn u₁ = jfn u₂ := by
      have hval : (jfn u₁ - 1).toNat = (jfn u₂ - 1).toNat := congrArg Fin.val hbox
      have := (hj_bounds u₁).1; have := (hj_bounds u₂).1; omega
    have hdiff_lt : |f u₂ - f u₁| ≤ 1 / ((r : ℝ) + 1) := by
      have hlo₁ : (jfn u₁ : ℝ) ≤ ((r : ℝ) + 1) * f u₁ := Int.floor_le _
      have hhi₁ : ((r : ℝ) + 1) * f u₁ < (jfn u₁ : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo₂ : (jfn u₁ : ℝ) ≤ ((r : ℝ) + 1) * f u₂ := by rw [hj_eq]; exact Int.floor_le _
      have hhi₂ : ((r : ℝ) + 1) * f u₂ < (jfn u₁ : ℝ) + 1 := by
        rw [hj_eq]; exact Int.lt_floor_add_one _
      rw [abs_le]
      refine ⟨?_, (le_div_iff₀ hr1_pos).mpr (by linarith)⟩
      have hneg : -(f u₂ - f u₁) ≤ 1 / ((r : ℝ) + 1) := (le_div_iff₀ hr1_pos).mpr (by linarith)
      linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨u₂.1 - u₁.1, by omega, by omega,
        ⌊((u₂.1 + 1 : ℕ) : ℝ) * β⌋ - ⌊((u₁.1 + 1 : ℕ) : ℝ) * β⌋, ?_⟩
      have hid : ((u₂.1 - u₁.1 : ℕ) : ℝ) * β -
          ((⌊((u₂.1 + 1 : ℕ) : ℝ) * β⌋ - ⌊((u₁.1 + 1 : ℕ) : ℝ) * β⌋ : ℤ) : ℝ) = f u₂ - f u₁ := by
        dsimp only [f]; rw [Nat.cast_sub hlt.le]; push_cast; ring
      rwa [hid]
    · refine ⟨u₁.1 - u₂.1, by omega, by omega,
        ⌊((u₁.1 + 1 : ℕ) : ℝ) * β⌋ - ⌊((u₂.1 + 1 : ℕ) : ℝ) * β⌋, ?_⟩
      have hid : ((u₁.1 - u₂.1 : ℕ) : ℝ) * β -
          ((⌊((u₁.1 + 1 : ℕ) : ℝ) * β⌋ - ⌊((u₂.1 + 1 : ℕ) : ℝ) * β⌋ : ℤ) : ℝ) =
            -(f u₂ - f u₁) := by
        dsimp only [f]; rw [Nat.cast_sub hgt.le]; push_cast; ring
      rw [hid, abs_neg]; exact hdiff_lt

private theorem step_span_lt_of_pos_step {r : ℕ} (hr : 2 ≤ r) {δ α γ : ℝ}
    (hδ : δ ≤ 1 / (2 * (r : ℝ) * ((r : ℝ) + 1)))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / ((r : ℝ) + 1)) {m : ℕ}
    (hp : ∀ j ≤ m, ∃ p : ℤ,
      (p : ℝ) - δ < α + (j : ℝ) * γ ∧
        α + (j : ℝ) * γ < (p : ℝ) + ((r : ℝ) - 1) / (r : ℝ) + δ) :
    (m : ℝ) * γ < ((r : ℝ) - 1) / (r : ℝ) + 2 * δ := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h2rδ : 2 * (r : ℝ) * δ ≤ 1 / ((r : ℝ) + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))
    have hid : 2 * (r : ℝ) * (1 / (2 * (r : ℝ) * ((r : ℝ) + 1))) = 1 / ((r : ℝ) + 1) := by
      field_simp
    linarith
  have h2δ_lt_inv_r : 2 * δ < 1 / (r : ℝ) := by
    rw [lt_div_iff₀ hr_pos]
    linarith [(div_lt_one hr1_pos).mpr (by linarith : (1 : ℝ) < (r : ℝ) + 1)]
  let pfn : (j : ℕ) → j ≤ m → ℤ := fun j hj ↦ Classical.choose (hp j hj)
  have hp_spec : ∀ (j : ℕ) (hj : j ≤ m),
      (pfn j hj : ℝ) - δ < α + (j : ℝ) * γ ∧
        α + (j : ℝ) * γ < (pfn j hj : ℝ) + ((r : ℝ) - 1) / (r : ℝ) + δ :=
    fun j hj ↦ Classical.choose_spec (hp j hj)
  have hfrac : ((r : ℝ) - 1) / (r : ℝ) = 1 - 1 / (r : ℝ) := by field_simp
  have hp_const : ∀ (j : ℕ) (hj : j ≤ m), pfn j hj = pfn 0 (Nat.zero_le m) := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj1
      have hj : j ≤ m := Nat.le_of_succ_le hj1
      suffices hstep : pfn (j + 1) hj1 = pfn j hj by rw [hstep, ih hj]
      have hA := hp_spec j hj; have hB := hp_spec (j + 1) hj1
      push_cast at hB
      have hge : pfn j hj ≤ pfn (j + 1) hj1 := by
        by_contra hlt_int
        have hle_R : (pfn (j + 1) hj1 : ℝ) + 1 ≤ (pfn j hj : ℝ) := by
          exact_mod_cast (show pfn (j + 1) hj1 + 1 ≤ pfn j hj by omega)
        linarith
      have hle : pfn (j + 1) hj1 ≤ pfn j hj := by
        by_contra hgt_int
        have hge_R : (pfn j hj : ℝ) + 1 ≤ (pfn (j + 1) hj1 : ℝ) := by
          exact_mod_cast (show pfn j hj + 1 ≤ pfn (j + 1) hj1 by omega)
        have hgap : 1 / (r : ℝ) - 2 * δ < γ := by linarith
        have hrgap : 1 - 2 * (r : ℝ) * δ < (r : ℝ) * γ := by
          have hid : (r : ℝ) * (1 / (r : ℝ) - 2 * δ) = 1 - 2 * (r : ℝ) * δ := by field_simp
          linarith [mul_lt_mul_of_pos_left hgap hr_pos]
        have hid1 : 1 - 1 / ((r : ℝ) + 1) = (r : ℝ) / ((r : ℝ) + 1) := by field_simp; ring
        have hmul_le := mul_le_mul_of_nonneg_left hγ_le hr_pos.le
        have hid2 : (r : ℝ) * (1 / ((r : ℝ) + 1)) = (r : ℝ) / ((r : ℝ) + 1) := by ring
        linarith
      omega
  have h0 := (hp_spec 0 (Nat.zero_le m)).1
  have hm_spec := (hp_spec m le_rfl).2
  rw [hp_const m le_rfl] at hm_spec
  simp only [Nat.cast_zero, zero_mul, add_zero] at h0
  linarith

/-- Any `+1`-monochromatic transversal of `⋃_{i < ℓ} B(a + i * d, δ * r * D)` under an
`(r - 1, 1; D)`-alternate labeling of `ℝ` has length `ℓ ≤ 3 * r / δ` whenever
`0 < δ ≤ 1 / (2 * r * (r + 1))` and `d` avoids `((i / q - δ) * r * D, (i / q + δ) * r * D)`
for all `i : ℤ` and `1 ≤ q ≤ r`. -/
theorem length_le_of_alternateLabeling_transversal {r : ℕ} (hr : 1 ≤ r) {D δ : ℝ}
    (hD : 0 < D) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / (2 * (r : ℝ) * ((r : ℝ) + 1)))
    {χ : ℝ → ℤ} (hχ : IsAlternateLabelingReal r D χ) {a d : ℝ} {ℓ : ℕ}
    (hd : ∀ (i : ℤ) (q : ℕ), 1 ≤ q → q ≤ r →
      ¬ (((i : ℝ) / (q : ℝ) - δ) * (r : ℝ) * D < d ∧
        d < ((i : ℝ) / (q : ℝ) + δ) * (r : ℝ) * D))
    (hx : ∃ x : Fin ℓ → ℝ, ∀ i : Fin ℓ,
      |x i - (a + (i.1 : ℝ) * d)| < δ * (r : ℝ) * D ∧ χ (x i) = 1) :
    (ℓ : ℝ) ≤ 3 * (r : ℝ) / δ := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hδ_le_quarter : δ ≤ 1 / 4 := le_trans hδ
    (one_div_le_one_div_of_le (by norm_num)
      (by nlinarith : (4 : ℝ) ≤ 2 * (r : ℝ) * ((r : ℝ) + 1)))
  by_cases hℓ_small : ℓ ≤ r
  · have hℓR : (ℓ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hℓ_small
    rw [le_div_iff₀ hδ₀]; nlinarith
  have hℓ_gt : r + 1 ≤ ℓ := by omega
  obtain ⟨_, m, hχ_spec⟩ := isAlternateLabelingReal_iff.mp hχ
  obtain ⟨x, hx_spec⟩ := hx
  rcases eq_or_lt_of_le hr with rfl | hr2'
  · exfalso
    have hx0 := hx_spec ⟨0, by omega⟩
    rcases hχ_spec (x ⟨0, by omega⟩) with ⟨_, hlo, hhi, _⟩ | ⟨_, _, _, hneg⟩
    · simp only [Nat.cast_one, sub_self, zero_div, add_zero] at hlo hhi; linarith
    · rw [hx0.2] at hneg; norm_num at hneg
  have hr2 : 2 ≤ r := hr2'
  set P : ℝ := (r : ℝ) * D
  have hP : 0 < P := mul_pos hr_pos hD
  set α : ℝ := (a - (m : ℝ) * D) / P
  set β : ℝ := d / P
  have hβ_avoid : ∀ (i : ℤ) (q : ℕ), 1 ≤ q → q ≤ r →
      ¬ ((i : ℝ) - δ < (q : ℝ) * β ∧ (q : ℝ) * β < (i : ℝ) + δ) := by
    intro i q hq1 hqr ⟨hlo, hhi⟩
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hlo' : (i : ℝ) / (q : ℝ) - δ < β := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_pos]; nlinarith
    have hhi' : β < (i : ℝ) / (q : ℝ) + δ := by
      have hid : (i : ℝ) / (q : ℝ) + δ = ((i : ℝ) + (q : ℝ) * δ) / (q : ℝ) := by field_simp
      rw [hid, lt_div_iff₀ hq_pos]; nlinarith
    have hidP : β * P = d := div_mul_cancel₀ d hP.ne'
    exact hd i q hq1 hqr ⟨by linarith [mul_lt_mul_of_pos_right hlo' hP],
      by linarith [mul_lt_mul_of_pos_right hhi' hP]⟩
  have hpts : ∀ n < ℓ, ∃ k : ℤ,
      (k : ℝ) - δ < α + (n : ℝ) * β ∧
        α + (n : ℝ) * β < (k : ℝ) + ((r : ℝ) - 1) / (r : ℝ) + δ := by
    intro n hn
    obtain ⟨hdist, hcol⟩ := hx_spec ⟨n, hn⟩
    rcases hχ_spec (x ⟨n, hn⟩) with ⟨k, hklo, hkhi, _⟩ | ⟨_, _, _, hneg⟩
    · obtain ⟨habs1, habs2⟩ := abs_lt.mp hdist
      have hid : (a - (m : ℝ) * D + (n : ℝ) * d) / P = α + (n : ℝ) * β := by
        dsimp only [α, β]; ring
      refine ⟨k, ?_, ?_⟩
      · rw [← hid, lt_div_iff₀ hP]; dsimp only [P] at habs2 ⊢; linarith
      · rw [← hid, div_lt_iff₀ hP]; dsimp only [P] at habs1 ⊢; linarith
    · rw [hcol] at hneg; norm_num at hneg
  obtain ⟨s, hs1, hsr, b, hγ_ge, hγ_le⟩ := exists_mul_sub_int_mem_band hr2 hβ_avoid
  set γ : ℝ := (s : ℝ) * β - (b : ℝ)
  set ℓ' : ℕ := (ℓ - 1) / s
  have hsub_pts : ∀ j ≤ ℓ', ∃ p : ℤ,
      (p : ℝ) - δ < α + (j : ℝ) * γ ∧
        α + (j : ℝ) * γ < (p : ℝ) + ((r : ℝ) - 1) / (r : ℝ) + δ := by
    intro j hj
    have hjs_lt : j * s < ℓ := by
      have h1 : j * s ≤ ℓ' * s := Nat.mul_le_mul_right s hj
      have h2 : ℓ' * s ≤ ℓ - 1 := Nat.div_mul_le_self (ℓ - 1) s
      omega
    obtain ⟨k, hklo, hkhi⟩ := hpts (j * s) hjs_lt
    have hid : α + ((j * s : ℕ) : ℝ) * β = α + (j : ℝ) * γ + (j : ℝ) * (b : ℝ) := by
      dsimp only [γ]; push_cast; ring
    exact ⟨k - (j : ℤ) * b, by push_cast; linarith, by push_cast; linarith⟩
  have hspan : (ℓ' : ℝ) * |γ| < ((r : ℝ) - 1) / (r : ℝ) + 2 * δ := by
    rcases le_or_gt 0 γ with hγ_nn | hγ_neg
    · rw [abs_of_nonneg hγ_nn] at hγ_ge hγ_le ⊢
      exact step_span_lt_of_pos_step hr2 hδ (lt_of_lt_of_le hδ₀ hγ_ge) hγ_le hsub_pts
    · rw [abs_of_neg hγ_neg] at hγ_ge hγ_le ⊢
      refine step_span_lt_of_pos_step hr2 hδ (by linarith) hγ_le (α := α + (ℓ' : ℝ) * γ) ?_
      intro j hj
      obtain ⟨p, hplo, hphi⟩ := hsub_pts (ℓ' - j) (Nat.sub_le ℓ' j)
      have hid : α + (ℓ' : ℝ) * γ + (j : ℝ) * (-γ) = α + ((ℓ' - j : ℕ) : ℝ) * γ := by
        rw [Nat.cast_sub hj]; ring
      exact ⟨p, by linarith, by linarith⟩
  have hℓ_le_2sℓ' : ℓ ≤ 2 * s * ℓ' := by
    have hdiv := Nat.div_add_mod (ℓ - 1) s
    have hmod := Nat.mod_lt (ℓ - 1) hs1
    have hq_pos : 1 ≤ ℓ' := (Nat.le_div_iff_mul_le hs1).mpr (by omega)
    have hs_le : s ≤ s * ℓ' := by simpa using Nat.mul_le_mul_left s hq_pos
    have h2 : 2 * s * ℓ' = s * ℓ' + s * ℓ' := by ring
    dsimp only [ℓ'] at hs_le h2 ⊢
    omega
  have hℓ_le_2rℓ' : (ℓ : ℝ) ≤ 2 * (r : ℝ) * (ℓ' : ℝ) := by
    exact_mod_cast le_trans hℓ_le_2sℓ' (Nat.mul_le_mul_right ℓ' (Nat.mul_le_mul_left 2 hsr))
  have hprod_lt : δ * (ℓ : ℝ) < 2 * ((r : ℝ) - 1) + 4 * (r : ℝ) * δ := by
    have h1 : (ℓ' : ℝ) * δ ≤ (ℓ' : ℝ) * |γ| := mul_le_mul_of_nonneg_left hγ_ge (by positivity)
    have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))
    have h2 : δ * (ℓ : ℝ) ≤ 2 * (r : ℝ) * ((ℓ' : ℝ) * δ) := by nlinarith
    have h3 := mul_lt_mul_of_pos_left hspan (by positivity : (0 : ℝ) < 2 * (r : ℝ))
    have hid : 2 * (r : ℝ) * (((r : ℝ) - 1) / (r : ℝ) + 2 * δ) =
        2 * ((r : ℝ) - 1) + 4 * (r : ℝ) * δ := by field_simp; ring
    linarith
  rw [le_div_iff₀ hδ₀]; nlinarith

end TransversalLengthBound

section SimpleLowerBound

private theorem dBlock_rem_ne_of_real_label_one {D r : ℕ} (hD : 1 ≤ D) (hr : 1 ≤ r)
    {χ : ℝ → ℤ} {m : ℤ}
    (hχ_spec : ∀ x : ℝ,
      (∃ i : ℤ, (i : ℝ) * (r : ℝ) * (D : ℝ) + (m : ℝ) * (D : ℝ) < x ∧
        x ≤ ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * (D : ℝ) + (m : ℝ) * (D : ℝ) ∧
          χ x = 1) ∨
      (∃ i : ℤ,
        ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * (D : ℝ) + (m : ℝ) * (D : ℝ) < x ∧
          x ≤ ((i : ℝ) + 1) * (r : ℝ) * (D : ℝ) + (m : ℝ) * (D : ℝ) ∧ χ x = -1))
    {k x : ℕ} (hxk : x ∈ dBlock D k) (hx1 : χ (x : ℝ) = 1) :
    ((k : ℤ) - m) % (r : ℤ) ≠ (r : ℤ) - 1 := by
  intro hrem
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let q : ℤ := ((k : ℤ) - m) / (r : ℤ)
  have hdiv : (k : ℤ) - m = (r : ℤ) * q + ((r : ℤ) - 1) := by
    have h := Int.mul_ediv_add_emod ((k : ℤ) - m) (r : ℤ)
    rw [hrem] at h; exact h.symm
  have hk_eq : (k : ℝ) = (q : ℝ) * (r : ℝ) + (m : ℝ) + ((r : ℝ) - 1) := by
    have hInt : (k : ℤ) = q * (r : ℤ) + m + ((r : ℤ) - 1) := by linarith
    have hR : ((k : ℤ) : ℝ) = ((q * (r : ℤ) + m + ((r : ℤ) - 1) : ℤ) : ℝ) := by
      exact_mod_cast hInt
    push_cast at hR; exact hR
  obtain ⟨hx_lo, hx_hi⟩ := mem_dBlock.mp hxk
  have hxR_lo : (k : ℝ) * (D : ℝ) < (x : ℝ) := by
    have h1 : (k : ℝ) * (D : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx_lo
    linarith
  have hxR_hi : (x : ℝ) ≤ ((k : ℝ) + 1) * (D : ℝ) := by exact_mod_cast hx_hi
  rcases hχ_spec (x : ℝ) with ⟨i, hilo, hihi, _⟩ | ⟨_, _, _, hneg⟩
  · have hid1 : ((i : ℝ) + ((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) * (D : ℝ) +
        (m : ℝ) * (D : ℝ) = ((i : ℝ) * (r : ℝ) + ((r : ℝ) - 1) + (m : ℝ)) * (D : ℝ) := by
      field_simp
    rw [hid1] at hihi
    have hq_lt_i : q < i := by
      have hR : (q : ℝ) < (i : ℝ) := by nlinarith
      exact_mod_cast hR
    have hi_lt_q1 : i < q + 1 := by
      have hR : ((i : ℤ) : ℝ) < ((q + 1 : ℤ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast hR
    omega
  · rw [hx1] at hneg; norm_num at hneg

/-- In any `(r - 1, 1; D)`-alternate labeling of `[1, r * t * D]` with `2 ≤ r`, `1 ≤ t`,
`1 ≤ D`, `t * (r + 1) + 2 ≤ ℓ`, and `0 < ε < 1 / (2 * r)`, every `+1`-monochromatic
`AP_ℓ(ε)` subset `X ⊆ [1, r * t * D]` meets some `D`-block `dBlock D i` (`i < r * t`) in at
least `ℓ / (r - 1)` elements. -/
theorem exists_dBlock_inter_card_ge {D r t ℓ : ℕ} (hD : 1 ≤ D) (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hℓ : t * (r + 1) + 2 ≤ ℓ) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / (2 * (r : ℝ)))
    {χ' : ℕ → ℤ} (hχ' : IsAlternateLabelingNat r t D χ') {X : Finset ℕ}
    (hX_sub : X ⊆ Finset.Icc 1 (r * t * D)) (hX_ap : IsApproxArithProg ε ℓ X)
    (hX_mono : ∀ x ∈ X, χ' x = 1) :
    ∃ i < r * t, (ℓ : ℝ) / ((r : ℝ) - 1) ≤ ((X ∩ dBlock D i).card : ℝ) := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hε_qtr : ε < 1 / 4 := lt_of_lt_of_le hε
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  obtain ⟨x, hx_map, a, d, hd, hdist⟩ := isApproxArithProg_iff.mp hX_ap
  obtain ⟨hmono, hstep⟩ := isApproxArithProg_strictMono_of_le_half (by linarith) hd hdist
  have hℓ_ge5 : 5 ≤ ℓ := by nlinarith
  have hx_mem_X : ∀ j : Fin ℓ, x j ∈ X :=
    fun j ↦ hx_map ▸ Finset.mem_map_of_mem x (Finset.mem_univ j)
  have hx_Icc : ∀ j : Fin ℓ, 1 ≤ x j ∧ x j ≤ r * t * D :=
    fun j ↦ Finset.mem_Icc.mp (hX_sub (hx_mem_X j))
  have hd_lt : d < (r : ℝ) * (D : ℝ) / ((r : ℝ) + 1) := by
    have h0 := abs_lt.mp (hdist ⟨0, by omega⟩)
    have hlast := abs_lt.mp (hdist ⟨ℓ - 1, by omega⟩)
    simp only [Nat.cast_zero, zero_mul, add_zero,
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h0 hlast
    have hx0_ge : (1 : ℝ) ≤ (x ⟨0, by omega⟩ : ℝ) := by exact_mod_cast (hx_Icc ⟨0, by omega⟩).1
    have hxlast_le : (x ⟨ℓ - 1, by omega⟩ : ℝ) ≤ (r : ℝ) * (t : ℝ) * (D : ℝ) := by
      exact_mod_cast (hx_Icc ⟨ℓ - 1, by omega⟩).2
    have hℓ_bound : (t : ℝ) * ((r : ℝ) + 1) ≤ (ℓ : ℝ) - 2 := by
      have hR : ((t * (r + 1) + 2 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      push_cast at hR; linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hstep_lt_D : ∀ (j : ℕ) (hj : j + 1 < ℓ), x ⟨j + 1, hj⟩ < x ⟨j, by omega⟩ + D := by
    intro j hj
    have h2ε : 1 + 2 * ε < ((r : ℝ) + 1) / (r : ℝ) := by
      have hid1 : 2 * (1 / (2 * (r : ℝ))) = 1 / (r : ℝ) := by field_simp
      have hid2 : 1 + 1 / (r : ℝ) = ((r : ℝ) + 1) / (r : ℝ) := by field_simp
      linarith [mul_lt_mul_of_pos_left hε (by norm_num : (0 : ℝ) < 2)]
    have h1 := mul_lt_mul_of_pos_right h2ε hd
    have h2 := mul_lt_mul_of_pos_left hd_lt (by positivity : 0 < ((r : ℝ) + 1) / (r : ℝ))
    have hid : (((r : ℝ) + 1) / (r : ℝ)) * ((r : ℝ) * (D : ℝ) / ((r : ℝ) + 1)) = (D : ℝ) := by
      field_simp
    have hltR : (x ⟨j + 1, hj⟩ : ℝ) < (x ⟨j, by omega⟩ : ℝ) + (D : ℝ) := by
      linarith [(hstep j hj).2]
    exact_mod_cast hltR
  obtain ⟨χ, hχ_real, hχ_eq⟩ := isAlternateLabelingNat_iff.mp hχ'
  obtain ⟨_, m, hχ_spec⟩ := isAlternateLabelingReal_iff.mp hχ_real
  let blk : ℕ → ℕ := fun z ↦ (z - 1) / D
  have hmem_blk : ∀ z ∈ X, z ∈ dBlock D (blk z) ∧ blk z < r * t := by
    intro z hz
    obtain ⟨hz1, hzN⟩ := Finset.mem_Icc.mp (hX_sub hz)
    have hdiv := Nat.div_add_mod (z - 1) D; rw [Nat.mul_comm] at hdiv
    have hmod := Nat.mod_lt (z - 1) hD
    refine ⟨mem_dBlock.mpr ⟨by dsimp only [blk]; omega,
      by dsimp only [blk]; rw [Nat.succ_mul]; omega⟩,
      (Nat.div_lt_iff_lt_mul hD).mpr (by omega)⟩
  have hrem_ne : ∀ z ∈ X, (((blk z : ℤ) - m) % (r : ℤ)) ≠ (r : ℤ) - 1 := fun z hz ↦
    dBlock_rem_ne_of_real_label_one hD hr1 hχ_spec (hmem_blk z hz).1
      (by rw [← hχ_eq z (hX_sub hz)]; exact hX_mono z hz)
  let quotOf : ℕ → ℤ := fun k ↦ ((k : ℤ) - m) / (r : ℤ)
  have hquot_const : ∀ (j : ℕ) (hj : j < ℓ),
      quotOf (blk (x ⟨j, hj⟩)) = quotOf (blk (x ⟨0, by omega⟩)) := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj1
      have hj : j < ℓ := by omega
      suffices hstep_q : quotOf (blk (x ⟨j + 1, hj1⟩)) = quotOf (blk (x ⟨j, hj⟩)) by
        rw [hstep_q, ih hj]
      set k₁ := blk (x ⟨j, hj⟩); set k₂ := blk (x ⟨j + 1, hj1⟩)
      have hx_lt : x ⟨j, hj⟩ < x ⟨j + 1, hj1⟩ := hmono (Fin.lt_def.mpr (Nat.lt_succ_self j))
      have hk_le : k₁ ≤ k₂ := Nat.div_le_div_right (by omega)
      have hq_le : quotOf k₁ ≤ quotOf k₂ := Int.ediv_le_ediv (by positivity) (by omega)
      by_contra hne_q
      have hq_lt : quotOf k₁ + 1 ≤ quotOf k₂ := by omega
      have hrem₁_lt : ((k₁ : ℤ) - m) % (r : ℤ) < (r : ℤ) - 1 := by
        have hlt := Int.emod_lt_of_pos ((k₁ : ℤ) - m) (by omega : (0 : ℤ) < (r : ℤ))
        have hne := hrem_ne (x ⟨j, hj⟩) (hx_mem_X ⟨j, hj⟩)
        change ((k₁ : ℤ) - m) % (r : ℤ) ≠ (r : ℤ) - 1 at hne; omega
      have hrem₂_nn := Int.emod_nonneg ((k₂ : ℤ) - m) (by omega : (r : ℤ) ≠ 0)
      have hdiv₁ := Int.mul_ediv_add_emod ((k₁ : ℤ) - m) (r : ℤ)
      have hdiv₂ := Int.mul_ediv_add_emod ((k₂ : ℤ) - m) (r : ℤ)
      let k_mid : ℤ := (r : ℤ) * quotOf k₁ + m + ((r : ℤ) - 1)
      have hk1_lt : (k₁ : ℤ) + 1 ≤ k_mid := by dsimp only [k_mid, quotOf] at hdiv₁ ⊢; omega
      have hk2_gt : k_mid + 1 ≤ (k₂ : ℤ) := by
        have hmul_q := Int.mul_le_mul_of_nonneg_left hq_lt (by omega : (0 : ℤ) ≤ (r : ℤ))
        dsimp only [k_mid, quotOf] at hdiv₂ hmul_q ⊢; linarith
      have hk_gap : k₁ + 2 ≤ k₂ := by exact_mod_cast (show (k₁ : ℤ) + 2 ≤ (k₂ : ℤ) by omega)
      have hx1_hi := (mem_dBlock.mp (hmem_blk (x ⟨j, hj⟩) (hx_mem_X ⟨j, hj⟩)).1).2
      have hx2_lo := (mem_dBlock.mp (hmem_blk (x ⟨j + 1, hj1⟩) (hx_mem_X ⟨j + 1, hj1⟩)).1).1
      have hmul_gap := Nat.mul_le_mul_right D hk_gap
      have hclose := hstep_lt_D j hj1
      nlinarith
  set q₀ : ℤ := quotOf (blk (x ⟨0, by omega⟩))
  let S : Finset ℕ := (Finset.range (r * t)).filter fun i ↦
    quotOf i = q₀ ∧ ((i : ℤ) - m) % (r : ℤ) ≠ (r : ℤ) - 1
  have hX_in_S : X ⊆ S.biUnion fun i ↦ X ∩ dBlock D i := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (hx_map ▸ hz)
    refine Finset.mem_biUnion.mpr ⟨blk (x j), ?_, Finset.mem_inter.mpr ⟨hz, (hmem_blk _ hz).1⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hmem_blk _ hz).2, hquot_const j.1 j.2, hrem_ne _ hz⟩
  have hS_card_le : S.card ≤ r - 1 := by
    let remNat : ℕ → ℕ := fun i ↦ (((i : ℤ) - m) % (r : ℤ)).toNat
    have hmaps : ∀ i ∈ S, remNat i ∈ Finset.range (r - 1) := by
      intro i hi
      obtain ⟨_, _, hrem⟩ := Finset.mem_filter.mp hi
      have := Int.emod_nonneg ((i : ℤ) - m) (by omega : (r : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((i : ℤ) - m) (by omega : (0 : ℤ) < (r : ℤ))
      rw [Finset.mem_range]; dsimp only [remNat]; omega
    have hinj : Set.InjOn remNat S := by
      intro i₁ hi₁ i₂ hi₂ heq
      obtain ⟨_, hq₁, _⟩ := Finset.mem_filter.mp hi₁
      obtain ⟨_, hq₂, _⟩ := Finset.mem_filter.mp hi₂
      have := Int.emod_nonneg ((i₁ : ℤ) - m) (by omega : (r : ℤ) ≠ 0)
      have := Int.emod_nonneg ((i₂ : ℤ) - m) (by omega : (r : ℤ) ≠ 0)
      have hrem_eq : ((i₁ : ℤ) - m) % (r : ℤ) = ((i₂ : ℤ) - m) % (r : ℤ) := by
        dsimp only [remNat] at heq; omega
      have hdiv₁ := Int.mul_ediv_add_emod ((i₁ : ℤ) - m) (r : ℤ)
      have hdiv₂ := Int.mul_ediv_add_emod ((i₂ : ℤ) - m) (r : ℤ)
      change quotOf i₁ = q₀ at hq₁; change quotOf i₂ = q₀ at hq₂
      dsimp only [quotOf] at hq₁ hq₂
      rw [hq₁, hrem_eq, ← hq₂, hdiv₂] at hdiv₁
      exact_mod_cast (show (i₁ : ℤ) = (i₂ : ℤ) by omega)
    calc
      S.card = (S.image remNat).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (r - 1)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = r - 1 := Finset.card_range (r - 1)
  have hsum_ge : ℓ ≤ ∑ i ∈ S, (X ∩ dBlock D i).card :=
    le_trans (hX_ap.card_eq.symm.le.trans (Finset.card_le_card hX_in_S)) Finset.card_biUnion_le
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum_ge; omega
  by_contra hno_i
  have hall_lt : ∀ i ∈ S, ((X ∩ dBlock D i).card : ℝ) < (ℓ : ℝ) / ((r : ℝ) - 1) :=
    fun i hi ↦ lt_of_not_ge fun hge ↦
      hno_i ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1, hge⟩
  have hsum_lt : (∑ i ∈ S, ((X ∩ dBlock D i).card : ℝ)) <
      (S.card : ℝ) * ((ℓ : ℝ) / ((r : ℝ) - 1)) := by
    simpa using Finset.sum_lt_sum_of_nonempty hS_ne hall_lt
  have hS_le_R : (S.card : ℝ) ≤ (r : ℝ) - 1 := by
    have hcast : (S.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hS_card_le
    rw [Nat.cast_sub hr1] at hcast; push_cast at hcast; exact hcast
  have hrhs_le : (S.card : ℝ) * ((ℓ : ℝ) / ((r : ℝ) - 1)) ≤ (ℓ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hS_le_R
      (by positivity : 0 ≤ (ℓ : ℝ) / ((r : ℝ) - 1))
    linarith [mul_div_cancel₀ (ℓ : ℝ) hr_sub_pos.ne']
  have hsum_ge_R : (ℓ : ℝ) ≤ ∑ i ∈ S, ((X ∩ dBlock D i).card : ℝ) := by exact_mod_cast hsum_ge
  linarith

/-- Two-color lower-bound warmup: for `5 ≤ k` and `0 < ε < 1 / 4`, the `(1, 1; k - 1)`-alternate
2-coloring of `[1, 2 * ((k - 2) / 3) * (k - 1)]` contains no monochromatic `AP_k(ε)`. -/
theorem not_hasMonoApproxArithProg_two_warmup {k : ℕ} (hk : 5 ≤ k) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε < 1 / 4) :
    ∃ c : ℕ → Fin 2,
      ¬ HasMonoApproxArithProg ε k 2 (Finset.Icc 1 (2 * ((k - 2) / 3) * (k - 1))) c := by
  set D := k - 1
  set t := (k - 2) / 3
  have hD : 1 ≤ D := by omega
  have ht : 1 ≤ t := by omega
  let c : ℕ → Fin 2 := fun x ↦ ⟨((x - 1) / D) % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, fun hmono ↦ ?_⟩
  obtain ⟨i₀, X, hX_sub, hX_ap, hX_col⟩ := hasMonoApproxArithProg_iff.mp hmono
  let v₀ : Fin 2 := ⟨1 - i₀.1, by omega⟩
  let χ' : ℕ → ℤ := fun x ↦ if c x = i₀ then 1 else -1
  have hχ'_alt : IsAlternateLabelingNat 2 t D χ' := by
    refine isAlternateLabelingNat_of_block_pattern (by decide) hD v₀ χ' ?_
    intro u _ v x hxk
    obtain ⟨hx_lo, hx_hi⟩ := mem_dBlock.mp hxk
    have hdiv_eq : (x - 1) / D = u * 2 + v.1 := by apply Nat.div_eq_of_lt_le <;> omega
    have hcx : c x = v := Fin.ext (by dsimp only [c]; rw [hdiv_eq]; have := v.2; omega)
    dsimp only [χ']; rw [hcx]
    by_cases hv : v = v₀
    · have hne : v ≠ i₀ := fun heq ↦ by
        have h1 := congrArg Fin.val hv; have h2 := congrArg Fin.val heq
        dsimp only [v₀] at h1; have := i₀.2; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    · have heq : v = i₀ := Fin.ext (by
        have := v.2; have := i₀.2
        have : v.1 ≠ 1 - i₀.1 := fun h ↦ hv (Fin.ext h)
        omega)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, ite_eq_right_iff.mpr fun h ↦ absurd h hv]
  have hX_one : ∀ x ∈ X, χ' x = 1 := fun x hx ↦ by
    dsimp only [χ']; rw [hX_col x hx]; simp
  have ht_mul : t * (2 + 1) + 2 ≤ k := by have := Nat.div_mul_le_self (k - 2) 3; omega
  have hε_two : ε < 1 / (2 * (2 : ℝ)) := by norm_num at hε ⊢; exact hε
  obtain ⟨i, _, hi_card⟩ :=
    exists_dBlock_inter_card_ge hD (by decide) ht ht_mul hε₀ hε_two hχ'_alt hX_sub hX_ap hX_one
  have hk_le_card : k ≤ (X ∩ dBlock D i).card := by norm_num at hi_card; exact hi_card
  have hcard_le_D : (X ∩ dBlock D i).card ≤ D :=
    (Finset.card_le_card Finset.inter_subset_right).trans (card_dBlock D i).le
  omega

/-- Two-color lower-bound warmup in terms of `approxVanDerWaerden`: for `5 ≤ k` and
`0 < ε < 1 / 4`, `2 * ((k - 2) / 3) * (k - 1) < W_ε(k, 2)`. -/
theorem lt_approxVanDerWaerden_two_warmup {k : ℕ} (hk : 5 ≤ k) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε < 1 / 4) :
    2 * ((k - 2) / 3) * (k - 1) < approxVanDerWaerden ε k 2 := by
  rw [lt_approxVanDerWaerden_iff hε₀ 2 k _ (by omega), isApproxArithProgRamsey_iff]
  obtain ⟨c, hc⟩ := not_hasMonoApproxArithProg_two_warmup hk hε₀ hε
  exact fun hall ↦ hc (hall c)

end SimpleLowerBound

section ChebyshevAndLcm

/-- Error bound for the second Chebyshev function: there exists `c > 0` such that
`|ψ(x) - x| < c * x / log x` for all `x ≥ 10 ^ 8`. -/
theorem exists_abs_chebyshev_psi_sub_lt :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, (10 : ℝ) ^ 8 ≤ x →
      |Chebyshev.psi x - x| < c * x / Real.log x := by
  obtain ⟨c₀, C, hc₀, hC, hpnt⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  refine ⟨4 * C / c₀ ^ 2, by positivity, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := by norm_num at hx; linarith
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set t : ℝ := Real.sqrt (Real.log x)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hlog_pos
  have ht_sq : t ^ 2 = Real.log x := Real.sq_sqrt hlog_pos.le
  have hexp_gt : (c₀ * t / 2) ^ 2 < Real.exp (c₀ * t) := by
    have h1 : 0 < c₀ * t / 2 := by positivity
    have h3 : 1 + c₀ * t / 2 ≤ Real.exp (c₀ * t / 2) := by
      linarith [Real.add_one_le_exp (c₀ * t / 2)]
    have hsq1 : (c₀ * t / 2) ^ 2 < (1 + c₀ * t / 2) ^ 2 := by nlinarith
    have hsq2 := pow_le_pow_left₀ (by positivity) h3 2
    have hexp_sq : (Real.exp (c₀ * t / 2)) ^ 2 = Real.exp (c₀ * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    linarith
  have hexp_neg_lt : Real.exp (-c₀ * t) < 4 / (c₀ ^ 2 * Real.log x) := by
    have hprod : Real.exp (c₀ * t) * Real.exp (-c₀ * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hmul : (c₀ * t / 2) ^ 2 * Real.exp (-c₀ * t) < 1 := by
      linarith [mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-c₀ * t))]
    have hrew : (c₀ * t / 2) ^ 2 = c₀ ^ 2 * Real.log x / 4 := by
      rw [div_pow, mul_pow, ht_sq]; ring
    rw [hrew] at hmul; rw [lt_div_iff₀ (by positivity)]; linarith
  have hCx_lt : C * x * Real.exp (-c₀ * t) < (4 * C / c₀ ^ 2) * x / Real.log x := by
    have hm := mul_lt_mul_of_pos_left hexp_neg_lt (mul_pos hC hx_pos)
    have hid : C * x * (4 / (c₀ ^ 2 * Real.log x)) = (4 * C / c₀ ^ 2) * x / Real.log x := by
      field_simp
    linarith
  exact lt_of_le_of_lt (hpnt x hx2) hCx_lt

/-- Logarithmic asymptotic for `Nat.lcmUpto n`: there exists `c > 0` such that
`|log (lcm(1, ..., n)) - n| < c * n / log n` for all integers `n ≥ 10 ^ 8`. -/
theorem exists_abs_log_lcmUpto_sub_lt :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 10 ^ 8 ≤ n →
      |Real.log (Nat.lcmUpto n) - (n : ℝ)| < c * (n : ℝ) / Real.log (n : ℝ) := by
  obtain ⟨c, hc, hpsi⟩ := exists_abs_chebyshev_psi_sub_lt
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  rw [← Chebyshev.psi_eq_log_lcmUpto n]
  exact hpsi (n : ℝ) (by exact_mod_cast hn)

private theorem exists_multiple_mem_upper_half {s_half : ℕ} (hs : 1 ≤ s_half) :
    ∀ (k m : ℕ), 2 * s_half - m ≤ k → 1 ≤ m → m ≤ 2 * s_half →
      ∃ q : ℕ, m * q ∈ Finset.Icc (s_half + 1) (2 * s_half)
  | 0, m, hk, _, hm_hi => ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  | k + 1, m, hk, hm_lo, hm_hi => by
    by_cases hbig : s_half + 1 ≤ m
    · exact ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · obtain ⟨q', hq'⟩ :=
        exists_multiple_mem_upper_half hs k (2 * m) (by omega) (by omega) (by omega)
      exact ⟨2 * q', by rwa [show m * (2 * q') = 2 * m * q' by ring]⟩

/-- The least common multiple of the upper half `{s_half + 1, ..., 2 * s_half}` equals
`Nat.lcmUpto (2 * s_half)` whenever `1 ≤ s_half`, because every integer in `{1, ..., s_half}`
has a multiple in `{s_half + 1, ..., 2 * s_half}`. -/
theorem lcm_Icc_upper_half_eq_lcmUpto (s_half : ℕ) (hs : 1 ≤ s_half) :
    (Finset.Icc (s_half + 1) (2 * s_half)).lcm id = Nat.lcmUpto (2 * s_half) := by
  change (Finset.Icc (s_half + 1) (2 * s_half)).lcm id = (Finset.Icc 1 (2 * s_half)).lcm id
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun m hm ↦ Finset.dvd_lcm ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  · refine Finset.lcm_dvd fun m hm ↦ ?_
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    obtain ⟨q, hq⟩ := exists_multiple_mem_upper_half hs (2 * s_half - m) m le_rfl hlo hhi
    exact dvd_trans ⟨q, rfl⟩ (Finset.dvd_lcm hq)

/-- Exponential lower bound on `lcm(s_half + 1, ..., 2 * s_half)`: there exists `S₀ ≥ 4` such
that `exp (0.9 * (2 * s_half)) ≤ lcm(s_half + 1, ..., 2 * s_half)` for all `s_half ≥ S₀`. -/
theorem exists_exp_le_lcm_upper_half :
    ∃ S₀ : ℕ, 4 ≤ S₀ ∧ ∀ s_half : ℕ, S₀ ≤ s_half →
      Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤
        (((Finset.Icc (s_half + 1) (2 * s_half)).lcm id : ℕ) : ℝ) := by
  obtain ⟨c, hc, hpsi⟩ := exists_abs_chebyshev_psi_sub_lt
  let S₀ : ℕ := max (10 ^ 8) (Nat.ceil (Real.exp (10 * c)))
  have hS₀_ge4 : 4 ≤ S₀ := le_trans (by norm_num : 4 ≤ 10 ^ 8) (le_max_left _ _)
  refine ⟨S₀, hS₀_ge4, fun s_half hs_half ↦ ?_⟩
  rw [lcm_Icc_upper_half_eq_lcmUpto s_half (by omega)]
  set n : ℕ := 2 * s_half
  have hn_ge_10_8 : (10 : ℝ) ^ 8 ≤ (n : ℝ) := by
    have : 10 ^ 8 ≤ S₀ := le_max_left _ _; exact_mod_cast (show 10 ^ 8 ≤ n by omega)
  have hexp_le_n : Real.exp (10 * c) ≤ (n : ℝ) := by
    have h2 : Nat.ceil (Real.exp (10 * c)) ≤ n := by
      have : Nat.ceil (Real.exp (10 * c)) ≤ S₀ := le_max_right _ _; omega
    have h2R : (Nat.ceil (Real.exp (10 * c)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith [Nat.le_ceil (Real.exp (10 * c))]
  have h10c_le_log : 10 * c ≤ Real.log (n : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le_n
    rwa [Real.log_exp] at hlog
  have herr := hpsi (n : ℝ) hn_ge_10_8
  have hfrac_le : c * (n : ℝ) / Real.log (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hpsi_ge : (9 / 10 : ℝ) * (n : ℝ) ≤ Chebyshev.psi (n : ℝ) := by
    have hsub : (n : ℝ) - Chebyshev.psi (n : ℝ) ≤ |Chebyshev.psi (n : ℝ) - (n : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  calc
    Real.exp ((9 / 10 : ℝ) * (n : ℝ))
      ≤ Real.exp (Chebyshev.psi (n : ℝ)) := Real.exp_le_exp.mpr hpsi_ge
    _ = Real.exp (Real.log (Nat.lcmUpto n : ℝ)) := by rw [Chebyshev.psi_eq_log_lcmUpto n]
    _ = (Nat.lcmUpto n : ℝ) := Real.exp_log hlcm_pos

end ChebyshevAndLcm

end Papers.arxiv_2102_04651
