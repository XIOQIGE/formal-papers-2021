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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2102_04651.CubeDefs

import PaperLib.Combinatorics.Additive.RankinProgressionFree
import Mathlib.Tactic.Positivity

/-!
# Consecutive-Gap Rigidity, Rankin Bounds, and Base-$q$ Digit Encoding

This module establishes the consecutive-gap ratio rigidity of $\varepsilon$-approximate arithmetic
progressions $\mathrm{AP}_k(\varepsilon)$, the one-dimensional Rankin progression-free lower
bounds for $f(N, 1, k)$ and shifted discrete intervals, and the base-$q$ digit evaluation API used
in the lower-bound construction of Rödl and Sales, *A blurred view of Van der Waerden type
theorems* (`arXiv:2102.04651`, `arXiv:2102.04651v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.04651».abs_sub_div_sub_one_lt_of_witness`,
  `Papers.«arxiv-2102.04651».abs_sub_div_sub_one_lt_of_isApproxArithProg`,
  `Papers.«arxiv-2102.04651».abs_sub_div_sub_one_lt_of_strictMono_mem`: consecutive-gap ratio
  rigidity $|(x_{j+1} - x_j) / (x_{i+1} - x_i) - 1| < 5\varepsilon$ for
  $\mathrm{AP}_k(\varepsilon)$ when $0 < \varepsilon < 1/10$.
* `Papers.«arxiv-2102.04651».clog_two_eq_ceil_logb`,
  `Papers.«arxiv-2102.04651».rankin_cubeFreeNumber_one_lower`,
  `Papers.«arxiv-2102.04651».rankin_cubeFreeNumber_one_lt`,
  `Papers.«arxiv-2102.04651».exists_rankin_arithProg_free_Icc`: ceiling-logarithm identification
  and Rankin lower bounds on $f(N, 1, k)$ and shifted discrete intervals $[a, b]$.
* `Papers.«arxiv-2102.04651».baseEval`,
  `Papers.«arxiv-2102.04651».baseEval_injOn`,
  `Papers.«arxiv-2102.04651».baseEval_mem_Icc`,
  `Papers.«arxiv-2102.04651».abs_baseEval_sub_sub_mul_pow_le`,
  `Papers.«arxiv-2102.04651».floor_inv_twentyFive_mul_bounds`: base-$q$ digit evaluation,
  injectivity, interval range, leading-digit difference approximation, and base-$q$ logarithmic
  parameter estimates for $q = \lfloor 1/(25\varepsilon) \rfloor$.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 3.1
(`\label{pf:szemeredi}`):
* `\label{eq:8}`: `Papers.«arxiv-2102.04651».clog_two_eq_ceil_logb`,
  `Papers.«arxiv-2102.04651».rankin_cubeFreeNumber_one_lower`,
  `Papers.«arxiv-2102.04651».rankin_cubeFreeNumber_one_lt`.
* `\label{prop:characterization}`:
  `Papers.«arxiv-2102.04651».abs_sub_div_sub_one_lt_of_witness`,
  `Papers.«arxiv-2102.04651».abs_sub_div_sub_one_lt_of_isApproxArithProg`,
  `Papers.«arxiv-2102.04651».abs_sub_div_sub_one_lt_of_strictMono_mem`.
* `\label{eq:9}`, `\label{eq:11}`, `\label{eq:12}`:
  `Papers.«arxiv-2102.04651».exists_rankin_arithProg_free_Icc`,
  `Papers.«arxiv-2102.04651».baseEval`,
  `Papers.«arxiv-2102.04651».abs_baseEval_sub_sub_mul_pow_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

section Characterization

/-- Consecutive-gap ratio rigidity for an explicit `AP_k(ε)` witness `x : Fin k ↪ ℕ` when
`0 < ε < 1 / 10`. -/
theorem abs_sub_div_sub_one_lt_of_witness {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 10)
    {k : ℕ} {x : Fin k ↪ ℕ} {a d : ℝ} (hd : 0 < d)
    (hdist : ∀ i : Fin k, |(x i : ℝ) - (a + (i.1 : ℝ) * d)| < ε * d)
    {i j : ℕ} (hi : i + 1 < k) (hj : j + 1 < k) :
    |(((x ⟨j + 1, hj⟩ : ℕ) : ℝ) - (x ⟨j, by omega⟩ : ℝ)) /
      (((x ⟨i + 1, hi⟩ : ℕ) : ℝ) - (x ⟨i, by omega⟩ : ℝ)) - 1| < 5 * ε := by
  obtain ⟨_, hstep⟩ := isApproxArithProg_strictMono_of_le_half (by linarith) hd hdist
  obtain ⟨hi_lo, hi_hi⟩ := hstep i hi
  obtain ⟨hj_lo, hj_hi⟩ := hstep j hj
  have h1m : 0 < 1 - 2 * ε := by linarith
  have h1p : 0 < 1 + 2 * ε := by linarith
  have hden_pos : 0 < (1 - 2 * ε) * d := mul_pos h1m hd
  have hi_pos : 0 < (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, by omega⟩ : ℝ) := lt_trans hden_pos hi_lo
  have hj_pos : 0 < (x ⟨j + 1, hj⟩ : ℝ) - (x ⟨j, by omega⟩ : ℝ) := lt_trans hden_pos hj_lo
  have hupper_ratio :
      (((x ⟨j + 1, hj⟩ : ℕ) : ℝ) - (x ⟨j, by omega⟩ : ℝ)) /
        (((x ⟨i + 1, hi⟩ : ℕ) : ℝ) - (x ⟨i, by omega⟩ : ℝ)) < (1 + 2 * ε) / (1 - 2 * ε) := by
    have hmul :
        (((x ⟨j + 1, hj⟩ : ℕ) : ℝ) - (x ⟨j, by omega⟩ : ℝ)) /
          (((x ⟨i + 1, hi⟩ : ℕ) : ℝ) - (x ⟨i, by omega⟩ : ℝ)) <
          ((1 + 2 * ε) * d) / ((1 - 2 * ε) * d) := by
      rw [div_lt_div_iff₀ hi_pos hden_pos]
      exact mul_lt_mul' hj_hi.le hi_lo (by positivity) (by positivity)
    rwa [mul_div_mul_right _ _ hd.ne'] at hmul
  have hlower_ratio :
      (1 - 2 * ε) / (1 + 2 * ε) <
        (((x ⟨j + 1, hj⟩ : ℕ) : ℝ) - (x ⟨j, by omega⟩ : ℝ)) /
          (((x ⟨i + 1, hi⟩ : ℕ) : ℝ) - (x ⟨i, by omega⟩ : ℝ)) := by
    have hmul :
        ((1 - 2 * ε) * d) / ((1 + 2 * ε) * d) <
          (((x ⟨j + 1, hj⟩ : ℕ) : ℝ) - (x ⟨j, by omega⟩ : ℝ)) /
            (((x ⟨i + 1, hi⟩ : ℕ) : ℝ) - (x ⟨i, by omega⟩ : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) hi_pos]
      exact mul_lt_mul' hj_lo.le hi_hi (by positivity) (by positivity)
    rwa [mul_div_mul_right _ _ hd.ne'] at hmul
  have hupper_eps : (1 + 2 * ε) / (1 - 2 * ε) < 1 + 5 * ε := by
    rw [div_lt_iff₀ h1m]
    nlinarith
  have hlower_eps : 1 - 5 * ε < (1 - 2 * ε) / (1 + 2 * ε) := by
    rw [lt_div_iff₀ h1p]
    nlinarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Consecutive-gap ratio rigidity**: for `0 < ε < 1 / 10`, the increasing enumeration
`x := X.orderEmbOfFin hX.card_eq` of any `IsApproxArithProg ε k X` satisfies
`|(x (j + 1) - x j) / (x (i + 1) - x i) - 1| < 5 * ε` for all `i + 1 < k` and `j + 1 < k`. -/
theorem abs_sub_div_sub_one_lt_of_isApproxArithProg {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 10)
    {k : ℕ} {X : Finset ℕ} (hX : IsApproxArithProg ε k X)
    {i j : ℕ} (hi : i + 1 < k) (hj : j + 1 < k) :
    |(((X.orderEmbOfFin hX.card_eq ⟨j + 1, hj⟩ : ℕ) : ℝ) -
        (X.orderEmbOfFin hX.card_eq ⟨j, by omega⟩ : ℝ)) /
      (((X.orderEmbOfFin hX.card_eq ⟨i + 1, hi⟩ : ℕ) : ℝ) -
        (X.orderEmbOfFin hX.card_eq ⟨i, by omega⟩ : ℝ)) - 1| < 5 * ε := by
  obtain ⟨x, hx, a, d, hd, hdist⟩ := isApproxArithProg_iff.mp hX
  have heq := eq_orderEmbOfFin_of_isApproxArithProg (by linarith) hx hd hdist
  have h0 : X.orderEmbOfFin hX.card_eq ⟨j + 1, hj⟩ = x ⟨j + 1, hj⟩ := (heq ⟨j + 1, hj⟩).symm
  have h1 : X.orderEmbOfFin hX.card_eq ⟨j, by omega⟩ = x ⟨j, by omega⟩ :=
    (heq ⟨j, by omega⟩).symm
  have h2 : X.orderEmbOfFin hX.card_eq ⟨i + 1, hi⟩ = x ⟨i + 1, hi⟩ := (heq ⟨i + 1, hi⟩).symm
  have h3 : X.orderEmbOfFin hX.card_eq ⟨i, by omega⟩ = x ⟨i, by omega⟩ :=
    (heq ⟨i, by omega⟩).symm
  rw [h0, h1, h2, h3]
  exact abs_sub_div_sub_one_lt_of_witness hε₀ hε hd hdist hi hj

/-- Consecutive-gap ratio rigidity for any strictly monotone enumeration `y : Fin k → ℕ` of an
`IsApproxArithProg ε k X` when `0 < ε < 1 / 10`. -/
theorem abs_sub_div_sub_one_lt_of_strictMono_mem {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 10)
    {k : ℕ} {X : Finset ℕ} (hX : IsApproxArithProg ε k X)
    {y : Fin k → ℕ} (hy_mem : ∀ t : Fin k, y t ∈ X) (hy_mono : StrictMono y)
    {i j : ℕ} (hi : i + 1 < k) (hj : j + 1 < k) :
    |(((y ⟨j + 1, hj⟩ : ℕ) : ℝ) - (y ⟨j, by omega⟩ : ℝ)) /
      (((y ⟨i + 1, hi⟩ : ℕ) : ℝ) - (y ⟨i, by omega⟩ : ℝ)) - 1| < 5 * ε := by
  have hy_eq : y = X.orderEmbOfFin hX.card_eq :=
    Finset.orderEmbOfFin_unique (s := X) hX.card_eq hy_mem hy_mono
  rw [hy_eq]
  exact abs_sub_div_sub_one_lt_of_isApproxArithProg hε₀ hε hX hi hj

end Characterization

section RankinBounds

/-- Identification of the integer ceiling logarithm `Nat.clog 2 k` with
`Nat.ceil (Real.logb 2 k)`. -/
theorem clog_two_eq_ceil_logb (k : ℕ) :
    Nat.clog 2 k = Nat.ceil (Real.logb 2 (k : ℝ)) :=
  (Real.natCeil_logb_natCast 2 k).symm

private lemma card_le_cubeFreeNumber_one {N k : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hfree : ∀ a Δ : ℕ, 1 ≤ Δ → ¬ ∀ t < k, a + t * Δ ∈ A) :
    A.card ≤ cubeFreeNumber N 1 k := by
  let f : ℕ → Fin 1 → ℕ := fun x _ ↦ x
  have hf_inj : Function.Injective f := fun u v huv ↦ congrFun huv 0
  let S : Finset (Fin 1 → ℕ) := A.image f
  have hS_box : S ⊆ boxFinset 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_boxFinset]
    intro _
    exact Finset.mem_Icc.mp (hA hx)
  have hS_free : ¬ S.HasHomotheticCube 1 k := by
    rw [Finset.hasHomotheticCube_one_iff_arithProg]
    rintro ⟨a, Δ, hΔ, ht⟩
    refine hfree a Δ hΔ fun t htk ↦ ?_
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (ht t htk)
    have hx_eq : x = a + t * Δ := by
      have h0 := congrFun hfx 0
      dsimp only [f] at h0
      linarith
    rwa [← hx_eq]
  have hle := le_cubeFreeNumber hS_box hS_free
  rwa [Finset.card_image_of_injective A hf_inj] at hle

/-- **Rankin's lower bound on `f(N, 1, k)`**: for every `k ≥ 3`, letting
`ℓ := Nat.ceil (Real.logb 2 (k : ℝ))`, there exists `c > 0` such that for all `N ≥ 1`,
`N * exp (-c * (log N) ^ (1 / ℓ)) ≤ f(N, 1, k)`. -/
theorem rankin_cubeFreeNumber_one_lower (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^
        (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ))) ≤
        (cubeFreeNumber N 1 k : ℝ) := by
  obtain ⟨c, hc_pos, hrankin⟩ := Finset.exists_rankin_arithProg_free k hk
  refine ⟨c, hc_pos, fun N hN ↦ ?_⟩
  obtain ⟨A, hA_sub, hA_card, hA_free⟩ := hrankin N hN
  rw [clog_two_eq_ceil_logb k] at hA_card
  have hle : (A.card : ℝ) ≤ (cubeFreeNumber N 1 k : ℝ) := by
    exact_mod_cast card_le_cubeFreeNumber_one hA_sub hA_free
  exact le_trans hA_card hle

/-- Strict Rankin lower bound on `f(N, 1, k)` for all `N ≥ 2`: for every `k ≥ 3`, letting
`ℓ := Nat.ceil (Real.logb 2 (k : ℝ))`, there exists `c > 0` such that for all `N ≥ 2`,
`N * exp (-c * (log N) ^ (1 / ℓ)) < f(N, 1, k)`. -/
theorem rankin_cubeFreeNumber_one_lt (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^
        (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ))) <
        (cubeFreeNumber N 1 k : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hlower⟩ := rankin_cubeFreeNumber_one_lower k hk
  refine ⟨c₀ + 1, by linarith, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hle := hlower N hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hpow_pos :
      0 < (Real.log (N : ℝ)) ^ (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hlog_pos _
  have hexp_lt :
      -(c₀ + 1) * (Real.log (N : ℝ)) ^ (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ)) <
        -c₀ * (Real.log (N : ℝ)) ^ (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ)) := by
    nlinarith
  have hmul_lt :
      (N : ℝ) * Real.exp (-(c₀ + 1) * (Real.log (N : ℝ)) ^
          (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ))) <
        (N : ℝ) * Real.exp (-c₀ * (Real.log (N : ℝ)) ^
          (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ))) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_lt) hN_pos
  exact lt_of_lt_of_le hmul_lt hle

/-- Shifted Rankin progression-free lower bound on any discrete interval `[lo, hi]` with
`1 ≤ lo ≤ hi`: for `k ≥ 3`, there exists `c > 0` depending only on `k` such that `[lo, hi]`
contains an exact `AP_k`-free subset of size at least
`(hi + 1 - lo) * exp (-c * (log (hi + 1 - lo)) ^ (1 / ℓ))`, where `ℓ = Nat.clog 2 k`. -/
theorem exists_rankin_arithProg_free_Icc (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lo hi : ℕ), 1 ≤ lo → lo ≤ hi →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc lo hi ∧
        ((hi + 1 - lo : ℕ) : ℝ) *
            Real.exp (-c * (Real.log ((hi + 1 - lo : ℕ) : ℝ)) ^ (1 / (Nat.clog 2 k : ℝ))) ≤
          (A.card : ℝ) ∧
        ∀ a Δ : ℕ, 1 ≤ Δ → ¬ ∀ t < k, a + t * Δ ∈ A := by
  obtain ⟨c, hc_pos, hrankin⟩ := Finset.exists_rankin_arithProg_free k hk
  refine ⟨c, hc_pos, fun lo hi hlo hlo_hi ↦ ?_⟩
  obtain ⟨B, hB_sub, hB_card, hB_free⟩ := hrankin (hi + 1 - lo) (by omega)
  refine ⟨B.image (· + (lo - 1)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    have hb_mem := Finset.mem_Icc.mp (hB_sub hb)
    rw [Finset.mem_Icc]
    omega
  · have hinj : Function.Injective (· + (lo - 1)) := fun u v h ↦ by dsimp only at h; omega
    rwa [Finset.card_image_of_injective B hinj]
  · intro a Δ hΔ hprog
    obtain ⟨b₀, _, hb₀_eq⟩ := Finset.mem_image.mp (hprog 0 (by omega))
    have ha_ge : lo - 1 ≤ a := by omega
    refine hB_free (a - (lo - 1)) Δ hΔ fun t htk ↦ ?_
    obtain ⟨b, hb, hbt⟩ := Finset.mem_image.mp (hprog t htk)
    have hbeq : a - (lo - 1) + t * Δ = b := by omega
    rwa [hbeq]

end RankinBounds

section BaseEval

/-- Base-`q` evaluation $\sum_{j < h} s_j q^j$ of an $h$-digit tuple `s : Fin h → ℕ`. -/
def baseEval (q : ℕ) {h : ℕ} (s : Fin h → ℕ) : ℕ :=
  ∑ j : Fin h, s j * q ^ j.1

/-- Unapplied definitional equality for `baseEval`. -/
theorem baseEval_def (q : ℕ) {h : ℕ} :
    baseEval (h := h) q = fun s : Fin h → ℕ ↦ ∑ j : Fin h, s j * q ^ j.1 := by rfl

/-- Applied evaluation formula for `baseEval`. -/
@[simp, grind =]
theorem baseEval_apply (q : ℕ) {h : ℕ} (s : Fin h → ℕ) :
    baseEval q s = ∑ j : Fin h, s j * q ^ j.1 := by rfl

/-- Base-`q` evaluation is injective on any set of digit tuples with digits strictly below `q`. -/
theorem baseEval_injOn {q h : ℕ} (hq : 1 ≤ q) :
    ∀ {D : Finset (Fin h → ℕ)}, (∀ s ∈ D, ∀ j : Fin h, s j < q) →
      Set.InjOn (baseEval (h := h) q) D := by
  induction h with
  | zero =>
    intro D _ u _ v _ _
    ext j
    exact Fin.elim0 j
  | succ h ih =>
    intro D hD u hu v hv heq
    have hsplit : ∀ w : Fin (h + 1) → ℕ,
        baseEval q w = w 0 + q * baseEval q (fun i : Fin h ↦ w i.succ) := by
      intro w
      simp only [baseEval_apply]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsplit u, hsplit v] at heq
    have hu0 : u 0 < q := hD u hu 0
    have hv0 : v 0 < q := hD v hv 0
    have hmod := congrArg (· % q) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hu0, Nat.mod_eq_of_lt hv0] at hmod
    have htail_mul : q * baseEval q (fun i : Fin h ↦ u i.succ) =
        q * baseEval q (fun i : Fin h ↦ v i.succ) := by omega
    have htail : baseEval q (fun i : Fin h ↦ u i.succ) =
        baseEval q (fun i : Fin h ↦ v i.succ) :=
      Nat.eq_of_mul_eq_mul_left hq htail_mul
    let D' : Finset (Fin h → ℕ) := D.image (fun w i ↦ w i.succ)
    have hD' : ∀ s ∈ D', ∀ i : Fin h, s i < q := by
      intro s hs i
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
      exact hD w hw i.succ
    have hsucc_eq := ih hD' (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv) htail
    ext j
    refine Fin.cases hmod (fun i ↦ congrFun hsucc_eq i) j

private lemma sum_sub_one_mul_pow_eq_pow_sub_one {q : ℕ} (hq : 1 ≤ q) :
    ∀ h : ℕ, ∑ j : Fin h, (q - 1) * q ^ j.1 = q ^ h - 1
  | 0 => by simp
  | h + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hpull :
        ∑ i : Fin h, (q - 1) * q ^ (i.1 + 1) = q * ∑ i : Fin h, (q - 1) * q ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hpull, sum_sub_one_mul_pow_eq_pow_sub_one hq h]
    have hpow : 1 ≤ q ^ h := Nat.one_le_pow h q hq
    zify [hq, hpow, Nat.one_le_pow (h + 1) q hq]
    rw [pow_succ']
    ring

/-- Any `h`-digit tuple `s` with nonzero top digit, digits `< q`, and `q ^ h ≤ N` evaluates inside
`Finset.Icc 1 N`. -/
theorem baseEval_mem_Icc {q h N : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hqN : q ^ h ≤ N) {s : Fin h → ℕ} (hs_top : 1 ≤ s ⟨h - 1, by omega⟩)
    (hs_lt : ∀ j : Fin h, s j < q) :
    baseEval q s ∈ Finset.Icc 1 N := by
  rw [baseEval_apply, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hterm : s ⟨h - 1, by omega⟩ * q ^ (h - 1) ≤ ∑ j : Fin h, s j * q ^ j.1 :=
      Finset.single_le_sum (f := fun j : Fin h ↦ s j * q ^ j.1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hpow : 1 ≤ s ⟨h - 1, by omega⟩ * q ^ (h - 1) :=
      Nat.mul_pos hs_top (Nat.pow_pos hq)
    omega
  · have hle : ∑ j : Fin h, s j * q ^ j.1 ≤ ∑ j : Fin h, (q - 1) * q ^ j.1 :=
      Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hs_lt j))
    rw [sum_sub_one_mul_pow_eq_pow_sub_one hq h] at hle
    have hpow : 1 ≤ q ^ h := Nat.one_le_pow h q hq
    omega

private lemma geom_sum_mul_div_five_le {q : ℕ} (hq : 5 ≤ q) (m : ℕ) :
    ((q : ℝ) / 5) * ∑ j ∈ Finset.range m, (q : ℝ) ^ j ≤ (2 / 5 : ℝ) * (q : ℝ) ^ m := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hgeom :
      ((q : ℝ) - 1) * ∑ j ∈ Finset.range m, (q : ℝ) ^ j = (q : ℝ) ^ m - 1 := by
    rw [← geom_sum_mul, mul_comm]
  have hsum_le : ∑ j ∈ Finset.range m, (q : ℝ) ^ j ≤ (q : ℝ) ^ m / ((q : ℝ) - 1) := by
    rw [le_div_iff₀ hq1, mul_comm, hgeom]
    linarith
  have hq_le : (q : ℝ) ≤ 2 * ((q : ℝ) - 1) := by
    have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  calc
    ((q : ℝ) / 5) * ∑ j ∈ Finset.range m, (q : ℝ) ^ j
      ≤ ((q : ℝ) / 5) * ((q : ℝ) ^ m / ((q : ℝ) - 1)) := by gcongr
    _ = ((q : ℝ) / ((q : ℝ) - 1)) * ((1 / 5 : ℝ) * (q : ℝ) ^ m) := by ring
    _ ≤ 2 * ((1 / 5 : ℝ) * (q : ℝ) ^ m) := by
          have hdiv_le : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := (div_le_iff₀ hq1).mpr hq_le
          gcongr
    _ = (2 / 5 : ℝ) * (q : ℝ) ^ m := by ring

/-- Leading-digit approximation for `baseEval q v - baseEval q u`: if `v` and `u` agree above
index `j₀` and differ by at most `q / 5` below `j₀` (for `5 ≤ q`), then their base-`q` difference
differs from `(v j₀ - u j₀) * q ^ j₀` by at most `(2 / 5) * q ^ j₀`. -/
theorem abs_baseEval_sub_sub_mul_pow_le {q h : ℕ} (hq : 5 ≤ q) {u v : Fin h → ℕ} {j₀ : Fin h}
    (hhi : ∀ j : Fin h, j₀ < j → v j = u j)
    (hlo : ∀ j : Fin h, j < j₀ → |(v j : ℝ) - (u j : ℝ)| ≤ (q : ℝ) / 5) :
    |((baseEval q v : ℝ) - (baseEval q u : ℝ)) -
      ((v j₀ : ℝ) - (u j₀ : ℝ)) * (q : ℝ) ^ j₀.1| ≤ (2 / 5 : ℝ) * (q : ℝ) ^ j₀.1 := by
  have hdiff_sum :
      ((baseEval q v : ℝ) - (baseEval q u : ℝ)) =
        ∑ j : Fin h, ((v j : ℝ) - (u j : ℝ)) * (q : ℝ) ^ j.1 := by
    simp only [baseEval_apply]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit :
      ∑ j : Fin h, ((v j : ℝ) - (u j : ℝ)) * (q : ℝ) ^ j.1 =
        ((v j₀ : ℝ) - (u j₀ : ℝ)) * (q : ℝ) ^ j₀.1 +
        ∑ j ∈ Finset.univ.filter (· < j₀),
          ((v j : ℝ) - (u j : ℝ)) * (q : ℝ) ^ j.1 := by
    have hsub :
        ∑ j : Fin h, ((v j : ℝ) - (u j : ℝ)) * (q : ℝ) ^ j.1 =
          ∑ j ∈ insert j₀ (Finset.univ.filter (· < j₀)),
            ((v j : ℝ) - (u j : ℝ)) * (q : ℝ) ^ j.1 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        at hj_not
      have hgt : j₀ < j := lt_of_le_of_ne (not_lt.mp hj_not.2) (Ne.symm hj_not.1)
      rw [hhi j hgt, sub_self, zero_mul]
    rw [hsub, Finset.sum_insert (by simp)]
  have hdiff_eq :
      ((baseEval q v : ℝ) - (baseEval q u : ℝ)) -
          ((v j₀ : ℝ) - (u j₀ : ℝ)) * (q : ℝ) ^ j₀.1 =
        ∑ j ∈ Finset.univ.filter (· < j₀),
          ((v j : ℝ) - (u j : ℝ)) * (q : ℝ) ^ j.1 := by
    rw [hdiff_sum, hsplit]
    ring
  rw [hdiff_eq]
  calc
    |∑ j ∈ Finset.univ.filter (· < j₀), ((v j : ℝ) - (u j : ℝ)) * (q : ℝ) ^ j.1|
      ≤ ∑ j ∈ Finset.univ.filter (· < j₀), |((v j : ℝ) - (u j : ℝ)) * (q : ℝ) ^ j.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.filter (· < j₀), |(v j : ℝ) - (u j : ℝ)| * (q : ℝ) ^ j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (a := (q : ℝ) ^ j.1) (pow_nonneg (Nat.cast_nonneg q) j.1)]
    _ ≤ ∑ j ∈ Finset.univ.filter (· < j₀), ((q : ℝ) / 5) * (q : ℝ) ^ j.1 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact mul_le_mul_of_nonneg_right (hlo j (Finset.mem_filter.mp hj).2) (by positivity)
    _ = ((q : ℝ) / 5) * ∑ j ∈ Finset.univ.filter (· < j₀), (q : ℝ) ^ j.1 := by
        rw [← Finset.mul_sum]
    _ = ((q : ℝ) / 5) * ∑ r ∈ Finset.range j₀.1, (q : ℝ) ^ r := by
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ heq ↦ Fin.ext heq)
          (fun r hr ↦ ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
          (fun _ _ ↦ rfl)
    _ ≤ (2 / 5 : ℝ) * (q : ℝ) ^ j₀.1 := geom_sum_mul_div_five_le hq j₀.1

private lemma one_lt_log_five : (1 : ℝ) < Real.log 5 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
    simpa [neg_div, Real.exp_neg] using h1
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hexp1 : Real.exp 1 < 5 := by
    calc
      Real.exp 1 = Real.exp (1 / 2 + 1 / 2) := by norm_num
      _ = Real.exp (1 / 2) * Real.exp (1 / 2) := Real.exp_add _ _
      _ ≤ 2 * 2 := mul_le_mul hexp_half hexp_half (Real.exp_pos _).le (by norm_num)
      _ < 5 := by norm_num
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 5 := Real.log_lt_log (Real.exp_pos 1) hexp1

/-- Logarithmic and scaling bounds for the base parameter `q = ⌊1 / (25 * ε)⌋₊` when
`0 < ε ≤ 1 / 125`. -/
theorem floor_inv_twentyFive_mul_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 125) :
    5 ≤ ⌊1 / (25 * ε)⌋₊ ∧
      1 < Real.log (⌊1 / (25 * ε)⌋₊ : ℝ) ∧
      (1 / 4 : ℝ) * Real.log (1 / ε) ≤ Real.log (⌊1 / (25 * ε)⌋₊ : ℝ) ∧
      Real.log (⌊1 / (25 * ε)⌋₊ : ℝ) ≤ Real.log (1 / ε) ∧
      5 * ε * (⌊1 / (25 * ε)⌋₊ : ℝ) ≤ 1 / 5 := by
  set q : ℕ := ⌊1 / (25 * ε)⌋₊
  have hq5 : 5 ≤ q := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    norm_num
    linarith
  have hlog_gt1 : 1 < Real.log (q : ℝ) :=
    lt_of_lt_of_le one_lt_log_five (Real.log_le_log (by norm_num) (by exact_mod_cast hq5))
  set x : ℝ := 1 / ε
  have hx : 125 ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ hε₀]
    linarith
  have hfl : (q : ℝ) ≤ 1 / (25 * ε) := Nat.floor_le (by positivity)
  have hqx : (q : ℝ) ≤ x := by
    have h25 : 1 / (25 * ε) ≤ x := by
      dsimp only [x]
      rw [div_le_div_iff₀ (by positivity) hε₀]
      linarith
    exact le_trans hfl h25
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    linarith
  have hq_lower : 4 * x / 125 < (q : ℝ) := by
    have hlt : 1 / (25 * ε) < (q : ℝ) + 1 := Nat.lt_floor_add_one (1 / (25 * ε))
    have heq : 1 / (25 * ε) = x / 25 := by dsimp only [x]; ring
    linarith
  have hx_lt_q4 : x < (q : ℝ) ^ 4 := by
    have hx_pow : (125 : ℝ) ^ 3 * x ≤ x ^ 4 := by
      have h125_pow : (125 : ℝ) ^ 3 ≤ x ^ 3 := by
        have h125_sq : (125 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
        nlinarith
      calc
        (125 : ℝ) ^ 3 * x ≤ x ^ 3 * x := mul_le_mul_of_nonneg_right h125_pow (by linarith)
        _ = x ^ 4 := by ring
    have hstep1 : x < (4 * x / 125) ^ 4 := by
      have hmul : (125 : ℝ) ^ 4 * x < 256 * x ^ 4 := by linarith
      calc
        x = ((125 : ℝ) ^ 4 * x) / (125 : ℝ) ^ 4 := by ring
        _ < (256 * x ^ 4) / (125 : ℝ) ^ 4 := by gcongr
        _ = (4 * x / 125) ^ 4 := by ring
    have hstep2 : (4 * x / 125) ^ 4 < (q : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hq_lower (by linarith) (by decide)
    exact lt_trans hstep1 hstep2
  have hlog_quarter : (1 / 4 : ℝ) * Real.log x ≤ Real.log (q : ℝ) := by
    have hlog_lt := Real.log_lt_log (by linarith) hx_lt_q4
    rw [Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith
  have hεq : 5 * ε * (q : ℝ) ≤ 1 / 5 := by
    calc
      5 * ε * (q : ℝ) ≤ 5 * ε * (1 / (25 * ε)) := by gcongr
      _ = 1 / 5 := by field_simp [hε₀.ne']; norm_num
  exact ⟨hq5, hlog_gt1, hlog_quarter, Real.log_le_log hq_pos hqx, hεq⟩

end BaseEval

end Papers.arxiv_2102_04651
