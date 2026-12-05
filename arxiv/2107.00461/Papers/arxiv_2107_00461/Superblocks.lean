module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, "On the derivative of the
   Minkowski question-mark function", arXiv:2107.00461, https://arxiv.org/abs/2107.00461, DOI:
   https://doi.org/10.1070/im9039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.Basic
public import Papers.arxiv_2107_00461.CombinatorialKeyLemmas
public import Papers.arxiv_2107_00461.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Papers.arxiv_2107_00461.ContinuantBounds

/-!
# Superblock Construction for Theorem 2 (ii) (Section 7)

Formalizes Section 7 (*Proof of the second statement of Theorem 2*, `\label{maintheor2}`) of Dmitry
Gayfulin, *On the derivative of the Minkowski question-mark function* (`arXiv:2107.00461`).

Given `ε > 0`, we construct an irrational `x ∈ (0, 1)` whose continued fraction consists of an
initial block of `1`s followed by superblocks `SB(T₁), SB(T₂), ...` built from blocks
`B_N, ..., B₁` of repeated elementary sub-blocks `subBlock m n = m :: List.replicate n 1`
calibrated by the modified minimax sequence `dMod`. We prove:
1. Sub-block continuant ratio decay (`superblock_subBlock_ratio_lt_half`), yielding
   `Tendsto (fun t ↦ continuant (cfPrefix x t) / (Real.sqrt 2) ^ (partialQuotSum x t)) atTop (𝓝 0)`.
2. Superblock prefix deviation and length bounds (`sbBlock_phi1_le`, `superblock_length_bounds`,
   `superblock_prefix_phi1_le`), yielding arbitrarily large `t` with
   `∀ u ≤ t, phi1 x u ≤ (Real.sqrt 2 + ε) * kappa4 * Real.sqrt (t * Real.log t)`.

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.00461`), Section 7:
Section 7.1 (`\label{superbsec}`, `\label{xstruc0}`, `\label{mknkdef}`, `\label{B1kstruct}`),
Section 7.2 (`\label{bikfract2}`–`\label{bikfract4}`), and `\label{mainineqth22}`
(`\label{mainineqprimecontranew}`–`\label{finalest}`).
-/

public section

namespace Papers.arxiv_2107_00461

open Finset Filter GenContFract Real

/-! ### Elementary Real-Analytic and Fibonacci Bounds -/

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp

private theorem log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h2

private theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow]
    norm_num
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih, pow_succ]

private theorem exists_pow_lt_of_lt_one {r a : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ha : 0 < a) :
    ∃ n : ℕ, r ^ n < a := by
  by_cases hr : r = 0
  · exact ⟨1, by simp [hr, ha]⟩
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.log a / Real.log r)
    have hmul : (n : ℝ) * Real.log r < Real.log a := by
      linarith [(div_lt_iff_of_neg (Real.log_neg hrp hr1)).mp hn]
    have hexp := Real.exp_lt_exp.mpr hmul
    exact ⟨n, by rwa [Real.exp_log ha, ← Real.log_pow, Real.exp_log (pow_pos hrp n)] at hexp⟩

private theorem sqrt_mul_log_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.sqrt (x * Real.log x) ≤ Real.sqrt (y * Real.log y) :=
  Real.sqrt_le_sqrt (mul_le_mul hxy (Real.log_le_log (by linarith) hxy)
    (Real.log_nonneg hx) (by linarith))

private theorem sum_Icc_one_geom_sub {r : ℝ} (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 - r) * r ^ (k - 1) = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih, Nat.add_sub_cancel]; ring

private theorem sum_Icc_one_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ s ∈ Icc 1 N, r ^ s ≤ r / (1 - r) := by
  have h1 : (1 - r) * (∑ s ∈ Icc 1 N, r ^ s) = r * (1 - r ^ N) := by
    rw [← sum_Icc_one_geom_sub (r := r) N, mul_sum, mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    simp only [mem_Icc] at hs
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    ring
  rw [le_div_iff₀ (sub_pos.mpr hr1), mul_comm]; nlinarith [pow_nonneg hr0 N]

/-- Golden-ratio upper bound on Fibonacci numbers: `F_{n+1} ≤ Φ^n` for all `n : ℕ`. -/
theorem fib_succ_le_goldenRatio_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ Real.goldenRatio ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [Nat.fib]
    | 1 => norm_num [Nat.fib]; exact Real.one_lt_goldenRatio.le
    | k + 2 =>
      have hphi : Real.goldenRatio ^ (k + 2) =
          Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by
        rw [show Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 by ring,
          Real.goldenRatio_sq]; ring
      have hfib : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := k + 1)
      linarith [ih (k + 1) (by omega), ih k (by omega)]

/-! ### Elementary Sub-Blocks, Continuant Ratios, and Prefix Bounds -/

/-- Elementary sub-block `(m, 1, ..., 1)` consisting of `m` followed by `n` copies of `1`. -/
def subBlock (m n : ℕ) : List ℕ := m :: List.replicate n 1

/-- Defining equation for `subBlock`. -/
theorem subBlock_def (m n : ℕ) : subBlock m n = m :: List.replicate n 1 := by rfl

/-- Length of `subBlock m n` is `n + 1`. -/
@[simp] theorem subBlock_length (m n : ℕ) : (subBlock m n).length = n + 1 := by simp [subBlock]

/-- Sum of entries of `subBlock m n` is `m + n`. -/
@[simp] theorem subBlock_sum (m n : ℕ) : (subBlock m n).sum = m + n := by simp [subBlock]

/-- Linear deviation `phi1List (subBlock m n) = m + n - kappa1 * (n + 1)`. -/
theorem phi1List_subBlock (m n : ℕ) :
    phi1List (subBlock m n) = (m : ℝ) + (n : ℝ) - kappa1 * ((n : ℝ) + 1) := by
  rw [phi1List_def, subBlock_sum, subBlock_length]; push_cast; ring

/-- All entries of `subBlock m n` are at least `1` whenever `1 ≤ m`. -/
theorem one_le_of_mem_subBlock {m n : ℕ} (hm : 1 ≤ m) {a : ℕ} (ha : a ∈ subBlock m n) :
    1 ≤ a := by
  rw [subBlock_def, List.mem_cons] at ha
  rcases ha with rfl | hmem
  · exact hm
  · rw [List.mem_replicate] at hmem; omega

/-- Continuant upper bound for an elementary sub-block: `⟨m, 1, ..., 1⟩ ≤ (m + 1) * Φ^n`. -/
theorem continuant_subBlock_le (m n : ℕ) :
    ((GenContFract.continuant (subBlock m n) : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) * Real.goldenRatio ^ n := by
  rw [subBlock_def]; cases n with
  | zero => simp only [List.replicate_zero, continuant_singleton, pow_zero, mul_one]; linarith
  | succ k =>
    rw [List.replicate_succ, continuant_cons_cons, ← List.replicate_succ,
      continuant_replicate_one, continuant_replicate_one]
    have hnat : m * Nat.fib (k + 2) + Nat.fib (k + 1) ≤ (m + 1) * Nat.fib (k + 2) := by
      have := Nat.fib_mono (by omega : k + 1 ≤ k + 2); nlinarith
    have hcast : ((m * Nat.fib (k + 2) + Nat.fib (k + 1) : ℕ) : ℝ) ≤
        ((m : ℝ) + 1) * (Nat.fib (k + 2) : ℝ) := by exact_mod_cast hnat
    exact hcast.trans
      (mul_le_mul_of_nonneg_left (fib_succ_le_goldenRatio_pow (k + 1)) (by positivity))

/-- Continuant-to-exponential ratio `⟨A⟩ / (√2)^{S(A)}` of a finite list `A`. -/
noncomputable def contRatio (A : List ℕ) : ℝ :=
  ((GenContFract.continuant A : ℕ) : ℝ) / (Real.sqrt 2) ^ A.sum

/-- Defining equation for `contRatio`. -/
theorem contRatio_def (A : List ℕ) :
    contRatio A = ((GenContFract.continuant A : ℕ) : ℝ) / (Real.sqrt 2) ^ A.sum := by rfl

/-- Nonnegativity of `contRatio`. -/
theorem contRatio_nonneg (A : List ℕ) : 0 ≤ contRatio A := by
  rw [contRatio_def]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg 2) _)

/-- Submultiplicativity of `contRatio` up to a factor of `2`:
`contRatio (A ++ B) ≤ contRatio A * (2 * contRatio B)` for positive-integer lists `A` and `B`. -/
theorem contRatio_append_le {A B : List ℕ} (hA : ∀ a ∈ A, 1 ≤ a) (hB : ∀ b ∈ B, 1 ≤ b) :
    contRatio (A ++ B) ≤ contRatio A * (2 * contRatio B) := by
  rw [contRatio_def, contRatio_def, contRatio_def, List.sum_append, pow_add]
  have hle : ((GenContFract.continuant (A ++ B) : ℕ) : ℝ) ≤
      2 * (((GenContFract.continuant A : ℕ) : ℝ) * ((GenContFract.continuant B : ℕ) : ℝ)) := by
    exact_mod_cast continuant_append_le_two_mul hA hB
  exact (div_le_div_of_nonneg_right hle (by positivity)).trans_eq (by ring)

/-- Prefix ratio estimate for an elementary sub-block: for all `j ≤ n`,
`contRatio (subBlock m j) ≤ (m + 1) / (Φ * (√2)^{phi1List (subBlock m n)})`. -/
theorem subBlock_prefix_ratio_le (m n j : ℕ) (hjn : j ≤ n) :
    contRatio (subBlock m j) ≤
      ((m : ℝ) + 1) / (Real.goldenRatio * (Real.sqrt 2) ^ (phi1List (subBlock m n))) := by
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt_phi : Real.sqrt 2 < Real.goldenRatio := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), two_lt_goldenRatio_sq,
      Real.goldenRatio_pos]
  have hpow_mono : (Real.goldenRatio / Real.sqrt 2) ^ j ≤ (Real.goldenRatio / Real.sqrt 2) ^ n :=
    pow_le_pow_right₀ ((one_le_div hsq2_pos).mpr hsq2_lt_phi.le) hjn
  have hrew : ∀ k : ℕ, ((m : ℝ) + 1) * Real.goldenRatio ^ k / (Real.sqrt 2) ^ (m + k) =
      (((m : ℝ) + 1) / (Real.sqrt 2) ^ m) * (Real.goldenRatio / Real.sqrt 2) ^ k := fun k ↦ by
    symm; rw [div_pow, div_mul_div_comm, ← pow_add]
  have hstep1 : contRatio (subBlock m j) ≤
      ((m : ℝ) + 1) * Real.goldenRatio ^ n / (Real.sqrt 2) ^ (m + n) := by
    rw [contRatio_def, subBlock_sum]
    refine (div_le_div_of_nonneg_right (continuant_subBlock_le m j)
      (pow_nonneg hsq2_pos.le _)).trans ?_
    rw [hrew j, hrew n]; exact mul_le_mul_of_nonneg_left hpow_mono (by positivity)
  have hid : Real.goldenRatio ^ n / (Real.sqrt 2) ^ (m + n) =
      1 / (Real.goldenRatio * (Real.sqrt 2) ^ (phi1List (subBlock m n))) := by
    rw [div_eq_div_iff (ne_of_gt (pow_pos hsq2_pos _))
      (ne_of_gt (mul_pos Real.goldenRatio_pos (Real.rpow_pos_of_pos hsq2_pos _))), one_mul]
    calc Real.goldenRatio ^ n * (Real.goldenRatio * (Real.sqrt 2) ^ (phi1List (subBlock m n)))
        = (Real.sqrt 2) ^ (kappa1 * (n : ℝ)) *
            ((Real.sqrt 2) ^ kappa1 * (Real.sqrt 2) ^ (phi1List (subBlock m n))) := by
          rw [sqrt_two_rpow_kappa1_mul_nat, sqrt_two_rpow_kappa1]
      _ = (Real.sqrt 2) ^ (kappa1 * (n : ℝ) + (kappa1 + phi1List (subBlock m n))) := by
          rw [← Real.rpow_add hsq2_pos, ← Real.rpow_add hsq2_pos]
      _ = (Real.sqrt 2) ^ ((m + n : ℕ) : ℝ) := by
          congr 1; rw [phi1List_subBlock]; push_cast; ring
      _ = (Real.sqrt 2) ^ (m + n) := Real.rpow_natCast _ _
  exact hstep1.trans_eq (by rw [mul_div_assoc, hid]; ring)

private theorem contRatio_append_flatten_le {A : List ℕ} (hA : ∀ a ∈ A, 1 ≤ a)
    {Bs : List (List ℕ)} (hBs_pos : ∀ S ∈ Bs, ∀ b ∈ S, 1 ≤ b)
    (hBs_half : ∀ S ∈ Bs, 2 * contRatio S ≤ 1 / 2) :
    contRatio (A ++ Bs.flatten) ≤ contRatio A * (1 / 2 : ℝ) ^ Bs.length := by
  induction Bs generalizing A with
  | nil => simp
  | cons S rest ih =>
    have hS : ∀ b ∈ S, 1 ≤ b := hBs_pos S List.mem_cons_self
    have h1 := ih (fun a ha ↦ (List.mem_append.mp ha).elim (hA a) (hS a))
      (fun T hT ↦ hBs_pos T (List.mem_cons_of_mem S hT))
      (fun T hT ↦ hBs_half T (List.mem_cons_of_mem S hT))
    have h2 : contRatio (A ++ S) ≤ contRatio A * (1 / 2) := (contRatio_append_le hA hS).trans
      (mul_le_mul_of_nonneg_left (hBs_half S List.mem_cons_self) (contRatio_nonneg A))
    rw [List.flatten_cons, ← List.append_assoc, List.length_cons, pow_succ]
    exact (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans_eq (by ring)

private theorem contRatio_append_take_flatten_le {A : List ℕ} (hA : ∀ a ∈ A, 1 ≤ a)
    {Bs : List (List ℕ)} (hBs_pos : ∀ S ∈ Bs, ∀ b ∈ S, 1 ≤ b)
    (hBs_pref : ∀ S ∈ Bs, ∀ p, 1 ≤ p → p ≤ S.length → 2 * contRatio (S.take p) ≤ 1) (p : ℕ) :
    contRatio (A ++ (Bs.flatten).take p) ≤ contRatio A := by
  induction Bs generalizing A p with
  | nil => simp
  | cons S rest ih =>
    have hS : ∀ b ∈ S, 1 ≤ b := hBs_pos S List.mem_cons_self
    rw [List.flatten_cons, List.take_append]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · by_cases hpS : p ≤ S.length
      · rw [show p - S.length = 0 by omega, List.take_zero, List.append_nil]
        exact ((contRatio_append_le hA fun b hb ↦ hS b (List.mem_of_mem_take hb)).trans
          (mul_le_mul_of_nonneg_left (hBs_pref S List.mem_cons_self p (by omega) hpS)
            (contRatio_nonneg A))).trans_eq (mul_one _)
      · rw [List.take_of_length_le (by omega), ← List.append_assoc]
        have h1 := ih (fun a ha ↦ (List.mem_append.mp ha).elim (hA a) (hS a))
          (fun T hT ↦ hBs_pos T (List.mem_cons_of_mem S hT))
          (fun T hT ↦ hBs_pref T (List.mem_cons_of_mem S hT)) (p - S.length)
        by_cases hSlen : S.length = 0
        · simpa [List.eq_nil_of_length_eq_zero hSlen] using h1
        · have hS1 := hBs_pref S List.mem_cons_self S.length (by omega) le_rfl
          rw [List.take_length] at hS1
          exact h1.trans (((contRatio_append_le hA hS).trans
            (mul_le_mul_of_nonneg_left hS1 (contRatio_nonneg A))).trans_eq (mul_one _))

private theorem phi1List_take_subBlock_le (m n r : ℕ) :
    phi1List ((subBlock m n).take r) ≤ (m : ℝ) := by
  cases r with
  | zero => simp
  | succ s =>
    rw [subBlock_def, List.take_succ_cons, List.take_replicate,
      show m :: List.replicate (min s n) 1 = [m] ++ List.replicate (min s n) 1 from rfl,
      phi1List_append, phi1List_singleton, phi1List_replicate_one]
    have h1 : (1 - kappa1) * ((min s n : ℕ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [kappa1_sub_one_pos]) (Nat.cast_nonneg _)
    linarith [kappa1_pos]

private theorem phi1List_flatten_replicate (q : ℕ) (S : List ℕ) :
    phi1List ((List.replicate q S).flatten) = (q : ℝ) * phi1List S := by
  induction q with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, phi1List_append, ih]; push_cast; ring

private theorem phi1List_take_rep_subBlock_le {m n : ℕ} (hphi : 0 ≤ phi1List (subBlock m n))
    (q r : ℕ) :
    phi1List (((List.replicate q (subBlock m n)).flatten).take r) ≤
      phi1List ((List.replicate q (subBlock m n)).flatten) + (m : ℝ) := by
  induction q generalizing r with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.take_append, phi1List_append]
    by_cases hr : r ≤ (subBlock m n).length
    · rw [show r - (subBlock m n).length = 0 by omega, List.take_zero, phi1List_nil,
        phi1List_append]
      have hrep_nn : 0 ≤ phi1List ((List.replicate k (subBlock m n)).flatten) := by
        rw [phi1List_flatten_replicate]; exact mul_nonneg (Nat.cast_nonneg _) hphi
      linarith [phi1List_take_subBlock_le m n r]
    · rw [List.take_of_length_le (by omega), phi1List_append]
      linarith [ih (r - (subBlock m n).length)]

/-! ### Modified Minimax Sequence `dMod` and Parameter Calibration -/

/-- Auxiliary density parameter `α(ε₀) = κ₄² (1 + ε₀ / 8) = ((κ₁ - 1) / log 2) (1 + ε₀ / 8)`. -/
noncomputable def sbAlpha (ε₀ : ℝ) : ℝ := kappa4 ^ 2 * (1 + ε₀ / 8)

/-- Defining equation for `sbAlpha`. -/
theorem sbAlpha_def (ε₀ : ℝ) : sbAlpha ε₀ = kappa4 ^ 2 * (1 + ε₀ / 8) := by rfl

/-- Positivity of `sbAlpha ε₀` for `0 < ε₀`. -/
theorem sbAlpha_pos {ε₀ : ℝ} (hε : 0 < ε₀) : 0 < sbAlpha ε₀ := by
  rw [sbAlpha_def]; have := kappa4_pos; positivity

/-- Reciprocal optimization parameter `η(ε₀) = 1 / α(ε₀)`. -/
noncomputable def sbEta (ε₀ : ℝ) : ℝ := 1 / sbAlpha ε₀

/-- Defining equation for `sbEta`. -/
theorem sbEta_def (ε₀ : ℝ) : sbEta ε₀ = 1 / sbAlpha ε₀ := by rfl

/-- Positivity of `sbEta ε₀` for `0 < ε₀`. -/
theorem sbEta_pos {ε₀ : ℝ} (hε : 0 < ε₀) : 0 < sbEta ε₀ := div_pos one_pos (sbAlpha_pos hε)

/-- Product identity `sbAlpha ε₀ * sbEta ε₀ = 1` for `0 < ε₀`. -/
theorem sbAlpha_mul_sbEta {ε₀ : ℝ} (hε : 0 < ε₀) : sbAlpha ε₀ * sbEta ε₀ = 1 := by
  rw [sbEta_def, mul_one_div_cancel (ne_of_gt (sbAlpha_pos hε))]

/-- Section 7 modified minimax sequence `dMod`: sets `dMod 1 = optD lam eta 2` and
`dMod k = optD lam eta k` for `k ≠ 1`. -/
noncomputable def dMod (lam eta : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then optD lam eta 2 else optD lam eta k

/-- Defining equation for `dMod`. -/
theorem dMod_def (lam eta : ℝ) (k : ℕ) :
    dMod lam eta k = if k = 1 then optD lam eta 2 else optD lam eta k := by rfl

/-- Value `dMod lam eta 1 = optD lam eta 2`. -/
@[simp] theorem dMod_one (lam eta : ℝ) : dMod lam eta 1 = optD lam eta 2 := by simp [dMod]

/-- For `k ≠ 1`, `dMod lam eta k = optD lam eta k`. -/
theorem dMod_of_ne_one {lam eta : ℝ} {k : ℕ} (hk : k ≠ 1) :
    dMod lam eta k = optD lam eta k := by
  rw [dMod_def, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]

private theorem optE_two_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {k : ℕ} (hk : 2 ≤ k) :
    optE lam 2 ≤ optE lam k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; exact le_rfl
    · exact (ih (by omega)).trans (optE_strictMono_step hlam0 hlam1 (by omega)).le

/-- Lower bound `optD lam eta 2 ≤ dMod lam eta k` for all `1 ≤ k`. -/
theorem optD_two_le_dMod {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {k : ℕ} (hk : 1 ≤ k) : optD lam eta 2 ≤ dMod lam eta k := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · rw [dMod_of_ne_one hk1, optD_def, optD_def]
    exact div_le_div_of_nonneg_right (optE_two_le hlam0 hlam1 (by omega)) (Real.sqrt_nonneg eta)

/-- Positivity `0 < dMod lam eta k` for `0 < lam < 1`, `0 < eta`, and `1 ≤ k`. -/
theorem dMod_pos {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (heta : 0 < eta)
    {k : ℕ} (hk : 1 ≤ k) : 0 < dMod lam eta k :=
  lt_of_lt_of_le (optD_pos hlam0 hlam1 heta le_rfl) (optD_two_le_dMod hlam0 hlam1 hk)

/-- Uniform upper bound `dMod lam eta k < √2 / √eta` for `0 < lam < 1` and `0 < eta`. -/
theorem dMod_lt_sqrt_two_div {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (heta : 0 < eta)
    (k : ℕ) : dMod lam eta k < Real.sqrt 2 / Real.sqrt eta := by
  rw [dMod_def]; split_ifs <;> rw [optD_def]
  · exact div_lt_div_of_pos_right (optE_lt_sqrt_two hlam0 hlam1 2) (Real.sqrt_pos.mpr heta)
  · exact div_lt_div_of_pos_right (optE_lt_sqrt_two hlam0 hlam1 k) (Real.sqrt_pos.mpr heta)

/-- Section 7 weighted sum inequality for the modified minimax sequence `dMod`: for `0 < lam < 1`,
`0 < eta`, `2 ≤ N`, and every `k ∈ Icc 1 N`,
`(1 - lam) * (∑ j ∈ Icc k N, lam ^ (j - 1) / dMod lam eta j) + eta * dMod lam eta k <
  (1 / lam) * (√(2 * eta) + 2 * √(eta * (1 - lam)))`. -/
theorem sum_dMod_lt {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (heta : 0 < eta)
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : k ∈ Icc 1 N) :
    (1 - lam) * (∑ j ∈ Icc k N, lam ^ (j - 1) / dMod lam eta j) + eta * dMod lam eta k <
      (1 / lam) * (Real.sqrt (2 * eta) + 2 * Real.sqrt (eta * (1 - lam))) := by
  simp only [mem_Icc] at hk
  have hsplit : Icc k N = insert k (Icc (k + 1) N) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
  have htail : ∑ j ∈ Icc (k + 1) N, lam ^ (j - 1) / dMod lam eta j =
      (1 / lam) * (∑ j ∈ Icc (k + 1) N, lam ^ j / dMod lam eta j) := by
    rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
    simp only [mem_Icc] at hj
    have hpow : lam ^ j = lam ^ (j - 1) * lam := by
      rw [← pow_succ, show j - 1 + 1 = j by omega]
    rw [hpow]; field_simp [ne_of_gt hlam0]
  have h1ml : 0 < 1 - lam := sub_pos.mpr hlam1
  have hhead : (1 - lam) * (lam ^ (k - 1) / dMod lam eta k) ≤
      (1 / lam) * Real.sqrt (eta * (1 - lam)) := by
    have hdiv1 : lam ^ (k - 1) / dMod lam eta k ≤ 1 / optD lam eta 2 :=
      (div_le_div_of_nonneg_right (pow_le_one₀ hlam0.le hlam1.le)
        (dMod_pos hlam0 hlam1 heta hk.1).le).trans
        (div_le_div_of_nonneg_left zero_le_one (optD_pos hlam0 hlam1 heta le_rfl)
          (optD_two_le_dMod hlam0 hlam1 hk.1))
    refine (mul_le_mul_of_nonneg_left hdiv1 h1ml.le).trans_eq ?_
    rw [optD_two, Real.sqrt_mul h1ml.le, Real.sqrt_sq hlam0.le, Real.sqrt_mul heta.le]
    have hne1 : Real.sqrt (1 - lam) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1ml)
    have hne2 : Real.sqrt eta ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr heta)
    field_simp [hne1, hne2, ne_of_gt hlam0]; nlinarith [Real.mul_self_sqrt h1ml.le]
  have hcomb_lt : combTildePhi lam eta N (dMod lam eta) k <
      Real.sqrt (2 * eta) + Real.sqrt (eta * (1 - lam)) := by
    rw [show dMod lam eta = fun j ↦ if j = 1 then optD lam eta 2 else optD lam eta j from
      funext fun j ↦ dMod_def lam eta j]
    exact combTildePhi_optD_mod1_lt hlam0 hlam1 heta hN k (mem_Icc.mpr hk)
  have hetad : eta * dMod lam eta k ≤ (1 / lam) * (eta * dMod lam eta k) := by
    have := (one_le_div hlam0).mpr hlam1.le
    nlinarith [mul_nonneg heta.le (dMod_pos hlam0 hlam1 heta hk.1).le]
  have hbody : (1 - lam) * (∑ j ∈ Icc (k + 1) N, lam ^ (j - 1) / dMod lam eta j) +
      eta * dMod lam eta k ≤ (1 / lam) * combTildePhi lam eta N (dMod lam eta) k := by
    rw [htail, combTildePhi_def]; linarith
  linarith [mul_lt_mul_of_pos_left hcomb_lt (by positivity : 0 < 1 / lam)]

private theorem exists_lam_N {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4) :
    ∃ (lam : ℝ) (N : ℕ), 1 / 2 < lam ∧ lam < 1 ∧ 2 ≤ N ∧
      (1 / lam) * (Real.sqrt (2 * sbEta ε₀) + 2 * Real.sqrt (sbEta ε₀ * (1 - lam))) *
        sbAlpha ε₀ < (Real.sqrt 2 + ε₀ / 3) * kappa4 ∧
      lam ^ N ≤ 1 / 4 ∧ lam ^ N / (1 - ε₀ / 20) ≤ (ε₀ / 36) ^ 2 := by
  have hα := sbAlpha_pos hε0; have hk4 := kappa4_pos
  have hα_sqrt : ∀ c : ℝ, 0 ≤ c → sbAlpha ε₀ * Real.sqrt (sbEta ε₀ * c) =
      Real.sqrt (sbAlpha ε₀ * c) := fun c hc ↦ by
    conv_lhs => rw [← Real.sqrt_sq hα.le]
    rw [← Real.sqrt_mul (sq_nonneg _), sbEta_def]; congr 1; field_simp [ne_of_gt hα]
  set A : ℝ := sbAlpha ε₀ * Real.sqrt (2 * sbEta ε₀)
  set B : ℝ := (Real.sqrt 2 + ε₀ / 3) * kappa4
  have hA_eq : A = Real.sqrt (2 * (1 + ε₀ / 8)) * kappa4 := by
    have hprod : sbAlpha ε₀ * Real.sqrt (2 * sbEta ε₀) = Real.sqrt (2 * sbAlpha ε₀) := by
      rw [mul_comm 2 (sbEta ε₀), hα_sqrt 2 (by norm_num), mul_comm]
    rw [show A = sbAlpha ε₀ * Real.sqrt (2 * sbEta ε₀) from rfl, hprod, sbAlpha_def,
      show 2 * (kappa4 ^ 2 * (1 + ε₀ / 8)) = 2 * (1 + ε₀ / 8) * kappa4 ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hk4.le]
  have hA_lt_B : A < B := by
    rw [hA_eq]; refine mul_lt_mul_of_pos_right ?_ hk4
    rw [Real.sqrt_lt' (by positivity)]
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hA_pos : 0 < A := mul_pos hα (Real.sqrt_pos.mpr (mul_pos two_pos (sbEta_pos hε0)))
  set g : ℝ := B - A; have hg : 0 < g := sub_pos.mpr hA_lt_B
  set δ : ℝ := min (1 / 4) (min (g / (6 * A)) ((g / 12) ^ 2 / sbAlpha ε₀))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  set lam : ℝ := 1 - δ; have hlam_pos : 0 < lam := by linarith
  have hterm1 : (1 / lam) * A ≤ A + g / 3 := by
    have h1_div : 1 / lam ≤ 1 + 2 * δ := by rw [div_le_iff₀ hlam_pos]; nlinarith
    have h1 := mul_le_mul_of_nonneg_right h1_div hA_pos.le
    have h2 : δ ≤ g / (6 * A) := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : 2 * δ * A ≤ g / 3 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 two_pos.le) hA_pos.le).trans_eq
        (by field_simp [ne_of_gt hA_pos]; ring)
    linarith
  have hterm2 : (1 / lam) * (2 * Real.sqrt (sbEta ε₀ * (1 - lam))) * sbAlpha ε₀ ≤ g / 3 := by
    rw [show (1 / lam) * (2 * Real.sqrt (sbEta ε₀ * (1 - lam))) * sbAlpha ε₀ =
      (2 / lam) * (sbAlpha ε₀ * Real.sqrt (sbEta ε₀ * δ)) by
        rw [show 1 - lam = δ by ring]; ring,
      hα_sqrt δ hδ_pos.le]
    have h2lam : 2 / lam ≤ 4 := by rw [div_le_iff₀ hlam_pos]; linarith
    have hrad : Real.sqrt (sbAlpha ε₀ * δ) ≤ g / 12 := by
      have hδ3 : δ ≤ (g / 12) ^ 2 / sbAlpha ε₀ := (min_le_right _ _).trans (min_le_right _ _)
      rw [Real.sqrt_le_left (by positivity)]; linarith [(le_div_iff₀ hα).mp hδ3]
    exact (mul_le_mul h2lam hrad (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsum_lt : (1 / lam) * (Real.sqrt (2 * sbEta ε₀) + 2 * Real.sqrt (sbEta ε₀ * (1 - lam))) *
      sbAlpha ε₀ < B := by
    have : (1 / lam) * (Real.sqrt (2 * sbEta ε₀) + 2 * Real.sqrt (sbEta ε₀ * (1 - lam))) *
        sbAlpha ε₀ = (1 / lam) * A +
        (1 / lam) * (2 * Real.sqrt (sbEta ε₀ * (1 - lam))) * sbAlpha ε₀ := by dsimp [A]; ring
    linarith
  set target : ℝ := min (1 / 4 : ℝ) ((1 - ε₀ / 20) * (ε₀ / 36) ^ 2)
  have htarget_pos : 0 < target :=
    lt_min (by norm_num) (mul_pos (by linarith) (sq_pos_of_pos (by positivity)))
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hlam_pos.le (by linarith : lam < 1) htarget_pos
  have hpow_le : lam ^ max 2 N₀ ≤ target :=
    (pow_le_pow_of_le_one hlam_pos.le (by linarith) (le_max_right 2 N₀)).trans hN₀.le
  refine ⟨lam, max 2 N₀, by linarith, by linarith, le_max_left 2 N₀, hsum_lt,
    hpow_le.trans (min_le_left _ _), ?_⟩
  rw [div_le_iff₀ (by linarith : 0 < 1 - ε₀ / 20)]
  linarith [hpow_le.trans (min_le_right _ _)]

/-! ### Superblock Construction and Single-Superblock Estimates -/

/-- Number `n_k(T)` of trailing `1`s in each sub-block of block `B_k(T)`. -/
noncomputable def sbN (ε₀ lam : ℝ) (k T : ℕ) : ℕ :=
  Nat.ceil ((dMod lam (sbEta ε₀) k / (kappa1 - 1)) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)))

/-- Defining equation for `sbN`. -/
theorem sbN_def (ε₀ lam : ℝ) (k T : ℕ) : sbN ε₀ lam k T =
    Nat.ceil ((dMod lam (sbEta ε₀) k / (kappa1 - 1)) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ))) := by
  rfl

/-- Leading partial quotient `m_k(T)` of each sub-block of block `B_k(T)`. -/
noncomputable def sbM (ε₀ lam : ℝ) (k T : ℕ) : ℕ :=
  Nat.floor ((kappa1 - 1) * (sbN ε₀ lam k T : ℝ) + kappa1 +
    (Real.log (T : ℝ) / Real.log 2) * (1 + ε₀ / 8))

/-- Defining equation for `sbM`. -/
theorem sbM_def (ε₀ lam : ℝ) (k T : ℕ) : sbM ε₀ lam k T =
    Nat.floor ((kappa1 - 1) * (sbN ε₀ lam k T : ℝ) + kappa1 +
      (Real.log (T : ℝ) / Real.log 2) * (1 + ε₀ / 8)) := by rfl

/-- Repetition count `q_k(T)` of `subBlock (sbM ε₀ lam k T) (sbN ε₀ lam k T)` in block `B_k(T)`. -/
noncomputable def sbQ (ε₀ lam : ℝ) (k T : ℕ) : ℕ :=
  Nat.floor ((T : ℝ) * (1 - lam) * lam ^ (k - 1) / ((sbN ε₀ lam k T : ℝ) + 1))

/-- Defining equation for `sbQ`. -/
theorem sbQ_def (ε₀ lam : ℝ) (k T : ℕ) : sbQ ε₀ lam k T =
    Nat.floor ((T : ℝ) * (1 - lam) * lam ^ (k - 1) / ((sbN ε₀ lam k T : ℝ) + 1)) := by rfl

/-- The `k`-th constituent block `B_k(T)` (`\label{B1kstruct}`) of a superblock at scale `T`. -/
noncomputable def sbBlock (ε₀ lam : ℝ) (k T : ℕ) : List ℕ :=
  (List.replicate (sbQ ε₀ lam k T) (subBlock (sbM ε₀ lam k T) (sbN ε₀ lam k T))).flatten

/-- Defining equation for `sbBlock`. -/
theorem sbBlock_def (ε₀ lam : ℝ) (k T : ℕ) : sbBlock ε₀ lam k T =
    (List.replicate (sbQ ε₀ lam k T) (subBlock (sbM ε₀ lam k T) (sbN ε₀ lam k T))).flatten := by
  rfl

/-- The full superblock `SB(T) = B_N(T) ++ B_{N-1}(T) ++ ... ++ B_1(T)` at scale `T`. -/
noncomputable def superblockList (ε₀ lam : ℝ) (N T : ℕ) : List ℕ :=
  ((List.range N).map fun r ↦ sbBlock ε₀ lam (N - r) T).flatten

/-- Defining equation for `superblockList`. -/
theorem superblockList_def (ε₀ lam : ℝ) (N T : ℕ) : superblockList ε₀ lam N T =
    ((List.range N).map fun r ↦ sbBlock ε₀ lam (N - r) T).flatten := by rfl

private theorem log_ge_four_log_two {T : ℕ} (hT : 16 ≤ T) :
    4 * Real.log 2 ≤ Real.log (T : ℝ) := by
  have h16 : (2 ^ 4 : ℝ) ≤ (T : ℝ) := by norm_num; exact_mod_cast hT
  simpa [Real.log_pow] using Real.log_le_log (by norm_num) h16

private theorem dMod_lt_sqrt_two_alpha {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (k : ℕ) : dMod lam (sbEta ε₀) k < Real.sqrt (2 * sbAlpha ε₀) := by
  have heq : Real.sqrt 2 / Real.sqrt (sbEta ε₀) = Real.sqrt (2 * sbAlpha ε₀) := by
    rw [sbEta_def, one_div, Real.sqrt_inv, div_inv_eq_mul, ← Real.sqrt_mul (by norm_num)]
  linarith [dMod_lt_sqrt_two_div hlam0 hlam1 (sbEta_pos hε0) k]

private theorem sbSubBlock_phi1_bounds {ε₀ lam : ℝ} (hε0 : 0 < ε₀) {k T : ℕ} (hT : 16 ≤ T) :
    (Real.log (T : ℝ) / Real.log 2) * (1 + ε₀ / 8) - 1 <
        phi1List (subBlock (sbM ε₀ lam k T) (sbN ε₀ lam k T)) ∧
      phi1List (subBlock (sbM ε₀ lam k T) (sbN ε₀ lam k T)) ≤
        (Real.log (T : ℝ) / Real.log 2) * (1 + ε₀ / 8) := by
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogT : 0 ≤ Real.log (T : ℝ) := by linarith [log_ge_four_log_two hT]
  have hk1 := kappa1_sub_one_pos; have hk := kappa1_pos
  have hlo := Nat.lt_floor_add_one ((kappa1 - 1) * (sbN ε₀ lam k T : ℝ) + kappa1 +
    (Real.log (T : ℝ) / Real.log 2) * (1 + ε₀ / 8))
  have hhi := Nat.floor_le (by positivity :
    0 ≤ (kappa1 - 1) * (sbN ε₀ lam k T : ℝ) + kappa1 +
      (Real.log (T : ℝ) / Real.log 2) * (1 + ε₀ / 8))
  rw [← sbM_def] at hlo hhi; rw [phi1List_subBlock]; constructor <;> linarith

private theorem sbSubBlock_phi1_pos {ε₀ lam : ℝ} (hε0 : 0 < ε₀) {k T : ℕ} (hT : 16 ≤ T) :
    0 < phi1List (subBlock (sbM ε₀ lam k T) (sbN ε₀ lam k T)) := by
  have hdiv : 4 ≤ Real.log (T : ℝ) / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (log_ge_four_log_two hT)
  nlinarith [(sbSubBlock_phi1_bounds (lam := lam) (k := k) hε0 hT).1]

private theorem one_le_sbM {ε₀ lam : ℝ} (hε0 : 0 < ε₀) {k T : ℕ} (hT : 16 ≤ T) :
    1 ≤ sbM ε₀ lam k T := by
  have hdiv : 4 ≤ Real.log (T : ℝ) / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (log_ge_four_log_two hT)
  have hnn : 0 ≤ (kappa1 - 1) * (sbN ε₀ lam k T : ℝ) :=
    mul_nonneg kappa1_sub_one_pos.le (Nat.cast_nonneg _)
  rw [sbM_def]; exact Nat.le_floor (by nlinarith [kappa1_pos])

/-- Exact single-block deviation upper bound (zero approximation error):
for `0 < ε₀`, `0 < lam < 1`, `1 ≤ k`, and `16 ≤ T`,
`phi1List (sbBlock ε₀ lam k T) ≤
  sbAlpha ε₀ * (1 - lam) * (lam ^ (k - 1) / dMod lam (sbEta ε₀) k) * √(T * log T)`. -/
theorem sbBlock_phi1_le {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {k T : ℕ} (hk : 1 ≤ k) (hT : 16 ≤ T) :
    phi1List (sbBlock ε₀ lam k T) ≤
      sbAlpha ε₀ * (1 - lam) * (lam ^ (k - 1) / dMod lam (sbEta ε₀) k) *
        Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
  rw [sbBlock_def, phi1List_flatten_replicate]
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT : 0 < Real.log (T : ℝ) := by linarith [log_ge_four_log_two hT]
  have hsqrt_pos : 0 < Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hd_pos := dMod_pos hlam0 hlam1 (sbEta_pos hε0) hk; have hk1 := kappa1_sub_one_pos
  have hq_le : (sbQ ε₀ lam k T : ℝ) ≤
      (T : ℝ) * (1 - lam) * lam ^ (k - 1) / ((sbN ε₀ lam k T : ℝ) + 1) := by
    rw [sbQ_def]; exact Nat.floor_le (by positivity)
  have hn_lo : (dMod lam (sbEta ε₀) k / (kappa1 - 1)) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) ≤
      (sbN ε₀ lam k T : ℝ) + 1 := by
    have := Nat.le_ceil
      ((dMod lam (sbEta ε₀) k / (kappa1 - 1)) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)))
    rw [← sbN_def] at this; linarith
  refine (mul_le_mul (hq_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hn_lo))
    (sbSubBlock_phi1_bounds (lam := lam) (k := k) hε0 hT).2
    (sbSubBlock_phi1_pos (lam := lam) (k := k) hε0 hT).le (by positivity)).trans_eq ?_
  rw [sbAlpha_def, kappa4_sq]
  have hsq : Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) =
      (T : ℝ) * Real.log (T : ℝ) := Real.mul_self_sqrt (by positivity)
  field_simp [ne_of_gt hd_pos, ne_of_gt hk1, ne_of_gt hsqrt_pos, ne_of_gt hlog2]; nlinarith

private theorem sum_range_reverse (N : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range N, f (N - r) = ∑ k ∈ Icc 1 N, f k := by
  refine sum_nbij (fun r ↦ N - r) (fun r hr ↦ ?_) (fun a ha b hb hab ↦ ?_)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_range, mem_Icc] at hr ⊢; omega
  · simp only [mem_coe, mem_range] at ha hb; dsimp only at hab; omega
  · simp only [mem_Icc, Set.mem_image, mem_coe, mem_range] at hk ⊢
    exact ⟨N - k, by omega, by omega⟩

/-- Two-sided length bounds for a superblock at scale `T`:
`T * (1 - lam ^ N) - ∑ k ∈ Icc 1 N, (sbN ε₀ lam k T + 1) ≤ |SB(T)| ≤ T * (1 - lam ^ N)`. -/
theorem superblock_length_bounds {ε₀ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N T : ℕ) :
    (T : ℝ) * (1 - lam ^ N) - ∑ k ∈ Icc 1 N, ((sbN ε₀ lam k T : ℝ) + 1) ≤
        ((superblockList ε₀ lam N T).length : ℝ) ∧
      ((superblockList ε₀ lam N T).length : ℝ) ≤ (T : ℝ) * (1 - lam ^ N) := by
  have hlen : ((superblockList ε₀ lam N T).length : ℝ) =
      ∑ k ∈ Icc 1 N, (sbQ ε₀ lam k T : ℝ) * ((sbN ε₀ lam k T : ℝ) + 1) := by
    rw [superblockList_def, List.length_flatten, List.map_map,
      show ((List.range N).map (List.length ∘ fun r ↦ sbBlock ε₀ lam (N - r) T)).sum =
        ∑ r ∈ range N, (sbBlock ε₀ lam (N - r) T).length by
        rw [← List.sum_toFinset _ List.nodup_range]; simp [List.toFinset_range], Nat.cast_sum]
    have hterm : ∀ r, ((sbBlock ε₀ lam (N - r) T).length : ℝ) =
        (sbQ ε₀ lam (N - r) T : ℝ) * ((sbN ε₀ lam (N - r) T : ℝ) + 1) := fun r ↦ by
      rw [sbBlock_def, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
        subBlock_length]; push_cast; ring
    simp_rw [hterm]
    exact sum_range_reverse N fun k ↦ (sbQ ε₀ lam k T : ℝ) * ((sbN ε₀ lam k T : ℝ) + 1)
  have hgeom : (T : ℝ) * (1 - lam ^ N) = ∑ k ∈ Icc 1 N, (T : ℝ) * (1 - lam) * lam ^ (k - 1) := by
    rw [← sum_Icc_one_geom_sub (r := lam) N, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hlen, hgeom]; constructor
  · rw [← sum_sub_distrib]; refine sum_le_sum fun k _ ↦ ?_
    have hlt := Nat.lt_floor_add_one
      ((T : ℝ) * (1 - lam) * lam ^ (k - 1) / ((sbN ε₀ lam k T : ℝ) + 1))
    rw [← sbQ_def] at hlt
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (sbN ε₀ lam k T : ℝ) + 1)).mp hlt]
  · refine sum_le_sum fun k _ ↦ (le_div_iff₀ (by positivity : (0 : ℝ) < _)).mp ?_
    rw [sbQ_def]; exact Nat.floor_le (by positivity)

private theorem sbM_upper_bound {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    {k T : ℕ} (hT : 16 ≤ T) :
    (sbM ε₀ lam k T : ℝ) ≤
      dMod lam (sbEta ε₀) k * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) + 6 * Real.log (T : ℝ) := by
  have hk1 := kappa1_sub_one_pos; have hk1_lt := kappa1_lt_three_halves; have hk := kappa1_pos
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogT_ge : 2 ≤ Real.log (T : ℝ) := by linarith [log_ge_four_log_two hT, half_lt_log_two]
  have hm_le : (sbM ε₀ lam k T : ℝ) ≤ (kappa1 - 1) * (sbN ε₀ lam k T : ℝ) + kappa1 +
      (Real.log (T : ℝ) / Real.log 2) * (1 + ε₀ / 8) := by
    rw [sbM_def]; exact Nat.floor_le (by positivity)
  have hd_nn : 0 ≤ dMod lam (sbEta ε₀) k := by rw [dMod_def]; split_ifs <;> exact optD_nonneg _ _ _
  have hmul_n : (kappa1 - 1) * (sbN ε₀ lam k T : ℝ) ≤
      dMod lam (sbEta ε₀) k * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) + (kappa1 - 1) :=
    (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le hk1.le).trans_eq
      (by field_simp [ne_of_gt hk1])
  have hdiv : Real.log (T : ℝ) / Real.log 2 ≤ 2 * Real.log (T : ℝ) := by
    rw [div_le_iff₀ hlog2]; nlinarith [half_lt_log_two]
  nlinarith

private theorem sbBlock_tail_sum_add_m_le {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {N T : ℕ} (hN : 2 ≤ N) (hT : 16 ≤ T)
    (hlam_bound : (1 / lam) *
      (Real.sqrt (2 * sbEta ε₀) + 2 * Real.sqrt (sbEta ε₀ * (1 - lam))) * sbAlpha ε₀ <
        (Real.sqrt 2 + ε₀ / 3) * kappa4)
    (hlog_bound : 6 * Real.log (T : ℝ) ≤
      (ε₀ / 6) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)))
    {k : ℕ} (hk : k ∈ Icc 1 N) :
    (∑ j ∈ Icc k N, phi1List (sbBlock ε₀ lam j T)) + (sbM ε₀ lam k T : ℝ) ≤
      (Real.sqrt 2 + ε₀ / 2) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
  have hsum_le : ∑ j ∈ Icc k N, phi1List (sbBlock ε₀ lam j T) ≤
      sbAlpha ε₀ * (1 - lam) * (∑ j ∈ Icc k N, lam ^ (j - 1) / dMod lam (sbEta ε₀) j) *
        Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
    rw [mul_sum, sum_mul]; refine sum_le_sum fun j hj ↦ ?_
    simp only [mem_Icc] at hk hj
    linarith [sbBlock_phi1_le hε0 hlam0 hlam1 (k := j) (by omega) hT]
  have hcomb : sbAlpha ε₀ * (1 - lam) * (∑ j ∈ Icc k N, lam ^ (j - 1) / dMod lam (sbEta ε₀) j) +
      dMod lam (sbEta ε₀) k < (Real.sqrt 2 + ε₀ / 3) * kappa4 := by
    have hre : sbAlpha ε₀ * (1 - lam) *
        (∑ j ∈ Icc k N, lam ^ (j - 1) / dMod lam (sbEta ε₀) j) + dMod lam (sbEta ε₀) k =
        ((1 - lam) * (∑ j ∈ Icc k N, lam ^ (j - 1) / dMod lam (sbEta ε₀) j) +
          sbEta ε₀ * dMod lam (sbEta ε₀) k) * sbAlpha ε₀ := by
      have : sbEta ε₀ * dMod lam (sbEta ε₀) k * sbAlpha ε₀ = dMod lam (sbEta ε₀) k := by
        rw [show sbEta ε₀ * dMod lam (sbEta ε₀) k * sbAlpha ε₀ =
          (sbAlpha ε₀ * sbEta ε₀) * dMod lam (sbEta ε₀) k by ring, sbAlpha_mul_sbEta hε0, one_mul]
      linarith
    rw [hre]
    exact (mul_lt_mul_of_pos_right (sum_dMod_lt hlam0 hlam1 (sbEta_pos hε0) hN hk)
      (sbAlpha_pos hε0)).trans hlam_bound
  linarith [mul_le_mul_of_nonneg_right hcomb.le (Real.sqrt_nonneg ((T : ℝ) * Real.log (T : ℝ))),
    sbM_upper_bound (lam := lam) (k := k) hε0 hε1 hT]

/-- Uniform superblock prefix deviation bound (`\label{mainineqprimecontranew3fori2}` and
`\label{mainineqprimecontranew3fori}`): every prefix of `superblockList ε₀ lam N T` has `phi1List`
at most `(√2 + ε₀ / 2) * κ₄ * √(T * log T)`. -/
theorem superblock_prefix_phi1_le {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {N T : ℕ} (hN : 2 ≤ N) (hT : 16 ≤ T)
    (hlam_bound : (1 / lam) *
      (Real.sqrt (2 * sbEta ε₀) + 2 * Real.sqrt (sbEta ε₀ * (1 - lam))) * sbAlpha ε₀ <
        (Real.sqrt 2 + ε₀ / 3) * kappa4)
    (hlog_bound : 6 * Real.log (T : ℝ) ≤
      (ε₀ / 6) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ))) (p : ℕ) :
    phi1List ((superblockList ε₀ lam N T).take p) ≤
      (Real.sqrt 2 + ε₀ / 2) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
  have hphi_range : ∀ r : ℕ,
      phi1List (((List.range r).map fun s ↦ sbBlock ε₀ lam (N - s) T).flatten) =
        ∑ s ∈ range r, phi1List (sbBlock ε₀ lam (N - s) T) := fun r ↦ by
    induction r with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, phi1List_append, ih, Finset.sum_range_succ]
  suffices h : ∀ r ≤ N, ∀ q : ℕ,
      phi1List ((((List.range r).map fun s ↦ sbBlock ε₀ lam (N - s) T).flatten).take q) ≤
        (Real.sqrt 2 + ε₀ / 2) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) by
    rw [superblockList_def]; exact h N le_rfl p
  intro r hr; induction r with
  | zero =>
    intro q; simp only [List.range_zero, List.map_nil, List.flatten_nil, List.take_nil,
      phi1List_nil]; have := kappa4_pos; positivity
  | succ m ih =>
    intro q; rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.take_append]
    set pref := ((List.range m).map fun s ↦ sbBlock ε₀ lam (N - s) T).flatten
    by_cases hq : q ≤ pref.length
    · rw [show q - pref.length = 0 by omega, List.take_zero, List.append_nil]; exact ih (by omega) q
    · rw [List.take_of_length_le (by omega), phi1List_append]
      have htail := phi1List_take_rep_subBlock_le
        (sbSubBlock_phi1_pos (lam := lam) (k := N - m) hε0 hT).le (sbQ ε₀ lam (N - m) T)
        (q - pref.length)
      rw [← sbBlock_def] at htail
      have hsum_pref : phi1List pref + phi1List (sbBlock ε₀ lam (N - m) T) =
          ∑ j ∈ Icc (N - m) N, phi1List (sbBlock ε₀ lam j T) := by
        rw [hphi_range m, ← Finset.sum_range_succ]
        refine sum_nbij (fun s ↦ N - s) (fun s hs ↦ ?_) (fun a ha b hb hab ↦ ?_)
          (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [mem_range, mem_Icc] at hs ⊢; omega
        · simp only [mem_coe, mem_range] at ha hb; dsimp only at hab; omega
        · simp only [mem_Icc, Set.mem_image, mem_coe, mem_range] at hj ⊢
          exact ⟨N - j, by omega, by omega⟩
      linarith [sbBlock_tail_sum_add_m_le hε0 hε1 hlam0 hlam1 hN hT hlam_bound hlog_bound
        (k := N - m) (mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- Full-superblock deviation upper bound (`\label{mainineqprimecontranew3fori}`):
`phi1List (superblockList ε₀ lam N T) ≤ (√2 + ε₀ / 2) * κ₄ * √(T * log T)`. -/
theorem superblock_phi1_le {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {N T : ℕ} (hN : 2 ≤ N) (hT : 16 ≤ T)
    (hlam_bound : (1 / lam) *
      (Real.sqrt (2 * sbEta ε₀) + 2 * Real.sqrt (sbEta ε₀ * (1 - lam))) * sbAlpha ε₀ <
        (Real.sqrt 2 + ε₀ / 3) * kappa4)
    (hlog_bound : 6 * Real.log (T : ℝ) ≤
      (ε₀ / 6) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ))) :
    phi1List (superblockList ε₀ lam N T) ≤
      (Real.sqrt 2 + ε₀ / 2) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
  simpa using superblock_prefix_phi1_le hε0 hε1 hlam0 hlam1 hN hT hlam_bound hlog_bound
    (superblockList ε₀ lam N T).length

/-- Sub-block continuant ratio decay (`\label{bikfract3orig}`): for sufficiently large scale `T`,
every nonempty prefix of every elementary sub-block in `SB(T)` satisfies
`2 * contRatio ((subBlock m_k n_k).take p) < 1 / 2`. -/
theorem superblock_subBlock_ratio_lt_half {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {k T : ℕ} (hT : 16 ≤ T)
    (hT_exp1 : Real.exp (16 / ε₀) ≤ (T : ℝ))
    (hT_log : 6 * Real.log (T : ℝ) ≤ (ε₀ / 6) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)))
    (hT_rpow : 4 * (Real.sqrt (2 * sbAlpha ε₀) + (ε₀ / 6) * kappa4 + 1) *
      Real.sqrt (Real.log (T : ℝ)) < (T : ℝ) ^ (ε₀ / 32))
    {p : ℕ} (hp1 : 1 ≤ p) (hplen : p ≤ (subBlock (sbM ε₀ lam k T) (sbN ε₀ lam k T)).length) :
    2 * contRatio ((subBlock (sbM ε₀ lam k T) (sbN ε₀ lam k T)).take p) < 1 / 2 := by
  set m := sbM ε₀ lam k T; set n := sbN ε₀ lam k T
  have htake : (subBlock m n).take p = subBlock m (p - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    rw [subBlock_def, subBlock_def, List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel,
      min_eq_left (by rw [subBlock_length] at hplen; omega)]
  rw [htake]
  have hpref := subBlock_prefix_ratio_le m n (p - 1) (by rw [subBlock_length] at hplen; omega)
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hphi_ge : (Real.log (T : ℝ) / Real.log 2) * (1 + ε₀ / 16) ≤ phi1List (subBlock m n) := by
    have hlogT_ge : 16 / ε₀ ≤ Real.log (T : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_exp1
    have hge1 : 16 / ε₀ ≤ Real.log (T : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith [mul_le_mul_of_nonneg_left log_two_lt_one.le (by positivity : (0 : ℝ) ≤ 16 / ε₀)]
    have h1 : 1 ≤ (Real.log (T : ℝ) / Real.log 2) * (ε₀ / 16) :=
      (by field_simp [ne_of_gt hε0] : (1 : ℝ) = (16 / ε₀) * (ε₀ / 16)).trans_le
        (mul_le_mul_of_nonneg_right hge1 (by positivity))
    linarith [(sbSubBlock_phi1_bounds (lam := lam) (k := k) hε0 hT).1]
  have hrpow_id : (Real.sqrt 2) ^ ((Real.log (T : ℝ) / Real.log 2) * (1 + ε₀ / 16)) =
      Real.sqrt (T : ℝ) * (T : ℝ) ^ (ε₀ / 32) := by
    rw [Real.rpow_def_of_pos hsq2_pos, Real.log_sqrt (by norm_num), Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hTpos, Real.rpow_def_of_pos hTpos, ← Real.exp_add]
    congr 1; field_simp [ne_of_gt hlog2]; ring
  have hden_ge : Real.sqrt (T : ℝ) * (T : ℝ) ^ (ε₀ / 32) ≤
      Real.goldenRatio * (Real.sqrt 2) ^ (phi1List (subBlock m n)) := by
    have hrpow_le : Real.sqrt (T : ℝ) * (T : ℝ) ^ (ε₀ / 32) ≤
        (Real.sqrt 2) ^ (phi1List (subBlock m n)) := by
      rw [← hrpow_id]
      exact Real.rpow_le_rpow_of_exponent_le
        ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)) hphi_ge
    simpa [one_mul] using mul_le_mul Real.one_lt_goldenRatio.le hrpow_le
      (by positivity) Real.goldenRatio_pos.le
  have hm_bound : 4 * ((m : ℝ) + 1) < Real.sqrt (T : ℝ) * (T : ℝ) ^ (ε₀ / 32) := by
    have hsqrt_ge1 : 1 ≤ Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hT16 : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      nlinarith [log_ge_four_log_two hT, half_lt_log_two]
    have h1 := mul_le_mul_of_nonneg_right (dMod_lt_sqrt_two_alpha hε0 hlam0 hlam1 k).le
      (Real.sqrt_nonneg ((T : ℝ) * Real.log (T : ℝ)))
    have hsplit : Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) =
        Real.sqrt (T : ℝ) * Real.sqrt (Real.log (T : ℝ)) := Real.sqrt_mul hTpos.le _
    calc 4 * ((m : ℝ) + 1)
        ≤ Real.sqrt (T : ℝ) * (4 * (Real.sqrt (2 * sbAlpha ε₀) + (ε₀ / 6) * kappa4 + 1) *
            Real.sqrt (Real.log (T : ℝ))) := by
          have : Real.sqrt (T : ℝ) * (4 * (Real.sqrt (2 * sbAlpha ε₀) + (ε₀ / 6) * kappa4 + 1) *
              Real.sqrt (Real.log (T : ℝ))) =
            4 * ((Real.sqrt (2 * sbAlpha ε₀) + (ε₀ / 6) * kappa4 + 1) *
              Real.sqrt ((T : ℝ) * Real.log (T : ℝ))) := by rw [hsplit]; ring
          linarith [sbM_upper_bound (lam := lam) (k := k) hε0 hε1 hT]
      _ < Real.sqrt (T : ℝ) * (T : ℝ) ^ (ε₀ / 32) :=
          mul_lt_mul_of_pos_left hT_rpow (Real.sqrt_pos.mpr hTpos)
  set D := Real.goldenRatio * (Real.sqrt 2) ^ (phi1List (subBlock m n))
  have hlt : 2 * (((m : ℝ) + 1) / D) < 1 / 2 := by
    rw [show 2 * (((m : ℝ) + 1) / D) = (2 * ((m : ℝ) + 1)) / D by ring,
      div_lt_div_iff₀ (mul_pos Real.goldenRatio_pos (Real.rpow_pos_of_pos hsq2_pos _))
        (by norm_num)]
    linarith
  linarith

/-! ### Infinite Block Concatenation, Scale Tower, and Main Construction -/

private def prefixBlocks (seg : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => prefixBlocks seg k ++ seg k

private theorem prefixBlocks_length_ge (seg : ℕ → List ℕ) (hpos : ∀ k, 1 ≤ (seg k).length)
    (k : ℕ) : k ≤ (prefixBlocks seg k).length := by
  induction k with
  | zero => simp [prefixBlocks]
  | succ m ih => simp only [prefixBlocks, List.length_append]; have := hpos m; omega

private theorem prefixBlocks_getElem_eq (seg : ℕ → List ℕ) {j k i : ℕ}
    (hij : i < (prefixBlocks seg j).length) (hik : i < (prefixBlocks seg k).length) :
    (prefixBlocks seg j)[i] = (prefixBlocks seg k)[i] := by
  have happ : ∀ {a b}, a ≤ b → ∃ t, prefixBlocks seg b = prefixBlocks seg a ++ t := by
    intro a b hab; induction b with
    | zero => obtain rfl : a = 0 := (by omega); exact ⟨[], by simp [prefixBlocks]⟩
    | succ m ih =>
      by_cases h : a ≤ m
      · obtain ⟨t, ht⟩ := ih h; exact ⟨t ++ seg m, by simp [prefixBlocks, ht]⟩
      · obtain rfl : a = m + 1 := (by omega); exact ⟨[], by simp⟩
  rcases le_total j k with h | h <;> obtain ⟨t, ht⟩ := happ h
  · simp only [ht, List.getElem_append_left hij]
  · simp only [ht, List.getElem_append_left hik]

private def concatSeq (seg : ℕ → List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if h : i < (prefixBlocks seg (i + 1)).length then (prefixBlocks seg (i + 1))[i] else 1

private theorem one_le_concatSeq (seg : ℕ → List ℕ) (hpos : ∀ k, 1 ≤ (seg k).length)
    (hmem : ∀ k, ∀ a ∈ seg k, 1 ≤ a) : ∀ n, 1 ≤ n → 1 ≤ concatSeq seg n := by
  have hall : ∀ k, ∀ a ∈ prefixBlocks seg k, 1 ≤ a := fun k ↦ by
    induction k with
    | zero => simp [prefixBlocks]
    | succ m ih =>
      intro a ha; rw [prefixBlocks, List.mem_append] at ha; exact ha.elim (ih a) (hmem m a)
  intro n hn; obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hi : i < (prefixBlocks seg (i + 1)).length :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (prefixBlocks_length_ge seg hpos (i + 1))
  rw [concatSeq, dite_eq_left hi]; exact hall (i + 1) _ (List.getElem_mem hi)

private theorem map_range_concatSeq_eq_take (seg : ℕ → List ℕ) (hpos : ∀ k, 1 ≤ (seg k).length)
    {m t : ℕ} (ht : t ≤ (prefixBlocks seg m).length) :
    (List.range t).map (fun i ↦ concatSeq seg (i + 1)) = (prefixBlocks seg m).take t := by
  refine List.ext_getElem (by simp [ht]) fun i hi1 _ ↦ ?_
  have hit : i < t := by simpa using hi1
  have hi_pb : i < (prefixBlocks seg (i + 1)).length :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (prefixBlocks_length_ge seg hpos (i + 1))
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, concatSeq, dite_eq_left hi_pb]
  exact prefixBlocks_getElem_eq seg hi_pb (lt_of_lt_of_le hit ht)

private theorem exists_seg_index (seg : ℕ → List ℕ) (hpos : ∀ k, 1 ≤ (seg k).length) (t : ℕ) :
    ∃ k, (prefixBlocks seg k).length ≤ t ∧ t < (prefixBlocks seg (k + 1)).length := by
  have hex : ∃ m, t < (prefixBlocks seg m).length :=
    ⟨t + 1, lt_of_lt_of_le (Nat.lt_succ_self t) (prefixBlocks_length_ge seg hpos (t + 1))⟩
  classical
  have hm : t < (prefixBlocks seg (Nat.find hex)).length := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := fun h0 ↦ by rw [h0, prefixBlocks, List.length_nil] at hm; omega
  refine ⟨Nat.find hex - 1, ?_, by rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega]⟩
  by_contra hlt
  exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) (not_le.mp hlt)

private noncomputable def sbState (ε₀ lam : ℝ) (N T₁ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (Nat.floor (lam ^ N * (T₁ : ℝ)), T₁)
  | k + 1 =>
    let st := sbState ε₀ lam N T₁ k
    let L' := st.1 + (superblockList ε₀ lam N st.2).length
    (L', Nat.ceil ((L' : ℝ) / lam ^ N))

private noncomputable def sbCumL (ε₀ lam : ℝ) (N T₁ k : ℕ) : ℕ := (sbState ε₀ lam N T₁ k).1
private noncomputable def sbScale (ε₀ lam : ℝ) (N T₁ k : ℕ) : ℕ := (sbState ε₀ lam N T₁ k).2

private theorem sbCumL_between {ε₀ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N T₁ k : ℕ) :
    lam ^ N * (sbScale ε₀ lam N T₁ k : ℝ) - 1 < (sbCumL ε₀ lam N T₁ k : ℝ) ∧
      (sbCumL ε₀ lam N T₁ k : ℝ) ≤ lam ^ N * (sbScale ε₀ lam N T₁ k : ℝ) := by
  have hpow_pos : 0 < lam ^ N := pow_pos hlam0 N
  cases k with
  | zero =>
    simp only [sbCumL, sbScale, sbState]
    exact ⟨by linarith [Nat.lt_floor_add_one (lam ^ N * (T₁ : ℝ))],
      Nat.floor_le (mul_nonneg hpow_pos.le (Nat.cast_nonneg _))⟩
  | succ m =>
    simp only [sbCumL, sbScale, sbState]
    set L' := (sbState ε₀ lam N T₁ m).1 + (superblockList ε₀ lam N (sbState ε₀ lam N T₁ m).2).length
    have hlo := (div_le_iff₀ hpow_pos).mp (Nat.le_ceil ((L' : ℝ) / lam ^ N))
    have hhi := mul_lt_mul_of_pos_left
      (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg L') hpow_pos.le)) hpow_pos
    have hcancel : lam ^ N * ((L' : ℝ) / lam ^ N + 1) = (L' : ℝ) + lam ^ N := by
      field_simp [ne_of_gt hpow_pos]
    have hpow_le : lam ^ N ≤ 1 := pow_le_one₀ hlam0.le hlam1.le
    exact ⟨by linarith, by linarith⟩

private noncomputable def sbSeg (ε₀ lam : ℝ) (N T₁ : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (sbCumL ε₀ lam N T₁ 0) 1
  | k + 1 => superblockList ε₀ lam N (sbScale ε₀ lam N T₁ k)

private theorem prefixBlocks_sbSeg_length (ε₀ lam : ℝ) (N T₁ k : ℕ) :
    (prefixBlocks (sbSeg ε₀ lam N T₁) (k + 1)).length = sbCumL ε₀ lam N T₁ k := by
  induction k with
  | zero => simp [prefixBlocks, sbSeg]
  | succ m ih => rw [prefixBlocks, List.length_append, ih]; rfl

private theorem sqrt_T_mul_log_aux {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {T : ℝ} (hT : 16 ≤ T)
    (hbig : (2 * A ^ 2 / B ^ 2) ^ 2 ≤ T) :
    A * Real.log T ≤ B * Real.sqrt (T * Real.log T) ∧
      A * Real.sqrt (T * Real.log T) ≤ B * T := by
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hmul : 2 * A ^ 2 ≤ B ^ 2 * Real.sqrt T := by
    have h1 := (Real.le_sqrt (by positivity) hTpos.le).mpr hbig
    linarith [(div_le_iff₀ (sq_pos_of_pos hB)).mp h1]
  have hsqT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
  have hlog2 := log_le_two_mul_sqrt hTpos
  constructor
  · have hsq : (A * Real.log T) ^ 2 ≤ (B * Real.sqrt (T * Real.log T)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      calc A ^ 2 * Real.log T ^ 2 = (A ^ 2 * Real.log T) * Real.log T := by ring
        _ ≤ (A ^ 2 * Real.log T) * (2 * Real.sqrt T) := by gcongr
        _ = (2 * A ^ 2) * (Real.sqrt T * Real.log T) := by ring
        _ ≤ (B ^ 2 * Real.sqrt T) * (Real.sqrt T * Real.log T) :=
            mul_le_mul_of_nonneg_right hmul (mul_nonneg (Real.sqrt_nonneg _) hlogT.le)
        _ = B ^ 2 * (T * Real.log T) := by rw [← mul_assoc, mul_assoc (B ^ 2), hsqT]; ring
    nlinarith [mul_nonneg hB.le (Real.sqrt_nonneg (T * Real.log T))]
  · have hsq : (A * Real.sqrt (T * Real.log T)) ^ 2 ≤ (B * T) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      calc A ^ 2 * (T * Real.log T) ≤ A ^ 2 * (T * (2 * Real.sqrt T)) := by gcongr
        _ = (2 * A ^ 2) * (T * Real.sqrt T) := by ring
        _ ≤ (B ^ 2 * Real.sqrt T) * (T * Real.sqrt T) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = B ^ 2 * (T * (Real.sqrt T * Real.sqrt T)) := by ring
        _ = B ^ 2 * T ^ 2 := by rw [hsqT]; ring
    nlinarith [mul_nonneg hA.le (Real.sqrt_nonneg (T * Real.log T)), mul_nonneg hB.le hTpos.le]

private theorem mul_sqrt_log_lt_rpow {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) {T : ℝ}
    (hT : 16 ≤ T) (hbig : Real.exp (Real.log (C ^ 2 / β) / β) < T) :
    C * Real.sqrt (Real.log T) < T ^ β := by
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog_gt : Real.log (C ^ 2 / β) / β < Real.log T := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hbig
  have hrpow_gt : C ^ 2 / β < T ^ β := by
    rw [Real.rpow_def_of_pos hTpos, mul_comm (Real.log T)]
    have := Real.exp_lt_exp.mpr ((div_lt_iff₀ hβ).mp hlog_gt)
    rwa [Real.exp_log (by positivity), mul_comm] at this
  have hrp_pos : 0 < T ^ β := Real.rpow_pos_of_pos hTpos β
  have hlog_rpow : Real.log T ≤ (1 / β) * T ^ β := by
    have hsub := Real.log_le_sub_one_of_pos hrp_pos
    rw [Real.log_rpow hTpos] at hsub
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hβ]; linarith
  have h1 : C ^ 2 * Real.log T ≤ (C ^ 2 / β) * T ^ β :=
    (mul_le_mul_of_nonneg_left hlog_rpow (sq_nonneg _)).trans_eq (by ring)
  have hsq : (C * Real.sqrt (Real.log T)) ^ 2 < (T ^ β) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlogT.le]; linarith [mul_lt_mul_of_pos_right hrpow_gt hrp_pos]
  nlinarith

private theorem exists_scale_threshold {ε₀ lam : ℝ} (hε0 : 0 < ε₀)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {N : ℕ} (hN : 2 ≤ N) :
    ∃ Tmin : ℕ, 16 ≤ Tmin ∧
      (∀ T, Tmin ≤ T →
        Real.exp (16 / ε₀) ≤ (T : ℝ) ∧ 2 * Real.exp (20 / ε₀) ≤ (T : ℝ) ∧
        2 / lam ^ N ≤ (T : ℝ) ∧
        6 * Real.log (T : ℝ) ≤ (ε₀ / 6) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) ∧
        4 * (Real.sqrt (2 * sbAlpha ε₀) + (ε₀ / 6) * kappa4 + 1) *
          Real.sqrt (Real.log (T : ℝ)) < (T : ℝ) ^ (ε₀ / 32) ∧
        1 + ∑ k ∈ Icc 1 N, ((sbN ε₀ lam k T : ℝ) + 1) ≤ (ε₀ / 20) * (T : ℝ) ∧
        ∀ k ∈ Icc 1 N, 1 ≤ sbQ ε₀ lam k T) := by
  have hk4 := kappa4_pos; have hk1 := kappa1_sub_one_pos; have hα := sbAlpha_pos hε0
  set c1 : ℝ := (ε₀ / 6) * kappa4
  set Cm : ℝ := 4 * (Real.sqrt (2 * sbAlpha ε₀) + (ε₀ / 6) * kappa4 + 1)
  set β : ℝ := ε₀ / 32
  set CN : ℝ := 1 + (N : ℝ) * (Real.sqrt (2 * sbAlpha ε₀) / (kappa1 - 1) + 2)
  set γ : ℝ := min (ε₀ / 20) ((1 - lam) * lam ^ (N - 1))
  have hc1 : 0 < c1 := by positivity
  have hCm : 0 < Cm := by positivity
  have hβ : 0 < β := by positivity
  have hCN : 0 < CN := by positivity
  have hγ : 0 < γ := lt_min (by positivity) (mul_pos (sub_pos.mpr hlam1) (pow_pos hlam0 _))
  set B1 : ℝ := max (Real.exp (16 / ε₀)) (2 * Real.exp (20 / ε₀))
  set B2 : ℝ := max (2 / lam ^ N) ((2 * 6 ^ 2 / c1 ^ 2) ^ 2)
  set B3 : ℝ := max (Real.exp (Real.log (Cm ^ 2 / β) / β) + 1) ((2 * CN ^ 2 / γ ^ 2) ^ 2)
  refine ⟨max 16 (Nat.ceil (max B1 (max B2 B3))), le_max_left _ _, fun T hT ↦ ?_⟩
  have hT16 : 16 ≤ T := (le_max_left _ _).trans hT
  have hT16r : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT16
  have hT_big : max B1 (max B2 B3) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 16 _).trans hT)
  have hTB1 := (le_max_left _ _).trans hT_big
  have hTB2 := (le_max_left _ _).trans ((le_max_right _ _).trans hT_big)
  have hTB3 := (le_max_right _ _).trans ((le_max_right _ _).trans hT_big)
  have hCN_bound := (sqrt_T_mul_log_aux hCN hγ hT16r ((le_max_right _ _).trans hTB3)).2
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))]
    nlinarith [log_ge_four_log_two hT16, half_lt_log_two]
  have hnk_le : ∀ k ∈ Icc 1 N, (sbN ε₀ lam k T : ℝ) + 1 ≤
      (Real.sqrt (2 * sbAlpha ε₀) / (kappa1 - 1) + 2) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
    intro k hk; have hd_pos := dMod_pos hlam0 hlam1 (sbEta_pos hε0) (mem_Icc.mp hk).1
    have hceil := (Nat.ceil_lt_add_one (a := (dMod lam (sbEta ε₀) k / (kappa1 - 1)) *
      Real.sqrt ((T : ℝ) * Real.log (T : ℝ))) (by positivity)).le
    rw [← sbN_def] at hceil
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (dMod_lt_sqrt_two_alpha hε0 hlam0 hlam1 k).le hk1.le)
      (Real.sqrt_nonneg ((T : ℝ) * Real.log (T : ℝ)))
    linarith
  have hsum_nk : 1 + ∑ k ∈ Icc 1 N, ((sbN ε₀ lam k T : ℝ) + 1) ≤
      CN * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
    have hsum : ∑ k ∈ Icc 1 N, ((sbN ε₀ lam k T : ℝ) + 1) ≤
        (N : ℝ) * (Real.sqrt (2 * sbAlpha ε₀) / (kappa1 - 1) + 2) *
          Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
      refine (sum_le_sum hnk_le).trans_eq ?_
      rw [sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]; ring
    have : CN * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) = Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) +
        (N : ℝ) * (Real.sqrt (2 * sbAlpha ε₀) / (kappa1 - 1) + 2) *
          Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by ring
    linarith
  refine ⟨(le_max_left _ _).trans hTB1, (le_max_right _ _).trans hTB1, (le_max_left _ _).trans hTB2,
    (sqrt_T_mul_log_aux (by norm_num) hc1 hT16r ((le_max_right _ _).trans hTB2)).1,
    mul_sqrt_log_lt_rpow hCm hβ hT16r (lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hTB3)),
    (hsum_nk.trans hCN_bound).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)),
    fun k hk ↦ ?_⟩
  have hmem_le : (sbN ε₀ lam k T : ℝ) + 1 ≤ 1 + ∑ j ∈ Icc 1 N, ((sbN ε₀ lam j T : ℝ) + 1) := by
    linarith [single_le_sum (f := fun j ↦ (sbN ε₀ lam j T : ℝ) + 1) (fun _ _ ↦ by positivity) hk]
  have hpow_ge : lam ^ (N - 1) ≤ lam ^ (k - 1) :=
    pow_le_pow_of_le_one hlam0.le hlam1.le (by simp only [mem_Icc] at hk; omega)
  have hsingle : (sbN ε₀ lam k T : ℝ) + 1 ≤ (T : ℝ) * (1 - lam) * lam ^ (k - 1) :=
    (((hmem_le.trans hsum_nk).trans hCN_bound).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))).trans
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_ge (sub_nonneg.mpr hlam1.le)) (by linarith)).trans_eq
        (by ring))
  rw [sbQ_def]
  exact Nat.le_floor (by simpa using (one_le_div (by positivity : (0 : ℝ) < _)).mpr hsingle)

private theorem scale_convert {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    {T L : ℕ} (hT_exp : 2 * Real.exp (20 / ε₀) ≤ (T : ℝ))
    (hL_lo : (1 - ε₀ / 20) * (T : ℝ) ≤ (L : ℝ)) (hL_hi : (L : ℝ) ≤ (T : ℝ)) :
    (Real.sqrt 2 + 2 * ε₀ / 3) * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) ≤
      (Real.sqrt 2 + ε₀) * Real.sqrt ((L : ℝ) * Real.log (L : ℝ)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_exp
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hTpos) hL_lo
  have hL_ge_exp : Real.exp (20 / ε₀) ≤ (L : ℝ) := by nlinarith
  have hlogL_ge : 20 / ε₀ ≤ Real.log (L : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL_ge_exp
  have hT_le : (T : ℝ) ≤ (1 + ε₀ / 10) * (L : ℝ) := by
    exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_left hL_lo (by positivity))
  have hlogT_le : Real.log (T : ℝ) ≤ (1 + ε₀ / 20) * Real.log (L : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hTpos hLpos)
    have hdiv : (T : ℝ) / (L : ℝ) ≤ 1 + ε₀ / 10 := (div_le_iff₀ hLpos).mpr hT_le
    rw [Real.log_div (ne_of_gt hTpos) (ne_of_gt hLpos)] at hsub
    have h1 : 1 ≤ (ε₀ / 20) * Real.log (L : ℝ) :=
      (by field_simp [ne_of_gt hε0] : (1 : ℝ) = (ε₀ / 20) * (20 / ε₀)).trans_le
        (mul_le_mul_of_nonneg_left hlogL_ge (by positivity))
    linarith
  have hsqrt_le : Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) ≤
      (1 + ε₀ / 10) * Real.sqrt ((L : ℝ) * Real.log (L : ℝ)) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := le_trans (Real.one_le_exp (by positivity)) hL_ge_exp
    have h1 := mul_le_mul hT_le hlogT_le (Real.log_nonneg (hL1.trans hL_hi)) (by positivity)
    have hprod : (T : ℝ) * Real.log (T : ℝ) ≤ (1 + ε₀ / 10) ^ 2 * ((L : ℝ) * Real.log (L : ℝ)) :=
      (by linarith : _ ≤ ((1 + ε₀ / 10) * (1 + ε₀ / 20)) * ((L : ℝ) * Real.log (L : ℝ))).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hLpos.le (Real.log_nonneg hL1)))
    exact (Real.sqrt_le_sqrt hprod).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  have hsq2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcoef : (Real.sqrt 2 + 2 * ε₀ / 3) * (1 + ε₀ / 10) ≤ Real.sqrt 2 + ε₀ := by nlinarith
  exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans
    ((by ring_nf; exact le_rfl : _ ≤ _).trans
      (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)))

private theorem sbState_invariants {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {N T₁ : ℕ} (hN : 2 ≤ N) (hT₁_16 : 16 ≤ T₁)
    (hrho_third : lam ^ N / (1 - ε₀ / 20) ≤ 1 / 3)
    (hTmin : ∀ T, T₁ ≤ T →
      2 / lam ^ N ≤ (T : ℝ) ∧
      1 + ∑ k ∈ Icc 1 N, ((sbN ε₀ lam k T : ℝ) + 1) ≤ (ε₀ / 20) * (T : ℝ) ∧
      ∀ k ∈ Icc 1 N, 1 ≤ sbQ ε₀ lam k T) :
    (∀ k, T₁ ≤ sbScale ε₀ lam N T₁ k ∧
      (1 - ε₀ / 20) * (sbScale ε₀ lam N T₁ k : ℝ) ≤ (sbCumL ε₀ lam N T₁ (k + 1) : ℝ) ∧
      (sbCumL ε₀ lam N T₁ (k + 1) : ℝ) ≤ (sbScale ε₀ lam N T₁ k : ℝ) ∧
      (sbScale ε₀ lam N T₁ k : ℝ) ≤
        (lam ^ N / (1 - ε₀ / 20)) * (sbScale ε₀ lam N T₁ (k + 1) : ℝ) ∧
      3 * sbScale ε₀ lam N T₁ k ≤ sbScale ε₀ lam N T₁ (k + 1)) ∧
    (∀ k, 1 ≤ (sbSeg ε₀ lam N T₁ k).length) ∧
    (∀ k b, b ∈ sbSeg ε₀ lam N T₁ k → 1 ≤ b) := by
  have h1m_pos : 0 < 1 - ε₀ / 20 := by linarith
  have hstep : ∀ k, T₁ ≤ sbScale ε₀ lam N T₁ k →
      (1 - ε₀ / 20) * (sbScale ε₀ lam N T₁ k : ℝ) ≤ (sbCumL ε₀ lam N T₁ (k + 1) : ℝ) ∧
      (sbCumL ε₀ lam N T₁ (k + 1) : ℝ) ≤ (sbScale ε₀ lam N T₁ k : ℝ) ∧
      (sbScale ε₀ lam N T₁ k : ℝ) ≤
        (lam ^ N / (1 - ε₀ / 20)) * (sbScale ε₀ lam N T₁ (k + 1) : ℝ) ∧
      3 * sbScale ε₀ lam N T₁ k ≤ sbScale ε₀ lam N T₁ (k + 1) := by
    intro k hk
    have hprops := hTmin (sbScale ε₀ lam N T₁ k) hk
    have hbet := sbCumL_between (ε₀ := ε₀) hlam0 hlam1 N T₁ k
    have hlen := superblock_length_bounds (ε₀ := ε₀) hlam0 hlam1 N (sbScale ε₀ lam N T₁ k)
    have hcum : (sbCumL ε₀ lam N T₁ (k + 1) : ℝ) = (sbCumL ε₀ lam N T₁ k : ℝ) +
        ((superblockList ε₀ lam N (sbScale ε₀ lam N T₁ k)).length : ℝ) := by
      exact_mod_cast (rfl : sbCumL ε₀ lam N T₁ (k + 1) =
        sbCumL ε₀ lam N T₁ k + (superblockList ε₀ lam N (sbScale ε₀ lam N T₁ k)).length)
    have hL_lo : (1 - ε₀ / 20) * (sbScale ε₀ lam N T₁ k : ℝ) ≤
        (sbCumL ε₀ lam N T₁ (k + 1) : ℝ) := by linarith
    have hrat : (sbScale ε₀ lam N T₁ k : ℝ) ≤
        (lam ^ N / (1 - ε₀ / 20)) * (sbScale ε₀ lam N T₁ (k + 1) : ℝ) :=
      ((le_div_iff₀' h1m_pos).mpr
        (hL_lo.trans (sbCumL_between (ε₀ := ε₀) hlam0 hlam1 N T₁ (k + 1)).2)).trans_eq (by ring)
    have h3 : (3 : ℝ) * (sbScale ε₀ lam N T₁ k : ℝ) ≤ (sbScale ε₀ lam N T₁ (k + 1) : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (sbScale ε₀ lam N T₁ (k + 1) : ℝ) by positivity]
    exact ⟨hL_lo, by linarith, hrat, by exact_mod_cast h3⟩
  have hscale_ge : ∀ k, T₁ ≤ sbScale ε₀ lam N T₁ k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ m ih => exact le_trans ih (by have := (hstep m ih).2.2.2; omega)
  refine ⟨fun k ↦ ⟨hscale_ge k, hstep k (hscale_ge k)⟩, ?_, ?_⟩
  · intro k; cases k with
    | zero =>
      simp only [sbSeg, List.length_replicate, sbCumL, sbState]
      exact le_trans (by norm_num)
        (Nat.le_floor ((div_le_iff₀' (pow_pos hlam0 N)).mp (hTmin T₁ le_rfl).1))
    | succ m =>
      have hq := (hTmin (sbScale ε₀ lam N T₁ m) (hscale_ge m)).2.2 N
        (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hlen_ge : (sbBlock ε₀ lam N (sbScale ε₀ lam N T₁ m)).length ≤
          (sbSeg ε₀ lam N T₁ (m + 1)).length := by
        simp only [sbSeg, superblockList_def]
        rw [show List.range N = 0 :: (List.range N').map Nat.succ by
          rw [hN', List.range_succ_eq_map]]; simp
      have hb_pos : 1 ≤ (sbBlock ε₀ lam N (sbScale ε₀ lam N T₁ m)).length := by
        rw [sbBlock_def, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
          subBlock_length]; nlinarith
      omega
  · intro k b hb; cases k with
    | zero => simp only [sbSeg, List.mem_replicate] at hb; omega
    | succ m =>
      simp only [sbSeg, superblockList_def, List.mem_flatten, List.mem_map, List.mem_range] at hb
      obtain ⟨blk, ⟨r, _, rfl⟩, hb_blk⟩ := hb
      rw [sbBlock_def, List.mem_flatten] at hb_blk
      obtain ⟨sub, hsub, hb_sub⟩ := hb_blk; rw [List.mem_replicate] at hsub; rw [hsub.2] at hb_sub
      exact one_le_of_mem_subBlock (one_le_sbM hε0 (hT₁_16.trans (hscale_ge m))) hb_sub

private theorem sb_contRatio_tendsto_zero {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {N T₁ : ℕ} (hN : 2 ≤ N) (hT₁_16 : 16 ≤ T₁)
    (hseg_pos : ∀ k, 1 ≤ (sbSeg ε₀ lam N T₁ k).length)
    (hseg_mem : ∀ k b, b ∈ sbSeg ε₀ lam N T₁ k → 1 ≤ b)
    (hscale_ge : ∀ k, T₁ ≤ sbScale ε₀ lam N T₁ k)
    (hTmin : ∀ T, T₁ ≤ T →
      Real.exp (16 / ε₀) ≤ (T : ℝ) ∧
      6 * Real.log (T : ℝ) ≤ (ε₀ / 6) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) ∧
      4 * (Real.sqrt (2 * sbAlpha ε₀) + (ε₀ / 6) * kappa4 + 1) *
        Real.sqrt (Real.log (T : ℝ)) < (T : ℝ) ^ (ε₀ / 32) ∧
      ∀ k ∈ Icc 1 N, 1 ≤ sbQ ε₀ lam k T) :
    Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix
        (GenContFract.infEvalInt 0 (concatSeq (sbSeg ε₀ lam N T₁))) t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum
          (GenContFract.infEvalInt 0 (concatSeq (sbSeg ε₀ lam N T₁))) t))
      Filter.atTop (nhds 0) := by
  set seg := sbSeg ε₀ lam N T₁; set scale := sbScale ε₀ lam N T₁
  set a := concatSeq seg; set x := GenContFract.infEvalInt 0 a
  have ha := one_le_concatSeq seg hseg_pos hseg_mem
  have hcfPrefix : ∀ t : ℕ, cfPrefix x t = (List.range t).map fun i ↦ a (i + 1) := fun t ↦ by
    rw [cfPrefix_def]
    exact List.map_congr_left fun i _ ↦ GenContFract.cfDigit_infEvalInt_zero ha (by omega)
  let BsOf : ℕ → List (List ℕ) := fun m ↦ (List.range N).flatMap fun r ↦
    List.replicate (sbQ ε₀ lam (N - r) (scale m))
      (subBlock (sbM ε₀ lam (N - r) (scale m)) (sbN ε₀ lam (N - r) (scale m)))
  have hBs : ∀ m : ℕ, seg (m + 1) = (BsOf m).flatten ∧ 1 ≤ (BsOf m).length ∧
      (∀ S ∈ BsOf m, ∀ b ∈ S, 1 ≤ b) ∧
      (∀ S ∈ BsOf m, ∀ p, 1 ≤ p → p ≤ S.length → 2 * contRatio (S.take p) ≤ 1 / 2) := by
    intro m; have hprops := hTmin (scale m) (hscale_ge m); have hT16 := hT₁_16.trans (hscale_ge m)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [seg, sbSeg, superblockList_def, sbBlock_def, BsOf]
      have hgen : ∀ (l : List ℕ) (f : ℕ → List (List ℕ)),
          (l.map fun r ↦ (f r).flatten).flatten = (l.flatMap f).flatten := fun l f ↦ by
        induction l with | nil => simp | cons _ _ ih => simp [ih]
      exact hgen _ _
    · have hqN := hprops.2.2.2 N (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      exact List.length_pos_of_mem
        (a := subBlock (sbM ε₀ lam N (scale m)) (sbN ε₀ lam N (scale m)))
        (by simp only [BsOf, List.mem_flatMap, List.mem_range, List.mem_replicate]
            exact ⟨0, by omega, by simpa using Nat.ne_of_gt hqN, by simp⟩)
    · intro S hS b hb
      simp only [BsOf, List.mem_flatMap, List.mem_range, List.mem_replicate] at hS
      obtain ⟨r, _, _, rfl⟩ := hS; exact one_le_of_mem_subBlock (one_le_sbM hε0 hT16) hb
    · intro S hS p hp1 hplen
      simp only [BsOf, List.mem_flatMap, List.mem_range, List.mem_replicate] at hS
      obtain ⟨r, _, _, rfl⟩ := hS
      exact (superblock_subBlock_ratio_lt_half hε0 hε1 hlam0 hlam1 hT16 hprops.1
        hprops.2.1 hprops.2.2.1 hp1 hplen).le
  have hpb_pos : ∀ k, ∀ b ∈ prefixBlocks seg k, 1 ≤ b := fun k ↦ by
    induction k with
    | zero => simp [prefixBlocks]
    | succ m ih =>
      intro b hb; rw [prefixBlocks, List.mem_append] at hb; exact hb.elim (ih b) (hseg_mem m b)
  have hpb_ratio : ∀ m : ℕ, contRatio (prefixBlocks seg (m + 1)) ≤
      contRatio (seg 0) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp [prefixBlocks]
    | succ k ih =>
      obtain ⟨hflat, hlen1, hposB, hprefB⟩ := hBs k
      have hhalfB : ∀ S ∈ BsOf k, 2 * contRatio S ≤ 1 / 2 := fun S hS ↦ by
        have hSlen : 1 ≤ S.length := by
          simp only [BsOf, List.mem_flatMap, List.mem_range, List.mem_replicate] at hS
          obtain ⟨r, _, _, rfl⟩ := hS; simp
        simpa [List.take_length] using hprefB S hS S.length hSlen le_rfl
      have hstep := contRatio_append_flatten_le (hpb_pos (k + 1)) hposB hhalfB
      rw [← hflat] at hstep
      have hpow_le : (1 / 2 : ℝ) ^ (BsOf k).length ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hlen1
      rw [prefixBlocks, pow_succ]
      exact ((hstep.trans (mul_le_mul_of_nonneg_left hpow_le (contRatio_nonneg _))).trans
        (mul_le_mul_of_nonneg_right ih (by norm_num))).trans_eq (by ring)
  simp_rw [show ∀ t : ℕ, ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
      (Real.sqrt 2) ^ (partialQuotSum x t) = contRatio (cfPrefix x t) from fun t ↦ by
    rw [contRatio_def, partialQuotSum_eq_sum_cfPrefix]]
  rw [Metric.tendsto_atTop]; intro δ hδ
  set C0 : ℝ := contRatio (seg 0) + 1; have hC0 : 0 < C0 := by linarith [contRatio_nonneg (seg 0)]
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
    (div_pos hδ hC0)
  refine ⟨(prefixBlocks seg (M + 1)).length, fun t ht ↦ ?_⟩
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_seg_index seg hseg_pos t
  have hmono : StrictMono fun j ↦ (prefixBlocks seg j).length :=
    strictMono_nat_of_lt_succ fun j ↦ by
      simp only [prefixBlocks, List.length_append, Nat.lt_add_right_iff_pos]; exact hseg_pos j
  have hMk : M + 1 ≤ k := by by_contra hlt; have := hmono.monotone (by omega : k + 1 ≤ M + 1); omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hcf_eq : cfPrefix x t =
      prefixBlocks seg (m + 1) ++ (seg (m + 1)).take (t - (prefixBlocks seg (m + 1)).length) := by
    rw [hcfPrefix, map_range_concatSeq_eq_take seg hseg_pos hk_hi.le, prefixBlocks,
      List.take_append, List.take_of_length_le hk_lo]
  obtain ⟨hflat, _, hposB, hprefB⟩ := hBs m
  have hle1 : contRatio (cfPrefix x t) ≤ contRatio (prefixBlocks seg (m + 1)) := by
    rw [hcf_eq, hflat]
    exact contRatio_append_take_flatten_le (hpb_pos (m + 1)) hposB
      (fun S hS p hp1 hplen ↦ (hprefB S hS p hp1 hplen).trans (by norm_num)) _
  have hle2 : contRatio (cfPrefix x t) ≤ contRatio (seg 0) * (1 / 2 : ℝ) ^ M :=
    (hle1.trans (hpb_ratio m)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (contRatio_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (contRatio_nonneg _)]
  have hmul : C0 * (1 / 2 : ℝ) ^ M < δ := by linarith [(lt_div_iff₀ hC0).mp hM]
  linarith [mul_le_mul_of_nonneg_right (by linarith : contRatio (seg 0) ≤ C0)
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M)]

private theorem sb_phi1_prefixes_bound {ε₀ lam : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {N T₁ : ℕ} (hN : 2 ≤ N) (hT₁_16 : 16 ≤ T₁)
    (hlam_bound : (1 / lam) *
      (Real.sqrt (2 * sbEta ε₀) + 2 * Real.sqrt (sbEta ε₀ * (1 - lam))) * sbAlpha ε₀ <
        (Real.sqrt 2 + ε₀ / 3) * kappa4)
    (hrho_le : lam ^ N / (1 - ε₀ / 20) ≤ (ε₀ / 36) ^ 2)
    (hscale_inv : ∀ k, T₁ ≤ sbScale ε₀ lam N T₁ k ∧
      (sbScale ε₀ lam N T₁ k : ℝ) ≤
        (lam ^ N / (1 - ε₀ / 20)) * (sbScale ε₀ lam N T₁ (k + 1) : ℝ) ∧
      3 * sbScale ε₀ lam N T₁ k ≤ sbScale ε₀ lam N T₁ (k + 1))
    (hlog_bound : ∀ T, T₁ ≤ T →
      6 * Real.log (T : ℝ) ≤ (ε₀ / 6) * kappa4 * Real.sqrt ((T : ℝ) * Real.log (T : ℝ))) :
    ∀ k u : ℕ, phi1List ((prefixBlocks (sbSeg ε₀ lam N T₁) (k + 2)).take u) ≤
      (Real.sqrt 2 + 2 * ε₀ / 3) * kappa4 *
        Real.sqrt ((sbScale ε₀ lam N T₁ k : ℝ) * Real.log (sbScale ε₀ lam N T₁ k : ℝ)) := by
  set seg := sbSeg ε₀ lam N T₁; set scale := sbScale ε₀ lam N T₁
  set ρ : ℝ := lam ^ N / (1 - ε₀ / 20)
  have hρ_pos : 0 < ρ := div_pos (pow_pos hlam0 N) (by linarith)
  have hρ_le_third : ρ ≤ 1 / 3 := hrho_le.trans (by nlinarith)
  have hscale_pow : ∀ r j : ℕ, r ≤ j → (scale r : ℝ) ≤ ρ ^ (j - r) * (scale j : ℝ) := by
    intro r j hrj; induction j with
    | zero => obtain rfl : r = 0 := (by omega); simp
    | succ m ih =>
      by_cases hrm : r ≤ m
      · rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ]
        exact ((ih hrm).trans (mul_le_mul_of_nonneg_left (hscale_inv m).2.1
          (pow_nonneg hρ_pos.le _))).trans_eq (by ring)
      · obtain rfl : r = m + 1 := (by omega); simp
  have hgeom_rho : (Real.sqrt 2 + ε₀ / 2) * (Real.sqrt ρ / (1 - Real.sqrt ρ)) ≤ ε₀ / 6 := by
    have hsq_rho : Real.sqrt ρ ≤ ε₀ / 36 := (Real.sqrt_le_left (by positivity)).mpr hrho_le
    have hdiv : Real.sqrt ρ / (1 - Real.sqrt ρ) ≤ 2 * (ε₀ / 36) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hsq2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact (mul_le_mul (by linarith : Real.sqrt 2 + ε₀ / 2 ≤ 3) hdiv
      (div_nonneg (Real.sqrt_nonneg _) (by linarith)) (by norm_num)).trans_eq (by ring)
  have hphi_seg0_take : ∀ u, phi1List ((seg 0).take u) ≤ 0 := fun u ↦ by
    simp only [seg, sbSeg, List.take_replicate, phi1List_replicate_one]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [one_lt_kappa1]) (Nat.cast_nonneg _)
  have hphi_pb_full : ∀ k : ℕ, phi1List (prefixBlocks seg (k + 2)) ≤
      (ε₀ / 6) * kappa4 * Real.sqrt ((scale (k + 1) : ℝ) * Real.log (scale (k + 1) : ℝ)) := by
    intro k
    have hsum_pb : phi1List (prefixBlocks seg (k + 2)) =
        phi1List (seg 0) + ∑ r ∈ range (k + 1), phi1List (seg (r + 1)) := by
      induction k with
      | zero => simp [prefixBlocks]
      | succ m ih => rw [Finset.sum_range_succ, prefixBlocks, phi1List_append, ih]; ring
    rw [hsum_pb]
    have hseg0 : phi1List (seg 0) ≤ 0 := by simpa using hphi_seg0_take (seg 0).length
    have hk4 := kappa4_pos
    have hsum_le : ∑ r ∈ range (k + 1), phi1List (seg (r + 1)) ≤
        (Real.sqrt 2 + ε₀ / 2) * kappa4 *
          (∑ r ∈ range (k + 1), (Real.sqrt ρ) ^ (k + 1 - r)) *
          Real.sqrt ((scale (k + 1) : ℝ) * Real.log (scale (k + 1) : ℝ)) := by
      rw [mul_sum, sum_mul]; refine sum_le_sum fun r hr ↦ ?_
      simp only [mem_range] at hr; have hTr := (hscale_inv r).1
      have hsb := superblock_phi1_le hε0 hε1 hlam0 hlam1 hN (hT₁_16.trans hTr) hlam_bound
        (hlog_bound (scale r) hTr)
      have hsc_le := hscale_pow r (k + 1) (by omega)
      have hlog_le : Real.log (scale r : ℝ) ≤ Real.log (scale (k + 1) : ℝ) :=
        Real.log_le_log (by have := hT₁_16.trans hTr; positivity)
          (by have : ρ ^ (k + 1 - r) ≤ 1 := pow_le_one₀ hρ_pos.le (by linarith); nlinarith)
      have hsqrt_r : Real.sqrt ((scale r : ℝ) * Real.log (scale r : ℝ)) ≤
          (Real.sqrt ρ) ^ (k + 1 - r) *
            Real.sqrt ((scale (k + 1) : ℝ) * Real.log (scale (k + 1) : ℝ)) := by
        have hlog_nn : 0 ≤ Real.log (scale r : ℝ) := Real.log_nonneg (by
          have := hT₁_16.trans hTr; exact_mod_cast (by omega : 1 ≤ scale r))
        have hprod : (scale r : ℝ) * Real.log (scale r : ℝ) ≤
            ρ ^ (k + 1 - r) * ((scale (k + 1) : ℝ) * Real.log (scale (k + 1) : ℝ)) :=
          (mul_le_mul hsc_le hlog_le hlog_nn (by positivity)).trans_eq (by ring)
        exact (Real.sqrt_le_sqrt hprod).trans_eq
          (by rw [Real.sqrt_mul (pow_nonneg hρ_pos.le _), sqrt_pow_eq hρ_pos.le])
      exact (hsb.trans (mul_le_mul_of_nonneg_left hsqrt_r (by positivity))).trans_eq (by ring)
    have hgeom_sum : ∑ r ∈ range (k + 1), (Real.sqrt ρ) ^ (k + 1 - r) ≤
        Real.sqrt ρ / (1 - Real.sqrt ρ) := by
      rw [sum_range_reverse (k + 1) (fun s ↦ (Real.sqrt ρ) ^ s)]
      exact sum_Icc_one_pow_le (Real.sqrt_nonneg ρ) ((Real.sqrt_lt' one_pos).mpr (by linarith)) _
    have hfinal : (Real.sqrt 2 + ε₀ / 2) * kappa4 *
        (∑ r ∈ range (k + 1), (Real.sqrt ρ) ^ (k + 1 - r)) ≤ (ε₀ / 6) * kappa4 :=
      ((mul_le_mul_of_nonneg_left hgeom_sum (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hgeom_rho hk4.le)
    linarith [mul_le_mul_of_nonneg_right hfinal
      (Real.sqrt_nonneg ((scale (k + 1) : ℝ) * Real.log (scale (k + 1) : ℝ)))]
  intro k; induction k with
  | zero =>
    intro u; rw [prefixBlocks, prefixBlocks, prefixBlocks, List.nil_append, List.take_append]
    by_cases hu : u ≤ (seg 0).length
    · rw [show u - (seg 0).length = 0 by omega, List.take_zero, List.append_nil]
      have := kappa4_pos; exact (hphi_seg0_take u).trans (by positivity)
    · rw [List.take_of_length_le (by omega), phi1List_append]
      have h0 : phi1List (seg 0) ≤ 0 := by simpa using hphi_seg0_take (seg 0).length
      have h1 : phi1List ((seg 1).take (u - (seg 0).length)) ≤ (Real.sqrt 2 + ε₀ / 2) * kappa4 *
          Real.sqrt ((scale 0 : ℝ) * Real.log (scale 0 : ℝ)) :=
        superblock_prefix_phi1_le hε0 hε1 hlam0 hlam1 hN (hT₁_16.trans (hscale_inv 0).1)
          hlam_bound (hlog_bound (scale 0) (hscale_inv 0).1) (u - (seg 0).length)
      have hnn : 0 ≤ kappa4 * Real.sqrt ((scale 0 : ℝ) * Real.log (scale 0 : ℝ)) :=
        mul_nonneg kappa4_pos.le (Real.sqrt_nonneg _)
      nlinarith
  | succ m ih =>
    intro u; rw [prefixBlocks, List.take_append]
    by_cases hu : u ≤ (prefixBlocks seg (m + 2)).length
    · rw [show u - (prefixBlocks seg (m + 2)).length = 0 by omega, List.take_zero, List.append_nil]
      have hmono : Real.sqrt ((scale m : ℝ) * Real.log (scale m : ℝ)) ≤
          Real.sqrt ((scale (m + 1) : ℝ) * Real.log (scale (m + 1) : ℝ)) :=
        sqrt_mul_log_mono
          (by have := hT₁_16.trans (hscale_inv m).1; exact_mod_cast (by omega : 1 ≤ scale m))
          (by have := (hscale_inv m).2.2; exact_mod_cast (by omega : scale m ≤ scale (m + 1)))
      exact (ih u).trans (mul_le_mul_of_nonneg_left hmono (by positivity [kappa4_pos]))
    · rw [List.take_of_length_le (by omega), phi1List_append]
      have hTm1 := (hscale_inv (m + 1)).1
      have htail : phi1List ((seg (m + 2)).take (u - (prefixBlocks seg (m + 2)).length)) ≤
          (Real.sqrt 2 + ε₀ / 2) * kappa4 *
            Real.sqrt ((scale (m + 1) : ℝ) * Real.log (scale (m + 1) : ℝ)) :=
        superblock_prefix_phi1_le hε0 hε1 hlam0 hlam1 hN (hT₁_16.trans hTm1)
          hlam_bound (hlog_bound (scale (m + 1)) hTm1) (u - (prefixBlocks seg (m + 2)).length)
      linarith [hphi_pb_full m]

/-- **Main Superblock Construction (Section 7)**: for every `ε > 0`, there exists an irrational
number `x ∈ (0, 1)` such that:
1. the continuant ratio `⟨A_t⟩ / (√2)^{S_x(t)}` converges to `0` as `t → ∞` (which implies
   `?'(x) = 0`), and
2. for arbitrarily large `t`, every `u ≤ t` satisfies
   `φ^{(1)}_x(u) ≤ (√2 + ε) κ₄ √(t log t)`. -/
theorem superblock_construction {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Irrational x ∧
      Filter.Tendsto
        (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
          (Real.sqrt 2) ^ (partialQuotSum x t))
        Filter.atTop (nhds 0) ∧
      ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
        ∀ u ≤ t,
          phi1 x u ≤ (Real.sqrt 2 + ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) := by
  set ε₀ : ℝ := min ε (1 / 4)
  have hε0 : 0 < ε₀ := lt_min hε (by norm_num)
  have hε1 : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hε0_le : ε₀ ≤ ε := min_le_left _ _
  obtain ⟨lam, N, hlam_lo, hlam1, hN, hlam_bound, _, hrho_le⟩ := exists_lam_N hε0 hε1
  have hlam0 : 0 < lam := by linarith
  obtain ⟨T₁, hT₁_16, hTmin⟩ := exists_scale_threshold hε0 hlam0 hlam1 hN
  have hrho_third : lam ^ N / (1 - ε₀ / 20) ≤ 1 / 3 := hrho_le.trans (by nlinarith)
  obtain ⟨hinv, hseg_pos, hseg_mem⟩ := sbState_invariants hε0 hε1 hlam0 hlam1 hN hT₁_16 hrho_third
    (fun T hT ↦ let p := hTmin T hT; ⟨p.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩)
  set seg := sbSeg ε₀ lam N T₁; set scale := sbScale ε₀ lam N T₁
  set cumL := sbCumL ε₀ lam N T₁; set a := concatSeq seg
  have ha := one_le_concatSeq seg hseg_pos hseg_mem
  set x : ℝ := GenContFract.infEvalInt 0 a
  have htendsto := sb_contRatio_tendsto_zero hε0 hε1 hlam0 hlam1 hN hT₁_16 hseg_pos hseg_mem
    (fun k ↦ (hinv k).1)
    (fun T hT ↦ let p := hTmin T hT; ⟨p.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2⟩)
  have hpb_take := sb_phi1_prefixes_bound hε0 hε1 hlam0 hlam1 hN hT₁_16 hlam_bound hrho_le
    (fun k ↦ ⟨(hinv k).1, (hinv k).2.2.2.1, (hinv k).2.2.2.2⟩)
    (fun T hT ↦ (hTmin T hT).2.2.2.1)
  have hcumL_ge : ∀ k : ℕ, k ≤ cumL (k + 1) := fun k ↦ by
    have hge : 2 * k ≤ scale k := by
      induction k with
      | zero => omega
      | succ m ih => have := (hinv m).1; have := (hinv m).2.2.2.2; omega
    have hlo := (hinv k).2.1
    have hk2 : 2 * (k : ℝ) ≤ (scale k : ℝ) := by exact_mod_cast hge
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) ≤ (cumL (k + 1) : ℝ))
  refine ⟨x, GenContFract.infEvalInt_zero_pos ha, GenContFract.infEvalInt_zero_lt_one ha,
    GenContFract.irrational_infEvalInt 0 ha, htendsto, fun T ↦ ⟨cumL (T + 1), hcumL_ge T, ?_⟩⟩
  intro u hu
  have hlen_eq : (prefixBlocks seg (T + 2)).length = cumL (T + 1) :=
    prefixBlocks_sbSeg_length ε₀ lam N T₁ (T + 1)
  have hcf_u : cfPrefix x u = (prefixBlocks seg (T + 2)).take u := by
    rw [cfPrefix_def, List.map_congr_left (g := fun i ↦ a (i + 1))
      fun i _ ↦ GenContFract.cfDigit_infEvalInt_zero ha (by omega)]
    exact map_range_concatSeq_eq_take seg hseg_pos (m := T + 2) (by omega)
  rw [phi1_eq_phi1List, hcf_u]
  have hconv := scale_convert hε0 hε1 (hTmin (scale T) (hinv T).1).2.1 (hinv T).2.1 (hinv T).2.2.1
  have hk4 := kappa4_pos
  have h2 : (Real.sqrt 2 + 2 * ε₀ / 3) * kappa4 *
      Real.sqrt ((scale T : ℝ) * Real.log (scale T : ℝ)) ≤
      (Real.sqrt 2 + ε₀) * kappa4 *
        Real.sqrt ((cumL (T + 1) : ℝ) * Real.log (cumL (T + 1) : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hconv hk4.le]
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : Real.sqrt 2 + ε₀ ≤ Real.sqrt 2 + ε) hk4.le)
    (Real.sqrt_nonneg ((cumL (T + 1) : ℝ) * Real.log (cumL (T + 1) : ℝ)))
  exact ((hpb_take T u).trans h2).trans h3

end Papers.arxiv_2107_00461
