module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2104_13006.Cylinders

/-!
# Strong Law of Large Numbers for Engel Series Digits

This module formalizes under standard Lean axioms Erdős, Rényi, and Szüsz's strong law of large
numbers for the digits $d_n(x)$ of the Engel series expansion on $(0, 1)$, as cited in Lei Shang
and Min Wu, *On the exponent of convergence of Engel series* (`arXiv:2104.13006v1`): for Lebesgue
almost every $x \in (0, 1)$,
$$\lim_{n \to \infty} \frac{\log d_n(x)}{n} = 1.$$

The proof uses the exact Lebesgue measure $|I_n(\sigma)| = (\sigma_1 \cdots \sigma_n
(\sigma_n - 1))^{-1}$ of admissible Engel cylinders together with recursive moment bounds:

1. **Upper-tail exponential moment bound**: For $t = \varepsilon / (1 + \varepsilon) \in (0, 1)$,
   telescoping weighted AM-GM bounds on $\sum_{d \ge a} \frac{a - 1}{d(d - 1)} (d - 1)^t$ give
   $\sum_{\sigma \in \Sigma_n} |I_n(\sigma)| (\sigma_n - 1)^t \le (1 + \varepsilon)^n$, whence
   Markov's inequality and the first Borel–Cantelli lemma yield
   $\limsup_{n \to \infty} \frac{\log d_n(x)}{n} \le 1$ almost everywhere on $(0, 1)$.
2. **Lower-tail negative-moment bound**: For $\varepsilon \in (0, 1)$ and $t = \varepsilon / 2$,
   choosing $M \ge 2$ with $(\frac{M}{M - 1})^t \frac{e^{t(1 - \varepsilon)}}{1 + t} < 1$ and
   conditioning on $d_N(x) \ge M$ gives geometric measure decay in $n - N$, whence Borel–Cantelli
   and $d_N(x) \to \infty$ on irrationals give $\liminf_{n \to \infty} \frac{\log d_n(x)}{n} \ge 1$
   almost everywhere on $(0, 1)$.

## Main declarations (in `Papers.arxiv_2104_13006`)

- `volume_not_tendsto_log_engelDigit_div`: The set of points $x \in (0, 1)$ for which
  $\frac{\log d_n(x)}{n}$ fails to converge to $1$ has Lebesgue measure $0$.
- `ae_tendsto_log_engelDigit_div`: For Lebesgue almost every $x \in (0, 1)$,
  $\frac{\log d_n(x)}{n} \to 1$ as $n \to \infty$.
- `volume_tendsto_log_engelDigit_div`: The set of points $x \in (0, 1)$ for which
  $\frac{\log d_n(x)}{n} \to 1$ has full Lebesgue measure $1$.

## Source correspondence

- `main.tex` (`arXiv:2104.13006v1`), Section 1, Eq. (3),
  lines 118–122 (`[ERS58, Theorem 3]`): `volume_not_tendsto_log_engelDigit_div`,
  `ae_tendsto_log_engelDigit_div`, `volume_tendsto_log_engelDigit_div`.
-/

@[expose] public section

open Real
open scoped ENNReal

namespace Papers.arxiv_2104_13006

/-! ### 1. Cylinder measures, admissible word recurrences, and telescoping helpers -/

private def lastFin (n : ℕ) (hn : 0 < n) : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

private noncomputable def cylLen (n : ℕ) (hn : 0 < n) (σ : Fin n → ℕ) : ℝ :=
  ((∏ i : Fin n, (σ i : ℝ)) * ((σ (lastFin n hn) : ℝ) - 1))⁻¹

private lemma cylLen_pos {n : ℕ} (hn : 0 < n) {σ : Fin n → ℕ} (hσ : IsEngelAdmissibleFin n σ) :
    0 < cylLen n hn σ := by
  obtain ⟨hσ2, _⟩ := isEngelAdmissibleFin_iff.mp hσ
  have hprod : 0 < ∏ i : Fin n, (σ i : ℝ) :=
    Finset.prod_pos fun i _ ↦ by have := hσ2 i; exact_mod_cast (by omega : 0 < σ i)
  have hlast : 0 < (σ (lastFin n hn) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (σ (lastFin n hn) : ℝ) := by exact_mod_cast hσ2 (lastFin n hn)
    linarith
  exact inv_pos.mpr (mul_pos hprod hlast)

private lemma volume_engelCylinder_eq {n : ℕ} (hn : 0 < n) {σ : Fin n → ℕ}
    (hσ : IsEngelAdmissibleFin n σ) :
    MeasureTheory.volume (engelCylinder n σ) = ENNReal.ofReal (cylLen n hn σ) := by
  obtain ⟨hσ2, _⟩ := isEngelAdmissibleFin_iff.mp hσ
  rw [engelCylinder_eq_Ico hn hσ, Real.volume_Ico, engelCylinderRight_sub_left hn hσ2]; rfl

private lemma cylLen_one (σ : Fin 1 → ℕ) :
    cylLen 1 zero_lt_one σ = ((2 : ℝ) - 1) / ((σ 0 : ℝ) * ((σ 0 : ℝ) - 1)) := by
  have hlast : lastFin 1 zero_lt_one = 0 := Subsingleton.elim _ _
  simp only [cylLen, Fin.prod_univ_one, hlast]; ring

private lemma cylLen_snoc {n : ℕ} (hn : 0 < n) {σ : Fin n → ℕ}
    (hσ : IsEngelAdmissibleFin n σ) (d : ℕ) :
    cylLen (n + 1) (Nat.succ_pos n) (Fin.snoc σ d) =
      cylLen n hn σ * (((σ (lastFin n hn) : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 1))) := by
  obtain ⟨hσ2, _⟩ := isEngelAdmissibleFin_iff.mp hσ
  have ha_ne : (σ (lastFin n hn) : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (σ (lastFin n hn) : ℝ) := by exact_mod_cast hσ2 (lastFin n hn)
    linarith
  have hlast : lastFin (n + 1) (Nat.succ_pos n) = Fin.last n := by ext; simp [lastFin]
  simp only [cylLen, hlast, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  set P := ∏ i : Fin n, (σ i : ℝ)
  have hP_ne : P ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ by have := hσ2 i; exact_mod_cast (by omega : 0 < σ i)).ne'
  by_cases hd : (d : ℝ) * ((d : ℝ) - 1) = 0
  · rw [mul_assoc P (d : ℝ) ((d : ℝ) - 1), hd, mul_zero, inv_zero, div_zero, mul_zero]
  · field_simp

private lemma tsum_ofReal_le_of_telescoping {f g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (hstep : ∀ k, f k ≤ c * (g k - g (k + 1))) :
    (∑' k : ℕ, ENNReal.ofReal (f k)) ≤ ENNReal.ofReal (c * g 0) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun K ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hf k)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htel : ∑ k ∈ Finset.range K, (g k - g (k + 1)) = g 0 - g K := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    ∑ k ∈ Finset.range K, f k ≤ ∑ k ∈ Finset.range K, c * (g k - g (k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ hstep k
    _ = c * (g 0 - g K) := by rw [← Finset.mul_sum, htel]
    _ ≤ c * g 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (hg K)) hc

private def natGeEquiv (a : ℕ) : ℕ ≃ {d : ℕ // a ≤ d} where
  toFun k := ⟨a + k, Nat.le_add_right a k⟩
  invFun d := d.1 - a
  left_inv k := Nat.add_sub_cancel_left a k
  right_inv d := Subtype.ext (Nat.add_sub_of_le d.2)

private abbrev AdmFin (n : ℕ) : Type := {σ : Fin n → ℕ // IsEngelAdmissibleFin n σ}

private lemma isEngelAdmissibleFin_snoc {n : ℕ} (hn : 0 < n) {σ : Fin n → ℕ}
    (hσ : IsEngelAdmissibleFin n σ) {d : ℕ} (hd : σ (lastFin n hn) ≤ d) :
    IsEngelAdmissibleFin (n + 1) (Fin.snoc σ d) := by
  obtain ⟨hσ2, hmono⟩ := isEngelAdmissibleFin_iff.mp hσ
  have hle : ∀ r : Fin n, σ r ≤ d := fun r ↦
    (hmono (show r ≤ lastFin n hn by rw [Fin.le_def]; dsimp [lastFin]; omega)).trans hd
  refine isEngelAdmissibleFin_iff.mpr
    ⟨fun i ↦ Fin.lastCases (by simpa using (hσ2 (lastFin n hn)).trans hd)
      (fun r ↦ by simp [hσ2 r]) i, fun i j ↦ ?_⟩
  refine Fin.lastCases (fun hij ↦ by rw [le_antisymm (Fin.le_last j) hij]) (fun r ↦ ?_) i
  exact Fin.lastCases (fun _ ↦ by simp [hle r])
    (fun s hij ↦ by simp [hmono (Fin.castSucc_le_castSucc_iff.mp hij)]) j

private lemma isEngelAdmissibleFin_init {n : ℕ} (hn : 0 < n) {τ : Fin (n + 1) → ℕ}
    (hτ : IsEngelAdmissibleFin (n + 1) τ) :
    IsEngelAdmissibleFin n (Fin.init τ) ∧ Fin.init τ (lastFin n hn) ≤ τ (Fin.last n) := by
  obtain ⟨hτ2, hmono⟩ := isEngelAdmissibleFin_iff.mp hτ
  exact ⟨isEngelAdmissibleFin_iff.mpr ⟨fun i ↦ hτ2 i.castSucc,
    fun _ _ hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)⟩,
    hmono (Fin.le_last (lastFin n hn).castSucc)⟩

private def admFinOneEquiv : {d : ℕ // 2 ≤ d} ≃ AdmFin 1 where
  toFun d := ⟨fun _ ↦ d.1, isEngelAdmissibleFin_iff.mpr ⟨fun _ ↦ d.2, fun _ _ _ ↦ le_rfl⟩⟩
  invFun σ := ⟨σ.1 0, (isEngelAdmissibleFin_iff.mp σ.2).1 0⟩
  left_inv _ := rfl
  right_inv σ := Subtype.ext (funext fun i ↦ congrArg σ.1 (Subsingleton.elim 0 i))

private def admFinSuccEquiv {n : ℕ} (hn : 0 < n) :
    (Σ σ : AdmFin n, {d : ℕ // σ.1 (lastFin n hn) ≤ d}) ≃ AdmFin (n + 1) where
  toFun p := ⟨Fin.snoc p.1.1 p.2.1, isEngelAdmissibleFin_snoc hn p.1.2 p.2.2⟩
  invFun τ := ⟨⟨Fin.init τ.1, (isEngelAdmissibleFin_init hn τ.2).1⟩,
    ⟨τ.1 (Fin.last n), (isEngelAdmissibleFin_init hn τ.2).2⟩⟩
  left_inv p := by rcases p with ⟨⟨σ, hσ⟩, ⟨d, hd⟩⟩; ext <;> simp
  right_inv τ := Subtype.ext (Fin.snoc_init_self τ.1)

private lemma irrational_digit_mem_cylinder {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : Irrational x) (n : ℕ) :
    IsEngelAdmissibleFin n (fun i : Fin n ↦ engelDigit (i.1 + 1) x) ∧
      x ∈ engelCylinder n (fun i : Fin n ↦ engelDigit (i.1 + 1) x) := by
  have hall2 := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
  have hmono := engelDigit_mono_of_irrational hx hirr
  refine ⟨isEngelAdmissibleFin_iff.mpr ⟨fun i ↦ hall2 (i.1 + 1) (Nat.le_add_left 1 i.1),
    fun i j hij ↦ hmono (Nat.le_add_left 1 i.1) (Nat.add_le_add_right hij 1)⟩, ?_⟩
  exact (mem_engelCylinder_iff_of_one_le
    (fun i ↦ (by decide : 1 ≤ 2).trans (hall2 (i.1 + 1) (Nat.le_add_left 1 i.1)))).mpr
    ⟨hx, fun _ ↦ rfl⟩

private lemma volume_not_irrational_Ioo :
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ Irrational x} = 0 :=
  MeasureTheory.measure_mono_null (fun _ ⟨_, hrat⟩ ↦ by simpa [Irrational] using hrat)
    ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero MeasureTheory.volume)

/-! ### 2. Upper-tail exponential moment and Borel–Cantelli bound -/

private lemma upper_step_ineq {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    1 / ((d : ℝ) * ((d : ℝ) - 1) ^ s) ≤ ((((d : ℝ) - 1) ^ s)⁻¹ - ((d : ℝ) ^ s)⁻¹) / s := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hs0.le (by linarith : 0 ≤ 1 - s)
    (div_nonneg hd1_pos.le hd_pos.le) zero_le_one (by ring : s + (1 - s) = 1)
  rw [one_rpow, mul_one, mul_one, div_rpow hd1_pos.le hd_pos.le,
    show s * (((d : ℝ) - 1) / (d : ℝ)) + (1 - s) = 1 - s / (d : ℝ) by field_simp; ring] at hamgm
  have hd1s_pos : 0 < ((d : ℝ) - 1) ^ s := rpow_pos_of_pos hd1_pos s
  have hds_pos : 0 < (d : ℝ) ^ s := rpow_pos_of_pos hd_pos s
  have hmul := mul_le_mul_of_nonneg_right hamgm (inv_nonneg.mpr hd1s_pos.le)
  rw [show ((d : ℝ) - 1) ^ s / (d : ℝ) ^ s * (((d : ℝ) - 1) ^ s)⁻¹ = ((d : ℝ) ^ s)⁻¹ by field_simp,
    show (1 - s / (d : ℝ)) * (((d : ℝ) - 1) ^ s)⁻¹ =
      (((d : ℝ) - 1) ^ s)⁻¹ - s / ((d : ℝ) * ((d : ℝ) - 1) ^ s) by field_simp] at hmul
  rw [le_div_iff₀ hs0]
  linarith [show 1 / ((d : ℝ) * ((d : ℝ) - 1) ^ s) * s = s / ((d : ℝ) * ((d : ℝ) - 1) ^ s) by ring]

private lemma tsum_upper_tail_le {a : ℕ} (ha : 2 ≤ a) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (∑' d : {d : ℕ // a ≤ d},
      ENNReal.ofReal ((((a : ℝ) - 1) / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) *
        ((d.1 : ℝ) - 1) ^ t)) ≤ ENNReal.ofReal (((a : ℝ) - 1) ^ t / (1 - t)) := by
  rw [← (natGeEquiv a).tsum_eq]
  set s : ℝ := 1 - t
  have hs0 : 0 < s := sub_pos.mpr ht1
  have hs1 : s < 1 := by dsimp [s]; linarith
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  let f : ℕ → ℝ := fun k ↦
    (((a : ℝ) - 1) / (((a + k : ℕ) : ℝ) * (((a + k : ℕ) : ℝ) - 1))) * (((a + k : ℕ) : ℝ) - 1) ^ t
  let g : ℕ → ℝ := fun k ↦ (((a : ℝ) + (k : ℝ) - 1) ^ s)⁻¹
  have hf : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp [f]
    have : (2 : ℝ) ≤ ((a + k : ℕ) : ℝ) := by exact_mod_cast ha.trans (Nat.le_add_right a k)
    have : (0 : ℝ) < ((a + k : ℕ) : ℝ) - 1 := by linarith
    positivity
  have hg : ∀ k, 0 ≤ g k := fun k ↦ by
    dsimp [g]
    have : (0 : ℝ) < (a : ℝ) + (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have hstep : ∀ k, f k ≤ ((a : ℝ) - 1) / s * (g k - g (k + 1)) := fun k ↦ by
    set d := a + k
    have hd : 2 ≤ d := ha.trans (Nat.le_add_right a k)
    have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hpow : ((d : ℝ) - 1) ^ t * ((d : ℝ) - 1) ^ s = (d : ℝ) - 1 := by
      rw [← rpow_add hd1_pos, show t + s = 1 by dsimp [s]; ring, rpow_one]
    have hfk : f k = ((a : ℝ) - 1) * (1 / ((d : ℝ) * ((d : ℝ) - 1) ^ s)) := by
      change (((a : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 1))) * ((d : ℝ) - 1) ^ t =
        ((a : ℝ) - 1) * (1 / ((d : ℝ) * ((d : ℝ) - 1) ^ s))
      have hd1s_ne : ((d : ℝ) - 1) ^ s ≠ 0 := (rpow_pos_of_pos hd1_pos s).ne'
      have hd_ne : (d : ℝ) ≠ 0 := by linarith
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
      field_simp; linarith [hpow]
    have hgk : g k - g (k + 1) = (((d : ℝ) - 1) ^ s)⁻¹ - ((d : ℝ) ^ s)⁻¹ := by
      dsimp [g, d]; push_cast; ring_nf
    rw [hfk, hgk]
    have hineq := mul_le_mul_of_nonneg_left (upper_step_ineq hd hs0 hs1) ha1_pos.le
    linarith [show ((a : ℝ) - 1) * (((((d : ℝ) - 1) ^ s)⁻¹ - ((d : ℝ) ^ s)⁻¹) / s) =
      ((a : ℝ) - 1) / s * ((((d : ℝ) - 1) ^ s)⁻¹ - ((d : ℝ) ^ s)⁻¹) by ring]
  refine (tsum_ofReal_le_of_telescoping (by positivity) hf hg hstep).trans_eq ?_
  congr 1
  dsimp [g, s]
  rw [Nat.cast_zero, add_zero]
  have hpow : ((a : ℝ) - 1) ^ t * ((a : ℝ) - 1) ^ (1 - t) = (a : ℝ) - 1 := by
    rw [← rpow_add ha1_pos, add_sub_cancel, rpow_one]
  have ha1s_ne : ((a : ℝ) - 1) ^ (1 - t) ≠ 0 := (rpow_pos_of_pos ha1_pos (1 - t)).ne'
  have hs_ne : 1 - t ≠ 0 := hs0.ne'
  field_simp; linarith [hpow]

private lemma tsum_admFin_upper_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ {n : ℕ} (hn : 0 < n),
      (∑' σ : AdmFin n, ENNReal.ofReal (cylLen n hn σ.1 * ((σ.1 (lastFin n hn) : ℝ) - 1) ^ t)) ≤
        (ENNReal.ofReal ((1 - t)⁻¹)) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← admFinOneEquiv.tsum_eq, pow_one]
    have heq : (fun d : {d : ℕ // 2 ≤ d} ↦ ENNReal.ofReal
          (cylLen 1 zero_lt_one (admFinOneEquiv d).1 *
            (((admFinOneEquiv d).1 (lastFin 1 zero_lt_one) : ℝ) - 1) ^ t)) =
        fun d ↦ ENNReal.ofReal
          ((((2 : ℝ) - 1) / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) * ((d.1 : ℝ) - 1) ^ t) := by
      ext d; rw [cylLen_one, Subsingleton.elim (lastFin 1 zero_lt_one) 0]; rfl
    rw [heq]
    exact (tsum_upper_tail_le le_rfl ht0 ht1).trans_eq (by norm_num [one_div])
  | succ m hm ih =>
    rw [← (admFinSuccEquiv hm).tsum_eq, tsum_sigma']
    have hinner : ∀ σ : AdmFin m,
        (∑' d : {d : ℕ // σ.1 (lastFin m hm) ≤ d}, ENNReal.ofReal
          (cylLen (m + 1) (Nat.succ_pos m) ((admFinSuccEquiv hm) ⟨σ, d⟩).1 *
            ((((admFinSuccEquiv hm) ⟨σ, d⟩).1 (lastFin (m + 1) (Nat.succ_pos m)) : ℝ) - 1) ^ t)) ≤
        ENNReal.ofReal ((1 - t)⁻¹) *
          ENNReal.ofReal (cylLen m hm σ.1 * ((σ.1 (lastFin m hm) : ℝ) - 1) ^ t) := by
      intro σ
      have ha2 : 2 ≤ σ.1 (lastFin m hm) := (isEngelAdmissibleFin_iff.mp σ.2).1 (lastFin m hm)
      have hcyl_nn : 0 ≤ cylLen m hm σ.1 := (cylLen_pos hm σ.2).le
      have hterm : ∀ d : {d : ℕ // σ.1 (lastFin m hm) ≤ d}, ENNReal.ofReal
          (cylLen (m + 1) (Nat.succ_pos m) ((admFinSuccEquiv hm) ⟨σ, d⟩).1 *
            ((((admFinSuccEquiv hm) ⟨σ, d⟩).1 (lastFin (m + 1) (Nat.succ_pos m)) : ℝ) - 1) ^ t) =
          ENNReal.ofReal (cylLen m hm σ.1) * ENNReal.ofReal
            ((((σ.1 (lastFin m hm) : ℝ) - 1) / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) *
              ((d.1 : ℝ) - 1) ^ t) := fun d ↦ by
        have hlast : lastFin (m + 1) (Nat.succ_pos m) = Fin.last m := by ext; simp [lastFin]
        change ENNReal.ofReal (cylLen (m + 1) (Nat.succ_pos m) (Fin.snoc σ.1 d.1) *
          (((Fin.snoc (α := fun _ ↦ ℕ) σ.1 d.1 (lastFin (m + 1) (Nat.succ_pos m))) : ℝ) - 1) ^ t)
            = _
        rw [cylLen_snoc hm σ.2 d.1, hlast, Fin.snoc_last, mul_assoc, ENNReal.ofReal_mul hcyl_nn]
      simp_rw [hterm, ENNReal.tsum_mul_left]
      refine (mul_le_mul_right (tsum_upper_tail_le ha2 ht0 ht1) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hcyl_nn, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr ht1).le)]
      congr 1; ring
    calc
      (∑' σ : AdmFin m, ∑' d : {d : ℕ // σ.1 (lastFin m hm) ≤ d}, ENNReal.ofReal
          (cylLen (m + 1) (Nat.succ_pos m) ((admFinSuccEquiv hm) ⟨σ, d⟩).1 *
            ((((admFinSuccEquiv hm) ⟨σ, d⟩).1 (lastFin (m + 1) (Nat.succ_pos m)) : ℝ) - 1) ^ t))
        ≤ ∑' σ : AdmFin m, ENNReal.ofReal ((1 - t)⁻¹) *
            ENNReal.ofReal (cylLen m hm σ.1 * ((σ.1 (lastFin m hm) : ℝ) - 1) ^ t) := by
          gcongr with σ; exact hinner σ
      _ = ENNReal.ofReal ((1 - t)⁻¹) * ∑' σ : AdmFin m,
            ENNReal.ofReal (cylLen m hm σ.1 * ((σ.1 (lastFin m hm) : ℝ) - 1) ^ t) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((1 - t)⁻¹) * (ENNReal.ofReal ((1 - t)⁻¹)) ^ m := by gcongr
      _ = (ENNReal.ofReal ((1 - t)⁻¹)) ^ (m + 1) := (pow_succ' _ _).symm

private lemma volume_upperBadSet_le {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧
      Real.exp ((1 + ε) * (n : ℝ)) ≤ (engelDigit n x : ℝ) - 1} ≤
      (ENNReal.ofReal ((1 + ε) * Real.exp (-ε))) ^ n := by
  classical
  set t : ℝ := ε / (1 + ε)
  have h1ε_pos : 0 < 1 + ε := by linarith
  have ht0 : 0 < t := div_pos hε h1ε_pos
  have ht1 : t < 1 := (div_lt_one h1ε_pos).mpr (by linarith)
  have h1t_inv : (1 - t)⁻¹ = 1 + ε := by
    rw [show 1 - t = (1 + ε)⁻¹ by dsimp [t]; field_simp; ring, inv_inv]
  let F : AdmFin n → Set ℝ := fun σ ↦
    if Real.exp ((1 + ε) * (n : ℝ)) ≤ (σ.1 (lastFin n hn) : ℝ) - 1
    then engelCylinder n σ.1 else ∅
  have hcov : {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧
      Real.exp ((1 + ε) * (n : ℝ)) ≤ (engelDigit n x : ℝ) - 1} ⊆ ⋃ σ : AdmFin n, F σ := by
    intro x ⟨hx, hirr, hge⟩
    obtain ⟨hadm, hmem⟩ := irrational_digit_mem_cylinder hx hirr n
    refine Set.mem_iUnion.mpr ⟨⟨fun i ↦ engelDigit (i.1 + 1) x, hadm⟩, ?_⟩
    have hcond : Real.exp ((1 + ε) * (n : ℝ)) ≤
        (engelDigit ((lastFin n hn).1 + 1) x : ℝ) - 1 := by
      simpa [lastFin, Nat.sub_add_cancel hn] using hge
    simpa only [F, hcond, ↓reduceIte] using hmem
  have hterm : ∀ σ : AdmFin n, MeasureTheory.volume (F σ) ≤
      ENNReal.ofReal ((Real.exp (-ε)) ^ n) *
        ENNReal.ofReal (cylLen n hn σ.1 * ((σ.1 (lastFin n hn) : ℝ) - 1) ^ t) := fun σ ↦ by
    dsimp [F]
    split_ifs with hge
    · rw [volume_engelCylinder_eq hn σ.2, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_le : (Real.exp ε) ^ n ≤ ((σ.1 (lastFin n hn) : ℝ) - 1) ^ t := by
        have hexp : (Real.exp ((1 + ε) * (n : ℝ))) ^ t = (Real.exp ε) ^ n := by
          rw [rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
            show (1 + ε) * (n : ℝ) * t = (n : ℝ) * ε by dsimp [t]; field_simp, Real.exp_nat_mul]
        exact hexp ▸ rpow_le_rpow (Real.exp_pos _).le hge ht0.le
      have hexp_inv : (Real.exp (-ε)) ^ n * (Real.exp ε) ^ n = 1 := by
        rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
      have hcyl_nn := (cylLen_pos hn σ.2).le
      calc
        cylLen n hn σ.1 = cylLen n hn σ.1 * ((Real.exp (-ε)) ^ n * (Real.exp ε) ^ n) := by
          rw [hexp_inv, mul_one]
        _ ≤ cylLen n hn σ.1 * ((Real.exp (-ε)) ^ n * ((σ.1 (lastFin n hn) : ℝ) - 1) ^ t) := by
          gcongr
        _ = (Real.exp (-ε)) ^ n * (cylLen n hn σ.1 * ((σ.1 (lastFin n hn) : ℝ) - 1) ^ t) := by ring
    · simp
  calc
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧
        Real.exp ((1 + ε) * (n : ℝ)) ≤ (engelDigit n x : ℝ) - 1}
      ≤ MeasureTheory.volume (⋃ σ : AdmFin n, F σ) := MeasureTheory.measure_mono hcov
    _ ≤ ∑' σ : AdmFin n, MeasureTheory.volume (F σ) := MeasureTheory.measure_iUnion_le F
    _ ≤ ∑' σ : AdmFin n, ENNReal.ofReal ((Real.exp (-ε)) ^ n) *
          ENNReal.ofReal (cylLen n hn σ.1 * ((σ.1 (lastFin n hn) : ℝ) - 1) ^ t) := by
        gcongr with σ; exact hterm σ
    _ = ENNReal.ofReal ((Real.exp (-ε)) ^ n) * ∑' σ : AdmFin n,
          ENNReal.ofReal (cylLen n hn σ.1 * ((σ.1 (lastFin n hn) : ℝ) - 1) ^ t) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((Real.exp (-ε)) ^ n) * (ENNReal.ofReal ((1 - t)⁻¹)) ^ n := by
        gcongr; exact tsum_admFin_upper_le ht0 ht1 hn
    _ = (ENNReal.ofReal ((1 + ε) * Real.exp (-ε))) ^ n := by
        rw [h1t_inv, ENNReal.ofReal_pow (Real.exp_pos _).le, ← mul_pow,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

private lemma ae_eventually_upper_log_engelDigit {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo (0 : ℝ) 1 → Irrational x →
      ∀ᶠ n : ℕ in Filter.atTop, Real.log (engelDigit n x : ℝ) / (n : ℝ) < 1 + 2 * ε := by
  let B : ℕ → Set ℝ := fun k ↦ {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧
    Real.exp ((1 + ε) * ((k + 1 : ℕ) : ℝ)) ≤ (engelDigit (k + 1) x : ℝ) - 1}
  set r : ℝ := (1 + ε) * Real.exp (-ε)
  have hr_lt : r < 1 := by
    have hmul := mul_lt_mul_of_pos_right
      (by linarith [Real.add_one_lt_exp hε.ne'] : 1 + ε < Real.exp ε) (Real.exp_pos (-ε))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hsum_lt_top : (∑' k : ℕ, MeasureTheory.volume (B k)) < ⊤ := by
    calc
      (∑' k : ℕ, MeasureTheory.volume (B k)) ≤ ∑' k : ℕ, (ENNReal.ofReal r) ^ (k + 1) := by
        gcongr with k; exact volume_upperBadSet_le hε (Nat.le_add_left 1 k)
      _ = ENNReal.ofReal r * ∑' k : ℕ, (ENNReal.ofReal r) ^ k := by
        simp_rw [pow_succ', ENNReal.tsum_mul_left]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr hr_lt))
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum_lt_top.ne] with x hxB hx hirr
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hxB
  have hall2 := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
  refine Filter.eventually_atTop.mpr ⟨max (K + 1) (⌈1 / ε⌉₊ + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (Nat.le_add_left 1 K).trans ((le_max_left _ _).trans hn)
  have hnotB : x ∉ B (n - 1) :=
    hK (n - 1) (by have := (le_max_left (K + 1) (⌈1 / ε⌉₊ + 1)).trans hn; omega)
  have hlt_exp : (engelDigit n x : ℝ) - 1 < Real.exp ((1 + ε) * (n : ℝ)) := by
    by_contra hge; exact hnotB ⟨hx, hirr, by simpa [Nat.sub_add_cancel hn1] using not_lt.mp hge⟩
  have htwo_lt_e : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp one_ne_zero
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((1 + ε) * (n : ℝ)) := Real.one_le_exp (by positivity)
  have hdig_lt : (engelDigit n x : ℝ) < Real.exp (1 + (1 + ε) * (n : ℝ)) := by
    calc
      (engelDigit n x : ℝ) < 2 * Real.exp ((1 + ε) * (n : ℝ)) := by linarith
      _ < Real.exp 1 * Real.exp ((1 + ε) * (n : ℝ)) :=
        mul_lt_mul_of_pos_right htwo_lt_e (Real.exp_pos _)
      _ = Real.exp (1 + (1 + ε) * (n : ℝ)) := (Real.exp_add _ _).symm
  have hd_pos : (0 : ℝ) < (engelDigit n x : ℝ) := by
    have := hall2 n hn1; exact_mod_cast (by omega : 0 < engelDigit n x)
  have hlog_lt : Real.log (engelDigit n x : ℝ) < 1 + (1 + ε) * (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log hd_pos hdig_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_eps : (1 : ℝ) < ε * (n : ℝ) := by
    have hn_gt : (⌈1 / ε⌉₊ : ℝ) < (n : ℝ) := by
      have := (le_max_right (K + 1) (⌈1 / ε⌉₊ + 1)).trans hn
      exact_mod_cast (by omega : ⌈1 / ε⌉₊ < n)
    have := (div_lt_iff₀ hε).mp ((Nat.le_ceil (1 / ε)).trans_lt hn_gt)
    linarith
  rw [div_lt_iff₀ hn_pos]; linarith

/-! ### 3. Lower-tail negative-moment and Borel–Cantelli bound -/

private lemma lower_step_ineq {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    1 / (((d : ℝ) - 1) * (d : ℝ) ^ (1 + t)) ≤
      ((((d : ℝ) - 1) ^ (1 + t))⁻¹ - ((d : ℝ) ^ (1 + t))⁻¹) / (1 + t) := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1t_pos : 0 < 1 + t := by linarith
  set s : ℝ := 1 / (1 + t)
  have hs0 : 0 < s := div_pos zero_lt_one h1t_pos
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one h1t_pos).mpr (by linarith))
  set u : ℝ := 1 + (1 + t) / ((d : ℝ) - 1)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hs0.le hs1 hu_pos.le zero_le_one
    (by ring : s + (1 - s) = 1)
  rw [one_rpow, mul_one, mul_one,
    show s * u + (1 - s) = (d : ℝ) / ((d : ℝ) - 1) by dsimp [s, u]; field_simp; ring] at hamgm
  have hpow := rpow_le_rpow (rpow_nonneg hu_pos.le s) hamgm h1t_pos.le
  rw [← rpow_mul hu_pos.le, show s * (1 + t) = 1 by dsimp [s]; field_simp, rpow_one,
    div_rpow hd_pos.le hd1_pos.le] at hpow
  have hds_pos : 0 < (d : ℝ) ^ (1 + t) := rpow_pos_of_pos hd_pos (1 + t)
  have hd1s_pos : 0 < ((d : ℝ) - 1) ^ (1 + t) := rpow_pos_of_pos hd1_pos (1 + t)
  have hmul := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hds_pos.le)
  rw [show (d : ℝ) ^ (1 + t) / ((d : ℝ) - 1) ^ (1 + t) * ((d : ℝ) ^ (1 + t))⁻¹ =
      (((d : ℝ) - 1) ^ (1 + t))⁻¹ by field_simp,
    show u * ((d : ℝ) ^ (1 + t))⁻¹ =
      ((d : ℝ) ^ (1 + t))⁻¹ + (1 + t) / (((d : ℝ) - 1) * (d : ℝ) ^ (1 + t)) by
        dsimp [u]; field_simp] at hmul
  rw [le_div_iff₀ h1t_pos]
  linarith [show 1 / (((d : ℝ) - 1) * (d : ℝ) ^ (1 + t)) * (1 + t) =
    (1 + t) / (((d : ℝ) - 1) * (d : ℝ) ^ (1 + t)) by ring]

private lemma tsum_lower_tail_le {M a : ℕ} (hM : 2 ≤ M) (ha : M ≤ a) {t : ℝ} (ht : 0 < t) :
    (∑' d : {d : ℕ // a ≤ d},
      ENNReal.ofReal ((((a : ℝ) - 1) / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) * ((d.1 : ℝ) ^ t)⁻¹)) ≤
      ENNReal.ofReal ((((M : ℝ) / ((M : ℝ) - 1)) ^ t / (1 + t)) * ((a : ℝ) ^ t)⁻¹) := by
  rw [← (natGeEquiv a).tsum_eq]
  have ha2 : 2 ≤ a := hM.trans ha
  have hM_cast : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ha_cast : (M : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have h1t_pos : 0 < 1 + t := by linarith
  let f : ℕ → ℝ := fun k ↦
    (((a : ℝ) - 1) / (((a + k : ℕ) : ℝ) * (((a + k : ℕ) : ℝ) - 1))) * ((((a + k : ℕ) : ℝ) ^ t)⁻¹)
  let g : ℕ → ℝ := fun k ↦ (((a : ℝ) + (k : ℝ) - 1) ^ (1 + t))⁻¹
  have hf : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp [f]
    have : (2 : ℝ) ≤ ((a + k : ℕ) : ℝ) := by exact_mod_cast ha2.trans (Nat.le_add_right a k)
    have : (0 : ℝ) < ((a + k : ℕ) : ℝ) - 1 := by linarith
    positivity
  have hg : ∀ k, 0 ≤ g k := fun k ↦ by
    dsimp [g]
    have : (0 : ℝ) < (a : ℝ) + (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have hstep : ∀ k, f k ≤ ((a : ℝ) - 1) / (1 + t) * (g k - g (k + 1)) := fun k ↦ by
    set d := a + k
    have hd : 2 ≤ d := ha2.trans (Nat.le_add_right a k)
    have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hpow : (d : ℝ) * (d : ℝ) ^ t = (d : ℝ) ^ (1 + t) :=
      (rpow_one_add' hd_pos.le h1t_pos.ne').symm
    have hfk : f k = ((a : ℝ) - 1) * (1 / (((d : ℝ) - 1) * (d : ℝ) ^ (1 + t))) := by
      change (((a : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 1))) * ((d : ℝ) ^ t)⁻¹ =
        ((a : ℝ) - 1) * (1 / (((d : ℝ) - 1) * (d : ℝ) ^ (1 + t)))
      rw [← hpow]
      have hdt_ne : (d : ℝ) ^ t ≠ 0 := (rpow_pos_of_pos hd_pos t).ne'
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
      field_simp
    have hgk : g k - g (k + 1) = (((d : ℝ) - 1) ^ (1 + t))⁻¹ - ((d : ℝ) ^ (1 + t))⁻¹ := by
      dsimp [g, d]; push_cast; ring_nf
    rw [hfk, hgk]
    have hineq := mul_le_mul_of_nonneg_left (lower_step_ineq hd ht) ha1_pos.le
    linarith [show ((a : ℝ) - 1) *
        (((((d : ℝ) - 1) ^ (1 + t))⁻¹ - ((d : ℝ) ^ (1 + t))⁻¹) / (1 + t)) =
      ((a : ℝ) - 1) / (1 + t) * ((((d : ℝ) - 1) ^ (1 + t))⁻¹ - ((d : ℝ) ^ (1 + t))⁻¹) by ring]
  have hratio : (((a : ℝ) - 1) ^ t)⁻¹ ≤ ((M : ℝ) / ((M : ℝ) - 1)) ^ t * ((a : ℝ) ^ t)⁻¹ := by
    have hdiv_le : (a : ℝ) / ((a : ℝ) - 1) ≤ (M : ℝ) / ((M : ℝ) - 1) := by
      rw [div_le_div_iff₀ ha1_pos hM1_pos]; nlinarith
    have hrpow_le := rpow_le_rpow (div_nonneg ha_pos.le ha1_pos.le) hdiv_le ht.le
    rw [div_rpow ha_pos.le ha1_pos.le] at hrpow_le
    have hat_pos : 0 < (a : ℝ) ^ t := rpow_pos_of_pos ha_pos t
    have hmul := mul_le_mul_of_nonneg_right hrpow_le (inv_nonneg.mpr hat_pos.le)
    rwa [div_mul_eq_mul_div, mul_inv_cancel₀ hat_pos.ne', one_div] at hmul
  refine (tsum_ofReal_le_of_telescoping (by positivity) hf hg hstep).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hg0 : ((a : ℝ) - 1) / (1 + t) * g 0 = (((a : ℝ) - 1) ^ t)⁻¹ / (1 + t) := by
    dsimp [g]
    rw [Nat.cast_zero, add_zero, rpow_one_add' ha1_pos.le h1t_pos.ne']
    have ha1_ne : (a : ℝ) - 1 ≠ 0 := ha1_pos.ne'
    have ha1t_ne : ((a : ℝ) - 1) ^ t ≠ 0 := (rpow_pos_of_pos ha1_pos t).ne'
    field_simp
  rw [hg0]
  have := div_le_div_of_nonneg_right hratio h1t_pos.le
  linarith [show ((M : ℝ) / ((M : ℝ) - 1)) ^ t * ((a : ℝ) ^ t)⁻¹ / (1 + t) =
    (((M : ℝ) / ((M : ℝ) - 1)) ^ t / (1 + t)) * ((a : ℝ) ^ t)⁻¹ by ring]

private abbrev AdmFinGe (N M n : ℕ) (hN : 1 ≤ N) (hn : N ≤ n) : Type :=
  {σ : Fin n → ℕ // IsEngelAdmissibleFin n σ ∧ M ≤ σ ⟨N - 1, by omega⟩}

private def admFinGeSuccEquiv {N M n : ℕ} (hN : 1 ≤ N) (hn : N ≤ n) :
    (Σ σ : AdmFinGe N M n hN hn, {d : ℕ // σ.1 (lastFin n (hN.trans hn)) ≤ d}) ≃
      AdmFinGe N M (n + 1) hN (hn.trans (Nat.le_succ n)) where
  toFun p := ⟨Fin.snoc p.1.1 p.2.1, isEngelAdmissibleFin_snoc (hN.trans hn) p.1.2.1 p.2.2, by
    have hidx : (⟨N - 1, by omega⟩ : Fin (n + 1)) = (⟨N - 1, by omega⟩ : Fin n).castSucc := by
      ext; simp
    rw [hidx, Fin.snoc_castSucc]; exact p.1.2.2⟩
  invFun τ := ⟨⟨Fin.init τ.1, (isEngelAdmissibleFin_init (hN.trans hn) τ.2.1).1,
    by simpa [Fin.init] using τ.2.2⟩,
    ⟨τ.1 (Fin.last n), (isEngelAdmissibleFin_init (hN.trans hn) τ.2.1).2⟩⟩
  left_inv p := by rcases p with ⟨⟨σ, hσ, hM⟩, ⟨d, hd⟩⟩; ext <;> simp
  right_inv τ := Subtype.ext (Fin.snoc_init_self τ.1)

private lemma tsum_admFinGe_base_le_one {N M : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    (∑' σ : AdmFinGe N M N hN le_rfl,
      ENNReal.ofReal (cylLen N hN σ.1 * ((σ.1 (lastFin N hN) : ℝ) ^ t)⁻¹)) ≤ 1 := by
  have hterm : ∀ σ : AdmFinGe N M N hN le_rfl,
      ENNReal.ofReal (cylLen N hN σ.1 * ((σ.1 (lastFin N hN) : ℝ) ^ t)⁻¹) ≤
        MeasureTheory.volume (engelCylinder N σ.1) := fun σ ↦ by
    rw [volume_engelCylinder_eq hN σ.2.1]
    have ha1 : (1 : ℝ) ≤ (σ.1 (lastFin N hN) : ℝ) := by
      have := (isEngelAdmissibleFin_iff.mp σ.2.1).1 (lastFin N hN)
      exact_mod_cast (by omega : 1 ≤ σ.1 (lastFin N hN))
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (cylLen_pos hN σ.2.1).le
      (inv_le_one_of_one_le₀ (one_le_rpow ha1 ht.le)))
  have hmeas : ∀ σ : AdmFinGe N M N hN le_rfl, MeasurableSet (engelCylinder N σ.1) := fun σ ↦ by
    rw [engelCylinder_eq_Ico hN σ.2.1]; exact measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint
      fun σ : AdmFinGe N M N hN le_rfl ↦ engelCylinder N σ.1) :=
    fun _ _ hne ↦ engelCylinder_disjoint_of_ne fun h ↦ hne (Subtype.ext h)
  calc
    (∑' σ : AdmFinGe N M N hN le_rfl,
        ENNReal.ofReal (cylLen N hN σ.1 * ((σ.1 (lastFin N hN) : ℝ) ^ t)⁻¹))
      ≤ ∑' σ : AdmFinGe N M N hN le_rfl, MeasureTheory.volume (engelCylinder N σ.1) := by
        gcongr with σ; exact hterm σ
    _ = MeasureTheory.volume (⋃ σ : AdmFinGe N M N hN le_rfl, engelCylinder N σ.1) :=
        (MeasureTheory.measure_iUnion hdisj hmeas).symm
    _ ≤ MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) :=
        MeasureTheory.measure_mono (Set.iUnion_subset fun σ ↦ engelCylinder_subset_Ioo N σ.1)
    _ = 1 := by simp [Real.volume_Ioo]

private lemma tsum_admFinGe_lower_le {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) {t : ℝ} (ht : 0 < t)
    (k : ℕ) :
    (∑' σ : AdmFinGe N M (N + k) hN (Nat.le_add_right N k),
      ENNReal.ofReal (cylLen (N + k) (hN.trans (Nat.le_add_right N k)) σ.1 *
        ((σ.1 (lastFin (N + k) (hN.trans (Nat.le_add_right N k))) : ℝ) ^ t)⁻¹)) ≤
      (ENNReal.ofReal (((M : ℝ) / ((M : ℝ) - 1)) ^ t / (1 + t))) ^ k := by
  induction k with
  | zero => simpa using tsum_admFinGe_base_le_one hN ht
  | succ k ih =>
    set n := N + k
    have hn : N ≤ n := Nat.le_add_right N k
    have hn0 : 0 < n := hN.trans hn
    set c : ℝ := ((M : ℝ) / ((M : ℝ) - 1)) ^ t / (1 + t)
    have hc_nn : 0 ≤ c := by
      dsimp [c]
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have : (0 : ℝ) < (M : ℝ) - 1 := by linarith
      positivity
    change (∑' σ : AdmFinGe N M (n + 1) hN (hn.trans (Nat.le_succ n)),
        ENNReal.ofReal (cylLen (n + 1) (Nat.succ_pos n) σ.1 *
          ((σ.1 (lastFin (n + 1) (Nat.succ_pos n)) : ℝ) ^ t)⁻¹)) ≤ (ENNReal.ofReal c) ^ (k + 1)
    rw [← (admFinGeSuccEquiv hN hn).tsum_eq, tsum_sigma']
    have hinner : ∀ σ : AdmFinGe N M n hN hn,
        (∑' d : {d : ℕ // σ.1 (lastFin n hn0) ≤ d}, ENNReal.ofReal
          (cylLen (n + 1) (Nat.succ_pos n) ((admFinGeSuccEquiv hN hn) ⟨σ, d⟩).1 *
            ((((admFinGeSuccEquiv hN hn) ⟨σ, d⟩).1
              (lastFin (n + 1) (Nat.succ_pos n)) : ℝ) ^ t)⁻¹)) ≤
          ENNReal.ofReal c * ENNReal.ofReal (cylLen n hn0 σ.1 * ((σ.1 (lastFin n hn0) : ℝ) ^ t)⁻¹)
          := fun σ ↦ by
      have haM : M ≤ σ.1 (lastFin n hn0) := σ.2.2.trans
        ((isEngelAdmissibleFin_iff.mp σ.2.1).2 (show (⟨N - 1, by omega⟩ : Fin n) ≤ lastFin n hn0 by
          rw [Fin.le_def]; dsimp [lastFin]; omega))
      have hcyl_nn : 0 ≤ cylLen n hn0 σ.1 := (cylLen_pos hn0 σ.2.1).le
      have hterm : ∀ d : {d : ℕ // σ.1 (lastFin n hn0) ≤ d}, ENNReal.ofReal
          (cylLen (n + 1) (Nat.succ_pos n) ((admFinGeSuccEquiv hN hn) ⟨σ, d⟩).1 *
            ((((admFinGeSuccEquiv hN hn) ⟨σ, d⟩).1
              (lastFin (n + 1) (Nat.succ_pos n)) : ℝ) ^ t)⁻¹) =
          ENNReal.ofReal (cylLen n hn0 σ.1) * ENNReal.ofReal
            ((((σ.1 (lastFin n hn0) : ℝ) - 1) / ((d.1 : ℝ) * ((d.1 : ℝ) - 1))) *
              ((d.1 : ℝ) ^ t)⁻¹) := fun d ↦ by
        have hlast : lastFin (n + 1) (Nat.succ_pos n) = Fin.last n := by ext; simp [lastFin]
        change ENNReal.ofReal (cylLen (n + 1) (Nat.succ_pos n) (Fin.snoc σ.1 d.1) *
          (((Fin.snoc (α := fun _ ↦ ℕ) σ.1 d.1 (lastFin (n + 1) (Nat.succ_pos n))) : ℝ) ^ t)⁻¹) = _
        rw [cylLen_snoc hn0 σ.2.1 d.1, hlast, Fin.snoc_last, mul_assoc, ENNReal.ofReal_mul hcyl_nn]
      simp_rw [hterm, ENNReal.tsum_mul_left]
      refine (mul_le_mul_right (tsum_lower_tail_le hM haM ht) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hcyl_nn, ← ENNReal.ofReal_mul hc_nn]
      congr 1; ring
    calc
      (∑' σ : AdmFinGe N M n hN hn, ∑' d : {d : ℕ // σ.1 (lastFin n hn0) ≤ d}, ENNReal.ofReal
          (cylLen (n + 1) (Nat.succ_pos n) ((admFinGeSuccEquiv hN hn) ⟨σ, d⟩).1 *
            ((((admFinGeSuccEquiv hN hn) ⟨σ, d⟩).1
              (lastFin (n + 1) (Nat.succ_pos n)) : ℝ) ^ t)⁻¹))
        ≤ ∑' σ : AdmFinGe N M n hN hn, ENNReal.ofReal c *
            ENNReal.ofReal (cylLen n hn0 σ.1 * ((σ.1 (lastFin n hn0) : ℝ) ^ t)⁻¹) := by
          gcongr with σ; exact hinner σ
      _ = ENNReal.ofReal c * ∑' σ : AdmFinGe N M n hN hn,
            ENNReal.ofReal (cylLen n hn0 σ.1 * ((σ.1 (lastFin n hn0) : ℝ) ^ t)⁻¹) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c) ^ k := by gcongr
      _ = (ENNReal.ofReal c) ^ (k + 1) := (pow_succ' _ _).symm

private lemma exists_cutoff_mul_rho_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ M : ℕ, 2 ≤ M ∧
      (((M : ℝ) / ((M : ℝ) - 1)) ^ (ε / 2) / (1 + ε / 2)) * Real.exp ((ε / 2) * (1 - ε)) < 1 := by
  set t : ℝ := ε / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have h1t_pos : 0 < 1 + t := by linarith
  have hlt_log : t * (1 - ε) < Real.log (1 + t) := by
    have hlog_ge : t / (1 + t) ≤ Real.log (1 + t) := by
      have h := Real.one_sub_inv_le_log_of_pos h1t_pos
      linarith [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp; ring]
    refine ((lt_div_iff₀ h1t_pos).mpr ?_).trans_le hlog_ge
    have hid : t - t * (1 - ε) * (1 + t) = ε * ε * (1 + ε) / 4 := by dsimp [t]; ring
    have hpos : 0 < ε * ε * (1 + ε) / 4 := by positivity
    linarith
  set ρ₀ : ℝ := Real.exp (t * (1 - ε)) / (1 + t)
  have hρ0_pos : 0 < ρ₀ := div_pos (Real.exp_pos _) h1t_pos
  have hρ0_lt : ρ₀ < 1 := (div_lt_one h1t_pos).mpr
    (by simpa [Real.exp_log h1t_pos] using Real.exp_lt_exp.mpr hlt_log)
  set δ : ℝ := (ρ₀⁻¹) ^ (1 / t) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr
    (Real.one_lt_rpow (one_lt_inv_iff₀.mpr ⟨hρ0_pos, hρ0_lt⟩) (one_div_pos.mpr ht0))
  set M : ℕ := ⌈δ⁻¹⌉₊ + 2
  refine ⟨M, Nat.le_add_left 2 ⌈δ⁻¹⌉₊, ?_⟩
  have hM1_gt : δ⁻¹ < (M : ℝ) - 1 := by
    linarith [Nat.le_ceil δ⁻¹, show (M : ℝ) - 1 = (⌈δ⁻¹⌉₊ : ℝ) + 1 by dsimp [M]; push_cast; ring]
  have hM1_pos : 0 < (M : ℝ) - 1 := (inv_pos.mpr hδ_pos).trans hM1_gt
  have hM_pos : 0 < (M : ℝ) := by linarith
  have hfrac_lt : (M : ℝ) / ((M : ℝ) - 1) < (ρ₀⁻¹) ^ (1 / t) := by
    have hmul := mul_lt_mul_of_pos_left hM1_gt hδ_pos
    rw [mul_inv_cancel₀ hδ_pos.ne'] at hmul
    have h1div : 1 / ((M : ℝ) - 1) < δ := (div_lt_iff₀ hM1_pos).mpr (by linarith)
    rw [show (M : ℝ) / ((M : ℝ) - 1) = 1 + 1 / ((M : ℝ) - 1) by field_simp; ring]
    dsimp [δ] at h1div; linarith
  have hpow_lt : ((M : ℝ) / ((M : ℝ) - 1)) ^ t < ρ₀⁻¹ := by
    have h := rpow_lt_rpow (div_nonneg hM_pos.le hM1_pos.le) hfrac_lt ht0
    rwa [← rpow_mul (inv_nonneg.mpr hρ0_pos.le), one_div_mul_cancel ht0.ne', rpow_one] at h
  have hmul_lt := mul_lt_mul_of_pos_right hpow_lt hρ0_pos
  rw [inv_mul_cancel₀ hρ0_pos.ne'] at hmul_lt
  simpa [ρ₀, t, div_mul_eq_mul_div, mul_div_assoc] using hmul_lt

private lemma volume_lowerBadSet_le {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) {ε : ℝ}
    (hε0 : 0 < ε) (k : ℕ) :
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ M ≤ engelDigit N x ∧
      (engelDigit (N + k) x : ℝ) ≤ Real.exp ((1 - ε) * ((N + k : ℕ) : ℝ))} ≤
      ENNReal.ofReal (Real.exp ((ε / 2) * (1 - ε) * (N : ℝ))) *
        (ENNReal.ofReal ((((M : ℝ) / ((M : ℝ) - 1)) ^ (ε / 2) / (1 + ε / 2)) *
          Real.exp ((ε / 2) * (1 - ε)))) ^ k := by
  classical
  set t : ℝ := ε / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  set n := N + k
  have hn : N ≤ n := Nat.le_add_right N k
  have hn1 : 1 ≤ n := hN.trans hn
  let F : AdmFinGe N M n hN hn → Set ℝ := fun σ ↦
    if (σ.1 (lastFin n hn1) : ℝ) ≤ Real.exp ((1 - ε) * (n : ℝ)) then engelCylinder n σ.1 else ∅
  have hcov : {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ M ≤ engelDigit N x ∧
      (engelDigit n x : ℝ) ≤ Real.exp ((1 - ε) * (n : ℝ))} ⊆ ⋃ σ : AdmFinGe N M n hN hn, F σ := by
    intro x ⟨hx, hirr, hMN, hle⟩
    obtain ⟨hadm, hmem⟩ := irrational_digit_mem_cylinder hx hirr n
    have hN_ge : M ≤ engelDigit ((⟨N - 1, by omega⟩ : Fin n).1 + 1) x := by
      simpa [Nat.sub_add_cancel hN] using hMN
    have hlast_le : (engelDigit ((lastFin n hn1).1 + 1) x : ℝ) ≤ Real.exp ((1 - ε) * (n : ℝ)) := by
      simpa [lastFin, Nat.sub_add_cancel hn1] using hle
    exact Set.mem_iUnion.mpr
      ⟨⟨fun i ↦ engelDigit (i.1 + 1) x, hadm, hN_ge⟩, by simpa only [F, hlast_le, ↓reduceIte]⟩
  have hterm : ∀ σ : AdmFinGe N M n hN hn, MeasureTheory.volume (F σ) ≤
      ENNReal.ofReal (Real.exp (t * (1 - ε) * (n : ℝ))) *
        ENNReal.ofReal (cylLen n hn1 σ.1 * ((σ.1 (lastFin n hn1) : ℝ) ^ t)⁻¹) := fun σ ↦ by
    dsimp [F]
    split_ifs with hle
    · rw [volume_engelCylinder_eq hn1 σ.2.1, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd_pos : (0 : ℝ) < (σ.1 (lastFin n hn1) : ℝ) := by
        have := (isEngelAdmissibleFin_iff.mp σ.2.1).1 (lastFin n hn1)
        exact_mod_cast (by omega : 0 < σ.1 (lastFin n hn1))
      have hpow_le : (σ.1 (lastFin n hn1) : ℝ) ^ t ≤ Real.exp (t * (1 - ε) * (n : ℝ)) := by
        simpa [rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm, mul_left_comm, mul_assoc]
          using rpow_le_rpow hd_pos.le hle ht0.le
      have hmul_ge1 : 1 ≤ Real.exp (t * (1 - ε) * (n : ℝ)) * ((σ.1 (lastFin n hn1) : ℝ) ^ t)⁻¹ :=
        (le_mul_inv_iff₀ (rpow_pos_of_pos hd_pos t)).mpr (by simpa using hpow_le)
      calc
        cylLen n hn1 σ.1 = cylLen n hn1 σ.1 * 1 := (mul_one _).symm
        _ ≤ cylLen n hn1 σ.1 *
              (Real.exp (t * (1 - ε) * (n : ℝ)) * ((σ.1 (lastFin n hn1) : ℝ) ^ t)⁻¹) :=
            mul_le_mul_of_nonneg_left hmul_ge1 (cylLen_pos hn1 σ.2.1).le
        _ = Real.exp (t * (1 - ε) * (n : ℝ)) *
              (cylLen n hn1 σ.1 * ((σ.1 (lastFin n hn1) : ℝ) ^ t)⁻¹) := by ring
    · simp
  have hexp_split : ENNReal.ofReal (Real.exp (t * (1 - ε) * (n : ℝ))) =
      ENNReal.ofReal (Real.exp (t * (1 - ε) * (N : ℝ))) *
        (ENNReal.ofReal (Real.exp (t * (1 - ε)))) ^ k := by
    rw [show t * (1 - ε) * (n : ℝ) = t * (1 - ε) * (N : ℝ) + (k : ℝ) * (t * (1 - ε)) by
        dsimp [n]; push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_pow (Real.exp_pos _).le]
  calc
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ M ≤ engelDigit N x ∧
        (engelDigit n x : ℝ) ≤ Real.exp ((1 - ε) * (n : ℝ))}
      ≤ MeasureTheory.volume (⋃ σ : AdmFinGe N M n hN hn, F σ) := MeasureTheory.measure_mono hcov
    _ ≤ ∑' σ : AdmFinGe N M n hN hn, MeasureTheory.volume (F σ) := MeasureTheory.measure_iUnion_le F
    _ ≤ ∑' σ : AdmFinGe N M n hN hn, ENNReal.ofReal (Real.exp (t * (1 - ε) * (n : ℝ))) *
          ENNReal.ofReal (cylLen n hn1 σ.1 * ((σ.1 (lastFin n hn1) : ℝ) ^ t)⁻¹) := by
        gcongr with σ; exact hterm σ
    _ = ENNReal.ofReal (Real.exp (t * (1 - ε) * (n : ℝ))) * ∑' σ : AdmFinGe N M n hN hn,
          ENNReal.ofReal (cylLen n hn1 σ.1 * ((σ.1 (lastFin n hn1) : ℝ) ^ t)⁻¹) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (t * (1 - ε) * (n : ℝ))) *
          (ENNReal.ofReal (((M : ℝ) / ((M : ℝ) - 1)) ^ t / (1 + t))) ^ k := by
        gcongr; exact tsum_admFinGe_lower_le hN hM ht0 k
    _ = ENNReal.ofReal (Real.exp (t * (1 - ε) * (N : ℝ))) *
          (ENNReal.ofReal
            ((((M : ℝ) / ((M : ℝ) - 1)) ^ t / (1 + t)) * Real.exp (t * (1 - ε)))) ^ k := by
        rw [hexp_split, mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          mul_comm (Real.exp (t * (1 - ε)))]

private lemma ae_eventually_lower_log_engelDigit {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo (0 : ℝ) 1 → Irrational x →
      ∀ᶠ n : ℕ in Filter.atTop, 1 - ε < Real.log (engelDigit n x : ℝ) / (n : ℝ) := by
  obtain ⟨M, hM2, hr_lt⟩ := exists_cutoff_mul_rho_lt_one hε0 hε1
  set r : ℝ := (((M : ℝ) / ((M : ℝ) - 1)) ^ (ε / 2) / (1 + ε / 2)) * Real.exp ((ε / 2) * (1 - ε))
  let B : ℕ → ℕ → Set ℝ := fun j k ↦
    {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ M ≤ engelDigit (j + 1) x ∧
      (engelDigit (j + 1 + k) x : ℝ) ≤ Real.exp ((1 - ε) * ((j + 1 + k : ℕ) : ℝ))}
  have hae_each : ∀ j : ℕ, ∀ᵐ x ∂MeasureTheory.volume, ∀ᶠ k : ℕ in Filter.atTop, x ∉ B j k := by
    intro j
    have hsum_lt_top : (∑' k : ℕ, MeasureTheory.volume (B j k)) < ⊤ := by
      calc
        (∑' k : ℕ, MeasureTheory.volume (B j k)) ≤ ∑' k : ℕ,
            ENNReal.ofReal (Real.exp ((ε / 2) * (1 - ε) * ((j + 1 : ℕ) : ℝ))) *
              (ENNReal.ofReal r) ^ k := by
          gcongr with k; exact volume_lowerBadSet_le (Nat.le_add_left 1 j) hM2 hε0 k
        _ = ENNReal.ofReal (Real.exp ((ε / 2) * (1 - ε) * ((j + 1 : ℕ) : ℝ))) *
              ∑' k : ℕ, (ENNReal.ofReal r) ^ k := ENNReal.tsum_mul_left
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr hr_lt))
    exact MeasureTheory.ae_eventually_notMem hsum_lt_top.ne
  filter_upwards [MeasureTheory.ae_all_iff.mpr hae_each] with x hxB hx hirr
  obtain ⟨N₀, hN₀⟩ :=
    (Filter.tendsto_atTop_atTop.mp (tendsto_engelDigit_atTop_of_irrational hx hirr)) M
  set j := max N₀ 1 - 1
  have hMj : M ≤ engelDigit (j + 1) x := by
    rw [Nat.sub_add_cancel (le_max_right N₀ 1)]
    exact hN₀ (max N₀ 1) (le_max_left N₀ 1)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hxB j)
  refine Filter.eventually_atTop.mpr ⟨j + 1 + K, fun n hn ↦ ?_⟩
  have hnotB : x ∉ B j (n - (j + 1)) := hK (n - (j + 1)) (by omega)
  have hexp_lt : Real.exp ((1 - ε) * (n : ℝ)) < (engelDigit n x : ℝ) := by
    by_contra hle
    exact hnotB ⟨hx, hirr, hMj, by
      simpa [Nat.add_sub_of_le (by omega : j + 1 ≤ n)] using not_lt.mp hle⟩
  have hlog_gt : (1 - ε) * (n : ℝ) < Real.log (engelDigit n x : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
  exact (lt_div_iff₀ (by exact_mod_cast (by omega : 0 < n))).mpr hlog_gt

/-! ### 4. Strong law of large numbers for Engel digits -/

private lemma ae_imp_tendsto_log_engelDigit_div :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo (0 : ℝ) 1 →
      Filter.Tendsto (fun n : ℕ ↦ Real.log (engelDigit n x : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
  have hae_irr : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo (0 : ℝ) 1 → Irrational x := by
    rw [MeasureTheory.ae_iff]; simpa only [not_imp] using volume_not_irrational_Ioo
  have hae_up : ∀ᵐ x ∂MeasureTheory.volume, ∀ m : ℕ, x ∈ Set.Ioo (0 : ℝ) 1 → Irrational x →
      ∀ᶠ n : ℕ in Filter.atTop,
        Real.log (engelDigit n x : ℝ) / (n : ℝ) < 1 + 2 * (1 / (2 * ((m : ℝ) + 1))) :=
    MeasureTheory.ae_all_iff.mpr fun m ↦
      ae_eventually_upper_log_engelDigit (by positivity : 0 < 1 / (2 * ((m : ℝ) + 1)))
  have hae_lo : ∀ᵐ x ∂MeasureTheory.volume, ∀ m : ℕ, x ∈ Set.Ioo (0 : ℝ) 1 → Irrational x →
      ∀ᶠ n : ℕ in Filter.atTop, 1 - 1 / ((m : ℝ) + 2) < Real.log (engelDigit n x : ℝ) / (n : ℝ) :=
    MeasureTheory.ae_all_iff.mpr fun m ↦ ae_eventually_lower_log_engelDigit (by positivity)
      ((div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 2)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  filter_upwards [hae_irr, hae_up, hae_lo] with x hx_irr hx_up hx_lo hx
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hm1_lt : 1 / ((m : ℝ) + 1) < δ := by simpa using hm
  have hm2_lt : 1 / ((m : ℝ) + 2) < δ :=
    (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans hm1_lt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hx_up m hx (hx_irr hx)).and (hx_lo m hx (hx_irr hx)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨h_hi, h_lo⟩
  have hmul : 2 * (1 / (2 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) := by field_simp
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Erdős–Rényi–Szüsz strong law of large numbers (null-complement form): the set of points
$x \in (0, 1)$ for which $\frac{\log d_n(x)}{n}$ fails to converge to $1$ as $n \to \infty$ has
Lebesgue measure $0$. -/
theorem volume_not_tendsto_log_engelDigit_div :
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 |
      ¬ Filter.Tendsto (fun n : ℕ ↦ Real.log (engelDigit n x : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1)} = 0 := by
  have hae := ae_imp_tendsto_log_engelDigit_div
  rw [MeasureTheory.ae_iff] at hae
  simpa only [not_imp] using hae

/-- Erdős–Rényi–Szüsz strong law of large numbers for Engel series digits: for Lebesgue almost
every $x \in (0, 1)$, $\lim_{n \to \infty} \frac{\log d_n(x)}{n} = 1$. -/
theorem ae_tendsto_log_engelDigit_div :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Filter.Tendsto (fun n : ℕ ↦ Real.log (engelDigit n x : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
  rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply' measurableSet_Ioo]
  have heq :
      {x : ℝ | ¬ Filter.Tendsto (fun n : ℕ ↦ Real.log (engelDigit n x : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1)} ∩ Set.Ioo (0 : ℝ) 1 =
      {x ∈ Set.Ioo (0 : ℝ) 1 |
        ¬ Filter.Tendsto (fun n : ℕ ↦ Real.log (engelDigit n x : ℝ) / (n : ℝ))
          Filter.atTop (nhds 1)} := by ext x; simp [and_comm]
  rw [heq]
  exact volume_not_tendsto_log_engelDigit_div

/-- The set of points $x \in (0, 1)$ whose Engel digits satisfy
$\lim_{n \to \infty} \frac{\log d_n(x)}{n} = 1$ has full Lebesgue measure $1$. -/
theorem volume_tendsto_log_engelDigit_div :
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 |
      Filter.Tendsto (fun n : ℕ ↦ Real.log (engelDigit n x : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1)} = 1 := by
  let G : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 |
    Filter.Tendsto (fun n : ℕ ↦ Real.log (engelDigit n x : ℝ) / (n : ℝ)) Filter.atTop (nhds 1)}
  let B : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 |
    ¬ Filter.Tendsto (fun n : ℕ ↦ Real.log (engelDigit n x : ℝ) / (n : ℝ)) Filter.atTop (nhds 1)}
  refine le_antisymm
    ((MeasureTheory.measure_mono (fun _ hx ↦ hx.1 : G ⊆ Set.Ioo (0 : ℝ) 1)).trans_eq
      (by simp [Real.volume_Ioo])) ?_
  have hcov : Set.Ioo (0 : ℝ) 1 ⊆ G ∪ B :=
    fun x hx ↦ (em _).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)
  calc
    (1 : ℝ≥0∞) = MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) := by simp [Real.volume_Ioo]
    _ ≤ MeasureTheory.volume (G ∪ B) := MeasureTheory.measure_mono hcov
    _ ≤ MeasureTheory.volume G + MeasureTheory.volume B := MeasureTheory.measure_union_le G B
    _ = MeasureTheory.volume G := by rw [volume_not_tendsto_log_engelDigit_div, add_zero]

end Papers.arxiv_2104_13006

end
