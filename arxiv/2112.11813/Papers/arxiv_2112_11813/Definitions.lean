module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos,
   "Weak Poissonian Correlations", arXiv:2112.11813, https://arxiv.org/abs/2112.11813, DOI:
   https://doi.org/10.1007/s10231-024-01463-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic

import PaperLib.NumberTheory.Equidistribution.Discrepancy

/-!
# Weak Poissonian Correlations: Core Definitions and Preliminary Lemmas

Core definitions, API lemmas, and Section 2 integral equivalences and lower bounds for weak
Poissonian pair and higher-order correlations modulo $1$.

## Main declarations

- **Signed distance and torus balls**: `Papers.arxiv_2112_11813.signedDistModOne`,
  `Papers.arxiv_2112_11813.abs_signedDistModOne`,
  `Papers.arxiv_2112_11813.distInt_le_iff_signedDistModOne_mem_Icc`,
  `Papers.arxiv_2112_11813.torusBall`,
  `Papers.arxiv_2112_11813.volume_real_torusBall_of_le_half`,
  `Papers.arxiv_2112_11813.volume_real_torusBall_of_half_le`,
  `Papers.arxiv_2112_11813.volume_real_torusBall_inter_torusBall`,
  `Papers.arxiv_2112_11813.torusBall_subset_iUnion_shift`.
- **Pair correlations and local count functions**: `Papers.arxiv_2112_11813.pairCorr`,
  `Papers.arxiv_2112_11813.HasBetaPPC`, `Papers.arxiv_2112_11813.HasPPC`,
  `Papers.arxiv_2112_11813.localCountFun`, `Papers.arxiv_2112_11813.localCountSqIntegral`,
  `Papers.arxiv_2112_11813.integral_localCountFun_shift_sq_eq`.
- **Higher-order correlations**: `Papers.arxiv_2112_11813.closedRect`,
  `Papers.arxiv_2112_11813.volume_real_closedRect`, `Papers.arxiv_2112_11813.higherCorr`,
  `Papers.arxiv_2112_11813.higherCorrStar`, `Papers.arxiv_2112_11813.coordCount`,
  `Papers.arxiv_2112_11813.HasHigherBetaPPC`,
  `Papers.arxiv_2112_11813.higherCorrStar_eq_sum_prod`,
  `Papers.arxiv_2112_11813.higherCorr_two_symm_eq_pairCorr`.
- **Preliminary integral relations**: `Papers.arxiv_2112_11813.integral_localCountFun_eq`,
  `Papers.arxiv_2112_11813.sq_le_localCountSqIntegral`,
  `Papers.arxiv_2112_11813.localCountSqIntegral_const_lt_sq`,
  `Papers.arxiv_2112_11813.intervalIntegral_pairCorr_eq_sum`,
  `Papers.arxiv_2112_11813.localCountSqIntegral_eq_integral_pairCorr_add`,
  `Papers.arxiv_2112_11813.integral_equivalence_tfae`,
  `Papers.arxiv_2112_11813.hasBetaPPC_iff_tendsto_localCountSqIntegral`,
  `Papers.arxiv_2112_11813.hasBetaPPC_zero_iff_lt_half`,
  `Papers.arxiv_2112_11813.hasBetaPPC_zero_iff_tendsto_localCountSqIntegral`,
  `Papers.arxiv_2112_11813.hasBetaPPC_zero_iff_tendsto_localCountSqIntegral_lt_half`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2112.11813`):

- Section 1.1 and Section 1.4:
  `Papers.arxiv_2112_11813.signedDistModOne`, `Papers.arxiv_2112_11813.torusBall`,
  `Papers.arxiv_2112_11813.pairCorr`, `Papers.arxiv_2112_11813.HasBetaPPC`,
  `Papers.arxiv_2112_11813.HasPPC`.
- Section 1.3 and Section 9: `Papers.arxiv_2112_11813.closedRect`,
  `Papers.arxiv_2112_11813.higherCorr`, `Papers.arxiv_2112_11813.higherCorrStar`,
  `Papers.arxiv_2112_11813.coordCount`, `Papers.arxiv_2112_11813.HasHigherBetaPPC`,
  `Papers.arxiv_2112_11813.higherCorrStar_eq_sum_prod`,
  `Papers.arxiv_2112_11813.higherCorr_two_symm_eq_pairCorr`.
- Section 2 (`\label{Fdef}`, Lemma 9 `\label{integral_equivalence}`,
  Lemma 10 `\label{integral_lower_bound}`): `Papers.arxiv_2112_11813.localCountFun`,
  `Papers.arxiv_2112_11813.localCountSqIntegral`,
  `Papers.arxiv_2112_11813.integral_localCountFun_eq`,
  `Papers.arxiv_2112_11813.sq_le_localCountSqIntegral`,
  `Papers.arxiv_2112_11813.localCountSqIntegral_const_lt_sq`,
  `Papers.arxiv_2112_11813.intervalIntegral_pairCorr_eq_sum`,
  `Papers.arxiv_2112_11813.localCountSqIntegral_eq_integral_pairCorr_add`,
  `Papers.arxiv_2112_11813.integral_equivalence_tfae`.

## Formalization Notes

- Section 2 (Lemma 10 `\label{integral_lower_bound}`) states $I_\beta(s, N) \ge s^2$ for all
  $0 \le \beta \le 1$, $s > 0$, $N \ge 1$, omitting $s \le N^\beta$; for $s > N^\beta$,
  $B(x_n, s / (2 N^\beta))$ covers $[0, 1]$ and $I_\beta(s, N) = N^{2\beta} < s^2$
  (`Papers.arxiv_2112_11813.localCountSqIntegral_const_lt_sq`).
- Section 2 (Lemma 9 `\label{integral_equivalence}`) uses
  $\lambda(B(x_m, s/(2 N^\beta)) \cap B(x_n, s/(2 N^\beta))) = \{s/N^\beta - \|x_n - x_m\|\}^+$,
  requiring $s / N^\beta \le 1 / 2$; when $\beta = 0$, this restricts the equivalence to
  $s_0 \le 1 / 2$ (for $\beta = 0$ and $s_0 = 1$, an equidistributed sequence satisfies (iii) on
  $(0, 1)$ while (i) fails at $s = 3/4$).
- Section 1.4 writes $1 - \{x\}$ for $\{x\} - 1$ (and $0 \le x \le 1/2$ for
  $0 \le \{x\} \le 1/2$); Sections 1.3 and 9 write $x_{i_{k-1}}$ for the last coordinate $x_{i_k}$.
-/

@[expose] public section

namespace Papers.arxiv_2112_11813

/-! ### Signed distance modulo one -/

/-- Signed distance $(\!(x)\!) \in (-1/2, 1/2]$ from $x \in \mathbb{R}$ to its nearest integer,
equal to $\{x\}$ when $\{x\} \le 1/2$ and $\{x\} - 1$ when $1/2 < \{x\} < 1$. -/
noncomputable def signedDistModOne (x : ℝ) : ℝ :=
  if Int.fract x ≤ 1 / 2 then Int.fract x else Int.fract x - 1

/-- Definitional equality for `Papers.arxiv_2112_11813.signedDistModOne`. -/
theorem signedDistModOne_def (x : ℝ) :
    signedDistModOne x = if Int.fract x ≤ 1 / 2 then Int.fract x else Int.fract x - 1 := rfl

@[simp, grind =] theorem signedDistModOne_zero : signedDistModOne 0 = 0 := by
  simp [signedDistModOne_def]
@[simp, grind =] theorem signedDistModOne_intCast (m : ℤ) : signedDistModOne m = 0 := by
  simp [signedDistModOne_def]
@[simp, grind =] theorem signedDistModOne_natCast (n : ℕ) : signedDistModOne n = 0 := by
  simp [signedDistModOne_def]
@[simp, grind =] theorem signedDistModOne_one : signedDistModOne 1 = 0 := by
  simpa using signedDistModOne_natCast 1
@[simp, grind =] theorem signedDistModOne_fract (x : ℝ) :
    signedDistModOne (Int.fract x) = signedDistModOne x := by simp [signedDistModOne_def]
@[simp, grind =] theorem signedDistModOne_add_intCast (x : ℝ) (m : ℤ) :
    signedDistModOne (x + m) = signedDistModOne x := by simp [signedDistModOne_def]
@[simp, grind =] theorem signedDistModOne_sub_intCast (x : ℝ) (m : ℤ) :
    signedDistModOne (x - m) = signedDistModOne x := by simp [signedDistModOne_def]

/-- Subtracting `signedDistModOne x` from `x` leaves an integer. -/
theorem exists_int_sub_signedDistModOne (x : ℝ) : ∃ m : ℤ, x - signedDistModOne x = m := by
  rw [signedDistModOne_def]; split_ifs
  · exact ⟨⌊x⌋, by rw [Int.fract]; ring⟩
  · exact ⟨⌊x⌋ + 1, by rw [Int.fract]; push_cast; ring⟩

/-- The signed distance $(\!(x - y)\!)$ depends only on the fractional parts $\{x\}$ and $\{y\}$. -/
theorem signedDistModOne_sub_eq_fract (x y : ℝ) :
    signedDistModOne (x - y) = signedDistModOne (Int.fract x - Int.fract y) := by
  rw [show x - y = Int.fract x - Int.fract y + ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) by
    rw [Int.fract, Int.fract]; push_cast; ring, signedDistModOne_add_intCast]

/-- The nearest-integer distance $\|x - y\|$ depends only on $\{x\}$ and $\{y\}$. -/
theorem distInt_sub_eq_fract (x y : ℝ) :
    Real.distInt (x - y) = Real.distInt (Int.fract x - Int.fract y) := by
  rw [show x - y = Int.fract x - Int.fract y + ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) by
    rw [Int.fract, Int.fract]; push_cast; ring, Real.distInt_add_intCast]

/-- The signed distance modulo one always lies in $(-1/2, 1/2]$. -/
theorem signedDistModOne_mem_Ioc (x : ℝ) : signedDistModOne x ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
  rw [signedDistModOne_def]; have := Int.fract_nonneg x; have := Int.fract_lt_one x
  split_ifs <;> exact ⟨by linarith, by linarith⟩

@[simp, grind =] theorem abs_signedDistModOne (x : ℝ) : |signedDistModOne x| = Real.distInt x := by
  rw [signedDistModOne_def, Real.distInt_eq_min_fract]
  have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x
  split_ifs with h
  · rw [abs_of_nonneg h0, min_eq_left (by linarith)]
  · rw [abs_of_neg (by linarith), neg_sub, min_eq_right (by linarith)]

/-- On $(-1/2, 1/2]$, the signed distance modulo one is the identity. -/
theorem signedDistModOne_eq_self_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    signedDistModOne x = x := by
  rw [signedDistModOne_def]; rcases le_or_gt 0 x with hx0 | hx0
  · rw [Int.fract_eq_self.mpr ⟨hx0, by linarith [hx.2]⟩]; simp only [hx.2, ↓reduceIte]
  · have hfr : Int.fract x = x + 1 := by
      rw [← Int.fract_add_one x, Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith⟩]
    simp only [hfr, show ¬ x + 1 ≤ 1 / 2 by linarith [hx.1], ↓reduceIte]; ring

/-- Away from the half-integers $\{x\} = 1/2$, the signed distance modulo one is odd. -/
theorem signedDistModOne_neg_of_ne_half {x : ℝ} (hx : Int.fract x ≠ 1 / 2) :
    signedDistModOne (-x) = -signedDistModOne x := by
  rw [signedDistModOne_def, signedDistModOne_def]
  rcases eq_or_lt_of_le (Int.fract_nonneg x) with h0 | h0
  · rw [← h0, Int.fract_neg_eq_zero.mpr h0.symm]; norm_num
  · have hfrn : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg h0.ne'
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp only [hlt.le, hfrn, show ¬ 1 - Int.fract x ≤ 1 / 2 by linarith, ↓reduceIte]; ring
    · simp only [not_le.mpr hgt, hfrn, show 1 - Int.fract x ≤ 1 / 2 by linarith, ↓reduceIte]; ring

/-- Equivalence between $\|x\| \le r$ and symmetric bounds $-r \le (\!(x)\!) \le r$. -/
theorem distInt_le_iff_signedDistModOne_mem_Icc (x r : ℝ) :
    Real.distInt x ≤ r ↔ -r ≤ signedDistModOne x ∧ signedDistModOne x ≤ r := by
  rw [← abs_signedDistModOne, abs_le]

/-! ### Torus balls and their Lebesgue measures -/

/-- Closed ball $B(x_0, r) = \{x \in [0, 1] : \|x - x_0\| \le r\}$ modulo $1$ inside $[0, 1]$. -/
def torusBall (x₀ r : ℝ) : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | Real.distInt (x - x₀) ≤ r}

/-- Definitional equality for `Papers.arxiv_2112_11813.torusBall`. -/
theorem torusBall_def (x₀ r : ℝ) :
    torusBall x₀ r = {x ∈ Set.Icc (0 : ℝ) 1 | Real.distInt (x - x₀) ≤ r} := rfl

@[simp, grind =] theorem mem_torusBall {x x₀ r : ℝ} :
    x ∈ torusBall x₀ r ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ Real.distInt (x - x₀) ≤ r := Iff.rfl

/-- Membership of $\{y\}$ in $B(x_0, r)$ is equivalent to $\|y - x_0\| \le r$. -/
theorem fract_mem_torusBall_iff (y x₀ r : ℝ) :
    Int.fract y ∈ torusBall x₀ r ↔ Real.distInt (y - x₀) ≤ r := by
  have hsub : Int.fract y - x₀ = y - x₀ - (⌊y⌋ : ℤ) := by rw [Int.fract]; ring
  exact ⟨fun h ↦ by simpa [mem_torusBall, hsub] using h.2,
    fun h ↦ ⟨⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, by simpa [hsub] using h⟩⟩

/-- Every torus ball $B(x_0, r)$ is Lebesgue measurable. -/
theorem measurableSet_torusBall (x₀ r : ℝ) : MeasurableSet (torusBall x₀ r) :=
  measurableSet_Icc.inter
    ((Real.continuous_distInt.comp (continuous_id.sub continuous_const)).measurable
      measurableSet_Iic)

private lemma volume_real_Icc_zero_one_inter_shift (A B : Set ℝ)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (x : ℝ)
    (hAB : ∀ u : ℝ, u + x ∈ A ↔ u ∈ B) (hB : ∀ u : ℝ, u + 1 ∈ B ↔ u ∈ B) :
    MeasureTheory.volume.real (Set.Icc (0 : ℝ) 1 ∩ A) =
      MeasureTheory.volume.real (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∩ B) := by
  classical
  have hae0 : (Set.Ioc (0 : ℝ) 1 ∩ A : Set ℝ) =ᵐ[MeasureTheory.volume] Set.Icc (0 : ℝ) 1 ∩ A :=
    MeasureTheory.Ioc_ae_eq_Icc.inter (.rfl : A =ᵐ[MeasureTheory.volume] A)
  have hind (S : Set ℝ) (hSm : MeasurableSet S) {a b : ℝ} (hab : a ≤ b) :
      (∫ t in a..b, S.indicator (fun _ ↦ (1 : ℝ)) t) =
        MeasureTheory.volume.real (Set.Ioc a b ∩ S) := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_indicator hSm,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hcomp : (∫ t in (0 : ℝ)..1, A.indicator (fun _ ↦ (1 : ℝ)) t) =
      ∫ u in (0 - x)..(1 - x), B.indicator (fun _ ↦ (1 : ℝ)) u := by
    have hc := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
      (fun u ↦ A.indicator (fun _ ↦ (1 : ℝ)) (u + x)) (-x)
    simp only [neg_add_cancel_right] at hc; rw [hc]
    exact intervalIntegral.integral_congr fun u _ ↦ by simp only [Set.indicator_apply, hAB u]
  have hper : Function.Periodic (B.indicator (fun _ ↦ (1 : ℝ))) 1 :=
    fun u ↦ by simp only [Set.indicator_apply, hB u]
  rw [← MeasureTheory.measureReal_congr hae0, ← hind A hAm zero_le_one, hcomp,
    show (0 : ℝ) - x = -x by ring, show (1 : ℝ) - x = -x + 1 by ring,
    hper.intervalIntegral_add_eq (-x) (-1 / 2), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    hind B hBm (by norm_num)]

private lemma Ioc_half_inter_distInt_ae_eq {r : ℝ} (hr : r ≤ 1 / 2) :
    (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∩ {u : ℝ | Real.distInt u ≤ r} : Set ℝ) =ᵐ[
      MeasureTheory.volume] Set.Icc (-r) r := by
  have h1 : Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∩ {u : ℝ | Real.distInt u ≤ r} =
      Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Icc (-r) r := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    exact and_congr_right fun hu ↦ by
      rw [← abs_signedDistModOne, signedDistModOne_eq_self_of_mem_Ioc hu, abs_le]
  rw [h1]
  have h2 := (MeasureTheory.Ioc_ae_eq_Icc (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).inter
    (.rfl : Set.Icc (-r) r =ᵐ[MeasureTheory.volume] _)
  rwa [Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by linarith) hr)] at h2

/-- When $0 \le r \le 1/2$, the torus ball $B(x_0, r)$ has Lebesgue measure $2r$. -/
theorem volume_real_torusBall_of_le_half (x₀ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    MeasureTheory.volume.real (torusBall x₀ r) = 2 * r := by
  let A : Set ℝ := {t : ℝ | Real.distInt (t - x₀) ≤ r}
  let B : Set ℝ := {u : ℝ | Real.distInt u ≤ r}
  change MeasureTheory.volume.real (Set.Icc (0 : ℝ) 1 ∩ A) = 2 * r
  rw [volume_real_Icc_zero_one_inter_shift A B
    ((Real.continuous_distInt.comp (continuous_id.sub continuous_const)).measurable
      measurableSet_Iic)
    (Real.continuous_distInt.measurable measurableSet_Iic) x₀
    (fun u ↦ by simp [A, B]) (fun u ↦ by simp [B, Real.distInt_add_one]),
    MeasureTheory.measureReal_congr (Ioc_half_inter_distInt_ae_eq hr),
    Real.volume_real_Icc_of_le (by linarith)]; ring

/-- When $1/2 \le r$, the torus ball $B(x_0, r)$ equals $[0, 1]$ and has Lebesgue measure $1$. -/
theorem volume_real_torusBall_of_half_le (x₀ : ℝ) {r : ℝ} (hr : 1 / 2 ≤ r) :
    MeasureTheory.volume.real (torusBall x₀ r) = 1 := by
  have heq : torusBall x₀ r = Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [mem_torusBall, and_iff_left_iff_imp]
    exact fun _ ↦ (Real.distInt_le_half _).trans hr
  rw [heq, Real.volume_real_Icc_of_le zero_le_one]; norm_num

private lemma distInt_sub_le_iff_abs_sub_le_of_mem_Ioo {u δ r : ℝ} (hr2 : 2 * r ≤ 1 / 2)
    (hu : u ∈ Set.Ioo (-r) r) (hδ : δ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    Real.distInt (u - δ) ≤ r ↔ |u - δ| ≤ r := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Real.distInt_le_abs _).trans h⟩
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (u - δ); rw [hk] at h
  have hk0 : k = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hklt | hkgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
      linarith [(abs_le.mp h).2, hu.1, hδ.2]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkgt
      linarith [(abs_le.mp h).1, hu.2, hδ.1]
  simpa [hk0] using h

/-- Intersection measure formula: when $2r \le 1/2$ (i.e., $r \le 1/4$),
$\lambda(B(x, r) \cap B(y, r)) = \max(2r - \|x - y\|, 0)$. -/
theorem volume_real_torusBall_inter_torusBall (x y : ℝ) {r : ℝ} (hr2 : 2 * r ≤ 1 / 2) :
    MeasureTheory.volume.real (torusBall x r ∩ torusBall y r) =
      max (2 * r - Real.distInt (x - y)) 0 := by
  let δ := signedDistModOne (y - x)
  have hδ_mem : δ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    Set.Ioc_subset_Icc_self (signedDistModOne_mem_Ioc _)
  let A : Set ℝ := {t : ℝ | Real.distInt (t - x) ≤ r ∧ Real.distInt (t - y) ≤ r}
  let B : Set ℝ := {u : ℝ | Real.distInt u ≤ r ∧ Real.distInt (u - δ) ≤ r}
  let C : Set ℝ := {u : ℝ | Real.distInt (u - δ) ≤ r}
  obtain ⟨m, hm⟩ := exists_int_sub_signedDistModOne (y - x)
  have hinter : torusBall x r ∩ torusBall y r = Set.Icc (0 : ℝ) 1 ∩ A := by
    ext t; simp only [Set.mem_inter_iff, mem_torusBall, Set.mem_ofPred_eq, A]; tauto
  have hAm : MeasurableSet A :=
    ((Real.continuous_distInt.comp (continuous_id.sub continuous_const)).measurable
      measurableSet_Iic).inter
      ((Real.continuous_distInt.comp (continuous_id.sub continuous_const)).measurable
        measurableSet_Iic)
  have hBm : MeasurableSet B := (Real.continuous_distInt.measurable measurableSet_Iic).inter
    ((Real.continuous_distInt.comp (continuous_id.sub continuous_const)).measurable
      measurableSet_Iic)
  rw [hinter, volume_real_Icc_zero_one_inter_shift A B hAm hBm x
    (fun u ↦ by simp only [Set.mem_ofPred_eq, A, B, add_sub_cancel_right]
                rw [show u + x - y = u - δ - (m : ℝ) by linarith, Real.distInt_sub_intCast])
    (fun u ↦ by simp only [Set.mem_ofPred_eq, B, show u + 1 - δ = u - δ + 1 by ring,
      Real.distInt_add_one])]
  have hfst : (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∩ {u : ℝ | Real.distInt u ≤ r} : Set ℝ) =ᵐ[
      MeasureTheory.volume] Set.Ioo (-r) r :=
    (Ioc_half_inter_distInt_ae_eq (by linarith)).trans MeasureTheory.Ioo_ae_eq_Icc.symm
  have hsub1 : (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∩ B : Set ℝ) =ᵐ[MeasureTheory.volume]
      (Set.Ioo (-r) r ∩ C : Set ℝ) := by
    simpa only [B, C, Set.ofPred_and, ← Set.inter_assoc] using
      hfst.inter (.rfl : C =ᵐ[MeasureTheory.volume] C)
  have hsub2 : Set.Ioo (-r) r ∩ C = Set.Ioo (-r) r ∩ Set.Icc (δ - r) (δ + r) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, C]
    exact and_congr_right fun hu ↦ by
      rw [distInt_sub_le_iff_abs_sub_le_of_mem_Ioo hr2 hu hδ_mem, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hsub3 : (Set.Ioo (-r) r ∩ Set.Icc (δ - r) (δ + r) : Set ℝ) =ᵐ[MeasureTheory.volume]
      Set.Icc (max (-r) (δ - r)) (min r (δ + r)) := by
    rw [← Set.Icc_inter_Icc]
    exact MeasureTheory.Ioo_ae_eq_Icc.inter (.rfl : Set.Icc (δ - r) (δ + r) =ᵐ[_] _)
  have hae : (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∩ B : Set ℝ) =ᵐ[MeasureTheory.volume]
      Set.Icc (max (-r) (δ - r)) (min r (δ + r)) := hsub1.trans (hsub2.symm ▸ hsub3)
  rw [MeasureTheory.measureReal_congr hae, Real.volume_real_Icc,
    show Real.distInt (x - y) = |δ| by rw [abs_signedDistModOne, Real.distInt_sub_comm]]
  rcases le_total δ 0 with hδ0 | hδ0
  · rw [abs_of_nonpos hδ0, min_eq_right (show δ + r ≤ r by linarith),
      max_eq_left (show δ - r ≤ -r by linarith)]; ring_nf
  · rw [abs_of_nonneg hδ0, min_eq_left (show r ≤ δ + r by linarith),
      max_eq_right (show -r ≤ δ - r by linarith)]; ring_nf

/-- Covering of $B(t, R)$ by shifted balls $B(t + 2\ell r, r)$ for $|\ell| \le M$, whenever
$r > 0$ and $R \le (2M + 1) r$. -/
theorem torusBall_subset_iUnion_shift {t R r : ℝ} {M : ℕ}
    (hr : 0 < r) (hR : R ≤ (2 * (M : ℝ) + 1) * r) :
    torusBall t R ⊆ ⋃ ℓ ∈ Finset.Icc (-(M : ℤ)) M, torusBall (t + (ℓ : ℝ) * (2 * r)) r := by
  intro x hx; obtain ⟨hx01, hdist⟩ := mem_torusBall.mp hx
  set u : ℝ := x - t - round (x - t); set y : ℝ := u / (2 * r)
  have hu_abs : |u| ≤ R := by simpa only [u, Real.distInt_def] using hdist
  have hy_bound : |y| ≤ (M : ℝ) + 1 / 2 := by
    rw [abs_div, abs_of_pos (mul_pos two_pos hr)]
    exact (div_le_div_of_nonneg_right (hu_abs.trans hR) (by positivity)).trans_eq (by field_simp)
  have hfl_ge : -(M : ℤ) ≤ round y := by
    rw [round_eq]; exact Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hy_bound).1])
  have hfl_le : round y ≤ (M : ℤ) + 1 := by
    rw [round_eq]; exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr
      (by push_cast; linarith [(abs_le.mp hy_bound).2]))
  set ℓ : ℤ := min (M : ℤ) (round y)
  have hy_close : |y - ℓ| ≤ 1 / 2 := by
    rcases le_or_gt (round y) (M : ℤ) with hleM | hgtM
    · rw [show ℓ = round y from min_eq_right hleM]; exact abs_sub_round y
    · have hfl : ((round y : ℤ) : ℝ) ≤ y + 1 / 2 := by rw [round_eq]; exact Int.floor_le _
      rw [show round y = (M : ℤ) + 1 by omega] at hfl
      have hfl' : (M : ℝ) + 1 ≤ y + 1 / 2 := by
        simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hfl
      rw [show (ℓ : ℝ) = (M : ℝ) by rw [show ℓ = M from min_eq_left hgtM.le, Int.cast_natCast],
        abs_le]
      exact ⟨by linarith [(abs_le.mp hy_bound).1], by linarith [(abs_le.mp hy_bound).2]⟩
  have hu_close : |u - (ℓ : ℝ) * (2 * r)| ≤ r := calc
    |u - (ℓ : ℝ) * (2 * r)| = |(y - ℓ) * (2 * r)| := by congr 1; simp only [y]; field_simp
    _ = |y - ℓ| * (2 * r) := by rw [abs_mul, abs_of_pos (mul_pos two_pos hr)]
    _ ≤ (1 / 2) * (2 * r) := mul_le_mul_of_nonneg_right hy_close (by positivity)
    _ = r := by ring
  rw [Set.mem_iUnion₂]
  refine ⟨ℓ, Finset.mem_Icc.mpr ⟨le_min (by omega) hfl_ge, min_le_left _ _⟩,
    mem_torusBall.mpr ⟨hx01, ?_⟩⟩
  rw [show x - (t + (ℓ : ℝ) * (2 * r)) = (u - (ℓ : ℝ) * (2 * r)) + round (x - t) by
    simp only [u]; ring, Real.distInt_add_intCast]
  exact (Real.distInt_le_abs _).trans hu_close

/-! ### Pair correlations, Poissonian properties, and local count functions -/

/-- Pair correlation function $R_2(\beta; s, N)$ with parameter $\beta \in \mathbb{R}$,
equal to $0$ at $N = 0$. -/
noncomputable def pairCorr (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else (((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ β)).card : ℝ) /
    (N : ℝ) ^ (2 - β))

/-- Definitional equality for `Papers.arxiv_2112_11813.pairCorr`. -/
theorem pairCorr_def (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) :
    pairCorr x β s N = if N = 0 then 0 else (((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ β)).card : ℝ) /
      (N : ℝ) ^ (2 - β)) := rfl

@[simp, grind =] theorem pairCorr_zero (x : ℕ → ℝ) (β s : ℝ) : pairCorr x β s 0 = 0 := by
  simp [pairCorr_def]

/-- The pair correlation function is always nonnegative. -/
theorem pairCorr_nonneg (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) : 0 ≤ pairCorr x β s N := by
  rw [pairCorr_def]; split_ifs <;> positivity

/-- Monotonicity of $R_2(\beta; s, N)$ in the scale parameter $s$. -/
theorem pairCorr_mono_s (x : ℕ → ℝ) (β : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (N : ℕ) :
    pairCorr x β s₁ N ≤ pairCorr x β s₂ N := by
  rw [pairCorr_def, pairCorr_def]; split_ifs with hN
  · exact le_rfl
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
      (Real.rpow_pos_of_pos hNpos _).le
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.trans (div_le_div_of_nonneg_right hs
      (Real.rpow_pos_of_pos hNpos _).le)⟩

/-- For fixed $x$, $\beta$, and $N$, the map $s \mapsto R_2(\beta; s, N)$ is monotone. -/
theorem monotone_pairCorr (x : ℕ → ℝ) (β : ℝ) (N : ℕ) : Monotone (fun s ↦ pairCorr x β s N) :=
  fun _ _ hs ↦ pairCorr_mono_s x β hs N

/-- When $\beta = 0$, the pair correlation function satisfies $R_2(0; s, N) \le 1$. -/
theorem pairCorr_zero_le_one (x : ℕ → ℝ) (s : ℝ) (N : ℕ) : pairCorr x 0 s N ≤ 1 := by
  rw [pairCorr_def]; split_ifs with hN
  · exact zero_le_one
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [show (N : ℝ) ^ (2 - (0 : ℝ)) = (N : ℝ) * (N : ℝ) by rw [sub_zero, Real.rpow_two, sq],
      div_le_one (mul_pos hNpos hNpos)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_product])

/-- The pair correlation function depends only on the fractional parts $\{x_n\}$. -/
theorem pairCorr_congr_fract {x y : ℕ → ℝ} (hxy : ∀ n, Int.fract (x n) = Int.fract (y n))
    (β s : ℝ) (N : ℕ) : pairCorr x β s N = pairCorr y β s N := by
  rw [pairCorr_def, pairCorr_def]; split_ifs
  · rfl
  · rw [Finset.filter_congr fun p _ ↦ by
      rw [distInt_sub_eq_fract, hxy p.1, hxy p.2, ← distInt_sub_eq_fract]]

/-- Sum representation of `Papers.arxiv_2112_11813.pairCorr` for $N \ge 1$. -/
theorem pairCorr_eq_sum (x : ℕ → ℝ) (β s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    pairCorr x β s N = (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 ≠ p.2),
        if Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ β then (1 : ℝ) else 0) /
      (N : ℝ) ^ (2 - β) := by
  rw [pairCorr_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; congr 1
  rw [Finset.card_filter]; push_cast; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases h1 : p.1 ≠ p.2 <;> simp [h1]

/-- Weak Poissonian pair correlations with parameter $\beta$ ($\beta$-PPC). For $\beta = 0$, the
scale $s$ is restricted to $(0, 1/2]$; for $\beta \ne 0$, convergence holds for all $s > 0$. -/
def HasBetaPPC (x : ℕ → ℝ) (β : ℝ) : Prop :=
  if β = 0 then ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
    Filter.Tendsto (fun N ↦ pairCorr x 0 s N) Filter.atTop (nhds (2 * s))
  else ∀ s : ℝ, 0 < s → Filter.Tendsto (fun N ↦ pairCorr x β s N) Filter.atTop (nhds (2 * s))

/-- Definitional equality for `Papers.arxiv_2112_11813.HasBetaPPC`. -/
theorem hasBetaPPC_def (x : ℕ → ℝ) (β : ℝ) :
    HasBetaPPC x β = if β = 0 then ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
        Filter.Tendsto (fun N ↦ pairCorr x 0 s N) Filter.atTop (nhds (2 * s))
      else ∀ s : ℝ, 0 < s → Filter.Tendsto (fun N ↦ pairCorr x β s N) Filter.atTop (nhds (2 * s)) :=
  rfl

@[simp, grind =] theorem hasBetaPPC_zero_iff (x : ℕ → ℝ) :
    HasBetaPPC x 0 ↔ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      Filter.Tendsto (fun N ↦ pairCorr x 0 s N) Filter.atTop (nhds (2 * s)) := by
  simp [hasBetaPPC_def]

@[simp, grind =] theorem hasBetaPPC_of_ne_zero_iff (x : ℕ → ℝ) {β : ℝ} (hβ : β ≠ 0) :
    HasBetaPPC x β ↔
      ∀ s : ℝ, 0 < s → Filter.Tendsto (fun N ↦ pairCorr x β s N) Filter.atTop (nhds (2 * s)) := by
  simp [hasBetaPPC_def, hβ]

/-- Classical Poissonian pair correlations (PPC), defined as $\beta$-PPC at $\beta = 1$. -/
def HasPPC (x : ℕ → ℝ) : Prop := HasBetaPPC x 1

/-- Definitional equality for `Papers.arxiv_2112_11813.HasPPC`. -/
theorem hasPPC_def (x : ℕ → ℝ) : HasPPC x = HasBetaPPC x 1 := rfl

@[simp, grind =] theorem hasPPC_iff (x : ℕ → ℝ) :
    HasPPC x ↔
      ∀ s : ℝ, 0 < s → Filter.Tendsto (fun N ↦ pairCorr x 1 s N) Filter.atTop (nhds (2 * s)) := by
  rw [hasPPC_def, hasBetaPPC_of_ne_zero_iff x one_ne_zero]

/-- Local count function $F_\beta(t, s, N)$ counting normalized hits in $B(t, s / (2 N^\beta))$. -/
noncomputable def localCountFun (x : ℕ → ℝ) (β t s : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else ((((Finset.Icc 1 N).filter
      (fun n ↦ Real.distInt (x n - t) ≤ s / (2 * (N : ℝ) ^ β))).card : ℝ) / (N : ℝ) ^ (1 - β))

/-- Definitional equality for `Papers.arxiv_2112_11813.localCountFun`. -/
theorem localCountFun_def (x : ℕ → ℝ) (β t s : ℝ) (N : ℕ) :
    localCountFun x β t s N = if N = 0 then 0 else ((((Finset.Icc 1 N).filter
        (fun n ↦ Real.distInt (x n - t) ≤ s / (2 * (N : ℝ) ^ β))).card : ℝ) /
      (N : ℝ) ^ (1 - β)) := rfl

@[simp, grind =] theorem localCountFun_zero (x : ℕ → ℝ) (β t s : ℝ) :
    localCountFun x β t s 0 = 0 := by simp [localCountFun_def]

/-- The local count function $F_\beta(t, s, N)$ is always nonnegative. -/
theorem localCountFun_nonneg (x : ℕ → ℝ) (β t s : ℝ) (N : ℕ) :
    0 ≤ localCountFun x β t s N := by rw [localCountFun_def]; split_ifs <;> positivity

@[simp, grind =] theorem localCountFun_add_intCast (x : ℕ → ℝ) (β t s : ℝ) (N : ℕ) (m : ℤ) :
    localCountFun x β (t + m) s N = localCountFun x β t s N := by
  rw [localCountFun_def, localCountFun_def]; split_ifs
  · rfl
  · rw [Finset.filter_congr fun n _ ↦ by
      rw [show x n - (t + m) = (x n - t) - m by ring, Real.distInt_sub_intCast]]

/-- The local count function $t \mapsto F_\beta(t, s, N)$ is $1$-periodic. -/
theorem localCountFun_periodic (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) :
    Function.Periodic (fun t ↦ localCountFun x β t s N) 1 := fun t ↦ by
  simpa only [Int.cast_one] using localCountFun_add_intCast x β t s N 1

/-- The local count function depends only on the fractional parts $\{x_n\}$. -/
theorem localCountFun_congr_fract {x y : ℕ → ℝ} (hxy : ∀ n, Int.fract (x n) = Int.fract (y n))
    (β t s : ℝ) (N : ℕ) : localCountFun x β t s N = localCountFun y β t s N := by
  rw [localCountFun_def, localCountFun_def]; split_ifs
  · rfl
  · rw [Finset.filter_congr fun n _ ↦ by rw [distInt_sub_eq_fract, hxy n, ← distInt_sub_eq_fract]]

/-- Sum representation of $F_\beta(t, s, N)$ for $N \ge 1$. -/
theorem localCountFun_eq_sum (x : ℕ → ℝ) (β t s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    localCountFun x β t s N = (∑ n ∈ Finset.Icc 1 N,
        if Real.distInt (x n - t) ≤ s / (2 * (N : ℝ) ^ β) then (1 : ℝ) else 0) /
      (N : ℝ) ^ (1 - β) := by
  rw [localCountFun_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Finset.card_filter]
  push_cast; rfl

/-- Measurability of $t \mapsto F_\beta(t, s, N)$. -/
theorem measurable_localCountFun (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) :
    Measurable (fun t ↦ localCountFun x β t s N) := by
  by_cases hN : N = 0
  · subst hN; simp only [localCountFun_zero]; exact measurable_const
  · rw [show (fun t ↦ localCountFun x β t s N) = fun t ↦ (∑ n ∈ Finset.Icc 1 N,
          if Real.distInt (x n - t) ≤ s / (2 * (N : ℝ) ^ β) then (1 : ℝ) else 0) /
          (N : ℝ) ^ (1 - β) from funext fun t ↦ localCountFun_eq_sum x β t s (by omega)]
    exact Measurable.div_const (Finset.measurable_sum _ fun n _ ↦ Measurable.ite
      ((Real.continuous_distInt.comp (continuous_const.sub continuous_id)).measurable
        measurableSet_Iic) measurable_const measurable_const) _

private lemma localCountFun_le_pow (x : ℕ → ℝ) (β t s : ℝ) (N : ℕ) :
    localCountFun x β t s N ≤ (N : ℝ) / (N : ℝ) ^ (1 - β) := by
  rw [localCountFun_def]; split_ifs with hN
  · subst hN; simp
  · refine div_le_div_of_nonneg_right ?_
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) _).le
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)

/-- Interval integrability of $t \mapsto F_\beta(t, s, N)$ on every interval $[a, b]$. -/
theorem intervalIntegrable_localCountFun (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ localCountFun x β t s N) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  exact MeasureTheory.Measure.integrableOn_of_bounded (M := (N : ℝ) / (N : ℝ) ^ (1 - β))
    (by simp) (measurable_localCountFun x β s N).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (localCountFun_nonneg x β t s N)]
      exact localCountFun_le_pow x β t s N)

/-- Interval integrability of $t \mapsto F_\beta(t, s, N)^2$ on every interval $[a, b]$. -/
theorem intervalIntegrable_localCountFun_sq (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ (localCountFun x β t s N) ^ 2) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  exact MeasureTheory.Measure.integrableOn_of_bounded (M := ((N : ℝ) / (N : ℝ) ^ (1 - β)) ^ 2)
    (by simp) ((measurable_localCountFun x β s N).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (localCountFun_nonneg x β t s N) (localCountFun_le_pow x β t s N) 2)

/-- Second moment integral $I_\beta(s, N) = \int_0^1 F_\beta(t, s, N)^2\,dt$. -/
noncomputable def localCountSqIntegral (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (localCountFun x β t s N) ^ 2

/-- Definitional equality for `Papers.arxiv_2112_11813.localCountSqIntegral`. -/
theorem localCountSqIntegral_def (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) :
    localCountSqIntegral x β s N = ∫ t in (0 : ℝ)..1, (localCountFun x β t s N) ^ 2 := rfl

/-- The second moment integral $I_\beta(s, N)$ is nonnegative. -/
theorem localCountSqIntegral_nonneg (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) :
    0 ≤ localCountSqIntegral x β s N := by
  rw [localCountSqIntegral_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- Shift invariance $\int_0^1 F_\beta(t + \delta, s, N)^2\,dt = I_\beta(s, N)$ by
$1$-periodicity. -/
theorem integral_localCountFun_shift_sq_eq (x : ℕ → ℝ) (β s δ : ℝ) (N : ℕ) :
    (∫ t in (0 : ℝ)..1, (localCountFun x β (t + δ) s N) ^ 2) = localCountSqIntegral x β s N := by
  have hper : Function.Periodic (fun t ↦ (localCountFun x β t s N) ^ 2) 1 :=
    fun t ↦ by simp [localCountFun_periodic x β s N t]
  rw [intervalIntegral.integral_comp_add_right (fun t ↦ (localCountFun x β t s N) ^ 2) δ,
    zero_add, add_comm 1 δ, hper.intervalIntegral_add_eq δ 0, zero_add, localCountSqIntegral_def]

/-! ### Higher-order correlation definitions -/

/-- Closed coordinate rectangle $\prod_{j=1}^m [a_j, b_j] \subseteq \mathbb{R}^m$. -/
def closedRect {m : ℕ} (a b : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun j ↦ Set.Icc (a j) (b j)

/-- Definitional equality for `Papers.arxiv_2112_11813.closedRect`. -/
theorem closedRect_def {m : ℕ} (a b : Fin m → ℝ) :
    closedRect a b = Set.univ.pi fun j ↦ Set.Icc (a j) (b j) := rfl

@[simp, grind =] theorem mem_closedRect {m : ℕ} {a b y : Fin m → ℝ} :
    y ∈ closedRect a b ↔ ∀ j : Fin m, a j ≤ y j ∧ y j ≤ b j := by
  simp only [closedRect_def, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]

/-- Lebesgue measure of a closed coordinate rectangle $\prod_{j=1}^m [a_j, b_j]$ when
$a_j \le b_j$ for all $j$. -/
theorem volume_real_closedRect {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j ≤ b j) :
    MeasureTheory.volume.real (closedRect a b) = ∏ j : Fin m, (b j - a j) := by
  rw [closedRect_def, Set.pi_univ_Icc, MeasureTheory.measureReal_def, Real.volume_Icc_pi_toReal hab]

/-- Higher-order $(k, \beta)$-correlation function $R_k(\beta; \mathcal{R}, N)$ for
$\mathcal{R} = \prod_{j} [a_j, b_j] \subseteq \mathbb{R}^{k-1}$, counting distinct $k$-tuples in
$\{1, \dots, N\}^k$. -/
noncomputable def higherCorr (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (a b : Fin (k - 1) → ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else if hk : k = 0 then 0 else
    ((((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter fun idx ↦
      Function.Injective idx ∧ ∀ j : Fin (k - 1),
        a j ≤ (N : ℝ) ^ β * signedDistModOne
          (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ∧
        (N : ℝ) ^ β * signedDistModOne
          (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ≤ b j).card : ℝ) /
    (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β))

/-- Definitional equality for `Papers.arxiv_2112_11813.higherCorr`. -/
theorem higherCorr_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (a b : Fin (k - 1) → ℝ) (N : ℕ) :
    higherCorr x k β a b N = if N = 0 then 0 else if hk : k = 0 then 0 else
      ((((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter fun idx ↦
        Function.Injective idx ∧ ∀ j : Fin (k - 1),
          a j ≤ (N : ℝ) ^ β * signedDistModOne
            (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ∧
          (N : ℝ) ^ β * signedDistModOne
            (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ≤ b j).card : ℝ) /
      (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β)) := rfl

@[simp, grind =] theorem higherCorr_zero (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (a b : Fin (k - 1) → ℝ) :
    higherCorr x k β a b 0 = 0 := by simp [higherCorr_def]

/-- The higher-order correlation function $R_k(\beta; \mathcal{R}, N)$ is always nonnegative. -/
theorem higherCorr_nonneg (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (a b : Fin (k - 1) → ℝ) (N : ℕ) :
    0 ≤ higherCorr x k β a b N := by rw [higherCorr_def]; split_ifs <;> positivity

/-- Higher-order correlation function $R_k^*(\beta; \mathcal{R}, N)$ allowing repeated indices. -/
noncomputable def higherCorrStar (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (a b : Fin (k - 1) → ℝ)
    (N : ℕ) : ℝ :=
  if N = 0 then 0 else if hk : k = 0 then 0 else
    ((((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter fun idx ↦
      ∀ j : Fin (k - 1),
        a j ≤ (N : ℝ) ^ β * signedDistModOne
          (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ∧
        (N : ℝ) ^ β * signedDistModOne
          (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ≤ b j).card : ℝ) /
    (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β))

/-- Definitional equality for `Papers.arxiv_2112_11813.higherCorrStar`. -/
theorem higherCorrStar_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (a b : Fin (k - 1) → ℝ) (N : ℕ) :
    higherCorrStar x k β a b N = if N = 0 then 0 else if hk : k = 0 then 0 else
      ((((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter fun idx ↦
        ∀ j : Fin (k - 1),
          a j ≤ (N : ℝ) ^ β * signedDistModOne
            (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ∧
          (N : ℝ) ^ β * signedDistModOne
            (x (idx ⟨0, Nat.pos_of_ne_zero hk⟩) - x (idx ⟨j.val + 1, by omega⟩)) ≤ b j).card : ℝ) /
      (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β)) := rfl

@[simp, grind =] theorem higherCorrStar_zero (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (a b : Fin (k - 1) → ℝ) : higherCorrStar x k β a b 0 = 0 := by simp [higherCorrStar_def]

/-- The unrestricted correlation function $R_k^*(\beta; \mathcal{R}, N)$ is always nonnegative. -/
theorem higherCorrStar_nonneg (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (a b : Fin (k - 1) → ℝ) (N : ℕ) :
    0 ≤ higherCorrStar x k β a b N := by rw [higherCorrStar_def]; split_ifs <;> positivity

/-- Monotonicity $R_k(\beta; \mathcal{R}, N) \le R_k^*(\beta; \mathcal{R}, N)$. -/
theorem higherCorr_le_higherCorrStar (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (a b : Fin (k - 1) → ℝ)
    (N : ℕ) : higherCorr x k β a b N ≤ higherCorrStar x k β a b N := by
  rw [higherCorr_def, higherCorrStar_def]; split_ifs with hN hk
  · exact le_rfl
  · exact le_rfl
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun idx hidx ↦ ?_))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) _).le
    rw [Finset.mem_filter] at hidx ⊢; exact ⟨hidx.1, hidx.2.2⟩

/-- Coordinate count
$y_i(a, b, N, \beta) = \#\{1 \le j \le N : a \le N^\beta (\!(x_i - x_j)\!) \le b\}$. -/
noncomputable def coordCount (x : ℕ → ℝ) (β a b : ℝ) (N i : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun j ↦
    a ≤ (N : ℝ) ^ β * signedDistModOne (x i - x j) ∧
    (N : ℝ) ^ β * signedDistModOne (x i - x j) ≤ b).card

/-- Definitional equality for `Papers.arxiv_2112_11813.coordCount`. -/
theorem coordCount_def (x : ℕ → ℝ) (β a b : ℝ) (N i : ℕ) :
    coordCount x β a b N i = ((Finset.Icc 1 N).filter fun j ↦
      a ≤ (N : ℝ) ^ β * signedDistModOne (x i - x j) ∧
      (N : ℝ) ^ β * signedDistModOne (x i - x j) ≤ b).card := rfl

/-- Poissonian $(k, \beta)$-correlations of higher order $k$. For $\beta = 0$, test rectangles are
restricted to $[-1/2, 1/2]^{k-1}$; for $\beta \ne 0$, all closed rectangles in $\mathbb{R}^{k-1}$
are tested. -/
def HasHigherBetaPPC (x : ℕ → ℝ) (k : ℕ) (β : ℝ) : Prop :=
  if β = 0 then ∀ a b : Fin (k - 1) → ℝ,
    (∀ j, -(1 / 2 : ℝ) ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1 / 2) →
    Filter.Tendsto (fun N ↦ higherCorr x k 0 a b N) Filter.atTop (nhds (∏ j, (b j - a j)))
  else ∀ a b : Fin (k - 1) → ℝ, (∀ j, a j ≤ b j) →
    Filter.Tendsto (fun N ↦ higherCorr x k β a b N) Filter.atTop (nhds (∏ j, (b j - a j)))

/-- Definitional equality for `Papers.arxiv_2112_11813.HasHigherBetaPPC`. -/
theorem hasHigherBetaPPC_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) :
    HasHigherBetaPPC x k β = if β = 0 then ∀ a b : Fin (k - 1) → ℝ,
        (∀ j, -(1 / 2 : ℝ) ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1 / 2) →
        Filter.Tendsto (fun N ↦ higherCorr x k 0 a b N) Filter.atTop (nhds (∏ j, (b j - a j)))
      else ∀ a b : Fin (k - 1) → ℝ, (∀ j, a j ≤ b j) →
        Filter.Tendsto (fun N ↦ higherCorr x k β a b N) Filter.atTop (nhds (∏ j, (b j - a j))) :=
  rfl

@[simp, grind =] theorem hasHigherBetaPPC_zero_iff (x : ℕ → ℝ) (k : ℕ) :
    HasHigherBetaPPC x k 0 ↔ ∀ a b : Fin (k - 1) → ℝ,
      (∀ j, -(1 / 2 : ℝ) ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1 / 2) →
      Filter.Tendsto (fun N ↦ higherCorr x k 0 a b N) Filter.atTop (nhds (∏ j, (b j - a j))) := by
  simp [hasHigherBetaPPC_def]

@[simp, grind =] theorem hasHigherBetaPPC_of_ne_zero_iff (x : ℕ → ℝ) (k : ℕ) {β : ℝ}
    (hβ : β ≠ 0) : HasHigherBetaPPC x k β ↔ ∀ a b : Fin (k - 1) → ℝ, (∀ j, a j ≤ b j) →
      Filter.Tendsto (fun N ↦ higherCorr x k β a b N) Filter.atTop (nhds (∏ j, (b j - a j))) := by
  simp [hasHigherBetaPPC_def, hβ]

/-- Factorization
$R_k^*(\beta; \mathcal{R}, N) = N^{-(k - (k-1)\beta)} \sum_{i=1}^N \prod_j y_i(a_j, b_j)$
for $k \ge 2$ and $N \ge 1$. -/
theorem higherCorrStar_eq_sum_prod (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (β : ℝ)
    (a b : Fin (k - 1) → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    higherCorrStar x k β a b N =
      (∑ i ∈ Finset.Icc 1 N, ∏ j : Fin (k - 1), (coordCount x β (a j) (b j) N i : ℝ)) /
        (N : ℝ) ^ ((k : ℝ) - ((k : ℝ) - 1) * β) := by
  have hN0 : N ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  rw [higherCorrStar_def]; simp only [hN0, hk0, ↓reduceIte, ↓reduceDIte]; congr 1
  let e : (Fin k → ℕ) ≃ ℕ × (Fin (k - 1) → ℕ) :=
    { toFun := fun idx ↦ (idx ⟨0, by omega⟩, fun j ↦ idx ⟨j.val + 1, by omega⟩)
      invFun := fun p i ↦ if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      left_inv := fun idx ↦ by
        ext i; dsimp only; split_ifs with hi
        · exact congrArg idx (Fin.ext hi.symm)
        · exact congrArg idx (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨i, f⟩ ↦ by ext <;> simp }
  let S (i : ℕ) (j : Fin (k - 1)) : Finset ℕ := (Finset.Icc 1 N).filter fun r ↦
    a j ≤ (N : ℝ) ^ β * signedDistModOne (x i - x r) ∧
    (N : ℝ) ^ β * signedDistModOne (x i - x r) ≤ b j
  let T : Finset (Σ _ : ℕ, (Fin (k - 1) → ℕ)) :=
    (Finset.Icc 1 N).sigma fun i ↦ Fintype.piFinset fun j ↦ S i j
  have hbij :
      ((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter fun idx ↦ ∀ j : Fin (k - 1),
          a j ≤ (N : ℝ) ^ β * signedDistModOne
            (x (idx ⟨0, Nat.pos_of_ne_zero hk0⟩) - x (idx ⟨j.val + 1, by omega⟩)) ∧
          (N : ℝ) ^ β * signedDistModOne
            (x (idx ⟨0, Nat.pos_of_ne_zero hk0⟩) - x (idx ⟨j.val + 1, by omega⟩)) ≤ b j).card =
        T.card := by
    refine Finset.card_bij (fun idx _ ↦
        (⟨idx ⟨0, by omega⟩, fun j ↦ idx ⟨j.val + 1, by omega⟩⟩ : Σ _ : ℕ, (Fin (k - 1) → ℕ)))
      (fun idx hidx ↦ by
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hidx
        exact Finset.mem_sigma.mpr ⟨hidx.1 ⟨0, by omega⟩,
          Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr ⟨hidx.1 _, hidx.2 j⟩⟩)
      (fun _ _ _ _ heq ↦
        e.injective (congrArg (fun q : Σ _ : ℕ, (Fin (k - 1) → ℕ) ↦ (q.1, q.2)) heq))
      (fun p hp ↦ by
        rw [Finset.mem_sigma, Fintype.mem_piFinset] at hp
        refine ⟨e.symm (p.1, p.2), Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, fun j ↦ ?_⟩, by ext <;> simp [e]⟩
        · change (if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩) ∈ Finset.Icc 1 N
          split_ifs
          · exact hp.1
          · exact (Finset.mem_filter.mp (hp.2 _)).1
        · simpa [e] using (Finset.mem_filter.mp (hp.2 j)).2)
  rw [hbij, Finset.card_sigma]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.card_piFinset]; simp [coordCount_def, S]

/-- Bridge between second-order symmetric correlation $R_2(\beta; [-s, s], N)$ and the pair
correlation function $R_2(\beta; s, N)$. -/
theorem higherCorr_two_symm_eq_pairCorr (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) :
    higherCorr x 2 β (fun _ ↦ -s) (fun _ ↦ s) N = pairCorr x β s N := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [higherCorr_def, pairCorr_def]
    simp only [hN, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
    rw [show (N : ℝ) ^ (((2 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) - 1) * β) = (N : ℝ) ^ (2 - β) by
      push_cast; congr 1; ring]
    congr 2
    let e : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
      { toFun := fun idx ↦ (idx 0, idx 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun idx ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hscale (y : ℝ) : (-(s / (N : ℝ) ^ β) ≤ y ∧ y ≤ s / (N : ℝ) ^ β) ↔
        (-s ≤ (N : ℝ) ^ β * y ∧ (N : ℝ) ^ β * y ≤ s) := by
      refine and_congr ?_ ?_
      · rw [← mul_le_mul_iff_of_pos_left hNb, mul_neg, mul_div_cancel₀ _ hNb.ne']
      · rw [← mul_le_mul_iff_of_pos_left hNb, mul_div_cancel₀ _ hNb.ne']
    refine Finset.card_bij (fun idx _ ↦ e idx) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro idx hidx; rw [Finset.mem_filter, Fintype.mem_piFinset] at hidx
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hidx.1 0, hidx.1 1⟩, fun h01 ↦ absurd (hidx.2.1 h01) (by decide),
        (distInt_le_iff_signedDistModOne_mem_Icc _ _).mpr ((hscale _).mpr (hidx.2.2 0))⟩
    · intro p hp; rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, fun i j hij ↦ ?_, fun j ↦ ?_⟩, e.apply_symm_apply p⟩
      · fin_cases i <;> [exact hp.1.1; exact hp.1.2]
      · fin_cases i <;> fin_cases j <;> simp_all [e]
      · fin_cases j; simpa [e] using (hscale _).mp
          ((distInt_le_iff_signedDistModOne_mem_Icc (x p.1 - x p.2) (s / (N : ℝ) ^ β)).mp hp.2.2)

/-! ### Section 2 preliminary integral identities and lower bounds -/

private lemma integral_indicator_one_of_subset_Icc {A : Set ℝ} (hAm : MeasurableSet A)
    (hA : A ⊆ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, A.indicator (fun _ ↦ (1 : ℝ)) t) = MeasureTheory.volume.real A := by
  have hae : (Set.Ioc (0 : ℝ) 1 ∩ A : Set ℝ) =ᵐ[MeasureTheory.volume] A := by
    have h := (MeasureTheory.Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).inter
      (.rfl : A =ᵐ[MeasureTheory.volume] A)
    rwa [Set.inter_eq_right.mpr hA] at h
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator hAm,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_congr hae]

private lemma intervalIntegrable_indicator_one {A : Set ℝ} (hAm : MeasurableSet A) (a b : ℝ) :
    IntervalIntegrable (A.indicator (fun _ ↦ (1 : ℝ))) MeasureTheory.volume a b := by
  classical
  rw [intervalIntegrable_iff]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := 1) (by simp)
    (measurable_const.indicator hAm).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num

/-- Mean of the local count function: for $0 \le s$, $N \ge 1$, and $s \le N^\beta$,
$\int_0^1 F_\beta(t, s, N)\,dt = s$. -/
theorem integral_localCountFun_eq (x : ℕ → ℝ) (β : ℝ) {s : ℝ} (hs0 : 0 ≤ s) {N : ℕ}
    (hN : 1 ≤ N) (hsN : s ≤ (N : ℝ) ^ β) :
    (∫ t in (0 : ℝ)..1, localCountFun x β t s N) = s := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  let r : ℝ := s / (2 * (N : ℝ) ^ β)
  have hr0 : 0 ≤ r := div_nonneg hs0 (by positivity)
  have hr_half : r ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hfun : ∀ t ∈ Set.uIcc (0 : ℝ) 1, localCountFun x β t s N =
      (∑ n ∈ Finset.Icc 1 N, (torusBall (x n) r).indicator (fun _ ↦ (1 : ℝ)) t) /
        (N : ℝ) ^ (1 - β) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [localCountFun_eq_sum x β t s hN]; congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [Set.indicator_apply, mem_torusBall]; simp only [ht, true_and, Real.distInt_sub_comm, r]
  rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum
      (fun n _ ↦ intervalIntegrable_indicator_one (measurableSet_torusBall _ _) 0 1)]
  simp_rw [integral_indicator_one_of_subset_Icc (measurableSet_torusBall _ _) (fun _ h ↦ h.1),
    volume_real_torusBall_of_le_half _ hr0 hr_half, Finset.sum_const, Nat.card_Icc,
    show N + 1 - 1 = N by omega, nsmul_eq_mul]
  have hpow : (N : ℝ) ^ (1 - β) * (N : ℝ) ^ β = (N : ℝ) := by
    rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
  calc ((N : ℝ) * (2 * r)) / (N : ℝ) ^ (1 - β)
      = (N : ℝ) * s / ((N : ℝ) ^ (1 - β) * (N : ℝ) ^ β) := by simp only [r]; ring
    _ = (N : ℝ) * s / (N : ℝ) := by rw [hpow]
    _ = s := by field_simp [hNpos.ne']

/-- Cauchy–Schwarz lower bound for the $L^2$ integral $I_\beta(s, N)$: for any
$\beta \in \mathbb{R}$, $0 \le s$, $N \ge 1$, and $s \le N^\beta$, we have
$s^2 \le I_\beta(s, N)$. -/
theorem sq_le_localCountSqIntegral (x : ℕ → ℝ) (β : ℝ) {s : ℝ} (hs0 : 0 ≤ s) {N : ℕ}
    (hN : 1 ≤ N) (hsN : s ≤ (N : ℝ) ^ β) : s ^ 2 ≤ localCountSqIntegral x β s N := by
  have hmean := integral_localCountFun_eq x β hs0 hN hsN
  have hf1 := intervalIntegrable_localCountFun x β s N 0 1
  have hf2 := intervalIntegrable_localCountFun_sq x β s N 0 1
  have hvar : 0 ≤ ∫ t in (0 : ℝ)..1, (localCountFun x β t s N - s) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : (fun t ↦ (localCountFun x β t s N - s) ^ 2) =
      fun t ↦ (localCountFun x β t s N) ^ 2 + (-(2 * s) * localCountFun x β t s N + s ^ 2) := by
    ext t; ring
  rw [hexp, intervalIntegral.integral_add hf2 ((hf1.const_mul _).add intervalIntegrable_const),
    intervalIntegral.integral_add (hf1.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hmean, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, one_mul] at hvar
  rw [localCountSqIntegral_def]; linarith

/-- Sharpness witness for the scale bound $s \le N^\beta$ in `sq_le_localCountSqIntegral`:
when $s > N^\beta$ (with $N \ge 1$), the constant sequence $x_n = 0$ satisfies
$I_\beta(s, N) = N^{2\beta} < s^2$. -/
theorem localCountSqIntegral_const_lt_sq (β : ℝ) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : (N : ℝ) ^ β < s) : localCountSqIntegral (fun _ ↦ 0) β s N < s ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  have hfun : ∀ t : ℝ, localCountFun (fun _ ↦ 0) β t s N = (N : ℝ) ^ β := fun t ↦ by
    rw [localCountFun_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hfilt : ((Finset.Icc 1 N).filter
        (fun _ ↦ Real.distInt (0 - t) ≤ s / (2 * (N : ℝ) ^ β))) = Finset.Icc 1 N :=
      Finset.filter_eq_self.mpr fun _ _ ↦ (Real.distInt_le_half _).trans
        (le_of_lt (by rw [div_lt_div_iff₀ two_pos (by positivity)]; linarith))
    rw [hfilt, Nat.card_Icc, show N + 1 - 1 = N by omega]
    conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hNpos, sub_sub_cancel]
  rw [localCountSqIntegral_def]
  simp_rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  exact pow_lt_pow_left₀ hs hNb.le two_ne_zero

/-- Exact sum formula for $\int_0^s R_2(\beta; \sigma, N)\,d\sigma$ when $s \ge 0$ and $N \ge 1$. -/
theorem intervalIntegral_pairCorr_eq_sum (x : ℕ → ℝ) (β : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫ σ in (0 : ℝ)..s, pairCorr x β σ N) =
      (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 ≠ p.2),
        max (s - Real.distInt (x p.1 - x p.2) * (N : ℝ) ^ β) 0) / (N : ℝ) ^ (2 - β) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  let S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 ≠ p.2)
  have hfun : ∀ σ : ℝ, pairCorr x β σ N =
      (∑ p ∈ S, if Real.distInt (x p.1 - x p.2) * (N : ℝ) ^ β ≤ σ then (1 : ℝ) else 0) /
        (N : ℝ) ^ (2 - β) := fun σ ↦ by
    rw [pairCorr_eq_sum x β σ hN]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [le_div_iff₀ hNb]
  simp_rw [hfun]; rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    set c : ℝ := Real.distInt (x p.1 - x p.2) * (N : ℝ) ^ β
    have hc : 0 ≤ c := mul_nonneg (Real.distInt_nonneg _) hNb.le
    have hae : (fun σ : ℝ ↦ if c ≤ σ then (1 : ℝ) else 0) =ᵐ[MeasureTheory.volume]
        (Set.Ioi c).indicator (fun _ ↦ (1 : ℝ)) := by
      change ∀ᵐ σ ∂MeasureTheory.volume, _
      rw [MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (fun σ hσ ↦ ?_) (MeasureTheory.measure_singleton c)
      by_contra hne; apply hσ
      rcases lt_or_gt_of_ne hne with h | h <;> simp [h.le, h.not_ge, h]
    rw [intervalIntegral.integral_of_le hs,
      MeasureTheory.setIntegral_congr_ae measurableSet_Ioc (hae.mono fun _ h _ ↦ h),
      MeasureTheory.setIntegral_indicator measurableSet_Ioi, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one]
    have hinter : Set.Ioc 0 s ∩ Set.Ioi c = Set.Ioc (max 0 c) s := by
      ext σ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff]; tauto
    rw [hinter, max_eq_right hc, Real.volume_real_Ioc]
  · intro p _; rw [intervalIntegrable_iff]
    exact MeasureTheory.Measure.integrableOn_of_bounded (M := 1) (by simp)
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)

private lemma indicator_inter_one_eq_mul (A B : Set ℝ) (t : ℝ) :
    (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) t =
      A.indicator (fun _ ↦ (1 : ℝ)) t * B.indicator (fun _ ↦ (1 : ℝ)) t := by
  classical
  by_cases ha : t ∈ A <;> by_cases hb : t ∈ B <;> simp [ha, hb]

/-- Exact identity relating $I_\beta(s, N)$ and $\int_0^s R_2(\beta; \sigma, N)\,d\sigma$ when
$0 \le s$, $N \ge 1$, and $s / N^\beta \le 1 / 2$. -/
theorem localCountSqIntegral_eq_integral_pairCorr_add (x : ℕ → ℝ) (β : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {N : ℕ} (hN : 1 ≤ N) (hsN : s / (N : ℝ) ^ β ≤ 1 / 2) :
    localCountSqIntegral x β s N =
      (∫ σ in (0 : ℝ)..s, pairCorr x β σ N) + s / (N : ℝ) ^ (1 - β) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  let r : ℝ := s / (2 * (N : ℝ) ^ β)
  have hr0 : 0 ≤ r := div_nonneg hs (by positivity)
  have hr2 : 2 * r ≤ 1 / 2 := by rw [show 2 * r = s / (N : ℝ) ^ β by simp only [r]; ring]; exact hsN
  have hfun : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (localCountFun x β t s N) ^ 2 =
      (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        (torusBall (x p.1) r ∩ torusBall (x p.2) r).indicator (fun _ ↦ (1 : ℝ)) t) /
        (N : ℝ) ^ (2 - 2 * β) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpow : ((N : ℝ) ^ (1 - β)) ^ 2 = (N : ℝ) ^ (2 - 2 * β) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - β)) 2, ← Real.rpow_mul hNpos.le]; congr 1; push_cast
      ring
    rw [localCountFun_eq_sum x β t s hN, div_pow, hpow]; congr 1
    have hsum1 : (∑ n ∈ Finset.Icc 1 N, if Real.distInt (x n - t) ≤ r then (1 : ℝ) else 0) =
        ∑ n ∈ Finset.Icc 1 N, (torusBall (x n) r).indicator (fun _ ↦ (1 : ℝ)) t :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [Set.indicator_apply, mem_torusBall]; simp only [ht, true_and, Real.distInt_sub_comm]
    rw [hsum1, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ (indicator_inter_one_eq_mul _ _ t).symm
  rw [localCountSqIntegral_def, intervalIntegral.integral_congr hfun, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum fun p _ ↦ intervalIntegrable_indicator_one
      ((measurableSet_torusBall _ _).inter (measurableSet_torusBall _ _)) 0 1]
  simp_rw [integral_indicator_one_of_subset_Icc
    ((measurableSet_torusBall _ _).inter (measurableSet_torusBall _ _)) (fun _ h ↦ h.1.1)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
    (fun p ↦ p.1 = p.2), add_div]
  have hdiag :
      (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 = p.2),
          MeasureTheory.volume.real (torusBall (x p.1) r ∩ torusBall (x p.2) r)) /
        (N : ℝ) ^ (2 - 2 * β) = s / (N : ℝ) ^ (1 - β) := by
    have hcard : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 = p.2)).card =
        (Finset.Icc 1 N).card :=
      Finset.card_bij (fun p _ ↦ p.1)
        (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun _ hp₁ _ hp₂ h12 ↦ Prod.ext h12
          (by rw [← (Finset.mem_filter.mp hp₁).2, h12, (Finset.mem_filter.mp hp₂).2]))
        (fun i hi ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
    have hcongr : ∀ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 = p.2),
        MeasureTheory.volume.real (torusBall (x p.1) r ∩ torusBall (x p.2) r) = s / (N : ℝ) ^ β :=
      fun p hp ↦ by
        rw [(Finset.mem_filter.mp hp).2, Set.inter_self,
          volume_real_torusBall_of_le_half _ hr0 (by linarith)]
        simp only [r]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard, Nat.card_Icc,
      show N + 1 - 1 = N by omega]
    have hpow1 : (N : ℝ) ^ (2 - 2 * β) * (N : ℝ) ^ β = (N : ℝ) * (N : ℝ) ^ (1 - β) := by
      rw [← Real.rpow_add hNpos]
      conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; congr 1; ring
    calc ((N : ℝ) * (s / (N : ℝ) ^ β)) / (N : ℝ) ^ (2 - 2 * β)
        = (N : ℝ) * s / ((N : ℝ) ^ (2 - 2 * β) * (N : ℝ) ^ β) := by ring
      _ = (N : ℝ) * s / ((N : ℝ) * (N : ℝ) ^ (1 - β)) := by rw [hpow1]
      _ = s / (N : ℝ) ^ (1 - β) := by field_simp [hNpos.ne']
  have hoff :
      (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ ¬ p.1 = p.2),
          MeasureTheory.volume.real (torusBall (x p.1) r ∩ torusBall (x p.2) r)) /
        (N : ℝ) ^ (2 - 2 * β) = ∫ σ in (0 : ℝ)..s, pairCorr x β σ N := by
    rw [intervalIntegral_pairCorr_eq_sum x β hs hN]
    have hcongr :
        (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 ≠ p.2),
            MeasureTheory.volume.real (torusBall (x p.1) r ∩ torusBall (x p.2) r)) =
          (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 ≠ p.2),
            max (s - Real.distInt (x p.1 - x p.2) * (N : ℝ) ^ β) 0) / (N : ℝ) ^ β := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [volume_real_torusBall_inter_torusBall _ _ hr2,
        show 2 * r = s / (N : ℝ) ^ β by simp only [r]; ring]
      set d : ℝ := Real.distInt (x p.1 - x p.2)
      rcases le_total (s - d * (N : ℝ) ^ β) 0 with hle | hge
      · rw [max_eq_right (by rw [sub_nonpos, div_le_iff₀ hNb]; linarith : s / (N : ℝ) ^ β - d ≤ 0),
          max_eq_right hle, zero_div]
      · rw [max_eq_left (by rw [sub_nonneg, le_div_iff₀ hNb]; linarith : 0 ≤ s / (N : ℝ) ^ β - d),
          max_eq_left hge, sub_div, mul_div_cancel_right₀ _ hNb.ne']
    simp only [ne_eq] at hcongr ⊢; rw [hcongr, div_div, ← Real.rpow_add hNpos]; congr 2; ring
  rw [hdiag, hoff, add_comm]

private lemma two_mul_sum_range_natCast (M : ℕ) :
    2 * ∑ j ∈ Finset.range M, (j : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma two_mul_sum_range_add_one (M : ℕ) :
    2 * ∑ j ∈ Finset.range M, ((j : ℝ) + 1) = (M : ℝ) * ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma mul_pairCorr_le_integral {x : ℕ → ℝ} {β : ℝ} {N : ℕ} {a b : ℝ} (hab : a ≤ b) :
    (b - a) * pairCorr x β a N ≤ ∫ σ in a..b, pairCorr x β σ N := by
  rw [show (b - a) * pairCorr x β a N = ∫ _ in a..b, pairCorr x β a N by
    rw [intervalIntegral.integral_const, smul_eq_mul]]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((monotone_pairCorr x β N).intervalIntegrable) fun _ hσ ↦ pairCorr_mono_s x β hσ.1 N

private lemma integral_le_mul_pairCorr {x : ℕ → ℝ} {β : ℝ} {N : ℕ} {a b : ℝ} (hab : a ≤ b) :
    (∫ σ in a..b, pairCorr x β σ N) ≤ (b - a) * pairCorr x β b N := by
  rw [show (b - a) * pairCorr x β b N = ∫ _ in a..b, pairCorr x β b N by
    rw [intervalIntegral.integral_const, smul_eq_mul]]
  exact intervalIntegral.integral_mono_on hab ((monotone_pairCorr x β N).intervalIntegrable)
    intervalIntegrable_const fun _ hσ ↦ pairCorr_mono_s x β hσ.2 N

private lemma riemann_sum_lo_tendsto (x : ℕ → ℝ) (β : ℝ) {s : ℝ} (hs : 0 < s)
    (M : ℕ) (hM1 : 1 ≤ M) (hMpos : (0 : ℝ) < (M : ℝ))
    (h1 : ∀ σ : ℝ, 0 < σ → σ ≤ s →
      Filter.Tendsto (fun N ↦ pairCorr x β σ N) Filter.atTop (nhds (2 * σ))) :
    Filter.Tendsto
      (fun N ↦ (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico 1 M, pairCorr x β ((j : ℝ) * s / (M : ℝ)) N)
      Filter.atTop (nhds (s - s / (M : ℝ))) := by
  have hsum := tendsto_finsetSum (Finset.Ico 1 M) fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj.1
    refine h1 ((j : ℝ) * s / (M : ℝ)) (by positivity) ((div_le_iff₀ hMpos).mpr ?_)
    calc (j : ℝ) * s ≤ (M : ℝ) * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2.le) hs.le
      _ = s * (M : ℝ) := mul_comm _ _
  have hIco : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0 : ∑ j ∈ Finset.Ico 1 M, (j : ℝ) = ∑ j ∈ Finset.range M, (j : ℝ) := by
    rw [hIco, Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
  have hval : (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico 1 M, 2 * ((j : ℝ) * s / (M : ℝ)) =
      s - s / (M : ℝ) := calc
    _ = (s / (M : ℝ) ^ 2) * (2 * ∑ j ∈ Finset.Ico 1 M, (j : ℝ)) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (s / (M : ℝ) ^ 2) * ((M : ℝ) * ((M : ℝ) - 1)) := by rw [h0, two_mul_sum_range_natCast]
    _ = s - s / (M : ℝ) := by field_simp [hMpos.ne']
  simpa only [hval] using hsum.const_mul (1 / (M : ℝ))

private lemma riemann_sum_hi_tendsto (x : ℕ → ℝ) (β : ℝ) {s : ℝ} (hs : 0 < s)
    (M : ℕ) (hMpos : (0 : ℝ) < (M : ℝ))
    (h1 : ∀ σ : ℝ, 0 < σ → σ ≤ s →
      Filter.Tendsto (fun N ↦ pairCorr x β σ N) Filter.atTop (nhds (2 * σ))) :
    Filter.Tendsto (fun N ↦ (1 / (M : ℝ)) *
        ∑ j ∈ Finset.range M, pairCorr x β (((j + 1 : ℕ) : ℝ) * s / (M : ℝ)) N)
      Filter.atTop (nhds (s + s / (M : ℝ))) := by
  have hsum := tendsto_finsetSum (Finset.range M) fun j hj ↦ by
    rw [Finset.mem_range] at hj
    refine h1 (((j + 1 : ℕ) : ℝ) * s / (M : ℝ)) (by positivity) ((div_le_iff₀ hMpos).mpr ?_)
    calc ((j + 1 : ℕ) : ℝ) * s ≤ (M : ℝ) * s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs.le
      _ = s * (M : ℝ) := mul_comm _ _
  have hval : (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, 2 * (((j + 1 : ℕ) : ℝ) * s / (M : ℝ)) =
      s + s / (M : ℝ) := calc
    _ = (s / (M : ℝ) ^ 2) * (2 * ∑ j ∈ Finset.range M, ((j : ℝ) + 1)) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    _ = (s / (M : ℝ) ^ 2) * ((M : ℝ) * ((M : ℝ) + 1)) := by rw [two_mul_sum_range_add_one]
    _ = s + s / (M : ℝ) := by field_simp [hMpos.ne']
  simpa only [hval] using hsum.const_mul (1 / (M : ℝ))

private lemma tendsto_avg_integral_pairCorr_of_forall_le (x : ℕ → ℝ) (β : ℝ) {s : ℝ} (hs : 0 < s)
    (h1 : ∀ σ : ℝ, 0 < σ → σ ≤ s →
      Filter.Tendsto (fun N ↦ pairCorr x β σ N) Filter.atTop (nhds (2 * σ))) :
    Filter.Tendsto (fun N ↦ (1 / s) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N)
      Filter.atTop (nhds s) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * s / ε)
  let M : ℕ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_lt : s / (M : ℝ) < ε / 2 := by
    have hgt := hM₀.trans_le (by exact_mod_cast le_max_right 1 M₀ : (M₀ : ℝ) ≤ M)
    rw [div_lt_iff₀ hε] at hgt; rw [div_lt_div_iff₀ hMpos two_pos]; linarith
  let p : ℕ → ℝ := fun j ↦ (j : ℝ) * s / (M : ℝ)
  have hp_mono (j : ℕ) : p j ≤ p (j + 1) := by dsimp only [p]; gcongr; linarith
  have hp_diff (j : ℕ) : p (j + 1) - p j = s / (M : ℝ) := by simp only [p]; push_cast; ring
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (riemann_sum_lo_tendsto x β hs M hM1 hMpos h1)
    (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (riemann_sum_hi_tendsto x β hs M hMpos h1)
    (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1N := abs_lt.mp (by simpa only [Real.dist_eq] using hN₁ N (le_trans (le_max_left _ _) hN))
  have h2N := abs_lt.mp (by simpa only [Real.dist_eq] using hN₂ N (le_trans (le_max_right _ _) hN))
  have hint_split : (∑ j ∈ Finset.range M, ∫ σ in p j..p (j + 1), pairCorr x β σ N) =
      ∫ σ in (0 : ℝ)..s, pairCorr x β σ N := by
    rw [← show p 0 = 0 by simp [p], ← show p M = s by simp only [p]; field_simp [hMpos.ne']]
    exact intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
      (monotone_pairCorr x β N).intervalIntegrable
  have hIco : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0nn : 0 ≤ ∫ σ in p 0..p 1, pairCorr x β σ N :=
    intervalIntegral.integral_nonneg (hp_mono 0) fun _ _ ↦ pairCorr_nonneg _ _ _ _
  have hlo_sum : (s / (M : ℝ)) * ∑ j ∈ Finset.Ico 1 M, pairCorr x β (p j) N ≤
      ∫ σ in (0 : ℝ)..s, pairCorr x β σ N := by
    rw [← hint_split, hIco, Finset.sum_insert (by simp), Finset.mul_sum]
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.Ico 1 M) ↦
      (hp_diff j ▸ mul_pairCorr_le_integral (x := x) (β := β) (N := N) (hp_mono j))]
  have hhi_sum : (∫ σ in (0 : ℝ)..s, pairCorr x β σ N) ≤
      (s / (M : ℝ)) * ∑ j ∈ Finset.range M, pairCorr x β (p (j + 1)) N := by
    rw [← hint_split, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      (hp_diff j ▸ integral_le_mul_pairCorr (x := x) (β := β) (N := N) (hp_mono j))
  have hlo_bound : (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico 1 M, pairCorr x β (p j) N ≤
      (1 / s) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N := by
    rw [show (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico 1 M, pairCorr x β (p j) N =
      (1 / s) * ((s / (M : ℝ)) * ∑ j ∈ Finset.Ico 1 M, pairCorr x β (p j) N) by
      field_simp [hs.ne']]
    exact mul_le_mul_of_nonneg_left hlo_sum (by positivity)
  have hhi_bound : (1 / s) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N ≤
      (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, pairCorr x β (p (j + 1)) N := by
    rw [show (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, pairCorr x β (p (j + 1)) N =
      (1 / s) * ((s / (M : ℝ)) * ∑ j ∈ Finset.range M, pairCorr x β (p (j + 1)) N) by
      field_simp [hs.ne']]
    exact mul_le_mul_of_nonneg_left hhi_sum (by positivity)
  simp only [p, Nat.cast_add, Nat.cast_one] at hlo_bound hhi_bound
  simp only [Nat.cast_add, Nat.cast_one] at h1N h2N
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_pairCorr_of_avg_integral (x : ℕ → ℝ) (β s₀ : ℝ)
    (h2 : ∀ s : ℝ, 0 < s → s < s₀ →
      Filter.Tendsto (fun N ↦ (1 / s) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N)
        Filter.atTop (nhds s)) :
    ∀ s : ℝ, 0 < s → s < s₀ →
      Filter.Tendsto (fun N ↦ pairCorr x β s N) Filter.atTop (nhds (2 * s)) := by
  have hint_sq (u : ℝ) (hu0 : 0 < u) (hu : u < s₀) :
      Filter.Tendsto (fun N ↦ ∫ σ in (0 : ℝ)..u, pairCorr x β σ N) Filter.atTop (nhds (u ^ 2)) := by
    have hm := (h2 u hu0 hu).const_mul u
    rw [show u * u = u ^ 2 by ring] at hm
    exact hm.congr' (Filter.Eventually.of_forall fun N ↦ by
      rw [← mul_assoc, mul_one_div_cancel hu0.ne', one_mul])
  intro s hs0 hs
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (s / 2) (min ((s₀ - s) / 2) (ε / 4))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hs_sub : 0 < s - δ := by linarith [min_le_left (s / 2) (min ((s₀ - s) / 2) (ε / 4))]
  have hs_add : s + δ < s₀ := by
    linarith [(min_le_right (s / 2) (min ((s₀ - s) / 2) (ε / 4))).trans (min_le_left _ _)]
  have hδ_eps : δ ≤ ε / 4 :=
    (min_le_right (s / 2) (min ((s₀ - s) / 2) (ε / 4))).trans (min_le_right _ _)
  have hlo_lim : Filter.Tendsto (fun N ↦ ((∫ σ in (0 : ℝ)..s, pairCorr x β σ N) -
      (∫ σ in (0 : ℝ)..(s - δ), pairCorr x β σ N)) / δ) Filter.atTop (nhds (2 * s - δ)) := by
    have hsub := ((hint_sq s hs0 hs).sub (hint_sq (s - δ) hs_sub (by linarith))).div_const δ
    rwa [show (s ^ 2 - (s - δ) ^ 2) / δ = 2 * s - δ by field_simp [hδ_pos.ne']; ring] at hsub
  have hhi_lim : Filter.Tendsto (fun N ↦ ((∫ σ in (0 : ℝ)..(s + δ), pairCorr x β σ N) -
      (∫ σ in (0 : ℝ)..s, pairCorr x β σ N)) / δ) Filter.atTop (nhds (2 * s + δ)) := by
    have hsub := ((hint_sq (s + δ) (by linarith) hs_add).sub (hint_sq s hs0 hs)).div_const δ
    rwa [show ((s + δ) ^ 2 - s ^ 2) / δ = 2 * s + δ by field_simp [hδ_pos.ne']; ring] at hsub
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlo_lim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hhi_lim (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1N := abs_lt.mp (by simpa only [Real.dist_eq] using hN₁ N (le_trans (le_max_left _ _) hN))
  have h2N := abs_lt.mp (by simpa only [Real.dist_eq] using hN₂ N (le_trans (le_max_right _ _) hN))
  have hadj (a b : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    ((monotone_pairCorr x β N).intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := a))
    ((monotone_pairCorr x β N).intervalIntegrable (μ := MeasureTheory.volume) (a := a) (b := b))
  have hle_lo :
      ((∫ σ in (0 : ℝ)..s, pairCorr x β σ N) - (∫ σ in (0 : ℝ)..(s - δ), pairCorr x β σ N)) / δ ≤
        pairCorr x β s N := by
    have hmul := integral_le_mul_pairCorr (x := x) (β := β) (N := N) (a := s - δ) (b := s)
      (by linarith)
    rw [sub_sub_cancel] at hmul; rw [div_le_iff₀ hδ_pos]; linarith [hadj (s - δ) s]
  have hle_hi : pairCorr x β s N ≤
      ((∫ σ in (0 : ℝ)..(s + δ), pairCorr x β σ N) -
        (∫ σ in (0 : ℝ)..s, pairCorr x β σ N)) / δ := by
    have hmul := mul_pairCorr_le_integral (x := x) (β := β) (N := N) (a := s) (b := s + δ)
      (by linarith)
    rw [add_sub_cancel_left] at hmul; rw [le_div_iff₀ hδ_pos]; linarith [hadj s (s + δ)]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma eventually_div_rpow_le_half {β s : ℝ} (hβ0 : 0 ≤ β)
    (hβ0_s : β = 0 → s ≤ 1 / 2) :
    ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ s / (N : ℝ) ^ β ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · exact (Filter.eventually_ge_atTop 1).mono fun N hN ↦ ⟨hN, by simpa using hβ0_s rfl⟩
  · have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually_ge_atTop (2 * s)] with N hN hNs
    exact ⟨hN, by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) β) two_pos]; linarith⟩

private lemma avg_integral_pairCorr_iff_localCountSqIntegral_of_le {x : ℕ → ℝ} {β s : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hs0 : 0 < s) (hβ0_s : β = 0 → s ≤ 1 / 2) :
    Filter.Tendsto (fun N ↦ (1 / s) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N)
        Filter.atTop (nhds s) ↔
      Filter.Tendsto (fun N ↦ localCountSqIntegral x β s N) Filter.atTop
        (nhds (if β < 1 then s ^ 2 else s ^ 2 + s)) := by
  have hev : ∀ᶠ N : ℕ in Filter.atTop, localCountSqIntegral x β s N =
      (∫ σ in (0 : ℝ)..s, pairCorr x β σ N) + s / (N : ℝ) ^ (1 - β) := by
    filter_upwards [eventually_div_rpow_le_half hβ0 hβ0_s] with N ⟨hN, hsN⟩
    exact localCountSqIntegral_eq_integral_pairCorr_add x β hs0.le hN hsN
  have hdiag : Filter.Tendsto (fun N : ℕ ↦ s / (N : ℝ) ^ (1 - β)) Filter.atTop
      (nhds (if β < 1 then 0 else s)) := by
    split_ifs with hlt
    · have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - β)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero] using (htend.inv_tendsto_atTop.const_mul s).congr
        fun N : ℕ ↦ (div_eq_mul_inv s ((N : ℝ) ^ (1 - β))).symm
    · have hβ_eq : β = 1 := le_antisymm hβ1 (not_lt.mp hlt)
      subst hβ_eq; refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN; simp [sub_self, Real.rpow_zero]
  have hint_iff :
      Filter.Tendsto (fun N ↦ (1 / s) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N)
          Filter.atTop (nhds s) ↔
        Filter.Tendsto (fun N ↦ ∫ σ in (0 : ℝ)..s, pairCorr x β σ N)
          Filter.atTop (nhds (s ^ 2)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm := (h.const_mul s).congr fun N ↦ by
        rw [← mul_assoc, mul_one_div_cancel hs0.ne', one_mul]
      rwa [show s * s = s ^ 2 by ring] at hm
    · have hm := h.const_mul (1 / s)
      rwa [show (1 / s) * s ^ 2 = s by field_simp [hs0.ne']] at hm
  rw [hint_iff, Filter.tendsto_congr' hev]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsum := h.add hdiag
    split_ifs at hsum ⊢ <;> [simpa only [add_zero] using hsum; exact hsum]
  · have hsub := h.sub hdiag
    have hcongr : (fun N : ℕ ↦
        (∫ σ in (0 : ℝ)..s, pairCorr x β σ N) + s / (N : ℝ) ^ (1 - β) -
          s / (N : ℝ) ^ (1 - β)) = fun N : ℕ ↦ ∫ σ in (0 : ℝ)..s, pairCorr x β σ N := by
      ext N; ring
    rw [hcongr] at hsub
    split_ifs at hsub
    · simpa only [sub_zero] using hsub
    · simpa only [add_sub_cancel_right] using hsub

/-- Three-way integral equivalence for weak pair correlations: for $0 \le \beta \le 1$ and any
$s_0 \in \mathbb{R}$ (with $s_0 \le 1/2$ when $\beta = 0$), convergence of $R_2(\beta; s, N)$ to
$2s$, of its average $\frac{1}{s}\int_0^s R_2(\beta; \sigma, N)\,d\sigma$ to $s$, and of
$I_\beta(s, N)$ to $s^2$ (for $\beta < 1$) or $s^2 + s$ (for $\beta = 1$) on $(0, s_0)$ are
equivalent. -/
theorem integral_equivalence_tfae (x : ℕ → ℝ) {β s₀ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβ0_half : β = 0 → s₀ ≤ 1 / 2) :
    List.TFAE
      [∀ s : ℝ, 0 < s → s < s₀ →
        Filter.Tendsto (fun N ↦ pairCorr x β s N) Filter.atTop (nhds (2 * s)),
       ∀ s : ℝ, 0 < s → s < s₀ →
        Filter.Tendsto (fun N ↦ (1 / s) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N)
          Filter.atTop (nhds s),
       ∀ s : ℝ, 0 < s → s < s₀ →
        Filter.Tendsto (fun N ↦ localCountSqIntegral x β s N) Filter.atTop
          (nhds (if β < 1 then s ^ 2 else s ^ 2 + s))] := by
  have h12 :
      (∀ s : ℝ, 0 < s → s < s₀ →
          Filter.Tendsto (fun N ↦ pairCorr x β s N) Filter.atTop (nhds (2 * s))) ↔
        (∀ s : ℝ, 0 < s → s < s₀ →
          Filter.Tendsto (fun N ↦ (1 / s) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N)
            Filter.atTop (nhds s)) :=
    ⟨fun h1 s hs0 hs ↦ tendsto_avg_integral_pairCorr_of_forall_le x β hs0
        fun _ hσ0 hσs ↦ h1 _ hσ0 (hσs.trans_lt hs), tendsto_pairCorr_of_avg_integral x β s₀⟩
  have h23 :
      (∀ s : ℝ, 0 < s → s < s₀ →
          Filter.Tendsto (fun N ↦ (1 / s) * ∫ σ in (0 : ℝ)..s, pairCorr x β σ N)
            Filter.atTop (nhds s)) ↔
        (∀ s : ℝ, 0 < s → s < s₀ →
          Filter.Tendsto (fun N ↦ localCountSqIntegral x β s N) Filter.atTop
            (nhds (if β < 1 then s ^ 2 else s ^ 2 + s))) :=
    forall₃_congr fun _ hs0 hs ↦ avg_integral_pairCorr_iff_localCountSqIntegral_of_le
      hβ0 hβ1 hs0 (fun h ↦ hs.le.trans (hβ0_half h))
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) <;> tauto

/-- Second-moment integral characterization of $\beta$-PPC for $0 < \beta \le 1$. -/
theorem hasBetaPPC_iff_tendsto_localCountSqIntegral (x : ℕ → ℝ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasBetaPPC x β ↔ ∀ s : ℝ, 0 < s →
      Filter.Tendsto (fun N ↦ localCountSqIntegral x β s N) Filter.atTop
        (nhds (if β < 1 then s ^ 2 else s ^ 2 + s)) := by
  rw [hasBetaPPC_of_ne_zero_iff x hβ0.ne']
  refine ⟨fun h s hs0 ↦ ?_, fun h s hs0 ↦ ?_⟩
  · have h13 : (∀ σ : ℝ, 0 < σ → σ < s + 1 →
        Filter.Tendsto (fun N ↦ pairCorr x β σ N) Filter.atTop (nhds (2 * σ))) ↔
        (∀ σ : ℝ, 0 < σ → σ < s + 1 →
          Filter.Tendsto (fun N ↦ localCountSqIntegral x β σ N) Filter.atTop
            (nhds (if β < 1 then σ ^ 2 else σ ^ 2 + σ))) :=
      (integral_equivalence_tfae x hβ0.le hβ1 (s₀ := s + 1) (fun h0 ↦ absurd h0 hβ0.ne')).out 1 3
    exact h13.mp (fun σ hσ0 _ ↦ h σ hσ0) s hs0 (by linarith)
  · have h31 : (∀ σ : ℝ, 0 < σ → σ < s + 1 →
        Filter.Tendsto (fun N ↦ localCountSqIntegral x β σ N) Filter.atTop
          (nhds (if β < 1 then σ ^ 2 else σ ^ 2 + σ))) ↔
        (∀ σ : ℝ, 0 < σ → σ < s + 1 →
          Filter.Tendsto (fun N ↦ pairCorr x β σ N) Filter.atTop (nhds (2 * σ))) :=
      (integral_equivalence_tfae x hβ0.le hβ1 (s₀ := s + 1) (fun h0 ↦ absurd h0 hβ0.ne')).out 3 1
    exact h31.mp (fun σ hσ0 _ ↦ h σ hσ0) s hs0 (by linarith)

/-- Equivalence of $0$-PPC over $(0, 1/2]$ and over $(0, 1/2)$. -/
theorem hasBetaPPC_zero_iff_lt_half (x : ℕ → ℝ) :
    HasBetaPPC x 0 ↔ ∀ s : ℝ, 0 < s → s < 1 / 2 →
      Filter.Tendsto (fun N ↦ pairCorr x 0 s N) Filter.atTop (nhds (2 * s)) := by
  rw [hasBetaPPC_zero_iff]
  refine ⟨fun h s hs0 hs ↦ h s hs0 hs.le, fun h s hs0 hs ↦ ?_⟩
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact h s hs0 hlt
  · rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (ε / 4) (1 / 4)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hs'_pos : 0 < 1 / 2 - δ := by linarith [min_le_right (ε / 4) (1 / 4)]
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (h (1 / 2 - δ) hs'_pos (by linarith)) (ε / 2)
      (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hlow := abs_lt.mp (by simpa only [Real.dist_eq] using hN₀ N hN)
    have hmono := pairCorr_mono_s x 0 (show 1 / 2 - δ ≤ 1 / 2 by linarith) N
    have hup := pairCorr_zero_le_one x (1 / 2) N
    have hδ_eps : δ ≤ ε / 4 := min_le_left (ε / 4) (1 / 4)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Second-moment integral characterization of $0$-PPC on $(0, 1/2)$. -/
theorem hasBetaPPC_zero_iff_tendsto_localCountSqIntegral_lt_half (x : ℕ → ℝ) :
    HasBetaPPC x 0 ↔ ∀ s : ℝ, 0 < s → s < 1 / 2 →
      Filter.Tendsto (fun N ↦ localCountSqIntegral x 0 s N) Filter.atTop (nhds (s ^ 2)) := by
  rw [hasBetaPPC_zero_iff_lt_half]
  have htfae := integral_equivalence_tfae x (β := 0) (s₀ := 1 / 2) le_rfl zero_le_one
    (fun _ ↦ le_rfl)
  simp only [zero_lt_one, ↓reduceIte] at htfae
  exact htfae.out 1 3

/-- Second-moment integral characterization of $0$-PPC on $(0, 1/2]$. -/
theorem hasBetaPPC_zero_iff_tendsto_localCountSqIntegral (x : ℕ → ℝ) :
    HasBetaPPC x 0 ↔ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      Filter.Tendsto (fun N ↦ localCountSqIntegral x 0 s N) Filter.atTop (nhds (s ^ 2)) := by
  refine ⟨fun h s hs0 hs ↦ ?_, fun h ↦ ?_⟩
  · have hpair := (hasBetaPPC_zero_iff x).mp h
    have havg := tendsto_avg_integral_pairCorr_of_forall_le x 0 hs0 fun σ hσ0 hσs ↦
      hpair σ hσ0 (hσs.trans hs)
    have hiff := avg_integral_pairCorr_iff_localCountSqIntegral_of_le
      (x := x) (β := 0) (s := s) le_rfl zero_le_one hs0 (fun _ ↦ hs)
    simpa only [zero_lt_one, ↓reduceIte] using hiff.mp havg
  · exact (hasBetaPPC_zero_iff_tendsto_localCountSqIntegral_lt_half x).mpr
      fun s hs0 hs ↦ h s hs0 hs.le

end Papers.arxiv_2112_11813
