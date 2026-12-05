module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Aharonov, F. Colombo, I. Sabadini, T.
   Shushi, D. C. Struppa, J. Tollaksen, "A new method to generate superoscillating functions and
   supershifts", arXiv:2101.06416 (v1), https://arxiv.org/abs/2101.06416, DOI:
   https://doi.org/10.1098/rspa.2021.0020. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06416.LagrangeSuperoscillation

/-!
# Power-Mapped Equidistant Nodes and Explicit Superoscillating Node Families

Formalization of Section 1(II) (`\label{sdkgfo}`) and Section 3 (Examples 3.1–3.3) of
Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa, and J. Tollaksen,
*A new method to generate superoscillating functions and supershifts*
(`main.tex`, `arXiv:2101.06416v1`), proved under standard Lean
axioms.

## Main declarations

- **Power-mapped equidistant frequencies (`Section 1(II)`, `\label{sdkgfo}`)**:
  - Even-exponent counterexample and witness:
    `Papers.«arxiv-2101.06416».not_exists_deriv_fourierSum_equidistantBandFreq_pow_of_even`,
    `Papers.«arxiv-2101.06416».not_exists_solution_problem1_even_witness`.
  - Odd-exponent repair and coefficient-tuning counterparts:
    `Papers.«arxiv-2101.06416».injective_equidistantBandFreq_pow_of_odd`,
    `Papers.«arxiv-2101.06416».tendstoUniformlyOn_lagrangeSuperoscFun_pow_odd`,
    `Papers.«arxiv-2101.06416».tendsto_lagrangeSuperoscFun_pow_odd`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingOn_lagrangeSuperoscFun_pow_odd`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_lagrangeSuperoscFun_pow_odd`,
    `Papers.«arxiv-2101.06416».tendstoUniformlyOn_lagrangeSuperoscFun_pow_odd_pow_param`,
    `Papers.«arxiv-2101.06416».tendsto_lagrangeSuperoscFun_pow_odd_pow_param`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_lagrangeSuperoscFun_pow_odd_pow_param`.
- **Explicit node families (`Section 3`, Examples 3.1–3.3)**:
  - Example 3.1 (`equidistantBandFreq`):
    `Papers.«arxiv-2101.06416».lagrangeSuperoscFun_equidistantBandFreq_eq`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_equidistantBandFreq`,
    `Papers.«arxiv-2101.06416».iteratedDeriv_lagrangeSuperoscFun_equidistantBandFreq_zero`,
    `Papers.«arxiv-2101.06416».tendstoUniformlyOn_lagrangeSuperoscFun_equidistantBandFreq`.
  - Example 3.2 (`powerDenomFreq`):
    `Papers.«arxiv-2101.06416».powerDenomFreq`,
    `Papers.«arxiv-2101.06416».powerDenomFreq_mem_Icc`,
    `Papers.«arxiv-2101.06416».injective_powerDenomFreq`,
    `Papers.«arxiv-2101.06416».lagrangeSuperoscFun_powerDenomFreq_eq`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_powerDenomFreq`,
    `Papers.«arxiv-2101.06416».iteratedDeriv_lagrangeSuperoscFun_powerDenomFreq_zero`,
    `Papers.«arxiv-2101.06416».tendstoUniformlyOn_lagrangeSuperoscFun_powerDenomFreq`.
  - Example 3.3 (`powerRatioFreq`, `example33WrittenSum`, and normalized `unitPowerRatioFreq`):
    `Papers.«arxiv-2101.06416».powerRatioFreq`,
    `Papers.«arxiv-2101.06416».unitPowerRatioFreq`,
    `Papers.«arxiv-2101.06416».example33WrittenSum`,
    `Papers.«arxiv-2101.06416».example33WrittenSum_two_two_two_zero`,
    `Papers.«arxiv-2101.06416».powerRatioFreq_last_lt_neg_one`,
    `Papers.«arxiv-2101.06416».injective_powerRatioFreq`,
    `Papers.«arxiv-2101.06416».lagrangeSuperoscFun_powerRatioFreq_eq`,
    `Papers.«arxiv-2101.06416».iteratedDeriv_lagrangeSuperoscFun_powerRatioFreq_zero`,
    `Papers.«arxiv-2101.06416».tendstoUniformlyOn_lagrangeSuperoscFun_powerRatioFreq`,
    `Papers.«arxiv-2101.06416».unitPowerRatioFreq_mem_Icc`,
    `Papers.«arxiv-2101.06416».injective_unitPowerRatioFreq`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_unitPowerRatioFreq`.

## Formalization notes

See `README.md#formalization-notes` for the even-exponent parity discrepancy in Section 1(II)
(`\label{sdkgfo}`) and the omitted numerator exponent and out-of-band terminal node in Example 3.3.
-/

public section

namespace Papers.arxiv_2101_06416

/-! ### 1. Power-Mapped Equidistant Frequencies (Section 1(II), `\label{sdkgfo}`) -/

private lemma equidistantBandFreq_pow_mem_Icc (m n : ℕ) (j : Fin (n + 1)) :
    equidistantBandFreq n j ^ m ∈ Set.Icc (-1) 1 := by
  refine abs_le.mp ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_equidistantBandFreq_le_one n j)

/-- **Even-exponent counterexample for Section 1(II) (`\label{sdkgfo}`).** When $m \in \mathbb{N}$
is even, $n \ge 1$, and $|a| > 1$, every power-mapped equidistant node $h_j(n) = (1 - 2j/n)^m$ lies
in $[-1, 1]$, yet $h_0(n) = 1 = (-1)^m = h_n(n)$, so Problem 1.1 admits no solution
$X : \mathrm{Fin}\,(n + 1) \to \mathbb{C}$. -/
theorem not_exists_deriv_fourierSum_equidistantBandFreq_pow_of_even {m n : ℕ}
    (hm : Even m) (hn : 1 ≤ n) {a : ℝ} (ha : 1 < |a|) :
    ¬ ∃ X : Fin (n + 1) → ℂ,
      ∀ p ≤ n,
        iteratedDeriv p (fourierSum X (fun j ↦ equidistantBandFreq n j ^ m)) 0 =
          (Complex.I * (a : ℂ)) ^ p := by
  have hnot_inj : ¬ Function.Injective (fun j : Fin (n + 1) ↦ equidistantBandFreq n j ^ m) := by
    intro hinj
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0 : equidistantBandFreq n 0 ^ m = 1 := by
      simp [equidistantBandFreq_apply]
    have hlast : equidistantBandFreq n (Fin.last n) ^ m = 1 := by
      have hval : equidistantBandFreq n (Fin.last n) = -1 := by
        rw [equidistantBandFreq_apply, Fin.val_last, mul_div_cancel_right₀ _ hn0]
        ring
      rw [hval, hm.neg_one_pow]
    have hfin : (0 : Fin (n + 1)) = Fin.last n := hinj (h0.trans hlast.symm)
    have hnat : (0 : ℕ) = n := congrArg Fin.val hfin
    omega
  exact (exists_deriv_fourierSum_zero_eq_iff_injective_of_mem_Icc
    (equidistantBandFreq_pow_mem_Icc m n) ha).not.mpr hnot_inj

/-- Concrete non-vacuity counterexample witness at $m = 2$, $n = 2$, $a = 2$ showing that all nodes
$(1 - 2j/2)^2$ lie in $[-1, 1]$ and $|2| > 1$, yet Problem 1.1 admits no solution. -/
theorem not_exists_solution_problem1_even_witness :
    (∀ j : Fin 3, equidistantBandFreq 2 j ^ 2 ∈ Set.Icc (-1) 1) ∧
      (1 : ℝ) < |(2 : ℝ)| ∧
      ¬ ∃ X : Fin 3 → ℂ,
        ∀ p ≤ 2,
          iteratedDeriv p (fourierSum X (fun j : Fin 3 ↦ equidistantBandFreq 2 j ^ 2)) 0 =
            (Complex.I * (2 : ℂ)) ^ p :=
  ⟨fun j ↦ equidistantBandFreq_pow_mem_Icc 2 2 j, by norm_num,
    not_exists_deriv_fourierSum_equidistantBandFreq_pow_of_even
      (by decide : Even 2) (by decide : 1 ≤ 2) (by norm_num : (1 : ℝ) < |(2 : ℝ)|)⟩

/-- For every odd exponent $m \in \mathbb{N}$ and $n \ge 1$, the power-mapped equidistant nodes
$j \mapsto (1 - 2j/n)^m$ are pairwise distinct. -/
theorem injective_equidistantBandFreq_pow_of_odd {m n : ℕ} (hm : Odd m) (hn : 1 ≤ n) :
    Function.Injective (fun j : Fin (n + 1) ↦ equidistantBandFreq n j ^ m) :=
  hm.strictMono_pow.injective.comp (injective_equidistantBandFreq hn)

/-- **Repaired compact-uniform convergence for Section 1(II) (`\label{sdkgfo}`).** For every odd
$m \in \mathbb{N}$, $a \in \mathbb{R}$, and compact set $K \subseteq \mathbb{R}$, the Lagrange
superoscillation sequence on nodes $h_j(n) = (1 - 2j/n)^m$ converges uniformly on $K$ to
$x \mapsto e^{iax}$. -/
theorem tendstoUniformlyOn_lagrangeSuperoscFun_pow_odd {m : ℕ} (hm : Odd m) (a : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n x ↦ lagrangeSuperoscFun (fun j : Fin (n + 1) ↦ equidistantBandFreq n j ^ m) a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) Filter.atTop K :=
  tendstoUniformlyOn_lagrangeSuperoscFun_of_eventually
    ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ injective_equidistantBandFreq_pow_of_odd hm hn)
    (fun n j ↦ abs_le.mpr (equidistantBandFreq_pow_mem_Icc m n j)) a hK

/-- Pointwise convergence $\lim_{n \to \infty} \sum_{j=0}^n X_j(n, a) e^{i(1 - 2j/n)^m x} =
e^{iax}$ for every odd exponent $m \in \mathbb{N}$ and $a, x \in \mathbb{R}$. -/
theorem tendsto_lagrangeSuperoscFun_pow_odd {m : ℕ} (hm : Odd m) (a x : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ lagrangeSuperoscFun (fun j : Fin (n + 1) ↦ equidistantBandFreq n j ^ m) a x)
      Filter.atTop (nhds (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)))) :=
  (tendstoUniformlyOn_lagrangeSuperoscFun_pow_odd hm a
    (isCompact_singleton (x := x))).tendsto_at (Set.mem_singleton x)

/-- For every odd exponent $m \in \mathbb{N}$, $|a| > 1$, and compact set $K \subseteq \mathbb{R}$,
the Lagrange sequence on power-mapped equidistant nodes $(1 - 2j/n)^m$ is superoscillating on
$K$. -/
theorem isSuperoscillatingOn_lagrangeSuperoscFun_pow_odd {m : ℕ} (hm : Odd m)
    {a : ℝ} (ha : 1 < |a|) {K : Set ℝ} (hK : IsCompact K) :
    IsSuperoscillatingOn
      (fun n j ↦
        ((Lagrange.cramerWeight
          (fun k : Fin (n + 1) ↦ equidistantBandFreq n k ^ m) a j : ℝ) : ℂ))
      (fun n j ↦ equidistantBandFreq n j ^ m) id a K :=
  isSuperoscillatingOn_lagrangeSuperoscFun (equidistantBandFreq_pow_mem_Icc m)
    ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ injective_equidistantBandFreq_pow_of_odd hm hn)
    ha hK

/-- For every odd exponent $m \in \mathbb{N}$ and $|a| > 1$, the Lagrange sequence on power-mapped
equidistant nodes $(1 - 2j/n)^m$ is a superoscillating sequence with target frequency $a$. -/
theorem isSuperoscillatingSeq_lagrangeSuperoscFun_pow_odd {m : ℕ} (hm : Odd m)
    {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq
      (fun n j ↦
        ((Lagrange.cramerWeight
          (fun k : Fin (n + 1) ↦ equidistantBandFreq n k ^ m) a j : ℝ) : ℂ))
      (fun n j ↦ equidistantBandFreq n j ^ m) id a :=
  isSuperoscillatingSeq_lagrangeSuperoscFun (equidistantBandFreq_pow_mem_Icc m)
    ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ injective_equidistantBandFreq_pow_of_odd hm hn)
    ha

/-- Coefficient-tuned counterpart for Section 1(II) (`\label{sdkgfo}`): evaluating the Lagrange
weights at $a^m$ on odd-power nodes $(1 - 2j/n)^m$ converges uniformly on every compact set
$K \subseteq \mathbb{R}$ to $x \mapsto e^{i a^m x}$. -/
theorem tendstoUniformlyOn_lagrangeSuperoscFun_pow_odd_pow_param {m : ℕ} (hm : Odd m) (a : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n x ↦
        lagrangeSuperoscFun (fun j : Fin (n + 1) ↦ equidistantBandFreq n j ^ m) (a ^ m) x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * ((a : ℂ) ^ m) * (x : ℂ))) Filter.atTop K := by
  simpa [Complex.ofReal_pow] using tendstoUniformlyOn_lagrangeSuperoscFun_pow_odd hm (a ^ m) hK

/-- Pointwise convergence $\lim_{n \to \infty} \sum_{j=0}^n X_j(n, a^m) e^{i(1 - 2j/n)^m x} =
e^{i a^m x}$ for every odd exponent $m \in \mathbb{N}$ and $a, x \in \mathbb{R}$. -/
theorem tendsto_lagrangeSuperoscFun_pow_odd_pow_param {m : ℕ} (hm : Odd m) (a x : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        lagrangeSuperoscFun (fun j : Fin (n + 1) ↦ equidistantBandFreq n j ^ m) (a ^ m) x)
      Filter.atTop (nhds (Complex.exp (Complex.I * ((a : ℂ) ^ m) * (x : ℂ)))) := by
  simpa [Complex.ofReal_pow] using tendsto_lagrangeSuperoscFun_pow_odd hm (a ^ m) x

/-- For every odd exponent $m \in \mathbb{N}$ and $|a| > 1$, tuning the Lagrange parameter to $a^m$
on nodes $(1 - 2j/n)^m$ yields a superoscillating sequence with target frequency $a^m$. -/
theorem isSuperoscillatingSeq_lagrangeSuperoscFun_pow_odd_pow_param {m : ℕ} (hm : Odd m)
    {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq
      (fun n j ↦
        ((Lagrange.cramerWeight
          (fun k : Fin (n + 1) ↦ equidistantBandFreq n k ^ m) (a ^ m) j : ℝ) : ℂ))
      (fun n j ↦ equidistantBandFreq n j ^ m) id (a ^ m) :=
  isSuperoscillatingSeq_lagrangeSuperoscFun_pow_odd hm
    (by rw [abs_pow]; exact one_lt_pow₀ ha hm.pos.ne')

/-! ### 2. Explicit Node Families (Section 3, Examples 3.1–3.3) -/

/-- **Example 3.1 (Equidistant band nodes).** For $n \ge 1$, the Lagrange superoscillating
function on $h_j(n) = 1 - 2j/n$ takes the explicit product form
$\sum_{j=0}^n \left(\prod_{k \neq j} \frac{n}{2} \frac{1 - 2k/n - a}{j - k}\right)
e^{i(1 - 2j/n)x}$. -/
theorem lagrangeSuperoscFun_equidistantBandFreq_eq {n : ℕ} (hn : 1 ≤ n) (a x : ℝ) :
    lagrangeSuperoscFun (equidistantBandFreq n) a x =
      ∑ j : Fin (n + 1),
        (∏ k ∈ Finset.univ.erase j,
          ((n : ℂ) / 2) *
            ((1 - 2 / (n : ℂ) * (k : ℂ) - (a : ℂ)) / ((j : ℂ) - (k : ℂ)))) *
          Complex.exp (Complex.I * (equidistantBandFreq n j : ℂ) * (x : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [lagrangeSuperoscFun_eq_sum_prod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hjk : (j : ℂ) - (k : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1.symm))
  simp only [equidistantBandFreq_apply, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have hden : ((1 : ℂ) - 2 * (k : ℂ) / (n : ℂ)) - (1 - 2 * (j : ℂ) / (n : ℂ)) =
      (2 / (n : ℂ)) * ((j : ℂ) - (k : ℂ)) := by ring
  rw [hden]
  field_simp [hn0, hjk]

/-- For every $|a| > 1$, the Lagrange extrapolation sequence on equidistant nodes $1 - 2j/n$
(Example 3.1) is a superoscillating sequence. -/
theorem isSuperoscillatingSeq_equidistantBandFreq {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq
      (fun n j ↦ ((Lagrange.cramerWeight (equidistantBandFreq n) a j : ℝ) : ℂ))
      equidistantBandFreq id a :=
  isSuperoscillatingSeq_lagrangeSuperoscFun equidistantBandFreq_mem_Icc
    ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ injective_equidistantBandFreq hn) ha

/-- For every $n \ge 1$ and $a \in \mathbb{R}$, the Example 3.1 Lagrange function on equidistant
nodes $1 - 2j/n$ satisfies the exact origin derivative equations $f_n^{(q)}(0) = (ia)^q$ for
all $0 \le q \le n$. -/
theorem iteratedDeriv_lagrangeSuperoscFun_equidistantBandFreq_zero {n : ℕ} (hn : 1 ≤ n)
    (a : ℝ) {q : ℕ} (hq : q ≤ n) :
    iteratedDeriv q (lagrangeSuperoscFun (equidistantBandFreq n) a) 0 =
      (Complex.I * (a : ℂ)) ^ q :=
  iteratedDeriv_lagrangeSuperoscFun_zero (injective_equidistantBandFreq hn) a hq

/-- For every $a \in \mathbb{R}$ and compact set $K \subseteq \mathbb{R}$, the Example 3.1
Lagrange sequence on equidistant nodes $1 - 2j/n$ converges uniformly on $K$ to
$x \mapsto e^{iax}$. -/
theorem tendstoUniformlyOn_lagrangeSuperoscFun_equidistantBandFreq (a : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ lagrangeSuperoscFun (equidistantBandFreq n) a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) Filter.atTop K :=
  tendstoUniformlyOn_lagrangeSuperoscFun_of_eventually
    ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ injective_equidistantBandFreq hn)
    abs_equidistantBandFreq_le_one a hK

/-- Power-denominator band frequencies $h_j(n) = 1 - \frac{2j}{n^p}$ from Example 3.2. -/
noncomputable def powerDenomFreq (p n : ℕ) (j : Fin (n + 1)) : ℝ :=
  1 - 2 * (j : ℝ) / (n : ℝ) ^ p

/-- Definitional expansion of `powerDenomFreq`. -/
theorem powerDenomFreq_def (p n : ℕ) (j : Fin (n + 1)) :
    powerDenomFreq p n j = 1 - 2 * (j : ℝ) / (n : ℝ) ^ p := by rfl

@[simp, grind =]
theorem powerDenomFreq_apply (p n : ℕ) (j : Fin (n + 1)) :
    powerDenomFreq p n j = 1 - 2 * (j : ℝ) / (n : ℝ) ^ p := by rfl

/-- For every $p \ge 1$, $n \in \mathbb{N}$, and $j \in \{0, \dots, n\}$, the power-denominator
frequency $1 - 2j/n^p$ belongs to $[-1, 1]$. -/
theorem powerDenomFreq_mem_Icc {p : ℕ} (hp : 1 ≤ p) (n : ℕ) (j : Fin (n + 1)) :
    powerDenomFreq p n j ∈ Set.Icc (-1) 1 := by
  rw [powerDenomFreq_apply]
  have hp0 : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hp0]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ p := le_self_pow₀ (Nat.one_le_cast.mpr hn1) hp0
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ p :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) p
    have hj_le : (j : ℝ) ≤ (n : ℝ) ^ p :=
      (show (j : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.le_of_lt_succ j.isLt).trans hn_le_pow
    have h0 : 0 ≤ 2 * (j : ℝ) / (n : ℝ) ^ p := by positivity
    have h2 : 2 * (j : ℝ) / (n : ℝ) ^ p ≤ 2 := (div_le_iff₀ hpow_pos).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- For every $p \in \mathbb{N}$ and $n \ge 1$, the power-denominator frequencies
$j \mapsto 1 - 2j/n^p$ are pairwise distinct. -/
theorem injective_powerDenomFreq (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (powerDenomFreq p n) := by
  refine StrictAnti.injective fun i j hij ↦ ?_
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ p :=
    pow_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)) p
  rw [powerDenomFreq_apply, powerDenomFreq_apply]
  exact sub_lt_sub_left
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) two_pos) hpow_pos) 1

/-- **Example 3.2 (Power-denominator band nodes).** For $p \in \mathbb{N}$ and $n \ge 1$, the
Lagrange superoscillating function on $h_j(n) = 1 - 2j/n^p$ takes the explicit product form
$\sum_{j=0}^n \left(\prod_{k \neq j} \frac{n^p}{2} \frac{1 - 2k/n^p - a}{j - k}\right)
e^{i(1 - 2j/n^p)x}$. -/
theorem lagrangeSuperoscFun_powerDenomFreq_eq (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (a x : ℝ) :
    lagrangeSuperoscFun (powerDenomFreq p n) a x =
      ∑ j : Fin (n + 1),
        (∏ k ∈ Finset.univ.erase j,
          (((n : ℂ) ^ p / 2) *
            ((1 - 2 / (n : ℂ) ^ p * (k : ℂ) - (a : ℂ)) / ((j : ℂ) - (k : ℂ))))) *
          Complex.exp (Complex.I * (powerDenomFreq p n j : ℂ) * (x : ℂ)) := by
  have hn0 : (n : ℂ) ^ p ≠ 0 := pow_ne_zero p (Nat.cast_ne_zero.mpr (by omega))
  rw [lagrangeSuperoscFun_eq_sum_prod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hjk : (j : ℂ) - (k : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1.symm))
  simp only [powerDenomFreq_apply, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  have hden : ((1 : ℂ) - 2 * (k : ℂ) / (n : ℂ) ^ p) - (1 - 2 * (j : ℂ) / (n : ℂ) ^ p) =
      (2 / (n : ℂ) ^ p) * ((j : ℂ) - (k : ℂ)) := by ring
  rw [hden]
  field_simp [hn0, hjk]

/-- For every $p \ge 1$ and $|a| > 1$, the Lagrange extrapolation sequence on power-denominator
nodes $1 - 2j/n^p$ (Example 3.2) is a superoscillating sequence. -/
theorem isSuperoscillatingSeq_powerDenomFreq {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq
      (fun n j ↦ ((Lagrange.cramerWeight (powerDenomFreq p n) a j : ℝ) : ℂ))
      (powerDenomFreq p) id a :=
  isSuperoscillatingSeq_lagrangeSuperoscFun (powerDenomFreq_mem_Icc hp)
    ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ injective_powerDenomFreq p hn) ha

/-- For every $p \in \mathbb{N}$, $n \ge 1$, and $a \in \mathbb{R}$, the Example 3.2 Lagrange
function on power-denominator nodes $1 - 2j/n^p$ satisfies the exact origin derivative equations
$f_n^{(q)}(0) = (ia)^q$ for all $0 \le q \le n$. -/
theorem iteratedDeriv_lagrangeSuperoscFun_powerDenomFreq_zero (p : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (a : ℝ) {q : ℕ} (hq : q ≤ n) :
    iteratedDeriv q (lagrangeSuperoscFun (powerDenomFreq p n) a) 0 =
      (Complex.I * (a : ℂ)) ^ q :=
  iteratedDeriv_lagrangeSuperoscFun_zero (injective_powerDenomFreq p hn) a hq

/-- For every $p \ge 1$, $a \in \mathbb{R}$, and compact set $K \subseteq \mathbb{R}$, the
Example 3.2 Lagrange sequence on power-denominator nodes $1 - 2j/n^p$ converges uniformly on $K$
to $x \mapsto e^{iax}$. -/
theorem tendstoUniformlyOn_lagrangeSuperoscFun_powerDenomFreq {p : ℕ} (hp : 1 ≤ p) (a : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ lagrangeSuperoscFun (powerDenomFreq p n) a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) Filter.atTop K :=
  tendstoUniformlyOn_lagrangeSuperoscFun_of_eventually
    ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ injective_powerDenomFreq p hn)
    (fun n j ↦ abs_le.mpr (powerDenomFreq_mem_Icc hp n j)) a hK

/-- Power-ratio frequencies $h_j(n) = 1 - (2j/n)^p$ from Example 3.3. -/
noncomputable def powerRatioFreq (p n : ℕ) (j : Fin (n + 1)) : ℝ :=
  1 - (2 * (j : ℝ) / (n : ℝ)) ^ p

/-- Definitional expansion of `powerRatioFreq`. -/
theorem powerRatioFreq_def (p n : ℕ) (j : Fin (n + 1)) :
    powerRatioFreq p n j = 1 - (2 * (j : ℝ) / (n : ℝ)) ^ p := by rfl

@[simp, grind =]
theorem powerRatioFreq_apply (p n : ℕ) (j : Fin (n + 1)) :
    powerRatioFreq p n j = 1 - (2 * (j : ℝ) / (n : ℝ)) ^ p := by rfl

/-- Unit-band normalized power-ratio frequencies $h_j(n) = 1 - 2(j/n)^p$ repairing the band bound
of Example 3.3. -/
noncomputable def unitPowerRatioFreq (p n : ℕ) (j : Fin (n + 1)) : ℝ :=
  1 - 2 * ((j : ℝ) / (n : ℝ)) ^ p

/-- Definitional expansion of `unitPowerRatioFreq`. -/
theorem unitPowerRatioFreq_def (p n : ℕ) (j : Fin (n + 1)) :
    unitPowerRatioFreq p n j = 1 - 2 * ((j : ℝ) / (n : ℝ)) ^ p := by rfl

@[simp, grind =]
theorem unitPowerRatioFreq_apply (p n : ℕ) (j : Fin (n + 1)) :
    unitPowerRatioFreq p n j = 1 - 2 * ((j : ℝ) / (n : ℝ)) ^ p := by rfl

/-- Literal displayed sum
$\sum_{j=0}^n \left(\prod_{k \neq j} \frac{n^p}{2^p} \frac{1 - 2k/n - a}{j^p - k^p}\right)
e^{i(1 - (2j/n)^p)x}$ written at the end of Example 3.3 (omitting the exponent $p$ on $2k/n$). -/
noncomputable def example33WrittenSum (p n : ℕ) (a x : ℝ) : ℂ :=
  ∑ j : Fin (n + 1),
    (∏ k ∈ Finset.univ.erase j,
      ((n : ℂ) ^ p / (2 : ℂ) ^ p) *
        ((1 - 2 * (k : ℂ) / (n : ℂ) - (a : ℂ)) / ((j : ℂ) ^ p - (k : ℂ) ^ p))) *
      Complex.exp (Complex.I * (powerRatioFreq p n j : ℂ) * (x : ℂ))

/-- Definitional expansion of `example33WrittenSum`. -/
theorem example33WrittenSum_def (p n : ℕ) (a x : ℝ) :
    example33WrittenSum p n a x =
      ∑ j : Fin (n + 1),
        (∏ k ∈ Finset.univ.erase j,
          ((n : ℂ) ^ p / (2 : ℂ) ^ p) *
            ((1 - 2 * (k : ℂ) / (n : ℂ) - (a : ℂ)) / ((j : ℂ) ^ p - (k : ℂ) ^ p))) *
          Complex.exp (Complex.I * (powerRatioFreq p n j : ℂ) * (x : ℂ)) := by rfl

@[simp, grind =]
theorem example33WrittenSum_apply (p n : ℕ) (a x : ℝ) :
    example33WrittenSum p n a x =
      ∑ j : Fin (n + 1),
        (∏ k ∈ Finset.univ.erase j,
          ((n : ℂ) ^ p / (2 : ℂ) ^ p) *
            ((1 - 2 * (k : ℂ) / (n : ℂ) - (a : ℂ)) / ((j : ℂ) ^ p - (k : ℂ) ^ p))) *
          Complex.exp (Complex.I * (powerRatioFreq p n j : ℂ) * (x : ℂ)) := by rfl

/-- **Counterexample to the literal displayed formula of Example 3.3.** At $p = 2$, $n = 2$,
$a = 2$, and $x = 0$, `example33WrittenSum 2 2 2 0` evaluates to $2/3 \neq 1 = (2i)^0$. -/
theorem example33WrittenSum_two_two_two_zero :
    example33WrittenSum 2 2 2 0 = 2 / 3 ∧ example33WrittenSum 2 2 2 0 ≠ 1 := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hval : example33WrittenSum 2 2 2 0 = 2 / 3 := by
    rw [example33WrittenSum_apply, Fin.sum_univ_three]
    simp only [he0, he1, he2,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

/-- **Out-of-band terminal node for Example 3.3.** For every $p \ge 2$ and $n \ge 1$, the terminal
node $h_n(n) = 1 - 2^p$ lies strictly below $-1$. -/
theorem powerRatioFreq_last_lt_neg_one {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    powerRatioFreq p n (Fin.last n) = 1 - (2 : ℝ) ^ p ∧
      powerRatioFreq p n (Fin.last n) < -1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : powerRatioFreq p n (Fin.last n) = 1 - (2 : ℝ) ^ p := by
    rw [powerRatioFreq_apply, Fin.val_last, mul_div_cancel_right₀ _ hn0]
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ one_le_two hp
  exact ⟨hval, by linarith⟩

/-- For every $p \ge 1$ and $n \ge 1$, the power-ratio frequencies $j \mapsto 1 - (2j/n)^p$ are
pairwise distinct. -/
theorem injective_powerRatioFreq {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (powerRatioFreq p n) := by
  refine StrictAnti.injective fun i j hij ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_lt : 2 * (i : ℝ) / (n : ℝ) < 2 * (j : ℝ) / (n : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) two_pos) hn_pos
  have hpow_lt : (2 * (i : ℝ) / (n : ℝ)) ^ p < (2 * (j : ℝ) / (n : ℝ)) ^ p :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (Nat.one_le_iff_ne_zero.mp hp)
  rw [powerRatioFreq_apply, powerRatioFreq_apply]
  exact sub_lt_sub_left hpow_lt 1

/-- **Repaired explicit product formula for Example 3.3.** Restoring the exponent $p$ in the
numerator $1 - (2k/n)^p - a$, for every $p \ge 1$ and $n \ge 1$, `lagrangeSuperoscFun` on
$h_j(n) = 1 - (2j/n)^p$ equals
$\sum_{j=0}^n \left(\prod_{k \neq j} \frac{n^p}{2^p} \frac{1 - (2k/n)^p - a}{j^p - k^p}\right)
e^{i(1 - (2j/n)^p)x}$. -/
theorem lagrangeSuperoscFun_powerRatioFreq_eq {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (a x : ℝ) :
    lagrangeSuperoscFun (powerRatioFreq p n) a x =
      ∑ j : Fin (n + 1),
        (∏ k ∈ Finset.univ.erase j,
          ((n : ℂ) ^ p / (2 : ℂ) ^ p) *
            ((1 - (2 * (k : ℂ) / (n : ℂ)) ^ p - (a : ℂ)) / ((j : ℂ) ^ p - (k : ℂ) ^ p))) *
          Complex.exp (Complex.I * (powerRatioFreq p n j : ℂ) * (x : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  rw [lagrangeSuperoscFun_eq_sum_prod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hjk_nat : (j : ℕ) ^ p ≠ (k : ℕ) ^ p :=
    (Nat.pow_left_injective hp0).ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1.symm)
  have hjk : (j : ℂ) ^ p - (k : ℂ) ^ p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk_nat)
  simp only [powerRatioFreq_apply, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have hden : (1 - (2 * (k : ℂ) / (n : ℂ)) ^ p) - (1 - (2 * (j : ℂ) / (n : ℂ)) ^ p) =
      ((2 : ℂ) ^ p / (n : ℂ) ^ p) * ((j : ℂ) ^ p - (k : ℂ) ^ p) := by
    rw [div_pow, div_pow, mul_pow, mul_pow]
    ring
  rw [hden]
  field_simp [hn0, hjk]

/-- For every $p \ge 1$ and $n \ge 1$, the repaired Example 3.3 Lagrange function satisfies the
exact origin derivative equations $f_n^{(q)}(0) = (ia)^q$ for all $0 \le q \le n$. -/
theorem iteratedDeriv_lagrangeSuperoscFun_powerRatioFreq_zero {p : ℕ} (hp : 1 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {q : ℕ} (hq : q ≤ n) :
    iteratedDeriv q (lagrangeSuperoscFun (powerRatioFreq p n) a) 0 =
      (Complex.I * (a : ℂ)) ^ q :=
  iteratedDeriv_lagrangeSuperoscFun_zero (injective_powerRatioFreq hp hn) a hq

/-- For every fixed $p \ge 1$, $a \in \mathbb{R}$, and compact set $K \subseteq \mathbb{R}$, the
repaired Example 3.3 Lagrange sequence converges uniformly on $K$ to $x \mapsto e^{iax}$. -/
theorem tendstoUniformlyOn_lagrangeSuperoscFun_powerRatioFreq {p : ℕ} (hp : 1 ≤ p) (a : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ lagrangeSuperoscFun (powerRatioFreq p n) a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) Filter.atTop K := by
  have hbdd : ∀ n j, |powerRatioFreq p n j| ≤ 1 + (2 : ℝ) ^ p := by
    intro n j
    rw [powerRatioFreq_apply]
    have ht0 : 0 ≤ 2 * (j : ℝ) / (n : ℝ) := by positivity
    have ht2 : 2 * (j : ℝ) / (n : ℝ) ≤ 2 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · norm_num
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        exact (div_le_iff₀ hn_pos).mpr (by linarith)
    have hpow_nonneg : 0 ≤ (2 * (j : ℝ) / (n : ℝ)) ^ p := pow_nonneg ht0 p
    have hpow_le : (2 * (j : ℝ) / (n : ℝ)) ^ p ≤ (2 : ℝ) ^ p := pow_le_pow_left₀ ht0 ht2 p
    have h2p_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact tendstoUniformlyOn_lagrangeSuperoscFun_of_eventually
    ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ injective_powerRatioFreq hp hn)
    hbdd a hK

/-- For all $p, n \in \mathbb{N}$ and $j \in \{0, \dots, n\}$, the normalized power-ratio frequency
$1 - 2(j/n)^p$ lies in $[-1, 1]$. -/
theorem unitPowerRatioFreq_mem_Icc (p n : ℕ) (j : Fin (n + 1)) :
    unitPowerRatioFreq p n j ∈ Set.Icc (-1) 1 := by
  rw [unitPowerRatioFreq_apply]
  have ht0 : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
  have ht1 : (j : ℝ) / (n : ℝ) ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      exact (div_le_one hn_pos).mpr hj_le
  have hpow0 : 0 ≤ ((j : ℝ) / (n : ℝ)) ^ p := pow_nonneg ht0 p
  have hpow1 : ((j : ℝ) / (n : ℝ)) ^ p ≤ 1 := pow_le_one₀ ht0 ht1
  exact ⟨by linarith, by linarith⟩

/-- For every $p \ge 1$ and $n \ge 1$, the normalized power-ratio frequencies
$j \mapsto 1 - 2(j/n)^p$ are pairwise distinct. -/
theorem injective_unitPowerRatioFreq {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (unitPowerRatioFreq p n) := by
  refine StrictAnti.injective fun i j hij ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_lt : (i : ℝ) / (n : ℝ) < (j : ℝ) / (n : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn_pos
  have hpow_lt : ((i : ℝ) / (n : ℝ)) ^ p < ((j : ℝ) / (n : ℝ)) ^ p :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (Nat.one_le_iff_ne_zero.mp hp)
  rw [unitPowerRatioFreq_apply, unitPowerRatioFreq_apply]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hpow_lt two_pos) 1

/-- For every $p \ge 1$ and $|a| > 1$, the Lagrange extrapolation sequence on normalized
power-ratio nodes $1 - 2(j/n)^p$ is a $[-1, 1]$-band-limited superoscillating sequence. -/
theorem isSuperoscillatingSeq_unitPowerRatioFreq {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq
      (fun n j ↦ ((Lagrange.cramerWeight (unitPowerRatioFreq p n) a j : ℝ) : ℂ))
      (unitPowerRatioFreq p) id a :=
  isSuperoscillatingSeq_lagrangeSuperoscFun (unitPowerRatioFreq_mem_Icc p)
    ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ injective_unitPowerRatioFreq hp hn) ha

end Papers.arxiv_2101_06416
end
