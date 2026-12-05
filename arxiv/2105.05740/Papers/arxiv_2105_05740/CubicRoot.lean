module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Kogan, Ariel Sapir, Luba Sapir, Eytan
   Sapir, Amir Sapir, "Iterative process of order 2 without inverting the derivative",
   arXiv:2105.05740, https://arxiv.org/abs/2105.05740. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Cubic Root Constant and Majorizing Sequences for Kogan's Second-Order Process

Formalization of the scalar majorizing theory from Section 3.1 (Sufficient Conditions for
Convergence) and the Appendix (Proof of main convergence theorem) of Kogan, Sapir, Sapir, Sapir,
and Sapir, "Iterative process of order 2 without inverting the derivative", `arXiv:2105.05740`.
All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05740.koganCubic`, `Papers.arxiv_2105_05740.koganRoot`,
  `Papers.arxiv_2105_05740.koganRadiusFactor`: the defining cubic $t^3 + 2t^2 + 3t - 2 = 0$,
  its unique real root $a \in (0.477, 0.478)$, and the convergence-ball radius multiplier
  $(2 - a - a^2) / (2(1 - a - a^2))$.
- `Papers.arxiv_2105_05740.koganS`, `Papers.arxiv_2105_05740.koganN1`,
  `Papers.arxiv_2105_05740.koganM`: the auxiliary parameters $S, N_1, M$.
- `Papers.arxiv_2105_05740.koganAlpha`, `Papers.arxiv_2105_05740.koganBeta`,
  `Papers.arxiv_2105_05740.koganA`, `Papers.arxiv_2105_05740.koganC`,
  `Papers.arxiv_2105_05740.koganEps`, `Papers.arxiv_2105_05740.koganQ`,
  `Papers.arxiv_2105_05740.koganGamma`, `Papers.arxiv_2105_05740.koganN`: the majorizing
  sequences, their recurrence identities, monotonicity, `koganGamma_le_radiusFactor`, and
  `sum_koganEps_Icc_le`.

## Source correspondence

- Cubic polynomial, root localization $0.477 < a < 0.478$, and parameters $S, N_1$:
  Section 3.1 (Sufficient Conditions for Convergence).
- Majorizing sequence recurrences, monotonicity, pointwise bounds, partial sums, and tail sums:
  Appendix (Proof of main convergence theorem).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_05740

/-! ## Cubic root `a ∈ (0.477, 0.478)` and radius factor -/

/-- The cubic polynomial `t^3 + 2 t^2 + 3 t - 2`. -/
def koganCubic (t : ℝ) : ℝ := t ^ 3 + 2 * t ^ 2 + 3 * t - 2

/-- `koganCubic` is strictly monotone on `ℝ`. -/
theorem koganCubic_strictMono : StrictMono koganCubic := by
  intro x y hxy
  have hdiff : koganCubic y - koganCubic x =
      (y - x) * ((x + y / 2 + 1) ^ 2 + 3 / 4 * (y + 2 / 3) ^ 2 + 5 / 3) := by
    simp only [koganCubic]; ring
  have hpos : 0 < (x + y / 2 + 1) ^ 2 + 3 / 4 * (y + 2 / 3) ^ 2 + 5 / 3 := by positivity
  linarith [mul_pos (sub_pos.mpr hxy) hpos]

/-- `koganCubic` is negative at `477 / 1000`. -/
theorem koganCubic_477_neg : koganCubic (477 / 1000) < 0 := by norm_num [koganCubic]

/-- `koganCubic` is positive at `478 / 1000`. -/
theorem koganCubic_478_pos : 0 < koganCubic (478 / 1000) := by norm_num [koganCubic]

/-- There exists a unique real root of `koganCubic`. -/
theorem existsUnique_koganRoot : ∃! a : ℝ, koganCubic a = 0 := by
  have hcont : Continuous koganCubic := by
    change Continuous fun t : ℝ ↦ t ^ 3 + 2 * t ^ 2 + 3 * t - 2
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (koganCubic (477 / 1000)) (koganCubic (478 / 1000)) :=
    ⟨koganCubic_477_neg.le, koganCubic_478_pos.le⟩
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (by norm_num) hcont.continuousOn hmem
  exact ⟨a, ha, fun b hb ↦ koganCubic_strictMono.injective (hb.trans ha.symm)⟩

/-- The unique real root `a` of `t^3 + 2 t^2 + 3 t - 2 = 0`. -/
noncomputable def koganRoot : ℝ := Classical.choose existsUnique_koganRoot.exists

/-- Defining cubic identity for `koganRoot`. -/
theorem koganRoot_spec : koganRoot ^ 3 + 2 * koganRoot ^ 2 + 3 * koganRoot - 2 = 0 :=
  Classical.choose_spec existsUnique_koganRoot.exists

/-- Any real root of `a^3 + 2 a^2 + 3 a - 2 = 0` equals `koganRoot`. -/
theorem koganRoot_eq_of_cubic_eq_zero {a : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0) :
    a = koganRoot :=
  existsUnique_koganRoot.unique ha koganRoot_spec

/-- Lower bound `0.477 < koganRoot`. -/
theorem koganRoot_gt : (477 / 1000 : ℝ) < koganRoot := by
  apply koganCubic_strictMono.lt_iff_lt.mp
  change koganCubic (477 / 1000) < koganCubic koganRoot
  rw [show koganCubic koganRoot = 0 from koganRoot_spec]
  exact koganCubic_477_neg

/-- Upper bound `koganRoot < 0.478`. -/
theorem koganRoot_lt : koganRoot < (478 / 1000 : ℝ) := by
  apply koganCubic_strictMono.lt_iff_lt.mp
  change koganCubic koganRoot < koganCubic (478 / 1000)
  rw [show koganCubic koganRoot = 0 from koganRoot_spec]
  exact koganCubic_478_pos

/-- Positivity of `koganRoot`. -/
theorem koganRoot_pos : 0 < koganRoot := by linarith [koganRoot_gt]

/-- Positivity of `1 - koganRoot - koganRoot ^ 2`. -/
theorem one_sub_koganRoot_sub_sq_pos : 0 < 1 - koganRoot - koganRoot ^ 2 := by
  nlinarith [koganRoot_gt, koganRoot_lt]

/-- Positivity of `2 - koganRoot - koganRoot ^ 2`. -/
theorem two_sub_koganRoot_sub_sq_pos : 0 < 2 - koganRoot - koganRoot ^ 2 := by
  linarith [one_sub_koganRoot_sub_sq_pos]

/-- Radius multiplier `(2 - a - a^2) / (2 * (1 - a - a^2))` for the convergence ball. -/
noncomputable def koganRadiusFactor (a : ℝ) : ℝ := (2 - a - a ^ 2) / (2 * (1 - a - a ^ 2))

theorem koganRadiusFactor_def (a : ℝ) :
    koganRadiusFactor a = (2 - a - a ^ 2) / (2 * (1 - a - a ^ 2)) := rfl

/-- The radius multiplier exceeds `1` at the root `a` of `t^3 + 2 t^2 + 3 t - 2 = 0`. -/
theorem one_lt_koganRadiusFactor {a : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0) :
    1 < koganRadiusFactor a := by
  obtain rfl := koganRoot_eq_of_cubic_eq_zero ha
  have hpos : 0 < 1 - koganRoot - koganRoot ^ 2 := one_sub_koganRoot_sub_sq_pos
  rw [koganRadiusFactor, one_lt_div (by positivity)]
  nlinarith [koganRoot_pos]

/-! ## Parameters `S`, `N₁`, and `M` -/

/-- Decay parameter `S(h) = 2 (1 + h) / (h^2 + 2 h + 3)`. -/
noncomputable def koganS (h : ℝ) : ℝ := 2 * (1 + h) / (h ^ 2 + 2 * h + 3)

/-- Initial majorant multiplier `N₁(h) = (h^2 + 2 h + 3) / 2`. -/
noncomputable def koganN1 (h : ℝ) : ℝ := (h ^ 2 + 2 * h + 3) / 2

/-- Auxiliary multiplier `M(h) = (1 / 2) * (1 + h) * (1 + N₁(h))`. -/
noncomputable def koganM (h : ℝ) : ℝ := (1 / 2) * (1 + h) * (1 + koganN1 h)

/-- For `0 ≤ h`, `N₁(h) ≥ 3 / 2`. -/
theorem koganN1_ge_three_halves {h : ℝ} (hh : 0 ≤ h) : (3 / 2 : ℝ) ≤ koganN1 h := by
  rw [koganN1]; nlinarith

/-- For `0 ≤ h`, `0 < S(h)`. -/
theorem koganS_pos {h : ℝ} (hh : 0 ≤ h) : 0 < koganS h := by rw [koganS]; positivity

/-- For every real `h`, `S(h) < 1`. -/
theorem koganS_lt_one (h : ℝ) : koganS h < 1 := by
  have hden : 0 < h ^ 2 + 2 * h + 3 := by nlinarith
  rw [koganS, div_lt_one hden]; nlinarith

/-- For `0 ≤ h`, `M(h) / N₁(h)^2 < S(h)`. -/
theorem koganM_div_koganN1_sq_lt_koganS {h : ℝ} (hh : 0 ≤ h) :
    koganM h / (koganN1 h) ^ 2 < koganS h := by
  have hN1 : (3 / 2 : ℝ) ≤ koganN1 h := koganN1_ge_three_halves hh
  have hN1_sub : 0 < koganN1 h - 1 := by linarith
  have hN1_ne : koganN1 h ≠ 0 := by linarith
  have hden_ne : h ^ 2 + 2 * h + 3 ≠ 0 := by nlinarith
  have hdiff : koganS h - koganM h / (koganN1 h) ^ 2 =
      (1 + h) * (koganN1 h - 1) / (2 * (koganN1 h) ^ 2) := by
    simp only [koganS, koganM, koganN1]; field_simp; ring
  have hpos : 0 < koganS h - koganM h / (koganN1 h) ^ 2 := by rw [hdiff]; positivity
  linarith

/-- For `0 ≤ h ≤ a`, `N₁(h) * h ≤ 1`. -/
theorem koganN1_mul_le_one {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) : koganN1 h * h ≤ 1 := by
  obtain rfl := koganRoot_eq_of_cubic_eq_zero ha
  have hcub : koganRoot ^ 3 + 2 * koganRoot ^ 2 + 3 * koganRoot = 2 := by linarith [koganRoot_spec]
  have ha0 : 0 ≤ koganRoot := koganRoot_pos.le
  have hpos : 0 ≤ koganRoot ^ 2 + koganRoot * h + h ^ 2 + 2 * koganRoot + 2 * h + 3 := by
    positivity
  have hle : h ^ 3 + 2 * h ^ 2 + 3 * h ≤ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hha) hpos]
  rw [koganN1]; linarith

/-- For `0 ≤ h ≤ a`, `S(h) * (N₁(h) * h)^2 ≤ a * (1 + a)`. -/
theorem koganS_mul_koganN1_mul_sq_le {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) : koganS h * (koganN1 h * h) ^ 2 ≤ a * (1 + a) := by
  obtain rfl := koganRoot_eq_of_cubic_eq_zero ha
  have hden : h ^ 2 + 2 * h + 3 ≠ 0 := by nlinarith
  have hid : koganS h * (koganN1 h * h) ^ 2 = h * (h ^ 3 + 2 * h ^ 2 + 3 * h) * (1 + h) / 2 := by
    simp only [koganS, koganN1]; field_simp
  have hcub : h ^ 3 + 2 * h ^ 2 + 3 * h ≤ 2 := by
    have hmul := koganN1_mul_le_one koganRoot_spec hh0 hha
    rw [koganN1] at hmul; linarith
  have h1 : h * (h ^ 3 + 2 * h ^ 2 + 3 * h) ≤ koganRoot * 2 :=
    mul_le_mul hha hcub (by positivity) (by linarith [koganRoot_pos])
  have h2 : h * (h ^ 3 + 2 * h ^ 2 + 3 * h) * (1 + h) ≤ (koganRoot * 2) * (1 + koganRoot) :=
    mul_le_mul h1 (by linarith) (by positivity) (by linarith [koganRoot_pos])
  rw [hid]; linarith

/-! ## Majorizing sequences -/

/-- Bundled recursion computing `(α_k, β_k, A_k, c_k)`. -/
noncomputable def koganSeqAux (h : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (0, 0, 0, 1)
  | 1 => (1, 1 / 2, 1, 1 + h)
  | k + 2 =>
    let prev := koganSeqAux h (k + 1)
    let alpha := prev.2.2.2 * prev.2.1
    let beta := prev.2.2.1 ^ 2 * prev.2.1 + (1 / 2) * alpha ^ 2
    let a := prev.2.2.1 ^ 2 + alpha * prev.2.2.2
    let c := prev.2.2.2 * (1 + a * h ^ (2 ^ (k + 1)))
    (alpha, beta, a, c)

/-- Majorizing step-size coefficients `α_k`. -/
noncomputable def koganAlpha (h : ℝ) (k : ℕ) : ℝ := (koganSeqAux h k).1

/-- Majorizing residual coefficients `β_k`. -/
noncomputable def koganBeta (h : ℝ) (k : ℕ) : ℝ := (koganSeqAux h k).2.1

/-- Majorizing inverse-defect coefficients `A_k`. -/
noncomputable def koganA (h : ℝ) (k : ℕ) : ℝ := (koganSeqAux h k).2.2.1

/-- Majorizing operator-norm coefficients `c_k`. -/
noncomputable def koganC (h : ℝ) (k : ℕ) : ℝ := (koganSeqAux h k).2.2.2

@[simp] theorem koganAlpha_zero (h : ℝ) : koganAlpha h 0 = 0 := rfl
@[simp] theorem koganAlpha_one (h : ℝ) : koganAlpha h 1 = 1 := rfl
@[simp] theorem koganAlpha_succ_of_pos (h : ℝ) {k : ℕ} (hk : 0 < k) :
    koganAlpha h (k + 1) = koganC h k * koganBeta h k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rfl

@[simp] theorem koganBeta_zero (h : ℝ) : koganBeta h 0 = 0 := rfl
@[simp] theorem koganBeta_one (h : ℝ) : koganBeta h 1 = 1 / 2 := rfl
@[simp] theorem koganBeta_succ_of_pos (h : ℝ) {k : ℕ} (hk : 0 < k) :
    koganBeta h (k + 1) =
      (koganA h k) ^ 2 * koganBeta h k + (1 / 2) * (koganAlpha h (k + 1)) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rfl

@[simp] theorem koganA_zero (h : ℝ) : koganA h 0 = 0 := rfl
@[simp] theorem koganA_one (h : ℝ) : koganA h 1 = 1 := rfl
@[simp] theorem koganA_succ_of_pos (h : ℝ) {k : ℕ} (hk : 0 < k) :
    koganA h (k + 1) = (koganA h k) ^ 2 + koganAlpha h (k + 1) * koganC h k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rfl

@[simp] theorem koganC_zero (h : ℝ) : koganC h 0 = 1 := rfl
@[simp] theorem koganC_one (h : ℝ) : koganC h 1 = 1 + h := rfl
@[simp] theorem koganC_succ_of_pos (h : ℝ) {k : ℕ} (hk : 0 < k) :
    koganC h (k + 1) = koganC h k * (1 + koganA h (k + 1) * h ^ (2 ^ k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rfl

/-- Normalized step-size majorant `ε_k = α_k h^{2^{k - 1} - 1}`. -/
noncomputable def koganEps (h : ℝ) (k : ℕ) : ℝ := koganAlpha h k * h ^ (2 ^ (k - 1) - 1)

theorem koganEps_apply (h : ℝ) (k : ℕ) :
    koganEps h k = koganAlpha h k * h ^ (2 ^ (k - 1) - 1) := rfl

/-- Normalized defect majorant `q_k = A_k h^{2^{k - 1}}`. -/
noncomputable def koganQ (h : ℝ) (k : ℕ) : ℝ := koganA h k * h ^ (2 ^ (k - 1))

/-- Partial-sum majorant `γ_k = ∑_{i=1}^k ε_i`. -/
noncomputable def koganGamma (h : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 k, koganEps h i

theorem koganGamma_def (h : ℝ) (k : ℕ) :
    koganGamma h k = ∑ i ∈ Finset.Icc 1 k, koganEps h i := rfl

@[simp] theorem koganGamma_zero (h : ℝ) : koganGamma h 0 = 0 := by
  simp [koganGamma_def]

theorem koganGamma_one (h : ℝ) : koganGamma h 1 = 1 := by
  simp [koganGamma_def, koganEps_apply]

@[simp] theorem koganGamma_succ (h : ℝ) (k : ℕ) :
    koganGamma h (k + 1) = koganGamma h k + koganEps h (k + 1) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [koganGamma_def, hIcc, Finset.sum_insert (by simp), add_comm, ← koganGamma_def]

/-- Majorizing multiplier `N_k = 1 + (1 / 2) * (1 + q_k)^2`. -/
noncomputable def koganN (h : ℝ) (k : ℕ) : ℝ := 1 + (1 / 2) * (1 + koganQ h k) ^ 2

private theorem koganSeqAux_nonneg {h : ℝ} (hh : 0 ≤ h) :
    ∀ k : ℕ, 0 ≤ koganAlpha h k ∧ 0 ≤ koganBeta h k ∧ 0 ≤ koganA h k ∧ 0 ≤ koganC h k
  | 0 => by simp
  | 1 => by simp; linarith
  | k + 2 => by
    obtain ⟨_, hβ, hA, hc⟩ := koganSeqAux_nonneg hh (k + 1)
    have hα' : 0 ≤ koganAlpha h (k + 2) := by
      rw [koganAlpha_succ_of_pos h (Nat.succ_pos k)]; exact mul_nonneg hc hβ
    have hβ' : 0 ≤ koganBeta h (k + 2) := by
      rw [koganBeta_succ_of_pos h (Nat.succ_pos k)]; positivity
    have hA' : 0 ≤ koganA h (k + 2) := by
      rw [koganA_succ_of_pos h (Nat.succ_pos k)]; positivity
    have hc' : 0 ≤ koganC h (k + 2) := by
      rw [koganC_succ_of_pos h (Nat.succ_pos k)]; positivity
    exact ⟨hα', hβ', hA', hc'⟩

/-- Nonnegativity of `koganAlpha` for `0 ≤ h`. -/
theorem koganAlpha_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ koganAlpha h k :=
  (koganSeqAux_nonneg hh k).1

/-- Nonnegativity of `koganBeta` for `0 ≤ h`. -/
theorem koganBeta_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ koganBeta h k :=
  (koganSeqAux_nonneg hh k).2.1

/-- Nonnegativity of `koganA` for `0 ≤ h`. -/
theorem koganA_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ koganA h k :=
  (koganSeqAux_nonneg hh k).2.2.1

/-- Nonnegativity of `koganC` for `0 ≤ h`. -/
theorem koganC_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ koganC h k :=
  (koganSeqAux_nonneg hh k).2.2.2

/-- Nonnegativity of `koganEps` for `0 ≤ h`. -/
theorem koganEps_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ koganEps h k :=
  mul_nonneg (koganAlpha_nonneg hh k) (pow_nonneg hh _)

/-- Nonnegativity of `koganQ` for `0 ≤ h`. -/
theorem koganQ_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ koganQ h k :=
  mul_nonneg (koganA_nonneg hh k) (pow_nonneg hh _)

/-- Nonnegativity of `koganGamma` for `0 ≤ h`. -/
theorem koganGamma_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ koganGamma h k :=
  Finset.sum_nonneg fun i _ ↦ koganEps_nonneg hh i

/-- Nonnegativity of `koganN` for all `h : ℝ`. -/
theorem koganN_nonneg (h : ℝ) (k : ℕ) : 0 ≤ koganN h k := by rw [koganN]; positivity

/-- Base value `q_1 = h`. -/
theorem koganQ_one (h : ℝ) : koganQ h 1 = h := by simp [koganQ]

/-- Base value `ε_1 = 1`. -/
theorem koganEps_one (h : ℝ) : koganEps h 1 = 1 := by simp [koganEps]

/-- Base value `ε_2 = h * (1 + h) / 2`. -/
theorem koganEps_two (h : ℝ) : koganEps h 2 = h * (1 + h) / 2 := by simp [koganEps]; ring

/-- Base value `N_1(h) = koganN h 1`. -/
theorem koganN_one (h : ℝ) : koganN h 1 = koganN1 h := by simp [koganN, koganQ_one, koganN1]; ring

/-! ## Recurrences and bounds for `q_k`, `N_k`, `ε_k`, and `γ_k` -/

private theorem pow_two_pred_sq (h : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (h ^ (2 ^ (m - 1))) ^ 2 = h ^ (2 ^ m) := by
  rw [← pow_mul, ← pow_succ]; congr 2; omega

/-- Recurrence `q_k = q_{k-1}^2 + c_{k-1} α_k h^{2^{k-1}}` for `2 ≤ k`. -/
theorem koganQ_eq_sq_add {h : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    koganQ h k =
      (koganQ h (k - 1)) ^ 2 + koganC h (k - 1) * koganAlpha h k * h ^ (2 ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [koganQ, Nat.add_sub_cancel]
  rw [koganA_succ_of_pos h hm, add_mul, mul_pow, pow_two_pred_sq h hm]
  ring

private theorem koganAlpha_add_two (h : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    koganAlpha h (m + 2) =
      (1 + koganQ h (m + 1)) * koganAlpha h (m + 1) *
        ((koganA h m) ^ 2 + (1 / 2) * (koganC h m * koganAlpha h (m + 1))) := by
  rw [koganAlpha_succ_of_pos h (Nat.succ_pos m), koganC_succ_of_pos h hm]
  have hq1 : koganA h (m + 1) * h ^ (2 ^ m) = koganQ h (m + 1) := by
    simp only [koganQ, Nat.add_sub_cancel]
  rw [hq1, koganBeta_succ_of_pos h hm]
  have hα1 : koganC h m * koganBeta h m = koganAlpha h (m + 1) :=
    (koganAlpha_succ_of_pos h hm).symm
  calc koganC h m * (1 + koganQ h (m + 1)) *
        ((koganA h m) ^ 2 * koganBeta h m + (1 / 2) * (koganAlpha h (m + 1)) ^ 2)
      = (1 + koganQ h (m + 1)) *
          ((koganA h m) ^ 2 * (koganC h m * koganBeta h m) +
            (1 / 2) * koganC h m * (koganAlpha h (m + 1)) ^ 2) := by ring
    _ = (1 + koganQ h (m + 1)) * koganAlpha h (m + 1) *
          ((koganA h m) ^ 2 + (1 / 2) * (koganC h m * koganAlpha h (m + 1))) := by
        rw [hα1]; ring

/-- Two-step polynomial recurrence for `q_k` (`3 ≤ k`). -/
theorem koganQ_step {h : ℝ} {k : ℕ} (hk : 3 ≤ k) :
    koganQ h k =
      (koganQ h (k - 1)) ^ 2 +
        (1 / 2) * (1 + koganQ h (k - 1)) ^ 2 *
          ((koganQ h (k - 1)) ^ 2 - (koganQ h (k - 2)) ^ 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hrec := koganQ_eq_sq_add (h := h) (k := m + 2) (by omega)
  have hprev := koganQ_eq_sq_add (h := h) (k := m + 1) (by omega)
  rw [show m + 2 - 1 = m + 1 by omega] at hrec ⊢
  rw [show m + 2 - 2 = m by omega]
  rw [show m + 1 - 1 = m by omega] at hprev
  have hpow : h ^ (2 ^ (m + 1)) = (h ^ (2 ^ m)) ^ 2 := by rw [← pow_mul, ← pow_succ]
  have hqmsq : (koganQ h m) ^ 2 = (koganA h m) ^ 2 * h ^ (2 ^ m) := by
    rw [koganQ, mul_pow, pow_two_pred_sq h hm]
  have hqsub : koganC h m * koganAlpha h (m + 1) * h ^ (2 ^ m) =
      koganQ h (m + 1) - (koganQ h m) ^ 2 := by linarith [hprev]
  have hq1 : koganA h (m + 1) * h ^ (2 ^ m) = koganQ h (m + 1) := by
    simp only [koganQ, Nat.add_sub_cancel]
  rw [hrec, koganC_succ_of_pos h hm, hq1, koganAlpha_add_two h hm, hpow]
  calc (koganQ h (m + 1)) ^ 2 +
        koganC h m * (1 + koganQ h (m + 1)) *
          ((1 + koganQ h (m + 1)) * koganAlpha h (m + 1) *
            ((koganA h m) ^ 2 + (1 / 2) * (koganC h m * koganAlpha h (m + 1)))) *
          (h ^ (2 ^ m)) ^ 2
      = (koganQ h (m + 1)) ^ 2 +
          (1 + koganQ h (m + 1)) ^ 2 *
            ((koganC h m * koganAlpha h (m + 1) * h ^ (2 ^ m)) *
              ((koganA h m) ^ 2 * h ^ (2 ^ m) +
                (1 / 2) * (koganC h m * koganAlpha h (m + 1) * h ^ (2 ^ m)))) := by ring
    _ = (koganQ h (m + 1)) ^ 2 +
          (1 / 2) * (1 + koganQ h (m + 1)) ^ 2 *
            ((koganQ h (m + 1)) ^ 2 - (koganQ h m) ^ 4) := by
        rw [hqsub, ← hqmsq]; ring

/-- Quadratic majorization inequality `q_k ≤ N_{k-1} * q_{k-1}^2` for `2 ≤ k`. -/
theorem koganQ_le_koganN_mul_sq {h : ℝ} (hh : 0 ≤ h) {k : ℕ} (hk : 2 ≤ k) :
    koganQ h k ≤ koganN h (k - 1) * (koganQ h (k - 1)) ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hq2 : koganQ h 2 = koganN1 h * h ^ 2 := by
      rw [koganQ, koganA_succ_of_pos h zero_lt_one, koganA_one,
        koganAlpha_succ_of_pos h zero_lt_one, koganBeta_one, koganC_one, koganN1,
        show (2 : ℕ) ^ (2 - 1) = 2 from by norm_num]
      ring
    rw [hq2, show (2 - 1 : ℕ) = 1 from rfl, koganN_one, koganQ_one]
  · rw [koganQ_step hk3, koganN]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (1 + koganQ h (k - 1)) ^ 2 := by positivity
    have hq4 : 0 ≤ (koganQ h (k - 2)) ^ 4 := pow_nonneg (koganQ_nonneg hh (k - 2)) 4
    nlinarith

/-- Joint invariant `N_k * q_k ≤ 1` for all `k ≥ 1` when `0 ≤ h ≤ a`. -/
theorem koganN_mul_koganQ_le_one {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    koganN h k * koganQ h k ≤ 1 := by
  induction k, hk using Nat.le_induction with
  | base => rw [koganN_one, koganQ_one]; exact koganN1_mul_le_one ha hh0 hha
  | succ k hk1 ih =>
    have hqk0 : 0 ≤ koganQ h k := koganQ_nonneg hh0 k
    have hqk1 : 0 ≤ koganQ h (k + 1) := koganQ_nonneg hh0 (k + 1)
    have h1 := koganQ_le_koganN_mul_sq hh0 (by omega : 2 ≤ k + 1)
    simp only [Nat.add_sub_cancel] at h1
    have hqstep : koganQ h (k + 1) ≤ koganQ h k := by nlinarith
    have hNstep : koganN h (k + 1) ≤ koganN h k := by simp only [koganN]; nlinarith
    calc koganN h (k + 1) * koganQ h (k + 1)
        ≤ koganN h k * koganQ h k := mul_le_mul hNstep hqstep hqk1 (koganN_nonneg h k)
      _ ≤ 1 := ih

/-- One-step decrease `q_{k+1} ≤ q_k` for `1 ≤ k` when `0 ≤ h ≤ a`. -/
theorem koganQ_antitone_step {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    koganQ h (k + 1) ≤ koganQ h k := by
  have h1 := koganQ_le_koganN_mul_sq hh0 (by omega : 2 ≤ k + 1)
  simp only [Nat.add_sub_cancel] at h1
  have hNq := koganN_mul_koganQ_le_one ha hh0 hha hk
  have hqk0 : 0 ≤ koganQ h k := koganQ_nonneg hh0 k
  nlinarith

/-- One-step decrease `N_{k+1} ≤ N_k` for `1 ≤ k` when `0 ≤ h ≤ a`. -/
theorem koganN_antitone_step {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    koganN h (k + 1) ≤ koganN h k := by
  have hq := koganQ_antitone_step ha hh0 hha hk
  have hqk0 : 0 ≤ koganQ h k := koganQ_nonneg hh0 k
  have hqk1 : 0 ≤ koganQ h (k + 1) := koganQ_nonneg hh0 (k + 1)
  simp only [koganN]; nlinarith

private theorem koganQ_antitone {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    koganQ h n ≤ koganQ h m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact (koganQ_antitone_step ha hh0 hha (hm.trans hmk)).trans ih

private theorem koganN_antitone {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    koganN h n ≤ koganN h m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact (koganN_antitone_step ha hh0 hha (hm.trans hmk)).trans ih

/-- Doubly-exponential decay bound `q_k ≤ (1 / N₁(h)) * (N₁(h) * h)^{2^{k-1}}` for `1 ≤ k`. -/
theorem koganQ_le_pow {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    koganQ h k ≤ (1 / koganN1 h) * (koganN1 h * h) ^ (2 ^ (k - 1)) := by
  have hN1_pos : 0 < koganN1 h := by linarith [koganN1_ge_three_halves hh0]
  have hN1_ne : koganN1 h ≠ 0 := hN1_pos.ne'
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, pow_one, koganQ_one]
    rw [← mul_assoc, one_div_mul_cancel hN1_ne, one_mul]
  | succ k hk1 ih =>
    have hstep := koganQ_le_koganN_mul_sq hh0 (by omega : 2 ≤ k + 1)
    simp only [Nat.add_sub_cancel] at hstep
    have hNle : koganN h k ≤ koganN1 h := by
      rw [← koganN_one h]; exact koganN_antitone ha hh0 hha le_rfl hk1
    have hqsq : (koganQ h k) ^ 2 ≤ ((1 / koganN1 h) * (koganN1 h * h) ^ (2 ^ (k - 1))) ^ 2 :=
      pow_le_pow_left₀ (koganQ_nonneg hh0 k) ih 2
    have hpow2 : ((koganN1 h * h) ^ (2 ^ (k - 1))) ^ 2 = (koganN1 h * h) ^ (2 ^ k) := by
      rw [← pow_mul, ← pow_succ]; congr 2; omega
    calc koganQ h (k + 1)
        ≤ koganN h k * (koganQ h k) ^ 2 := hstep
      _ ≤ koganN1 h * (koganQ h k) ^ 2 := mul_le_mul_of_nonneg_right hNle (sq_nonneg _)
      _ ≤ koganN1 h * ((1 / koganN1 h) * (koganN1 h * h) ^ (2 ^ (k - 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left hqsq hN1_pos.le
      _ = (1 / koganN1 h) * (koganN1 h * h) ^ (2 ^ k) := by
          rw [mul_pow, hpow2, one_div, inv_pow]; field_simp

/-- Exact recurrence `ε_n = (1 / 2) * ε_{n-1} * (1 + q_{n-1}) * (q_{n-1} + q_{n-2}^2)`
for `3 ≤ n`. -/
theorem koganEps_step {h : ℝ} {n : ℕ} (hn : 3 ≤ n) :
    koganEps h n =
      (1 / 2) * koganEps h (n - 1) * (1 + koganQ h (n - 1)) *
        (koganQ h (n - 1) + (koganQ h (n - 2)) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hprev := koganQ_eq_sq_add (h := h) (k := m + 1) (by omega)
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  rw [show m + 1 - 1 = m by omega] at hprev
  have hexp : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 2 ^ m := by
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']; omega
  have hpow : h ^ (2 ^ (m + 1) - 1) = h ^ (2 ^ m - 1) * h ^ (2 ^ m) := by rw [hexp, pow_add]
  have hqmsq : (koganQ h m) ^ 2 = (koganA h m) ^ 2 * h ^ (2 ^ m) := by
    rw [koganQ, mul_pow, pow_two_pred_sq h hm]
  have hqsub : koganC h m * koganAlpha h (m + 1) * h ^ (2 ^ m) =
      koganQ h (m + 1) - (koganQ h m) ^ 2 := by linarith [hprev]
  rw [koganEps, show m + 2 - 1 = m + 1 by omega, koganAlpha_add_two h hm, hpow]
  calc (1 + koganQ h (m + 1)) * koganAlpha h (m + 1) *
        ((koganA h m) ^ 2 + (1 / 2) * (koganC h m * koganAlpha h (m + 1))) *
        (h ^ (2 ^ m - 1) * h ^ (2 ^ m))
      = (1 + koganQ h (m + 1)) * (koganAlpha h (m + 1) * h ^ (2 ^ m - 1)) *
          ((koganA h m) ^ 2 * h ^ (2 ^ m) +
            (1 / 2) * (koganC h m * koganAlpha h (m + 1) * h ^ (2 ^ m))) := by ring
    _ = (1 + koganQ h (m + 1)) * koganEps h (m + 1) *
          ((koganQ h m) ^ 2 + (1 / 2) * (koganQ h (m + 1) - (koganQ h m) ^ 2)) := by
        rw [← hqmsq, ← hqsub]; rfl
    _ = (1 / 2) * koganEps h (m + 1) * (1 + koganQ h (m + 1)) *
          (koganQ h (m + 1) + (koganQ h m) ^ 2) := by ring

/-- One-step bound `ε_n ≤ M(h) * q_{n-2}^2 * ε_{n-1}` for `3 ≤ n`. -/
theorem koganEps_le_koganM {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {n : ℕ} (hn : 3 ≤ n) :
    koganEps h n ≤ koganM h * (koganQ h (n - 2)) ^ 2 * koganEps h (n - 1) := by
  have hstep := koganEps_step (h := h) hn
  have hqstep : koganQ h (n - 1) ≤ koganN h (n - 2) * (koganQ h (n - 2)) ^ 2 := by
    have h1 := koganQ_le_koganN_mul_sq hh0 (by omega : 2 ≤ n - 1)
    rwa [show n - 1 - 1 = n - 2 by omega] at h1
  have hNle : koganN h (n - 2) ≤ koganN1 h := by
    rw [← koganN_one h]; exact koganN_antitone ha hh0 hha le_rfl (by omega)
  have hqle : koganQ h (n - 1) ≤ h := by
    calc koganQ h (n - 1) ≤ koganQ h 1 := koganQ_antitone ha hh0 hha le_rfl (by omega)
      _ = h := koganQ_one h
  have hε0 : 0 ≤ koganEps h (n - 1) := koganEps_nonneg hh0 (n - 1)
  have hq1_0 : 0 ≤ koganQ h (n - 1) := koganQ_nonneg hh0 (n - 1)
  have hq2_sq : 0 ≤ (koganQ h (n - 2)) ^ 2 := sq_nonneg _
  have hsum : koganQ h (n - 1) + (koganQ h (n - 2)) ^ 2 ≤
      (1 + koganN1 h) * (koganQ h (n - 2)) ^ 2 := by nlinarith
  have hmul : (1 + koganQ h (n - 1)) * (koganQ h (n - 1) + (koganQ h (n - 2)) ^ 2) ≤
      (1 + h) * ((1 + koganN1 h) * (koganQ h (n - 2)) ^ 2) :=
    mul_le_mul (by linarith) hsum (by positivity) (by linarith)
  rw [hstep, koganM]; nlinarith

/-- Explicit upper bound on `ε_n` for `2 ≤ n`. -/
theorem koganEps_le_bound {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    koganEps h n ≤
      (koganS h) ^ (n - 2) * (h * (1 + h) / 2) * (koganN1 h * h) ^ (2 ^ (n - 1) - 2) := by
  induction n, hn using Nat.le_induction with
  | base => simp [koganEps_two]
  | succ n hn2 ih =>
    have hM := koganEps_le_koganM ha hh0 hha (by omega : 3 ≤ n + 1)
    simp only [Nat.add_sub_cancel] at hM ⊢
    rw [show n + 1 - 2 = n - 1 by omega] at hM ⊢
    have hq := koganQ_le_pow ha hh0 hha (by omega : 1 ≤ n - 1)
    have hN1_pos : 0 < koganN1 h := by linarith [koganN1_ge_three_halves hh0]
    have hqsq : (koganQ h (n - 1)) ^ 2 ≤
        (1 / (koganN1 h) ^ 2) * (koganN1 h * h) ^ (2 ^ (n - 1)) := by
      have hsq := pow_le_pow_left₀ (koganQ_nonneg hh0 (n - 1)) hq 2
      rw [mul_pow, ← pow_mul, ← pow_succ, show n - 1 - 1 + 1 = n - 1 by omega] at hsq
      simpa [one_div, inv_pow] using hsq
    have hM0 : 0 ≤ koganM h := by rw [koganM]; positivity
    have hNh0 : 0 ≤ koganN1 h * h := mul_nonneg hN1_pos.le hh0
    have hMq : koganM h * (koganQ h (n - 1)) ^ 2 ≤
        koganS h * (koganN1 h * h) ^ (2 ^ (n - 1)) := by
      calc koganM h * (koganQ h (n - 1)) ^ 2
          ≤ koganM h * ((1 / (koganN1 h) ^ 2) * (koganN1 h * h) ^ (2 ^ (n - 1))) :=
            mul_le_mul_of_nonneg_left hqsq hM0
        _ = (koganM h / (koganN1 h) ^ 2) * (koganN1 h * h) ^ (2 ^ (n - 1)) := by ring
        _ ≤ koganS h * (koganN1 h * h) ^ (2 ^ (n - 1)) :=
            mul_le_mul_of_nonneg_right (koganM_div_koganN1_sq_lt_koganS hh0).le
              (pow_nonneg hNh0 _)
    have hexpS : (n - 2) + 1 = n - 1 := by omega
    have hexpNh : 2 ^ (n - 1) + (2 ^ (n - 1) - 2) = 2 ^ n - 2 := by
      have hp2 : 2 ≤ 2 ^ (n - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsucc : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      omega
    calc koganEps h (n + 1)
        ≤ koganM h * (koganQ h (n - 1)) ^ 2 * koganEps h n := hM
      _ ≤ (koganS h * (koganN1 h * h) ^ (2 ^ (n - 1))) *
            ((koganS h) ^ (n - 2) * (h * (1 + h) / 2) *
              (koganN1 h * h) ^ (2 ^ (n - 1) - 2)) :=
          mul_le_mul hMq ih (koganEps_nonneg hh0 n)
            (mul_nonneg (koganS_pos hh0).le (pow_nonneg hNh0 _))
      _ = (koganS h) ^ ((n - 2) + 1) * (h * (1 + h) / 2) *
            (koganN1 h * h) ^ (2 ^ (n - 1) + (2 ^ (n - 1) - 2)) := by
          rw [pow_succ', pow_add]; ring
      _ = (koganS h) ^ (n - 1) * (h * (1 + h) / 2) * (koganN1 h * h) ^ (2 ^ n - 2) := by
          rw [hexpS, hexpNh]

private theorem two_mul_le_two_pow_succ_sub_two (j : ℕ) : 2 * j ≤ 2 ^ (j + 1) - 2 := by
  have hj : j + 1 ≤ 2 ^ j := by
    induction j with
    | zero => norm_num
    | succ m ih => have := Nat.one_le_two_pow (n := m); rw [pow_succ']; omega
  rw [pow_succ]; omega

private theorem sum_range_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, r ^ j ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.mpr hr1)]
  have hgeom := geom_sum_mul r m
  have hrpow : 0 ≤ r ^ m := pow_nonneg hr0 m
  nlinarith

private theorem sum_Icc_pow_shift (r : ℝ) (a b : ℕ) :
    ∑ i ∈ Finset.Icc a b, r ^ (i - a) = ∑ j ∈ Finset.range (b + 1 - a), r ^ j := by
  have hico : Finset.Icc a b = Finset.Ico a (b + 1) := (Finset.Ico_succ_right_eq_Icc a b).symm
  rw [hico, Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]

/-- Uniform upper bound `γ_k ≤ (2 - a - a^2) / (2 * (1 - a - a^2))` for all `k`. -/
theorem koganGamma_le_radiusFactor {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) (k : ℕ) : koganGamma h k ≤ koganRadiusFactor a := by
  have h1lt : 1 < koganRadiusFactor a := one_lt_koganRadiusFactor ha
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    simp [koganGamma]; linarith
  · simp [koganGamma, koganEps_one, h1lt.le]
  · obtain rfl := koganRoot_eq_of_cubic_eq_zero ha
    have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [koganGamma, hIcc, Finset.sum_insert (by simp), koganEps_one]
    set r : ℝ := koganS h * (koganN1 h * h) ^ 2
    have hNh0 : 0 ≤ koganN1 h * h :=
      mul_nonneg (by linarith [koganN1_ge_three_halves hh0]) hh0
    have hNh1 : koganN1 h * h ≤ 1 := koganN1_mul_le_one koganRoot_spec hh0 hha
    have hr0 : 0 ≤ r := mul_nonneg (koganS_pos hh0).le (sq_nonneg _)
    have hra : r ≤ koganRoot * (1 + koganRoot) :=
      koganS_mul_koganN1_mul_sq_le koganRoot_spec hh0 hha
    have hsubpos : 0 < 1 - koganRoot * (1 + koganRoot) := by
      linarith [one_sub_koganRoot_sub_sq_pos]
    have hterm : ∀ i ∈ Finset.Icc 2 k, koganEps h i ≤ (h * (1 + h) / 2) * r ^ (i - 2) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hbd := koganEps_le_bound koganRoot_spec hh0 hha hi.1
      have hexp : 2 * (i - 2) ≤ 2 ^ (i - 1) - 2 := by
        simpa [show i - 2 + 1 = i - 1 by omega] using two_mul_le_two_pow_succ_sub_two (i - 2)
      have hpow : (koganN1 h * h) ^ (2 ^ (i - 1) - 2) ≤ ((koganN1 h * h) ^ 2) ^ (i - 2) := by
        rw [← pow_mul]; exact pow_le_pow_of_le_one hNh0 hNh1 hexp
      have hc0 : 0 ≤ h * (1 + h) / 2 := by positivity
      calc koganEps h i
          ≤ (koganS h) ^ (i - 2) * (h * (1 + h) / 2) * (koganN1 h * h) ^ (2 ^ (i - 1) - 2) := hbd
        _ ≤ (koganS h) ^ (i - 2) * (h * (1 + h) / 2) * ((koganN1 h * h) ^ 2) ^ (i - 2) :=
            mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (pow_nonneg (koganS_pos hh0).le _) hc0)
        _ = (h * (1 + h) / 2) * r ^ (i - 2) := by simp only [r, mul_pow]; ring
    have hsum1 : ∑ i ∈ Finset.Icc 2 k, koganEps h i ≤
        (h * (1 + h) / 2) * ∑ j ∈ Finset.range (k - 1), r ^ j := by
      calc ∑ i ∈ Finset.Icc 2 k, koganEps h i
          ≤ ∑ i ∈ Finset.Icc 2 k, (h * (1 + h) / 2) * r ^ (i - 2) := Finset.sum_le_sum hterm
        _ = (h * (1 + h) / 2) * ∑ i ∈ Finset.Icc 2 k, r ^ (i - 2) := by rw [← Finset.mul_sum]
        _ = (h * (1 + h) / 2) * ∑ j ∈ Finset.range (k - 1), r ^ j := by
            rw [sum_Icc_pow_shift, show k + 1 - 2 = k - 1 by omega]
    have hsum2 : ∑ i ∈ Finset.Icc 2 k, koganEps h i ≤
        (koganRoot * (1 + koganRoot) / 2) / (1 - koganRoot - koganRoot ^ 2) := by
      have hgeom := sum_range_pow_le hr0 (by linarith) (k - 1)
      have ha0 : 0 ≤ koganRoot := koganRoot_pos.le
      have hca : h * (1 + h) / 2 ≤ koganRoot * (1 + koganRoot) / 2 := by nlinarith
      have hden : 1 / (1 - r) ≤ 1 / (1 - koganRoot - koganRoot ^ 2) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      calc ∑ i ∈ Finset.Icc 2 k, koganEps h i
          ≤ (h * (1 + h) / 2) * (1 / (1 - r)) :=
            hsum1.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
        _ ≤ (koganRoot * (1 + koganRoot) / 2) * (1 / (1 - koganRoot - koganRoot ^ 2)) :=
            mul_le_mul hca hden (div_nonneg zero_le_one (by linarith)) (by linarith [koganRoot_pos])
        _ = (koganRoot * (1 + koganRoot) / 2) / (1 - koganRoot - koganRoot ^ 2) := by ring
    have hrad : 1 + (koganRoot * (1 + koganRoot) / 2) / (1 - koganRoot - koganRoot ^ 2) =
        koganRadiusFactor koganRoot := by
      have hne : 1 - koganRoot - koganRoot ^ 2 ≠ 0 := one_sub_koganRoot_sub_sq_pos.ne'
      rw [koganRadiusFactor]; field_simp; ring
    linarith [hsum2, hrad]

/-- Tail-sum bound for `∑ k ∈ Finset.Icc (n + 1) (n + p), ε_k` (`1 ≤ n`). -/
theorem sum_koganEps_Icc_le {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ∑ k ∈ Finset.Icc (n + 1) (n + p), koganEps h k ≤
      (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
        (koganN1 h * h) ^ (2 ^ n - 2) := by
  have hS0 : 0 ≤ koganS h := (koganS_pos hh0).le
  have hNh0 : 0 ≤ koganN1 h * h :=
    mul_nonneg (by linarith [koganN1_ge_three_halves hh0]) hh0
  have hNh1 : koganN1 h * h ≤ 1 := koganN1_mul_le_one ha hh0 hha
  set C : ℝ := (h * (1 + h) / 2) * (koganS h) ^ (n - 1) * (koganN1 h * h) ^ (2 ^ n - 2)
  have hterm : ∀ k ∈ Finset.Icc (n + 1) (n + p),
      koganEps h k ≤ C * (koganS h) ^ (k - (n + 1)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hbd := koganEps_le_bound ha hh0 hha (by omega : 2 ≤ k)
    have hexpS : k - 2 = (n - 1) + (k - (n + 1)) := by omega
    have hexpNh : 2 ^ n - 2 ≤ 2 ^ (k - 1) - 2 := by
      have hpow : 2 ^ n ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpowNh : (koganN1 h * h) ^ (2 ^ (k - 1) - 2) ≤ (koganN1 h * h) ^ (2 ^ n - 2) :=
      pow_le_pow_of_le_one hNh0 hNh1 hexpNh
    calc koganEps h k
        ≤ (koganS h) ^ (k - 2) * (h * (1 + h) / 2) * (koganN1 h * h) ^ (2 ^ (k - 1) - 2) := hbd
      _ ≤ (koganS h) ^ (k - 2) * (h * (1 + h) / 2) * (koganN1 h * h) ^ (2 ^ n - 2) :=
          mul_le_mul_of_nonneg_left hpowNh (by positivity)
      _ = C * (koganS h) ^ (k - (n + 1)) := by rw [hexpS, pow_add]; simp only [C]; ring
  have hsum : ∑ k ∈ Finset.Icc (n + 1) (n + p), koganEps h k ≤
      C * ∑ j ∈ Finset.range p, (koganS h) ^ j := by
    calc ∑ k ∈ Finset.Icc (n + 1) (n + p), koganEps h k
        ≤ ∑ k ∈ Finset.Icc (n + 1) (n + p), C * (koganS h) ^ (k - (n + 1)) :=
          Finset.sum_le_sum hterm
      _ = C * ∑ k ∈ Finset.Icc (n + 1) (n + p), (koganS h) ^ (k - (n + 1)) := by
          rw [← Finset.mul_sum]
      _ = C * ∑ j ∈ Finset.range p, (koganS h) ^ j := by
          rw [sum_Icc_pow_shift, show n + p + 1 - (n + 1) = p by omega]
  have hgeom := sum_range_pow_le hS0 (koganS_lt_one h) p
  calc ∑ k ∈ Finset.Icc (n + 1) (n + p), koganEps h k
      ≤ C * (1 / (1 - koganS h)) := hsum.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
          (koganN1 h * h) ^ (2 ^ n - 2) := by simp only [C]; ring

/-- Stepwise monotonicity `c_k ≤ c_{k+1}` of `koganC` for `0 ≤ h`. -/
theorem koganC_le_succ {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : koganC h k ≤ koganC h (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [koganC_zero, koganC_one, hh]
  · rw [koganC_succ_of_pos h hk]
    have hq : 0 ≤ koganA h (k + 1) * h ^ (2 ^ k) :=
      mul_nonneg (koganA_nonneg hh (k + 1)) (pow_nonneg hh _)
    nlinarith [koganC_nonneg hh k]

/-- Lower bound `1 + h ≤ c_k` for all `k ≥ 1` when `0 ≤ h`. -/
theorem one_add_le_koganC {h : ℝ} (hh : 0 ≤ h) {k : ℕ} (hk : 1 ≤ k) : 1 + h ≤ koganC h k := by
  induction k, hk using Nat.le_induction with
  | base => simp [koganC_one]
  | succ k hk1 ih => exact ih.trans (koganC_le_succ hh k)

/-- Residual coefficient bound `β_n h^{2^n - 1} ≤ h^2 ε_n + (1 / 2) h ε_n^2` for `2 ≤ n`. -/
theorem koganBeta_mul_pow_le {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    koganBeta h n * h ^ (2 ^ n - 1) ≤
      h ^ 2 * koganEps h n + (1 / 2) * h * (koganEps h n) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hβ := koganBeta_succ_of_pos h (by omega : 0 < m + 1)
  have hα := koganAlpha_succ_of_pos h (by omega : 0 < m + 1)
  have hexp : 2 ^ (m + 2) - 1 = 2 ^ m * 2 + (2 ^ (m + 1) - 1) := by
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hp1 : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
    have hp2 : 2 ^ (m + 2) = 2 ^ m * 4 := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, hp1]
      omega
    omega
  have hexp2 : 2 ^ (m + 2) - 1 = 2 * (2 ^ (m + 1) - 1) + 1 := by
    have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hp2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
    omega
  have hc1 : 1 ≤ koganC h (m + 1) := by linarith [one_add_le_koganC hh0 (by omega : 1 ≤ m + 1)]
  have hq_le : koganQ h (m + 1) ≤ h := by
    calc koganQ h (m + 1) ≤ koganQ h 1 := koganQ_antitone ha hh0 hha le_rfl (by omega)
      _ = h := koganQ_one h
  have hq_nn : 0 ≤ koganQ h (m + 1) := koganQ_nonneg hh0 (m + 1)
  have hε_nn : 0 ≤ koganEps h (m + 2) := koganEps_nonneg hh0 (m + 2)
  have hterm1 : (koganA h (m + 1)) ^ 2 * koganBeta h (m + 1) * h ^ (2 ^ (m + 2) - 1) ≤
      h ^ 2 * koganEps h (m + 2) := by
    have hpow : h ^ (2 ^ (m + 2) - 1) = (h ^ (2 ^ m)) ^ 2 * h ^ (2 ^ (m + 1) - 1) := by
      rw [hexp, pow_add, ← pow_mul]
    have hq_eq : (koganA h (m + 1) * h ^ (2 ^ m)) ^ 2 = (koganQ h (m + 1)) ^ 2 := by
      simp only [koganQ, Nat.add_sub_cancel]
    have hβ_le : koganBeta h (m + 1) ≤ koganAlpha h (m + 2) := by
      have hβ0 : 0 ≤ koganBeta h (m + 1) := koganBeta_nonneg hh0 (m + 1)
      rw [hα]; nlinarith
    have hqsq : (koganQ h (m + 1)) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hq_nn hq_le 2
    calc (koganA h (m + 1)) ^ 2 * koganBeta h (m + 1) * h ^ (2 ^ (m + 2) - 1)
        = (koganA h (m + 1) * h ^ (2 ^ m)) ^ 2 *
            (koganBeta h (m + 1) * h ^ (2 ^ (m + 1) - 1)) := by rw [hpow]; ring
      _ = (koganQ h (m + 1)) ^ 2 * (koganBeta h (m + 1) * h ^ (2 ^ (m + 1) - 1)) := by rw [hq_eq]
      _ ≤ h ^ 2 * (koganAlpha h (m + 2) * h ^ (2 ^ (m + 1) - 1)) :=
          mul_le_mul hqsq (mul_le_mul_of_nonneg_right hβ_le (pow_nonneg hh0 _))
            (mul_nonneg (koganBeta_nonneg hh0 (m + 1)) (pow_nonneg hh0 _)) (sq_nonneg h)
      _ = h ^ 2 * koganEps h (m + 2) := by simp [koganEps]
  have hterm2 : (1 / 2) * (koganAlpha h (m + 2)) ^ 2 * h ^ (2 ^ (m + 2) - 1) =
      (1 / 2) * h * (koganEps h (m + 2)) ^ 2 := by
    have hsub : m + 2 - 1 = m + 1 := by omega
    simp only [koganEps, hsub]
    rw [hexp2, pow_add, pow_one, mul_pow, ← pow_mul,
      show 2 * (2 ^ (m + 1) - 1) = (2 ^ (m + 1) - 1) * 2 by ring]
    ring
  rw [hβ, add_mul]
  linarith

/-- Convergence `ε_n → 0` as `n → ∞` when `0 ≤ h ≤ a`. -/
theorem tendsto_koganEps_zero {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) :
    Filter.Tendsto (koganEps h) Filter.atTop (nhds 0) := by
  have hS0 : 0 ≤ koganS h := (koganS_pos hh0).le
  have hS1 : koganS h < 1 := koganS_lt_one h
  have hNh0 : 0 ≤ koganN1 h * h :=
    mul_nonneg (by linarith [koganN1_ge_three_halves hh0]) hh0
  have hNh1 : koganN1 h * h ≤ 1 := koganN1_mul_le_one ha hh0 hha
  let C : ℝ := h * (1 + h) / 2
  have hC0 : 0 ≤ C := by positivity
  have hpow : Filter.Tendsto (fun n : ℕ ↦ C * (koganS h) ^ (n - 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ C * (koganS h) ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hS0 hS1).const_mul C
    simpa [Function.comp_def] using h1.comp (Filter.tendsto_sub_atTop_nat 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Filter.Eventually.of_forall fun n ↦ koganEps_nonneg hh0 n) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hbd := koganEps_le_bound ha hh0 hha hn
  have hpow_le : (koganN1 h * h) ^ (2 ^ (n - 1) - 2) ≤ 1 := pow_le_one₀ hNh0 hNh1
  calc koganEps h n
      ≤ (koganS h) ^ (n - 2) * C * (koganN1 h * h) ^ (2 ^ (n - 1) - 2) := hbd
    _ ≤ (koganS h) ^ (n - 2) * C * 1 :=
        mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (pow_nonneg hS0 _) hC0)
    _ = C * (koganS h) ^ (n - 2) := by ring

/-- Convergence of the Theorem 1 error bound `(h(1+h)/2) (S^{n-1}/(1-S)) (N₁ h)^{2^n-2} C`
to `0`. -/
theorem tendsto_koganErrorBound_zero {a h : ℝ} (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) {C : ℝ} (hC : 0 ≤ C) :
    Filter.Tendsto
      (fun n : ℕ ↦ (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
        (koganN1 h * h) ^ (2 ^ n - 2) * C)
      Filter.atTop (nhds 0) := by
  have hS0 : 0 ≤ koganS h := (koganS_pos hh0).le
  have hS1 : koganS h < 1 := koganS_lt_one h
  have h1S : 0 < 1 - koganS h := sub_pos.mpr hS1
  have hNh0 : 0 ≤ koganN1 h * h :=
    mul_nonneg (by linarith [koganN1_ge_three_halves hh0]) hh0
  have hNh1 : koganN1 h * h ≤ 1 := koganN1_mul_le_one ha hh0 hha
  let K₀ : ℝ := (h * (1 + h) / 2) * (1 / (1 - koganS h)) * C
  have hK₀ : 0 ≤ K₀ := by positivity
  have hpow : Filter.Tendsto (fun n : ℕ ↦ K₀ * (koganS h) ^ (n - 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ K₀ * (koganS h) ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hS0 hS1).const_mul K₀
    simpa [Function.comp_def] using h1.comp (Filter.tendsto_sub_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have hpow_le : (koganN1 h * h) ^ (2 ^ n - 2) ≤ 1 := pow_le_one₀ hNh0 hNh1
  have hpre : 0 ≤ (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) := by positivity
  calc (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
        (koganN1 h * h) ^ (2 ^ n - 2) * C
      ≤ (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) * 1 * C := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hpre) hC
    _ = K₀ * (koganS h) ^ (n - 1) := by simp only [K₀]; ring

end Papers.arxiv_2105_05740

