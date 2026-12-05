module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cohen, Guillaume Thiran, Homa
   Esfahanizadeh, Muriel Médard, "Stream Distributed Coded Computing", arXiv:2103.01921 (v1),
   https://arxiv.org/abs/2103.01921. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Load Splitting for Heterogeneous Stream Coded Computing

Formalization of Section 4.1 and Appendices B–C of Cohen, Thiran, Esfahanizadeh, and Médard,
*Stream Distributed Coded Computing* (`arXiv:2103.01921v1`), under standard Lean axioms.

## Main declarations

- **Delay model & objective**: `workerCompDelayTerm`, `avgCompDelay`, `avgCommDelay`,
  `avgExecDelay`, `termObj`, `splitObj`, `splitObjNoComm`, `IsSplitFeasible`,
  `avgExecDelay_eq_splitObj`, `isMinOn_avgExecDelay_iff_splitObj`.
- **Strict convexity & uniqueness**: `hasDerivAt_queuingTerm`, `hasDerivAt_queuingTerm_deriv`,
  `strictConvexOn_Iio_queuingTerm`, `strictConvexOn_Ico_queuingTerm`, `strictConvexOn_Iio_termObj`,
  `convexOn_splitObj`, `splitObj_convexCombo_lt`, `strictConvexOn_splitObj_univ`,
  `eqOn_of_isMinOn_splitObj`, `eq_of_isMinOn_splitObj`, `termObj_sub_sub_deriv_mul`.
- **Water-filling & KKT**: `optSplitCoord`, `optSplitSum`, `optSplitThreshold`,
  `optSplitCoord_eq_ite_threshold`, `monotone_optSplitSum`, `strictMonoOn_optSplitSum`,
  `continuous_optSplitSum`, `tendsto_optSplitSum_atBot`, `tendsto_optSplitSum_atTop`,
  `exists_optSplitSum_eq_one`, `existsUnique_optSplitSum_eq_one`, `splitLagrangian`,
  `hasDerivAt_splitLagrangian_coord`, `optSplitMultiplierDual`, `kkt_of_optSplitCoord`,
  `isMinOn_optSplitCoord_of_sum_eq_one`, `existsUnique_min_splitObj`.
- **M/M/1 & zero-communication limit**: `optSplitCoord_mm1`, `optSplitNoCommCoord`,
  `optSplitNoCommSum`, `optSplitNoCommThreshold`, `exists_optSplitNoCommSum_eq_one`,
  `isMinOn_optSplitNoCommCoord_of_sum_eq_one`, `existsUnique_min_splitObjNoComm`,
  `tendsto_optSplitCoord_atTop_rComm`, `optSplitMultiplier_sub_noComm_le`,
  `tendsto_optSplit_noComm`.
- **Repaired M/M/1 prefix theorem & counterexamples**: `mm1Threshold`,
  `strictAntiOn_mm1Threshold`, `etaPrefix`, `optSplitNoComm_mm1_repaired_general`,
  `optSplitNoComm_mm1_repaired_const`, `isMinOn_of_mm1_cutoff`,
  `counterexample_heterogeneous_phiLo`, `counterexample_missing_pStar_eq_P`,
  `counterexample_sum_phiLo_eq_one`, `counterexample_negative_denom_cutoff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2103.01921v1`, Sec. 4.1, App. B–C):
`\eqref{equ:Dexe}`, `` (`workerCompDelayTerm` through
`isMinOn_avgExecDelay_iff_splitObj`, with $\phi_p < r_p^{\mathrm{comp}}$ as in App. B);
`` (`hasDerivAt_queuingTerm` through `eqOn_of_isMinOn_splitObj`);
``, ``
(``, `optSplitCoord` through `existsUnique_min_splitObj`); Sec. 4.1 Example
& `` (`optSplitCoord_mm1` through `tendsto_optSplit_noComm`);
`` & ``
(`optSplitNoComm_mm1_repaired_general`, `optSplitNoComm_mm1_repaired_const`,
`isMinOn_of_mm1_cutoff`).

## Formalization Notes

In `arXiv:2103.01921v1`, `` (and its proof) has four
discrepancies: (1) heterogeneous $\underline{\phi}_p$ violates monotonicity of
$r_p^{\mathrm{comp}} / (r_p^{\mathrm{comp}} - \underline{\phi}_p)^2$
(`counterexample_heterogeneous_phiLo`); (2) missing boundary $p^* = P$
(`counterexample_missing_pStar_eq_P`); (3) $\sum_p \underline{\phi}_p = 1$ boundary
(`counterexample_sum_phiLo_eq_one`); (4) nonpositive denominator of $\eta(p^+)$
(`counterexample_negative_denom_cutoff`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2103_01921

/-! ### Delay terms and optimization objective -/

/-- Pollaczek–Khinchin worker computation delay term. -/
noncomputable def workerCompDelayTerm (rComp a φ lam : ℝ) : ℝ :=
  (a * φ / (rComp - φ) + 1 / rComp) / lam
lemma workerCompDelayTerm_def (rComp a φ lam : ℝ) :
    workerCompDelayTerm rComp a φ lam = (a * φ / (rComp - φ) + 1 / rComp) / lam := rfl
/-- Average job computation delay across workers in `s`, normalized by `s.card`. -/
noncomputable def avgCompDelay {ι : Type*} (s : Finset ι) (rComp a : ι → ℝ) (lam : ℝ)
    (φ : ι → ℝ) : ℝ := (∑ p ∈ s, φ p * workerCompDelayTerm (rComp p) (a p) (φ p) lam) / s.card
lemma avgCompDelay_def {ι : Type*} (s : Finset ι) (rComp a : ι → ℝ) (lam : ℝ) (φ : ι → ℝ) :
    avgCompDelay s rComp a lam φ =
      (∑ p ∈ s, φ p * workerCompDelayTerm (rComp p) (a p) (φ p) lam) / s.card := rfl
/-- Average job communication delay across workers in `s`, normalized by `s.card`. -/
noncomputable def avgCommDelay {ι : Type*} (s : Finset ι) (rComm : ι → ℝ) (lam : ℝ)
    (φ : ι → ℝ) : ℝ := (∑ p ∈ s, φ p / (lam * rComm p)) / s.card
lemma avgCommDelay_def {ι : Type*} (s : Finset ι) (rComm : ι → ℝ) (lam : ℝ) (φ : ι → ℝ) :
    avgCommDelay s rComm lam φ = (∑ p ∈ s, φ p / (lam * rComm p)) / s.card := rfl
/-- Average execution delay $D_{\mathrm{comp}} + D_{\mathrm{comm}} + E[T_{\mathrm{enc}}] +
E[T_{\mathrm{dec}}]$. -/
noncomputable def avgExecDelay {ι : Type*} (s : Finset ι) (rComp rComm a : ι → ℝ)
    (lam tEnc tDec : ℝ) (φ : ι → ℝ) : ℝ :=
  avgCompDelay s rComp a lam φ + avgCommDelay s rComm lam φ + tEnc + tDec
lemma avgExecDelay_def {ι : Type*} (s : Finset ι) (rComp rComm a : ι → ℝ)
    (lam tEnc tDec : ℝ) (φ : ι → ℝ) : avgExecDelay s rComp rComm a lam tEnc tDec φ =
      avgCompDelay s rComp a lam φ + avgCommDelay s rComm lam φ + tEnc + tDec := rfl
/-- Per-worker objective summand $a \phi^2 / (r - \phi) + b \phi$. -/
noncomputable def termObj (a b r φ : ℝ) : ℝ := a * φ ^ 2 / (r - φ) + b * φ
lemma termObj_def (a b r φ : ℝ) : termObj a b r φ = a * φ ^ 2 / (r - φ) + b * φ := rfl
/-- Total convex optimization objective with communication delay. -/
noncomputable def splitObj {ι : Type*} (s : Finset ι) (rComp rComm a φ : ι → ℝ) : ℝ :=
  ∑ p ∈ s, termObj (a p) (1 / rComp p + 1 / rComm p) (rComp p) (φ p)
lemma splitObj_def {ι : Type*} (s : Finset ι) (rComp rComm a φ : ι → ℝ) : splitObj s rComp
    rComm a φ = ∑ p ∈ s, termObj (a p) (1 / rComp p + 1 / rComm p) (rComp p) (φ p) := rfl
/-- Zero-communication limit of the load-splitting objective. -/
noncomputable def splitObjNoComm {ι : Type*} (s : Finset ι) (rComp a φ : ι → ℝ) : ℝ :=
  ∑ p ∈ s, termObj (a p) (1 / rComp p) (rComp p) (φ p)
lemma splitObjNoComm_def {ι : Type*} (s : Finset ι) (rComp a φ : ι → ℝ) :
    splitObjNoComm s rComp a φ = ∑ p ∈ s, termObj (a p) (1 / rComp p) (rComp p) (φ p) := rfl
/-- Feasible load split on `s`: $\underline{\phi}_p \le \phi_p < r_p^{\mathrm{comp}}$ and
$\sum_{p \in s} \phi_p = 1$. -/
def IsSplitFeasible {ι : Type*} (s : Finset ι) (rComp φLo φ : ι → ℝ) : Prop :=
  (∀ p ∈ s, φLo p ≤ φ p ∧ φ p < rComp p) ∧ ∑ p ∈ s, φ p = 1
lemma isSplitFeasible_def {ι : Type*} (s : Finset ι) (rComp φLo φ : ι → ℝ) : IsSplitFeasible s
    rComp φLo φ ↔ (∀ p ∈ s, φLo p ≤ φ p ∧ φ p < rComp p) ∧ ∑ p ∈ s, φ p = 1 := Iff.rfl

private lemma isSplitFeasible_congr_eqOn {ι : Type*} {s : Finset ι} {rComp φLo φ ψ : ι → ℝ}
    (h : Set.EqOn φ ψ s) (hφ : IsSplitFeasible s rComp φLo φ) :
    IsSplitFeasible s rComp φLo ψ :=
  ⟨fun _ hp => h hp ▸ hφ.1 _ hp, (Finset.sum_congr rfl fun _ hp => (h hp).symm).trans hφ.2⟩

private lemma convex_lt_coord_set {ι : Type*} (s : Finset ι) (rComp : ι → ℝ) :
    Convex ℝ {φ : ι → ℝ | ∀ p ∈ s, φ p < rComp p} := fun φ₁ h₁ φ₂ h₂ t₁ t₂ ht₁ ht₂ ht₁₂ p hp => by
  have hlt : t₁ * φ₁ p + t₂ * φ₂ p < t₁ * rComp p + t₂ * rComp p := by
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · rw [zero_add] at ht₁₂; subst ht₁₂; simpa using h₂ p hp
    · rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
      · rw [add_zero] at ht₁₂; subst ht₁₂; simpa using h₁ p hp
      · exact add_lt_add (mul_lt_mul_of_pos_left (h₁ p hp) ht₁_pos)
          (mul_lt_mul_of_pos_left (h₂ p hp) ht₂_pos)
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_mul, ht₁₂] using hlt

lemma convex_isSplitFeasible {ι : Type*} (s : Finset ι) (rComp φLo : ι → ℝ) :
    Convex ℝ {φ | IsSplitFeasible s rComp φLo φ} := by
  rintro φ₁ ⟨h₁, hs₁⟩ φ₂ ⟨h₂, hs₂⟩ t₁ t₂ ht₁ ht₂ ht₁₂
  refine ⟨fun p hp => ⟨?_, convex_lt_coord_set s rComp (fun q hq => (h₁ q hq).2)
      (fun q hq => (h₂ q hq).2) ht₁ ht₂ ht₁₂ p hp⟩, ?_⟩
  · calc φLo p = t₁ * φLo p + t₂ * φLo p := by rw [← add_mul, ht₁₂, one_mul]
      _ ≤ t₁ * φ₁ p + t₂ * φ₂ p := add_le_add
        (mul_le_mul_of_nonneg_left (h₁ p hp).1 ht₁) (mul_le_mul_of_nonneg_left (h₂ p hp).1 ht₂)
  · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hs₁, hs₂, ht₁₂]

lemma avgExecDelay_eq_splitObj {ι : Type*} (s : Finset ι) (rComp rComm a : ι → ℝ)
    (lam tEnc tDec : ℝ) (φ : ι → ℝ) : avgExecDelay s rComp rComm a lam tEnc tDec φ =
      splitObj s rComp rComm a φ / (lam * s.card) + tEnc + tDec := by
  have hterm : (∑ p ∈ s, φ p * workerCompDelayTerm (rComp p) (a p) (φ p) lam) +
      ∑ p ∈ s, φ p / (lam * rComm p) = splitObj s rComp rComm a φ / lam := by
    rw [← Finset.sum_add_distrib, splitObj_def]; simp only [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by simp only [workerCompDelayTerm, termObj]; ring
  rw [avgExecDelay, avgCompDelay, avgCommDelay, ← add_div, hterm, div_div]

/-- Minimizing `avgExecDelay` is equivalent to minimizing `splitObj` for `lam > 0` and nonempty
`s`. -/
theorem isMinOn_avgExecDelay_iff_splitObj {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp rComm a : ι → ℝ} {lam tEnc tDec : ℝ} (hlam : 0 < lam) (F : Set (ι → ℝ))
    (φ : ι → ℝ) : IsMinOn (avgExecDelay s rComp rComm a lam tEnc tDec) F φ ↔
      IsMinOn (splitObj s rComp rComm a) F φ := by
  have hden : 0 < lam * s.card := mul_pos hlam (Nat.cast_pos.mpr hs.card_pos)
  refine forall₂_congr fun ψ _ => ?_
  simp only [avgExecDelay_eq_splitObj, add_le_add_iff_right]
  exact div_le_div_iff_of_pos_right hden

/-! ### Strict convexity and uniqueness -/

/-- Exact first derivative of $\phi \mapsto a \phi^2 / (b - \phi)$ away from $\phi = b$. -/
theorem hasDerivAt_queuingTerm {a b φ : ℝ} (hφ : φ ≠ b) :
    HasDerivAt (fun x : ℝ => a * x ^ 2 / (b - x)) (a * b ^ 2 / (b - φ) ^ 2 - a) φ := by
  have hne := sub_ne_zero.mpr hφ.symm
  have hnum : HasDerivAt (fun x : ℝ => a * x ^ 2) (a * (2 * φ)) φ :=
    ((hasDerivAt_pow 2 φ).const_mul a).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => b - x) (-1) φ :=
    ((hasDerivAt_const φ b).fun_sub (hasDerivAt_id φ)).congr_deriv (by ring)
  convert hnum.fun_div hden hne using 1; field_simp [hne]; ring

lemma queuingTerm_deriv_eq {a b φ : ℝ} (hφ : φ ≠ b) :
    a * b ^ 2 / (b - φ) ^ 2 - a = a * φ * (2 * b - φ) / (b - φ) ^ 2 := by
  have hne := sub_ne_zero.mpr hφ.symm; field_simp [hne]; ring

/-- Exact second derivative of $\phi \mapsto a \phi^2 / (b - \phi)$ away from $\phi = b$. -/
theorem hasDerivAt_queuingTerm_deriv {a b φ : ℝ} (hφ : φ ≠ b) :
    HasDerivAt (fun x : ℝ => a * b ^ 2 / (b - x) ^ 2 - a) (2 * a * b ^ 2 / (b - φ) ^ 3) φ := by
  have hne := sub_ne_zero.mpr hφ.symm
  have h1 : HasDerivAt (fun x : ℝ => b - x) (-1) φ :=
    ((hasDerivAt_const φ b).fun_sub (hasDerivAt_id φ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (b - x) ^ 2) (2 * (b - φ) * (-1)) φ :=
    (h1.fun_pow 2).congr_deriv (by ring)
  convert ((hasDerivAt_const φ (a * b ^ 2)).fun_div h2 (pow_ne_zero 2 hne)).fun_sub
    (hasDerivAt_const φ a) using 1; field_simp [hne]; ring

lemma queuingTerm_deriv2_eq {a b φ : ℝ} (hφ : φ ≠ b) : 2 * a * b ^ 2 / (b - φ) ^ 3 =
    2 * a / (b - φ) + 2 * a * φ * (2 * b - φ) / (b - φ) ^ 3 := by
  have hne := sub_ne_zero.mpr hφ.symm; field_simp [hne]; ring

private lemma queuingTerm_deriv2_pos {a b φ : ℝ} (ha : 0 < a) (hb : 0 < b) (hφ : φ < b) :
    0 < 2 * a * b ^ 2 / (b - φ) ^ 3 := by positivity [sub_pos.mpr hφ]

/-- Exact Bregman tangent identity for `termObj a b r`. -/
lemma termObj_sub_sub_deriv_mul {a b r x y : ℝ} (hx : r - x ≠ 0) (hy : r - y ≠ 0) :
    termObj a b r y - termObj a b r x - (a * r ^ 2 / (r - x) ^ 2 + (b - a)) * (y - x) =
      a * r ^ 2 * (y - x) ^ 2 / ((r - y) * (r - x) ^ 2) := by
  simp only [termObj]; field_simp [hx, hy]; ring

/-- Strict convexity of $\phi \mapsto a \phi^2 / (b - \phi)$ on $(-\infty, b)$ for $a, b > 0$. -/
theorem strictConvexOn_Iio_queuingTerm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictConvexOn ℝ (Iio b) (fun φ => a * φ ^ 2 / (b - φ)) := by
  let f : ℝ → ℝ := fun φ => a * φ ^ 2 / (b - φ)
  let f' : ℝ → ℝ := fun φ => a * b ^ 2 / (b - φ) ^ 2 - a
  have hderiv : ∀ x ∈ Iio b, HasDerivAt f (f' x) x :=
    fun x hx => hasDerivAt_queuingTerm (ne_of_lt hx)
  refine strictConvexOn_of_deriv2_pos (convex_Iio b)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [isOpen_Iio.interior_eq] at hx
  have hEq : deriv f =ᶠ[𝓝 x] f' := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy; exact (hderiv y hy).deriv
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    ((hasDerivAt_queuingTerm_deriv (ne_of_lt hx)).congr_of_eventuallyEq hEq).deriv]
  exact queuingTerm_deriv2_pos ha hb hx

/-- Strict convexity of $\phi \mapsto a \phi^2 / (b - \phi)$ on $[0, b)$ for $a > 0$. -/
theorem strictConvexOn_Ico_queuingTerm {a b : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ico 0 b) (fun φ => a * φ ^ 2 / (b - φ)) := by
  by_cases hb : 0 < b
  · exact (strictConvexOn_Iio_queuingTerm ha hb).subset Ico_subset_Iio_self (convex_Ico 0 b)
  · rw [Ico_eq_empty hb]; exact ⟨convex_empty, fun _ hx => False.elim hx⟩

/-- Strict convexity of `termObj a b r` on $(-\infty, r)$ for $a > 0$ and $r > 0$. -/
theorem strictConvexOn_Iio_termObj {a b r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    StrictConvexOn ℝ (Iio r) (termObj a b r) := by
  refine ⟨convex_Iio r, fun x hx y hy hxy t₁ t₂ ht₁ ht₂ ht₁₂ => ?_⟩
  have hlt := (strictConvexOn_Iio_queuingTerm (b := r) ha hr).2 hx hy hxy ht₁ ht₂ ht₁₂
  simp only [smul_eq_mul, termObj] at hlt ⊢; linarith

/-- Strict convexity of `termObj a b r` on $[c, r)$ when $a > 0$ and $0 \le c$. -/
theorem strictConvexOn_Ico_termObj {a b r c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    StrictConvexOn ℝ (Ico c r) (termObj a b r) := by
  by_cases hcr : c < r
  · exact (strictConvexOn_Iio_termObj ha (lt_of_le_of_lt hc hcr)).subset
      Ico_subset_Iio_self (convex_Ico c r)
  · rw [Ico_eq_empty hcr]; exact ⟨convex_empty, fun _ hx => False.elim hx⟩

private lemma splitObjLin_convexOn {ι : Type*} (s : Finset ι) (rComp b a : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p) : ConvexOn ℝ
      {φ : ι → ℝ | ∀ p ∈ s, φ p < rComp p} (fun φ => ∑ p ∈ s, termObj (a p) (b p) (rComp p)
        (φ p)) :=
  ⟨convex_lt_coord_set s rComp, fun φ₁ h₁ φ₂ h₂ t₁ t₂ ht₁ ht₂ ht₁₂ => by
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp => by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (strictConvexOn_Iio_termObj (b := b p)
        (ha p hp) (hr p hp)).convexOn.2 (h₁ p hp) (h₂ p hp) ht₁ ht₂ ht₁₂⟩

private lemma splitObjLin_convexCombo_lt {ι : Type*} (s : Finset ι) (rComp b a : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p) {φ₁ φ₂ : ι → ℝ}
    (h₁ : ∀ p ∈ s, φ₁ p < rComp p) (h₂ : ∀ p ∈ s, φ₂ p < rComp p) (hne : ∃ p ∈ s, φ₁ p ≠ φ₂ p)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₁₂ : t₁ + t₂ = 1) :
    (∑ p ∈ s, termObj (a p) (b p) (rComp p) ((t₁ • φ₁ + t₂ • φ₂) p)) <
      t₁ * (∑ p ∈ s, termObj (a p) (b p) (rComp p) (φ₁ p)) +
        t₂ * (∑ p ∈ s, termObj (a p) (b p) (rComp p) (φ₂ p)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun p hp => ?_) (let ⟨p₀, hp₀, hne₀⟩ := hne; ⟨p₀, hp₀, ?_⟩)
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (strictConvexOn_Iio_termObj (b := b p)
      (ha p hp) (hr p hp)).convexOn.2 (h₁ p hp) (h₂ p hp) ht₁.le ht₂.le ht₁₂
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (strictConvexOn_Iio_termObj (b := b p₀)
      (ha p₀ hp₀) (hr p₀ hp₀)).2 (h₁ p₀ hp₀) (h₂ p₀ hp₀) hne₀ ht₁ ht₂ ht₁₂

/-- Convexity of `splitObj` on `{φ | ∀ p ∈ s, φ p < rComp p}`. -/
theorem convexOn_splitObj {ι : Type*} (s : Finset ι) (rComp rComm a : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p) :
    ConvexOn ℝ {φ : ι → ℝ | ∀ p ∈ s, φ p < rComp p} (splitObj s rComp rComm a) :=
  splitObjLin_convexOn s rComp (fun p => 1 / rComp p + 1 / rComm p) a ha hr

/-- Strict Jensen inequality for `splitObj` when two splits differ on some worker in `s`. -/
theorem splitObj_convexCombo_lt {ι : Type*} (s : Finset ι) (rComp rComm a : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) {φ₁ φ₂ : ι → ℝ} (h₁ : ∀ p ∈ s, 0 ≤ φ₁ p ∧ φ₁ p < rComp p)
    (h₂ : ∀ p ∈ s, 0 ≤ φ₂ p ∧ φ₂ p < rComp p) (hne : ∃ p ∈ s, φ₁ p ≠ φ₂ p)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₁₂ : t₁ + t₂ = 1) :
    splitObj s rComp rComm a (t₁ • φ₁ + t₂ • φ₂) <
      t₁ * splitObj s rComp rComm a φ₁ + t₂ * splitObj s rComp rComm a φ₂ :=
  splitObjLin_convexCombo_lt s rComp (fun p => 1 / rComp p + 1 / rComm p) a ha
    (fun p hp => lt_of_le_of_lt (h₁ p hp).1 (h₁ p hp).2)
    (fun p hp => (h₁ p hp).2) (fun p hp => (h₂ p hp).2) hne ht₁ ht₂ ht₁₂

/-- Strict convexity of `splitObj` over `Finset.univ` on `{φ | ∀ p, 0 ≤ φ p ∧ φ p < rComp p}`. -/
theorem strictConvexOn_splitObj_univ {ι : Type*} [Fintype ι] (rComp rComm a : ι → ℝ)
    (ha : ∀ p, 0 < a p) : StrictConvexOn ℝ {φ : ι → ℝ | ∀ p, 0 ≤ φ p ∧ φ p < rComp p}
      (splitObj Finset.univ rComp rComm a) := by
  refine ⟨fun φ₁ h₁ φ₂ h₂ _ _ ht₁ ht₂ ht₁₂ p => ⟨add_nonneg (mul_nonneg ht₁ (h₁ p).1)
    (mul_nonneg ht₂ (h₂ p).1), convex_lt_coord_set Finset.univ rComp (fun q _ => (h₁ q).2)
      (fun q _ => (h₂ q).2) ht₁ ht₂ ht₁₂ p (Finset.mem_univ p)⟩, fun φ₁ h₁ φ₂ h₂ hne t₁ t₂ ht₁ ht₂
    ht₁₂ => ?_⟩
  have hne' : ∃ p ∈ (Finset.univ : Finset ι), φ₁ p ≠ φ₂ p := by
    by_contra h; push Not at h; exact hne (funext fun p => h p (Finset.mem_univ p))
  exact splitObj_convexCombo_lt Finset.univ rComp rComm a (fun p _ => ha p)
    (fun p _ => h₁ p) (fun p _ => h₂ p) hne' ht₁ ht₂ ht₁₂

private lemma eqOn_of_isMinOn_splitObjLin {ι : Type*} {s : Finset ι} {rComp b a : ι → ℝ}
    (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p) {F : Set (ι → ℝ)}
    (hFconv : Convex ℝ F) (hFsub : F ⊆ {φ | ∀ p ∈ s, φ p < rComp p}) {φ₁ φ₂ : ι → ℝ}
    (h₁ : φ₁ ∈ F) (h₂ : φ₂ ∈ F)
    (hm₁ : IsMinOn (fun φ => ∑ p ∈ s, termObj (a p) (b p) (rComp p) (φ p)) F φ₁)
    (hm₂ : IsMinOn (fun φ => ∑ p ∈ s, termObj (a p) (b p) (rComp p) (φ p)) F φ₂) :
    Set.EqOn φ₁ φ₂ s := by
  by_contra hne
  have hex : ∃ p ∈ s, φ₁ p ≠ φ₂ p := by by_contra h; push Not at h; exact hne h
  have heq : (∑ p ∈ s, termObj (a p) (b p) (rComp p) (φ₁ p)) =
      ∑ p ∈ s, termObj (a p) (b p) (rComp p) (φ₂ p) := le_antisymm (hm₁ h₂) (hm₂ h₁)
  have hmid := hFconv h₁ h₂ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)
  have hlt := splitObjLin_convexCombo_lt s rComp b a ha hr (hFsub h₁) (hFsub h₂) hex
    (t₁ := (1 / 2 : ℝ)) (t₂ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hmin : (∑ p ∈ s, termObj (a p) (b p) (rComp p) (φ₁ p)) ≤ ∑ p ∈ s, termObj (a p) (b p)
      (rComp p) (((1 / 2 : ℝ) • φ₁ + (1 / 2 : ℝ) • φ₂) p) := hm₁ hmid
  linarith

/-- Any two minimizers of `splitObj` on a convex subset of `{φ | ∀ p ∈ s, φ p < rComp p}`
agree on `s`. -/
theorem eqOn_of_isMinOn_splitObj {ι : Type*} {s : Finset ι} {rComp rComm a : ι → ℝ}
    (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p) {F : Set (ι → ℝ)}
    (hFconv : Convex ℝ F) (hFsub : F ⊆ {φ | ∀ p ∈ s, φ p < rComp p}) {φ₁ φ₂ : ι → ℝ}
    (h₁ : φ₁ ∈ F) (h₂ : φ₂ ∈ F) (hm₁ : IsMinOn (splitObj s rComp rComm a) F φ₁)
    (hm₂ : IsMinOn (splitObj s rComp rComm a) F φ₂) : Set.EqOn φ₁ φ₂ s :=
  eqOn_of_isMinOn_splitObjLin ha hr hFconv hFsub h₁ h₂ hm₁ hm₂

/-- Any two minimizers of `splitObj` over `Finset.univ` on a convex feasible set are equal. -/
theorem eq_of_isMinOn_splitObj {ι : Type*} [Fintype ι] {rComp rComm a : ι → ℝ}
    (ha : ∀ p, 0 < a p) (hr : ∀ p, 0 < rComp p) {F : Set (ι → ℝ)} (hFconv : Convex ℝ F)
    (hFsub : F ⊆ {φ | ∀ p, φ p < rComp p}) {φ₁ φ₂ : ι → ℝ} (h₁ : φ₁ ∈ F) (h₂ : φ₂ ∈ F)
    (hm₁ : IsMinOn (splitObj Finset.univ rComp rComm a) F φ₁)
    (hm₂ : IsMinOn (splitObj Finset.univ rComp rComm a) F φ₂) : φ₁ = φ₂ :=
  funext fun p => eqOn_of_isMinOn_splitObj (fun q _ => ha q) (fun q _ => hr q) hFconv
    (fun _ hφ q _ => hFsub hφ q) h₁ h₂ hm₁ hm₂ (Finset.mem_univ p)

/-! ### General water-filling engine (shared by communication and no-communication cases) -/

private noncomputable def waterFillThreshold (rComp b a φLo : ℝ) : ℝ :=
  a * rComp ^ 2 / (rComp - φLo) ^ 2 + (b - a)

private noncomputable def waterFillCoord (rComp b a φLo η : ℝ) : ℝ :=
  if b - a < η then max (rComp * (1 - Real.sqrt (a / (a + η - b)))) φLo else φLo

private noncomputable def waterFillSum {ι : Type*} (s : Finset ι)
    (rComp b a φLo : ι → ℝ) (η : ℝ) : ℝ :=
  ∑ p ∈ s, waterFillCoord (rComp p) (b p) (a p) (φLo p) η

private lemma waterFillThreshold_gt_sub_pos {rComp b a φLo : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) :
    b - a < waterFillThreshold rComp b a φLo := by
  have hpos : 0 < a * rComp ^ 2 / (rComp - φLo) ^ 2 := by positivity [sub_pos.mpr hlt]
  dsimp [waterFillThreshold]; linarith

private lemma waterFillCoord_at_threshold_expr {rComp a φLo : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) :
    rComp * (1 - Real.sqrt (a / (a * rComp ^ 2 / (rComp - φLo) ^ 2))) = φLo := by
  have hsub := sub_pos.mpr hlt
  have hdiv : a / (a * rComp ^ 2 / (rComp - φLo) ^ 2) = ((rComp - φLo) / rComp) ^ 2 := by
    field_simp [ha.ne', hr.ne', hsub.ne']
  rw [hdiv, Real.sqrt_sq (div_nonneg hsub.le hr.le)]; field_simp [hr.ne']; ring

private lemma waterFillCoord_eq_ite_threshold {rComp b a φLo η : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) : waterFillCoord rComp b a φLo η =
      if waterFillThreshold rComp b a φLo ≤ η then
        rComp * (1 - Real.sqrt (a / (a + η - b))) else φLo := by
  have hsub := sub_pos.mpr hlt; have hth := waterFillThreshold_gt_sub_pos (b := b) ha hr hlt
  have hrc : (rComp - φLo) / rComp = 1 - φLo / rComp := by field_simp [hr.ne']
  by_cases hη : waterFillThreshold rComp b a φLo ≤ η
  · have hba := lt_of_lt_of_le hth hη; have hden : 0 < a + η - b := by linarith
    have h1 : a / (a + η - b) ≤ ((rComp - φLo) / rComp) ^ 2 := by
      have hth' : a * rComp ^ 2 / (rComp - φLo) ^ 2 ≤ a + η - b := by
        dsimp [waterFillThreshold] at hη; linarith
      have hmul := (div_le_iff₀ (pow_pos hsub 2)).mp hth'
      rw [div_le_iff₀ hden, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr 2)]; linarith
    have h2 := Real.sqrt_le_iff.mpr ⟨div_nonneg hsub.le hr.le, h1⟩
    have hle : φLo ≤ rComp * (1 - Real.sqrt (a / (a + η - b))) := by
      rw [show φLo = rComp * (φLo / rComp) by field_simp [hr.ne']]
      exact mul_le_mul_of_nonneg_left (by linarith) hr.le
    simp only [waterFillCoord, hba, hη, ↓reduceIte, max_eq_left hle]
  · simp only [waterFillCoord, hη, ↓reduceIte]
    by_cases hba : b - a < η
    · have hden : 0 < a + η - b := by linarith
      have hth' : a + η - b < a * rComp ^ 2 / (rComp - φLo) ^ 2 := by
        dsimp [waterFillThreshold] at hη; linarith
      have hmul := (lt_div_iff₀ (pow_pos hsub 2)).mp hth'
      have h1 : ((rComp - φLo) / rComp) ^ 2 < a / (a + η - b) := by
        rw [lt_div_iff₀ hden, div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hr 2)]; linarith
      have h2 := Real.lt_sqrt_of_sq_lt h1
      have hlt' : rComp * (1 - Real.sqrt (a / (a + η - b))) < φLo := by
        rw [show φLo = rComp * (φLo / rComp) by field_simp [hr.ne']]
        exact mul_lt_mul_of_pos_left (by linarith) hr
      simp only [hba, ↓reduceIte, max_eq_right hlt'.le]
    · simp only [hba, ↓reduceIte]

private lemma waterFillCoord_eq_ite_lt_threshold {rComp b a φLo η : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) : waterFillCoord rComp b a φLo η =
      if waterFillThreshold rComp b a φLo < η then
        rComp * (1 - Real.sqrt (a / (a + η - b))) else φLo := by
  rw [waterFillCoord_eq_ite_threshold ha hr hlt]
  by_cases heq : η = waterFillThreshold rComp b a φLo
  · subst heq; have hden : a + waterFillThreshold rComp b a φLo - b =
        a * rComp ^ 2 / (rComp - φLo) ^ 2 := by simp only [waterFillThreshold]; ring
    simp only [le_refl, ↓reduceIte, lt_self_iff_false, hden,
      waterFillCoord_at_threshold_expr ha hr hlt]
  · simp only [le_iff_lt_or_eq.trans ⟨fun h => h.resolve_right (Ne.symm heq), Or.inl⟩]

private lemma waterFillCoord_eq_trunc {rComp b a φLo η : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) :
    waterFillCoord rComp b a φLo η = max (rComp * (1 - Real.sqrt (a /
      max (a + η - b) (a * rComp ^ 2 / (rComp - φLo) ^ 2)))) φLo := by
  rw [waterFillCoord_eq_ite_threshold ha hr hlt]
  set d₀ : ℝ := a * rComp ^ 2 / (rComp - φLo) ^ 2
  by_cases hη : waterFillThreshold rComp b a φLo ≤ η
  · have hd : d₀ ≤ a + η - b := by dsimp [d₀, waterFillThreshold] at hη ⊢; linarith
    have hle : φLo ≤ rComp * (1 - Real.sqrt (a / (a + η - b))) := by
      have h1 := waterFillCoord_eq_ite_threshold (b := b) ha hr hlt (η := η)
      simp only [hη, ↓reduceIte] at h1; rw [← h1]; unfold waterFillCoord; split_ifs <;> simp
    simp only [hη, ↓reduceIte, max_eq_left hd, max_eq_left hle]
  · have hd : a + η - b ≤ d₀ := by dsimp [d₀, waterFillThreshold] at hη ⊢; linarith
    simp only [hη, ↓reduceIte, max_eq_right hd]
    dsimp only [d₀]; rw [waterFillCoord_at_threshold_expr ha hr hlt, max_self]

private lemma le_waterFillCoord (rComp b a φLo η : ℝ) : φLo ≤ waterFillCoord rComp b a φLo η := by
  unfold waterFillCoord; split_ifs <;> simp

private lemma waterFillCoord_lt {rComp b a φLo η : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) :
    waterFillCoord rComp b a φLo η < rComp := by
  unfold waterFillCoord; split_ifs with hba
  · have hsqrt : 0 < Real.sqrt (a / (a + η - b)) := Real.sqrt_pos.mpr (div_pos ha (by linarith))
    exact max_lt (by nlinarith) hlt
  · exact hlt

private lemma monotone_waterFillCoord {rComp b a φLo : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) :
    Monotone (waterFillCoord rComp b a φLo) := by
  intro η₁ η₂ h₁₂; rw [waterFillCoord_eq_trunc ha hr hlt, waterFillCoord_eq_trunc ha hr hlt]
  have hd₀ : 0 < a * rComp ^ 2 / (rComp - φLo) ^ 2 := by positivity [sub_pos.mpr hlt]
  have hmax_pos : 0 < max (a + η₁ - b) (a * rComp ^ 2 / (rComp - φLo) ^ 2) :=
    lt_of_lt_of_le hd₀ (le_max_right _ _)
  have hmax_le : max (a + η₁ - b) (a * rComp ^ 2 / (rComp - φLo) ^ 2) ≤
      max (a + η₂ - b) (a * rComp ^ 2 / (rComp - φLo) ^ 2) := max_le_max_right _ (by linarith)
  have hdiv := div_le_div_of_nonneg_left ha.le hmax_pos hmax_le
  exact max_le_max_right _ (mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt hdiv]) hr.le)

private lemma strictMonoOn_waterFillCoord {rComp b a φLo : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) :
    StrictMonoOn (waterFillCoord rComp b a φLo) (Ici (waterFillThreshold rComp b a φLo)) := by
  intro η₁ hη₁ η₂ hη₂ h₁₂
  rw [waterFillCoord_eq_ite_threshold ha hr hlt, waterFillCoord_eq_ite_threshold ha hr hlt]
  have hle₁ : waterFillThreshold rComp b a φLo ≤ η₁ := hη₁
  have hle₂ : waterFillThreshold rComp b a φLo ≤ η₂ := hη₂
  simp only [hle₁, hle₂, ↓reduceIte]
  have hth := waterFillThreshold_gt_sub_pos (b := b) ha hr hlt
  have hden₁ : 0 < a + η₁ - b := by linarith
  have hden₂ : 0 < a + η₂ - b := by linarith
  have hsqrt := Real.sqrt_lt_sqrt (div_nonneg ha.le hden₂.le)
    (div_lt_div_of_pos_left ha hden₁ (by linarith))
  exact mul_lt_mul_of_pos_left (by linarith) hr

private lemma continuous_waterFillCoord {rComp b a φLo : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) :
    Continuous (waterFillCoord rComp b a φLo) := by
  simp_rw [funext fun η => waterFillCoord_eq_trunc (b := b) ha hr hlt (η := η)]
  have hd₀ : 0 < a * rComp ^ 2 / (rComp - φLo) ^ 2 := by positivity [sub_pos.mpr hlt]
  refine Continuous.max (continuous_const.mul (continuous_const.sub
    (Real.continuous_sqrt.comp (continuous_const.div ?_ fun η =>
      (lt_of_lt_of_le hd₀ (le_max_right _ _)).ne')))) continuous_const
  exact ((continuous_const.add continuous_id).sub continuous_const).max continuous_const

private lemma tendsto_waterFillCoord_atBot (rComp b a φLo : ℝ) :
    Tendsto (waterFillCoord rComp b a φLo) atBot (𝓝 φLo) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot (b - a)] with η hη
    simp only [waterFillCoord, not_lt.mpr hη, ↓reduceIte])

private lemma tendsto_waterFillCoord_atTop {rComp b a φLo : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) :
    Tendsto (waterFillCoord rComp b a φLo) atTop (𝓝 rComp) := by
  have hden : Tendsto (fun η : ℝ => a + η - b) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M => ⟨M - a + b, fun η hη => by linarith⟩
  have hsqrt : Tendsto (fun η : ℝ => Real.sqrt (a / (a + η - b))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => a) atTop (𝓝 a)).div_atTop hden)
  have hg : Tendsto (fun η : ℝ => rComp * (1 - Real.sqrt (a / (a + η - b)))) atTop (𝓝 rComp) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => rComp) atTop (𝓝 rComp)).mul
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub hsqrt)
  refine hg.congr' ?_
  filter_upwards [eventually_ge_atTop (waterFillThreshold rComp b a φLo)] with η hη
  rw [waterFillCoord_eq_ite_threshold ha hr hlt]; simp only [hη, ↓reduceIte]

private lemma monotone_waterFillSum {ι : Type*} (s : Finset ι) (rComp b a φLo : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p) (hlt : ∀ p ∈ s, φLo p < rComp p) :
    Monotone (waterFillSum s rComp b a φLo) := fun _ _ h₁₂ =>
  Finset.sum_le_sum fun p hp => monotone_waterFillCoord (ha p hp) (hr p hp) (hlt p hp) h₁₂

private lemma continuous_waterFillSum {ι : Type*} (s : Finset ι) (rComp b a φLo : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p) (hlt : ∀ p ∈ s, φLo p < rComp p) :
    Continuous (waterFillSum s rComp b a φLo) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : waterFillSum ∅ rComp b a φLo = fun _ => 0 := funext fun _ => by simp [waterFillSum]
    exact h0 ▸ (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  | @insert p t hpt ih =>
    have hfn : waterFillSum (insert p t) rComp b a φLo = fun η =>
        waterFillCoord (rComp p) (b p) (a p) (φLo p) η + waterFillSum t rComp b a φLo η := by
      ext η; simp [waterFillSum, Finset.sum_insert hpt]
    rw [hfn]
    exact (continuous_waterFillCoord (ha p (Finset.mem_insert_self p t))
      (hr p (Finset.mem_insert_self p t)) (hlt p (Finset.mem_insert_self p t))).add
      (ih (fun q hq => ha q (Finset.mem_insert_of_mem hq))
        (fun q hq => hr q (Finset.mem_insert_of_mem hq))
        (fun q hq => hlt q (Finset.mem_insert_of_mem hq)))

private lemma tendsto_sum_filter {ι : Type*} (s : Finset ι) {L : Filter ℝ} (f : ι → ℝ → ℝ)
    (l : ι → ℝ) (hf : ∀ p ∈ s, Tendsto (f p) L (𝓝 (l p))) :
    Tendsto (fun x => ∑ p ∈ s, f p x) L (𝓝 (∑ p ∈ s, l p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert p t hpt ih =>
    simp_rw [Finset.sum_insert hpt]
    exact (hf p (Finset.mem_insert_self p t)).add
      (ih fun q hq => hf q (Finset.mem_insert_of_mem hq))
private lemma tendsto_waterFillSum_atBot {ι : Type*} (s : Finset ι) (rComp b a φLo : ι → ℝ) :
    Tendsto (waterFillSum s rComp b a φLo) atBot (𝓝 (∑ p ∈ s, φLo p)) :=
  tendsto_sum_filter s _ _ fun p _ => tendsto_waterFillCoord_atBot (rComp p) (b p) (a p) (φLo p)
private lemma tendsto_waterFillSum_atTop {ι : Type*} (s : Finset ι) (rComp b a φLo : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p) (hlt : ∀ p ∈ s, φLo p < rComp p) :
    Tendsto (waterFillSum s rComp b a φLo) atTop (𝓝 (∑ p ∈ s, rComp p)) :=
  tendsto_sum_filter s _ _ fun p hp => tendsto_waterFillCoord_atTop (ha p hp) (hr p hp) (hlt p hp)
private lemma strictMonoOn_waterFillSum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp b a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p)
    (hlt : ∀ p ∈ s, φLo p < rComp p) : StrictMonoOn (waterFillSum s rComp b a φLo)
      (Ici (s.inf' hs fun p => waterFillThreshold (rComp p) (b p) (a p) (φLo p))) := by
  intro η₁ hη₁ η₂ hη₂ h₁₂
  obtain ⟨p₀, hp₀, hp₀_min⟩ :=
    s.exists_mem_eq_inf' hs (fun p => waterFillThreshold (rComp p) (b p) (a p) (φLo p))
  exact Finset.sum_lt_sum (fun p hp => monotone_waterFillCoord (ha p hp) (hr p hp) (hlt p hp)
    h₁₂.le) ⟨p₀, hp₀, strictMonoOn_waterFillCoord (ha p₀ hp₀) (hr p₀ hp₀) (hlt p₀ hp₀)
      (hp₀_min ▸ hη₁) (hp₀_min ▸ hη₂) h₁₂⟩
private lemma exists_waterFillSum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp b a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p)
    (hlt : ∀ p ∈ s, φLo p < rComp p) (hsumLo : ∑ p ∈ s, φLo p ≤ 1)
    (hsumR : 1 < ∑ p ∈ s, rComp p) : ∃ η : ℝ, waterFillSum s rComp b a φLo η = 1 := by
  rcases eq_or_lt_of_le hsumLo with hEq | hLt
  · let θmin := s.inf' hs fun p => waterFillThreshold (rComp p) (b p) (a p) (φLo p)
    refine ⟨θmin - 1, (Finset.sum_congr rfl fun p hp => ?_).trans hEq⟩
    have hnot : ¬ waterFillThreshold (rComp p) (b p) (a p) (φLo p) ≤ θmin - 1 := by
      linarith [Finset.inf'_le (fun q => waterFillThreshold (rComp q) (b q) (a q) (φLo q)) hp]
    rw [waterFillCoord_eq_ite_threshold (ha p hp) (hr p hp) (hlt p hp)]
    simp only [hnot, ↓reduceIte]
  · obtain ⟨η₁, hη₁⟩ := ((tendsto_waterFillSum_atBot s rComp b a φLo).eventually
      (Iio_mem_nhds hLt)).exists
    obtain ⟨η₂, hη₂⟩ := ((tendsto_waterFillSum_atTop s rComp b a φLo ha hr hlt).eventually
      (Ioi_mem_nhds hsumR)).exists
    have hle : η₁ ≤ η₂ := by
      by_contra h; linarith [monotone_waterFillSum s rComp b a φLo ha hr hlt (not_le.mp h).le]
    obtain ⟨η, _, hη⟩ := intermediate_value_Icc hle
      (continuous_waterFillSum s rComp b a φLo ha hr hlt).continuousOn ⟨hη₁.le, hη₂.le⟩
    exact ⟨η, hη⟩
private lemma waterFillThreshold_lt_of_sum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp b a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p)
    (hlt : ∀ p ∈ s, φLo p < rComp p) (hsumLo : ∑ p ∈ s, φLo p < 1) {η : ℝ}
    (hη : waterFillSum s rComp b a φLo η = 1) :
    (s.inf' hs fun p => waterFillThreshold (rComp p) (b p) (a p) (φLo p)) < η := by
  by_contra hle
  have hsum : waterFillSum s rComp b a φLo η = ∑ p ∈ s, φLo p := Finset.sum_congr rfl fun p hp => by
    have hnot := not_lt.mpr ((not_lt.mp hle).trans (Finset.inf'_le _ hp))
    rw [waterFillCoord_eq_ite_lt_threshold (ha p hp) (hr p hp) (hlt p hp)]
    simp only [hnot, ↓reduceIte]
  linarith
private lemma existsUnique_waterFillSum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp b a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p)
    (hlt : ∀ p ∈ s, φLo p < rComp p) (hsumLo : ∑ p ∈ s, φLo p < 1)
    (hsumR : 1 < ∑ p ∈ s, rComp p) : ∃! η : ℝ, waterFillSum s rComp b a φLo η = 1 := by
  obtain ⟨η, hη⟩ := exists_waterFillSum_eq_one hs ha hr hlt hsumLo.le hsumR
  exact ⟨η, hη, fun η' hη' => (strictMonoOn_waterFillSum hs ha hr hlt).injOn
    (waterFillThreshold_lt_of_sum_eq_one hs ha hr hlt hsumLo hη').le
    (waterFillThreshold_lt_of_sum_eq_one hs ha hr hlt hsumLo hη).le (hη'.trans hη.symm)⟩
private lemma waterFillCoord_deriv_eq {rComp b a φLo η : ℝ}
    (ha : 0 < a) (hr : 0 < rComp) (hlt : φLo < rComp) :
    let φ := waterFillCoord rComp b a φLo η
    let δ := max 0 (waterFillThreshold rComp b a φLo - η)
    a * rComp ^ 2 / (rComp - φ) ^ 2 + (b - a) = η + δ ∧ δ * (φLo - φ) = 0 := by
  intro φ δ; by_cases hθ : waterFillThreshold rComp b a φLo ≤ η
  · have hδ : δ = 0 := max_eq_left (sub_nonpos.mpr hθ)
    have hφ : φ = rComp * (1 - Real.sqrt (a / (a + η - b))) := by
      simp only [φ]; rw [waterFillCoord_eq_ite_threshold ha hr hlt]; simp only [hθ, ↓reduceIte]
    have hden : 0 < a + η - b := by
      linarith [lt_of_lt_of_le (waterFillThreshold_gt_sub_pos (b := b) ha hr hlt) hθ]
    have hsq : (rComp - φ) ^ 2 = rComp ^ 2 * (a / (a + η - b)) := by
      rw [show rComp - φ = rComp * Real.sqrt (a / (a + η - b)) by rw [hφ]; ring,
        mul_pow, Real.sq_sqrt (div_nonneg ha.le hden.le)]
    have hterm : a * rComp ^ 2 / (rComp - φ) ^ 2 = a + η - b := by
      rw [hsq]; field_simp [hr.ne', ha.ne', hden.ne']
    refine ⟨?_, by simp [hδ]⟩; rw [hterm, hδ]; ring
  · have hδ : δ = waterFillThreshold rComp b a φLo - η := max_eq_right (by linarith)
    have hφ : φ = φLo := by
      simp only [φ]; rw [waterFillCoord_eq_ite_threshold ha hr hlt]; simp only [hθ, ↓reduceIte]
    refine ⟨?_, by simp [hφ]⟩; rw [hφ, hδ]; simp only [waterFillThreshold]; ring

private lemma isMinOn_waterFillCoord_of_sum_eq_one {ι : Type*} (s : Finset ι)
    {rComp b a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hr : ∀ p ∈ s, 0 < rComp p)
    (hlt : ∀ p ∈ s, φLo p < rComp p) {η : ℝ} (hsum : waterFillSum s rComp b a φLo η = 1) :
    let φStar := fun p => waterFillCoord (rComp p) (b p) (a p) (φLo p) η
    IsSplitFeasible s rComp φLo φStar ∧ IsMinOn (fun φ => ∑ p ∈ s, termObj (a p) (b p)
      (rComp p) (φ p)) {φ | IsSplitFeasible s rComp φLo φ} φStar := by
  intro φStar
  have hfeas : IsSplitFeasible s rComp φLo φStar :=
    ⟨fun p hp => ⟨le_waterFillCoord _ _ _ _ _, waterFillCoord_lt (ha p hp) (hr p hp) (hlt p hp)⟩,
      hsum⟩
  refine ⟨hfeas, fun φ hφ => sub_nonneg.mp ?_⟩
  let δ : ι → ℝ := fun p => max 0 (waterFillThreshold (rComp p) (b p) (a p) (φLo p) - η)
  have hpoint : ∀ p ∈ s, (η + δ p) * (φ p - φStar p) ≤ termObj (a p) (b p) (rComp p) (φ p) -
      termObj (a p) (b p) (rComp p) (φStar p) := fun p hp => by
    have hdkkt := waterFillCoord_deriv_eq (b := b p) (ha p hp) (hr p hp) (hlt p hp) (η := η)
    have hrφ := sub_pos.mpr (hφ.1 p hp).2
    have hrφStar : 0 < rComp p - φStar p :=
      sub_pos.mpr (waterFillCoord_lt (ha p hp) (hr p hp) (hlt p hp))
    have hid := termObj_sub_sub_deriv_mul (a := a p) (b := b p) hrφStar.ne' hrφ.ne'
    have hrem : 0 ≤ a p * rComp p ^ 2 * (φ p - φStar p) ^ 2 /
        ((rComp p - φ p) * (rComp p - φStar p) ^ 2) := by positivity [ha p hp, hrφ, hrφStar]
    rw [← hdkkt.1]; linarith
  have hsum1 : ∑ p ∈ s, (η + δ p) * (φ p - φStar p) =
      η * (∑ p ∈ s, φ p - ∑ p ∈ s, φStar p) + ∑ p ∈ s, δ p * (φ p - φStar p) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum_eq : η * (∑ p ∈ s, φ p - ∑ p ∈ s, φStar p) = 0 := by
    rw [hφ.2, hfeas.2, sub_self, mul_zero]
  have hsum_nonneg : 0 ≤ ∑ p ∈ s, δ p * (φ p - φStar p) := Finset.sum_nonneg fun p hp => by
    have hdkkt := waterFillCoord_deriv_eq (b := b p) (ha p hp) (hr p hp) (hlt p hp) (η := η)
    rw [show δ p * (φ p - φStar p) = δ p * (φ p - φLo p) + δ p * (φLo p - φStar p) by ring,
      hdkkt.2, add_zero]
    exact mul_nonneg (le_max_left _ _) (sub_nonneg.mpr (hφ.1 p hp).1)
  rw [← Finset.sum_sub_distrib]
  calc 0 ≤ η * (∑ p ∈ s, φ p - ∑ p ∈ s, φStar p) + ∑ p ∈ s, δ p * (φ p - φStar p) := by linarith
    _ = ∑ p ∈ s, (η + δ p) * (φ p - φStar p) := hsum1.symm
    _ ≤ ∑ p ∈ s, (termObj (a p) (b p) (rComp p) (φ p) -
          termObj (a p) (b p) (rComp p) (φStar p)) := Finset.sum_le_sum hpoint

/-! ### Optimal split with communication and KKT verification -/

/-- Water-filling coordinate solution with communication delay. -/
noncomputable def optSplitCoord (rComp rComm a φLo η : ℝ) : ℝ :=
  if 1 / rComp + 1 / rComm - a < η then
    max (rComp * (1 - Real.sqrt (a / (a + η - 1 / rComp - 1 / rComm)))) φLo else φLo
lemma optSplitCoord_def (rComp rComm a φLo η : ℝ) : optSplitCoord rComp rComm a φLo η =
    if 1 / rComp + 1 / rComm - a < η then
      max (rComp * (1 - Real.sqrt (a / (a + η - 1 / rComp - 1 / rComm)))) φLo else φLo := rfl
/-- Sum of water-filling optimal split coordinates over `s`. -/
noncomputable def optSplitSum {ι : Type*} (s : Finset ι) (rComp rComm a φLo : ι → ℝ)
    (η : ℝ) : ℝ := ∑ p ∈ s, optSplitCoord (rComp p) (rComm p) (a p) (φLo p) η
lemma optSplitSum_def {ι : Type*} (s : Finset ι) (rComp rComm a φLo : ι → ℝ) (η : ℝ) :
    optSplitSum s rComp rComm a φLo η =
      ∑ p ∈ s, optSplitCoord (rComp p) (rComm p) (a p) (φLo p) η := rfl
/-- Active-worker multiplier threshold with communication delay. -/
noncomputable def optSplitThreshold (rComp rComm a φLo : ℝ) : ℝ :=
  a * rComp ^ 2 / (rComp - φLo) ^ 2 + (1 / rComp + 1 / rComm - a)
lemma optSplitThreshold_def (rComp rComm a φLo : ℝ) : optSplitThreshold rComp rComm a φLo =
    a * rComp ^ 2 / (rComp - φLo) ^ 2 + (1 / rComp + 1 / rComm - a) := rfl
private lemma optSplitCoord_eq_wf (rComp rComm a φLo η : ℝ) :
    optSplitCoord rComp rComm a φLo η = waterFillCoord rComp (1 / rComp + 1 / rComm) a φLo η := by
  simp only [optSplitCoord, waterFillCoord, sub_sub]
private lemma optSplitCoord_fun_eq (rComp rComm a φLo : ℝ) : optSplitCoord rComp rComm a φLo =
    waterFillCoord rComp (1 / rComp + 1 / rComm) a φLo :=
  funext fun η => optSplitCoord_eq_wf rComp rComm a φLo η
private lemma optSplitSum_fun_eq {ι : Type*} (s : Finset ι) (rComp rComm a φLo : ι → ℝ) :
    optSplitSum s rComp rComm a φLo = waterFillSum s rComp
      (fun p => 1 / rComp p + 1 / rComm p) a φLo :=
  funext fun _ => Finset.sum_congr rfl fun _ _ => optSplitCoord_eq_wf _ _ _ _ _
private lemma optSplitThreshold_eq_wf (rComp rComm a φLo : ℝ) : optSplitThreshold rComp rComm a
    φLo = waterFillThreshold rComp (1 / rComp + 1 / rComm) a φLo := rfl
/-- Threshold characterization of `optSplitCoord` matching the KKT case analysis. -/
theorem optSplitCoord_eq_ite_threshold {rComp rComm a φLo η : ℝ}
    (ha : 0 < a) (hLo : 0 ≤ φLo ∧ φLo < rComp) : optSplitCoord rComp rComm a φLo η =
      if optSplitThreshold rComp rComm a φLo ≤ η then
        rComp * (1 - Real.sqrt (a / (a + η - 1 / rComp - 1 / rComm))) else φLo := by
  rw [optSplitCoord_eq_wf, optSplitThreshold_eq_wf,
    waterFillCoord_eq_ite_threshold ha (lt_of_le_of_lt hLo.1 hLo.2) hLo.2]; simp only [sub_sub]
lemma le_optSplitCoord (rComp rComm a φLo η : ℝ) : φLo ≤ optSplitCoord rComp rComm a φLo η :=
  optSplitCoord_eq_wf rComp rComm a φLo η ▸ le_waterFillCoord _ _ _ _ _
lemma optSplitCoord_lt {rComp rComm a φLo η : ℝ} (ha : 0 < a) (hLo : 0 ≤ φLo ∧ φLo < rComp) :
    optSplitCoord rComp rComm a φLo η < rComp :=
  optSplitCoord_eq_wf rComp rComm a φLo η ▸
    waterFillCoord_lt ha (lt_of_le_of_lt hLo.1 hLo.2) hLo.2
theorem monotone_optSplitCoord {rComp rComm a φLo : ℝ} (ha : 0 < a)
    (hLo : 0 ≤ φLo ∧ φLo < rComp) : Monotone (optSplitCoord rComp rComm a φLo) :=
  optSplitCoord_fun_eq rComp rComm a φLo ▸
    monotone_waterFillCoord ha (lt_of_le_of_lt hLo.1 hLo.2) hLo.2
theorem strictMonoOn_optSplitCoord {rComp rComm a φLo : ℝ} (ha : 0 < a)
    (hLo : 0 ≤ φLo ∧ φLo < rComp) : StrictMonoOn (optSplitCoord rComp rComm a φLo)
      (Ici (optSplitThreshold rComp rComm a φLo)) := by
  rw [optSplitCoord_fun_eq, optSplitThreshold_eq_wf]
  exact strictMonoOn_waterFillCoord ha (lt_of_le_of_lt hLo.1 hLo.2) hLo.2
theorem continuous_optSplitCoord {rComp rComm a φLo : ℝ} (ha : 0 < a)
    (hLo : 0 ≤ φLo ∧ φLo < rComp) : Continuous (optSplitCoord rComp rComm a φLo) :=
  optSplitCoord_fun_eq rComp rComm a φLo ▸
    continuous_waterFillCoord ha (lt_of_le_of_lt hLo.1 hLo.2) hLo.2
theorem tendsto_optSplitCoord_atBot (rComp rComm a φLo : ℝ) :
    Tendsto (optSplitCoord rComp rComm a φLo) atBot (𝓝 φLo) :=
  optSplitCoord_fun_eq rComp rComm a φLo ▸
    tendsto_waterFillCoord_atBot rComp (1 / rComp + 1 / rComm) a φLo
theorem tendsto_optSplitCoord_atTop {rComp rComm a φLo : ℝ} (ha : 0 < a)
    (hLo : 0 ≤ φLo ∧ φLo < rComp) : Tendsto (optSplitCoord rComp rComm a φLo) atTop (𝓝 rComp) :=
  optSplitCoord_fun_eq rComp rComm a φLo ▸
    tendsto_waterFillCoord_atTop ha (lt_of_le_of_lt hLo.1 hLo.2) hLo.2
theorem monotone_optSplitSum {ι : Type*} (s : Finset ι) (rComp rComm a φLo : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p) :
    Monotone (optSplitSum s rComp rComm a φLo) :=
  optSplitSum_fun_eq s rComp rComm a φLo ▸ monotone_waterFillSum s rComp _ a φLo ha
    (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (fun p hp => (hLo p hp).2)
theorem strictMonoOn_optSplitSum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (rComp rComm a φLo : ι → ℝ) (ha : ∀ p ∈ s, 0 < a p)
    (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p) : StrictMonoOn (optSplitSum s rComp rComm a φLo)
      (Ici (s.inf' hs fun p => optSplitThreshold (rComp p) (rComm p) (a p) (φLo p))) := by
  rw [optSplitSum_fun_eq]; simp_rw [optSplitThreshold_eq_wf]
  exact strictMonoOn_waterFillSum hs ha
    (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (fun p hp => (hLo p hp).2)
theorem continuous_optSplitSum {ι : Type*} (s : Finset ι) (rComp rComm a φLo : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p) :
    Continuous (optSplitSum s rComp rComm a φLo) :=
  optSplitSum_fun_eq s rComp rComm a φLo ▸ continuous_waterFillSum s rComp _ a φLo ha
    (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (fun p hp => (hLo p hp).2)
theorem tendsto_optSplitSum_atBot {ι : Type*} (s : Finset ι) (rComp rComm a φLo : ι → ℝ) :
    Tendsto (optSplitSum s rComp rComm a φLo) atBot (𝓝 (∑ p ∈ s, φLo p)) :=
  optSplitSum_fun_eq s rComp rComm a φLo ▸ tendsto_waterFillSum_atBot s rComp _ a φLo
theorem tendsto_optSplitSum_atTop {ι : Type*} (s : Finset ι) (rComp rComm a φLo : ι → ℝ)
    (ha : ∀ p ∈ s, 0 < a p) (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p) :
    Tendsto (optSplitSum s rComp rComm a φLo) atTop (𝓝 (∑ p ∈ s, rComp p)) :=
  optSplitSum_fun_eq s rComp rComm a φLo ▸ tendsto_waterFillSum_atTop s rComp _ a φLo ha
    (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (fun p hp => (hLo p hp).2)
/-- Existence of a dual multiplier $\eta$ satisfying $\sum_{p \in s} \phi_p^*(\eta) = 1$. -/
theorem exists_optSplitSum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp rComm a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p)
    (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p)
    (hsumLo : ∑ p ∈ s, φLo p ≤ 1) (hsumR : 1 < ∑ p ∈ s, rComp p) :
    ∃ η : ℝ, optSplitSum s rComp rComm a φLo η = 1 := by
  rw [optSplitSum_fun_eq]; exact exists_waterFillSum_eq_one hs ha
    (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (fun p hp => (hLo p hp).2) hsumLo hsumR
/-- Uniqueness of the dual multiplier $\eta$ when $\sum_{p \in s} \underline{\phi}_p < 1$. -/
theorem existsUnique_optSplitSum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp rComm a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p)
    (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p)
    (hsumLo : ∑ p ∈ s, φLo p < 1) (hsumR : 1 < ∑ p ∈ s, rComp p) :
    ∃! η : ℝ, optSplitSum s rComp rComm a φLo η = 1 := by
  rw [optSplitSum_fun_eq]; exact existsUnique_waterFillSum_eq_one hs ha
    (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (fun p hp => (hLo p hp).2) hsumLo hsumR

/-- Lagrangian $\mathcal{L}(\phi, \delta, \gamma, \eta)$ for the optimal split problem. -/
noncomputable def splitLagrangian {ι : Type*} (s : Finset ι)
    (rComp rComm a φLo φ δ γ : ι → ℝ) (η : ℝ) : ℝ :=
  splitObj s rComp rComm a φ + ∑ p ∈ s, δ p * (φLo p - φ p) +
    ∑ p ∈ s, γ p * (φ p - rComp p) - η * (∑ p ∈ s, φ p - 1)
lemma splitLagrangian_def {ι : Type*} (s : Finset ι) (rComp rComm a φLo φ δ γ : ι → ℝ)
    (η : ℝ) : splitLagrangian s rComp rComm a φLo φ δ γ η =
      splitObj s rComp rComm a φ + ∑ p ∈ s, δ p * (φLo p - φ p) +
        ∑ p ∈ s, γ p * (φ p - rComp p) - η * (∑ p ∈ s, φ p - 1) := rfl

/-- Coordinatewise partial derivative of `splitLagrangian` away from
$\phi_p = r_p^{\mathrm{comp}}$. -/
theorem hasDerivAt_splitLagrangian_coord {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (rComp rComm a φLo φ δ γ : ι → ℝ) (η : ℝ) {p : ι} (hp : p ∈ s) (hφ : φ p ≠ rComp p) :
    HasDerivAt (fun x : ℝ => splitLagrangian s rComp rComm a φLo (Function.update φ p x) δ γ η)
      (a p * rComp p ^ 2 / (rComp p - φ p) ^ 2 + (1 / rComp p + 1 / rComm p - a p) -
        δ p + γ p - η) (φ p) := by
  let g : ι → ℝ → ℝ := fun q x => termObj (a q) (1 / rComp q + 1 / rComm q) (rComp q) x +
    δ q * (φLo q - x) + γ q * (x - rComp q) - η * x
  have hsum : ∀ x : ℝ, splitLagrangian s rComp rComm a φLo (Function.update φ p x) δ γ η =
      g p x + (∑ q ∈ s.erase p, g q (φ q) + η) := fun x => by
    have hrew : splitLagrangian s rComp rComm a φLo (Function.update φ p x) δ γ η =
        (∑ q ∈ s, g q (Function.update φ p x q)) + η := by
      simp only [splitLagrangian, splitObj, g, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.mul_sum]; ring
    rw [hrew, ← Finset.add_sum_erase s _ hp, Function.update_self, add_assoc]; congr 2
    exact Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  have hq := hasDerivAt_queuingTerm (a := a p) (b := rComp p) hφ
  have hlin1 : HasDerivAt (fun x : ℝ => (1 / rComp p + 1 / rComm p) * x)
      (1 / rComp p + 1 / rComm p) (φ p) := by
    simpa using (hasDerivAt_id (φ p)).const_mul (1 / rComp p + 1 / rComm p)
  have hlin2 : HasDerivAt (fun x : ℝ => δ p * (φLo p - x)) (-δ p) (φ p) :=
    (((hasDerivAt_const (φ p) (φLo p)).fun_sub (hasDerivAt_id (φ p))).const_mul (δ p)).congr_deriv
      (by ring)
  have hlin3 : HasDerivAt (fun x : ℝ => γ p * (x - rComp p)) (γ p) (φ p) :=
    (((hasDerivAt_id (φ p)).fun_sub (hasDerivAt_const (φ p) (rComp p))).const_mul (γ p)).congr_deriv
      (by ring)
  have hlin4 : HasDerivAt (fun x : ℝ => η * x) η (φ p) := by
    simpa using (hasDerivAt_id (φ p)).const_mul η
  have hgp : HasDerivAt (g p) (a p * rComp p ^ 2 / (rComp p - φ p) ^ 2 +
      (1 / rComp p + 1 / rComm p - a p) - δ p + γ p - η) (φ p) :=
    ((((hq.fun_add hlin1).fun_add hlin2).fun_add hlin3).fun_sub hlin4).congr_deriv (by ring)
  exact (hgp.add_const (∑ q ∈ s.erase p, g q (φ q) + η)).congr_of_eventuallyEq
    (Eventually.of_forall hsum)

/-- Dual multiplier $\delta_p(\eta)$. -/
noncomputable def optSplitMultiplierDual (rComp rComm a φLo η : ℝ) : ℝ :=
  max 0 (optSplitThreshold rComp rComm a φLo - η)
lemma optSplitMultiplierDual_def (rComp rComm a φLo η : ℝ) : optSplitMultiplierDual rComp rComm a
    φLo η = max 0 (optSplitThreshold rComp rComm a φLo - η) := rfl

/-- Complete KKT verification for the water-filling split. -/
theorem kkt_of_optSplitCoord {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {rComp rComm a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p)
    (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p) {η : ℝ}
    (hsum : optSplitSum s rComp rComm a φLo η = 1) :
    let φStar := fun p => optSplitCoord (rComp p) (rComm p) (a p) (φLo p) η
    let δ := fun p => optSplitMultiplierDual (rComp p) (rComm p) (a p) (φLo p) η
    IsSplitFeasible s rComp φLo φStar ∧ (∀ p ∈ s, 0 ≤ δ p) ∧
      (∀ p ∈ s, δ p * (φLo p - φStar p) = 0) ∧ (∀ p ∈ s, HasDerivAt
        (fun x : ℝ => splitLagrangian s rComp rComm a φLo (Function.update φStar p x) δ 0 η)
        0 (φStar p)) := by
  intro φStar δ
  refine ⟨⟨fun p hp => ⟨le_optSplitCoord _ _ _ _ _, optSplitCoord_lt (ha p hp) (hLo p hp)⟩,
      hsum⟩, fun p _ => le_max_left _ _, fun p hp => ?_, fun p hp => ?_⟩
  · have hdkkt := waterFillCoord_deriv_eq (b := 1 / rComp p + 1 / rComm p) (ha p hp)
      (lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (hLo p hp).2 (η := η)
    simpa [φStar, δ, optSplitCoord_eq_wf, optSplitMultiplierDual,
      optSplitThreshold_eq_wf] using hdkkt.2
  · have hdkkt := waterFillCoord_deriv_eq (b := 1 / rComp p + 1 / rComm p) (ha p hp)
      (lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (hLo p hp).2 (η := η)
    have hstat : a p * rComp p ^ 2 / (rComp p - φStar p) ^ 2 +
        (1 / rComp p + 1 / rComm p - a p) - δ p + (0 : ι → ℝ) p - η = 0 := by
      simp only [Pi.zero_apply]; have h1 : a p * rComp p ^ 2 / (rComp p - φStar p) ^ 2 +
          (1 / rComp p + 1 / rComm p - a p) = η + δ p := by
        simpa [φStar, δ, optSplitCoord_eq_wf, optSplitMultiplierDual,
          optSplitThreshold_eq_wf, sub_sub] using hdkkt.1
      linarith
    rw [← hstat]; exact hasDerivAt_splitLagrangian_coord s rComp rComm a φLo φStar δ 0 η hp
      (ne_of_lt (optSplitCoord_lt (ha p hp) (hLo p hp)))

/-- Any multiplier $\eta$ achieving $\sum_{p \in s} \phi_p^*(\eta) = 1$ gives a feasible global
minimizer of `splitObj`. -/
theorem isMinOn_optSplitCoord_of_sum_eq_one {ι : Type*} (s : Finset ι)
    {rComp rComm a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p)
    (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p) {η : ℝ}
    (hsum : optSplitSum s rComp rComm a φLo η = 1) :
    let φStar := fun p => optSplitCoord (rComp p) (rComm p) (a p) (φLo p) η
    IsSplitFeasible s rComp φLo φStar ∧
      IsMinOn (splitObj s rComp rComm a) {φ | IsSplitFeasible s rComp φLo φ} φStar := by
  have hobj : splitObj s rComp rComm a =
      fun φ => ∑ p ∈ s, termObj (a p) (1 / rComp p + 1 / rComm p) (rComp p) (φ p) :=
    funext fun φ => splitObj_def s rComp rComm a φ
  simp_rw [optSplitCoord_eq_wf, hobj]; rw [optSplitSum_fun_eq] at hsum
  exact isMinOn_waterFillCoord_of_sum_eq_one s ha
    (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (fun p hp => (hLo p hp).2) hsum

/-- Any global minimizer of `splitObj` agrees on `s` with the water-filling split. -/
theorem eqOn_optSplitCoord_of_isMinOn {ι : Type*} {s : Finset ι} {rComp rComm a φLo : ι → ℝ}
    (ha : ∀ p ∈ s, 0 < a p) (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p) {η : ℝ}
    (hsum : optSplitSum s rComp rComm a φLo η = 1) {φ : ι → ℝ}
    (hφ : IsSplitFeasible s rComp φLo φ)
    (hmin : IsMinOn (splitObj s rComp rComm a) {ψ | IsSplitFeasible s rComp φLo ψ} φ) :
    Set.EqOn φ (fun p => optSplitCoord (rComp p) (rComm p) (a p) (φLo p) η) s := by
  obtain ⟨hfeas, hminStar⟩ := isMinOn_optSplitCoord_of_sum_eq_one s ha hLo hsum
  exact eqOn_of_isMinOn_splitObj ha (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2)
    (convex_isSplitFeasible s rComp φLo) (fun _ hψ p hp => (hψ.1 p hp).2) hφ hfeas hmin hminStar

/-- Existence and uniqueness (up to agreement on `s`) of the global minimizer of `splitObj`. -/
theorem existsUnique_min_splitObj {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp rComm a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p)
    (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p) (hsumLo : ∑ p ∈ s, φLo p ≤ 1)
    (hsumR : 1 < ∑ p ∈ s, rComp p) : ∃ φStar : ι → ℝ, IsSplitFeasible s rComp φLo φStar ∧
      IsMinOn (splitObj s rComp rComm a) {φ | IsSplitFeasible s rComp φLo φ} φStar ∧
      ∀ φ, IsSplitFeasible s rComp φLo φ →
        IsMinOn (splitObj s rComp rComm a) {ψ | IsSplitFeasible s rComp φLo ψ} φ →
        Set.EqOn φ φStar s := by
  obtain ⟨η, hη⟩ := exists_optSplitSum_eq_one hs ha hLo hsumLo hsumR
  obtain ⟨hfeas, hmin⟩ := isMinOn_optSplitCoord_of_sum_eq_one s ha hLo hη
  exact ⟨_, hfeas, hmin, fun φ hφ hm => eqOn_optSplitCoord_of_isMinOn ha hLo hη hφ hm⟩

/-! ### M/M/1 example and zero-communication limit -/

/-- Simplification of `optSplitCoord` in the M/M/1 case $a_p = 1 / r_p^{\mathrm{comp}}$. -/
theorem optSplitCoord_mm1 (rComp rComm φLo η : ℝ) :
    optSplitCoord rComp rComm (1 / rComp) φLo η = if 1 / rComm < η then
      max (rComp * (1 - Real.sqrt ((1 / rComp) / (η - 1 / rComm)))) φLo else φLo := by
  have h1 : 1 / rComp + 1 / rComm - 1 / rComp = 1 / rComm := by ring
  have h2 : 1 / rComp + η - 1 / rComp - 1 / rComm = η - 1 / rComm := by ring
  simp only [optSplitCoord, h1, h2]

/-- Water-filling coordinate formula in the zero-communication limit. -/
noncomputable def optSplitNoCommCoord (rComp a φLo η : ℝ) : ℝ :=
  if 1 / rComp - a < η then max (rComp * (1 - Real.sqrt (a / (a + η - 1 / rComp)))) φLo else φLo
lemma optSplitNoCommCoord_def (rComp a φLo η : ℝ) : optSplitNoCommCoord rComp a φLo η =
    if 1 / rComp - a < η then
      max (rComp * (1 - Real.sqrt (a / (a + η - 1 / rComp)))) φLo else φLo := rfl

/-- Sum of zero-communication water-filling coordinates over `s`. -/
noncomputable def optSplitNoCommSum {ι : Type*} (s : Finset ι)
    (rComp a φLo : ι → ℝ) (η : ℝ) : ℝ :=
  ∑ p ∈ s, optSplitNoCommCoord (rComp p) (a p) (φLo p) η
lemma optSplitNoCommSum_def {ι : Type*} (s : Finset ι) (rComp a φLo : ι → ℝ) (η : ℝ) :
    optSplitNoCommSum s rComp a φLo η =
      ∑ p ∈ s, optSplitNoCommCoord (rComp p) (a p) (φLo p) η := rfl

/-- Active-worker multiplier threshold in the zero-communication limit. -/
noncomputable def optSplitNoCommThreshold (rComp a φLo : ℝ) : ℝ :=
  a * rComp ^ 2 / (rComp - φLo) ^ 2 + (1 / rComp - a)
lemma optSplitNoCommThreshold_def (rComp a φLo : ℝ) : optSplitNoCommThreshold rComp a φLo =
    a * rComp ^ 2 / (rComp - φLo) ^ 2 + (1 / rComp - a) := rfl

private lemma optSplitNoCommCoord_fun_eq (rComp a φLo : ℝ) :
    optSplitNoCommCoord rComp a φLo = waterFillCoord rComp (1 / rComp) a φLo := rfl
private lemma optSplitCoord_eq_noComm_sub (rComp rComm a φLo η : ℝ) :
    optSplitCoord rComp rComm a φLo η = optSplitNoCommCoord rComp a φLo (η - 1 / rComm) := by
  have h1 : (1 / rComp + 1 / rComm - a < η) ↔ (1 / rComp - a < η - 1 / rComm) :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  have h2 : a + η - 1 / rComp - 1 / rComm = a + (η - 1 / rComm) - 1 / rComp := by ring
  simp only [optSplitCoord, optSplitNoCommCoord, h1, h2]
theorem monotone_optSplitNoCommCoord {rComp a φLo : ℝ} (ha : 0 < a)
    (hLo : 0 ≤ φLo ∧ φLo < rComp) : Monotone (optSplitNoCommCoord rComp a φLo) :=
  monotone_waterFillCoord ha (lt_of_le_of_lt hLo.1 hLo.2) hLo.2
theorem continuous_optSplitNoCommCoord {rComp a φLo : ℝ} (ha : 0 < a)
    (hLo : 0 ≤ φLo ∧ φLo < rComp) : Continuous (optSplitNoCommCoord rComp a φLo) :=
  continuous_waterFillCoord ha (lt_of_le_of_lt hLo.1 hLo.2) hLo.2
theorem exists_optSplitNoCommSum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p)
    (hsumLo : ∑ p ∈ s, φLo p ≤ 1) (hsumR : 1 < ∑ p ∈ s, rComp p) :
    ∃ η : ℝ, optSplitNoCommSum s rComp a φLo η = 1 :=
  exists_waterFillSum_eq_one hs ha (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2)
    (fun p hp => (hLo p hp).2) hsumLo hsumR
theorem existsUnique_optSplitNoCommSum_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p)
    (hsumLo : ∑ p ∈ s, φLo p < 1) (hsumR : 1 < ∑ p ∈ s, rComp p) :
    ∃! η : ℝ, optSplitNoCommSum s rComp a φLo η = 1 :=
  existsUnique_waterFillSum_eq_one hs ha (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2)
    (fun p hp => (hLo p hp).2) hsumLo hsumR
theorem isMinOn_optSplitNoCommCoord_of_sum_eq_one {ι : Type*} (s : Finset ι)
    {rComp a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p)
    {η : ℝ} (hsum : optSplitNoCommSum s rComp a φLo η = 1) :
    let φStar := fun p => optSplitNoCommCoord (rComp p) (a p) (φLo p) η
    IsSplitFeasible s rComp φLo φStar ∧
      IsMinOn (splitObjNoComm s rComp a) {φ | IsSplitFeasible s rComp φLo φ} φStar := by
  have hobj : splitObjNoComm s rComp a =
      fun φ => ∑ p ∈ s, termObj (a p) (1 / rComp p) (rComp p) (φ p) :=
    funext fun φ => splitObjNoComm_def s rComp a φ
  rw [hobj]; exact isMinOn_waterFillCoord_of_sum_eq_one s ha
    (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2) (fun p hp => (hLo p hp).2) hsum
theorem existsUnique_min_splitObjNoComm {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p)
    (hsumLo : ∑ p ∈ s, φLo p ≤ 1) (hsumR : 1 < ∑ p ∈ s, rComp p) :
    ∃ φStar : ι → ℝ, IsSplitFeasible s rComp φLo φStar ∧
      IsMinOn (splitObjNoComm s rComp a) {φ | IsSplitFeasible s rComp φLo φ} φStar ∧
      ∀ φ, IsSplitFeasible s rComp φLo φ →
        IsMinOn (splitObjNoComm s rComp a) {ψ | IsSplitFeasible s rComp φLo ψ} φ →
        Set.EqOn φ φStar s := by
  obtain ⟨η, hη⟩ := exists_optSplitNoCommSum_eq_one hs ha hLo hsumLo hsumR
  obtain ⟨hfeas, hmin⟩ := isMinOn_optSplitNoCommCoord_of_sum_eq_one s ha hLo hη
  exact ⟨_, hfeas, hmin, fun φ hφ hm =>
    eqOn_of_isMinOn_splitObjLin ha (fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2)
      (convex_isSplitFeasible s rComp φLo) (fun _ hψ p hp => (hψ.1 p hp).2) hφ hfeas hm hmin⟩

/-- Pointwise convergence of `optSplitCoord` to `optSplitNoCommCoord` as $r_p^{\mathrm{comm}}
\to \infty$. -/
theorem tendsto_optSplitCoord_atTop_rComm {rComp a φLo η : ℝ} (ha : 0 < a)
    (hLo : 0 ≤ φLo ∧ φLo < rComp) : Tendsto (fun rComm : ℝ => optSplitCoord rComp rComm a φLo η)
      atTop (𝓝 (optSplitNoCommCoord rComp a φLo η)) := by
  simp_rw [optSplitCoord_eq_noComm_sub]
  have hlim : Tendsto (fun rComm : ℝ => η - 1 / rComm) atTop (𝓝 η) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).div_atTop tendsto_id)
  exact (continuous_optSplitNoCommCoord ha hLo).continuousAt.tendsto.comp hlim

/-- Explicit $O(1/c)$ dual-multiplier sandwich: if $\forall p \in s,\, c \le r_p^{\mathrm{comm}}$
with $c > 0$ and $\sum \underline{\phi}_p < 1$, then $\eta_0 \le \eta \le \eta_0 + 1 / c$. -/
theorem optSplitMultiplier_sub_noComm_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp rComm a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p)
    (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p) (hsumLo : ∑ p ∈ s, φLo p < 1) {c : ℝ}
    (hc : 0 < c) (hrComm : ∀ p ∈ s, c ≤ rComm p) {η η₀ : ℝ}
    (hη : optSplitSum s rComp rComm a φLo η = 1) (hη₀ : optSplitNoCommSum s rComp a φLo η₀ = 1) :
    η₀ ≤ η ∧ η ≤ η₀ + 1 / c := by
  have hr : ∀ p ∈ s, 0 < rComp p := fun p hp => lt_of_le_of_lt (hLo p hp).1 (hLo p hp).2
  have hlt : ∀ p ∈ s, φLo p < rComp p := fun p hp => (hLo p hp).2
  have hθ₀ := waterFillThreshold_lt_of_sum_eq_one hs ha hr hlt hsumLo hη₀
  have hmono := monotone_waterFillSum s rComp (fun p => 1 / rComp p) a φLo ha hr hlt
  have hstrict := strictMonoOn_waterFillSum hs (b := fun p => 1 / rComp p) ha hr hlt
  have hsand_lo : waterFillSum s rComp (fun p => 1 / rComp p) a φLo (η - 1 / c) ≤ 1 := by
    rw [optSplitSum_def] at hη
    refine (Finset.sum_le_sum fun p hp => ?_).trans_eq hη
    rw [optSplitCoord_eq_noComm_sub]
    exact monotone_optSplitNoCommCoord (ha p hp) (hLo p hp)
      (by linarith [one_div_le_one_div_of_le hc (hrComm p hp)])
  have hsand_hi : 1 ≤ waterFillSum s rComp (fun p => 1 / rComp p) a φLo η := by
    rw [optSplitSum_def] at hη
    refine hη.symm.trans_le (Finset.sum_le_sum fun p hp => ?_)
    rw [optSplitCoord_eq_noComm_sub]
    exact monotone_optSplitNoCommCoord (ha p hp) (hLo p hp)
      (by linarith [one_div_pos.mpr (lt_of_lt_of_le hc (hrComm p hp))])
  have hη₀' : waterFillSum s rComp (fun p => 1 / rComp p) a φLo η₀ = 1 := hη₀
  refine ⟨?_, ?_⟩
  · by_contra hlt_η
    let u := max (s.inf' hs fun p => waterFillThreshold (rComp p) (1 / rComp p) (a p) (φLo p)) η
    have h1 : waterFillSum s rComp (fun p => 1 / rComp p) a φLo η ≤
        waterFillSum s rComp (fun p => 1 / rComp p) a φLo u := hmono (le_max_right _ _)
    have h2 := hstrict (le_max_left _ _) hθ₀.le (max_lt hθ₀ (not_le.mp hlt_η))
    linarith
  · by_contra hgt_η
    have hlt_η' : η₀ < η - 1 / c := by linarith [not_le.mp hgt_η]
    have hlt' := hstrict hθ₀.le (le_trans hθ₀.le hlt_η'.le) hlt_η'
    linarith

/-- Convergence of the optimal split with communication to the optimal zero-communication split
as the minimum communication rate $c \to \infty$. -/
theorem tendsto_optSplit_noComm {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {rComp a φLo : ι → ℝ} (ha : ∀ p ∈ s, 0 < a p) (hLo : ∀ p ∈ s, 0 ≤ φLo p ∧ φLo p < rComp p)
    (hsumLo : ∑ p ∈ s, φLo p < 1) {η₀ : ℝ} (hη₀ : optSplitNoCommSum s rComp a φLo η₀ = 1)
    {rComm : ℝ → ι → ℝ} (hrComm : ∀ᶠ c in atTop, ∀ p ∈ s, c ≤ rComm c p)
    {η : ℝ → ℝ} (hη : ∀ᶠ c in atTop, optSplitSum s rComp (rComm c) a φLo (η c) = 1) :
    ∀ p ∈ s, Tendsto (fun c : ℝ => optSplitCoord (rComp p) (rComm c p) (a p) (φLo p) (η c))
      atTop (𝓝 (optSplitNoCommCoord (rComp p) (a p) (φLo p) η₀)) := by
  intro p hp
  have harg : Tendsto (fun c : ℝ => η c - 1 / rComm c p) atTop (𝓝 η₀) := by
    have hbound : ∀ᶠ c in atTop, |η c - 1 / rComm c p - η₀| ≤ 1 / c := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hrComm, hη] with c hc hrc hsumc
      have hsand := optSplitMultiplier_sub_noComm_le hs ha hLo hsumLo hc hrc hsumc hη₀
      have hpos := one_div_pos.mpr (lt_of_lt_of_le hc (hrc p hp))
      have hle := one_div_le_one_div_of_le hc (hrc p hp); rw [abs_le]; constructor <;> linarith
    have habs := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).div_atTop tendsto_id)
      (Eventually.of_forall fun _ => abs_nonneg _) hbound
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  exact ((continuous_optSplitNoCommCoord (ha p hp) (hLo p hp)).continuousAt.tendsto.comp
    harg).congr fun c => by dsimp only [Function.comp_apply]; rw [optSplitCoord_eq_noComm_sub]

/-! ### M/M/1 zero-communication threshold sorting and repaired prefix theorem -/

/-- Threshold $r / (r - \underline{\phi})^2$ governing M/M/1 zero-communication activation. -/
noncomputable def mm1Threshold (r φLo : ℝ) : ℝ := r / (r - φLo) ^ 2
lemma mm1Threshold_def (r φLo : ℝ) : mm1Threshold r φLo = r / (r - φLo) ^ 2 := rfl

/-- Strict antitonicity of $r \mapsto r / (r - c)^2$ on $(c, \infty)$ when $0 \le c$. -/
theorem strictAntiOn_mm1Threshold {c : ℝ} (hc : 0 ≤ c) :
    StrictAntiOn (fun r => mm1Threshold r c) (Ioi c) := by
  intro r₁ hr₁ r₂ hr₂ h₁₂
  have hsub₁ := sub_pos.mpr hr₁.out; have hsub₂ := sub_pos.mpr hr₂.out
  have hr₁_pos := lt_of_le_of_lt hc hr₁.out; have hr₂_pos := lt_of_le_of_lt hc hr₂.out
  simp only [mm1Threshold]; rw [div_lt_div_iff₀ (pow_pos hsub₂ 2) (pow_pos hsub₁ 2)]
  have hquad : c ^ 2 < r₁ * r₂ := by nlinarith
  have hdiff := mul_pos (sub_pos.mpr h₁₂) (sub_pos.mpr hquad); nlinarith

/-- Closed-form prefix multiplier $\eta(p^+)$ for 0-indexed workers `0 ≤ p < P`. -/
noncomputable def etaPrefix (P : ℕ) (r φLo : ℕ → ℝ) (pPlus : ℕ) : ℝ :=
  ((∑ p ∈ Finset.range pPlus, Real.sqrt (r p)) /
    (∑ p ∈ Finset.range pPlus, r p + ∑ p ∈ Finset.Ico pPlus P, φLo p - 1)) ^ 2
lemma etaPrefix_def (P : ℕ) (r φLo : ℕ → ℝ) (pPlus : ℕ) : etaPrefix P r φLo pPlus =
    ((∑ p ∈ Finset.range pPlus, Real.sqrt (r p)) /
      (∑ p ∈ Finset.range pPlus, r p + ∑ p ∈ Finset.Ico pPlus P, φLo p - 1)) ^ 2 := rfl

private lemma optSplitNoCommThreshold_mm1 {r φLo : ℝ} (hr : r ≠ 0) :
    optSplitNoCommThreshold r (1 / r) φLo = mm1Threshold r φLo := by
  simp only [optSplitNoCommThreshold, mm1Threshold]; field_simp [hr]; ring

private lemma optSplitNoCommCoord_mm1_active {r φLo η : ℝ} (hr : 0 < r) (hlt : φLo < r)
    (hη : mm1Threshold r φLo < η) :
    optSplitNoCommCoord r (1 / r) φLo η = r * (1 - Real.sqrt (1 / (η * r))) := by
  have ha : 0 < 1 / r := one_div_pos.mpr hr
  have hth : optSplitNoCommThreshold r (1 / r) φLo ≤ η := by
    rw [optSplitNoCommThreshold_mm1 hr.ne']; exact hη.le
  rw [optSplitNoCommCoord_fun_eq, waterFillCoord_eq_ite_threshold ha hr hlt]
  change (if optSplitNoCommThreshold r (1 / r) φLo ≤ η then _ else _) = _
  simp only [hth, ↓reduceIte]
  have hη_pos := lt_trans (div_pos hr (pow_pos (sub_pos.mpr hlt) 2)) hη
  rw [show (1 / r) / (1 / r + η - 1 / r) = 1 / (η * r) by field_simp [hr.ne', hη_pos.ne']; ring]

private lemma optSplitNoCommCoord_mm1_inactive {r φLo η : ℝ} (hr : 0 < r) (hlt : φLo < r)
    (hη : η ≤ mm1Threshold r φLo) : optSplitNoCommCoord r (1 / r) φLo η = φLo := by
  have ha : 0 < 1 / r := one_div_pos.mpr hr
  have hth : ¬ optSplitNoCommThreshold r (1 / r) φLo < η := by
    rw [optSplitNoCommThreshold_mm1 hr.ne']; exact not_lt.mpr hη
  rw [optSplitNoCommCoord_fun_eq, waterFillCoord_eq_ite_lt_threshold ha hr hlt]
  change (if optSplitNoCommThreshold r (1 / r) φLo < η then _ else _) = _
  simp only [hth, ↓reduceIte]

private lemma mm1_active_term_eq {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    r * (1 - Real.sqrt (1 / (η * r))) = r - Real.sqrt r / Real.sqrt η := by
  have h1 : r * Real.sqrt (1 / (η * r)) = Real.sqrt r / Real.sqrt η := by
    refine (sq_eq_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg _))
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hr.le, Real.sq_sqrt hη.le]
    field_simp [hr.ne', hη.ne']
  linarith

private lemma mm1_active_sum_eq {pStar : ℕ} {r : ℕ → ℝ} {η : ℝ}
    (hr : ∀ p ∈ Finset.range pStar, 0 < r p) (hη : 0 < η) :
    ∑ p ∈ Finset.range pStar, r p * (1 - Real.sqrt (1 / (η * r p))) =
      ∑ p ∈ Finset.range pStar, r p -
        (∑ p ∈ Finset.range pStar, Real.sqrt (r p)) / Real.sqrt η := by
  rw [Finset.sum_congr rfl fun p hp => mm1_active_term_eq (hr p hp) hη, Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma mm1_cutoff_match_and_sum {P : ℕ} {r φLo : ℕ → ℝ}
    (hLo : ∀ p < P, 0 ≤ φLo p ∧ φLo p < r p)
    (hsort : ∀ i j, i ≤ j → j < P → mm1Threshold (r i) (φLo i) ≤ mm1Threshold (r j) (φLo j))
    {pStar : ℕ} (hp_lo : 1 ≤ pStar) (hp_hi : pStar ≤ P)
    (hden : 1 < ∑ p ∈ Finset.range pStar, r p + ∑ p ∈ Finset.Ico pStar P, φLo p)
    (hlb : mm1Threshold (r (pStar - 1)) (φLo (pStar - 1)) < etaPrefix P r φLo pStar)
    (hub : pStar = P ∨ etaPrefix P r φLo pStar ≤ mm1Threshold (r pStar) (φLo pStar)) :
    let η := etaPrefix P r φLo pStar
    let φStar := fun p => if p < pStar then r p * (1 - Real.sqrt (1 / (η * r p))) else φLo p
    (∀ p ∈ Finset.range P, φStar p = optSplitNoCommCoord (r p) (1 / r p) (φLo p) η) ∧
      optSplitNoCommSum (Finset.range P) r (fun p => 1 / r p) φLo η = 1 := by
  intro η φStar
  have hr : ∀ p ∈ Finset.range P, 0 < r p := fun p hp =>
    lt_of_le_of_lt (hLo p (Finset.mem_range.mp hp)).1 (hLo p (Finset.mem_range.mp hp)).2
  have hp0 : pStar - 1 < P := Nat.lt_of_lt_of_le (Nat.sub_lt hp_lo Nat.zero_lt_one) hp_hi
  have hη_pos : 0 < η := lt_trans (div_pos (hr (pStar - 1) (Finset.mem_range.mpr hp0))
    (pow_pos (sub_pos.mpr (hLo (pStar - 1) hp0).2) 2)) hlb
  have hA_pos : 0 < ∑ p ∈ Finset.range pStar, Real.sqrt (r p) := Finset.sum_pos
    (fun p hp => Real.sqrt_pos.mpr (hr p (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hp) hp_hi)))) ⟨0, Finset.mem_range.mpr hp_lo⟩
  have hD_pos : 0 < ∑ p ∈ Finset.range pStar, r p + ∑ p ∈ Finset.Ico pStar P, φLo p - 1 := by
    linarith
  have hsqrt_η : Real.sqrt η = (∑ p ∈ Finset.range pStar, Real.sqrt (r p)) /
      (∑ p ∈ Finset.range pStar, r p + ∑ p ∈ Finset.Ico pStar P, φLo p - 1) :=
    Real.sqrt_sq (div_nonneg hA_pos.le hD_pos.le)
  have hmatch : ∀ p ∈ Finset.range P,
      φStar p = optSplitNoCommCoord (r p) (1 / r p) (φLo p) η := fun p hp => by
    have hp' := Finset.mem_range.mp hp
    by_cases hlt : p < pStar
    · simp only [φStar, hlt, ↓reduceIte]; exact (optSplitNoCommCoord_mm1_active (hr p hp)
        (hLo p hp').2 (lt_of_le_of_lt (hsort p (pStar - 1) (Nat.le_pred_of_lt hlt) hp0) hlb)).symm
    · have hge := Nat.le_of_not_lt hlt
      rcases hub with heq | hub'
      · exfalso; omega
      · simp only [φStar, hlt, ↓reduceIte]; exact (optSplitNoCommCoord_mm1_inactive (hr p hp)
          (hLo p hp').2 (le_trans hub' (hsort pStar p hge hp'))).symm
  have hsum_act : ∑ p ∈ Finset.range pStar, φStar p = ∑ p ∈ Finset.range pStar, r p -
      (∑ p ∈ Finset.range pStar, Real.sqrt (r p)) / Real.sqrt η :=
    (Finset.sum_congr rfl fun p hp => by
      simp only [φStar, Finset.mem_range.mp hp, ↓reduceIte]).trans
      (mm1_active_sum_eq (fun p hp =>
        hr p (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hp) hp_hi))) hη_pos)
  have hsum_inact : ∑ p ∈ Finset.Ico pStar P, φStar p = ∑ p ∈ Finset.Ico pStar P, φLo p :=
    Finset.sum_congr rfl fun p hp => by
      simp only [φStar, not_lt.mpr (Finset.mem_Ico.mp hp).1, ↓reduceIte]
  have hsum_eq : ∑ p ∈ Finset.range P, φStar p = 1 := by
    rw [← Finset.sum_range_add_sum_Ico φStar hp_hi, hsum_act, hsum_inact, hsqrt_η]
    field_simp [hA_pos.ne', hD_pos.ne']; ring
  exact ⟨hmatch, by rw [optSplitNoCommSum_def, ← Finset.sum_congr rfl hmatch]; exact hsum_eq⟩

private lemma isMinOn_mm1_of_sum_eq_one {P : ℕ} {r φLo φStar : ℕ → ℝ} {η : ℝ}
    (hLo : ∀ p < P, 0 ≤ φLo p ∧ φLo p < r p)
    (hmatch : ∀ p ∈ Finset.range P, φStar p = optSplitNoCommCoord (r p) (1 / r p) (φLo p) η)
    (hsum : optSplitNoCommSum (Finset.range P) r (fun p => 1 / r p) φLo η = 1) :
    IsSplitFeasible (Finset.range P) r φLo φStar ∧ IsMinOn (splitObjNoComm (Finset.range P) r
      (fun p => 1 / r p)) {φ | IsSplitFeasible (Finset.range P) r φLo φ} φStar := by
  have ha : ∀ p ∈ Finset.range P, 0 < 1 / r p := fun p hp => one_div_pos.mpr
    (lt_of_le_of_lt (hLo p (Finset.mem_range.mp hp)).1 (hLo p (Finset.mem_range.mp hp)).2)
  obtain ⟨hfeas, hmin⟩ := isMinOn_optSplitNoCommCoord_of_sum_eq_one (Finset.range P) ha
    (fun p hp => hLo p (Finset.mem_range.mp hp)) hsum
  refine ⟨isSplitFeasible_congr_eqOn (fun _ hp => (hmatch _ hp).symm) hfeas, fun φ hφ => ?_⟩
  calc splitObjNoComm (Finset.range P) r (fun p => 1 / r p) φStar
      = splitObjNoComm (Finset.range P) r (fun p => 1 / r p)
          (fun p => optSplitNoCommCoord (r p) (1 / r p) (φLo p) η) :=
        Finset.sum_congr rfl fun p hp => by rw [hmatch p hp]
    _ ≤ splitObjNoComm (Finset.range P) r (fun p => 1 / r p) φ := hmin hφ

/-- Sufficiency of a threshold cutoff `pStar` with positive prefix denominator. -/
theorem isMinOn_of_mm1_cutoff {P : ℕ} (r φLo : ℕ → ℝ) (hLo : ∀ p < P, 0 ≤ φLo p ∧ φLo p < r p)
    (hsort : ∀ i j, i ≤ j → j < P → mm1Threshold (r i) (φLo i) ≤ mm1Threshold (r j) (φLo j))
    {pStar : ℕ} (hp_lo : 1 ≤ pStar) (hp_hi : pStar ≤ P)
    (hden : 1 < ∑ p ∈ Finset.range pStar, r p + ∑ p ∈ Finset.Ico pStar P, φLo p)
    (hlb : mm1Threshold (r (pStar - 1)) (φLo (pStar - 1)) < etaPrefix P r φLo pStar)
    (hub : pStar = P ∨ etaPrefix P r φLo pStar ≤ mm1Threshold (r pStar) (φLo pStar)) :
    let η := etaPrefix P r φLo pStar
    let φStar := fun p => if p < pStar then r p * (1 - Real.sqrt (1 / (η * r p))) else φLo p
    IsSplitFeasible (Finset.range P) r φLo φStar ∧ IsMinOn (splitObjNoComm (Finset.range P) r
      (fun p => 1 / r p)) {φ | IsSplitFeasible (Finset.range P) r φLo φ} φStar := by
  obtain ⟨hmatch, hsum⟩ := mm1_cutoff_match_and_sum hLo hsort hp_lo hp_hi hden hlb hub
  exact isMinOn_mm1_of_sum_eq_one hLo hmatch hsum

/-- Repaired M/M/1 zero-communication optimal split theorem for general lower bounds sorted by
non-decreasing threshold $r_p / (r_p - \underline{\phi}_p)^2$. -/
theorem optSplitNoComm_mm1_repaired_general {P : ℕ} (hP : 0 < P) (r φLo : ℕ → ℝ)
    (hLo : ∀ p < P, 0 ≤ φLo p ∧ φLo p < r p)
    (hsort : ∀ i j, i ≤ j → j < P → mm1Threshold (r i) (φLo i) ≤ mm1Threshold (r j) (φLo j))
    (hsumLo : ∑ p ∈ Finset.range P, φLo p ≤ 1) (hsumR : 1 < ∑ p ∈ Finset.range P, r p) :
    (∑ p ∈ Finset.range P, φLo p = 1 → IsSplitFeasible (Finset.range P) r φLo φLo ∧
      IsMinOn (splitObjNoComm (Finset.range P) r (fun p => 1 / r p))
        {φ | IsSplitFeasible (Finset.range P) r φLo φ} φLo ∧
      ∀ φ, IsSplitFeasible (Finset.range P) r φLo φ → Set.EqOn φ φLo (Finset.range P)) ∧
    (∑ p ∈ Finset.range P, φLo p < 1 →
      ∃! pStar : ℕ, (1 ≤ pStar ∧ pStar ≤ P) ∧
        (1 < ∑ p ∈ Finset.range pStar, r p + ∑ p ∈ Finset.Ico pStar P, φLo p) ∧
        mm1Threshold (r (pStar - 1)) (φLo (pStar - 1)) < etaPrefix P r φLo pStar ∧
        (pStar = P ∨ etaPrefix P r φLo pStar ≤ mm1Threshold (r pStar) (φLo pStar)) ∧
        let η := etaPrefix P r φLo pStar
        let φStar := fun p => if p < pStar then r p * (1 - Real.sqrt (1 / (η * r p))) else φLo p
        IsSplitFeasible (Finset.range P) r φLo φStar ∧
        IsMinOn (splitObjNoComm (Finset.range P) r (fun p => 1 / r p))
          {φ | IsSplitFeasible (Finset.range P) r φLo φ} φStar ∧
        ∀ φ, IsSplitFeasible (Finset.range P) r φLo φ →
          IsMinOn (splitObjNoComm (Finset.range P) r (fun p => 1 / r p))
            {ψ | IsSplitFeasible (Finset.range P) r φLo ψ} φ →
          Set.EqOn φ φStar (Finset.range P)) := by
  have hs : (Finset.range P).Nonempty := ⟨0, Finset.mem_range.mpr hP⟩
  have hr : ∀ p ∈ Finset.range P, 0 < r p := fun p hp =>
    lt_of_le_of_lt (hLo p (Finset.mem_range.mp hp)).1 (hLo p (Finset.mem_range.mp hp)).2
  have ha : ∀ p ∈ Finset.range P, 0 < 1 / r p := fun p hp => one_div_pos.mpr (hr p hp)
  constructor
  · intro hEq
    have huniq : ∀ φ, IsSplitFeasible (Finset.range P) r φLo φ →
        Set.EqOn φ φLo (Finset.range P) := fun φ hφ p hp => sub_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun q hq => sub_nonneg.mpr (hφ.1 q hq).1).mp
        (by rw [Finset.sum_sub_distrib, hφ.2, hEq, sub_self]) p hp)
    exact ⟨⟨fun p hp => ⟨le_rfl, (hLo p (Finset.mem_range.mp hp)).2⟩, hEq⟩, fun φ hφ =>
      le_of_eq (Finset.sum_congr rfl fun p hp => by rw [huniq φ hφ hp]), huniq⟩
  · intro hLt
    obtain ⟨η, hη, hη_uniq⟩ := existsUnique_optSplitNoCommSum_eq_one hs ha
      (fun p hp => hLo p (Finset.mem_range.mp hp)) hLt hsumR
    let S := (Finset.range P).filter (fun p => mm1Threshold (r p) (φLo p) < η)
    have hS_ne : S.Nonempty := by
      by_contra hS_emp; rw [Finset.not_nonempty_iff_eq_empty] at hS_emp
      have hsum_eq : optSplitNoCommSum (Finset.range P) r (fun p => 1 / r p) φLo η =
          ∑ p ∈ Finset.range P, φLo p := Finset.sum_congr rfl fun p hp =>
        optSplitNoCommCoord_mm1_inactive (hr p hp) (hLo p (Finset.mem_range.mp hp)).2
          (not_lt.mp fun hlt => by have : p ∈ S := Finset.mem_filter.mpr ⟨hp, hlt⟩; simp_all)
      linarith
    let pStar := S.max' hS_ne + 1
    have hmax_mem := S.max'_mem hS_ne
    have hmax_lt_P : S.max' hS_ne < P := Finset.mem_range.mp (Finset.mem_filter.mp hmax_mem).1
    have hp_lo : 1 ≤ pStar := Nat.succ_le_succ (Nat.zero_le _)
    have hp_hi : pStar ≤ P := hmax_lt_P
    have hS_eq : S = Finset.range pStar := by
      ext p; simp only [Finset.mem_range, pStar]; refine ⟨fun hpS => Nat.lt_succ_of_le
        (Finset.le_max' S p hpS), fun hp_lt => ?_⟩
      have hle := Nat.lt_succ_iff.mp hp_lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hle hmax_lt_P),
        lt_of_le_of_lt (hsort p (S.max' hS_ne) hle hmax_lt_P) (Finset.mem_filter.mp hmax_mem).2⟩
    have hlb : mm1Threshold (r (pStar - 1)) (φLo (pStar - 1)) < η :=
      (Finset.mem_filter.mp hmax_mem).2
    have hub : pStar = P ∨ η ≤ mm1Threshold (r pStar) (φLo pStar) := by
      by_cases heq : pStar = P
      · exact Or.inl heq
      · right; by_contra hlt_η
        have hmem : pStar ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_of_le_of_ne hp_hi heq), not_le.mp hlt_η⟩
        rw [hS_eq, Finset.mem_range] at hmem; exact lt_irrefl pStar hmem
    have hη_pos : 0 < η := lt_trans (div_pos (hr (pStar - 1) (Finset.mem_range.mpr hmax_lt_P))
      (pow_pos (sub_pos.mpr (hLo (pStar - 1) hmax_lt_P).2) 2)) hlb
    have hsum_act : ∑ p ∈ Finset.range pStar, optSplitNoCommCoord (r p) (1 / r p) (φLo p) η =
        ∑ p ∈ Finset.range pStar, r p -
          (∑ p ∈ Finset.range pStar, Real.sqrt (r p)) / Real.sqrt η :=
      (Finset.sum_congr rfl fun p hp => by
        have hpS : p ∈ S := hS_eq ▸ hp
        have hpP := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
        exact optSplitNoCommCoord_mm1_active (hr p (Finset.mem_range.mpr hpP)) (hLo p hpP).2
          (Finset.mem_filter.mp hpS).2).trans (mm1_active_sum_eq (fun p hp =>
        hr p (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hp) hp_hi))) hη_pos)
    have hsum_inact : ∑ p ∈ Finset.Ico pStar P, optSplitNoCommCoord (r p) (1 / r p) (φLo p) η =
        ∑ p ∈ Finset.Ico pStar P, φLo p := Finset.sum_congr rfl fun p hp =>
      optSplitNoCommCoord_mm1_inactive (hr p (Finset.mem_range.mpr (Finset.mem_Ico.mp hp).2))
        (hLo p (Finset.mem_Ico.mp hp).2).2 (not_lt.mp fun hlt_η => by
          have : p ∉ S := by rw [hS_eq, Finset.mem_range]; exact not_lt.mpr (Finset.mem_Ico.mp hp).1
          exact this (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hp).2, hlt_η⟩))
    have hA_pos : 0 < ∑ p ∈ Finset.range pStar, Real.sqrt (r p) := Finset.sum_pos
      (fun p hp => Real.sqrt_pos.mpr (hr p (Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hp) hp_hi)))) ⟨0, Finset.mem_range.mpr hp_lo⟩
    have hD_eq : ∑ p ∈ Finset.range pStar, r p + ∑ p ∈ Finset.Ico pStar P, φLo p - 1 =
        (∑ p ∈ Finset.range pStar, Real.sqrt (r p)) / Real.sqrt η := by
      have h1 := hη
      rw [optSplitNoCommSum_def, ← Finset.sum_range_add_sum_Ico _ hp_hi, hsum_act, hsum_inact] at h1
      linarith
    have hden : 1 < ∑ p ∈ Finset.range pStar, r p + ∑ p ∈ Finset.Ico pStar P, φLo p := by
      linarith [div_pos hA_pos (Real.sqrt_pos.mpr hη_pos)]
    have hη_eq : η = etaPrefix P r φLo pStar := by
      rw [etaPrefix_def, hD_eq, show (∑ p ∈ Finset.range pStar, Real.sqrt (r p)) /
        ((∑ p ∈ Finset.range pStar, Real.sqrt (r p)) / Real.sqrt η) = Real.sqrt η by
          field_simp [hA_pos.ne', (Real.sqrt_pos.mpr hη_pos).ne'], Real.sq_sqrt hη_pos.le]
    have hub' : pStar = P ∨ etaPrefix P r φLo pStar ≤ mm1Threshold (r pStar) (φLo pStar) := by
      rcases hub with h | h
      · exact Or.inl h
      · exact Or.inr (hη_eq ▸ h)
    obtain ⟨hfeas, hmin⟩ :=
      isMinOn_of_mm1_cutoff r φLo hLo hsort hp_lo hp_hi hden (hη_eq ▸ hlb) hub'
    refine ⟨pStar, ⟨⟨hp_lo, hp_hi⟩, hden, hη_eq ▸ hlb, hub', hfeas, hmin, fun φ hφ hm =>
      eqOn_of_isMinOn_splitObjLin ha hr (convex_isSplitFeasible (Finset.range P) r φLo)
        (fun _ hψ p hp => (hψ.1 p hp).2) hφ hfeas hm hmin⟩, ?_⟩
    rintro p' ⟨⟨hp'_lo, hp'_hi⟩, hden', hlb'', hub'', _, _, _⟩
    obtain ⟨_, hopt'⟩ := mm1_cutoff_match_and_sum hLo hsort hp'_lo hp'_hi hden' hlb'' hub''
    have hη'_eq := hη_uniq _ hopt'
    have hS'_eq : S = Finset.range p' := by
      ext p; simp only [S, Finset.mem_filter, Finset.mem_range]; constructor
      · rintro ⟨hpP, hlt⟩; rw [← hη'_eq] at hlt; by_contra hnot; have hge := not_lt.mp hnot
        rcases hub'' with rfl | hub'''
        · exact not_lt.mpr hge hpP
        · linarith [hsort p' p hge hpP]
      · intro hp_lt; refine ⟨lt_of_lt_of_le hp_lt hp'_hi, ?_⟩; rw [← hη'_eq]
        exact lt_of_le_of_lt (hsort p (p' - 1) (Nat.le_pred_of_lt hp_lt)
          (Nat.lt_of_lt_of_le (Nat.sub_lt hp'_lo Nat.zero_lt_one) hp'_hi)) hlb''
    rw [← Finset.card_range p', ← hS'_eq, hS_eq, Finset.card_range]
/-- Repaired M/M/1 zero-communication optimal split theorem for a constant lower bound
$\underline{\phi}_p = c \ge 0$ sorted by non-increasing $r_0 \ge \dots \ge r_{P-1}$. -/
theorem optSplitNoComm_mm1_repaired_const {P : ℕ} (hP : 0 < P) (r : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hr_gt : ∀ p < P, c < r p) (hr_sort : ∀ i j, i ≤ j → j < P → r j ≤ r i)
    (hsumLo : (P : ℝ) * c < 1) (hsumR : 1 < ∑ p ∈ Finset.range P, r p) :
    ∃! pStar : ℕ, (1 ≤ pStar ∧ pStar ≤ P) ∧
      (1 < ∑ p ∈ Finset.range pStar, r p + ((P - pStar : ℕ) : ℝ) * c) ∧
      mm1Threshold (r (pStar - 1)) c < etaPrefix P r (fun _ => c) pStar ∧
      (pStar = P ∨ etaPrefix P r (fun _ => c) pStar ≤ mm1Threshold (r pStar) c) ∧
      let η := etaPrefix P r (fun _ => c) pStar
      let φStar := fun p => if p < pStar then r p * (1 - Real.sqrt (1 / (η * r p))) else c
      IsSplitFeasible (Finset.range P) r (fun _ => c) φStar ∧
      IsMinOn (splitObjNoComm (Finset.range P) r (fun p => 1 / r p))
        {φ | IsSplitFeasible (Finset.range P) r (fun _ => c) φ} φStar ∧
      ∀ φ, IsSplitFeasible (Finset.range P) r (fun _ => c) φ →
        IsMinOn (splitObjNoComm (Finset.range P) r (fun p => 1 / r p))
          {ψ | IsSplitFeasible (Finset.range P) r (fun _ => c) ψ} φ →
        Set.EqOn φ φStar (Finset.range P) := by
  have hLo : ∀ p < P, 0 ≤ c ∧ c < r p := fun p hp => ⟨hc, hr_gt p hp⟩
  have hsort : ∀ i j, i ≤ j → j < P → mm1Threshold (r i) c ≤ mm1Threshold (r j) c :=
    fun i j hij hj => (strictAntiOn_mm1Threshold hc).antitoneOn (hr_gt j hj)
      (hr_gt i (lt_of_le_of_lt hij hj)) (hr_sort i j hij hj)
  have hsumLo' : ∑ _p ∈ Finset.range P, c < 1 := by simpa [nsmul_eq_mul] using hsumLo
  simpa [Nat.card_Ico, nsmul_eq_mul] using (optSplitNoComm_mm1_repaired_general hP r (fun _ => c)
    hLo hsort hsumLo'.le hsumR).2 hsumLo'

/-! ### Compiling counterexamples to the literal M/M/1 sorting theorem -/

private lemma two_worker_antitone {a b : ℝ} (hab : b ≤ a) : ∀ i j, i ≤ j → j < 2 →
    (fun p => if p = 0 then a else b) j ≤ (fun p => if p = 0 then a else b) i := by
  intro i j hij hj; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> first | exact le_rfl | exact hab | omega
private lemma sum_range_two (f : ℕ → ℝ) : ∑ p ∈ Finset.range 2, f p = f 0 + f 1 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
private lemma sum_range_three (f : ℕ → ℝ) : ∑ p ∈ Finset.range 3, f p = f 0 + f 1 + f 2 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
/-- Counterexample 1 (heterogeneous $\underline{\phi}_p$): with $P = 2$, $r = (2, 1)$, and
$\underline{\phi} = (9/10, 0)$, the optimal split $(9/10, 1/10)$ admits no prefix cutoff $p^*$. -/
theorem counterexample_heterogeneous_phiLo :
    let r : ℕ → ℝ := fun p => if p = 0 then 2 else 1
    let φLo : ℕ → ℝ := fun p => if p = 0 then 9 / 10 else 0
    let φStar : ℕ → ℝ := fun p => if p = 0 then 9 / 10 else 1 / 10
    (∀ i j, i ≤ j → j < 2 → r j ≤ r i) ∧ (∀ p < 2, 0 ≤ φLo p ∧ φLo p < r p) ∧
    (∑ p ∈ Finset.range 2, φLo p < 1) ∧ (1 < ∑ p ∈ Finset.range 2, r p) ∧
    IsSplitFeasible (Finset.range 2) r φLo φStar ∧
    IsMinOn (splitObjNoComm (Finset.range 2) r (fun p => 1 / r p))
      {φ | IsSplitFeasible (Finset.range 2) r φLo φ} φStar ∧
    (∀ pStar : ℕ, 1 ≤ pStar → pStar ≤ 2 → ∀ η : ℝ, 0 < η →
      ¬ ∀ p < 2, φStar p = if p < pStar then r p * (1 - Real.sqrt (1 / (η * r p))) else φLo p) := by
  intro r φLo φStar
  have hLo : ∀ p < 2, 0 ≤ φLo p ∧ φLo p < r p := fun p hp => by
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp [r, φLo]; norm_num
  have hmatch : ∀ p ∈ Finset.range 2,
      φStar p = optSplitNoCommCoord (r p) (1 / r p) (φLo p) (100 / 81) := fun p hp => by
    rcases (by have := Finset.mem_range.mp hp; omega : p = 0 ∨ p = 1) with rfl | rfl
    · rw [optSplitNoCommCoord_mm1_inactive (by norm_num [r]) (by norm_num [r, φLo])
        (by norm_num [mm1Threshold, r, φLo])]; norm_num [φStar, φLo]
    · rw [optSplitNoCommCoord_mm1_active (by norm_num [r]) (by norm_num [r, φLo])
        (by norm_num [mm1Threshold, r, φLo]), show (1 : ℝ) / (100 / 81 * r 1) = (9 / 10) ^ 2 by
          simp [r]; norm_num, Real.sqrt_sq (by norm_num)]; norm_num [r, φStar]
  have hη : optSplitNoCommSum (Finset.range 2) r (fun p => 1 / r p) φLo (100 / 81) = 1 := by
    rw [optSplitNoCommSum_def, ← Finset.sum_congr rfl hmatch, sum_range_two]; norm_num [φStar]
  obtain ⟨hfeas, hmin⟩ := isMinOn_mm1_of_sum_eq_one hLo hmatch hη
  refine ⟨two_worker_antitone (by norm_num), hLo, by rw [sum_range_two]; norm_num [φLo],
      by rw [sum_range_two]; norm_num [r], hfeas, hmin, fun pStar hp_lo hp_hi η _ hrep => ?_⟩
  rcases eq_or_lt_of_le hp_lo with rfl | hgt1
  · have h1 := hrep 1 (by norm_num)
    simp only [Nat.not_lt_of_ge (le_refl 1), ↓reduceIte, φStar, φLo] at h1; norm_num at h1
  · have hp2 : pStar = 2 := by omega
    subst hp2
    have h0 := hrep 0 (by norm_num); have h1 := hrep 1 (by norm_num)
    simp only [φStar, r] at h0 h1; norm_num at h0 h1
    rw [show (Real.sqrt η)⁻¹ = 9 / 10 by linarith] at h0
    have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = (11 / 18) ^ 2 := by
      rw [show (Real.sqrt 2)⁻¹ = 11 / 18 by linarith]
    rw [inv_pow, Real.sq_sqrt (by norm_num)] at hsq2; norm_num at hsq2
/-- Counterexample 2 (missing $p^* = P$ boundary guard): with $P = 2$, $r = (2, 2)$, and
$\underline{\phi} = 0$, the optimal split is $(1/2, 1/2)$ with $p^* = 2 = P$. -/
theorem counterexample_missing_pStar_eq_P :
    let r : ℕ → ℝ := fun _ => 2
    let φLo : ℕ → ℝ := fun _ => 0
    let φStar : ℕ → ℝ := fun _ => 1 / 2
    (∀ i j, i ≤ j → j < 2 → r j ≤ r i) ∧ (∀ p < 2, 0 ≤ φLo p ∧ φLo p < r p) ∧
    (∑ p ∈ Finset.range 2, φLo p < 1) ∧ (1 < ∑ p ∈ Finset.range 2, r p) ∧
    IsSplitFeasible (Finset.range 2) r φLo φStar ∧
    IsMinOn (splitObjNoComm (Finset.range 2) r (fun p => 1 / r p))
      {φ | IsSplitFeasible (Finset.range 2) r φLo φ} φStar ∧
    (∀ pStar : ℕ, 1 ≤ pStar → pStar < 2 →
      ¬ (mm1Threshold (r (pStar - 1)) (φLo (pStar - 1)) < etaPrefix 2 r φLo pStar ∧
         etaPrefix 2 r φLo pStar ≤ mm1Threshold (r pStar) (φLo pStar))) := by
  intro r φLo φStar
  have hLo : ∀ p < 2, 0 ≤ φLo p ∧ φLo p < r p := fun p _ => ⟨le_refl 0, by norm_num [r, φLo]⟩
  have hmatch : ∀ p ∈ Finset.range 2,
      φStar p = optSplitNoCommCoord (r p) (1 / r p) (φLo p) (8 / 9) := fun p _ => by
    rw [optSplitNoCommCoord_mm1_active (by norm_num [r]) (by norm_num [r, φLo])
      (by norm_num [mm1Threshold, r, φLo]), show (1 : ℝ) / (8 / 9 * r p) = (3 / 4) ^ 2 by
        simp [r]; norm_num, Real.sqrt_sq (by norm_num)]; norm_num [r, φStar]
  have hη : optSplitNoCommSum (Finset.range 2) r (fun p => 1 / r p) φLo (8 / 9) = 1 := by
    rw [optSplitNoCommSum_def, ← Finset.sum_congr rfl hmatch]; simp [φStar]
  obtain ⟨hfeas, hmin⟩ := isMinOn_mm1_of_sum_eq_one hLo hmatch hη
  refine ⟨fun _ _ _ _ => le_rfl, hLo, by simp [φLo], by rw [sum_range_two]; norm_num [r],
      hfeas, hmin, fun pStar hp_lo hp_hi hcond => ?_⟩
  have hp1 : pStar = 1 := by omega
  subst hp1
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have heta : etaPrefix 2 r φLo 1 = 2 := by simp only [etaPrefix, hIco, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, Finset.sum_singleton, r, φLo]; norm_num
  have hth : mm1Threshold (r 1) (φLo 1) = 1 / 2 := by norm_num [mm1Threshold, r, φLo]
  linarith [hcond.2]
/-- Counterexample 3 (failure when $\sum_p \underline{\phi}_p = 1$): with $P = 2$, $r = (2, 1)$,
and $\underline{\phi} = (1/2, 1/2)$, no $p^*$ satisfies $\theta_{p^*-1} < \eta(p^*)$. -/
theorem counterexample_sum_phiLo_eq_one :
    let r : ℕ → ℝ := fun p => if p = 0 then 2 else 1
    let φLo : ℕ → ℝ := fun _ => 1 / 2
    (∀ i j, i ≤ j → j < 2 → r j ≤ r i) ∧ (∀ p < 2, 0 ≤ φLo p ∧ φLo p < r p) ∧
    (∑ p ∈ Finset.range 2, φLo p = 1) ∧ (1 < ∑ p ∈ Finset.range 2, r p) ∧
    (∀ pStar : ℕ, 1 ≤ pStar → pStar ≤ 2 →
      ¬ (mm1Threshold (r (pStar - 1)) (φLo (pStar - 1)) < etaPrefix 2 r φLo pStar ∧
         (pStar = 2 ∨ etaPrefix 2 r φLo pStar ≤ mm1Threshold (r pStar) (φLo pStar)))) := by
  intro r φLo
  have hLo : ∀ p < 2, 0 ≤ φLo p ∧ φLo p < r p := fun p hp => by
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp [r, φLo] <;> norm_num
  refine ⟨two_worker_antitone (by norm_num), hLo, by rw [sum_range_two]; norm_num [φLo],
      by rw [sum_range_two]; norm_num [r], fun pStar hp_lo hp_hi hcond => ?_⟩
  rcases eq_or_lt_of_le hp_lo with rfl | hgt1
  · have hth0 : mm1Threshold (r 0) (φLo 0) = 8 / 9 := by norm_num [mm1Threshold, r, φLo]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    have heta1 : etaPrefix 2 r φLo 1 = 8 / 9 := by
      simp only [etaPrefix, hIco, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Finset.sum_singleton, r, φLo]
      norm_num; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [hcond.1]
  · have hp2 : pStar = 2 := by omega
    subst hp2
    have hcond1 := hcond.1; norm_num [mm1Threshold, r, φLo] at hcond1
    have heta2 : etaPrefix 2 r φLo 2 = ((Real.sqrt 2 + 1) / 2) ^ 2 := by
      simp only [etaPrefix, sum_range_two, Finset.Ico_self, Finset.sum_empty, add_zero, r]; norm_num
    have hlt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hpos2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [heta2] at hcond1; nlinarith
/-- Counterexample 4 (nonpositive prefix denominator): with $P = 3$, $r = (11/20, 1/4, 1/4)$,
and $\underline{\phi} = 0$, $p^* = 1$ satisfies $\theta_0 < \eta(1) \le \theta_1$ yet fails
sum-to-one feasibility. -/
theorem counterexample_negative_denom_cutoff :
    let r : ℕ → ℝ := fun p => if p = 0 then 11 / 20 else 1 / 4
    let φLo : ℕ → ℝ := fun _ => 0
    (∀ i j, i ≤ j → j < 3 → r j ≤ r i) ∧ (∀ p < 3, 0 ≤ φLo p ∧ φLo p < r p) ∧
    (1 < ∑ p ∈ Finset.range 3, r p) ∧
    (mm1Threshold (r 0) (φLo 0) < etaPrefix 3 r φLo 1 ∧
      etaPrefix 3 r φLo 1 ≤ mm1Threshold (r 1) (φLo 1)) ∧
    ∑ p ∈ Finset.range 3,
      (if p < 1 then r p * (1 - Real.sqrt (1 / (etaPrefix 3 r φLo 1 * r p))) else φLo p) ≠ 1 := by
  intro r φLo
  have hsort : ∀ i j, i ≤ j → j < 3 → r j ≤ r i := fun i j hij hj => by
    by_cases hi0 : i = 0
    · subst hi0; by_cases hj0 : j = 0
      · subst hj0; simp [r]
      · simp [r, hj0]; norm_num
    · have hj0 : j ≠ 0 := by omega
      simp [r, hi0, hj0]
  have hLo : ∀ p < 3, 0 ≤ φLo p ∧ φLo p < r p := fun p hp => by
    by_cases hp0 : p = 0
    · subst hp0; simp [r, φLo]
    · simp [r, φLo, hp0]
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  have heta1 : etaPrefix 3 r φLo 1 = 220 / 81 := by
    simp only [etaPrefix, hIco, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), r, φLo]
    norm_num; rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hsort, hLo, by rw [sum_range_three]; norm_num [r],
      by rw [heta1]; simp only [mm1Threshold, r, φLo]; norm_num, ?_⟩
  rw [heta1, sum_range_three]
  simp only [Nat.zero_lt_one, ↓reduceIte, Nat.not_lt_of_ge (by omega : 1 ≤ 1),
    Nat.not_lt_of_ge (by omega : 1 ≤ 2), r, φLo]
  rw [show (1 : ℝ) / (220 / 81 * (11 / 20)) = (9 / 11) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

end Papers.arxiv_2103_01921
