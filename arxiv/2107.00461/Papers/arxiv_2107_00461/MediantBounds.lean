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

public import PaperLib.Algebra.ContinuedFractions.MinkowskiQuestionMark
public import Papers.arxiv_2107_00461.Defs

/-!
# Mediant and Convergent Increment Machinery

This module provides the convergent secant bounds, Gauss-branch difference identity, intermediate
convergent (mediant) coordinates, and Farey-bracket decomposition used to prove the
Dushistova–Kan–Moshchevitin increment lemmas in `IncrementLemmas.lean`.

## Main declarations

- `Papers.«arxiv-2107.00461».convergent_slope_lower`
- `Papers.«arxiv-2107.00461».convergent_slope_upper`
- `Papers.«arxiv-2107.00461».qm_slope_symm`
- `Papers.«arxiv-2107.00461».minkowskiQuestionMark_foldr_gaussBranch_sub`
- `Papers.«arxiv-2107.00461».medDen`, `Papers.«arxiv-2107.00461».medVal`,
  `Papers.«arxiv-2107.00461».mobiusVal`
- `Papers.«arxiv-2107.00461».exists_mediant_or_convergent_bracket`

## Source correspondence

Supports `main.tex` (`arXiv:2107.00461`), Section 3.1
(Lemmas 3.1, 3.2, and 3.3).
-/

public section

namespace Papers.arxiv_2107_00461

open Real GenContFract Filter Topology

/-! ### Private Helpers: Convergent Bounds and Secant Slopes -/

/-- Every partial quotient `cfDigit x n` (`n ≥ 1`) of an irrational `x ∈ (0, 1)` is at least `1`. -/
theorem cfDigit_pos_of_irrational {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cfDigit x n :=
  (irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr n hn

/-- An irrational `x ∈ (0, 1)` equals the infinite continued fraction evaluation of `cfDigit x`. -/
theorem eq_infEvalInt_of_irrational {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) : x = infEvalInt 0 (cfDigit x) :=
  eq_infEvalInt_of_one_le_cfDigit ⟨hx0.le, hx1⟩ fun _ hn ↦
    cfDigit_pos_of_irrational hx0 hx1 hirr hn

/-- An irrational `x ∈ (0, 1)` is distinct from every finite convergent `finEvalInt 0 (cfDigit x)
n`. -/
theorem convergent_ne {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) (n : ℕ) : x ≠ finEvalInt 0 (cfDigit x) n := by
  intro h
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have h' : infEvalInt 0 (cfDigit x) = finEvalInt 0 (cfDigit x) n :=
    (eq_infEvalInt_of_irrational hx0 hx1 hirr) ▸ h
  rcases Nat.even_or_odd n with he | ho
  · exact ne_of_gt ((finEvalInt_lt_infEvalInt_iff_even (a₀ := 0) hd n).mpr he) h'
  · exact ne_of_lt ((infEvalInt_lt_finEvalInt_iff_odd (a₀ := 0) hd n).mpr ho) h'

/-- Secant slopes of the monotone function `Real.minkowskiQuestionMark` equal absolute ratios. -/
theorem qm_slope_eq_abs_div {u v : ℝ} (huv : u ≠ v) :
    (minkowskiQuestionMark v - minkowskiQuestionMark u) / (v - u) =
      |minkowskiQuestionMark v - minkowskiQuestionMark u| / |v - u| := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · rw [abs_of_nonneg (sub_nonneg.mpr (minkowskiQuestionMark_monotone hlt.le)),
      abs_of_pos (sub_pos.mpr hlt)]
  · rw [abs_of_nonpos (sub_nonpos.mpr (minkowskiQuestionMark_monotone hgt.le)),
      abs_of_neg (sub_neg.mpr hgt), neg_div_neg_eq]

/-- Every secant slope of `Real.minkowskiQuestionMark` is nonnegative. -/
theorem qm_slope_nonneg (u v : ℝ) :
    0 ≤ (minkowskiQuestionMark v - minkowskiQuestionMark u) / (v - u) := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  · rw [qm_slope_eq_abs_div hne]; positivity

/-- Secant slopes of `Real.minkowskiQuestionMark` are symmetric in their endpoints. -/
theorem qm_slope_symm (u v : ℝ) :
    (minkowskiQuestionMark v - minkowskiQuestionMark u) / (v - u) =
      (minkowskiQuestionMark u - minkowskiQuestionMark v) / (u - v) := by
  rw [← neg_sub (minkowskiQuestionMark u), ← neg_sub u, neg_div_neg_eq]

/-- A secant slope across a split interval is bounded by the maximum of the two sub-slopes. -/
theorem mediant_chord_le {u v w M : ℝ}
    (hbet : (u < v ∧ v < w) ∨ (w < v ∧ v < u))
    (h1 : (minkowskiQuestionMark v - minkowskiQuestionMark u) / (v - u) ≤ M)
    (h2 : (minkowskiQuestionMark w - minkowskiQuestionMark v) / (w - v) ≤ M) :
    (minkowskiQuestionMark w - minkowskiQuestionMark u) / (w - u) ≤ M := by
  have haux : ∀ {a b c : ℝ}, a < b → b < c →
      (minkowskiQuestionMark b - minkowskiQuestionMark a) / (b - a) ≤ M →
      (minkowskiQuestionMark c - minkowskiQuestionMark b) / (c - b) ≤ M →
      (minkowskiQuestionMark c - minkowskiQuestionMark a) / (c - a) ≤ M := fun hab hbc hA hB ↦ by
    have := (div_le_iff₀ (sub_pos.mpr hab)).mp hA
    have := (div_le_iff₀ (sub_pos.mpr hbc)).mp hB
    exact (div_le_iff₀ (sub_pos.mpr (hab.trans hbc))).mpr (by linarith)
  rcases hbet with ⟨huv, hvw⟩ | ⟨hwv, hvu⟩
  · exact haux huv hvw h1 h2
  · rw [qm_slope_symm] at h1 h2 ⊢; exact haux hwv hvu h2 h1


/-- Convergent denominator bound `q_{n+1} ≤ (a_{n+1} + 1) * q_n` for irrational `x ∈ (0, 1)`. -/
theorem cfDenSeq_succ_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    {n : ℕ} (hn : 1 ≤ n) :
    cfDenSeq (cfDigit x) (n + 1) ≤ (cfDigit x (n + 1) + 1) * cfDenSeq (cfDigit x) n := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cfDenSeq_add_two]
  nlinarith [cfDenSeq_mono (fun _ hj _ ↦ hd _ hj) (Nat.le_succ m)]

/-- Lower bound on the secant slope of `minkowskiQuestionMark` at the `n`-th convergent of `x`. -/
theorem convergent_slope_lower {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) (n : ℕ) :
    (cfDenSeq (cfDigit x) (n + 1) : ℝ) * (cfDenSeq (cfDigit x) n : ℝ) /
        (2 : ℝ) ^ (partialQuotSum x (n + 1)) <
      (minkowskiQuestionMark (finEvalInt 0 (cfDigit x) n) - minkowskiQuestionMark x) /
        (finEvalInt 0 (cfDigit x) n - x) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have hx_eq := eq_infEvalInt_of_irrational hx0 hx1 hirr
  set qn : ℝ := (cfDenSeq (cfDigit x) n : ℝ)
  set qn1 : ℝ := (cfDenSeq (cfDigit x) (n + 1) : ℝ)
  have hqn : 0 < qn := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
  have hqn1 : 0 < qn1 := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
  have hne := convergent_ne hx0 hx1 hirr n
  have hdx : |finEvalInt 0 (cfDigit x) n - x| < 1 / (qn * qn1) := by
    have h := abs_infEvalInt_sub_finEvalInt_lt (a₀ := 0) hd n; rwa [← hx_eq, abs_sub_comm] at h
  have hdx_pos : 0 < |finEvalInt 0 (cfDigit x) n - x| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hqm := (minkowskiQuestionMark_sub_finEvalInt_bounds hx0 hx1 hirr n).1
  rw [abs_sub_comm, ← partialQuotSum_def] at hqm
  rw [qm_slope_eq_abs_div hne, div_eq_mul_inv]
  have hinv : qn1 * qn < (|finEvalInt 0 (cfDigit x) n - x|)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hdx_pos, inv_eq_one_div, mul_comm]; exact hdx
  calc
    qn1 * qn / (2 : ℝ) ^ partialQuotSum x (n + 1)
      = (1 / (2 : ℝ) ^ partialQuotSum x (n + 1)) * (qn1 * qn) := by ring
    _ < |minkowskiQuestionMark (finEvalInt 0 (cfDigit x) n) - minkowskiQuestionMark x| *
          (|finEvalInt 0 (cfDigit x) n - x|)⁻¹ :=
        mul_lt_mul'' hqm hinv (by positivity) (by positivity)

/-- Upper bound on the secant slope of `minkowskiQuestionMark` at the `n`-th convergent of `x`. -/
theorem convergent_slope_upper {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {n : ℕ} (hn : 1 ≤ n) :
    (minkowskiQuestionMark (finEvalInt 0 (cfDigit x) n) - minkowskiQuestionMark x) /
        (finEvalInt 0 (cfDigit x) n - x) ≤
      4 * (cfDenSeq (cfDigit x) n : ℝ) ^ 2 / (2 : ℝ) ^ (partialQuotSum x n) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have hx_eq := eq_infEvalInt_of_irrational hx0 hx1 hirr
  set qn : ℝ := (cfDenSeq (cfDigit x) n : ℝ)
  set qn1 : ℝ := (cfDenSeq (cfDigit x) (n + 1) : ℝ)
  have hqn : 0 < qn := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
  have hqn1 : 0 < qn1 := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
  have hne := convergent_ne hx0 hx1 hirr n
  have hdx : 1 / (qn * (qn1 + qn)) < |finEvalInt 0 (cfDigit x) n - x| := by
    have h := one_div_lt_abs_infEvalInt_sub_finEvalInt 0 hd n; rwa [← hx_eq, abs_sub_comm] at h
  have hdx_pos : 0 < |finEvalInt 0 (cfDigit x) n - x| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hqm := (minkowskiQuestionMark_sub_finEvalInt_bounds hx0 hx1 hirr n).2
  rw [abs_sub_comm, ← partialQuotSum_def] at hqm
  have hqm' : |minkowskiQuestionMark (finEvalInt 0 (cfDigit x) n) - minkowskiQuestionMark x| <
      2 / (2 : ℝ) ^ partialQuotSum x (n + 1) := by
    have hS1 : 1 ≤ partialQuotSum x (n + 1) := by
      have := le_partialQuotSum hx0.le hx1 hirr (n + 1); omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hS1
    rw [hm, Nat.add_sub_cancel] at hqm; rw [hm, pow_succ]
    convert hqm using 1; field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hq_sum : qn1 + qn ≤ ((cfDigit x (n + 1) : ℝ) + 2) * qn := by
    have hR : qn1 ≤ ((cfDigit x (n + 1) : ℝ) + 1) * qn := by
      dsimp [qn, qn1]; exact_mod_cast cfDenSeq_succ_le hx0 hx1 hirr hn
    linarith
  have hpow_a : ((cfDigit x (n + 1) : ℝ) + 2) ≤ 2 * (2 : ℝ) ^ (cfDigit x (n + 1)) := by
    have hnat : ∀ k : ℕ, k + 2 ≤ 2 * 2 ^ k := fun k ↦ by
      induction k with | zero => decide | succ j ih => rw [pow_succ 2 j]; omega
    exact_mod_cast hnat (cfDigit x (n + 1))
  rw [qm_slope_eq_abs_div hne]
  have hinv : (|finEvalInt 0 (cfDigit x) n - x|)⁻¹ < qn * (qn1 + qn) := by
    rw [inv_lt_comm₀ hdx_pos (by positivity), inv_eq_one_div]; exact hdx
  have hstep1 : |minkowskiQuestionMark (finEvalInt 0 (cfDigit x) n) - minkowskiQuestionMark x| /
      |finEvalInt 0 (cfDigit x) n - x| <
      (2 * (qn * (qn1 + qn))) / (2 : ℝ) ^ partialQuotSum x (n + 1) := by
    rw [div_eq_mul_inv, show (2 * (qn * (qn1 + qn))) / (2 : ℝ) ^ partialQuotSum x (n + 1) =
        (2 / (2 : ℝ) ^ partialQuotSum x (n + 1)) * (qn * (qn1 + qn)) by ring]
    exact mul_lt_mul'' hqm' hinv (abs_nonneg _) (by positivity)
  refine hstep1.le.trans ?_
  rw [partialQuotSum_succ, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 2 * (qn * (qn1 + qn)) ≤ 2 * (qn * (((cfDigit x (n + 1) : ℝ) + 2) * qn)) := by gcongr
  have h2 : 2 * (qn * (((cfDigit x (n + 1) : ℝ) + 2) * qn)) ≤
      4 * qn ^ 2 * (2 : ℝ) ^ cfDigit x (n + 1) := by nlinarith [sq_nonneg qn, hpow_a]
  nlinarith [h1, h2, show (0 : ℝ) < (2 : ℝ) ^ partialQuotSum x n by positivity]

/-! ### Private Helpers: Gauss-Branch Difference and Mediant–Möbius Machinery -/

private lemma foldr_gaussBranch_mem_Icc {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (l.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch u ∧
      (l.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch u ≤ 1 := by
  induction l with
  | nil => exact ⟨hu0, hu1⟩
  | cons b rest ih =>
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hl b (by simp)
    have hrest := ih fun c hc ↦ hl c (by simp [hc])
    simp only [List.map_cons, List.foldr_cons, gaussBranch_eq_inv]
    exact ⟨by have := hrest.1; positivity, inv_le_one_of_one_le₀ (by linarith [hrest.1])⟩

/-- Exact scaling of `minkowskiQuestionMark` differences under iterated Gauss branches. -/
theorem minkowskiQuestionMark_foldr_gaussBranch_sub {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    minkowskiQuestionMark ((l.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch u) -
      minkowskiQuestionMark ((l.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch v) =
    (-1 : ℝ) ^ l.length / (2 : ℝ) ^ l.sum *
      (minkowskiQuestionMark u - minkowskiQuestionMark v) := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    have hb : 1 ≤ b := hl b (by simp)
    have hrest : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ hl c (by simp [hc])
    have hU := foldr_gaussBranch_mem_Icc hrest hu0 hu1
    have hV := foldr_gaussBranch_mem_Icc hrest hv0 hv1
    simp only [List.map_cons, List.foldr_cons, List.length_cons, List.sum_cons]
    rw [minkowskiQuestionMark_gaussBranch hb hU.1 hU.2,
      minkowskiQuestionMark_gaussBranch hb hV.1 hV.2]
    have h2b : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (b - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb; rw [Nat.add_sub_cancel, pow_succ]; ring
    set qu := minkowskiQuestionMark ((rest.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch u)
    set qv := minkowskiQuestionMark ((rest.map (Nat.cast : ℕ → ℝ)).foldr gaussBranch v)
    rw [show (1 - qu / 2) / (2 : ℝ) ^ (b - 1) - (1 - qv / 2) / (2 : ℝ) ^ (b - 1) =
        -(qu - qv) / (2 * (2 : ℝ) ^ (b - 1)) by ring, ih hrest, ← h2b, pow_succ, pow_add]; ring

/-- Exact halving identity `?(1 / (k + 1 + w)) = ?(1 / (1 + w)) / 2 ^ k`. -/
theorem minkowskiQuestionMark_inv_add_nat (k : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    minkowskiQuestionMark (1 / ((k : ℝ) + 1 + w)) =
      minkowskiQuestionMark (1 / (1 + w)) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    set z : ℝ := 1 / ((k : ℝ) + 1 + w)
    have hden : (0 : ℝ) < (k : ℝ) + 1 + w := by positivity
    have hstep : 1 / (((k + 1 : ℕ) : ℝ) + 1 + w) = z / (z + 1) := by
      dsimp [z]; push_cast
      field_simp [hden.ne', (by positivity : (k : ℝ) + 1 + 1 + w ≠ 0)]; ring
    rw [hstep, minkowskiQuestionMark_div_add_one (by positivity)
      ((div_le_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])), ih, pow_succ]; ring

private noncomputable def medNum (x : ℝ) (t r : ℕ) : ℤ :=
  (r : ℤ) * cfNumSeqInt 0 (cfDigit x) t + cfNumSeqInt 0 (cfDigit x) (t - 1)

/-- Denominator `r * q_t + q_{t-1}` of the `r`-th intermediate fraction between `p_{t-1}/q_{t-1}`
and `p_{t+1}/q_{t+1}`. -/
noncomputable def medDen (x : ℝ) (t r : ℕ) : ℕ :=
  r * cfDenSeq (cfDigit x) t + cfDenSeq (cfDigit x) (t - 1)

/-- Defining equation for `medDen`. -/
theorem medDen_def (x : ℝ) (t r : ℕ) :
    medDen x t r = r * cfDenSeq (cfDigit x) t + cfDenSeq (cfDigit x) (t - 1) := by rfl

/-- Value `(r * p_t + p_{t-1}) / (r * q_t + q_{t-1})` of the `r`-th intermediate convergent. -/
noncomputable def medVal (x : ℝ) (t r : ℕ) : ℝ :=
  (medNum x t r : ℝ) / (medDen x t r : ℝ)

/-- Möbius parametrization `(w * P_r + P_{r+1}) / (w * Q_r + Q_{r+1})` of the Farey interval `(m_r,
m_{r+1})`. -/
noncomputable def mobiusVal (x : ℝ) (t r : ℕ) (w : ℝ) : ℝ :=
  (w * (medNum x t r : ℝ) + (medNum x t (r + 1) : ℝ)) /
    (w * (medDen x t r : ℝ) + (medDen x t (r + 1) : ℝ))

/-- Positivity of the intermediate convergent denominator `medDen x t r`. -/
theorem medDen_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (t r : ℕ) : 0 < medDen x t r := by
  have := cfDenSeq_pos (a := cfDigit x) (n := t - 1)
    fun _ hj _ ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hj
  dsimp [medDen]; omega

private lemma medNum_succ (x : ℝ) (t r : ℕ) :
    medNum x t (r + 1) = medNum x t r + cfNumSeqInt 0 (cfDigit x) t := by dsimp [medNum]; ring

private lemma medDen_succ (x : ℝ) (t r : ℕ) :
    medDen x t (r + 1) = medDen x t r + cfDenSeq (cfDigit x) t := by dsimp [medDen]; ring

private lemma medVal_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) (t : ℕ) :
    medVal x t 0 = finEvalInt 0 (cfDigit x) (t - 1) := by
  rw [medVal, medNum, medDen,
    finEvalInt_eq_div 0 fun _ hj _ ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hj]; simp

/-- The final intermediate convergent `medVal x t (a_{t+1})` equals `finEvalInt 0 (cfDigit x) (t +
1)`. -/
theorem medVal_last {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    {t : ℕ} (ht : 1 ≤ t) :
    medVal x t (cfDigit x (t + 1)) = finEvalInt 0 (cfDigit x) (t + 1) := by
  rw [medVal, medNum, medDen,
    finEvalInt_eq_div 0 fun _ hj _ ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hj]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel, cfNumSeqInt_add_two, cfDenSeq_add_two]

private lemma med_det {x : ℝ} {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    (medNum x t (r + 1) : ℝ) * (medDen x t r : ℝ) -
      (medNum x t r : ℝ) * (medDen x t (r + 1) : ℝ) = (-1 : ℝ) ^ (t + 1) := by
  have hdet := cfNumSeqInt_mul_cfDenSeq_sub 0 (cfDigit x) (t - 1)
  rw [show t - 1 + 1 = t by omega] at hdet
  have hdetR : (cfNumSeqInt 0 (cfDigit x) (t - 1) : ℝ) * (cfDenSeq (cfDigit x) t : ℝ) -
      (cfNumSeqInt 0 (cfDigit x) t : ℝ) * (cfDenSeq (cfDigit x) (t - 1) : ℝ) =
      (-1 : ℝ) ^ t := by exact_mod_cast hdet
  rw [medNum_succ, medDen_succ]; dsimp [medNum, medDen]; push_cast; rw [pow_succ]; linarith

/-- Consecutive intermediate convergents differ by `(-1)^{t+1} / (Q_{r+1} * Q_r)`. -/
theorem medVal_succ_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    medVal x t (r + 1) - medVal x t r =
      (-1 : ℝ) ^ (t + 1) / ((medDen x t (r + 1) : ℝ) * (medDen x t r : ℝ)) := by
  have hQ0 : (medDen x t r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)).ne'
  have hQ1 : (medDen x t (r + 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t (r + 1))).ne'
  rw [medVal, medVal, div_sub_div _ _ hQ1 hQ0,
    mul_comm (medDen x t (r + 1) : ℝ) (medNum x t r : ℝ), med_det ht r]

/-- For odd `t ≥ 1`, `r ↦ medVal x t r` is strictly increasing. -/
theorem medVal_strictMono_of_odd {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) (ho : Odd t) : StrictMono (medVal x t) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    have hsub := medVal_succ_sub hx0 hx1 hirr ht r
    rw [Even.neg_one_pow ho.add_one] at hsub
    have := Nat.cast_pos (α := ℝ) |>.mpr (medDen_pos hx0 hx1 hirr t r)
    have := Nat.cast_pos (α := ℝ) |>.mpr (medDen_pos hx0 hx1 hirr t (r + 1))
    linarith [show (0 : ℝ) < 1 / ((medDen x t (r + 1) : ℝ) * (medDen x t r : ℝ)) by positivity]

/-- For even `t ≥ 1`, `r ↦ medVal x t r` is strictly decreasing. -/
theorem medVal_strictAnti_of_even {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) (he : Even t) : StrictAnti (medVal x t) :=
  strictAnti_nat_of_succ_lt fun r ↦ by
    have hsub := medVal_succ_sub hx0 hx1 hirr ht r
    rw [Odd.neg_one_pow he.add_one] at hsub
    have := Nat.cast_pos (α := ℝ) |>.mpr (medDen_pos hx0 hx1 hirr t r)
    have := Nat.cast_pos (α := ℝ) |>.mpr (medDen_pos hx0 hx1 hirr t (r + 1))
    linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
      (by positivity : (0 : ℝ) < (medDen x t (r + 1) : ℝ) * (medDen x t r : ℝ))]

/-- Signed distance from `medVal x t (r + 1)` to `mobiusVal x t r w`. -/
theorem medVal_succ_sub_mobiusVal {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) (r : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    medVal x t (r + 1) - mobiusVal x t r w =
      (-1 : ℝ) ^ (t + 1) * w /
        ((medDen x t (r + 1) : ℝ) * (w * (medDen x t r : ℝ) + (medDen x t (r + 1) : ℝ))) := by
  have hQ0 : (0 : ℝ) < medDen x t r := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)
  have hQ1 : (0 : ℝ) < medDen x t (r + 1) := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t (r + 1))
  have hD : 0 < w * (medDen x t r : ℝ) + (medDen x t (r + 1) : ℝ) := by positivity
  rw [medVal, mobiusVal, div_sub_div _ _ hQ1.ne' hD.ne']; congr 1
  rw [← med_det ht r]; ring

/-- Absolute distance from `medVal x t (r + 1)` to `mobiusVal x t r w`. -/
theorem abs_medVal_succ_sub_mobiusVal {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) (r : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    |medVal x t (r + 1) - mobiusVal x t r w| =
      w / ((medDen x t (r + 1) : ℝ) * (w * (medDen x t r : ℝ) + (medDen x t (r + 1) : ℝ))) := by
  have hQ0 : (0 : ℝ) < medDen x t r := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)
  have hQ1 : (0 : ℝ) < medDen x t (r + 1) := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t (r + 1))
  rw [medVal_succ_sub_mobiusVal hx0 hx1 hirr ht r hw, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg hw, abs_of_pos (by positivity)]

/-- Absolute distance between the `t`-th convergent and `medVal x t r`. -/
theorem abs_finEvalInt_sub_medVal {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    |finEvalInt 0 (cfDigit x) t - medVal x t r| =
      1 / ((cfDenSeq (cfDigit x) t : ℝ) * (medDen x t r : ℝ)) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have hqt : (0 : ℝ) < cfDenSeq (cfDigit x) t :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
  have hQr : (0 : ℝ) < medDen x t r := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)
  rw [finEvalInt_eq_div 0 fun _ hj _ ↦ hd _ hj, medVal, div_sub_div _ _ hqt.ne' hQr.ne']
  have hdet := cfNumSeqInt_mul_cfDenSeq_sub 0 (cfDigit x) (t - 1)
  rw [show t - 1 + 1 = t by omega] at hdet
  have hdetR : (cfNumSeqInt 0 (cfDigit x) (t - 1) : ℝ) * (cfDenSeq (cfDigit x) t : ℝ) -
      (cfNumSeqInt 0 (cfDigit x) t : ℝ) * (cfDenSeq (cfDigit x) (t - 1) : ℝ) =
      (-1 : ℝ) ^ t := by exact_mod_cast hdet
  have hnum : (cfNumSeqInt 0 (cfDigit x) t : ℝ) * (medDen x t r : ℝ) -
      (cfDenSeq (cfDigit x) t : ℝ) * (medNum x t r : ℝ) = -((-1 : ℝ) ^ t) := by
    dsimp [medDen, medNum]; push_cast; linarith
  rw [hnum, abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

/-- Every point strictly between `medVal x t r` and `medVal x t (r + 1)` is `mobiusVal x t r w` for
some `w > 0`. -/
theorem exists_mobiusVal_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {r : ℕ} (t : ℕ) {y : ℝ}
    (hy : (medVal x t r < y ∧ y < medVal x t (r + 1)) ∨
          (medVal x t (r + 1) < y ∧ y < medVal x t r)) :
    ∃ w > 0, mobiusVal x t r w = y := by
  have hQ0 : (0 : ℝ) < medDen x t r := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)
  have hQ1 : (0 : ℝ) < medDen x t (r + 1) := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t (r + 1))
  set w : ℝ := ((medDen x t (r + 1) : ℝ) * (medVal x t (r + 1) - y)) /
    ((medDen x t r : ℝ) * (y - medVal x t r))
  have hw_pos : 0 < w := by
    dsimp [w]
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (mul_pos hQ1 (sub_pos.mpr h2)) (mul_pos hQ0 (sub_pos.mpr h1))
    · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hQ1 (sub_neg.mpr h1))
        (mul_neg_of_pos_of_neg hQ0 (sub_neg.mpr h2))
  have hne_sub : y - medVal x t r ≠ 0 := by rcases hy with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  refine ⟨w, hw_pos, ?_⟩
  rw [mobiusVal, div_eq_iff (by positivity)]
  have hm0 : (medNum x t r : ℝ) = medVal x t r * (medDen x t r : ℝ) := by
    rw [medVal, div_mul_cancel₀ _ hQ0.ne']
  have hm1 : (medNum x t (r + 1) : ℝ) = medVal x t (r + 1) * (medDen x t (r + 1) : ℝ) := by
    rw [medVal, div_mul_cancel₀ _ hQ1.ne']
  rw [hm0, hm1]; dsimp [w]; field_simp [hQ0.ne', hne_sub]; ring

private lemma foldr_gaussBranch_cfPrefix_mobius {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) {u : ℝ} (hu : 0 ≤ u) :
    ((cfPrefix x t).map (Nat.cast : ℕ → ℝ)).foldr gaussBranch u =
      ((cfNumSeqInt 0 (cfDigit x) t : ℝ) + u * (cfNumSeqInt 0 (cfDigit x) (t - 1) : ℝ)) /
        ((cfDenSeq (cfDigit x) t : ℝ) + u * (cfDenSeq (cfDigit x) (t - 1) : ℝ)) := by
  have h := add_foldr_gaussBranch_eq_mobius 0 ht
    (fun _ hj _ ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hj) hu
  rw [Int.cast_zero, zero_add] at h
  rw [cfPrefix_def, List.map_map]; simpa [Function.comp_def] using h

private lemma foldr_cfPrefix_append_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    (((cfPrefix x t ++ [r]).map (Nat.cast : ℕ → ℝ)).foldr gaussBranch u) =
      ((medNum x t r : ℝ) + u * (cfNumSeqInt 0 (cfDigit x) t : ℝ)) /
        ((medDen x t r : ℝ) + u * (cfDenSeq (cfDigit x) t : ℝ)) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hru : (0 : ℝ) < (r : ℝ) + u := by linarith
  rw [List.map_append, List.foldr_append, List.map_singleton, List.foldr_cons, List.foldr_nil,
    foldr_gaussBranch_cfPrefix_mobius hx0 hx1 hirr ht (by rw [gaussBranch_eq_inv]; positivity),
    gaussBranch_eq_inv]
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have hqt : (0 : ℝ) < cfDenSeq (cfDigit x) t :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
  have hQr : (0 : ℝ) < medDen x t r := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)
  dsimp [medNum, medDen]; push_cast
  field_simp [hru.ne',
    (by positivity : (cfDenSeq (cfDigit x) t : ℝ) +
      ((r : ℝ) + u)⁻¹ * (cfDenSeq (cfDigit x) (t - 1) : ℝ) ≠ 0),
    (by positivity : (r : ℝ) * (cfDenSeq (cfDigit x) t : ℝ) + (cfDenSeq (cfDigit x) (t - 1) : ℝ) +
      u * (cfDenSeq (cfDigit x) t : ℝ) ≠ 0)]; ring

private lemma foldr_cfPrefix_pred_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) {z : ℝ} (hz : 0 ≤ z) :
    ((cfPrefix x (t - 1)).map (Nat.cast : ℕ → ℝ)).foldr gaussBranch
        (1 / ((cfDigit x t : ℝ) + z)) =
      ((cfNumSeqInt 0 (cfDigit x) t : ℝ) + z * (cfNumSeqInt 0 (cfDigit x) (t - 1) : ℝ)) /
        ((cfDenSeq (cfDigit x) t : ℝ) + z * (cfDenSeq (cfDigit x) (t - 1) : ℝ)) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have haz : (0 : ℝ) < (cfDigit x t : ℝ) + z := by
    have : (1 : ℝ) ≤ cfDigit x t := by exact_mod_cast hd t ht
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp [cfPrefix_zero, cfNumSeqInt_zero, cfNumSeqInt_one, cfDenSeq_zero, cfDenSeq_one]
  · rw [foldr_gaussBranch_cfPrefix_mobius hx0 hx1 hirr (by omega) (by positivity)]
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
      cfNumSeqInt_add_two, cfDenSeq_add_two]
    have hq1 : (0 : ℝ) < cfDenSeq (cfDigit x) (m + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
    have hq0 : (0 : ℝ) < cfDenSeq (cfDigit x) m :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
    push_cast
    rw [div_eq_div_iff
      (by positivity : (cfDenSeq (cfDigit x) (m + 1) : ℝ) +
        1 / ((cfDigit x (m + 2) : ℝ) + z) * (cfDenSeq (cfDigit x) m : ℝ) ≠ 0)
      (by positivity : (cfDigit x (m + 2) : ℝ) * (cfDenSeq (cfDigit x) (m + 1) : ℝ) +
        (cfDenSeq (cfDigit x) m : ℝ) + z * (cfDenSeq (cfDigit x) (m + 1) : ℝ) ≠ 0)]
    field_simp [haz.ne']; ring

private lemma foldr_cfPrefix_pred_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) :
    ((cfPrefix x (t - 1)).map (Nat.cast : ℕ → ℝ)).foldr gaussBranch
        (1 / ((cfDigit x t : ℝ) + 1)) = medVal x t 1 := by
  rw [foldr_cfPrefix_pred_eq hx0 hx1 hirr ht zero_le_one, medVal, medNum, medDen]; simp

private lemma foldr_cfPrefix_append_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    ((cfPrefix x t ++ [r]).map (Nat.cast : ℕ → ℝ)).foldr gaussBranch 1 = medVal x t (r + 1) := by
  rw [foldr_cfPrefix_append_eq hx0 hx1 hirr ht hr zero_le_one, medVal, medNum_succ, medDen_succ]
  push_cast; simp

private lemma sum_cfPrefix_pred_add {x : ℝ} {t : ℕ} (ht : 1 ≤ t) :
    (cfPrefix x (t - 1)).sum + cfDigit x t = partialQuotSum x t := by
  rw [← partialQuotSum_eq_sum_cfPrefix]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht; rw [Nat.add_sub_cancel, partialQuotSum_succ]

/-- Exact `minkowskiQuestionMark` increment between `medVal x t (r + 1)` and `mobiusVal x t r w`. -/
theorem abs_minkowskiQuestionMark_medVal_succ_sub_mobiusVal {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    {t : ℕ} (ht : 1 ≤ t) (r : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    |minkowskiQuestionMark (medVal x t (r + 1)) -
        minkowskiQuestionMark (mobiusVal x t r w)| =
      (1 - minkowskiQuestionMark (1 / (1 + w))) / (2 : ℝ) ^ (partialQuotSum x t + r) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have h1w : 0 ≤ 1 / (1 + w) ∧ 1 / (1 + w) ≤ 1 :=
    ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have hqm_le : minkowskiQuestionMark (1 / (1 + w)) ≤ 1 := (minkowskiQuestionMark_mem_Icc _).2
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hMw : ((cfPrefix x (t - 1)).map (Nat.cast : ℕ → ℝ)).foldr gaussBranch
        (1 / ((cfDigit x t : ℝ) + (1 + w))) = mobiusVal x t 0 w := by
      rw [foldr_cfPrefix_pred_eq hx0 hx1 hirr ht (by linarith), mobiusVal, medNum, medNum,
        medDen, medDen]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]; push_cast
      congr 1 <;> ring
    have ha : (1 : ℝ) ≤ cfDigit x t := by exact_mod_cast hd t ht
    rw [← foldr_cfPrefix_pred_one hx0 hx1 hirr ht, ← hMw,
      minkowskiQuestionMark_foldr_gaussBranch_sub
        (fun _ hb ↦ one_le_of_mem_cfPrefix hx0.le hx1 hirr hb)
        (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
        (by positivity) ((div_le_one (by linarith)).mpr (by linarith))]
    have hinv0 := minkowskiQuestionMark_inv_add_nat (cfDigit x t) (w := 0) le_rfl
    simp only [add_zero, div_one, minkowskiQuestionMark_one] at hinv0
    rw [← add_assoc ((cfDigit x t : ℝ)) 1 w, hinv0, minkowskiQuestionMark_inv_add_nat _ hw,
      abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
      ← sub_div, abs_div, abs_of_nonneg (sub_nonneg.mpr hqm_le), abs_of_pos (by positivity),
      add_zero, ← sum_cfPrefix_pred_add ht, pow_add]; ring
  · have hlist : ∀ b ∈ cfPrefix x t ++ [r], 1 ≤ b :=
      List.forall_mem_append.mpr ⟨fun _ ↦ one_le_of_mem_cfPrefix hx0.le hx1 hirr, by simpa⟩
    have hMw : ((cfPrefix x t ++ [r]).map (Nat.cast : ℕ → ℝ)).foldr gaussBranch (1 / (1 + w)) =
        mobiusVal x t r w := by
      rw [foldr_cfPrefix_append_eq hx0 hx1 hirr ht hr h1w.1, mobiusVal, medNum_succ, medDen_succ]
      have hQr : (0 : ℝ) < medDen x t r := Nat.cast_pos.mpr (medDen_pos hx0 hx1 hirr t r)
      have hqt : (0 : ℝ) < cfDenSeq (cfDigit x) t :=
        Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ hd _ hj)
      push_cast
      field_simp [(by linarith : 1 + w ≠ 0),
        (by positivity : (medDen x t r : ℝ) + 1 / (1 + w) * (cfDenSeq (cfDigit x) t : ℝ) ≠ 0),
        (by positivity : w * (medDen x t r : ℝ) +
          ((medDen x t r : ℝ) + (cfDenSeq (cfDigit x) t : ℝ)) ≠ 0)]
      ring
    rw [← foldr_cfPrefix_append_one hx0 hx1 hirr ht hr, ← hMw,
      minkowskiQuestionMark_foldr_gaussBranch_sub hlist zero_le_one le_rfl h1w.1 h1w.2,
      minkowskiQuestionMark_one]
    simp only [List.sum_append, List.sum_singleton, ← partialQuotSum_eq_sum_cfPrefix]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
      abs_of_nonneg (sub_nonneg.mpr hqm_le)]; ring

/-- Exact `minkowskiQuestionMark` increment `1 / 2^{S_x(t) + r}` across consecutive intermediate
convergents. -/
theorem abs_minkowskiQuestionMark_medVal_succ_sub {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    |minkowskiQuestionMark (medVal x t (r + 1)) - minkowskiQuestionMark (medVal x t r)| =
      1 / (2 : ℝ) ^ (partialQuotSum x t + r) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hm0 : ((cfPrefix x (t - 1)).map (Nat.cast : ℕ → ℝ)).foldr gaussBranch 0 =
        medVal x t 0 := by
      rw [medVal_zero hx0 hx1 hirr t, finEvalInt_def, finEvalList_def, Int.cast_zero, zero_add,
        finEvalTail_eq_foldr, cfPrefix_def, List.map_map]
    have ha : (1 : ℝ) ≤ cfDigit x t := by exact_mod_cast hd t ht
    rw [← foldr_cfPrefix_pred_one hx0 hx1 hirr ht, ← hm0,
      minkowskiQuestionMark_foldr_gaussBranch_sub
        (fun _ hb ↦ one_le_of_mem_cfPrefix hx0.le hx1 hirr hb)
        (by positivity) ((div_le_one (by linarith)).mpr (by linarith)) le_rfl zero_le_one,
      minkowskiQuestionMark_zero, sub_zero]
    have hinv0 := minkowskiQuestionMark_inv_add_nat (cfDigit x t) (w := 0) le_rfl
    simp only [add_zero, div_one, minkowskiQuestionMark_one] at hinv0
    rw [hinv0, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
      abs_of_pos (by positivity), add_zero, ← sum_cfPrefix_pred_add ht, pow_add]; ring
  · have hlist : ∀ b ∈ cfPrefix x t ++ [r], 1 ≤ b :=
      List.forall_mem_append.mpr ⟨fun _ ↦ one_le_of_mem_cfPrefix hx0.le hx1 hirr, by simpa⟩
    have hm0 : ((cfPrefix x t ++ [r]).map (Nat.cast : ℕ → ℝ)).foldr gaussBranch 0 =
        medVal x t r := by
      rw [foldr_cfPrefix_append_eq hx0 hx1 hirr ht hr le_rfl, medVal]; simp
    rw [← foldr_cfPrefix_append_one hx0 hx1 hirr ht hr, ← hm0,
      minkowskiQuestionMark_foldr_gaussBranch_sub hlist zero_le_one le_rfl le_rfl zero_le_one,
      minkowskiQuestionMark_one, minkowskiQuestionMark_zero, sub_zero, mul_one]
    simp only [List.sum_append, List.sum_singleton, ← partialQuotSum_eq_sum_cfPrefix]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

private lemma exists_bracket_index {f : ℕ → ℝ} {N : ℕ} {y : ℝ}
    (h0 : f 0 < y) (hN : y < f N) : ∃ r, r + 1 ≤ N ∧ f r ≤ y ∧ y < f (r + 1) := by
  classical
  have hex : ∃ j, y < f j := ⟨N, hN⟩
  let j₀ := Nat.find hex
  have hj₀ : y < f j₀ := Nat.find_spec hex
  have hj₀_pos : 1 ≤ j₀ := Nat.pos_of_ne_zero fun h0' ↦ by rw [h0'] at hj₀; linarith
  have hj₀_le : j₀ ≤ N := Nat.find_min' hex hN
  refine ⟨j₀ - 1, by omega, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
  rwa [show j₀ - 1 + 1 = j₀ by omega]

/-- Any sufficiently small perturbation `x + δ` either hits a convergent or lies in an intermediate
Farey bracket. -/
theorem exists_mediant_or_convergent_bracket {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hirr : Irrational x) (T : ℕ) :
    ∃ η > 0, ∀ δ : ℝ, δ ≠ 0 → |δ| < η →
      ∃ t : ℕ, 2 * max 1 T + 1 ≤ t ∧
        (x + δ = finEvalInt 0 (cfDigit x) (t + 1) ∨
         ∃ r : ℕ, r + 1 ≤ cfDigit x (t + 1) ∧
           ((Odd t ∧ medVal x t r ≤ x + δ ∧ x + δ < medVal x t (r + 1) ∧
              medVal x t (r + 1) ≤ finEvalInt 0 (cfDigit x) (t + 1) ∧
              finEvalInt 0 (cfDigit x) (t + 1) < x ∧ x < finEvalInt 0 (cfDigit x) t) ∨
            (Even t ∧ finEvalInt 0 (cfDigit x) t < x ∧
              x < finEvalInt 0 (cfDigit x) (t + 1) ∧
              finEvalInt 0 (cfDigit x) (t + 1) ≤ medVal x t (r + 1) ∧
              medVal x t (r + 1) < x + δ ∧ x + δ ≤ medVal x t r))) := by
  have hd : ∀ i, 1 ≤ i → 1 ≤ cfDigit x i := fun _ hi ↦ cfDigit_pos_of_irrational hx0 hx1 hirr hi
  have hx_eq := eq_infEvalInt_of_irrational hx0 hx1 hirr
  set c : ℕ → ℝ := finEvalInt 0 (cfDigit x)
  set K := max 1 T
  have hev : ∀ k, c (2 * k) < x := fun k ↦ by
    have h := finEvalInt_even_lt_infEvalInt (a₀ := 0) hd k; rwa [← hx_eq] at h
  have hodd : ∀ k, x < c (2 * k + 1) := fun k ↦ by
    have h := infEvalInt_lt_finEvalInt_odd (a₀ := 0) hd k; rwa [← hx_eq] at h
  refine ⟨min (x - c (2 * K)) (c (2 * K + 1) - x),
    lt_min (sub_pos.mpr (hev K)) (sub_pos.mpr (hodd K)), fun δ hδ hlt ↦ ?_⟩
  have hlo : c (2 * K) < x + δ := by
    linarith [(abs_lt.mp hlt).1, min_le_left (x - c (2 * K)) (c (2 * K + 1) - x)]
  have hhi : x + δ < c (2 * K + 1) := by
    linarith [(abs_lt.mp hlt).2, min_le_right (x - c (2 * K)) (c (2 * K + 1) - x)]
  have htend : Tendsto c atTop (𝓝 x) := by have h := tendsto_finEvalInt 0 hd; rwa [← hx_eq] at h
  classical
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have hex : ∃ k : ℕ, x + δ ≤ c (2 * k) := by
      have ht2 := htend.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩ :
        Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop)
      obtain ⟨k, hk⟩ := (ht2.eventually (eventually_gt_nhds (by linarith : x + δ < x))).exists
      exact ⟨k, hk.le⟩
    let k₀ := Nat.find hex
    have hk₀ : x + δ ≤ c (2 * k₀) := Nat.find_spec hex
    have hk₀_gt : K < k₀ := by
      by_contra hle
      linarith [(strictMono_finEvalInt_even (a₀ := 0) hd).monotone (by omega : k₀ ≤ K)]
    set t : ℕ := 2 * k₀ - 1
    have ht1 : 1 ≤ t := by omega
    have ho : Odd t := ⟨k₀ - 1, by omega⟩
    have hle : x + δ ≤ c (t + 1) := by rwa [show t + 1 = 2 * k₀ by omega]
    refine ⟨t, by omega, ?_⟩
    rcases eq_or_lt_of_le hle with heq | hlt_m
    · exact Or.inl heq
    · right
      have hlo_t : medVal x t 0 < x + δ := by
        rw [medVal_zero hx0 hx1 hirr t, show t - 1 = 2 * (k₀ - 1) by omega]
        exact not_le.mp (Nat.find_min hex (by omega))
      dsimp [c] at hlt_m
      rw [← medVal_last hx0 hx1 hirr ht1] at hlt_m
      obtain ⟨r, hr, hmr, hmr1⟩ := exists_bracket_index hlo_t hlt_m
      have hle_last : medVal x t (r + 1) ≤ c (t + 1) := by
        dsimp [c]; rw [← medVal_last hx0 hx1 hirr ht1]
        exact (medVal_strictMono_of_odd hx0 hx1 hirr ht1 ho).monotone hr
      exact ⟨r, hr, Or.inl ⟨ho, hmr, hmr1, hle_last,
        by rw [show t + 1 = 2 * k₀ by omega]; exact hev k₀,
        by rw [show t = 2 * (k₀ - 1) + 1 by omega]; exact hodd (k₀ - 1)⟩⟩
  · have hex : ∃ k : ℕ, c (2 * k + 1) ≤ x + δ := by
      have ht2 := htend.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩ :
        Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop)
      obtain ⟨k, hk⟩ := (ht2.eventually (eventually_lt_nhds (by linarith : x < x + δ))).exists
      exact ⟨k, hk.le⟩
    let k₀ := Nat.find hex
    have hk₀ : c (2 * k₀ + 1) ≤ x + δ := Nat.find_spec hex
    have hk₀_gt : K < k₀ := by
      by_contra hle
      linarith [(strictAnti_finEvalInt_odd (a₀ := 0) hd).antitone (by omega : k₀ ≤ K)]
    set t : ℕ := 2 * k₀
    have ht1 : 1 ≤ t := by omega
    have he : Even t := ⟨k₀, by omega⟩
    refine ⟨t, by omega, ?_⟩
    rcases eq_or_lt_of_le hk₀ with heq | hlt_m
    · exact Or.inl heq.symm
    · right
      have hhi_t : x + δ < medVal x t 0 := by
        rw [medVal_zero hx0 hx1 hirr t, show t - 1 = 2 * (k₀ - 1) + 1 by omega]
        exact not_le.mp (Nat.find_min hex (by omega))
      dsimp [c] at hlt_m
      rw [← medVal_last hx0 hx1 hirr ht1] at hlt_m
      obtain ⟨r, hr, hmr, hmr1⟩ := exists_bracket_index (f := fun j ↦ -medVal x t j)
        (neg_lt_neg hhi_t) (neg_lt_neg hlt_m)
      have hle_last : c (t + 1) ≤ medVal x t (r + 1) := by
        dsimp [c]; rw [← medVal_last hx0 hx1 hirr ht1]
        exact (medVal_strictAnti_of_even hx0 hx1 hirr ht1 he).antitone hr
      exact ⟨r, hr, Or.inr ⟨he, hev k₀, hodd k₀, hle_last, neg_lt_neg_iff.mp hmr1,
        neg_le_neg_iff.mp hmr⟩⟩


end Papers.arxiv_2107_00461
