module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Clinton, Johannes Bausch, Joel
   Klassen, Toby Cubitt, "Phase Estimation of Local Hamiltonians on NISQ Hardware",
   arXiv:2110.13584, https://arxiv.org/abs/2110.13584. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2110_13584.QEEPAppendix
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# rQEEP Partitions, Endpoint-Exact Envelopes, and Lemma 4

This module formalizes the random abscissa setup of Section 3 (`prob:sQEEA`, `main.tex:546-603`),
counterexamples to the literal spacing and endpoint-margin formulations, the endpoint-exact
envelope sandwich, and Appendix A Lemma 4 (`lem:exp`, `main.tex:865-889`) of
Laura Clinton, Johannes Bausch, Joel Klassen, and Toby Cubitt,
*Phase Estimation of Local Hamiltonians on NISQ Hardware* (`arXiv:2110.13584`).

## Main definitions

* `Papers.arxiv_2110_13584.rQEEPSegment`, `abscissa`, `rQEEPBin`, `trueBinCount`: uniform
  partition `S_1, …, S_m` of `[-1/2, 1/2]`, random abscissas `x_0, …, x_{m+1}`, intervals
  `B_i`, and true eigenvalue counts `n_i` (`prob:sQEEA`, `main.tex:546-586`).
* `Papers.arxiv_2110_13584.literalLowerEnv`, `literalUpperEnv`, `repairedLowerEnv`,
  `repairedUpperEnv`, `envSum`, `rQEEPEstimate`, `rQEEPGap`: literal and endpoint-exact
  QEEP envelope sums (`main.tex:588-598`).
* `Papers.arxiv_2110_13584.segmentMeasure`, `rQEEPProductMeasure`: the product uniform
  probability measure `μ = ⨂_{k=1}^m Unif(S_k)` on `Fin m → ℝ`.

## Main results

* `Papers.arxiv_2110_13584.abscissa_step_le_xi`, `abscissa_cover_half_xi`, and
  `counterexample_rQEEP_spacing_quarter_xi`: spacing guarantees for random abscissas
  (with a counterexample showing the literal `< ξ / 4` in `main.tex:555` is sharpened to
  `≤ ξ / 2`).
* `Papers.arxiv_2110_13584.rQEEP_deterministic_well_posed`: deterministic well-posedness
  remark (`main.tex:561-563`) achieving `Δ = 0`.
* `Papers.arxiv_2110_13584.counterexample_literal_lem_exp_endpoint` and
  `counterexample_floor_M_breaks_upper_envelope`: disproofs showing that literal endpoint
  margins `R_0^{lwr} = [-1/2 + η, x_1 - η]` and `M = ⌊1/η⌋` break Lemma 4 and `n_i ≤ y_i^{upr}`.
* `Papers.arxiv_2110_13584.repaired_envelope_sandwich`: `y_i^{lwr} ≤ n_i ≤ y_i^{upr}` for
  the endpoint-exact envelopes with `M = ⌈1/η⌉`.
* `Papers.arxiv_2110_13584.lem_exp_repaired_lintegral`, `lem_exp_repaired`, and
  `measurable_rQEEPGap`: Lemma 4 (`lem:exp`, `main.tex:865-889`),
  `𝔼[∑_i (y_i^{upr} - y_i^{lwr})] ≤ 2^Q · 6 η m² ≤ 2^Q · 6 η (m + 1)²` on `rQEEPProductMeasure`.
-/

public section

namespace Papers.arxiv_2110_13584

open Matrix Cslib.Quantum MeasureTheory
open scoped ENNReal BigOperators

/-! ### Uniform segment partition, random abscissas, and bins (`prob:sQEEA`, `main.tex:546-586`) -/

/-- The `k`-th uniform segment `S_{k+1}` of width `1 / m = ξ / 2` partitioning `[-1/2, 1/2]`
(`main.tex:581`): half-open `[a_k, a_{k+1})` for `k + 1 < m` and closed `[a_k, 1/2]` for
`k + 1 = m`. -/
noncomputable def rQEEPSegment (m : ℕ) (k : Fin m) : Set ℝ :=
  if k.1 + 1 < m then
    Set.Ico (-1 / 2 + (k.1 : ℝ) / (m : ℝ)) (-1 / 2 + ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ))
  else
    Set.Icc (-1 / 2 + (k.1 : ℝ) / (m : ℝ)) (1 / 2)

/-- Every point `x ∈ rQEEPSegment m k` satisfies `-1/2 + k / m ≤ x ≤ -1/2 + (k + 1) / m`. -/
theorem mem_rQEEPSegment_bounds {m : ℕ} {k : Fin m} {t : ℝ} (ht : t ∈ rQEEPSegment m k) :
    -1 / 2 + (k.1 : ℝ) / (m : ℝ) ≤ t ∧ t ≤ -1 / 2 + ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hk_lt : k.1 < m := k.isLt
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [rQEEPSegment] at ht
  split_ifs at ht with hlt
  · exact ⟨ht.1, ht.2.le⟩
  · have hkm : k.1 + 1 = m := by omega
    have hr : -1 / 2 + ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ) = 1 / 2 := by
      rw [hkm, div_self hm]; ring
    rw [hr]
    exact ht

/-- `rQEEPSegment m k` is measurable. -/
theorem measurableSet_rQEEPSegment (m : ℕ) (k : Fin m) :
    MeasurableSet (rQEEPSegment m k) := by
  dsimp [rQEEPSegment]
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

/-- Every segment `rQEEPSegment m k` has Lebesgue measure `1 / m` (`= ξ / 2`). -/
theorem volume_rQEEPSegment {m : ℕ} (k : Fin m) :
    volume (rQEEPSegment m k) = ENNReal.ofReal (1 / (m : ℝ)) := by
  have hk_lt : k.1 < m := k.isLt
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [rQEEPSegment]
  split_ifs with hlt
  · rw [Real.volume_Ico]
    congr 1
    push_cast
    field_simp [hm]
    ring
  · have hkm : k.1 + 1 = m := by omega
    rw [Real.volume_Icc]
    congr 1
    have hk_eq : (k.1 : ℝ) = (m : ℝ) - 1 := by
      have : (k.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hkm
      linarith
    rw [hk_eq]
    field_simp [hm]
    ring

/-- The `m + 2` abscissas `x_0 = -1/2, x_1, …, x_m, x_{m+1} = 1/2` (`main.tex:553, 586`). -/
noncomputable def abscissa (m : ℕ) (x : Fin m → ℝ) (i : Fin (m + 2)) : ℝ :=
  if h0 : i.1 = 0 then -1 / 2
  else if hm : i.1 ≤ m then x ⟨i.1 - 1, by omega⟩
  else 1 / 2

@[simp]
theorem abscissa_zero (m : ℕ) (x : Fin m → ℝ) : abscissa m x 0 = -1 / 2 := by
  simp [abscissa]

@[simp]
theorem abscissa_last (m : ℕ) (x : Fin m → ℝ) :
    abscissa m x (Fin.last (m + 1)) = 1 / 2 := by
  simp [abscissa]

/-- Interior abscissas `abscissa m x ⟨k + 1, _⟩` equal `x k`. -/
theorem abscissa_interior (m : ℕ) (x : Fin m → ℝ) (k : Fin m) :
    abscissa m x ⟨k.1 + 1, by omega⟩ = x k := by
  have h2 : k.1 + 1 ≤ m := by omega
  simp [abscissa, h2]

/-- Valid random abscissa vector: each `x k` lies in `rQEEPSegment m k`. -/
def InSegments (m : ℕ) (x : Fin m → ℝ) : Prop :=
  ∀ k : Fin m, x k ∈ rQEEPSegment m k

/-- Upper and lower bounds on `abscissa m x i` for any `x` in the segments. -/
theorem abscissa_mem_bounds {m : ℕ} (hm : 0 < m) {x : Fin m → ℝ} (hx : InSegments m x)
    (i : Fin (m + 2)) :
    -1 / 2 + ((i.1 - 1 : ℕ) : ℝ) / (m : ℝ) ≤ abscissa m x i ∧
      abscissa m x i ≤ -1 / 2 + (i.1 : ℝ) / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  dsimp [abscissa]
  split_ifs with h0 hle
  · rw [h0]
    simp only [Nat.zero_sub, Nat.cast_zero, zero_div, add_zero, le_rfl, and_self]
  · have h := mem_rQEEPSegment_bounds (hx ⟨i.1 - 1, by omega⟩)
    have heq : (i.1 - 1 + 1 : ℕ) = i.1 := by omega
    simpa [heq] using h
  · have hi : i.1 = m + 1 := by omega
    have h1 : ((i.1 - 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (show i.1 - 1 = m by omega)
    have h2 : (i.1 : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hi
    rw [h1, h2, div_self hm0.ne']
    constructor
    · linarith
    · have : 0 ≤ 1 / (m : ℝ) := by positivity
      have hdiv : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp [hm0.ne']
      linarith

/-- Abscissas are nondecreasing whenever `x` lies in the segments `S_1, …, S_m`. -/
theorem abscissa_mono {m : ℕ} (hm : 0 < m) {x : Fin m → ℝ} (hx : InSegments m x) :
    Monotone (abscissa m x) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  intro i j hij
  by_cases heq : i = j
  · subst heq; exact le_rfl
  · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (fun h ↦ heq (Fin.ext h))
    have hi := (abscissa_mem_bounds hm hx i).2
    have hj := (abscissa_mem_bounds hm hx j).1
    have hle : (i.1 : ℝ) ≤ ((j.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 ≤ j.1 - 1 by omega)
    have hdiv : (i.1 : ℝ) / (m : ℝ) ≤ ((j.1 - 1 : ℕ) : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right hle hm0.le
    linarith

/-- Neighbouring abscissas satisfy `|x_{i+1} - x_i| ≤ ξ = 2 / m` (`prob:sQEEA`, `main.tex:555`). -/
theorem abscissa_step_le_xi {m : ℕ} (hm : 0 < m) {x : Fin m → ℝ} (hx : InSegments m x)
    (i : Fin (m + 1)) :
    |abscissa m x i.succ - abscissa m x i.castSucc| ≤ 2 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmono : abscissa m x i.castSucc ≤ abscissa m x i.succ :=
    abscissa_mono hm hx (Fin.le_iff_val_le_val.mpr (by simp))
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
  have hhi := (abscissa_mem_bounds hm hx i.succ).2
  have hlo := (abscissa_mem_bounds hm hx i.castSucc).1
  have hdiff : (i.succ.1 : ℝ) - ((i.castSucc.1 - 1 : ℕ) : ℝ) ≤ 2 := by
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · have : (i.castSucc.1 - 1 : ℕ) + 2 = i.succ.1 := by simp; omega
      have hcast : ((i.castSucc.1 - 1 : ℕ) : ℝ) + 2 = (i.succ.1 : ℝ) := by exact_mod_cast this
      linarith
  have hdiv : ((i.succ.1 : ℝ) - ((i.castSucc.1 - 1 : ℕ) : ℝ)) / (m : ℝ) ≤ 2 / (m : ℝ) :=
    div_le_div_of_nonneg_right hdiff hm0.le
  rw [sub_div] at hdiv
  linarith

/-- Every point `y ∈ [-1/2, 1/2]` lies within `ξ / 2 = 1 / m` of some abscissa `x_i`. -/
theorem abscissa_cover_half_xi {m : ℕ} (hm : 0 < m) {x : Fin m → ℝ} (hx : InSegments m x)
    {y : ℝ} (hy_lo : -1 / 2 ≤ y) (hy_hi : y ≤ 1 / 2) :
    ∃ i : Fin (m + 2), |y - abscissa m x i| ≤ (2 / (m : ℝ)) / 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  -- Locate the segment `k : Fin m` containing `y`.
  by_cases hy_top : y = 1 / 2
  · refine ⟨Fin.last (m + 1), ?_⟩
    rw [hy_top, abscissa_last, sub_self, abs_zero]
    positivity
  · have hy_lt : y < 1 / 2 := lt_of_le_of_ne hy_hi hy_top
    have hy0 : 0 ≤ (y + 1 / 2) * (m : ℝ) := mul_nonneg (by linarith) hm0.le
    set k : ℕ := Nat.floor ((y + 1 / 2) * (m : ℝ))
    have hk_lt : k < m := by
      have h1 : (y + 1 / 2) * (m : ℝ) < (m : ℝ) := by nlinarith
      exact Nat.floor_lt hy0 |>.mpr h1
    refine ⟨⟨k + 1, by omega⟩, ?_⟩
    rw [abscissa_interior m x ⟨k, hk_lt⟩]
    have hx_bd := mem_rQEEPSegment_bounds (hx ⟨k, hk_lt⟩)
    have hy_lo' : -1 / 2 + (k : ℝ) / (m : ℝ) ≤ y := by
      have h1 : (k : ℝ) ≤ (y + 1 / 2) * (m : ℝ) := Nat.floor_le hy0
      have h2 := (div_le_iff₀ hm0).mpr h1
      linarith
    have hy_hi' : y ≤ -1 / 2 + ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
      have h1 : (y + 1 / 2) * (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one ((y + 1 / 2) * (m : ℝ))
      have h2 := (lt_div_iff₀ hm0).mpr h1
      linarith
    have hwidth :
        (-1 / 2 + ((k + 1 : ℕ) : ℝ) / (m : ℝ)) - (-1 / 2 + (k : ℝ) / (m : ℝ)) =
          (2 / (m : ℝ)) / 2 := by
      push_cast; field_simp [hm0.ne']; ring
    rw [abs_le]
    constructor <;> linarith

/-- Counterexample to the literal `< ξ / 4` covering property in `prob:sQEEA` (`main.tex:555`):
for `m = 2` (`ξ = 1`), `x = ![-49/100, 49/100]` satisfies `InSegments 2 x`, yet the midpoint
`y = 0 ∈ [-1/2, 1/2]` satisfies `ξ / 4 = 1 / 4 < |0 - x_i|` for every `i : Fin 4`. -/
theorem counterexample_rQEEP_spacing_quarter_xi :
    let x : Fin 2 → ℝ := ![-49 / 100, 49 / 100]
    InSegments 2 x ∧
      ∀ i : Fin 4, (1 : ℝ) / 4 < |(0 : ℝ) - abscissa 2 x i| := by
  intro x
  constructor
  · intro k
    fin_cases k
    · simp only [rQEEPSegment, zero_add, Nat.one_lt_ofNat, ite_true, Set.mem_Ico, x]
      norm_num
    · simp only [rQEEPSegment, Nat.reduceAdd, lt_self_iff_false, ite_false, Set.mem_Icc, x]
      norm_num
  · intro i
    fin_cases i
    · change (1 : ℝ) / 4 < |(0 : ℝ) - abscissa 2 x 0|
      rw [abscissa_zero]; norm_num
    · have h1 : abscissa 2 x ⟨1, by omega⟩ = x 0 := abscissa_interior 2 x 0
      change (1 : ℝ) / 4 < |(0 : ℝ) - abscissa 2 x ⟨1, by omega⟩|
      rw [h1]; norm_num [x]
    · have h2 : abscissa 2 x ⟨2, by omega⟩ = x 1 := abscissa_interior 2 x 1
      change (1 : ℝ) / 4 < |(0 : ℝ) - abscissa 2 x ⟨2, by omega⟩|
      rw [h2]; norm_num [x]
    · simp only [abscissa]; norm_num

/-- The `i`-th rQEEP bin `B_{i+1}` (`main.tex:556`): half-open `[x_i, x_{i+1})` for `i < m`,
and closed `[x_m, 1/2]` for `i = m` so that every eigenvalue in `[-1/2, 1/2]` belongs to a
unique bin. -/
noncomputable def rQEEPBin (m : ℕ) (x : Fin m → ℝ) (i : Fin (m + 1)) : Set ℝ :=
  if i.1 < m then Set.Ico (abscissa m x i.castSucc) (abscissa m x i.succ)
  else Set.Icc (abscissa m x i.castSucc) (abscissa m x i.succ)

/-- Unfolding identity for `rQEEPBin`. -/
theorem rQEEPBin_eq (m : ℕ) (x : Fin m → ℝ) (i : Fin (m + 1)) :
    rQEEPBin m x i =
      if i.1 < m then Set.Ico (abscissa m x i.castSucc) (abscissa m x i.succ)
      else Set.Icc (abscissa m x i.castSucc) (abscissa m x i.succ) := by
  rfl

/-- True number `n_i` of eigenvalues of `H` in bin `rQEEPBin m x i` (`main.tex:556`). -/
noncomputable def trueBinCount {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    (hH : H.IsHermitian) (m : ℕ) (x : Fin m → ℝ) (i : Fin (m + 1)) : ℝ := by
  classical
  exact ((Finset.univ.filter fun a : Fin Q → Bool ↦ hH.eigenvalues a ∈ rQEEPBin m x i).card : ℝ)

/-- Unfolding identity for `trueBinCount`. -/
theorem trueBinCount_eq {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    (hH : H.IsHermitian) (m : ℕ) (x : Fin m → ℝ) (i : Fin (m + 1)) :
    trueBinCount H hH m x i = by
      classical
      exact ((Finset.univ.filter fun a : Fin Q → Bool ↦
        hH.eigenvalues a ∈ rQEEPBin m x i).card : ℝ) := by
  rfl

/-- Deterministic well-posedness of rQEEP (`main.tex:561-563`): for any `m ≥ 1` and any Hermitian
Hamiltonian `H` with spectrum in `[-1/2, 1/2]`, there exist abscissas `x` in `S_1, …, S_m`
avoiding every eigenvalue of `H`, and setting `y_i = n_i` achieves deviation `Δ = 0`. -/
theorem rQEEP_deterministic_well_posed {Q m : ℕ} (hm : 0 < m)
    (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (hH : H.IsHermitian) :
    ∃ x : Fin m → ℝ,
      InSegments m x ∧
      (∀ k : Fin m, ∀ a : Fin Q → Bool, hH.eigenvalues a ≠ x k) ∧
      ∑ i : Fin (m + 1), |trueBinCount H hH m x i - trueBinCount H hH m x i| = 0 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hex : ∀ k : Fin m, ∃ t ∈ rQEEPSegment m k, ∀ a : Fin Q → Bool, hH.eigenvalues a ≠ t := by
    intro k
    have hinf : (rQEEPSegment m k).Infinite := by
      have hsub : Set.Ioo (-1 / 2 + (k.1 : ℝ) / (m : ℝ))
          (-1 / 2 + ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ)) ⊆ rQEEPSegment m k := by
        intro t ht
        dsimp [rQEEPSegment]
        split_ifs with hlt
        · exact ⟨ht.1.le, ht.2⟩
        · have hkm : k.1 + 1 = m := by omega
          have hr : -1 / 2 + ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ) = 1 / 2 := by
            rw [hkm, div_self hm0.ne']; ring
          rw [hr] at ht
          exact ⟨ht.1.le, ht.2.le⟩
      have hlt : -1 / 2 + (k.1 : ℝ) / (m : ℝ) < -1 / 2 + ((k.1 + 1 : ℕ) : ℝ) / (m : ℝ) := by
        have : (k.1 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k.1
        linarith [div_lt_div_of_pos_right this hm0]
      exact (Set.Ioo_infinite hlt).mono hsub
    have hfin : (Set.range hH.eigenvalues).Finite := Set.finite_range _
    obtain ⟨t, ht_seg, ht_not⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨t, ht_seg, fun a ha ↦ ht_not ⟨a, ha⟩⟩
  choose x hx_seg hx_avoid using hex
  exact ⟨x, hx_seg, hx_avoid, by simp⟩

/-! ### Literal vs. endpoint-exact envelopes (`main.tex:588-598`) and counterexamples -/

/-- Literal lower envelope region `R_i^{lwr} = [x_i + η, x_{i+1} - η]` (`main.tex:593`). -/
noncomputable def literalLowerEnv (m : ℕ) (x : Fin m → ℝ) (η : ℝ) (i : Fin (m + 1)) : Set ℝ :=
  Set.Icc (abscissa m x i.castSucc + η) (abscissa m x i.succ - η)

/-- Literal upper envelope region `R_i^{upr} = [x_i - η, x_{i+1} + η]` (`main.tex:595`). -/
noncomputable def literalUpperEnv (m : ℕ) (x : Fin m → ℝ) (η : ℝ) (i : Fin (m + 1)) : Set ℝ :=
  Set.Icc (abscissa m x i.castSucc - η) (abscissa m x i.succ + η)

/-- Endpoint-exact lower envelope region: removes the fixed-endpoint margins at `x_0 = -1/2`
and `x_{m+1} = 1/2` (where no eigenvalues exist outside `[-1/2, 1/2]`). -/
noncomputable def repairedLowerEnv (m : ℕ) (x : Fin m → ℝ) (η : ℝ) (i : Fin (m + 1)) : Set ℝ :=
  if i.1 = 0 then Set.Iic (abscissa m x i.succ - η)
  else if i.1 = m then Set.Ici (abscissa m x i.castSucc + η)
  else Set.Icc (abscissa m x i.castSucc + η) (abscissa m x i.succ - η)

/-- Endpoint-exact upper envelope region matching `repairedLowerEnv`. -/
noncomputable def repairedUpperEnv (m : ℕ) (x : Fin m → ℝ) (η : ℝ) (i : Fin (m + 1)) : Set ℝ :=
  if i.1 = 0 then Set.Iic (abscissa m x i.succ + η)
  else if i.1 = m then Set.Ici (abscissa m x i.castSucc - η)
  else Set.Icc (abscissa m x i.castSucc - η) (abscissa m x i.succ + η)

/-- Envelope count `2^Q ∑_{w_j ∈ R} q_j` over bin indices `j ∈ {0, …, M}` (`main.tex:590-592`). -/
noncomputable def envSum (Q M : ℕ) (q : ℕ → ℝ) (η : ℝ) (R : Set ℝ) : ℝ :=
  by
    classical
    exact (2 ^ Q : ℝ) *
      ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ R), q j

/-- Midpoint estimate `y_i = (y_i^{lwr} + y_i^{upr}) / 2` (`main.tex:598`) using endpoint-exact
envelopes and `M = ⌈1 / η⌉`. -/
noncomputable def rQEEPEstimate (Q m : ℕ) (q : ℕ → ℝ) (η : ℝ) (x : Fin m → ℝ)
    (i : Fin (m + 1)) : ℝ :=
  let M := Nat.ceil (1 / η)
  (envSum Q M q η (repairedLowerEnv m x η i) + envSum Q M q η (repairedUpperEnv m x η i)) / 2

/-- Total envelope gap `∑_i (y_i^{upr} - y_i^{lwr})` (`main.tex:600, 869`) using endpoint-exact
envelopes and `M = ⌈1 / η⌉`. -/
noncomputable def rQEEPGap (Q m : ℕ) (q : ℕ → ℝ) (η : ℝ) (x : Fin m → ℝ) : ℝ :=
  let M := Nat.ceil (1 / η)
  ∑ i : Fin (m + 1),
    (envSum Q M q η (repairedUpperEnv m x η i) - envSum Q M q η (repairedLowerEnv m x η i))

/-- Unfolding identity for `repairedLowerEnv`. -/
theorem repairedLowerEnv_eq (m : ℕ) (x : Fin m → ℝ) (η : ℝ) (i : Fin (m + 1)) :
    repairedLowerEnv m x η i =
      if i.1 = 0 then Set.Iic (abscissa m x i.succ - η)
      else if i.1 = m then Set.Ici (abscissa m x i.castSucc + η)
      else Set.Icc (abscissa m x i.castSucc + η) (abscissa m x i.succ - η) := by
  rfl

/-- Unfolding identity for `repairedUpperEnv`. -/
theorem repairedUpperEnv_eq (m : ℕ) (x : Fin m → ℝ) (η : ℝ) (i : Fin (m + 1)) :
    repairedUpperEnv m x η i =
      if i.1 = 0 then Set.Iic (abscissa m x i.succ + η)
      else if i.1 = m then Set.Ici (abscissa m x i.castSucc - η)
      else Set.Icc (abscissa m x i.castSucc - η) (abscissa m x i.succ + η) := by
  rfl

/-- Unfolding identity for `envSum`. -/
theorem envSum_eq (Q M : ℕ) (q : ℕ → ℝ) (η : ℝ) (R : Set ℝ) :
    envSum Q M q η R =
      by
        classical
        exact (2 ^ Q : ℝ) *
          ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ R), q j := by
  rfl

/-- Unfolding identity for `rQEEPEstimate`. -/
theorem rQEEPEstimate_eq (Q m : ℕ) (q : ℕ → ℝ) (η : ℝ) (x : Fin m → ℝ) (i : Fin (m + 1)) :
    rQEEPEstimate Q m q η x i =
      (envSum Q (Nat.ceil (1 / η)) q η (repairedLowerEnv m x η i) +
        envSum Q (Nat.ceil (1 / η)) q η (repairedUpperEnv m x η i)) / 2 := by
  rfl

/-- Unfolding identity for `rQEEPGap`. -/
theorem rQEEPGap_eq (Q m : ℕ) (q : ℕ → ℝ) (η : ℝ) (x : Fin m → ℝ) :
    rQEEPGap Q m q η x =
      ∑ i : Fin (m + 1),
        (envSum Q (Nat.ceil (1 / η)) q η (repairedUpperEnv m x η i) -
          envSum Q (Nat.ceil (1 / η)) q η (repairedLowerEnv m x η i)) := by
  rfl

/-- Counterexample to Lemma 4 (`lem:exp`, `main.tex:865-871`) under the literal envelope
definition `R_0^{lwr} = [-1/2 + η, x_1 - η]`: for the valid Hermitian Hamiltonian
`H = (-1 / 2) • I` on `Q` qubits (spectrum `{-1/2} ⊆ [-1/2, 1/2]`), any `m ≥ 1`, any `η > 0`,
and any `QEEPIndicator η f`, the literal envelope gap is at least `2^Q` for *every* realization
`x` in `S_1, …, S_m` — violating `2^Q * 6 η (m + 1)^2` whenever `6 η (m + 1)^2 < 1`. -/
theorem counterexample_literal_lem_exp_endpoint {Q m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} (hf : QEEPIndicator η f)
    (hsmall : 6 * η * ((m + 1 : ℕ) : ℝ) ^ 2 < 1) :
    let H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ := ((-1 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)
    ∃ hH : H.IsHermitian,
      (∀ a, |hH.eigenvalues a| ≤ 1 / 2) ∧
      ∀ x : Fin m → ℝ, InSegments m x →
        let p : ℕ → ℝ := fun j ↦ qeepIdealProb H (maximallyMixed Q) hH f η j
        let M : ℕ := Nat.floor (1 / η)
        (2 ^ Q : ℝ) * 6 * η * ((m + 1 : ℕ) : ℝ) ^ 2 <
          ∑ i : Fin (m + 1),
            (envSum Q M p η (literalUpperEnv m x η i) -
              envSum Q M p η (literalLowerEnv m x η i)) := by
  intro H
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, Complex.conj_ofReal]
  have heig : ∀ a : Fin Q → Bool, hH.eigenvalues a = -1 / 2 := by
    intro a
    have hv := hH.toEuclideanLin_eigenvectorBasis a
    have hH_mul : H.toEuclideanLin (hH.eigenvectorBasis a) =
        ((-1 / 2 : ℝ) : ℂ) • (hH.eigenvectorBasis a) := by
      ext i
      change (H *ᵥ (hH.eigenvectorBasis a).ofLp) i = _
      simp [H, Matrix.smul_mulVec]
    rw [hH_mul] at hv
    have hne : hH.eigenvectorBasis a ≠ 0 := by
      intro h0
      have h1 := hH.eigenvectorBasis.orthonormal.1 a
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hsc : ((-1 / 2 : ℝ) : ℂ) = (hH.eigenvalues a : ℂ) :=
      smul_left_injective ℂ hne hv
    exact (Complex.ofReal_injective hsc).symm
  refine ⟨hH, fun a ↦ by rw [heig a]; norm_num, fun x hx ↦ ?_⟩
  intro p M
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ by
    dsimp [p]
    rw [qeepIdealProb_maximallyMixed]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ (hf.range_mem _).1)
  have hp0 : p 0 = 1 := by
    dsimp [p]
    rw [qeepIdealProb_maximallyMixed]
    simp only [heig, qeepBinCenter_eq, Nat.cast_zero, zero_mul, zero_sub,
      show (-1 / 2 : ℝ) - -(1 / 2) = 0 by ring, hf.apply_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 ^ Q : ℝ) ≠ 0 := by positivity
    field_simp [h2]
  have hterm_nn : ∀ i : Fin (m + 1),
      0 ≤ envSum Q M p η (literalUpperEnv m x η i) - envSum Q M p η (literalLowerEnv m x η i) := by
    intro i
    classical
    simp only [envSum, sub_nonneg]
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hp_nn j)) (by positivity)
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, ⟨by linarith [hj.2.1], by linarith [hj.2.2]⟩⟩
  have hterm0 : (2 ^ Q : ℝ) ≤
      envSum Q M p η (literalUpperEnv m x η 0) - envSum Q M p η (literalLowerEnv m x η 0) := by
    classical
    -- `w_0 = -1/2` lies in `literalUpperEnv m x η 0` but NOT in `literalLowerEnv m x η 0`,
    -- and `p j = 0` for all `j ≥ 1`.
    have hp_pos : ∀ j : ℕ, 1 ≤ j → p j = 0 := by
      intro j hj
      dsimp [p]
      rw [qeepIdealProb_maximallyMixed]
      suffices hzero : ∑ a : Fin Q → Bool, f (hH.eigenvalues a - qeepBinCenter η j) = 0 by
        rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [heig a, qeepBinCenter_eq]
      apply hf.support_open
      simp only [Set.mem_Ioo, not_and_or, not_lt]
      left
      have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      nlinarith
    have h0_in_upr : qeepBinCenter η 0 ∈ literalUpperEnv m x η 0 := by
      simp only [qeepBinCenter_eq, Nat.cast_zero, zero_mul, zero_sub, literalUpperEnv, Set.mem_Icc,
        Fin.castSucc_zero, abscissa_zero]
      have hx1 : -1 / 2 ≤ abscissa m x (0 : Fin (m + 1)).succ := by
        simpa using abscissa_mono hm hx (Fin.zero_le (0 : Fin (m + 1)).succ)
      exact ⟨by linarith, by linarith⟩
    have h0_not_lwr : qeepBinCenter η 0 ∉ literalLowerEnv m x η 0 := by
      simp only [qeepBinCenter_eq, Nat.cast_zero, zero_mul, zero_sub, literalLowerEnv, Set.mem_Icc,
        Fin.castSucc_zero, abscissa_zero, not_and_or, not_le]
      left; linarith
    have hlwr0 : envSum Q M p η (literalLowerEnv m x η 0) = 0 := by
      simp only [envSum]
      have hs : ∑ j ∈ (Finset.range (M + 1)).filter
          (fun j ↦ qeepBinCenter η j ∈ literalLowerEnv m x η 0), p j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' := (Finset.mem_filter.mp hj).2
        have hjne : j ≠ 0 := fun h0 ↦ h0_not_lwr (h0 ▸ hj')
        exact hp_pos j (Nat.one_le_iff_ne_zero.mpr hjne)
      rw [hs, mul_zero]
    have hupr0 : (2 ^ Q : ℝ) ≤ envSum Q M p η (literalUpperEnv m x η 0) := by
      simp only [envSum]
      have h0mem : 0 ∈ (Finset.range (M + 1)).filter
          (fun j ↦ qeepBinCenter η j ∈ literalUpperEnv m x η 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), h0_in_upr⟩
      have hle : p 0 ≤ ∑ j ∈ (Finset.range (M + 1)).filter
          (fun j ↦ qeepBinCenter η j ∈ literalUpperEnv m x η 0), p j :=
        Finset.single_le_sum (fun j _ ↦ hp_nn j) h0mem
      rw [hp0] at hle
      nlinarith [show (0 : ℝ) < (2 ^ Q : ℝ) by positivity]
    linarith
  have hsum_ge : (2 ^ Q : ℝ) ≤ ∑ i : Fin (m + 1),
      (envSum Q M p η (literalUpperEnv m x η i) - envSum Q M p η (literalLowerEnv m x η i)) :=
    le_trans hterm0 (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ 0))
  have h2Q_pos : (0 : ℝ) < (2 ^ Q : ℝ) := by positivity
  nlinarith

/-- Counterexample showing that `M = ⌊1 / η⌋` in `prob:qeep` (`main.tex:459`) breaks the upper
envelope inequality `n_i ≤ y_i^{upr}` (`main.tex:902`) when `1 / η ∉ ℤ`: for `η = 2 / 3`
(`M = ⌊3 / 2⌋ = 1`, `w_1 = 1 / 6`), the paper's `cos²` indicator `cosSqIndicator (2 / 3)`, and
`H = (1 / 2) • I` on `Q` qubits, `y_m^{upr} ≤ 2^Q / 2 < 2^Q = n_m`. -/
theorem counterexample_floor_M_breaks_upper_envelope {Q m : ℕ} (hm : 0 < m) :
    let H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)
    ∃ hH : H.IsHermitian,
      (∀ a, |hH.eigenvalues a| ≤ 1 / 2) ∧
      ∀ x : Fin m → ℝ, InSegments m x →
        let p : ℕ → ℝ :=
          fun j ↦ qeepIdealProb H (maximallyMixed Q) hH (cosSqIndicator (2 / 3)) (2 / 3) j
        let M : ℕ := Nat.floor (1 / (2 / 3 : ℝ))
        envSum Q M p (2 / 3) (literalUpperEnv m x (2 / 3) (Fin.last m)) <
          trueBinCount H hH m x (Fin.last m) := by
  intro H
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, Complex.conj_ofReal]
  have heig : ∀ a : Fin Q → Bool, hH.eigenvalues a = 1 / 2 := by
    intro a
    have hv := hH.toEuclideanLin_eigenvectorBasis a
    have hH_mul : H.toEuclideanLin (hH.eigenvectorBasis a) =
        ((1 / 2 : ℝ) : ℂ) • (hH.eigenvectorBasis a) := by
      ext i
      change (H *ᵥ (hH.eigenvectorBasis a).ofLp) i = _
      simp [H, Matrix.smul_mulVec]
    rw [hH_mul] at hv
    have hne : hH.eigenvectorBasis a ≠ 0 := by
      intro h0
      have h1 := hH.eigenvectorBasis.orthonormal.1 a
      rw [h0, norm_zero] at h1
      norm_num at h1
    exact (Complex.ofReal_injective (smul_left_injective ℂ hne hv)).symm
  refine ⟨hH, fun a ↦ by rw [heig a]; norm_num, fun x hx ↦ ?_⟩
  intro p M
  classical
  have hM : M = 1 := by
    dsimp [M]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hp0 : p 0 = 0 := by
    dsimp [p]
    rw [qeepIdealProb_maximallyMixed]
    have hzero : ∑ a : Fin Q → Bool,
        cosSqIndicator (2 / 3) (hH.eigenvalues a - qeepBinCenter (2 / 3) 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [heig a, qeepBinCenter_eq, cosSqIndicator_eq]
      simp only [Nat.cast_zero, zero_mul, zero_sub]
      split_ifs with hcond
      · norm_num at hcond
      · rfl
    rw [hzero, mul_zero]
  have hp1 : p 1 = 1 / 2 := by
    dsimp [p]
    rw [qeepIdealProb_maximallyMixed]
    have hval : ∀ a : Fin Q → Bool,
        cosSqIndicator (2 / 3) (hH.eigenvalues a - qeepBinCenter (2 / 3) 1) = 1 / 2 := by
      intro a
      rw [heig a, qeepBinCenter_eq, cosSqIndicator_eq]
      simp only [Nat.cast_one, one_mul]
      have hcond : -(2 / 3 : ℝ) < 1 / 2 - (2 / 3 - 1 / 2) ∧
          (1 / 2 - (2 / 3 - 1 / 2) : ℝ) < 2 / 3 := by
        norm_num
      simp only [hcond]
      have harg : Real.pi * (1 / 2 - (2 / 3 - 1 / 2)) / (2 * (2 / 3)) = Real.pi / 4 := by ring
      rw [harg, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2Q : (2 ^ Q : ℝ) ≠ 0 := by positivity
    field_simp [h2Q]
  have hcount : trueBinCount H hH m x (Fin.last m) = (2 ^ Q : ℝ) := by
    have hall : ∀ a : Fin Q → Bool, hH.eigenvalues a ∈ rQEEPBin m x (Fin.last m) := by
      intro a
      rw [heig a, rQEEPBin]
      simp only [Fin.val_last, lt_self_iff_false, ite_false, Set.mem_Icc]
      have hlo : abscissa m x (Fin.last m).castSucc ≤ 1 / 2 := by
        simpa [abscissa_last] using abscissa_mono hm hx (Fin.le_last (Fin.last m).castSucc)
      have hhi : abscissa m x (Fin.last m).succ = 1 / 2 := by
        have : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
        rw [this, abscissa_last]
      exact ⟨hlo, by linarith⟩
    simp [trueBinCount, Finset.filter_true_of_mem (fun a _ ↦ hall a)]
  have henv_le : envSum Q M p (2 / 3) (literalUpperEnv m x (2 / 3) (Fin.last m)) ≤
      (2 ^ Q : ℝ) * (1 / 2) := by
    rw [envSum, hM]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := p)
      (Finset.filter_subset (fun j ↦ qeepBinCenter (2 / 3) j ∈
        literalUpperEnv m x (2 / 3) (Fin.last m)) (Finset.range 2))
      (fun j hj _ ↦ by
        rcases Finset.mem_range.mp hj with _
        interval_cases j
        · rw [hp0]
        · rw [hp1]; norm_num)
    have hsum2 : ∑ j ∈ Finset.range 2, p j = 1 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1, zero_add]
    linarith
  rw [hcount]
  have h2Q_pos : (0 : ℝ) < (2 ^ Q : ℝ) := by positivity
  linarith

/-! ### Repaired endpoint-exact envelope sandwich (`main.tex:902`) -/

/-- For the endpoint-exact envelopes with `M = ⌈1 / η⌉` and any `QEEPIndicator η f`,
every bin satisfies the exact sandwich `y_i^{lwr} ≤ n_i ≤ y_i^{upr}` for all Hamiltonians
with spectrum in `[-1/2, 1/2]`. -/
theorem repaired_envelope_sandwich {Q m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (hspec : ∀ a, |hH.eigenvalues a| ≤ 1 / 2)
    {η : ℝ} {f : ℝ → ℝ} (hf : QEEPIndicator η f)
    (x : Fin m → ℝ) (i : Fin (m + 1)) :
    let p : ℕ → ℝ := fun j ↦ qeepIdealProb H (maximallyMixed Q) hH f η j
    let M : ℕ := Nat.ceil (1 / η)
    envSum Q M p η (repairedLowerEnv m x η i) ≤ trueBinCount H hH m x i ∧
      trueBinCount H hH m x i ≤ envSum Q M p η (repairedUpperEnv m x η i) := by
  intro p M
  classical
  have hη : 0 < η := hf.eta_pos
  have hM : 1 ≤ (M : ℝ) * η := by
    have := Nat.le_ceil (1 / η)
    exact (div_le_iff₀ hη).mp this
  have h2Q_ne : (2 ^ Q : ℝ) ≠ 0 := by positivity
  -- Rewrite `envSum Q M p η R` as `∑ a, ∑_{w_j ∈ R} f(λ_a - w_j)`.
  have henv_eq : ∀ R : Set ℝ,
      envSum Q M p η R =
        ∑ a : Fin Q → Bool,
          ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ R),
            f (hH.eigenvalues a - qeepBinCenter η j) := by
    intro R
    simp only [envSum, p, qeepIdealProb_maximallyMixed]
    rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ h2Q_ne, one_mul, Finset.sum_comm]
  have hcount_eq :
      trueBinCount H hH m x i =
        ∑ a : Fin Q → Bool, if hH.eigenvalues a ∈ rQEEPBin m x i then (1 : ℝ) else 0 := by
    simp [trueBinCount, Finset.sum_boole]
  rw [henv_eq, henv_eq, hcount_eq]
  constructor
  · -- Lower envelope: `∑_{w_j ∈ R_i^{lwr}} f(λ_a - w_j) ≤ 1_{λ_a ∈ B_i}`.
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hlam := abs_le.mp (hspec a)
    by_cases hmem : hH.eigenvalues a ∈ rQEEPBin m x i
    · simp only [hmem, ite_true]
      calc
        ∑ j ∈ (Finset.range (M + 1)).filter
            (fun j ↦ qeepBinCenter η j ∈ repairedLowerEnv m x η i),
            f (hH.eigenvalues a - qeepBinCenter η j)
          ≤ ∑ j ∈ Finset.range (M + 1), f (hH.eigenvalues a - qeepBinCenter η j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ ↦ (hf.range_mem _).1)
        _ = 1 := hf.sum_range_eq_one hM (by linarith [hlam.1]) hlam.2
    · simp only [hmem, ite_false]
      refine le_of_eq (Finset.sum_eq_zero fun j hj ↦ ?_)
      have hjR : qeepBinCenter η j ∈ repairedLowerEnv m x η i := (Finset.mem_filter.mp hj).2
      apply hf.support_open
      simp only [Set.mem_Ioo, not_and_or, not_lt]
      dsimp [repairedLowerEnv] at hjR
      dsimp [rQEEPBin] at hmem
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ite_true, Set.mem_Iic] at hjR
        have hilt : i.1 < m := by omega
        simp only [hilt, ite_true, Set.mem_Ico, not_and_or, not_le, not_lt] at hmem
        have hax0 : abscissa m x i.castSucc = -1 / 2 := by
          have : i.castSucc = 0 := Fin.ext (by simp [hi0])
          rw [this, abscissa_zero]
        rcases hmem with h1 | h2
        · linarith [hlam.1]
        · right; linarith
      · by_cases him : i.1 = m
        · have hm_ne : m ≠ 0 := hm.ne'
          simp only [him, hm_ne, ite_false, ite_true, Set.mem_Ici] at hjR
          simp only [him, lt_self_iff_false, ite_false, Set.mem_Icc, not_and_or, not_le] at hmem
          have hax1 : abscissa m x i.succ = 1 / 2 := by
            have : i.succ = Fin.last (m + 1) := Fin.ext (by simp [him])
            rw [this, abscissa_last]
          rcases hmem with h1 | h2
          · left; linarith
          · linarith [hlam.2]
        · simp only [hi0, him, ite_false, Set.mem_Icc] at hjR
          have hilt : i.1 < m := by omega
          simp only [hilt, ite_true, Set.mem_Ico, not_and_or, not_le, not_lt] at hmem
          rcases hmem with h1 | h2
          · left; linarith
          · right; linarith
  · -- Upper envelope: `1_{λ_a ∈ B_i} ≤ ∑_{w_j ∈ R_i^{upr}} f(λ_a - w_j)`.
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hlam := abs_le.mp (hspec a)
    by_cases hmem : hH.eigenvalues a ∈ rQEEPBin m x i
    · simp only [hmem, ite_true]
      rw [← hf.sum_range_eq_one hM (by linarith [hlam.1]) hlam.2]
      refine le_of_eq (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_).symm
      by_contra hf_ne
      have hwin : hH.eigenvalues a - qeepBinCenter η j ∈ Set.Ioo (-η) η := by
        by_contra hnot_oo
        exact hf_ne (hf.support_open _ hnot_oo)
      apply hnot
      refine Finset.mem_filter.mpr ⟨hj, ?_⟩
      dsimp [repairedUpperEnv]
      dsimp [rQEEPBin] at hmem
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ite_true, Set.mem_Iic]
        have hilt : i.1 < m := by omega
        simp only [hilt, ite_true, Set.mem_Ico] at hmem
        linarith [hwin.1, hmem.2]
      · by_cases him : i.1 = m
        · have hm_ne : m ≠ 0 := hm.ne'
          simp only [him, hm_ne, ite_false, ite_true, Set.mem_Ici]
          simp only [him, lt_self_iff_false, ite_false, Set.mem_Icc] at hmem
          linarith [hwin.2, hmem.1]
        · simp only [hi0, him, ite_false, Set.mem_Icc]
          have hilt : i.1 < m := by omega
          simp only [hilt, ite_true, Set.mem_Ico] at hmem
          exact ⟨by linarith [hwin.2, hmem.1], by linarith [hwin.1, hmem.2]⟩
    · simp only [hmem, ite_false]
      exact Finset.sum_nonneg fun j _ ↦ (hf.range_mem _).1

/-! ### Product uniform probability measure and Lemma 4 (`lem:exp`, `main.tex:865-889`) -/

/-- Uniform probability measure on segment `S_{k+1}` (`rQEEPSegment m k`). -/
noncomputable def segmentMeasure (m : ℕ) (k : Fin m) : Measure ℝ :=
  (m : ℝ≥0∞) • volume.restrict (rQEEPSegment m k)

/-- `segmentMeasure m k` is a probability measure whenever `0 < m`. -/
theorem isProbabilityMeasure_segmentMeasure {m : ℕ} (k : Fin m) :
    IsProbabilityMeasure (segmentMeasure m k) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 k)
  refine ⟨?_⟩
  simp only [segmentMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    volume_rQEEPSegment k]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hm.ne'), ENNReal.ofReal_one]

/-- Product uniform probability measure `μ = ⨂_{k=1}^m Unif(S_k)` on `Fin m → ℝ`
(`main.tex:586, 876`). -/
noncomputable def rQEEPProductMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (segmentMeasure m)

/-- `rQEEPProductMeasure m` is a probability measure. -/
theorem isProbabilityMeasure_rQEEPProductMeasure (m : ℕ) :
    IsProbabilityMeasure (rQEEPProductMeasure m) := by
  let : ∀ k : Fin m, IsProbabilityMeasure (segmentMeasure m k) :=
    fun k ↦ isProbabilityMeasure_segmentMeasure k
  exact Measure.pi.instIsProbabilityMeasure _

/-- Ambiguous boundary set around a single eigenvalue `lam`: points `x ∈ ℝ` such that
`[x - η, x + η]` contains some bin center `w_j` with `|lam - w_j| < η` (`main.tex:873-876`). -/
def ambigSet (η lam : ℝ) : Set ℝ :=
  {x : ℝ | ∃ j : ℕ, qeepBinCenter η j ∈ Set.Icc (x - η) (x + η) ∧
    lam - qeepBinCenter η j ∈ Set.Ioo (-η) η}

/-- Volume argument of Lemma 4 (`main.tex:873-879`): for any `η > 0` and any eigenvalue `lam`,
`ambigSet η lam` is contained in a closed interval of length `3 η`, so its probability under
`segmentMeasure m k` is at most `3 η m = 6 η / ξ`. -/
theorem segmentMeasure_ambigSet_le {m : ℕ} (k : Fin m) {η : ℝ} (hη : 0 < η) (lam : ℝ) :
    segmentMeasure m k (ambigSet η lam) ≤ ENNReal.ofReal (3 * η * (m : ℝ)) := by
  let j0 : ℤ := Int.floor ((lam + 1 / 2) / η)
  have hj0_le : (j0 : ℝ) * η ≤ lam + 1 / 2 := (le_div_iff₀ hη).mp (Int.floor_le _)
  have hj0_lt : lam + 1 / 2 < ((j0 : ℝ) + 1) * η := (div_lt_iff₀ hη).mp (Int.lt_floor_add_one _)
  have hsub : ambigSet η lam ⊆
      Set.Icc ((j0 : ℝ) * η - 1 / 2 - η) ((j0 : ℝ) * η - 1 / 2 + 2 * η) := by
    rintro x ⟨j, hj_in, hj_oo⟩
    have hj_gt : (j0 : ℝ) - 1 < (j : ℝ) := by
      have : ((j0 : ℝ) - 1) * η < (j : ℝ) * η := by
        simp only [qeepBinCenter_eq] at hj_oo
        linarith [hj_oo.2]
      exact lt_of_mul_lt_mul_right this hη.le
    have hj_lt : (j : ℝ) < (j0 : ℝ) + 2 := by
      have : (j : ℝ) * η < ((j0 : ℝ) + 2) * η := by
        simp only [qeepBinCenter_eq] at hj_oo
        linarith [hj_oo.1]
      exact lt_of_mul_lt_mul_right this hη.le
    have hj_int_lo : j0 ≤ (j : ℤ) := by
      have : (j0 - 1 : ℤ) < (j : ℤ) := by exact_mod_cast hj_gt
      omega
    have hj_int_hi : (j : ℤ) ≤ j0 + 1 := by
      have : (j : ℤ) < j0 + 2 := by exact_mod_cast hj_lt
      omega
    have hj_r_lo : (j0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_int_lo
    have hj_r_hi : (j : ℝ) ≤ (j0 : ℝ) + 1 := by exact_mod_cast hj_int_hi
    simp only [qeepBinCenter_eq, Set.mem_Icc] at hj_in
    exact ⟨by nlinarith, by nlinarith⟩
  calc
    segmentMeasure m k (ambigSet η lam)
      ≤ segmentMeasure m k
          (Set.Icc ((j0 : ℝ) * η - 1 / 2 - η) ((j0 : ℝ) * η - 1 / 2 + 2 * η)) :=
        measure_mono hsub
    _ = (m : ℝ≥0∞) * volume (Set.Icc ((j0 : ℝ) * η - 1 / 2 - η) ((j0 : ℝ) * η - 1 / 2 + 2 * η) ∩
          rQEEPSegment m k) := by
        simp [segmentMeasure, Measure.restrict_apply, measurableSet_Icc]
    _ ≤ (m : ℝ≥0∞) * volume
          (Set.Icc ((j0 : ℝ) * η - 1 / 2 - η) ((j0 : ℝ) * η - 1 / 2 + 2 * η)) :=
        mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) zero_le
    _ = (m : ℝ≥0∞) * ENNReal.ofReal (3 * η) := by
        rw [Real.volume_Icc]
        congr 2
        ring
    _ = ENNReal.ofReal (3 * η * (m : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m), mul_comm]

/-- Pointwise bound on `rQEEPGap` by boundary-ambiguity indicators across the `m` interior
random abscissas (`main.tex:873-887`). -/
theorem rQEEPGap_le_sum_ambig {Q m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (hspec : ∀ a, |hH.eigenvalues a| ≤ 1 / 2)
    {η : ℝ} {f : ℝ → ℝ} (hf : QEEPIndicator η f)
    {x : Fin m → ℝ} :
    let p : ℕ → ℝ := fun j ↦ qeepIdealProb H (maximallyMixed Q) hH f η j
    rQEEPGap Q m p η x ≤
      ∑ k : Fin m, ∑ a : Fin Q → Bool,
        Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (2 : ℝ)) (x k) := by
  intro p
  classical
  have hη : 0 < η := hf.eta_pos
  set M : ℕ := Nat.ceil (1 / η)
  have hM : 1 ≤ (M : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil (1 / η))
  have h2Q_ne : (2 ^ Q : ℝ) ≠ 0 := by positivity
  -- Helper: for any bin `i`, `y_upr i - y_lwr i` sums `f(λ_a - w_j)` over `R_i^{upr} \ R_i^{lwr}`.
  have hbin_diff : ∀ i : Fin (m + 1),
      envSum Q M p η (repairedUpperEnv m x η i) - envSum Q M p η (repairedLowerEnv m x η i) =
        ∑ a : Fin Q → Bool,
          ∑ j ∈ (Finset.range (M + 1)).filter
              (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i ∧
                qeepBinCenter η j ∉ repairedLowerEnv m x η i),
            f (hH.eigenvalues a - qeepBinCenter η j) := by
    intro i
    have hsub :
        (Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ repairedLowerEnv m x η i) ⊆
          (Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i) := by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have hjL := hj.2
      dsimp [repairedLowerEnv] at hjL
      dsimp [repairedUpperEnv]
      split_ifs at hjL ⊢
      · exact le_trans hjL (by linarith)
      · exact le_trans (by linarith) hjL
      · exact ⟨by linarith [hjL.1], by linarith [hjL.2]⟩
    have hsdiff :
        ((Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i)) \
          ((Finset.range (M + 1)).filter (fun j ↦ qeepBinCenter η j ∈ repairedLowerEnv m x η i)) =
        (Finset.range (M + 1)).filter
          (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i ∧
            qeepBinCenter η j ∉ repairedLowerEnv m x η i) := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      tauto
    simp only [envSum, ← mul_sub, ← Finset.sum_sdiff_eq_sub hsub, hsdiff, p,
      qeepIdealProb_maximallyMixed]
    rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ h2Q_ne, one_mul, Finset.sum_comm]
  -- Bound a single `(a, i)` contribution by boundary indicators at the interior endpoints.
  have hstrip_le : ∀ (a : Fin Q → Bool) (z : ℝ),
      ∑ j ∈ (Finset.range (M + 1)).filter
          (fun j ↦ qeepBinCenter η j ∈ Set.Icc (z - η) (z + η)),
          f (hH.eigenvalues a - qeepBinCenter η j) ≤
        Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ)) z := by
    intro a z
    by_cases hz : z ∈ ambigSet η (hH.eigenvalues a)
    · rw [Set.indicator_of_mem hz]
      have hlam := abs_le.mp (hspec a)
      calc
        ∑ j ∈ (Finset.range (M + 1)).filter
            (fun j ↦ qeepBinCenter η j ∈ Set.Icc (z - η) (z + η)),
            f (hH.eigenvalues a - qeepBinCenter η j)
          ≤ ∑ j ∈ Finset.range (M + 1), f (hH.eigenvalues a - qeepBinCenter η j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ ↦ (hf.range_mem _).1)
        _ = 1 := hf.sum_range_eq_one hM (by linarith [hlam.1]) hlam.2
    · rw [Set.indicator_of_notMem hz]
      refine le_of_eq (Finset.sum_eq_zero fun j hj ↦ ?_)
      have hj_in := (Finset.mem_filter.mp hj).2
      apply hf.support_open
      intro hoo
      exact hz ⟨j, hj_in, hoo⟩
  have hbin_le : ∀ i : Fin (m + 1),
      envSum Q M p η (repairedUpperEnv m x η i) - envSum Q M p η (repairedLowerEnv m x η i) ≤
        ∑ a : Fin Q → Bool,
          ((if h : i.1 < m then
              Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ)) (x ⟨i.1, h⟩)
            else 0) +
           (if h : 0 < i.1 then
              Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ))
                (x ⟨i.1 - 1, by omega⟩)
            else 0)) := by
    intro i
    rw [hbin_diff i]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    -- Any `w_j ∈ R_i^{upr} \ R_i^{lwr}` falls into at least one interior boundary strip.
    let S_diff := (Finset.range (M + 1)).filter
      (fun j ↦ qeepBinCenter η j ∈ repairedUpperEnv m x η i ∧
        qeepBinCenter η j ∉ repairedLowerEnv m x η i)
    let S_right := if h : i.1 < m then
      (Finset.range (M + 1)).filter
        (fun j ↦ qeepBinCenter η j ∈ Set.Icc (x ⟨i.1, h⟩ - η) (x ⟨i.1, h⟩ + η))
      else ∅
    let S_left := if h : 0 < i.1 then
      (Finset.range (M + 1)).filter
        (fun j ↦ qeepBinCenter η j ∈
          Set.Icc (x ⟨i.1 - 1, by omega⟩ - η) (x ⟨i.1 - 1, by omega⟩ + η))
      else ∅
    have hcover : S_diff ⊆ S_right ∪ S_left := by
      intro j hj
      obtain ⟨hj_r, hjU, hjL⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_union]
      by_cases hi0 : i.1 = 0
      · left
        have hilt : i.1 < m := by omega
        simp only [S_right, hilt, dite_true, Finset.mem_filter]
        refine ⟨hj_r, ?_⟩
        simp only [repairedUpperEnv, hi0, ite_true, Set.mem_Iic] at hjU
        simp only [repairedLowerEnv, hi0, ite_true, Set.mem_Iic, not_le] at hjL
        have hax : abscissa m x i.succ = x ⟨i.1, hilt⟩ := by
          have : i.succ = ⟨(⟨i.1, hilt⟩ : Fin m).1 + 1, by omega⟩ := Fin.ext (by simp)
          rw [this, abscissa_interior]
        rw [hax] at hjU hjL
        exact ⟨hjL.le, hjU⟩
      · by_cases him : i.1 = m
        · right
          have hipos : 0 < i.1 := by omega
          have hm_ne : m ≠ 0 := hm.ne'
          simp only [S_left, hipos, dite_true, Finset.mem_filter]
          refine ⟨hj_r, ?_⟩
          simp only [repairedUpperEnv, him, hm_ne, ite_false, ite_true, Set.mem_Ici] at hjU
          simp only [repairedLowerEnv, him, hm_ne, ite_false, ite_true, Set.mem_Ici, not_le] at hjL
          have hax : abscissa m x i.castSucc = x ⟨i.1 - 1, by omega⟩ := by
            have : i.castSucc = ⟨(⟨i.1 - 1, by omega⟩ : Fin m).1 + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [this, abscissa_interior]
          rw [hax] at hjU hjL
          exact ⟨hjU, hjL.le⟩
        · have hilt : i.1 < m := by omega
          have hipos : 0 < i.1 := by omega
          simp only [repairedUpperEnv, hi0, him, ite_false, Set.mem_Icc] at hjU
          simp only [repairedLowerEnv, hi0, him, ite_false, Set.mem_Icc, not_and_or, not_le] at hjL
          have hax_r : abscissa m x i.succ = x ⟨i.1, hilt⟩ := by
            have : i.succ = ⟨(⟨i.1, hilt⟩ : Fin m).1 + 1, by omega⟩ := Fin.ext (by simp)
            rw [this, abscissa_interior]
          have hax_l : abscissa m x i.castSucc = x ⟨i.1 - 1, by omega⟩ := by
            have : i.castSucc = ⟨(⟨i.1 - 1, by omega⟩ : Fin m).1 + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [this, abscissa_interior]
          rw [hax_l, hax_r] at hjU hjL
          rcases hjL with h1 | h2
          · right
            simp only [S_left, hipos, dite_true, Finset.mem_filter]
            exact ⟨hj_r, hjU.1, h1.le⟩
          · left
            simp only [S_right, hilt, dite_true, Finset.mem_filter]
            exact ⟨hj_r, h2.le, hjU.2⟩
    have hunion_le :
        ∑ j ∈ S_right ∪ S_left, f (hH.eigenvalues a - qeepBinCenter η j) ≤
          (∑ j ∈ S_right, f (hH.eigenvalues a - qeepBinCenter η j)) +
          (∑ j ∈ S_left, f (hH.eigenvalues a - qeepBinCenter η j)) := by
      have hinc := Finset.sum_union_inter (s₁ := S_right) (s₂ := S_left)
        (f := fun j ↦ f (hH.eigenvalues a - qeepBinCenter η j))
      have hnn : 0 ≤ ∑ j ∈ S_right ∩ S_left, f (hH.eigenvalues a - qeepBinCenter η j) :=
        Finset.sum_nonneg fun j _ ↦ (hf.range_mem _).1
      linarith
    have hsum_le :
        ∑ j ∈ S_diff, f (hH.eigenvalues a - qeepBinCenter η j) ≤
          (∑ j ∈ S_right, f (hH.eigenvalues a - qeepBinCenter η j)) +
          (∑ j ∈ S_left, f (hH.eigenvalues a - qeepBinCenter η j)) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun j _ _ ↦ (hf.range_mem _).1))
        hunion_le
    refine le_trans hsum_le (add_le_add ?_ ?_)
    · by_cases h : i.1 < m
      · simp only [S_right, h, dite_true]; exact hstrip_le a (x ⟨i.1, h⟩)
      · simp only [S_right, h, dite_false, Finset.sum_empty, le_rfl]
    · by_cases h : 0 < i.1
      · simp only [S_left, h, dite_true]; exact hstrip_le a (x ⟨i.1 - 1, by omega⟩)
      · simp only [S_left, h, dite_false, Finset.sum_empty, le_rfl]
  calc
    rQEEPGap Q m p η x
      ≤ ∑ i : Fin (m + 1), ∑ a : Fin Q → Bool,
          ((if h : i.1 < m then
              Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ)) (x ⟨i.1, h⟩)
            else 0) +
           (if h : 0 < i.1 then
              Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ))
                (x ⟨i.1 - 1, by omega⟩)
            else 0)) := Finset.sum_le_sum fun i _ ↦ hbin_le i
    _ = ∑ a : Fin Q → Bool,
          ((∑ i : Fin (m + 1),
              if h : i.1 < m then
                Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ)) (x ⟨i.1, h⟩)
              else 0) +
           (∑ i : Fin (m + 1),
              if h : 0 < i.1 then
                Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ))
                  (x ⟨i.1 - 1, by omega⟩)
              else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_add_distrib
    _ = ∑ a : Fin Q → Bool, ∑ k : Fin m,
          Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (2 : ℝ)) (x k) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hsum1 :
            ∑ i : Fin (m + 1),
              (if h : i.1 < m then
                Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ)) (x ⟨i.1, h⟩)
              else 0) =
              ∑ k : Fin m,
                Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ)) (x k) := by
          rw [Fin.sum_univ_castSucc]
          simp
        have hsum2 :
            ∑ i : Fin (m + 1),
              (if h : 0 < i.1 then
                Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ))
                  (x ⟨i.1 - 1, by omega⟩)
              else 0) =
              ∑ k : Fin m,
                Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (1 : ℝ)) (x k) := by
          rw [Fin.sum_univ_succ]
          simp
        rw [hsum1, hsum2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : x k ∈ ambigSet η (hH.eigenvalues a)
        · simp [Set.indicator_of_mem hk]; norm_num
        · simp [Set.indicator_of_notMem hk]
    _ = ∑ k : Fin m, ∑ a : Fin Q → Bool,
          Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (2 : ℝ)) (x k) :=
        Finset.sum_comm

/-- Lemma 4 (`lem:exp`, `main.tex:865-889`, repaired with endpoint-exact envelopes and
`M = ⌈1 / η⌉`): on the product uniform probability measure `μ = rQEEPProductMeasure m`,
the expected total envelope gap satisfies
`∫⁻ x, ENNReal.ofReal (rQEEPGap Q m p η x) ∂μ ≤ ENNReal.ofReal (2^Q * 6 * η * m^2)
 ≤ ENNReal.ofReal (2^Q * 6 * η * (m + 1)^2)`. -/
theorem lem_exp_repaired_lintegral {Q m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (hspec : ∀ a, |hH.eigenvalues a| ≤ 1 / 2)
    {η : ℝ} {f : ℝ → ℝ} (hf : QEEPIndicator η f) :
    let p : ℕ → ℝ := fun j ↦ qeepIdealProb H (maximallyMixed Q) hH f η j
    (∫⁻ x, ENNReal.ofReal (rQEEPGap Q m p η x) ∂(rQEEPProductMeasure m)) ≤
      ENNReal.ofReal ((2 ^ Q : ℝ) * 6 * η * (m : ℝ) ^ 2) := by
  intro p
  have hη : 0 < η := hf.eta_pos
  let : ∀ k : Fin m, IsProbabilityMeasure (segmentMeasure m k) :=
    fun k ↦ isProbabilityMeasure_segmentMeasure k
  have hambig_meas : ∀ a : Fin Q → Bool, MeasurableSet (ambigSet η (hH.eigenvalues a)) := by
    intro a
    -- `ambigSet` is a countable union over `j : ℕ` of closed intervals (or empty sets).
    have heq : ambigSet η (hH.eigenvalues a) =
        ⋃ j : ℕ, if hH.eigenvalues a - qeepBinCenter η j ∈ Set.Ioo (-η) η then
          Set.Icc (qeepBinCenter η j - η) (qeepBinCenter η j + η) else ∅ := by
      ext x
      simp only [ambigSet, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj1, hj2⟩
        refine ⟨j, ?_⟩
        simp only [hj2, ite_true]
        exact ⟨by linarith [hj1.2], by linarith [hj1.1]⟩
      · rintro ⟨j, hj⟩
        split_ifs at hj with hj2
        · exact ⟨j, ⟨by linarith [hj.2], by linarith [hj.1]⟩, hj2⟩
        · exact hj.elim
    rw [heq]
    refine MeasurableSet.iUnion fun j ↦ ?_
    split_ifs
    · exact measurableSet_Icc
    · exact MeasurableSet.empty
  calc
    ∫⁻ x, ENNReal.ofReal (rQEEPGap Q m p η x) ∂(rQEEPProductMeasure m)
      ≤ ∫⁻ x, ENNReal.ofReal (∑ k : Fin m, ∑ a : Fin Q → Bool,
          Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (2 : ℝ)) (x k))
          ∂(rQEEPProductMeasure m) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (rQEEPGap_le_sum_ambig hm hH hspec hf)
    _ = ∫⁻ x, ∑ k : Fin m, ∑ a : Fin Q → Bool,
          Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (2 : ℝ≥0∞)) (x k)
          ∂(rQEEPProductMeasure m) := by
        congr 1
        ext x
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun a _ ↦
          Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
          Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hx : x k ∈ ambigSet η (hH.eigenvalues a)
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
    _ = ∑ k : Fin m, ∑ a : Fin Q → Bool,
          ∫⁻ x, Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (2 : ℝ≥0∞)) (x k)
          ∂(rQEEPProductMeasure m) := by
        have hmeas_ka : ∀ (k : Fin m) (a : Fin Q → Bool),
            Measurable (fun x : Fin m → ℝ ↦
              Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (2 : ℝ≥0∞)) (x k)) :=
          fun k a ↦ (measurable_const.indicator (hambig_meas a)).comp (measurable_pi_apply k)
        exact (lintegral_finsetSum (Finset.univ : Finset (Fin m))
          (fun k _ ↦ Finset.measurable_sum _ fun a _ ↦ hmeas_ka k a)).trans
          (Finset.sum_congr rfl fun k _ ↦
            lintegral_finsetSum (Finset.univ : Finset (Fin Q → Bool))
              (fun a _ ↦ hmeas_ka k a))
    _ = ∑ k : Fin m, ∑ a : Fin Q → Bool,
          2 * segmentMeasure m k (ambigSet η (hH.eigenvalues a)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hmp := measurePreserving_eval (segmentMeasure m) k
        have hcomp :
            (∫⁻ x, Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (2 : ℝ≥0∞)) (x k)
              ∂rQEEPProductMeasure m) =
              ∫⁻ y, Set.indicator (ambigSet η (hH.eigenvalues a)) (fun _ ↦ (2 : ℝ≥0∞)) y
                ∂segmentMeasure m k :=
          hmp.lintegral_comp (measurable_const.indicator (hambig_meas a))
        rw [hcomp, lintegral_indicator (hambig_meas a), setLIntegral_const]
    _ ≤ ∑ k : Fin m, ∑ _a : Fin Q → Bool,
          (2 : ℝ≥0∞) * ENNReal.ofReal (3 * η * (m : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (segmentMeasure_ambigSet_le k hη _) zero_le
    _ = ENNReal.ofReal ((2 ^ Q : ℝ) * 6 * η * (m : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- Corollary matching the exact right-hand side of Lemma 4 (`lem:exp`, `main.tex:869`):
`∫⁻ x, ENNReal.ofReal (rQEEPGap Q m p η x) ∂μ ≤ ENNReal.ofReal (2^Q * 6 * η * (m + 1)^2)`. -/
theorem lem_exp_repaired {Q m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (hspec : ∀ a, |hH.eigenvalues a| ≤ 1 / 2)
    {η : ℝ} {f : ℝ → ℝ} (hf : QEEPIndicator η f) :
    let p : ℕ → ℝ := fun j ↦ qeepIdealProb H (maximallyMixed Q) hH f η j
    (∫⁻ x, ENNReal.ofReal (rQEEPGap Q m p η x) ∂(rQEEPProductMeasure m)) ≤
      ENNReal.ofReal ((2 ^ Q : ℝ) * 6 * η * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  intro p
  refine le_trans (lem_exp_repaired_lintegral hm hH hspec hf) (ENNReal.ofReal_le_ofReal ?_)
  have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hsq : (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
  have hc : 0 ≤ (2 ^ Q : ℝ) * 6 * η := by
    have := hf.eta_pos; positivity
  nlinarith

/-! ### Measurability of the rQEEP envelope gap -/

/-- Measurability of `rQEEPGap Q m q η` as a function of the random abscissas `x : Fin m → ℝ`. -/
theorem measurable_rQEEPGap (Q m : ℕ) (q : ℕ → ℝ) (η : ℝ) :
    Measurable (rQEEPGap Q m q η) := by
  classical
  have habs_meas : ∀ i : Fin (m + 2), Measurable (fun x : Fin m → ℝ ↦ abscissa m x i) := by
    intro i
    dsimp [abscissa]
    split_ifs
    · exact measurable_const
    · exact measurable_pi_apply _
    · exact measurable_const
  have henv_meas : ∀ (R : (Fin m → ℝ) → Set ℝ) (j : ℕ),
      MeasurableSet {x : Fin m → ℝ | qeepBinCenter η j ∈ R x} →
      Measurable (fun x : Fin m → ℝ ↦
        if qeepBinCenter η j ∈ R x then q j else 0) := fun R j hS ↦
    Measurable.ite hS measurable_const measurable_const
  have hL_meas : ∀ (i : Fin (m + 1)) (j : ℕ),
      MeasurableSet {x : Fin m → ℝ | qeepBinCenter η j ∈ repairedLowerEnv m x η i} := by
    intro i j
    dsimp [repairedLowerEnv]
    split_ifs
    · exact measurableSet_le measurable_const ((habs_meas _).sub measurable_const)
    · exact measurableSet_le ((habs_meas _).add measurable_const) measurable_const
    · exact (measurableSet_le ((habs_meas _).add measurable_const) measurable_const).inter
        (measurableSet_le measurable_const ((habs_meas _).sub measurable_const))
  have hU_meas : ∀ (i : Fin (m + 1)) (j : ℕ),
      MeasurableSet {x : Fin m → ℝ | qeepBinCenter η j ∈ repairedUpperEnv m x η i} := by
    intro i j
    dsimp [repairedUpperEnv]
    split_ifs
    · exact measurableSet_le measurable_const ((habs_meas _).add measurable_const)
    · exact measurableSet_le ((habs_meas _).sub measurable_const) measurable_const
    · exact (measurableSet_le ((habs_meas _).sub measurable_const) measurable_const).inter
        (measurableSet_le measurable_const ((habs_meas _).add measurable_const))
  have hsum_meas : ∀ (R : (Fin m → ℝ) → Set ℝ),
      (∀ j, MeasurableSet {x : Fin m → ℝ | qeepBinCenter η j ∈ R x}) →
      Measurable (fun x : Fin m → ℝ ↦ envSum Q (Nat.ceil (1 / η)) q η (R x)) := by
    intro R hR
    have heq : (fun x : Fin m → ℝ ↦ envSum Q (Nat.ceil (1 / η)) q η (R x)) =
        fun x ↦ (2 ^ Q : ℝ) * ∑ j ∈ Finset.range (Nat.ceil (1 / η) + 1),
          if qeepBinCenter η j ∈ R x then q j else 0 := by
      ext x; simp [envSum, Finset.sum_filter]
    rw [heq]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ henv_meas R j (hR j))
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (hsum_meas (fun x ↦ repairedUpperEnv m x η i) (hU_meas i)).sub
    (hsum_meas (fun x ↦ repairedLowerEnv m x η i) (hL_meas i))


end Papers.arxiv_2110_13584
