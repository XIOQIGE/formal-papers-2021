module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunping Wang, "Weighted mean topological
   dimension", arXiv:2109.11786 (v1), https://arxiv.org/abs/2109.11786, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124524. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11786.ShiftExample

/-!
# Scale-Comparison and Preliminary Dimension Counterexamples

This module establishes genuine-carrier counterexamples for the `2ε` scale-comparison inequality
and the unshifted preliminary cover-dimension convention in
`main.tex` (`arXiv:2109.11786v1`):

1. **Scale inequality at `2ε` (`main.tex` line 286)**: constructs a two-level compact metric shift
   tower on `ℤ → Fin 3` over `Unit` at `ε = 1 / 2` with $r^{\mathbf{a}}(X_1, 1/2) = 0$ and
   $\log 2 \le S^{\mathbf{a}}(X_1, 1)$, refuting
   $S^{\mathbf{a}}(X_1, 2\varepsilon) \le r^{\mathbf{a}}(X_1, \varepsilon)$
   (`not_weightedMeshRate_two_mul_le_weightedSpanRate`).
2. **Unshifted cover-dimension convention (`main.tex` lines 132, 140)**: exhibits on the compact
   metric space `Unit` that `coveringDim Unit = 0` whereas unshifted `Dynamics.coverDim` equals `1`
   (`not_coverDim_singleton_eq_coveringDim_punit`).

## Main declarations

- `Papers.arxiv_2109_11786.not_weightedMeshRate_two_mul_le_weightedSpanRate`.
- `Papers.arxiv_2109_11786.not_coverDim_singleton_eq_coveringDim_punit`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 129–143 and
284–287).

## Formalization Notes

- `main.tex` (`arXiv:2109.11786v1`, line 286):
  `not_weightedMeshRate_two_mul_le_weightedSpanRate`.
- `main.tex` (`arXiv:2109.11786v1`, lines 132, 140):
  `not_coverDim_singleton_eq_coveringDim_punit`.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Dynamics Filter Set ExpGrowth ENNReal
open scoped Topology NNReal ENNReal

private lemma summable_inv_two_pow_int_ce :
    Summable (fun m : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ m.natAbs) := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  refine (shiftWeightedDist_summable (fun _ : ℤ ↦ true) (fun _ : ℤ ↦ false)).congr fun m ↦ ?_
  have hd : dist (true : Bool) false = 1 := by
    change (if true = false then (0 : ℝ) else 1) = 1; simp
  rw [hd]

@[instance_reducible]
private def unitMetricSpace : MetricSpace Unit :=
  MetricSpace.ofDistTopology (fun _ _ ↦ 0) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ by norm_num)
    (fun s ↦ ⟨fun _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp_all⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun _ _ _ ↦ rfl)

section ErratumOne

private noncomputable def finThreeDist (a b : Fin 3) : ℝ :=
  if a = b then 0 else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else 1 / 2

private lemma finThreeDist_self (a : Fin 3) : finThreeDist a a = 0 := by
  fin_cases a <;> simp [finThreeDist]
private lemma finThreeDist_comm (a b : Fin 3) : finThreeDist a b = finThreeDist b a := by
  fin_cases a <;> fin_cases b <;> norm_num [finThreeDist]
private lemma finThreeDist_triangle (a b c : Fin 3) :
    finThreeDist a c ≤ finThreeDist a b + finThreeDist b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [finThreeDist]
private lemma eq_of_finThreeDist_eq_zero {a b : Fin 3} (h : finThreeDist a b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [finThreeDist] at h
private lemma finThreeDist_le_one (a b : Fin 3) : finThreeDist a b ≤ 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [finThreeDist]
private lemma finThreeDist_one_le_half (a : Fin 3) : finThreeDist a 1 ≤ 1 / 2 := by
  fin_cases a <;> norm_num [finThreeDist]
private lemma finThreeDist_nonneg (a b : Fin 3) : 0 ≤ finThreeDist a b := by
  fin_cases a <;> fin_cases b <;> norm_num [finThreeDist]
private lemma eq_of_finThreeDist_lt_half {a b : Fin 3} (h : finThreeDist a b < 1 / 2) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [finThreeDist] at h

@[instance_reducible]
private noncomputable def finThreeMetricSpace : MetricSpace (Fin 3) :=
  MetricSpace.ofDistTopology finThreeDist finThreeDist_self finThreeDist_comm
    finThreeDist_triangle
    (fun s ↦ ⟨fun _ a _ ↦ ⟨1 / 2, by norm_num, fun b hb ↦ by
        rwa [← eq_of_finThreeDist_lt_half hb]⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun _ _ ↦ eq_of_finThreeDist_eq_zero)

private noncomputable def finThreeShiftTail (x y : ℤ → Fin 3) : ℝ :=
  ∑' m : ℤ, if m = 0 then 0 else finThreeDist (x m) (y m) / (8 * (2 : ℝ) ^ m.natAbs)

private lemma finThreeShiftTail_summable (x y : ℤ → Fin 3) :
    Summable (fun m : ℤ ↦
      if m = 0 then (0 : ℝ) else finThreeDist (x m) (y m) / (8 * (2 : ℝ) ^ m.natAbs)) := by
  refine (summable_inv_two_pow_int_ce.mul_left (1 / 8 : ℝ)).of_nonneg_of_le (fun m ↦ by
    split_ifs <;>
      first | exact le_rfl | exact div_nonneg (finThreeDist_nonneg _ _) (by positivity))
    fun m ↦ by
    split_ifs
    · positivity
    · calc finThreeDist (x m) (y m) / (8 * (2 : ℝ) ^ m.natAbs)
          ≤ 1 / (8 * (2 : ℝ) ^ m.natAbs) :=
            div_le_div_of_nonneg_right (finThreeDist_le_one _ _) (by positivity)
        _ = (1 / 8 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ m.natAbs) := by ring

private noncomputable def finThreeShiftDist (x y : ℤ → Fin 3) : ℝ :=
  max (finThreeDist (x 0) (y 0)) (finThreeShiftTail x y)

private lemma finThreeShiftDist_self (x : ℤ → Fin 3) : finThreeShiftDist x x = 0 := by
  simp [finThreeShiftDist, finThreeShiftTail, finThreeDist_self]
private lemma finThreeShiftDist_comm (x y : ℤ → Fin 3) :
    finThreeShiftDist x y = finThreeShiftDist y x := by
  simp only [finThreeShiftDist, finThreeShiftTail, finThreeDist_comm]
private lemma finThreeShiftDist_triangle (x y z : ℤ → Fin 3) :
    finThreeShiftDist x z ≤ finThreeShiftDist x y + finThreeShiftDist y z := by
  refine max_le ((finThreeDist_triangle _ _ _).trans (add_le_add (le_max_left _ _)
    (le_max_left _ _))) ?_
  have hsum : finThreeShiftTail x z ≤ finThreeShiftTail x y + finThreeShiftTail y z := by
    rw [finThreeShiftTail, finThreeShiftTail, finThreeShiftTail,
      ← (finThreeShiftTail_summable x y).tsum_add (finThreeShiftTail_summable y z)]
    refine (finThreeShiftTail_summable x z).tsum_le_tsum (fun m ↦ ?_)
      ((finThreeShiftTail_summable x y).add (finThreeShiftTail_summable y z))
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, ← add_div]
      exact div_le_div_of_nonneg_right (finThreeDist_triangle _ _ _) (by positivity)
  exact hsum.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

private lemma eq_of_finThreeShiftDist_eq_zero {x y : ℤ → Fin 3}
    (h : finThreeShiftDist x y = 0) : x = y := by
  funext m
  by_cases hm : m = 0
  · subst hm
    exact eq_of_finThreeDist_eq_zero (le_antisymm ((le_max_left _ _).trans_eq h)
      (finThreeDist_nonneg _ _))
  · have hterm := (finThreeShiftTail_summable x y).le_tsum m fun k _ ↦ by
      split_ifs <;>
        first | exact le_rfl | exact div_nonneg (finThreeDist_nonneg _ _) (by positivity)
    have h0 : finThreeDist (x m) (y m) / (8 * (2 : ℝ) ^ m.natAbs) ≤ 0 := by
      have h1 : finThreeDist (x m) (y m) / (8 * (2 : ℝ) ^ m.natAbs) ≤ finThreeShiftTail x y := by
        simpa [finThreeShiftTail, hm] using hterm
      exact h1.trans ((le_max_right _ _).trans_eq h)
    have hpos : (0 : ℝ) < 8 * (2 : ℝ) ^ m.natAbs := by positivity
    have hmul := mul_le_mul_of_nonneg_right h0 hpos.le
    rw [div_mul_cancel₀ _ hpos.ne', zero_mul] at hmul
    exact eq_of_finThreeDist_eq_zero (le_antisymm hmul (finThreeDist_nonneg _ _))

private lemma isOpen_pi_iff_finThreeShiftDist (s : Set (ℤ → Fin 3)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, finThreeShiftDist x y < ε → y ∈ s := by
  let _ : MetricSpace (Fin 3) := finThreeMetricSpace
  refine ⟨fun hs x hx ↦ ?_, fun hs ↦ ?_⟩
  · rw [isOpen_pi_iff] at hs; obtain ⟨I, u, hu, hsub⟩ := hs x hx
    let N : ℕ := I.sup Int.natAbs; let δ : ℝ := 1 / (32 * (2 : ℝ) ^ N)
    refine ⟨δ, by positivity, fun y hy ↦ hsub fun m hm ↦ ?_⟩
    have hm_eq : y m = x m := by
      by_cases hm0 : m = 0
      · subst hm0
        have hδ_lt : δ < 1 / 2 := by
          dsimp [δ]; rw [div_lt_iff₀ (by positivity)]
          linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)]
        exact (eq_of_finThreeDist_lt_half (((le_max_left _ _).trans_lt hy).trans hδ_lt)).symm
      · have hle_N : m.natAbs ≤ N := Finset.le_sup hm
        have hterm : finThreeDist (x m) (y m) / (8 * (2 : ℝ) ^ m.natAbs) ≤
            finThreeShiftTail x y := by
          have h1 := (finThreeShiftTail_summable x y).le_tsum m fun k _ ↦ by
            split_ifs <;>
              first | exact le_rfl | exact div_nonneg (finThreeDist_nonneg _ _) (by positivity)
          simpa [finThreeShiftTail, hm0] using h1
        have hpow_le : (2 : ℝ) ^ m.natAbs ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hle_N
        have hmul : finThreeDist (x m) (y m) < δ * (8 * (2 : ℝ) ^ m.natAbs) :=
          (div_lt_iff₀ (by positivity)).mp (hterm.trans_lt ((le_max_right _ _).trans_lt hy))
        have hbound : δ * (8 * (2 : ℝ) ^ m.natAbs) ≤ 1 / 4 := by
          dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        exact (eq_of_finThreeDist_lt_half (by linarith)).symm
    rw [hm_eq]; exact (hu m hm).2
  · rw [isOpen_pi_iff]; intro x hx; obtain ⟨ε, hε, hball⟩ := hs x hx
    obtain ⟨N, hN⟩ := exists_two_div_two_pow_lt (show 0 < 8 * ε by positivity)
    let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine ⟨I, fun m ↦ {x m}, fun _ _ ↦ ⟨isOpen_discrete _, rfl⟩, fun y hy ↦ hball y ?_⟩
    have heq : ∀ m : ℤ, m.natAbs ≤ N → x m = y m := fun m hm ↦
      (hy m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).symm
    have h0 : finThreeDist (x 0) (y 0) = 0 := by rw [heq 0 (Nat.zero_le N), finThreeDist_self]
    have hshift : finThreeShiftTail x y ≤ (1 / 8 : ℝ) * shiftWeightedDist x y := by
      rw [finThreeShiftTail, shiftWeightedDist_def, ← tsum_mul_left]
      refine (finThreeShiftTail_summable x y).tsum_le_tsum (fun m ↦ ?_)
        ((shiftWeightedDist_summable x y).mul_left _)
      by_cases hm : m = 0
      · simp only [hm, ↓reduceIte]; positivity
      · simp only [hm, ↓reduceIte]
        have hdm : dist (x m) (y m) = finThreeDist (x m) (y m) := rfl
        rw [hdm]; ring_nf; exact le_rfl
    have hdiam : Metric.diam (Set.univ : Set (Fin 3)) ≤ 1 :=
      Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ finThreeDist_le_one a b
    have htail_sw : shiftWeightedDist x y ≤ 2 / (2 : ℝ) ^ N :=
      (shiftWeightedDist_le_of_eq_on_Icc (x := x) (y := y) heq).trans
        ((mul_le_mul_of_nonneg_right hdiam (by positivity)).trans_eq (one_mul _))
    exact max_lt (by simpa [h0] using hε)
      ((hshift.trans (mul_le_mul_of_nonneg_left htail_sw (by norm_num))).trans_lt (by linarith))

@[instance_reducible]
private noncomputable def finThreeShiftMetricSpace : MetricSpace (ℤ → Fin 3) :=
  MetricSpace.ofDistTopology finThreeShiftDist finThreeShiftDist_self finThreeShiftDist_comm
    finThreeShiftDist_triangle isOpen_pi_iff_finThreeShiftDist
    (fun _ _ ↦ eq_of_finThreeShiftDist_eq_zero)

private lemma finThreeShift_dist_one_le_half (x : ℤ → Fin 3) :
    finThreeShiftDist x (fun _ ↦ 1) ≤ 1 / 2 := by
  refine max_le (finThreeDist_one_le_half (x 0)) ?_
  have hsum_le : finThreeShiftTail x (fun _ ↦ 1) ≤
      (1 / 16 : ℝ) * ∑' m : ℤ, (1 : ℝ) / (2 : ℝ) ^ m.natAbs := by
    rw [finThreeShiftTail, ← tsum_mul_left]
    refine (finThreeShiftTail_summable x _).tsum_le_tsum (fun m ↦ ?_)
      (summable_inv_two_pow_int_ce.mul_left _)
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]; positivity
    · simp only [hm, ↓reduceIte]
      calc finThreeDist (x m) 1 / (8 * (2 : ℝ) ^ m.natAbs)
          ≤ (1 / 2 : ℝ) / (8 * (2 : ℝ) ^ m.natAbs) :=
            div_le_div_of_nonneg_right (finThreeDist_one_le_half (x m)) (by positivity)
        _ = (1 / 16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ m.natAbs) := by ring
  linarith [tsum_inv_two_pow_int_le_three]

/-- Disproof of the claimed scale inequality $S^{\mathbf{a}}(X_1, 2\varepsilon) \le
r^{\mathbf{a}}(X_1, \varepsilon)$: constructs a two-level compact metric shift tower on
$\mathbb{Z} \to \mathrm{Fin}\,3$ over $\mathrm{Unit}$ at $\varepsilon = 1 / 2$ with
$r^{\mathbf{a}}(X_1, 1/2) = 0$ and $\log 2 \le S^{\mathbf{a}}(X_1, 1)$. -/
theorem not_weightedMeshRate_two_mul_le_weightedSpanRate :
    ∃ (m : ℕ) (X : Fin (m + 1) → Type) (instTop : ∀ i, TopologicalSpace (X i))
      (d : ∀ i, MetricSpace (X i)) (T : ∀ i, X i → X i)
      (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) (ε : ℝ),
      1 ≤ m ∧ (∀ i, @CompactSpace (X i) (instTop i)) ∧
      (∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) ∧
      (∀ i, @Continuous _ _ (instTop i) (instTop i) (T i)) ∧
      (∀ i, @Continuous _ _ (instTop i.castSucc) (instTop i.succ) (π i)) ∧
      (∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ)) ∧
      0 < a 0 ∧ (∀ i : Fin m, 0 ≤ a i.succ) ∧ 0 < ε ∧
      ¬ (@weightedMeshRate m X (instTop 0) d T π a (2 * ε) ≤
        weightedSpanRate d T π a ε) := by
  classical
  let X : Fin 2 → Type
    | ⟨0, _⟩ => ℤ → Fin 3
    | ⟨1, _⟩ => Unit
  let instTop : ∀ i : Fin 2, TopologicalSpace (X i)
    | ⟨0, _⟩ => Pi.topologicalSpace
    | ⟨1, _⟩ => instTopologicalSpacePUnit
  let d : ∀ i : Fin 2, MetricSpace (X i)
    | ⟨0, _⟩ => finThreeShiftMetricSpace
    | ⟨1, _⟩ => unitMetricSpace
  let T : ∀ i : Fin 2, X i → X i
    | ⟨0, _⟩ => twoSidedShift (Fin 3)
    | ⟨1, _⟩ => id
  let π : ∀ i : Fin 1, X i.castSucc → X i.succ
    | ⟨0, _⟩ => fun _ ↦ ()
  let a : Fin 2 → ℝ := ![1, 1]
  have hcomp : ∀ i : Fin 2, @CompactSpace (X i) (instTop i) := fun i ↦ by
    rcases i with ⟨_ | _ | _, hi⟩
    · exact @Pi.compactSpace _ _ (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    · exact @Subsingleton.compactSpace Unit instTopologicalSpacePUnit _
    · omega
  have hd : ∀ i : Fin 2,
      instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := fun i ↦ by
    rcases i with ⟨_ | _ | _, hi⟩
    · rfl
    · exact @Subsingleton.elim (TopologicalSpace Unit) _ _ _
    · omega
  have hT : ∀ i : Fin 2, @Continuous _ _ (instTop i) (instTop i) (T i) := fun i ↦ by
    rcases i with ⟨_ | _ | _, hi⟩
    · exact (twoSidedShift (Fin 3)).continuous
    · exact continuous_id
    · omega
  have hπ : ∀ i : Fin 1, @Continuous _ _ (instTop i.castSucc) (instTop i.succ) (π i) := fun i ↦ by
    obtain rfl := Fin.eq_zero i; exact continuous_const
  have hsem : ∀ i : Fin 1, Function.Semiconj (π i) (T i.castSucc) (T i.succ) := fun i _ ↦ by
    obtain rfl := Fin.eq_zero i; rfl
  have hhor0 : ∀ n : ℕ, weightedHorizon a 0 n = n := fun n ↦ by
    rw [weightedHorizon_def, weightPrefixSum_zero]
    change Nat.ceil ((1 : ℝ) * (n : ℝ)) = n; rw [one_mul, Nat.ceil_natCast]
  let y₀ : X 0 := fun _ ↦ (1 : Fin 3)
  have hspan_le : ∀ n : ℕ, weightedSpanMincard d T π a n (1 / 2) Set.univ ≤ 1 := fun n ↦ by
    have hspan : IsWeightedSpanning d T π a n (1 / 2) Set.univ ({y₀} : Finset (X 0)) := by
      intro x _
      refine ⟨y₀, Finset.mem_coe.mpr (Finset.mem_singleton_self y₀), ?_⟩
      rw [weightedBowenDist_le_iff _ _ _ (by norm_num)]
      intro i j _
      rcases i with ⟨_ | _ | _, hi⟩
      · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, towerProj_zero_apply]
        change finThreeShiftDist ((twoSidedShift (Fin 3))^[j] x)
          ((twoSidedShift (Fin 3))^[j] y₀) ≤ 1 / 2
        have hy₀ : (twoSidedShift (Fin 3))^[j] y₀ = y₀ := by
          funext m; rw [twoSidedShift_iterate_apply]
        rw [hy₀]; exact finThreeShift_dist_one_le_half _
      · change @dist Unit unitMetricSpace.toPseudoMetricSpace.toDist () () ≤ 1 / 2
        rw [dist_self]; norm_num
      · omega
    simpa using weightedSpanMincard_le_card hspan
  have hspan_rate : weightedSpanRate d T π a (1 / 2) = 0 := by
    rw [weightedSpanRate_def]
    refine nonpos_iff_eq_zero.mp ?_
    have h0 : expGrowthSup (fun n ↦ (weightedSpanMincard d T π a n (1 / 2) Set.univ : ℝ≥0∞)) ≤
        expGrowthSup (fun _ : ℕ ↦ (1 : ℝ≥0∞)) :=
      expGrowthSup_monotone fun n ↦ by simpa using ENat.toENNReal_mono (hspan_le n)
    rw [expGrowthSup_const (by simp) (by simp)] at h0
    simpa using EReal.toENNReal_le_toENNReal h0
  have hmesh_ge : ∀ n : ℕ, 1 ≤ n →
      ((2 ^ n : ℕ) : ℕ∞) ≤ @weightedMeshMincard 1 X (instTop 0) d T π a n (2 * (1 / 2)) :=
    fun n _ ↦ by
    let _ : TopologicalSpace (X 0) := instTop 0
    rw [weightedMeshMincard_def]
    refine le_iInf₂ fun α _ ↦ le_iInf₂ fun hα_cov hmesh ↦ ?_
    let embed : (Fin n → Bool) → X 0 := fun w m ↦
      if hm : 0 ≤ m ∧ m < (n : ℤ) then (if w ⟨m.toNat, by omega⟩ then 0 else 2) else 1
    have hcov_w : ∀ w : Fin n → Bool, ∃ U, U ∈ α ∧ embed w ∈ U := fun w ↦ by
      rcases Set.mem_iUnion₂.mp (hα_cov ▸ Set.mem_univ (embed w)) with ⟨U, hU, hwU⟩
      exact ⟨U, hU, hwU⟩
    choose U hU_mem hU_in using hcov_w
    have hU_inj : Function.Injective U := fun w₁ w₂ heq ↦ by
      by_contra hne; obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hj_hor : j.1 < weightedHorizon a 0 n := by rw [hhor0]; exact j.2
      have hbowen_lt : weightedBowenDist d T π a n (embed w₁) (embed w₂) < 2 * (1 / 2) := by
        let pm : PseudoMetricSpace (X 0) := weightedBowenPseudoMetricSpace d T π a n
        have hediam : @Metric.ediam (X 0) pm.toPseudoEMetricSpace.toEDist (U w₁) <
            ENNReal.ofReal (2 * (1 / 2)) := by
          rw [weightedCoverMesh_def] at hmesh
          exact lt_of_le_of_lt (Finset.le_sup (hU_mem w₁)) hmesh
        have hedist : @edist (X 0) pm.toPseudoEMetricSpace.toEDist (embed w₁) (embed w₂) <
            ENNReal.ofReal (2 * (1 / 2)) :=
          lt_of_le_of_lt (@Metric.edist_le_ediam_of_mem (X 0) (U w₁) (embed w₁) (embed w₂)
            pm.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace
            pm.toPseudoEMetricSpace.toWeakPseudoEMetricSpace (hU_in w₁) (heq ▸ hU_in w₂)) hediam
        rw [@edist_dist (X 0) pm, weightedBowenPseudoMetricSpace_dist] at hedist
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hedist
      have hle := dist_iterate_towerProj_le_weightedBowenDist d T π hj_hor (embed w₁) (embed w₂)
      rw [towerProj_zero_apply] at hle
      have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
      have hj_fin : (⟨(j.1 : ℤ).toNat, by omega⟩ : Fin n) = j := Fin.ext (Int.toNat_natCast j.1)
      have hcoord : finThreeDist (((twoSidedShift (Fin 3))^[j.1] (embed w₁)) 0)
          (((twoSidedShift (Fin 3))^[j.1] (embed w₂)) 0) ≤
          finThreeShiftDist ((twoSidedShift (Fin 3))^[j.1] (embed w₁))
            ((twoSidedShift (Fin 3))^[j.1] (embed w₂)) := le_max_left _ _
      rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, zero_add] at hcoord
      have hd1 : finThreeDist (embed w₁ (j.1 : ℤ)) (embed w₂ (j.1 : ℤ)) = 1 := by
        simp only [embed, dite_eq_left hcond, hj_fin]
        cases hw1 : w₁ j <;> cases hw2 : w₂ j <;>
          first | exact absurd (hw1.trans hw2.symm) hj | norm_num [finThreeDist]
      change finThreeShiftDist ((twoSidedShift (Fin 3))^[j.1] (embed w₁))
        ((twoSidedShift (Fin 3))^[j.1] (embed w₂)) ≤ _ at hle
      linarith
    have hcard : 2 ^ n ≤ α.card := by
      calc 2 ^ n = Fintype.card (Fin n → Bool) := by simp
        _ ≤ Fintype.card α := Fintype.card_le_of_injective (fun w ↦ ⟨U w, hU_mem w⟩)
            fun _ _ h ↦ hU_inj (congrArg (fun p : α ↦ (p : Set (X 0))) h)
        _ = α.card := Fintype.card_coe α
    exact_mod_cast hcard
  have hmesh_rate : ENNReal.ofReal (Real.log 2) ≤
      @weightedMeshRate 1 X (instTop 0) d T π a (2 * (1 / 2)) := by
    let _ : TopologicalSpace (X 0) := instTop 0
    rw [weightedMeshRate_def]; exact ofReal_log_le_expGrowthSup_of_pow_bound (by norm_num) hmesh_ge
  refine ⟨1, X, instTop, d, T, π, a, 1 / 2, le_rfl, hcomp, hd, hT, hπ, hsem,
    by norm_num [a], fun i ↦ by obtain rfl := Fin.eq_zero i; norm_num [a],
    by norm_num, fun hle ↦ ?_⟩
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2) :=
    ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  exact hpos.not_ge (hmesh_rate.trans (hle.trans_eq hspan_rate))

end ErratumOne

section ErratumTwo

/-- Disproof of the unshifted cover-dimension convention on a singleton space: `coveringDim Unit =
0`, whereas `Dynamics.coverDim ({Set.univ} : Finset (Set Unit)) = 1 ≠ 0` (the extra `+ 1` from
omitting `- 1` in the order of a cover). -/
theorem not_coverDim_singleton_eq_coveringDim_punit :
    coveringDim Unit = (0 : WithBot ℕ∞) ∧
      Dynamics.coverDim ({Set.univ} : Finset (Set Unit)) = 1 ∧
      (Dynamics.coverDim ({Set.univ} : Finset (Set Unit)) : WithBot ℕ∞) ≠
        coveringDim Unit := by
  have hdim0 : coveringDim Unit = (0 : WithBot ℕ∞) := coveringDim_eq_zero_of_discreteTopology Unit
  have hcdim1 : Dynamics.coverDim ({Set.univ} : Finset (Set Unit)) = 1 := by
    have hle : Dynamics.coverDim ({Set.univ} : Finset (Set Unit)) ≤ 1 := by
      refine (coverDim_le_coverOrder (fun U hU ↦ (Finset.mem_singleton.mp hU) ▸ isOpen_univ)
        (by simp)).trans (coverOrder_le_of_forall _ fun x ↦ ?_)
      have hsub : {U : Set Unit | U ∈ ({Set.univ} : Finset (Set Unit)) ∧ x ∈ U} ⊆
          ({Set.univ} : Finset (Set Unit)) := by rintro W ⟨hW, _⟩; exact hW
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (by simp)
    have hge : 1 ≤ Dynamics.coverDim ({Set.univ} : Finset (Set Unit)) := by
      obtain ⟨𝒱, _, h𝒱c, _, h𝒱ord⟩ := exists_refinement_coverOrder_eq_coverDim
        (𝒰 := ({Set.univ} : Finset (Set Unit)))
        (fun U hU ↦ (Finset.mem_singleton.mp hU) ▸ isOpen_univ) (by simp)
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (h𝒱c ▸ Set.mem_univ ())
      have h1 : 1 ≤ {W : Set Unit | W ∈ 𝒱 ∧ () ∈ W}.ncard :=
        (Set.ncard_pos (𝒱.finite_toSet.subset (by rintro W ⟨hW, _⟩; exact hW))).mpr ⟨V, hV, hxV⟩
      exact h1.trans ((coverOrder_le_iff.mp le_rfl ()).trans_eq h𝒱ord)
    exact le_antisymm hle hge
  refine ⟨hdim0, hcdim1, ?_⟩
  rw [hdim0, hcdim1]; simp

end ErratumTwo

end Papers.arxiv_2109_11786
