module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huili Han, Hua Liu, Yufeng Wang, "The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial", arXiv:2103.03601 (2021-03-05), https://arxiv.org/abs/2103.03601.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, repaired where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.PeriodicCauchy.Basic
public import PaperLib.Analysis.Complex.PeriodicCauchy.RHP
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2103_03601.Defs
public import Papers.arxiv_2103_03601.PeriodicCauchyOp
public import Papers.arxiv_2103_03601.ScalarRHP

import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Model Periodic Riemann--Hilbert Problem, Painlevé Extensions, and Limit Matrix

Formalization of the model `2π`-periodic `2 × 2` matrix Riemann--Hilbert problem `(3.35)`,
Neumann-series strip bounds, Painlevé analytic extensions across `{|Im z| = r}`, cusp limit
extraction, and repaired Lemma 4.1 (`(4.1)`, `k = (1/2)(A - I)`) from Sections 3--4
(`lines 944-1049`) of *The Strong Asymptotic Analysis of the first kind Orthogonal Trigonometric
Polynomial* (`main.tex`, `arXiv:2103.03601`).

## Main declarations

* `omegaStrip`, `annularStrip`, `stripSupNorm`, `IsModelPeriodicRHP`, strip supremum norm, and
  Neumann inverse bounds (`norm_one_add_inv_le_of_norm_lt_one`,
  `norm_inv_one_add_le_of_norm_lt_one`).
* `exists_analytic_extensions_of_isModelPeriodicRHP`, `exists_cusp_limit_of_isModelPeriodicRHP`,
  `modelRHPLimitK`, `modelRHPLimitK_eq`.

## Source correspondence & formalization notes

* Eq. `(3.35)` (`lines 944-957`) and Lemma 4.1 (`lines 986-1049`): `IsModelPeriodicRHP`,
  `modelRHPLimitK`, `modelRHPLimitK_eq`. Erratum: Lemma 4.1 prints `k = -(1/2) I` instead of
  `(1/2)(A - I)` (formal refutation and Theorem 4.2 are in `AptekarevEstimate.lean`).
-/

public section

namespace Papers.arxiv_2103_03601

open Filter Finset MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Topology

/-! ### 1. Strip Domains, Operator Sup Norms, and Model RHP Definition -/

/-- Union of the upper and lower periodic horizontal neighborhood strips around `±i r`. -/
@[expose] def omegaStrip (r ε : ℝ) : Set ℂ :=
  rectStrip (r - ε) (r + ε) ∪ rectStrip (-r - ε) (-r + ε)

/-- Definitional formula for `omegaStrip`. -/
theorem omegaStrip_def (r ε : ℝ) :
    omegaStrip r ε = rectStrip (r - ε) (r + ε) ∪ rectStrip (-r - ε) (-r + ε) := rfl

/-- Membership characterization for `omegaStrip`. -/
@[simp, grind =] theorem mem_omegaStrip {r ε : ℝ} {z : ℂ} :
    z ∈ omegaStrip r ε ↔
      z ∈ rectStrip (r - ε) (r + ε) ∨ z ∈ rectStrip (-r - ε) (-r + ε) := Iff.rfl

/-- Periodic annular strip `{z : ℂ | r - ε < |z.im| ∧ |z.im| < r + ε}`. -/
@[expose] def annularStrip (r ε : ℝ) : Set ℂ := {z : ℂ | r - ε < |z.im| ∧ |z.im| < r + ε}

/-- Definitional formula for `annularStrip`. -/
theorem annularStrip_def (r ε : ℝ) :
    annularStrip r ε = {z : ℂ | r - ε < |z.im| ∧ |z.im| < r + ε} := rfl

/-- Membership characterization for `annularStrip`. -/
@[simp, grind =] theorem mem_annularStrip {r ε : ℝ} {z : ℂ} :
    z ∈ annularStrip r ε ↔ r - ε < |z.im| ∧ |z.im| < r + ε := Iff.rfl

/-- Supremum of the `L^∞` operator norm `‖f z‖` over a set `S ⊆ ℂ`. -/
@[expose] noncomputable def stripSupNorm (S : Set ℂ) (f : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' S)

/-- Definitional formula for `stripSupNorm`. -/
theorem stripSupNorm_def (S : Set ℂ) (f : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    stripSupNorm S f = sSup ((fun z ↦ ‖f z‖) '' S) := rfl

/-- Nonnegativity of `stripSupNorm`. -/
theorem stripSupNorm_nonneg (S : Set ℂ) (f : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ stripSupNorm S f := Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

/-- The `2π`-periodic `2 × 2` matrix model Riemann--Hilbert problem on `{z | |z.im| = r}` with
upper leading coefficient matrix `MInv` and jump matrix `G`. -/
@[expose] def IsModelPeriodicRHP (r : ℝ) (MInv : Matrix (Fin 2) (Fin 2) ℂ)
    (G R : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Function.Periodic R (2 * Real.pi) ∧
    (∀ i j, DifferentiableOn ℂ (fun z ↦ R z i j) {z : ℂ | |z.im| ≠ r}) ∧
    (∃ RIU ROU RIL ROL : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      Continuous RIU ∧ Continuous ROU ∧ Continuous RIL ∧ Continuous ROL ∧
      (∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | z.im < r}] ((x : ℂ) + r * Complex.I)) (𝓝 (RIU x))) ∧
      (∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | r < z.im}] ((x : ℂ) + r * Complex.I)) (𝓝 (ROU x))) ∧
      (∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | -r < z.im}] ((x : ℂ) - r * Complex.I)) (𝓝 (RIL x))) ∧
      (∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) - r * Complex.I)) (𝓝 (ROL x))) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), RIU x = ROU x * G ((x : ℂ) + r * Complex.I)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), RIL x = ROL x * G ((x : ℂ) - r * Complex.I))) ∧
    Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * z) • R z - MInv)
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) ∧
    Tendsto R (Filter.comap Complex.im Filter.atBot) (𝓝 1)

/-- Definitional formula for `IsModelPeriodicRHP`. -/
theorem isModelPeriodicRHP_def (r : ℝ) (MInv : Matrix (Fin 2) (Fin 2) ℂ)
    (G R : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsModelPeriodicRHP r MInv G R =
      (Function.Periodic R (2 * Real.pi) ∧
        (∀ i j, DifferentiableOn ℂ (fun z ↦ R z i j) {z : ℂ | |z.im| ≠ r}) ∧
        (∃ RIU ROU RIL ROL : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          Continuous RIU ∧ Continuous ROU ∧ Continuous RIL ∧ Continuous ROL ∧
          (∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | z.im < r}] ((x : ℂ) + r * Complex.I)) (𝓝 (RIU x))) ∧
          (∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | r < z.im}] ((x : ℂ) + r * Complex.I)) (𝓝 (ROU x))) ∧
          (∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | -r < z.im}] ((x : ℂ) - r * Complex.I)) (𝓝 (RIL x))) ∧
          (∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) - r * Complex.I)) (𝓝 (ROL x))) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), RIU x = ROU x * G ((x : ℂ) + r * Complex.I)) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), RIL x = ROL x * G ((x : ℂ) - r * Complex.I))) ∧
        Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * z) • R z - MInv)
          (Filter.comap Complex.im Filter.atTop) (𝓝 0) ∧
        Tendsto R (Filter.comap Complex.im Filter.atBot) (𝓝 1)) := rfl

private lemma matrix_norm_eq_max (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ = max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := by
  rw [Matrix.linfty_opNorm_def]; refine le_antisymm ?_ (max_le ?_ ?_)
  · let m : NNReal := ⟨max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖), by positivity⟩
    change ((Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊ : NNReal) : ℝ) ≤ m
    rw [NNReal.coe_le_coe]; refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]; dsimp [m]; simp only [Fin.sum_univ_two, NNReal.coe_add, coe_nnNorm]
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  · simpa [Fin.sum_univ_two] using NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊) (Finset.mem_univ (0 : Fin 2)))
  · simpa [Fin.sum_univ_two] using NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊) (Finset.mem_univ (1 : Fin 2)))

private lemma matrix_tendsto_iff {α : Type*} {l : Filter α}
    {f : α → Matrix (Fin 2) (Fin 2) ℂ} {L : Matrix (Fin 2) (Fin 2) ℂ} :
    Tendsto f l (𝓝 L) ↔ ∀ i j, Tendsto (fun a ↦ f a i j) l (𝓝 (L i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma matrix_tendsto_iff_norm_sub {α : Type*} {l : Filter α}
    {f : α → Matrix (Fin 2) (Fin 2) ℂ} {L : Matrix (Fin 2) (Fin 2) ℂ} :
    Tendsto f l (𝓝 L) ↔ Tendsto (fun a ↦ ‖f a - L‖) l (𝓝 0) := by
  rw [matrix_tendsto_iff]; refine ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · have hij (i j : Fin 2) := tendsto_iff_norm_sub_tendsto_zero.mp (h i j)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
      (by simpa using ((hij 0 0).add (hij 0 1)).add ((hij 1 0).add (hij 1 1)))
    simp only [matrix_norm_eq_max, Matrix.sub_apply]; exact max_le
      (by linarith [norm_nonneg (f a 1 0 - L 1 0), norm_nonneg (f a 1 1 - L 1 1)])
      (by linarith [norm_nonneg (f a 0 0 - L 0 0), norm_nonneg (f a 0 1 - L 0 1)])
  · rw [tendsto_iff_norm_sub_tendsto_zero]; exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun a ↦ by simpa using Matrix.norm_apply_le_linfty_opNorm (f a - L) i j) h

private lemma matrix_differentiableOn_iff {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℂ} :
    DifferentiableOn ℂ f s ↔ ∀ i j, DifferentiableOn ℂ (fun z ↦ f z i j) s := by
  refine ⟨fun h i j z hz ↦ (LinearMap.mkContinuous
      { toFun := fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A i j
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun A ↦ (Matrix.norm_apply_le_linfty_opNorm A i j).trans_eq
        (one_mul _).symm).differentiableAt.comp_differentiableWithinAt z (h z hz), fun h ↦ ?_⟩
  rw [show f = fun z ↦
      (f z 0 0 • Matrix.single 0 0 (1 : ℂ) + f z 0 1 • Matrix.single 0 1 (1 : ℂ)) +
      (f z 1 0 • Matrix.single 1 0 (1 : ℂ) + f z 1 1 • Matrix.single 1 1 (1 : ℂ)) by
    ext z i j; fin_cases i <;> fin_cases j <;> simp]
  exact (((h 0 0).smul_const _).add ((h 0 1).smul_const _)).add
    (((h 1 0).smul_const _).add ((h 1 1).smul_const _))

private lemma continuousOn_norm_matrix {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℂ}
    (hf : ContinuousOn f s) : ContinuousOn (fun z ↦ ‖f z‖) s := by
  have hc := (continuousOn_pi.trans (forall_congr' fun _ ↦ continuousOn_pi)).mp hf
  simp_rw [matrix_norm_eq_max]
  exact ((hc 0 0).norm.add (hc 0 1).norm).sup ((hc 1 0).norm.add (hc 1 1).norm)

private lemma intervalIntegrable_horiz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {s : Set ℂ} {y : ℝ} (hF : DifferentiableOn ℂ F s)
    (hs : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ∈ s) :
    IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
  (hF.continuousOn.comp (by fun_prop) fun x _ ↦ hs x).intervalIntegrable

private lemma exists_periodic_shift_Ico {E : Type*} {f : ℂ → E}
    (hper : Function.Periodic f (2 * Real.pi)) (z : ℂ) :
    ∃ w : ℂ, w.re ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ w.im = z.im ∧ f w = f z := by
  let k : ℤ := ⌊z.re / (2 * Real.pi)⌋
  have hlo := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (z.re / (2 * Real.pi)))
  have hhi := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (z.re / (2 * Real.pi)))
  refine ⟨z - (k : ℂ) * (2 * (Real.pi : ℂ)), ⟨?_, ?_⟩, by simp, ?_⟩
  · simp [Complex.sub_re, Complex.mul_re]; linarith
  · simp [Complex.sub_re, Complex.mul_re]; linarith
  · rw [show z - (k : ℂ) * (2 * (Real.pi : ℂ)) =
      z + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by push_cast; ring]
    simpa [zsmul_eq_mul] using hper.int_mul (-k) z

private lemma omegaStrip_subset_annularStrip {r ε : ℝ} (hr : 0 ≤ r) :
    omegaStrip r ε ⊆ annularStrip r ε := by
  rintro z (hz | hz) <;> rw [mem_rectStrip] at hz <;> rw [mem_annularStrip]
  · rcases le_total 0 z.im with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h]] <;>
      constructor <;> linarith [hz.2.1, hz.2.2]
  · rcases lt_or_ge z.im 0 with h | h <;> [rw [abs_of_neg h]; rw [abs_of_nonneg h]] <;>
      constructor <;> linarith [hz.2.1, hz.2.2]

private lemma mem_omegaStrip_of_re_im {r ε : ℝ} {w : ℂ} (hre : w.re ∈ Set.Ioo 0 (2 * Real.pi))
    (him : r - ε < |w.im| ∧ |w.im| < r + ε) : w ∈ omegaStrip r ε := by
  rcases le_total 0 w.im with hw0 | hw0
  · rw [abs_of_nonneg hw0] at him; exact Or.inl (mem_rectStrip.mpr ⟨hre, him⟩)
  · rw [abs_of_nonpos hw0] at him
    exact Or.inr (mem_rectStrip.mpr ⟨hre, ⟨by linarith [him.2], by linarith [him.1]⟩⟩)

/-- Boundedness of `‖f z‖` on `omegaStrip r ε` for `2π`-periodic functions continuous on the
closed strip `{z | r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε}` (`0 ≤ r`). -/
theorem bddAbove_omegaStrip_of_continuousOn_closure {r ε : ℝ} (hr : 0 ≤ r)
    {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : ContinuousOn f {z : ℂ | r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε}) :
    BddAbove ((fun z ↦ ‖f z‖) '' omegaStrip r ε) := by
  let K : Set ℂ :=
    Set.Icc (0 : ℝ) (2 * Real.pi) ×ℂ (Set.Icc (r - ε) (r + ε) ∪ Set.Icc (-r - ε) (-r + ε))
  have hK_sub : K ⊆ {z : ℂ | r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε} := by
    rintro z hz; change r - ε ≤ |z.im| ∧ |z.im| ≤ r + ε
    rcases Complex.mem_reProdIm.mp hz with ⟨_, hy | hy⟩ <;> rcases le_total 0 z.im with h | h <;>
      [rw [abs_of_nonneg h]; rw [abs_of_nonpos h]; rw [abs_of_nonneg h]; rw [abs_of_nonpos h]] <;>
      constructor <;> linarith [hy.1, hy.2]
  obtain ⟨C, hC⟩ := ((isCompact_Icc.reProdIm
    (isCompact_Icc.union isCompact_Icc)).image_of_continuousOn
      (continuousOn_norm_matrix (hcont.mono hK_sub))).bddAbove
  refine ⟨C, ?_⟩; rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hwre, hwim, hfw⟩ := exists_periodic_shift_Ico hper z
  dsimp only; rw [← hfw]
  refine hC ⟨w, Complex.mem_reProdIm.mpr ⟨Set.Ico_subset_Icc_self hwre, ?_⟩, rfl⟩
  rcases hz with hz | hz <;> [exact Or.inl (hwim ▸ Set.Ioo_subset_Icc_self (mem_rectStrip.mp hz).2);
    exact Or.inr (hwim ▸ Set.Ioo_subset_Icc_self (mem_rectStrip.mp hz).2)]

/-- For `2π`-periodic `f` continuous on `annularStrip r ε` with `‖f‖` bounded above on
`omegaStrip r ε`, `‖f z‖ ≤ stripSupNorm (omegaStrip r ε) f` throughout `annularStrip r ε`. -/
theorem norm_le_stripSupNorm_omegaStrip_of_continuousOn {r ε : ℝ}
    {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : ContinuousOn f (annularStrip r ε))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' omegaStrip r ε))
    {z : ℂ} (hz : z ∈ annularStrip r ε) : ‖f z‖ ≤ stripSupNorm (omegaStrip r ε) f := by
  obtain ⟨w, hwre, hwim, hfw⟩ := exists_periodic_shift_Ico hper z
  have hw_mem : w ∈ annularStrip r ε := by rw [mem_annularStrip, hwim]; exact mem_annularStrip.mp hz
  have hlim : Tendsto (fun t : ℝ ↦ ‖f (w + (t : ℂ))‖) (𝓝[>] 0) (𝓝 ‖f w‖) :=
    ((continuousOn_norm_matrix hcont) w hw_mem).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨((by fun_prop : ContinuousAt (fun t : ℝ ↦ w + (t : ℂ)) 0).tendsto.mono_left
          nhdsWithin_le_nhds).trans (by simp),
       Eventually.mono self_mem_nhdsWithin fun t _ ↦ by
         simp [mem_annularStrip, hwim, mem_annularStrip.mp hz]⟩
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖f (w + (t : ℂ))‖ ≤ stripSupNorm (omegaStrip r ε) f := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hwre.2))] with t ht1 ht2
    refine le_csSup hbdd ⟨w + (t : ℂ), mem_omegaStrip_of_re_im ?_ ?_, rfl⟩
    · simp only [Set.mem_Ioo, Complex.add_re, Complex.ofReal_re]
      exact ⟨by linarith [hwre.1, Set.mem_Ioi.mp ht1], by linarith [Set.mem_Iio.mp ht2]⟩
    · simpa [hwim] using mem_annularStrip.mp hz
  rw [← hfw]; exact le_of_tendsto hlim hbound

/-- Boundedness of `‖f‖` on `annularStrip r ε` from continuity on `annularStrip r ε` and
boundedness on `omegaStrip r ε`. -/
theorem bddAbove_annularStrip_of_continuousOn {r ε : ℝ}
    {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : ContinuousOn f (annularStrip r ε))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' omegaStrip r ε)) :
    BddAbove ((fun z ↦ ‖f z‖) '' annularStrip r ε) :=
  ⟨stripSupNorm (omegaStrip r ε) f, fun _ ⟨_, hz, hfz⟩ ↦
    hfz ▸ norm_le_stripSupNorm_omegaStrip_of_continuousOn hper hcont hbdd hz⟩

/-- Equality of `stripSupNorm` over `omegaStrip r ε` and `annularStrip r ε` for `2π`-periodic
functions continuous on `annularStrip r ε` (`0 ≤ r`). -/
theorem stripSupNorm_omegaStrip_eq_annularStrip {r ε : ℝ} (hr : 0 ≤ r)
    {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hcont : ContinuousOn f (annularStrip r ε))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' omegaStrip r ε)) :
    stripSupNorm (omegaStrip r ε) f = stripSupNorm (annularStrip r ε) f := by
  by_cases hne : (omegaStrip r ε).Nonempty
  · have hbdd_ann := bddAbove_annularStrip_of_continuousOn hper hcont hbdd
    apply le_antisymm (csSup_le_csSup hbdd_ann (hne.image _)
      (Set.image_mono (omegaStrip_subset_annularStrip hr)))
    by_cases hne_ann : (annularStrip r ε).Nonempty
    · exact csSup_le (hne_ann.image _) fun _ ⟨_, hz, hfz⟩ ↦
        hfz ▸ norm_le_stripSupNorm_omegaStrip_of_continuousOn hper hcont hbdd hz
    · rw [Set.not_nonempty_iff_eq_empty] at hne_ann
      exact absurd (hne.mono (omegaStrip_subset_annularStrip hr)) (by simp [hne_ann])
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hne_ann : annularStrip r ε = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ by
      let p : ℂ := (Real.pi : ℂ) + (z.im : ℂ) * Complex.I
      have hre : p.re ∈ Set.Ioo 0 (2 * Real.pi) := by
        simp only [p, Set.mem_Ioo, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
      have hm := mem_omegaStrip_of_re_im hre (by simpa [p] using mem_annularStrip.mp hz)
      rw [hne] at hm; exact hm
    simp [stripSupNorm_def, hne, hne_ann]

/-- Neumann-series invertibility: if `‖Δ‖ < 1` in the `L^∞` operator norm on `2 × 2` complex
matrices, then `1 + Δ` is a unit with inverse norm bounded by `(1 - ‖Δ‖)⁻¹`. -/
theorem norm_one_add_inv_le_of_norm_lt_one {Δ : Matrix (Fin 2) (Fin 2) ℂ} (h : ‖Δ‖ < 1) :
    let _ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.completeSpace ℂ _
    IsUnit (1 + Δ) ∧
      ‖(↑(Units.oneSub (-Δ) (by simpa using h))⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
        (1 - ‖Δ‖)⁻¹ := by
  let _ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.completeSpace ℂ _
  let u := Units.oneSub (-Δ) (by simpa using h)
  have hu_val : (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 + Δ := by
    simp [u, Units.val_oneSub, sub_neg_eq_add]
  refine ⟨⟨u, hu_val⟩, ?_⟩
  have hinv_eq : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = 1 - Δ * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
        = (u : Matrix (Fin 2) (Fin 2) ℂ) * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) -
            Δ * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hu_val]; noncomm_ring
      _ = 1 - Δ * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by rw [Units.mul_inv]
  have hle : ‖(↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 + ‖Δ‖ * ‖(↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    (congrArg norm hinv_eq).trans_le <| (norm_sub_le _ _).trans <| by
      simpa using add_le_add_left (norm_mul_le Δ (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) 1
  rw [← one_div (1 - ‖Δ‖), le_div_iff₀ (sub_pos.mpr h)]
  change ‖(↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)‖ * (1 - ‖Δ‖) ≤ 1; nlinarith

/-- Matrix inverse norm bound `‖(1 + Δ)⁻¹‖ ≤ (1 - ‖Δ‖)⁻¹` under `‖Δ‖ < 1`. -/
theorem norm_inv_one_add_le_of_norm_lt_one {Δ : Matrix (Fin 2) (Fin 2) ℂ} (h : ‖Δ‖ < 1) :
    ‖(1 + Δ)⁻¹‖ ≤ (1 - ‖Δ‖)⁻¹ := by
  let _ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.completeSpace ℂ _
  let u := Units.oneSub (-Δ) (by simpa using h)
  have hinv : (1 + Δ)⁻¹ = (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.inv_eq_left_inv
    rw [show (1 + Δ : Matrix (Fin 2) (Fin 2) ℂ) = u by simp [u, Units.val_oneSub, sub_neg_eq_add]]
    exact Units.inv_mul u
  rw [hinv]; exact (norm_one_add_inv_le_of_norm_lt_one h).2

/-! ### 2. Painlevé Extension, Cusp Limit, and Limit Matrix `k` -/

private lemma mem_nhds_im_Ioo {a b : ℝ} {z : ℂ} (h1 : a < z.im) (h2 : z.im < b) :
    {w : ℂ | a < w.im ∧ w.im < b} ∈ 𝓝 z :=
  ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨h1, h2⟩

private lemma mem_nhds_im_gt {a : ℝ} {z : ℂ} (h : a < z.im) : {w : ℂ | a < w.im} ∈ 𝓝 z :=
  (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h

private lemma mem_nhds_im_lt {b : ℝ} {z : ℂ} (h : z.im < b) : {w : ℂ | w.im < b} ∈ 𝓝 z :=
  (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h

private lemma mem_nhds_abs_im_lt {b : ℝ} {z : ℂ} (h : |z.im| < b) : {w : ℂ | |w.im| < b} ∈ 𝓝 z :=
  (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds h

private lemma differentiableOn_matrix_inv {s : Set ℂ} {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) s) (hunit : ∀ z ∈ s, IsUnit (G z)) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ (G z)⁻¹ i j) s := fun i j ↦ by
  have hdet_ne : ∀ z ∈ s, (G z).det ≠ 0 := fun z hz ↦
    (Matrix.isUnit_iff_isUnit_det (G z)).mp (hunit z hz) |>.ne_zero
  have hdet_diff : DifferentiableOn ℂ (fun z ↦ (G z).det) s := by
    simp_rw [Matrix.det_fin_two]; exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hadj : DifferentiableOn ℂ (fun z ↦ (G z).adjugate i j) s := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
    · exact hG 1 1
    · exact (hG 0 1).fun_neg
    · exact (hG 1 0).fun_neg
    · exact hG 0 0
  rw [show (fun z ↦ (G z)⁻¹ i j) = fun z ↦ (G z).det⁻¹ * (G z).adjugate i j from
    funext fun z ↦ by rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']]
  exact (hdet_diff.inv hdet_ne).mul hadj

private lemma differentiableOn_matrix_glue {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {fPlus fMinus : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {y₀ a b : ℝ}
    (hf_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ f z i j)
      {z : ℂ | a < z.im ∧ z.im < b ∧ z.im ≠ y₀})
    (hfP_cont : Continuous fPlus)
    (hfP_lim : ∀ x : ℝ, Tendsto f (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I))
      (𝓝 (fPlus x)))
    (hfM_lim : ∀ x : ℝ, Tendsto f (𝓝[{z : ℂ | z.im < y₀}] ((x : ℂ) + (y₀ : ℂ) * Complex.I))
      (𝓝 (fMinus x)))
    (hf_line : ∀ x : ℝ, f ((x : ℂ) + (y₀ : ℂ) * Complex.I) = fPlus x)
    (hjump : ∀ x : ℝ, fPlus x = fMinus x) :
    ∀ i j, DifferentiableOn ℂ (fun z ↦ f z i j) {z : ℂ | a < z.im ∧ z.im < b} := fun i j ↦ by
  have hopen : IsOpen {z : ℂ | a < z.im ∧ z.im < b} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hcont : ContinuousOn (fun z ↦ f z i j) {z : ℂ | a < z.im ∧ z.im < b} := fun z₀ hz₀ ↦ by
    by_cases hzim : z₀.im = y₀
    · have hz₀_eq : (z₀.re : ℂ) + (y₀ : ℂ) * Complex.I = z₀ :=
        Complex.ext (by simp) (by simp [hzim])
      have hgt : ContinuousWithinAt (fun z ↦ f z i j) {z : ℂ | y₀ < z.im} z₀ := by
        rw [ContinuousWithinAt, ← hz₀_eq, hf_line]
        simpa [hz₀_eq] using matrix_tendsto_iff.mp (hfP_lim z₀.re) i j
      have hlt : ContinuousWithinAt (fun z ↦ f z i j) {z : ℂ | z.im < y₀} z₀ := by
        rw [ContinuousWithinAt, ← hz₀_eq, hf_line, hjump]
        simpa [hz₀_eq] using matrix_tendsto_iff.mp (hfM_lim z₀.re) i j
      have heq : ContinuousWithinAt (fun z ↦ f z i j) {z : ℂ | z.im = y₀} z₀ := by
        have hc : ContinuousAt (fun z : ℂ ↦ fPlus z.re i j) z₀ :=
          ((continuous_pi_iff.trans
            (forall_congr' fun _ ↦ continuous_pi_iff)).mp hfP_cont i j).continuousAt.comp
              Complex.continuous_re.continuousAt
        refine hc.continuousWithinAt.congr (fun w (hw : w.im = y₀) ↦ by
          rw [show w = (w.re : ℂ) + (y₀ : ℂ) * Complex.I from
            Complex.ext (by simp) (by simp [hw]), hf_line]; simp)
          (by conv_lhs => rw [← hz₀_eq, hf_line z₀.re])
      have huniv : ({z : ℂ | y₀ < z.im} ∪ {z : ℂ | z.im < y₀}) ∪ {z : ℂ | z.im = y₀} = Set.univ :=
        Set.eq_univ_of_forall fun w ↦ by
          rcases lt_trichotomy w.im y₀ with h | h | h <;>
            [exact Or.inl (Or.inr h); exact Or.inr h; exact Or.inl (Or.inl h)]
      have hall := (hgt.union hlt).union heq
      rw [huniv, continuousWithinAt_univ] at hall; exact hall.continuousWithinAt
    · have ho : IsOpen {z : ℂ | a < z.im ∧ z.im < b ∧ z.im ≠ y₀} :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          ((isOpen_lt Complex.continuous_im continuous_const).inter
            (isOpen_ne.preimage Complex.continuous_im))
      exact ((hf_diff i j).continuousOn.continuousAt
        (ho.mem_nhds ⟨hz₀.1, hz₀.2, hzim⟩)).continuousWithinAt
  exact Complex.differentiableOn_periodic_of_continuousOn_im_ne hopen hcont
    ((hf_diff i j).mono fun _ hz ↦ ⟨hz.1.1, hz.1.2, hz.2⟩)

private lemma periodic_nhdsWithin_bdy {R : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR_per : Function.Periodic R (2 * Real.pi)) {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {P : ℂ → Prop} {y₀ : ℝ} (hP_sh : ∀ w : ℂ, P w → P (w - 2 * (Real.pi : ℂ)))
    (hP_ne : ∀ x : ℝ, Filter.NeBot (𝓝[{z : ℂ | P z}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)))
    (hl : ∀ x : ℝ, Tendsto R (𝓝[{z : ℂ | P z}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) (𝓝 (f x))) :
    Function.Periodic f (2 * Real.pi) := fun x ↦ by
  let p : ℂ := ((x + 2 * Real.pi : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
  have hshift : Tendsto (fun w : ℂ ↦ w - 2 * (Real.pi : ℂ))
      (𝓝[{z : ℂ | P z}] p) (𝓝[{z : ℂ | P z}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      rw [show ((x : ℂ) + (y₀ : ℂ) * Complex.I) = p - 2 * (Real.pi : ℂ) by
        dsimp [p]; push_cast; ring]
      exact (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin hP_sh⟩
  have hlim2 : Tendsto R (𝓝[{z : ℂ | P z}] p) (𝓝 (f x)) := ((hl x).comp hshift).congr fun w ↦ by
    dsimp only [Function.comp_def]
    conv_rhs => rw [show w = (w - 2 * (Real.pi : ℂ)) + 2 * (Real.pi : ℂ) by ring, hR_per]
  have : Filter.NeBot (𝓝[{z : ℂ | P z}] p) := hP_ne (x + 2 * Real.pi)
  exact tendsto_nhds_unique (hl (x + 2 * Real.pi)) hlim2

private lemma tendsto_piecewise_mul_bdy {R B f : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {L : Matrix (Fin 2) (Fin 2) ℂ} {P : ℂ → Prop} {p : ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Tendsto R (𝓝[{z : ℂ | P z}] p) (𝓝 L)) (hB : ∀ i j, ContinuousAt (fun w ↦ B w i j) p)
    (heq : ∀ᶠ w in 𝓝[{z : ℂ | P z}] p, R w * B w = f w) (hM : L * B p = M) :
    Tendsto f (𝓝[{z : ℂ | P z}] p) (𝓝 M) :=
  ((matrix_tendsto_iff.mpr fun i j ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((matrix_tendsto_iff.mp hA i 0).mul ((hB 0 j).tendsto.mono_left nhdsWithin_le_nhds)).add
      ((matrix_tendsto_iff.mp hA i 1).mul ((hB 1 j).tendsto.mono_left nhdsWithin_le_nhds)) :
    Tendsto (fun w ↦ R w * B w) (𝓝[{z : ℂ | P z}] p) (𝓝 (L * B p))).congr' heq).trans_eq
    (congrArg 𝓝 hM)

private lemma nhdsWithin_im_gt_neBot (y₀ x : ℝ) :
    Filter.NeBot (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun η hη ↦
    ⟨(x : ℂ) + ((y₀ + η / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hη], by
      rw [dist_eq_norm, show ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
        ((x : ℂ) + ((y₀ + η / 2 : ℝ) : ℂ) * Complex.I) = -((η / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hη).le]; linarith⟩

private lemma nhdsWithin_im_lt_neBot (y₀ x : ℝ) :
    Filter.NeBot (𝓝[{z : ℂ | z.im < y₀}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun η hη ↦
    ⟨(x : ℂ) + ((y₀ - η / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hη], by
      rw [dist_eq_norm, show ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
        ((x : ℂ) + ((y₀ - η / 2 : ℝ) : ℂ) * Complex.I) = ((η / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hη).le]; linarith⟩

/-- Painlevé analytic extensions `RIn` (on `{|z.im| < r + ε}`) and `ROut` (on `{r - ε < |z.im|}`)
of a solution `R` to `IsModelPeriodicRHP` when `G` is `2π`-periodic, holomorphic, and invertible
on `annularStrip r ε`. -/
theorem exists_analytic_extensions_of_isModelPeriodicRHP {r ε : ℝ}
    (hε : 0 < ε) (hεr : ε < r) {MInv : Matrix (Fin 2) (Fin 2) ℂ}
    {G R : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hRHP : IsModelPeriodicRHP r MInv G R) (hG_per : Function.Periodic G (2 * Real.pi))
    (hG_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ G z i j) (annularStrip r ε))
    (hG_unit : ∀ z ∈ annularStrip r ε, IsUnit (G z)) :
    ∃ RIn ROut : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      AnalyticOnNhd ℂ RIn {z : ℂ | |z.im| < r + ε} ∧
      AnalyticOnNhd ℂ ROut {z : ℂ | r - ε < |z.im|} ∧
      Function.Periodic RIn (2 * Real.pi) ∧
      Function.Periodic ROut (2 * Real.pi) ∧
      (∀ z : ℂ, |z.im| < r → RIn z = R z) ∧
      (∀ z : ℂ, r < |z.im| → |z.im| < r + ε → RIn z = R z * G z) ∧
      (∀ z : ℂ, r < |z.im| → ROut z = R z) ∧
      (∀ z : ℂ, r - ε < |z.im| → |z.im| < r → ROut z = R z * (G z)⁻¹) ∧
      (∀ z ∈ annularStrip r ε, RIn z = ROut z * G z) ∧
      (∀ x : ℝ,
        Tendsto R (𝓝[{z : ℂ | z.im < r}] ((x : ℂ) + (r : ℂ) * Complex.I))
          (𝓝 (RIn ((x : ℂ) + (r : ℂ) * Complex.I))) ∧
        Tendsto R (𝓝[{z : ℂ | r < z.im}] ((x : ℂ) + (r : ℂ) * Complex.I))
          (𝓝 (ROut ((x : ℂ) + (r : ℂ) * Complex.I))) ∧
        Tendsto R (𝓝[{z : ℂ | -r < z.im}] ((x : ℂ) - (r : ℂ) * Complex.I))
          (𝓝 (RIn ((x : ℂ) - (r : ℂ) * Complex.I))) ∧
        Tendsto R (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) - (r : ℂ) * Complex.I))
          (𝓝 (ROut ((x : ℂ) - (r : ℂ) * Complex.I)))) := by
  obtain ⟨hR_per, hR_diff, ⟨RIU, ROU, RIL, ROL, hRIUc, hROUc, hRILc, hROLc,
      hRIU_lim, hROU_lim, hRIL_lim, hROL_lim, hjumpU, hjumpL⟩, _, _⟩ := hRHP
  have hr : 0 < r := hε.trans hεr
  have hopen_ann : IsOpen (annularStrip r ε) :=
    (isOpen_lt continuous_const Complex.continuous_im.abs).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hGinv_diff := differentiableOn_matrix_inv hG_diff hG_unit
  have hRIU_per := periodic_nhdsWithin_bdy hR_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_lt_neBot r) hRIU_lim
  have hROU_per := periodic_nhdsWithin_bdy hR_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_gt_neBot r) hROU_lim
  have hRIL_per := periodic_nhdsWithin_bdy hR_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_gt_neBot (-r))
    fun x ↦ by simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hRIL_lim x
  have hROL_per := periodic_nhdsWithin_bdy hR_per (fun _ hw ↦ by simpa using hw)
    (nhdsWithin_im_lt_neBot (-r))
    fun x ↦ by simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hROL_lim x
  have hjumpU_all := eq_forall_real_of_periodic_eq_on_Icc hRIU_per (fun x ↦ by
    rw [hROU_per x, show ((x + 2 * Real.pi : ℝ) : ℂ) + (r : ℂ) * Complex.I =
      ((x : ℂ) + (r : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) by push_cast; ring, hG_per]) hjumpU
  have hjumpL_all := eq_forall_real_of_periodic_eq_on_Icc hRIL_per (fun x ↦ by
    rw [hROL_per x, show ((x + 2 * Real.pi : ℝ) : ℂ) - (r : ℂ) * Complex.I =
      ((x : ℂ) - (r : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) by push_cast; ring, hG_per]) hjumpL
  have hG_mul_inv (z : ℂ) (hz : z ∈ annularStrip r ε) : G z * (G z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (G z) ((Matrix.isUnit_iff_isUnit_det (G z)).mp (hG_unit z hz))
  have hG_inv_mul (z : ℂ) (hz : z ∈ annularStrip r ε) : (G z)⁻¹ * G z = 1 :=
    Matrix.nonsing_inv_mul (G z) ((Matrix.isUnit_iff_isUnit_det (G z)).mp (hG_unit z hz))
  have hjumpU_inv (x : ℝ) : ROU x = RIU x * (G ((x : ℂ) + (r : ℂ) * Complex.I))⁻¹ := by
    rw [hjumpU_all x, mul_assoc, hG_mul_inv _ (by simp [abs_of_pos hr, hε]), mul_one]
  have hjumpL_inv (x : ℝ) : ROL x = RIL x * (G ((x : ℂ) - (r : ℂ) * Complex.I))⁻¹ := by
    rw [hjumpL_all x, mul_assoc, hG_mul_inv _ (by simp [abs_of_pos hr, hε]), mul_one]
  let RIn : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
    if |z.im| < r then R z else if z.im = r then RIU z.re
    else if z.im = -r then RIL z.re else R z * G z
  let ROut : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
    if r < |z.im| then R z else if z.im = r then ROU z.re
    else if z.im = -r then ROL z.re else R z * (G z)⁻¹
  have hRIn_in (z : ℂ) (hz : |z.im| < r) : RIn z = R z := ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hRIn_up (x : ℝ) : RIn ((x : ℂ) + (r : ℂ) * Complex.I) = RIU x := by
    dsimp [RIn]; simp [abs_of_pos hr]
  have hRIn_lo (x : ℝ) : RIn ((x : ℂ) - (r : ℂ) * Complex.I) = RIL x := by
    dsimp [RIn]; simp [abs_of_pos hr, show -r ≠ r by linarith]
  have hRIn_out (z : ℂ) (hz : r < |z.im|) : RIn z = R z * G z := by
    dsimp [RIn]; split_ifs with h1 h2 h3
    · exact absurd h1 hz.not_gt
    · rw [h2, abs_of_pos hr] at hz; exact absurd hz (lt_irrefl r)
    · rw [h3, abs_neg, abs_of_pos hr] at hz; exact absurd hz (lt_irrefl r)
    · rfl
  have hROut_out (z : ℂ) (hz : r < |z.im|) : ROut z = R z := ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hROut_up (x : ℝ) : ROut ((x : ℂ) + (r : ℂ) * Complex.I) = ROU x := by
    dsimp [ROut]; simp [abs_of_pos hr]
  have hROut_lo (x : ℝ) : ROut ((x : ℂ) - (r : ℂ) * Complex.I) = ROL x := by
    dsimp [ROut]; simp [abs_of_pos hr, show -r ≠ r by linarith]
  have hROut_in (z : ℂ) (hz : |z.im| < r) : ROut z = R z * (G z)⁻¹ := by
    dsimp [ROut]; split_ifs with h1 h2 h3
    · exact absurd h1 hz.not_gt
    · rw [h2, abs_of_pos hr] at hz; exact absurd hz (lt_irrefl r)
    · rw [h3, abs_neg, abs_of_pos hr] at hz; exact absurd hz (lt_irrefl r)
    · rfl
  have hRIn_per : Function.Periodic RIn (2 * Real.pi) := fun z ↦ by
    have him : (z + 2 * (Real.pi : ℂ)).im = z.im := by simp
    have hre : (z + 2 * (Real.pi : ℂ)).re = z.re + 2 * Real.pi := by simp
    dsimp only [RIn]; simp only [him, hre]; split_ifs <;>
      simp [hR_per z, hG_per z, hRIU_per z.re, hRIL_per z.re]
  have hROut_per : Function.Periodic ROut (2 * Real.pi) := fun z ↦ by
    have him : (z + 2 * (Real.pi : ℂ)).im = z.im := by simp
    have hre : (z + 2 * (Real.pi : ℂ)).re = z.re + 2 * Real.pi := by simp
    dsimp only [ROut]; simp only [him, hre]; split_ifs <;>
      simp [hR_per z, hG_per z, hROU_per z.re, hROL_per z.re]
  have hRIn_diff_off (i j : Fin 2) :
      DifferentiableOn ℂ (fun z ↦ RIn z i j) {z : ℂ | |z.im| < r + ε ∧ |z.im| ≠ r} :=
    fun z ⟨hz1, hz2⟩ ↦ by
      rcases lt_or_gt_of_ne hz2 with hlt | hgt
      · exact ((((hR_diff i j).mono fun _ hw ↦ LT.lt.ne hw).differentiableAt
          (mem_nhds_abs_im_lt hlt)).congr_of_eventuallyEq
            (Eventually.mono (mem_nhds_abs_im_lt hlt) fun w hw ↦
              by simp [hRIn_in w hw])).differentiableWithinAt
      · have ho : IsOpen {w : ℂ | r < |w.im| ∧ |w.im| < r + ε} :=
          (isOpen_lt continuous_const Complex.continuous_im.abs).inter
            (isOpen_lt Complex.continuous_im.abs continuous_const)
        have hRG : DifferentiableOn ℂ (fun w ↦ (R w * G w) i j)
            {w : ℂ | r < |w.im| ∧ |w.im| < r + ε} :=
          matrix_differentiableOn_iff.mp ((matrix_differentiableOn_iff.mpr fun a b ↦
            (hR_diff a b).mono (s := {w : ℂ | r < |w.im| ∧ |w.im| < r + ε}) fun _ hw ↦ hw.1.ne').mul
            (matrix_differentiableOn_iff.mpr fun a b ↦ (hG_diff a b).mono
              (s := {w : ℂ | r < |w.im| ∧ |w.im| < r + ε}) fun _ hw ↦
                ⟨(by linarith : r - ε < r).trans hw.1, hw.2⟩)) i j
        exact ((hRG.differentiableAt (ho.mem_nhds ⟨hgt, hz1⟩)).congr_of_eventuallyEq
          (Eventually.mono (ho.mem_nhds ⟨hgt, hz1⟩) fun w hw ↦
            by simp [hRIn_out w hw.1])).differentiableWithinAt
  have hRIn_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ RIn z i j) {z : ℂ | |z.im| < r + ε} := by
    have htop := differentiableOn_matrix_glue (f := RIn) (fPlus := RIU) (fMinus := RIU)
      (a := -r) (b := r + ε) (y₀ := r)
      (fun i j ↦ (hRIn_diff_off i j).mono fun z (hz : -r < z.im ∧ z.im < r + ε ∧ z.im ≠ r) ↦
        ⟨abs_lt.mpr ⟨by linarith [hz.1], hz.2.1⟩,
         fun h ↦ hz.2.2 ((abs_eq hr.le).mp h |>.resolve_right (by linarith [hz.1]))⟩)
      hRIUc
      (fun x ↦ tendsto_piecewise_mul_bdy (hROU_lim x)
        (fun a b ↦ (hG_diff a b).continuousOn.continuousAt
          (hopen_ann.mem_nhds (by simp [abs_of_pos hr, hε])))
        (Eventually.mono self_mem_nhdsWithin fun w hw ↦
          (hRIn_out w (lt_of_lt_of_le hw (le_abs_self _))).symm) (hjumpU_all x).symm)
      (fun x ↦ (hRIU_lim x).congr' (by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (mem_nhds_im_gt (a := -r) (by simp; linarith))] with w hw1 hw2
        exact (hRIn_in w (abs_lt.mpr ⟨hw2, hw1⟩)).symm))
      hRIn_up (fun _ ↦ rfl)
    have hfull := differentiableOn_matrix_glue (f := RIn) (fPlus := RIL) (fMinus := RIL)
      (a := -(r + ε)) (b := r + ε) (y₀ := -r)
      (fun i j z hz ↦ by
        change -(r + ε) < z.im ∧ z.im < r + ε ∧ z.im ≠ -r at hz
        rcases lt_or_gt_of_ne hz.2.2 with hlo | hhi
        · exact ((hRIn_diff_off i j).differentiableAt
            (Filter.inter_mem (mem_nhds_abs_im_lt (abs_lt.mpr ⟨hz.1, by linarith⟩))
              ((isOpen_ne.preimage Complex.continuous_im.abs).mem_nhds (by
                change |z.im| ≠ r
                rw [abs_of_neg (by linarith)]
                linarith)))).differentiableWithinAt
        · exact ((htop i j).differentiableAt (mem_nhds_im_Ioo hhi hz.2.1)).differentiableWithinAt)
      hRILc
      (fun x ↦ by
        simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using (hRIL_lim x).congr' (by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (mem_nhds_im_lt (b := r) (by simp; linarith))] with w hw1 hw2
          exact (hRIn_in w (abs_lt.mpr ⟨hw1, hw2⟩)).symm))
      (fun x ↦ by
        simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
          tendsto_piecewise_mul_bdy (hROL_lim x) (fun a b ↦ (hG_diff a b).continuousOn.continuousAt
            (hopen_ann.mem_nhds (by simp [abs_of_pos hr, hε])))
            (Eventually.mono self_mem_nhdsWithin fun w hw ↦
              (hRIn_out w (lt_of_lt_of_le (by linarith) (neg_le_abs _))).symm) (hjumpL_all x).symm)
      (fun x ↦ by
        simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hRIn_lo x) (fun _ ↦ rfl)
    exact fun i j ↦ (hfull i j).mono fun _ hz ↦ abs_lt.mp hz
  have hROut_diff_off (i j : Fin 2) :
      DifferentiableOn ℂ (fun z ↦ ROut z i j) {z : ℂ | r - ε < |z.im| ∧ |z.im| ≠ r} :=
    fun z ⟨hz1, hz2⟩ ↦ by
      rcases lt_or_gt_of_ne hz2 with hlt | hgt
      · have ho := hopen_ann.inter (isOpen_lt Complex.continuous_im.abs (continuous_const (y := r)))
        have hRGinv : DifferentiableOn ℂ (fun w ↦ (R w * (G w)⁻¹) i j)
            (annularStrip r ε ∩ {w : ℂ | |w.im| < r}) :=
          matrix_differentiableOn_iff.mp ((matrix_differentiableOn_iff.mpr fun a b ↦
            (hR_diff a b).mono fun _ (hw : _ ∈ annularStrip r ε ∩ {w : ℂ | |w.im| < r}) ↦
              LT.lt.ne hw.2).mul
            ((matrix_differentiableOn_iff.mpr hGinv_diff).mono Set.inter_subset_left)) i j
        have hmem : annularStrip r ε ∩ {w : ℂ | |w.im| < r} ∈ 𝓝 z :=
          ho.mem_nhds ⟨⟨hz1, hlt.trans (by linarith)⟩, hlt⟩
        exact ((hRGinv.differentiableAt hmem).congr_of_eventuallyEq
          (Eventually.mono hmem fun w hw ↦ by simp [hROut_in w hw.2])).differentiableWithinAt
      · have ho : IsOpen {w : ℂ | r < |w.im|} :=
          isOpen_lt continuous_const Complex.continuous_im.abs
        exact ((((hR_diff i j).mono fun _ hw ↦ LT.lt.ne' hw).differentiableAt
          (ho.mem_nhds hgt)).congr_of_eventuallyEq
            (Eventually.mono (ho.mem_nhds hgt) fun w hw ↦
              by simp [hROut_out w hw])).differentiableWithinAt
  have hROut_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ ROut z i j) {z : ℂ | r - ε < |z.im|} := by
    have htop := differentiableOn_matrix_glue (f := ROut) (fPlus := ROU) (fMinus := ROU)
      (a := r - ε) (b := r + ε) (y₀ := r)
      (fun i j ↦ (hROut_diff_off i j).mono fun w (hw : r - ε < w.im ∧ w.im < r + ε ∧ w.im ≠ r) ↦
        ⟨by rw [abs_of_pos (by linarith)]; exact hw.1,
         fun heq ↦ hw.2.2 (by rw [abs_of_pos (by linarith)] at heq; exact heq)⟩)
      hROUc
      (fun x ↦ (hROU_lim x).congr' (Eventually.mono self_mem_nhdsWithin fun w hw ↦
        (hROut_out w (lt_of_lt_of_le hw (le_abs_self _))).symm))
      (fun x ↦ tendsto_piecewise_mul_bdy (hRIU_lim x)
        (fun a b ↦ (hGinv_diff a b).continuousOn.continuousAt
          (hopen_ann.mem_nhds (by simp [abs_of_pos hr, hε])))
        (by filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (mem_nhds_im_gt (a := r - ε) (by simp [hε]))] with w hw1 hw2
            exact (hROut_in w (by rw [abs_of_pos (by linarith)]; exact hw1)).symm)
        (hjumpU_inv x).symm)
      hROut_up (fun _ ↦ rfl)
    have hbot := differentiableOn_matrix_glue (f := ROut) (fPlus := ROL) (fMinus := ROL)
      (a := -(r + ε)) (b := -r + ε) (y₀ := -r)
      (fun i j ↦ (hROut_diff_off i j).mono fun w
          (hw : -(r + ε) < w.im ∧ w.im < -r + ε ∧ w.im ≠ -r) ↦
        ⟨by rw [abs_of_neg (by linarith)]; linarith,
         fun heq ↦ hw.2.2 (by rw [abs_of_neg (by linarith)] at heq; linarith)⟩)
      hROLc
      (fun x ↦ by
        simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
          tendsto_piecewise_mul_bdy (hRIL_lim x)
            (fun a b ↦ (hGinv_diff a b).continuousOn.continuousAt
              (hopen_ann.mem_nhds (by simp [abs_of_pos hr, hε])))
            (by filter_upwards [self_mem_nhdsWithin,
                  nhdsWithin_le_nhds (mem_nhds_im_lt (b := -r + ε) (by simp [hε]))] with w hw1 hw2
                exact (hROut_in w (by rw [abs_of_neg (by linarith)]; linarith)).symm)
            (hjumpL_inv x).symm)
      (fun x ↦ by
        simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
          (hROL_lim x).congr' (Eventually.mono self_mem_nhdsWithin fun w hw ↦
            (hROut_out w (lt_of_lt_of_le (by linarith) (neg_le_abs _))).symm))
      (fun x ↦ by
        simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hROut_lo x) (fun _ ↦ rfl)
    intro i j z (hz : r - ε < |z.im|)
    rcases lt_or_ge z.im 0 with him | him
    · have hzm : r - ε < -z.im := by rwa [abs_of_neg him] at hz
      rcases lt_or_ge (-z.im) (r + ε) with hlt | hge
      · exact ((hbot i j).differentiableAt
          (mem_nhds_im_Ioo (by linarith) (by linarith))).differentiableWithinAt
      · exact (((hROut_diff_off i j).mono fun w hw ↦ by
          change w.im < -r at hw
          exact ⟨by rw [abs_of_neg (hw.trans (neg_lt_zero.mpr hr))]; linarith,
            by rw [abs_of_neg (hw.trans (neg_lt_zero.mpr hr))]; linarith⟩).differentiableAt
          (mem_nhds_im_lt (b := -r) (by linarith))).differentiableWithinAt
    · have hzp : r - ε < z.im := by rwa [abs_of_nonneg him] at hz
      rcases lt_or_ge z.im (r + ε) with hlt | hge
      · exact ((htop i j).differentiableAt (mem_nhds_im_Ioo hzp hlt)).differentiableWithinAt
      · exact (((hROut_diff_off i j).mono fun w hw ↦ by
          change r < w.im at hw
          exact ⟨by rw [abs_of_pos (hr.trans hw)]; linarith,
            by rw [abs_of_pos (hr.trans hw)]; exact hw.ne'⟩).differentiableAt
          (mem_nhds_im_gt (a := r) (by linarith))).differentiableWithinAt
  refine ⟨RIn, ROut,
    (matrix_differentiableOn_iff.mpr hRIn_diff).analyticOnNhd
      (isOpen_lt Complex.continuous_im.abs continuous_const),
    (matrix_differentiableOn_iff.mpr hROut_diff).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_im.abs),
    hRIn_per, hROut_per, hRIn_in, fun z hz1 _ ↦ hRIn_out z hz1, hROut_out,
    fun z _ hz2 ↦ hROut_in z hz2, fun z hz ↦ ?_, fun x ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rcases lt_trichotomy |z.im| r with hlt | heq | hgt
    · rw [hRIn_in z hlt, hROut_in z hlt, mul_assoc, hG_inv_mul z hz, mul_one]
    · have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
      rcases (abs_eq hr.le).mp heq with him | him
      · rw [hz_eq, him, hRIn_up, hROut_up, hjumpU_all]
      · rw [hz_eq, him, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg,
          hRIn_lo, hROut_lo, hjumpL_all]
    · rw [hRIn_out z hgt, hROut_out z hgt]
  · rw [hRIn_up]; exact hRIU_lim x
  · rw [hROut_up]; exact hROU_lim x
  · rw [hRIn_lo]; exact hRIL_lim x
  · rw [hROut_lo]; exact hROL_lim x

private lemma exp_int_mul_periodic (k : ℤ) :
    Function.Periodic (fun z : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * z)) (2 * Real.pi) :=
  fun z ↦ by
    dsimp only
    have heq : Complex.I * (k : ℂ) * (z + 2 * (Real.pi : ℂ)) =
        Complex.I * (k : ℂ) * z + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_neg_I_smul_periodic (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Complex.exp (-Complex.I * (z + 2 * (Real.pi : ℂ))) • M = Complex.exp (-Complex.I * z) • M := by
  have hp := exp_int_mul_periodic (-1) z
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hp; rw [hp]

/-- Cusp limit of `R z - exp (-I * z) • MInv` along `comap im atTop`. -/
theorem exists_cusp_limit_of_isModelPeriodicRHP {r : ℝ} (hr : 0 < r)
    {MInv : Matrix (Fin 2) (Fin 2) ℂ} {G R : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hRHP : IsModelPeriodicRHP r MInv G R) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (fun z : ℂ ↦ R z - Complex.exp (-Complex.I * z) • MInv)
        (Filter.comap Complex.im Filter.atTop) (𝓝 A) := by
  obtain ⟨hR_per, hR_diff, _, htop, _⟩ := hRHP
  have hentry (i j : Fin 2) : ∃ a : ℂ,
      Tendsto (fun z : ℂ ↦ R z i j - Complex.exp (-Complex.I * z) * MInv i j)
        (Filter.comap Complex.im Filter.atTop) (𝓝 a) := by
    let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z) * R z i j - MInv i j
    have hf_per : Function.Periodic f ((2 * Real.pi : ℝ) : ℂ) := fun z ↦ by
      dsimp [f]; have hp := exp_int_mul_periodic 1 z
      simp only [Int.cast_one, mul_one] at hp
      have hp' : Complex.exp (Complex.I * (z + ((2 * Real.pi : ℝ) : ℂ))) =
          Complex.exp (Complex.I * z) := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hp
      have hR' : R (z + ((2 * Real.pi : ℝ) : ℂ)) = R z := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hR_per z
      rw [hp', hR']
    have hf_hol : ∀ᶠ z in Filter.comap Complex.im Filter.atTop, DifferentiableAt ℂ f z := by
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop r)] with z (hz : r < z.im)
      have hopen : IsOpen {w : ℂ | |w.im| ≠ r} := isOpen_ne.preimage Complex.continuous_im.abs
      exact ((Complex.differentiable_exp.comp (by fun_prop)).differentiableAt.mul
        ((hR_diff i j).differentiableAt (hopen.mem_nhds (by
          change |z.im| ≠ r; rw [abs_of_pos (hr.trans hz)]; exact hz.ne')))).sub_const _
    have hf_zer : ZeroAtFilter (Filter.comap Complex.im Filter.atTop) f := by
      rw [ZeroAtFilter, tendsto_iff_norm_sub_tendsto_zero]
      simpa [f, sub_zero] using
        tendsto_iff_norm_sub_tendsto_zero.mp ((matrix_tendsto_iff.mp htop) i j)
    have hg_diff :=
      Function.Periodic.differentiableAt_cuspFunction_zero Real.two_pi_pos hf_per hf_hol
        (tendsto_boundedAtFilter_of_tendsto hf_zer)
    have hg_zero := Function.Periodic.cuspFunction_zero_of_zero_at_inf Real.two_pi_pos hf_zer
    refine ⟨deriv (Function.Periodic.cuspFunction (2 * Real.pi) f) 0,
      (hg_diff.hasDerivAt.tendsto_slope.comp
        (Function.Periodic.qParam_tendsto Real.two_pi_pos)).congr fun z ↦ ?_⟩
    dsimp only [Function.comp_def]
    have hq_eq : Function.Periodic.qParam (2 * Real.pi) z = Complex.exp (Complex.I * z) := by
      rw [Function.Periodic.qParam]; congr 1
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [h2pi]
    rw [slope_def_field, hg_zero, sub_zero, sub_zero,
      Function.Periodic.eq_cuspFunction Real.two_pi_pos.ne' hf_per z, hq_eq]
    simp only [f]
    rw [div_eq_iff (Complex.exp_ne_zero _), sub_mul, mul_right_comm (Complex.exp _) (MInv i j),
      ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul, mul_comm (R z i j)]
  choose a ha using hentry
  exact ⟨Matrix.of a, matrix_tendsto_iff.mpr fun i j ↦ by simpa using ha i j⟩

/-- Limit matrix `k = (4π)⁻¹ ∫_{Γ_♯} ROut(τ) (G(τ) - I) dτ`. -/
@[expose] noncomputable def modelRHPLimitK (r : ℝ) (ROut G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (4 * Real.pi : ℂ)⁻¹ • Complex.stripBoundaryIntegral r (fun z ↦ ROut z * (G z - 1))

/-- Definitional formula for `modelRHPLimitK`. -/
theorem modelRHPLimitK_def (r : ℝ) (ROut G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    modelRHPLimitK r ROut G =
      (4 * Real.pi : ℂ)⁻¹ • Complex.stripBoundaryIntegral r (fun z ↦ ROut z * (G z - 1)) := rfl

private lemma integral_eq_two_pi_smul_of_norm_tendsto_im {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ → E} {y₀ y₁ : ℝ} (hy : y₀ < y₁)
    {L : E} (hper : Function.Periodic F (2 * Real.pi))
    (hdiff : DifferentiableOn ℂ F {z : ℂ | y₀ < z.im})
    (htop : Tendsto (fun z ↦ ‖F z - L‖) (Filter.comap Complex.im Filter.atTop) (𝓝 0)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) + (y₁ : ℂ) * Complex.I) =
      (2 * Real.pi : ℝ) • L := by
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_; rw [dist_eq_norm]
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (eventually_comap.mp
    ((Metric.tendsto_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mpr htop))
      (δ / (2 * Real.pi + 1)) (by positivity)))
  let R : ℝ := max R₀ (y₁ + 1)
  have hyR : y₀ < R := hy.trans (lt_of_lt_of_le (lt_add_one y₁) (le_max_right _ _))
  have hint_eq := Complex.integral_horizontal_eq_of_differentiableOn (a := y₀) (b := R + 1)
    hper (hdiff.mono fun z hz ↦ hz.1) hy (by linarith [le_max_right R₀ (y₁ + 1)]) hyR (lt_add_one R)
  have hcontR : Continuous (fun x : ℝ ↦ F ((x : ℂ) + (R : ℂ) * Complex.I)) :=
    hdiff.continuousOn.comp_continuous (by fun_prop) fun x ↦ by simp [hyR]
  have hconst_int : ∫ _ in (0 : ℝ)..(2 * Real.pi), L = (2 * Real.pi : ℝ) • L := by
    rw [intervalIntegral.integral_const, sub_zero]
  rw [hint_eq, ← hconst_int, ← intervalIntegral.integral_sub
      (hcontR.intervalIntegrable _ _) intervalIntegrable_const]
  have hnorm_le : ‖∫ x in (0 : ℝ)..(2 * Real.pi), (F ((x : ℂ) + (R : ℂ) * Complex.I) - L)‖ ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), (δ / (2 * Real.pi + 1)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (Continuous.intervalIntegrable (Continuous.norm (hcontR.sub continuous_const))
        0 (2 * Real.pi))
      intervalIntegrable_const fun x _ ↦ ?_
    simpa [dist_eq_norm] using
      (hR₀ R (le_max_left R₀ (y₁ + 1)) ((x : ℂ) + (R : ℂ) * Complex.I) (by simp)).le
  refine hnorm_le.trans ?_; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hlt : 2 * Real.pi * (δ / (2 * Real.pi + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [Real.two_pi_pos]
  exact hlt.le

private lemma tendsto_exp_neg_I_mul_smul_atBot (MInv : Matrix (Fin 2) (Fin 2) ℂ) :
    Tendsto (fun z : ℂ ↦ Complex.exp (-Complex.I * z) • MInv)
      (Filter.comap Complex.im Filter.atBot) (𝓝 0) := by
  rw [matrix_tendsto_iff_norm_sub]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
    (by simpa using
      (Real.tendsto_exp_atBot.comp (tendsto_comap (f := Complex.im))).mul_const ‖MInv‖)
  rw [sub_zero, norm_smul, Complex.norm_exp,
    show (-Complex.I * z).re = z.im by simp [Complex.mul_re]]

/-- Exact evaluation of `modelRHPLimitK`: `k = (1 / 2 : ℂ) • (A - 1)`. -/
theorem modelRHPLimitK_eq {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r)
    {MInv A : Matrix (Fin 2) (Fin 2) ℂ} {G R RIn ROut : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hR_bot : Tendsto R (Filter.comap Complex.im Filter.atBot) (𝓝 1))
    (hA : Tendsto (fun z : ℂ ↦ R z - Complex.exp (-Complex.I * z) • MInv)
      (Filter.comap Complex.im Filter.atTop) (𝓝 A))
    (hRIn_an : AnalyticOnNhd ℂ RIn {z : ℂ | |z.im| < r + ε})
    (hROut_an : AnalyticOnNhd ℂ ROut {z : ℂ | r - ε < |z.im|})
    (hRIn_per : Function.Periodic RIn (2 * Real.pi))
    (hROut_per : Function.Periodic ROut (2 * Real.pi))
    (hROut_out : ∀ z : ℂ, r < |z.im| → ROut z = R z)
    (hRIn_eq : ∀ z ∈ annularStrip r ε, RIn z = ROut z * G z) :
    modelRHPLimitK r ROut G = (1 / 2 : ℂ) • (A - 1) := by
  let _ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.completeSpace ℂ _
  have hr : 0 < r := hε.trans hεr
  let WIn : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ RIn z - Complex.exp (-Complex.I * z) • MInv
  let WOut : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ ROut z - Complex.exp (-Complex.I * z) • MInv
  have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-Complex.I * z) • MInv) :=
    (Complex.differentiable_exp.comp (by fun_prop)).smul_const MInv
  have hWIn_per : Function.Periodic WIn (2 * Real.pi) := fun z ↦ by
    dsimp [WIn]; rw [hRIn_per z, exp_neg_I_smul_periodic]
  have hWOut_per : Function.Periodic WOut (2 * Real.pi) := fun z ↦ by
    dsimp [WOut]; rw [hROut_per z, exp_neg_I_smul_periodic]
  have hWIn_diff : DifferentiableOn ℂ WIn {z : ℂ | |z.im| < r + ε} :=
    hRIn_an.differentiableOn.sub hexp_diff.differentiableOn
  have hWOut_diff : DifferentiableOn ℂ WOut {z : ℂ | r - ε < |z.im|} :=
    hROut_an.differentiableOn.sub hexp_diff.differentiableOn
  have hint_WIn : ∫ x in (0 : ℝ)..(2 * Real.pi), WIn ((x : ℂ) - r * Complex.I) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), WIn ((x : ℂ) + r * Complex.I) := by
    simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
      Complex.integral_horizontal_eq_of_differentiableOn (a := -(r + ε)) (b := r + ε)
        hWIn_per (hWIn_diff.mono fun z hz ↦ abs_lt.mpr hz)
        (y₁ := -r) (y₂ := r) (by linarith) (by linarith) (by linarith) (by linarith)
  have hWOut_top_int : ∫ x in (0 : ℝ)..(2 * Real.pi), WOut ((x : ℂ) + r * Complex.I) =
      (2 * Real.pi : ℝ) • A := by
    have heq_hor := Complex.integral_horizontal_eq_of_differentiableOn (a := r - ε) (b := r + 2)
      hWOut_per (hWOut_diff.mono fun z hz ↦ by
        change r - ε < |z.im|; rw [abs_of_pos (by linarith [hz.1])]; exact hz.1)
      (y₁ := r) (y₂ := r + 1) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa [heq_hor] using integral_eq_two_pi_smul_of_norm_tendsto_im (y₀ := r) (y₁ := r + 1)
      (lt_add_one r) hWOut_per (hWOut_diff.mono fun z hz ↦ by
        change r - ε < |z.im|; rw [abs_of_pos (hr.trans hz)]; linarith [show r < z.im from hz])
      (matrix_tendsto_iff_norm_sub.mp <| hA.congr'
        (Eventually.mono (preimage_mem_comap (Ioi_mem_atTop r)) fun z hz ↦ by
          dsimp [WOut]; rw [hROut_out z (lt_of_lt_of_le hz (le_abs_self _))]))
  have hWOut_bot_int : ∫ x in (0 : ℝ)..(2 * Real.pi), WOut ((x : ℂ) - r * Complex.I) =
      (2 * Real.pi : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    let WNeg : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ WOut (-z)
    have hWNeg_per : Function.Periodic WNeg (2 * Real.pi) := fun z ↦ by
      dsimp [WNeg]; rw [neg_add, ← sub_eq_add_neg, hWOut_per.sub_eq]
    have hWNeg_diff : DifferentiableOn ℂ WNeg {z : ℂ | r - ε < z.im} :=
      hWOut_diff.comp differentiable_neg.differentiableOn fun z hz ↦ by
        change r - ε < |(-z).im|
        rw [Complex.neg_im, abs_neg, abs_of_pos (by linarith [hεr, show r - ε < z.im from hz])]
        exact hz
    have hneg_t : Tendsto (fun z : ℂ ↦ -z) (Filter.comap Complex.im Filter.atTop)
        (Filter.comap Complex.im Filter.atBot) := tendsto_comap_iff.mpr
      (by simpa [Function.comp_def] using (tendsto_neg_atTop_atBot (G := ℝ)).comp tendsto_comap)
    have hbot_WNeg : Tendsto WNeg (Filter.comap Complex.im Filter.atTop) (𝓝 1) :=
      ((by simpa using hR_bot.sub (tendsto_exp_neg_I_mul_smul_atBot MInv) :
          Tendsto (fun z ↦ R z - Complex.exp (-Complex.I * z) • MInv) _ (𝓝 1)).comp hneg_t).congr'
        (Eventually.mono (preimage_mem_comap (Ioi_mem_atTop r)) fun z (hz : r < z.im) ↦ by
          dsimp [Function.comp_def, WNeg, WOut]
          rw [hROut_out (-z) (by rw [Complex.neg_im, abs_neg, abs_of_pos (hr.trans hz)]; exact hz)])
    have heq_hor := Complex.integral_horizontal_eq_of_differentiableOn (a := r - ε) (b := r + 2)
      hWNeg_per (hWNeg_diff.mono fun z hz ↦ hz.1) (y₁ := r) (y₂ := r + 1)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hlim := integral_eq_two_pi_smul_of_norm_tendsto_im (y₀ := r) (y₁ := r + 1)
      (lt_add_one r) hWNeg_per
      (hWNeg_diff.mono fun z (hz : r < z.im) ↦ (by linarith [hε, hz] : r - ε < z.im))
      (matrix_tendsto_iff_norm_sub.mp hbot_WNeg)
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ WNeg ((x : ℂ) + (r : ℂ) * Complex.I)) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    rw [sub_zero, sub_self] at hcomp
    have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi), WOut ((x : ℂ) - r * Complex.I)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), WNeg ((2 * Real.pi - x : ℝ) + (r : ℂ) * Complex.I) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [WNeg]
        rw [show -(((2 * Real.pi - x : ℝ) : ℂ) + (r : ℂ) * Complex.I) =
            ((x : ℂ) - (r : ℂ) * Complex.I) - 2 * (Real.pi : ℂ) by push_cast; ring,
          hWOut_per.sub_eq]
    rw [hcongr, hcomp, heq_hor]; exact hlim
  have hsb_eq : Complex.stripBoundaryIntegral r (fun z ↦ ROut z * (G z - 1)) =
      (2 * Real.pi : ℝ) • (A - 1) := by
    rw [Complex.stripBoundaryIntegral_def]
    have hbot_c : (∫ x in (0 : ℝ)..(2 * Real.pi),
        ROut ((x : ℂ) - r * Complex.I) * (G ((x : ℂ) - r * Complex.I) - 1)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (WIn ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) -
           WOut ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [WIn, WOut]; simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
        rw [hRIn_eq _ (by simp [abs_of_pos hr, hε])]; noncomm_ring
    have htop_c : (∫ x in (0 : ℝ)..(2 * Real.pi),
        ROut ((x : ℂ) + r * Complex.I) * (G ((x : ℂ) + r * Complex.I) - 1)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (WIn ((x : ℂ) + r * Complex.I) - WOut ((x : ℂ) + r * Complex.I)) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [WIn, WOut]; rw [hRIn_eq _ (by simp [abs_of_pos hr, hε])]; noncomm_ring
    rw [hbot_c, htop_c,
      intervalIntegral.integral_sub
        (intervalIntegrable_horiz hWIn_diff fun x ↦ by simp [abs_of_pos hr, hε])
        (intervalIntegrable_horiz hWOut_diff fun x ↦ by simp [abs_of_pos hr, hε]),
      intervalIntegral.integral_sub
        (intervalIntegrable_horiz hWIn_diff fun x ↦ by simp [abs_of_pos hr, hε])
        (intervalIntegrable_horiz hWOut_diff fun x ↦ by simp [abs_of_pos hr, hε])]
    simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, hint_WIn, hWOut_top_int,
      hWOut_bot_int, smul_sub]
    abel
  rw [modelRHPLimitK_def, hsb_eq, ← Complex.coe_smul (2 * Real.pi : ℝ), smul_smul]
  congr 1; push_cast; field_simp [Real.pi_ne_zero]; norm_num

end Papers.arxiv_2103_03601

end
