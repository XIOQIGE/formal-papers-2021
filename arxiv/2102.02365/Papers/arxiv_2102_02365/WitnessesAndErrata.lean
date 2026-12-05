module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kiessling, Emanuel Ström, Raúl
   Tempone, "Wind Field Reconstruction with Adaptive Random Fourier Features", arXiv:2102.02365,
   https://arxiv.org/abs/2102.02365, DOI: https://doi.org/10.1098/rspa.2021.0236. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02365.Defs
public import Papers.arxiv_2102_02365.EmpiricalLossSystem
public import Papers.arxiv_2102_02365.GeneralizationBound
public import Papers.arxiv_2102_02365.OptimalDensity
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Joint Non-Degenerate Witnesses and Appendix Errata Counterexamples

Constructs concrete non-degenerate Fourier targets (`witnessFHat`, `divFreeWitnessFHat`), uniform
spatial probability measure (`uniformSquareMeasure` on `[0, 2π]²`), and non-degenerate symmetric
unit-variance noise (`symUnitNoiseMeasure`) to witness joint satisfiability of Appendix
Propositions (a) and (b) together with the $\mathcal{L}f = 0$ specialization, alongside compiling
genuine-carrier counterexamples to unamended Appendix line 508 and Proposition (a), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2102_02365.geoLatticeWeight`,
  `Papers.arxiv_2102_02365.witnessFHat`,
  `Papers.arxiv_2102_02365.divFreeWitnessFHat`,
  `Papers.arxiv_2102_02365.isBoundedMomentDist_witnessFHat`: concrete exponentially decaying
  targets and $\mathcal{P}(3\,000\,000, 1)$ moment-bound certificate for $\rho^*$.
* `Papers.arxiv_2102_02365.uniformSquareMeasure`,
  `Papers.arxiv_2102_02365.symUnitNoiseMeasure`: uniform spatial distribution on $[0, 2\pi]^2$
  and symmetric mean-zero unit-variance noise distribution ($\sigma = 1$).
* `Papers.arxiv_2102_02365.exists_joint_prop_a_b_witness`,
  `Papers.arxiv_2102_02365.exists_joint_divFree_witness`: non-degenerate joint witnesses for
  repaired Proposition (a) + Proposition (b) and the $\mathcal{L}f = 0$ specialization.
* `Papers.arxiv_2102_02365.counterexample_line508_repeated_frequencies`,
  `Papers.arxiv_2102_02365.counterexample_unamended_proposition_a`: compiling counterexamples
  under all standing assumptions (including Eq. (6) $\rho = \rho^* \in \mathcal{P}(C, d)$).

## Source correspondence

* Section `\label{sec: Appendix}` (`main.tex`, lines 440–523):
  standing hypotheses (including eq. (6)), line 508 inequality, and Appendix Proposition (a).

## Formalization notes

See `Papers/arxiv_2102_02365/README.md` (`## Formalization Notes`) for full mathematical analysis
and the counterexamples formalized in `counterexample_line508_repeated_frequencies` and
`counterexample_unamended_proposition_a`.
-/

public section

namespace Papers.arxiv_2102_02365

open MeasureTheory
open scoped InnerProductSpace BigOperators

private abbrev Z2 := Fin 2 → ℤ
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev C2 := EuclideanSpace ℂ (Fin 2)

private lemma aesm_disc {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] {μ : Measure α} {f : α → β} :
    AEStronglyMeasurable f μ := Measurable.of_discrete.aestronglyMeasurable

section JointWitnessesAndCounterexamples

/-- Concrete exponentially decaying positive weight `(1/2)^|ω₀| * (1/2)^|ω₁|` on `ℤ²`. -/
noncomputable def geoLatticeWeight (ω : Fin 2 → ℤ) : ℝ :=
  (1 / 2 : ℝ) ^ (ω 0).natAbs * (1 / 2 : ℝ) ^ (ω 1).natAbs

/-- `geoLatticeWeight` is strictly positive everywhere. -/
lemma geoLatticeWeight_pos (ω : Fin 2 → ℤ) : 0 < geoLatticeWeight ω := by
  rw [geoLatticeWeight]; positivity

private lemma geoLatticeWeight_le_one (ω : Fin 2 → ℤ) : geoLatticeWeight ω ≤ 1 := by
  rw [geoLatticeWeight]
  exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
    (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- Concrete non-degenerate Fourier coefficients `(geoLatticeWeight ω, 0)` in `ℂ²`. -/
noncomputable def witnessFHat (ω : Fin 2 → ℤ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((geoLatticeWeight ω : ℝ) : ℂ), 0]

/-- Exact norm of `witnessFHat ω`. -/
@[simp]
lemma norm_witnessFHat (ω : Fin 2 → ℤ) : ‖witnessFHat ω‖ = geoLatticeWeight ω := by
  have h0 : 0 ≤ geoLatticeWeight ω := (geoLatticeWeight_pos ω).le
  rw [← sq_eq_sq₀ (norm_nonneg _) h0]
  simp [witnessFHat, EuclideanSpace.norm_sq_eq, Complex.norm_real, Real.norm_of_nonneg h0]

/-- `witnessFHat` is everywhere nonzero. -/
lemma witnessFHat_ne_zero (ω : Fin 2 → ℤ) : witnessFHat ω ≠ 0 := by
  rw [← norm_pos_iff, norm_witnessFHat]
  exact geoLatticeWeight_pos ω

/-- Concrete divergence-free Fourier coefficients `((-ω₁, ω₀) * geoLatticeWeight ω)` in `ℂ²`. -/
noncomputable def divFreeWitnessFHat (ω : Fin 2 → ℤ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(-(ω 1 : ℂ)) * (geoLatticeWeight ω : ℂ),
    ((ω 0 : ℂ)) * (geoLatticeWeight ω : ℂ)]

/-- `divFreeWitnessFHat` satisfies exact frequency-wise orthogonality `ω₀ f₀ + ω₁ f₁ = 0`. -/
lemma divFreeWitnessFHat_orthogonal (ω : Fin 2 → ℤ) :
    (ω 0 : ℂ) * divFreeWitnessFHat ω 0 + (ω 1 : ℂ) * divFreeWitnessFHat ω 1 = 0 := by
  simp only [divFreeWitnessFHat, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable abbrev testFreq0 : Z2 := fun i : Fin 2 ↦ if i = 0 then 1 else 0

/-- `divFreeWitnessFHat` is not identically zero. -/
lemma divFreeWitnessFHat_ne_zero : divFreeWitnessFHat ≠ 0 := by
  intro h
  have h1 : divFreeWitnessFHat testFreq0 1 = 0 := by rw [h]; rfl
  have h2 : divFreeWitnessFHat testFreq0 1 = (geoLatticeWeight testFreq0 : ℂ) := by
    simp [divFreeWitnessFHat, testFreq0]
  rw [h2, Complex.ofReal_eq_zero] at h1
  exact (geoLatticeWeight_pos testFreq0).ne' h1

private lemma nat_pow_four_le_twoHundred_mul_threeHalves (n : ℕ) :
    (n : ℝ) ^ 4 ≤ 200 * (3 / 2 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 11 with hn11 | hn11
    · interval_cases n <;> norm_num
    · have hprev := ih (n - 1) (by omega)
      have hn1 : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have : 1 ≤ n := by omega
        exact_mod_cast (Nat.sub_add_cancel this).symm
      have hm10 : (10 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ n - 1 by omega)
      have hdiff : 0 ≤ 3 * ((n - 1 : ℕ) : ℝ) ^ 4 - 2 * (((n - 1 : ℕ) : ℝ) + 1) ^ 4 := by
        have hid : 3 * ((n - 1 : ℕ) : ℝ) ^ 4 - 2 * (((n - 1 : ℕ) : ℝ) + 1) ^ 4 =
            (((n - 1 : ℕ) : ℝ) - 10) * (((n - 1 : ℕ) : ℝ) ^ 3 +
              2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 8 * ((n - 1 : ℕ) : ℝ) + 72) + 718 := by ring
        rw [hid]
        have : 0 ≤ ((n - 1 : ℕ) : ℝ) - 10 := sub_nonneg.mpr hm10
        positivity
      have hratio : (((n - 1 : ℕ) : ℝ) + 1) ^ 4 ≤ (3 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 4 := by
        linarith
      have hpow : (3 / 2 : ℝ) ^ n = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [hn1, hpow]
      nlinarith

private lemma nat_pow_m_mul_half_le (m n : ℕ) (hm : m ≤ 4) :
    (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n ≤ 201 * (3 / 4 : ℝ) ^ n := by
  have hm_le : (n : ℝ) ^ m ≤ 1 + (n : ℝ) ^ 4 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · cases m <;> norm_num
    · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      linarith [pow_le_pow_right₀ h1 hm]
  have h201 : 1 + (n : ℝ) ^ 4 ≤ 201 * (3 / 2 : ℝ) ^ n := by
    have hpow1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith [nat_pow_four_le_twoHundred_mul_threeHalves n]
  calc (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n ≤ (201 * (3 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (hm_le.trans h201) (by positivity)
    _ = 201 * (3 / 4 : ℝ) ^ n := by
        rw [mul_assoc, ← mul_pow]; norm_num

private lemma summable_int_pow_half (m : ℕ) (hm : m ≤ 4) :
    Summable (fun k : ℤ ↦ |(k : ℝ)| ^ m * (1 / 2 : ℝ) ^ k.natAbs) ∧
      ∑' k : ℤ, |(k : ℝ)| ^ m * (1 / 2 : ℝ) ^ k.natAbs ≤ 1608 := by
  have hgeom : Summable (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_sum : ∑' n : ℕ, (3 / 4 : ℝ) ^ n = 4 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ nat_pow_m_mul_half_le m n hm) (hgeom.mul_left 201)
  have hnat_le : ∑' n : ℕ, (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n ≤ 804 := by
    have h := hnat.tsum_le_tsum (fun n ↦ nat_pow_m_mul_half_le m n hm) (hgeom.mul_left 201)
    rw [tsum_mul_left, hgeom_sum] at h; linarith
  let e : Fin 2 × ℕ ≃ ℤ :=
    { toFun := fun p ↦ if p.1 = 0 then (p.2 : ℤ) else -((p.2 + 1 : ℕ) : ℤ)
      invFun := fun k ↦ if 0 ≤ k then (0, k.natAbs) else (1, k.natAbs - 1)
      left_inv := fun p ↦ by
        rcases p with ⟨i, n⟩
        fin_cases i
        · simp
        · dsimp only
          change (if (0 : ℤ) ≤ (if (1 : Fin 2) = 0 then (n : ℤ) else -((n + 1 : ℕ) : ℤ)) then
            ((0 : Fin 2), _) else ((1 : Fin 2), _)) = ((1 : Fin 2), n)
          rw [show (if (1 : Fin 2) = 0 then (n : ℤ) else -((n + 1 : ℕ) : ℤ)) =
              -((n + 1 : ℕ) : ℤ) from ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
          have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
          ext <;> simp; omega
      right_inv := fun k ↦ by
        by_cases hk : 0 ≤ k
        · simp [hk]
        · simp [hk]; omega }
  let g : ℤ → ℝ := fun k ↦ |(k : ℝ)| ^ m * (1 / 2 : ℝ) ^ k.natAbs
  have hpos_eq (n : ℕ) : g (e (0, n)) = (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n := by
    dsimp [g, e]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  have hpos_sum : Summable (fun n : ℕ ↦ g (e (0, n))) :=
    hnat.congr fun n ↦ (hpos_eq n).symm
  have hneg_eq (n : ℕ) : g (e (1, n)) = ((n + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (n + 1) := by
    dsimp [g, e]
    rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have hneg_sum : Summable (fun n : ℕ ↦ g (e (1, n))) :=
    ((summable_nat_add_iff 1).mpr hnat).congr fun n ↦ (hneg_eq n).symm
  let G0 : Fin 2 × ℕ → ℝ := fun p ↦ if p.1 = 0 then g (e (0, p.2)) else 0
  let G1 : Fin 2 × ℕ → ℝ := fun p ↦ if p.1 = 1 then g (e (1, p.2)) else 0
  have hinj0 : Function.Injective (fun n : ℕ ↦ ((0 : Fin 2), n)) :=
    fun _ _ h ↦ congrArg Prod.snd h
  have hinj1 : Function.Injective (fun n : ℕ ↦ ((1 : Fin 2), n)) :=
    fun _ _ h ↦ congrArg Prod.snd h
  have hG0_eq : (fun n : ℕ ↦ G0 (0, n)) = fun n ↦ g (e (0, n)) :=
    funext fun n ↦ by simp [G0]
  have hG1_eq : (fun n : ℕ ↦ G1 (1, n)) = fun n ↦ g (e (1, n)) :=
    funext fun n ↦ by simp [G1]
  have hG0 : Summable G0 := by
    refine (hinj0.summable_iff (f := G0) fun ⟨i, n⟩ h ↦ ?_).mp ?_
    · fin_cases i
      · exact absurd ⟨n, rfl⟩ h
      · simp [G0]
    · change Summable (fun n : ℕ ↦ G0 (0, n))
      rw [hG0_eq]; exact hpos_sum
  have hG1 : Summable G1 := by
    refine (hinj1.summable_iff (f := G1) fun ⟨i, n⟩ h ↦ ?_).mp ?_
    · fin_cases i
      · simp [G1]
      · exact absurd ⟨n, rfl⟩ h
    · change Summable (fun n : ℕ ↦ G1 (1, n))
      rw [hG1_eq]; exact hneg_sum
  have hG_eq (p : Fin 2 × ℕ) : g (e p) = G0 p + G1 p := by
    rcases p with ⟨i, n⟩
    fin_cases i <;> simp [G0, G1]
  have hG : Summable (fun p : Fin 2 × ℕ ↦ g (e p)) :=
    (hG0.add hG1).congr fun p ↦ (hG_eq p).symm
  have hg_sum : Summable g := e.summable_iff.mp hG
  have ht0 : ∑' p : Fin 2 × ℕ, G0 p = ∑' n : ℕ, g (e (0, n)) := by
    calc ∑' p : Fin 2 × ℕ, G0 p
        = ∑' n : ℕ, G0 (0, n) := (hinj0.tsum_eq fun ⟨i, n⟩ h ↦ by
          fin_cases i
          · exact ⟨n, rfl⟩
          · simp [G0] at h).symm
      _ = ∑' n : ℕ, g (e (0, n)) := tsum_congr fun n ↦ by simp [G0]
  have ht1 : ∑' p : Fin 2 × ℕ, G1 p = ∑' n : ℕ, g (e (1, n)) := by
    calc ∑' p : Fin 2 × ℕ, G1 p
        = ∑' n : ℕ, G1 (1, n) := (hinj1.tsum_eq fun ⟨i, n⟩ h ↦ by
          fin_cases i
          · simp [G1] at h
          · exact ⟨n, rfl⟩).symm
      _ = ∑' n : ℕ, g (e (1, n)) := tsum_congr fun n ↦ by simp [G1]
  have hle0 : ∑' n : ℕ, g (e (0, n)) ≤ 804 := by
    rw [tsum_congr hpos_eq]
    exact hnat_le
  have hle1 : ∑' n : ℕ, g (e (1, n)) ≤ 804 := by
    rw [tsum_congr hneg_eq]
    have hdrop : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (n + 1) ≤
        ∑' n : ℕ, (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n := by
      rw [Summable.tsum_eq_zero_add hnat]
      linarith [show 0 ≤ (0 : ℝ) ^ m * (1 / 2 : ℝ) ^ 0 by positivity]
    exact hdrop.trans hnat_le
  refine ⟨hg_sum, ?_⟩
  rw [← e.tsum_eq g, tsum_congr hG_eq, Summable.tsum_add hG0 hG1, ht0, ht1]
  linarith

private lemma summable_lat_split (f₀ f₁ : ℤ → ℝ) (hf₀ : ∀ k, 0 ≤ f₀ k) (hf₁ : ∀ k, 0 ≤ f₁ k)
    (hs₀ : Summable f₀) (hs₁ : Summable f₁) :
    Summable (fun ω : Z2 ↦ f₀ (ω 0) * f₁ (ω 1)) ∧
      ∑' ω : Z2, f₀ (ω 0) * f₁ (ω 1) = (∑' k, f₀ k) * (∑' k, f₁ k) := by
  let e : Z2 ≃ ℤ × ℤ :=
    { toFun := fun ω ↦ (ω 0, ω 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun ω ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hprod : Summable (fun p : ℤ × ℤ ↦ f₀ p.1 * f₁ p.2) :=
    hs₀.mul_of_nonneg hs₁ hf₀ hf₁
  have hsum : Summable (fun ω : Z2 ↦ f₀ (ω 0) * f₁ (ω 1)) :=
    (e.summable_iff (f := fun p : ℤ × ℤ ↦ f₀ p.1 * f₁ p.2)).mpr hprod
  have hs₀' : Summable (fun k ↦ ‖f₀ k‖) := hs₀.congr fun k ↦ (Real.norm_of_nonneg (hf₀ k)).symm
  have hs₁' : Summable (fun k ↦ ‖f₁ k‖) := hs₁.congr fun k ↦ (Real.norm_of_nonneg (hf₁ k)).symm
  have hval : ∑' ω : Z2, f₀ (ω 0) * f₁ (ω 1) = (∑' k, f₀ k) * (∑' k, f₁ k) := by
    calc ∑' ω : Z2, f₀ (ω 0) * f₁ (ω 1)
        = ∑' p : ℤ × ℤ, f₀ p.1 * f₁ p.2 := e.tsum_eq (fun p : ℤ × ℤ ↦ f₀ p.1 * f₁ p.2)
      _ = (∑' k, f₀ k) * (∑' k, f₁ k) := (tsum_mul_tsum_of_summable_norm hs₀' hs₁').symm
  exact ⟨hsum, hval⟩

/-- Summability of `‖witnessFHat ·‖`. -/
lemma summable_norm_witnessFHat :
    Summable (fun ω : Fin 2 → ℤ ↦ ‖witnessFHat ω‖) := by
  have hs0 : Summable (fun k : ℤ ↦ (1 / 2 : ℝ) ^ k.natAbs) :=
    (summable_int_pow_half 0 (by norm_num)).1.congr fun k ↦ by simp
  have heq (ω : Z2) :
      ‖witnessFHat ω‖ = (1 / 2 : ℝ) ^ (ω 0).natAbs * (1 / 2 : ℝ) ^ (ω 1).natAbs := by
    rw [norm_witnessFHat, geoLatticeWeight]
  simp_rw [heq]
  exact (summable_lat_split _ _ (fun _ ↦ by positivity) (fun _ ↦ by positivity) hs0 hs0).1

private lemma geoLatticeWeight_sum_ge_one : 1 ≤ ∑' ω : Z2, geoLatticeWeight ω := by
  have h0 : geoLatticeWeight 0 = 1 := by simp [geoLatticeWeight]
  have hs := summable_norm_witnessFHat.congr (fun ω ↦ norm_witnessFHat ω)
  exact h0 ▸ hs.le_tsum 0 fun _ _ ↦ (geoLatticeWeight_pos _).le

private lemma summable_pow_norm_witnessFHat (i : Fin 2) (m : ℕ) (hm : m ≤ 4) :
    Summable (fun ω : Z2 ↦ |(ω i : ℝ)| ^ m * ‖witnessFHat ω‖) ∧
      ∑' ω : Z2, |(ω i : ℝ)| ^ m * ‖witnessFHat ω‖ ≤ 1608 * 1608 := by
  simp_rw [norm_witnessFHat]
  have hs_m := summable_int_pow_half m hm
  have hs_0 := summable_int_pow_half 0 (by norm_num)
  have hs0_s : Summable (fun k : ℤ ↦ (1 / 2 : ℝ) ^ k.natAbs) := hs_0.1.congr fun k ↦ by simp
  have hs0_v : ∑' k : ℤ, (1 / 2 : ℝ) ^ k.natAbs ≤ 1608 := by simpa using hs_0.2
  fin_cases i
  · change (Summable fun ω : Z2 ↦ |(ω 0 : ℝ)| ^ m * geoLatticeWeight ω) ∧
        ∑' ω : Z2, |(ω 0 : ℝ)| ^ m * geoLatticeWeight ω ≤ 1608 * 1608
    have hp := summable_lat_split (fun k : ℤ ↦ |(k : ℝ)| ^ m * (1 / 2 : ℝ) ^ k.natAbs)
      (fun k : ℤ ↦ (1 / 2 : ℝ) ^ k.natAbs) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      hs_m.1 hs0_s
    have heq : (fun ω : Z2 ↦ |(ω (0 : Fin 2) : ℝ)| ^ m * geoLatticeWeight ω) =
        fun ω : Z2 ↦ (|(ω 0 : ℝ)| ^ m * (1 / 2 : ℝ) ^ (ω 0).natAbs) *
          (1 / 2 : ℝ) ^ (ω 1).natAbs :=
      funext fun ω ↦ by rw [geoLatticeWeight]; ring
    rw [heq]
    refine ⟨hp.1, hp.2 ▸ mul_le_mul hs_m.2 hs0_v
      (tsum_nonneg fun _ ↦ by positivity) (by norm_num)⟩
  · change (Summable fun ω : Z2 ↦ |(ω 1 : ℝ)| ^ m * geoLatticeWeight ω) ∧
        ∑' ω : Z2, |(ω 1 : ℝ)| ^ m * geoLatticeWeight ω ≤ 1608 * 1608
    have hp := summable_lat_split (fun k : ℤ ↦ (1 / 2 : ℝ) ^ k.natAbs)
      (fun k : ℤ ↦ |(k : ℝ)| ^ m * (1 / 2 : ℝ) ^ k.natAbs)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) hs0_s hs_m.1
    have heq : (fun ω : Z2 ↦ |(ω (1 : Fin 2) : ℝ)| ^ m * geoLatticeWeight ω) =
        fun ω : Z2 ↦ (1 / 2 : ℝ) ^ (ω 0).natAbs *
          (|(ω 1 : ℝ)| ^ m * (1 / 2 : ℝ) ^ (ω 1).natAbs) :=
      funext fun ω ↦ by rw [geoLatticeWeight]; ring
    rw [heq]
    refine ⟨hp.1, hp.2 ▸ mul_le_mul hs0_v hs_m.2
      (tsum_nonneg fun _ ↦ by positivity) (by norm_num)⟩

/-- Strict positivity of `targetDiffOpL2NormSq divDiffOp witnessFHat`. -/
lemma targetDiffOpL2NormSq_divDiffOp_witnessFHat_pos :
    0 < targetDiffOpL2NormSq divDiffOp witnessFHat := by
  have hs0 (ω : Z2) : ‖divDiffOp.symbol 0 (latToVec ω)‖ = |(ω 0 : ℝ)| := by
    simp [divDiffOp_symbol_zero]
  have hterm (ω : Z2) :
      ‖divDiffOp.symbol 0 (latToVec ω) * witnessFHat ω 0 +
          divDiffOp.symbol 1 (latToVec ω) * witnessFHat ω 1‖ ^ 2 =
        |(ω 0 : ℝ)| ^ 2 * geoLatticeWeight ω ^ 2 := by
    simp only [witnessFHat, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, norm_mul, mul_pow, hs0]
    rw [Complex.norm_real, Real.norm_of_nonneg (geoLatticeWeight_pos ω).le]
  have hdom (ω : Z2) :
      |(ω 0 : ℝ)| ^ 2 * geoLatticeWeight ω ^ 2 ≤ |(ω 0 : ℝ)| ^ 2 * ‖witnessFHat ω‖ := by
    rw [norm_witnessFHat]
    have hle : geoLatticeWeight ω ^ 2 ≤ geoLatticeWeight ω := by
      have h0 := (geoLatticeWeight_pos ω).le
      nlinarith [geoLatticeWeight_le_one ω]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hs : Summable (fun ω : Z2 ↦
      ‖divDiffOp.symbol 0 (latToVec ω) * witnessFHat ω 0 +
        divDiffOp.symbol 1 (latToVec ω) * witnessFHat ω 1‖ ^ 2) := by
    simp_rw [hterm]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom
      (summable_pow_norm_witnessFHat 0 2 (by norm_num)).1
  have h0 : 0 < ‖divDiffOp.symbol 0 (latToVec testFreq0) * witnessFHat testFreq0 0 +
      divDiffOp.symbol 1 (latToVec testFreq0) * witnessFHat testFreq0 1‖ ^ 2 := by
    rw [hterm]
    have hgt : geoLatticeWeight testFreq0 = 1 / 2 := by
      simp [geoLatticeWeight, testFreq0]
    simp [testFreq0, hgt]
  rw [targetDiffOpL2NormSq_def]
  exact h0.trans_le (hs.le_tsum testFreq0 fun _ _ ↦ sq_nonneg _)

/-- The optimal sampling PMF for `witnessFHat` lies in `IsBoundedMomentDist 3000000 1`. -/
theorem isBoundedMomentDist_witnessFHat :
    IsBoundedMomentDist (3000000 : ℝ) 1
      (optimalSamplingPMF witnessFHat witnessFHat_ne_zero summable_norm_witnessFHat) := by
  rw [isBoundedMomentDist_iff]
  refine ⟨optimalSamplingPMF_pos witnessFHat witnessFHat_ne_zero summable_norm_witnessFHat,
    fun i m hm ↦ ?_⟩
  have hm4 : m ≤ 4 := by omega
  set S := ∑' ω : Z2, ‖witnessFHat ω‖
  have hS : 1 ≤ S := by simpa [S, norm_witnessFHat] using geoLatticeWeight_sum_ge_one
  have hprod := summable_pow_norm_witnessFHat i m hm4
  have hdiv_eq (ω : Z2) : |(ω i : ℝ)| ^ m *
      (optimalSamplingPMF witnessFHat witnessFHat_ne_zero summable_norm_witnessFHat ω).toReal =
      S⁻¹ * (|(ω i : ℝ)| ^ m * ‖witnessFHat ω‖) := by
    rw [optimalSamplingPMF_toReal]; ring
  simp_rw [hdiv_eq]
  refine ⟨hprod.1.mul_left S⁻¹, ?_⟩
  rw [tsum_mul_left]
  have hle : S⁻¹ * ∑' ω : Z2, |(ω i : ℝ)| ^ m * ‖witnessFHat ω‖ ≤ 1608 * 1608 :=
    (mul_le_mul_of_nonneg_left hprod.2 (by positivity)).trans
      (mul_le_of_le_one_left (by norm_num) (inv_le_one_of_one_le₀ hS))
  linarith

/-- Uniform probability measure on $X = [0, 2\pi]^2$. -/
noncomputable def uniformSquareMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal ((2 * Real.pi) ^ 2))⁻¹ • volume.restrict squareDomain2D

private lemma volume_squareDomain2D_eq :
    volume squareDomain2D = ENNReal.ofReal ((2 * Real.pi) ^ 2) := by
  have hint := integral_squareDomain2D_cexp_sub 0 0
  simp only [sub_self, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    Complex.exp_zero, ite_true, integral_const, Measure.real_def, Measure.restrict_apply_univ,
    Complex.real_smul, mul_one] at hint
  have hreal : (volume squareDomain2D).toReal = (2 * Real.pi) ^ 2 := by
    have hre : ((2 * (Real.pi : ℂ)) ^ 2).re = (2 * Real.pi) ^ 2 := by
      have hcast : (2 * (Real.pi : ℂ)) ^ 2 = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    simpa [hre] using congrArg Complex.re hint
  have hlt : volume squareDomain2D ≠ ⊤ := by
    by_contra htop
    rw [htop, ENNReal.toReal_top] at hreal
    nlinarith [Real.pi_pos]
  rw [← ENNReal.ofReal_toReal hlt]
  exact congrArg ENNReal.ofReal hreal

/-- `uniformSquareMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
scoped instance instIsProbabilityMeasureUniformSquare :
    IsProbabilityMeasure uniformSquareMeasure := by
  refine ⟨?_⟩
  rw [uniformSquareMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_squareDomain2D_eq,
    ENNReal.inv_mul_cancel]
  · exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  · exact ENNReal.ofReal_ne_top

private noncomputable def unitVec0 : R2 := WithLp.toLp 2 ![(1 : ℝ), 0]

/-- Non-degenerate symmetric two-point unit-variance noise probability measure
$\frac{1}{2}\delta_{(1,0)} + \frac{1}{2}\delta_{(-1,0)}$ on $\mathbb{R}^2$ (`σ = 1 > 0`). -/
noncomputable def symUnitNoiseMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ENNReal) • Measure.dirac unitVec0 + (1 / 2 : ENNReal) • Measure.dirac (-unitVec0)

/-- `symUnitNoiseMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
scoped instance instIsProbabilityMeasureSymUnitNoise :
    IsProbabilityMeasure symUnitNoiseMeasure := by
  refine ⟨?_⟩
  rw [symUnitNoiseMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one, one_div, ENNReal.inv_two_add_inv_two]

private lemma half_ennreal_ne_top : (1 / 2 : ENNReal) ≠ ⊤ := by
  rw [one_div]; exact ENNReal.inv_ne_top.mpr (by norm_num)

private lemma half_ennreal_toReal : (1 / 2 : ENNReal).toReal = 1 / 2 := by
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div]

/-- `symUnitNoiseMeasure` has zero mean vector. -/
lemma integral_symUnitNoise_id :
    ∫ ε : EuclideanSpace ℝ (Fin 2), ε ∂symUnitNoiseMeasure = 0 := by
  have h1 : Integrable (fun ε : R2 ↦ ε) ((1 / 2 : ENNReal) • Measure.dirac unitVec0) :=
    (integrable_dirac (by simp)).smul_measure half_ennreal_ne_top
  have h2 : Integrable (fun ε : R2 ↦ ε) ((1 / 2 : ENNReal) • Measure.dirac (-unitVec0)) :=
    (integrable_dirac (by simp)).smul_measure half_ennreal_ne_top
  rw [symUnitNoiseMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_neg, add_neg_cancel]

/-- `ε ↦ ‖ε‖ ^ 2` is integrable with respect to `symUnitNoiseMeasure`. -/
lemma integrable_symUnitNoise_normSq :
    Integrable (fun ε : EuclideanSpace ℝ (Fin 2) ↦ ‖ε‖ ^ 2) symUnitNoiseMeasure := by
  have h1 : Integrable (fun ε : R2 ↦ ‖ε‖ ^ 2) ((1 / 2 : ENNReal) • Measure.dirac unitVec0) :=
    (integrable_dirac (by simp)).smul_measure half_ennreal_ne_top
  have h2 : Integrable (fun ε : R2 ↦ ‖ε‖ ^ 2) ((1 / 2 : ENNReal) • Measure.dirac (-unitVec0)) :=
    (integrable_dirac (by simp)).smul_measure half_ennreal_ne_top
  exact h1.add_measure h2

/-- `symUnitNoiseMeasure` has unit variance `σ^2 = 1^2`. -/
lemma integral_symUnitNoise_normSq :
    ∫ ε : EuclideanSpace ℝ (Fin 2), ‖ε‖ ^ 2 ∂symUnitNoiseMeasure = (1 : ℝ) ^ 2 := by
  have h1 : Integrable (fun ε : R2 ↦ ‖ε‖ ^ 2) ((1 / 2 : ENNReal) • Measure.dirac unitVec0) :=
    (integrable_dirac (by simp)).smul_measure half_ennreal_ne_top
  have h2 : Integrable (fun ε : R2 ↦ ‖ε‖ ^ 2) ((1 / 2 : ENNReal) • Measure.dirac (-unitVec0)) :=
    (integrable_dirac (by simp)).smul_measure half_ennreal_ne_top
  have hn : ‖unitVec0‖ ^ 2 = 1 := by simp [unitVec0, EuclideanSpace.norm_sq_eq]
  rw [symUnitNoiseMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    norm_neg, hn, half_ennreal_toReal]
  norm_num

/-- Concrete joint non-degenerate witness (`σ = 1 > 0`, `∀ ω, fHat ω ≠ 0`,
`0 < targetDiffOpL2NormSq L fHat`, `symUnitNoiseMeasure`) satisfying all hypotheses of repaired
Proposition (a) and Proposition (b) simultaneously under standard Lean axioms. -/
theorem exists_joint_prop_a_b_witness :
    ∃ (d K : ℕ) (C lam σ : ℝ) (L : ConstCoeffDiffOp d)
      (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)) (ρ : PMF (Fin 2 → ℤ))
      (μX μEps : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μEps),
      K ≠ 0 ∧ 0 < C ∧ 0 < lam ∧ 0 < σ ∧ (∀ ω, 0 < ρ ω) ∧ (∀ ω, fHat ω ≠ 0) ∧
        0 < targetDiffOpL2NormSq L fHat ∧ IsBoundedMomentDist C d ρ ∧
        Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3) ∧
        (∫ ε : EuclideanSpace ℝ (Fin 2), ε ∂μEps = 0) ∧
        Integrable (fun ε : EuclideanSpace ℝ (Fin 2) ↦ ‖ε‖ ^ 2) μEps ∧
        (∫ ε : EuclideanSpace ℝ (Fin 2), ‖ε‖ ^ 2 ∂μEps = σ ^ 2) ∧
        (∃ C_bar > 0, C_bar = diffOpBoundConst L C ∧
          ∫ ωs : Fin K → (Fin 2 → ℤ), (⨅ β : Fin K → EuclideanSpace ℂ (Fin 2),
            expectedLossCond μX μEps L lam fHat (latToVec ∘ ωs) β)
            ∂(Measure.pi fun _ : Fin K ↦ ρ.toMeasure) ≤
              rffGeneralizationUpperBound K C lam σ L fHat μX ρ) ∧
        (∀ ρ' : PMF (Fin 2 → ℤ), (∀ ω, 0 < ρ' ω) →
          Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ' ω).toReal ^ 3) →
          rffGeneralizationUpperBound K C lam σ L fHat μX ρ ≤
            rffGeneralizationUpperBound K C lam σ L fHat μX ρ') := by
  let ρOpt := optimalSamplingPMF witnessFHat witnessFHat_ne_zero summable_norm_witnessFHat
  refine ⟨1, 2, 3000000, 1, 1, divDiffOp, witnessFHat, ρOpt, uniformSquareMeasure,
    symUnitNoiseMeasure, instIsProbabilityMeasureUniformSquare,
    instIsProbabilityMeasureSymUnitNoise, by omega, by norm_num, by norm_num, by norm_num,
    optimalSamplingPMF_pos _ _ _, witnessFHat_ne_zero,
    targetDiffOpL2NormSq_divDiffOp_witnessFHat_pos, isBoundedMomentDist_witnessFHat,
    summable_fourthRatio_optimal _ _ _, integral_symUnitNoise_id, integrable_symUnitNoise_normSq,
    integral_symUnitNoise_normSq, ?_, ?_⟩
  · obtain ⟨C_bar, hpos, heq, hle⟩ := rff_expected_min_loss_le (d := 1) (K := 2) (by omega)
      (C := 3000000) (lam := 1) (σ := 1) (by norm_num) divDiffOp isBoundedMomentDist_witnessFHat
      (summable_fourthRatio_optimal _ _ _) (μX := uniformSquareMeasure)
      (μEps := symUnitNoiseMeasure) integral_symUnitNoise_id integrable_symUnitNoise_normSq
      integral_symUnitNoise_normSq
    refine ⟨C_bar, hpos, heq, ?_⟩
    simpa only [heq, rffGeneralizationUpperBound_def] using hle
  · intro ρ' hρ'_pos hf4'
    exact rff_upperBound_minimized_at_optimal (by omega) (by norm_num) divDiffOp witnessFHat
      witnessFHat_ne_zero summable_norm_witnessFHat uniformSquareMeasure hρ'_pos hf4'

/-- Concrete joint non-degenerate divergence-free witness
(`σ = 1 > 0`, `fHat ≠ 0`, `targetDiffOpL2NormSq divDiffOp fHat = 0`, `symUnitNoiseMeasure`)
for the unamended Proposition (a) specialization. -/
theorem exists_joint_divFree_witness :
    ∃ (K : ℕ) (C lam σ : ℝ) (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
      (ρ : PMF (Fin 2 → ℤ)) (μX μEps : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μEps),
      K ≠ 0 ∧ 0 < C ∧ 0 < lam ∧ 0 < σ ∧ fHat ≠ 0 ∧ targetDiffOpL2NormSq divDiffOp fHat = 0 ∧
        IsBoundedMomentDist C 1 ρ ∧
        Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3) ∧
        (∫ ε : EuclideanSpace ℝ (Fin 2), ε ∂μEps = 0) ∧
        Integrable (fun ε : EuclideanSpace ℝ (Fin 2) ↦ ‖ε‖ ^ 2) μEps ∧
        (∫ ε : EuclideanSpace ℝ (Fin 2), ‖ε‖ ^ 2 ∂μEps = σ ^ 2) ∧
        (∃ C_bar > 0, C_bar = diffOpBoundConst divDiffOp C ∧
          ∫ ωs : Fin K → (Fin 2 → ℤ), (⨅ β : Fin K → EuclideanSpace ℂ (Fin 2),
            expectedLossCond μX μEps divDiffOp lam fHat (latToVec ∘ ωs) β)
            ∂(Measure.pi fun _ : Fin K ↦ ρ.toMeasure) ≤
              (1 + lam * C_bar) / ((2 * Real.pi) ^ 2 * (K : ℝ)) *
                Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) + σ ^ 2 -
                (K : ℝ)⁻¹ * ∫ x, ‖fourierSeriesTarget fHat x‖ ^ 2 ∂μX) := by
  let ρOpt := optimalSamplingPMF witnessFHat witnessFHat_ne_zero summable_norm_witnessFHat
  have hf4 : Summable (fun ω : Z2 ↦ ‖divFreeWitnessFHat ω‖ ^ 4 / (ρOpt ω).toReal ^ 3) := by
    set S := ∑' ω : Z2, ‖witnessFHat ω‖
    have hS : 0 < S := tsum_norm_fHat_pos witnessFHat_ne_zero summable_norm_witnessFHat
    have hbound (ω : Z2) : ‖divFreeWitnessFHat ω‖ ^ 4 / (ρOpt ω).toReal ^ 3 ≤
        4 * S ^ 3 * ((|(ω 0 : ℝ)| ^ 4 + |(ω 1 : ℝ)| ^ 4) * geoLatticeWeight ω) := by
      have hn : ‖divFreeWitnessFHat ω‖ ^ 2 =
          ((|(ω 0 : ℝ)| ^ 2 + |(ω 1 : ℝ)| ^ 2) * geoLatticeWeight ω ^ 2) := by
        have h0 := (geoLatticeWeight_pos ω).le
        simp [divFreeWitnessFHat, EuclideanSpace.norm_sq_eq, Complex.norm_real,
          Real.norm_of_nonneg h0]
        nlinarith [sq_abs (ω 0 : ℝ), sq_abs (ω 1 : ℝ)]
      have hsq : ‖divFreeWitnessFHat ω‖ ^ 4 ≤
          2 * (|(ω 0 : ℝ)| ^ 4 + |(ω 1 : ℝ)| ^ 4) * geoLatticeWeight ω ^ 4 := by
        rw [show ‖divFreeWitnessFHat ω‖ ^ 4 = (‖divFreeWitnessFHat ω‖ ^ 2) ^ 2 by ring, hn]
        nlinarith [sq_nonneg (|(ω 0 : ℝ)| ^ 2 - |(ω 1 : ℝ)| ^ 2),
          show 0 ≤ geoLatticeWeight ω ^ 4 by positivity]
      have hOpt : (ρOpt ω).toReal = geoLatticeWeight ω / S := by
        have hto : (ρOpt ω).toReal = ‖witnessFHat ω‖ / S :=
          optimalSamplingPMF_toReal witnessFHat witnessFHat_ne_zero summable_norm_witnessFHat ω
        rw [hto, norm_witnessFHat]
      rw [hOpt]
      have hg := geoLatticeWeight_pos ω
      rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (pow_pos hg 3)]
      calc ‖divFreeWitnessFHat ω‖ ^ 4 * S ^ 3
          ≤ (2 * (|(ω 0 : ℝ)| ^ 4 + |(ω 1 : ℝ)| ^ 4) * geoLatticeWeight ω ^ 4) * S ^ 3 :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ ≤ (4 * S ^ 3 * ((|(ω 0 : ℝ)| ^ 4 + |(ω 1 : ℝ)| ^ 4) * geoLatticeWeight ω)) *
              geoLatticeWeight ω ^ 3 := by
            have : (2 : ℝ) ≤ 4 := by norm_num
            nlinarith [show 0 ≤ S ^ 3 * (|(ω 0 : ℝ)| ^ 4 + |(ω 1 : ℝ)| ^ 4) *
              geoLatticeWeight ω ^ 4 by positivity]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound ?_
    have hs4 := summable_int_pow_half 4 le_rfl
    have hs0 := summable_int_pow_half 0 (by norm_num)
    have hs0_s : Summable (fun k : ℤ ↦ (1 / 2 : ℝ) ^ k.natAbs) := hs0.1.congr fun k ↦ by simp
    have h0 := (summable_lat_split (fun k : ℤ ↦ |(k : ℝ)| ^ 4 * (1 / 2 : ℝ) ^ k.natAbs)
      (fun k : ℤ ↦ (1 / 2 : ℝ) ^ k.natAbs) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      hs4.1 hs0_s).1
    have h1 := (summable_lat_split (fun k : ℤ ↦ (1 / 2 : ℝ) ^ k.natAbs)
      (fun k : ℤ ↦ |(k : ℝ)| ^ 4 * (1 / 2 : ℝ) ^ k.natAbs) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity) hs0_s hs4.1).1
    exact ((h0.add h1).mul_left (4 * S ^ 3)).congr fun ω ↦ by
      simp only [geoLatticeWeight]; ring
  have hdiv : targetDiffOpL2NormSq divDiffOp divFreeWitnessFHat = 0 :=
    targetDiffOpL2NormSq_divDiffOp_eq_zero_of_orthogonal divFreeWitnessFHat_orthogonal
  refine ⟨2, 3000000, 1, 1, divFreeWitnessFHat, ρOpt, uniformSquareMeasure, symUnitNoiseMeasure,
    instIsProbabilityMeasureUniformSquare, instIsProbabilityMeasureSymUnitNoise, by omega,
    by norm_num, by norm_num, by norm_num, divFreeWitnessFHat_ne_zero, hdiv,
    isBoundedMomentDist_witnessFHat, hf4, integral_symUnitNoise_id,
    integrable_symUnitNoise_normSq, integral_symUnitNoise_normSq, ?_⟩
  exact rff_expected_min_loss_le_of_diffOp_zero (d := 1) (K := 2) (by omega) (C := 3000000)
    (lam := 1) (σ := 1) (by norm_num) divDiffOp isBoundedMomentDist_witnessFHat hf4 hdiv
    (μX := uniformSquareMeasure) (μEps := symUnitNoiseMeasure) integral_symUnitNoise_id
    integrable_symUnitNoise_normSq integral_symUnitNoise_normSq

/-- Compiling counterexample to the unamended line 508 inequality
$\int_X |\sum_k a_k e^{i \omega_k \cdot x}|^2 \, dx \le \sum_k (2\pi)^2 |a_k|^2$
when sampled frequencies coincide (`K = 2`, `ω_0 = ω_1 = 0`, `a_0 = a_1 = 1`). -/
theorem counterexample_line508_repeated_frequencies :
    ∃ (K : ℕ) (ω : Fin K → (Fin 2 → ℤ)) (a : Fin K → ℂ),
      ∑ k : Fin K, (2 * Real.pi) ^ 2 * ‖a k‖ ^ 2 <
        ∫ x in squareDomain2D,
          ‖∑ k : Fin K, a k * Complex.exp (Complex.I * (⟪latToVec (ω k), x⟫_ℝ : ℂ))‖ ^ 2 := by
  refine ⟨2, fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  have hval : ∫ x in squareDomain2D,
      ‖∑ k : Fin 2, (1 : ℂ) * Complex.exp (Complex.I * (⟪latToVec (0 : Z2), x⟫_ℝ : ℂ))‖ ^ 2 =
      4 * (2 * Real.pi) ^ 2 := by
    have heq : (fun x : R2 ↦ ‖∑ k : Fin 2, (1 : ℂ) *
        Complex.exp (Complex.I * (⟪latToVec (0 : Z2), x⟫_ℝ : ℂ))‖ ^ 2) = fun _ ↦ (4 : ℝ) := by
      ext x
      have hz : latToVec (0 : Z2) = 0 := by ext i; simp
      rw [hz, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        Finset.sum_const, Finset.card_fin]
      norm_num
    rw [heq, setIntegral_const, smul_eq_mul]
    have hvr : volume.real squareDomain2D = (2 * Real.pi) ^ 2 := by
      rw [Measure.real, volume_squareDomain2D_eq, ENNReal.toReal_ofReal (by positivity)]
    rw [hvr]
    ring
  rw [hval]
  simp only [norm_one, one_pow, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  norm_num
  nlinarith [sq_pos_of_pos Real.pi_pos]

private lemma norm_cexp_inner (v x : R2) :
    ‖Complex.exp (Complex.I * (⟪v, x⟫_ℝ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_inner (v x : R2) :
    ‖Complex.exp (-(Complex.I * (⟪v, x⟫_ℝ : ℂ)))‖ = 1 := by
  rw [Complex.exp_neg, norm_inv, norm_cexp_inner, inv_one]

private lemma cont_cexp_inner (v : R2) :
    Continuous (fun x : R2 ↦ Complex.exp (Complex.I * (⟪v, x⟫_ℝ : ℂ))) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))

private lemma cont_cexp_neg_inner (v : R2) :
    Continuous (fun x : R2 ↦ Complex.exp (-(Complex.I * (⟪v, x⟫_ℝ : ℂ)))) :=
  Complex.continuous_exp.comp
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))).neg

private lemma integral_uniformSquare_cexp_pair (ω₁ ω₂ : Z2) :
    ∫ x : R2, Complex.exp (Complex.I * (⟪latToVec ω₁, x⟫_ℝ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪latToVec ω₂, x⟫_ℝ : ℂ))) ∂uniformSquareMeasure =
      if ω₁ = ω₂ then 1 else 0 := by
  have hbox : ∫ x in squareDomain2D,
      Complex.exp (Complex.I * (⟪latToVec ω₁, x⟫_ℝ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪latToVec ω₂, x⟫_ℝ : ℂ))) =
      if ω₁ = ω₂ then (2 * Real.pi : ℂ) ^ 2 else 0 := by
    have heq (x : R2) : Complex.exp (Complex.I * (⟪latToVec ω₁, x⟫_ℝ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪latToVec ω₂, x⟫_ℝ : ℂ))) =
        Complex.exp (Complex.I * ∑ i : Fin 2, ((ω₁ i - ω₂ i : ℤ) : ℂ) * (x i : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [PiLp.inner_apply, Real.inner_apply, latToVec_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum, Int.cast_sub]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [heq]
    exact integral_squareDomain2D_cexp_sub ω₁ ω₂
  rw [uniformSquareMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), hbox, Complex.real_smul]
  push_cast
  split_ifs <;> simp [Real.pi_ne_zero]

private lemma integrable_uniformSquare_cexp_pair (v w : R2) :
    Integrable (fun x : R2 ↦ Complex.exp (Complex.I * (⟪v, x⟫_ℝ : ℂ)) *
      Complex.exp (-(Complex.I * (⟪w, x⟫_ℝ : ℂ)))) uniformSquareMeasure := by
  refine Integrable.of_bound
    (((cont_cexp_inner v).mul (cont_cexp_neg_inner w)).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_cexp_inner, norm_cexp_neg_inner, mul_one]

private lemma fourier_test_coeff_beta_sub {K : ℕ} (ωs : Fin K → Z2) (β : Fin K → C2)
    (ω₀ : Z2) (fHat : Z2 → C2) (hf : Summable (fun ω ↦ ‖fHat ω‖)) :
    (∫ x : R2, (fourierFeatureEval (latToVec ∘ ωs) β x 0 - fourierSeriesTarget fHat x 0) *
      Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ))) ∂uniformSquareMeasure) =
      (∑ k : Fin K, if ωs k = ω₀ then β k 0 else 0) - (2 * Real.pi : ℂ)⁻¹ * fHat ω₀ 0 := by
  let u : R2 → ℂ := fun x ↦ Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ)))
  have hterm_mul (k : Fin K) (x : R2) :
      Complex.exp (Complex.I * (⟪latToVec (ωs k), x⟫_ℝ : ℂ)) * β k 0 *
        Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ))) =
      β k 0 * (Complex.exp (Complex.I * (⟪latToVec (ωs k), x⟫_ℝ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ)))) := by ring
  have hint_β : Integrable (fun x : R2 ↦ fourierFeatureEval (latToVec ∘ ωs) β x 0 *
      Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ)))) uniformSquareMeasure := by
    simp_rw [fourierFeatureEval_apply, Function.comp_apply, Finset.sum_mul, hterm_mul]
    exact integrable_finsetSum _ fun k _ ↦
      (integrable_uniformSquare_cexp_pair (latToVec (ωs k)) (latToVec ω₀)).const_mul _
  have hint_f : Integrable (fun x : R2 ↦ fourierSeriesTarget fHat x 0 *
      Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ)))) uniformSquareMeasure := by
    have hcont : Continuous (fun x : R2 ↦ fourierSeriesTarget fHat x 0 *
        Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ)))) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.comp
        (continuous_fourierSeriesTarget hf)).mul (cont_cexp_neg_inner (latToVec ω₀))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((2 * Real.pi)⁻¹ * ∑' ω, ‖fHat ω‖) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_cexp_neg_inner, mul_one]
    exact (PiLp.norm_apply_le _ 0).trans (norm_fourierSeriesTarget_le hf x)
  have hβ_val : ∫ x : R2, fourierFeatureEval (latToVec ∘ ωs) β x 0 *
      Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ))) ∂uniformSquareMeasure =
      ∑ k : Fin K, if ωs k = ω₀ then β k 0 else 0 := by
    simp_rw [fourierFeatureEval_apply, Function.comp_apply, Finset.sum_mul, hterm_mul]
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_uniformSquare_cexp_pair (latToVec (ωs k)) (latToVec ω₀)).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_uniformSquare_cexp_pair (ωs k) ω₀]
    split_ifs <;> simp
  let G : Z2 → R2 → ℂ := fun ω x ↦
    fHat ω 0 * (Complex.exp (Complex.I * (⟪latToVec ω, x⟫_ℝ : ℂ)) * u x)
  have hG_int (ω : Z2) : Integrable (G ω) uniformSquareMeasure :=
    (integrable_uniformSquare_cexp_pair (latToVec ω) (latToVec ω₀)).const_mul _
  have hG_norm (ω : Z2) : ∫ x : R2, ‖G ω x‖ ∂uniformSquareMeasure = ‖fHat ω 0‖ := by
    have hpt (x : R2) : ‖G ω x‖ = ‖fHat ω 0‖ := by
      simp [G, u, norm_cexp_neg_inner]
    simp_rw [hpt, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hG_sum : Summable (fun ω : Z2 ↦ ∫ x : R2, ‖G ω x‖ ∂uniformSquareMeasure) := by
    simp_rw [hG_norm]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ω ↦ PiLp.norm_apply_le _ 0) hf
  have hf_rew (x : R2) : fourierSeriesTarget fHat x 0 *
      Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ))) =
      (2 * Real.pi : ℂ)⁻¹ * ∑' ω : Z2, G ω x := by
    rw [fourierSeriesTarget_apply hf x 0, mul_assoc]
    congr 1
    have hsum_x : Summable (fun ω : Z2 ↦
        Complex.exp (Complex.I * (⟪latToVec ω, x⟫_ℝ : ℂ)) * fHat ω 0) :=
      Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun ω ↦ by
          rw [norm_mul, norm_cexp_inner, one_mul]
          exact PiLp.norm_apply_le _ 0) hf
    rw [← hsum_x.tsum_mul_right]
    exact tsum_congr fun ω ↦ by dsimp [G, u]; ring
  have hf_val : ∫ x : R2, fourierSeriesTarget fHat x 0 *
      Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ))) ∂uniformSquareMeasure =
      (2 * Real.pi : ℂ)⁻¹ * fHat ω₀ 0 := by
    simp_rw [hf_rew]
    rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hG_int hG_sum]
    congr 1
    have hterm (ω : Z2) : ∫ x : R2, G ω x ∂uniformSquareMeasure =
        if ω = ω₀ then fHat ω 0 else 0 := by
      dsimp only [G, u]
      rw [integral_const_mul, integral_uniformSquare_cexp_pair ω ω₀]
      split_ifs <;> simp
    simp_rw [hterm]
    exact (tsum_eq_single ω₀ fun ω hω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hω).trans
      (by simp only [ite_true])
  simp_rw [sub_mul]
  rw [integral_sub hint_β hint_f, hβ_val, hf_val]

private lemma fourier_div_test_coeff {K : ℕ} (ωs : Fin K → Z2) (β : Fin K → C2) :
    (∫ x : R2, divDiffOp.apply (fourierFeatureEval (latToVec ∘ ωs) β) x *
        Complex.exp (-(Complex.I * (⟪latToVec testFreq0, x⟫_ℝ : ℂ))) ∂uniformSquareMeasure) =
      Complex.I * ∑ k : Fin K, if ωs k = testFreq0 then β k 0 else 0 := by
  let c : Fin K → ℂ := fun k ↦
    divDiffOp.symbol 0 (latToVec (ωs k)) * β k 0 +
      divDiffOp.symbol 1 (latToVec (ωs k)) * β k 1
  have heq (x : R2) : divDiffOp.apply (fourierFeatureEval (latToVec ∘ ωs) β) x *
      Complex.exp (-(Complex.I * (⟪latToVec testFreq0, x⟫_ℝ : ℂ))) =
      ∑ k : Fin K, c k * (Complex.exp (Complex.I * (⟪latToVec (ωs k), x⟫_ℝ : ℂ)) *
        Complex.exp (-(Complex.I * (⟪latToVec testFreq0, x⟫_ℝ : ℂ)))) := by
    rw [divDiffOp.apply_fourierFeatureEval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [c, Function.comp_apply]; ring
  simp_rw [heq]
  rw [integral_finsetSum _ fun k _ ↦
    (integrable_uniformSquare_cexp_pair (latToVec (ωs k)) (latToVec testFreq0)).const_mul _]
  have hc_term (k : Fin K) : c k * (if ωs k = testFreq0 then (1 : ℂ) else 0) =
      Complex.I * (if ωs k = testFreq0 then β k 0 else 0) := by
    by_cases hk : ωs k = testFreq0
    · dsimp only [c]; rw [hk]; simp [testFreq0]
    · simp [hk]
  calc ∑ k : Fin K, ∫ x : R2, c k *
        (Complex.exp (Complex.I * (⟪latToVec (ωs k), x⟫_ℝ : ℂ)) *
          Complex.exp (-(Complex.I * (⟪latToVec testFreq0, x⟫_ℝ : ℂ)))) ∂uniformSquareMeasure
      = ∑ k : Fin K, c k * (if ωs k = testFreq0 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_uniformSquare_cexp_pair (ωs k) testFreq0]
    _ = ∑ k : Fin K, Complex.I * (if ωs k = testFreq0 then β k 0 else 0) :=
        Finset.sum_congr rfl fun k _ ↦ hc_term k
    _ = Complex.I * ∑ k : Fin K, if ωs k = testFreq0 then β k 0 else 0 := by
        rw [← Finset.mul_sum]

private lemma sq_norm_integral_mul_cexp_le {h : R2 → ℂ}
    (hm : AEStronglyMeasurable h uniformSquareMeasure)
    (hsq : Integrable (fun x : R2 ↦ ‖h x‖ ^ 2) uniformSquareMeasure) (ω₀ : Z2) :
    ‖∫ x : R2, h x * Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ)))
        ∂uniformSquareMeasure‖ ^ 2 ≤
      ∫ x : R2, ‖h x‖ ^ 2 ∂uniformSquareMeasure := by
  let u := fun x : R2 ↦ Complex.exp (-(Complex.I * (⟪latToVec ω₀, x⟫_ℝ : ℂ)))
  have hmem : MemLp (fun x : R2 ↦ ‖h x‖) 2 uniformSquareMeasure :=
    (memLp_two_iff_integrable_sq hm.norm).mpr hsq
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) hmem
  simp only [one_mul, one_pow, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, mul_one] at hcs
  have hle1 : ‖∫ x : R2, h x * u x ∂uniformSquareMeasure‖ ≤
      ∫ x : R2, ‖h x‖ ∂uniformSquareMeasure := by
    calc ‖∫ x : R2, h x * u x ∂uniformSquareMeasure‖
        ≤ ∫ x : R2, ‖h x * u x‖ ∂uniformSquareMeasure := norm_integral_le_integral_norm _
      _ = ∫ x : R2, ‖h x‖ ∂uniformSquareMeasure :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            dsimp only
            rw [norm_mul, norm_cexp_neg_inner, mul_one])
  exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans hcs

private lemma witness_expectedLossCond_ge {K : ℕ} (ωs : Fin K → Z2) (β : Fin K → C2) :
    (32 * Real.pi ^ 2)⁻¹ ≤ expectedLossCond uniformSquareMeasure (Measure.dirac 0)
      divDiffOp 1 witnessFHat (latToVec ∘ ωs) β := by
  let Δ : R2 → C2 := fun x ↦
    fourierFeatureEval (latToVec ∘ ωs) β x - fourierSeriesTarget witnessFHat x
  let P : ℝ := diffOpL2NormSq divDiffOp (fourierFeatureEval (latToVec ∘ ωs) β)
  let B : ℝ := ∑ k : Fin K, ‖β k‖ + (2 * Real.pi)⁻¹ * ∑' ω : Z2, ‖witnessFHat ω‖
  have hΔ_cont : Continuous Δ :=
    ((continuous_finsetSum _ fun k _ ↦
      (cont_cexp_inner (latToVec (ωs k))).smul continuous_const).congr fun x ↦
        (fourierFeatureEval_def _ _ x).symm).sub
      (continuous_fourierSeriesTarget summable_norm_witnessFHat)
  have hΔ_le (x : R2) : ‖Δ x‖ ≤ B := (norm_sub_le _ _).trans <| add_le_add (by
    rw [fourierFeatureEval_def]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_smul, norm_cexp_inner, one_mul]))
    (norm_fourierSeriesTarget_le summable_norm_witnessFHat x)
  have hrc : Continuous realToComplexVec := by simp_rw [funext realToComplexVec_def]; continuity
  have hF_int : Integrable (fun p : R2 × R2 ↦
      ‖fourierFeatureEval (latToVec ∘ ωs) β p.1 -
        (fourierSeriesTarget witnessFHat p.1 + realToComplexVec p.2)‖ ^ 2 + 1 * P)
      (uniformSquareMeasure.prod (Measure.dirac 0)) := by
    have hmaj : Integrable (fun p : R2 × R2 ↦ (2 * B ^ 2 + P) +
        2 * ‖p.2‖ ^ 2) (uniformSquareMeasure.prod (Measure.dirac 0)) :=
      (integrable_const _).add (((integrable_dirac (a := (0 : R2))
        (f := fun ε : R2 ↦ ‖ε‖ ^ 2) (by simp)).comp_snd uniformSquareMeasure).const_mul 2)
    have hcontF : Continuous (fun p : R2 × R2 ↦
        ‖fourierFeatureEval (latToVec ∘ ωs) β p.1 -
          (fourierSeriesTarget witnessFHat p.1 + realToComplexVec p.2)‖ ^ 2 + 1 * P) := by
      refine (Continuous.pow (Continuous.norm ?_) 2).add continuous_const
      refine ((continuous_finsetSum _ fun k _ ↦
        (cont_cexp_inner (latToVec (ωs k))).smul continuous_const).congr fun x ↦
          (fourierFeatureEval_def _ _ x).symm).comp continuous_fst |>.sub ?_
      exact ((continuous_fourierSeriesTarget summable_norm_witnessFHat).comp continuous_fst).add
        (hrc.comp continuous_snd)
    refine hmaj.mono' hcontF.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨x, ε⟩ ↦ ?_)
    have hsub : fourierFeatureEval (latToVec ∘ ωs) β x -
        (fourierSeriesTarget witnessFHat x + realToComplexVec ε) = Δ x - realToComplexVec ε := by
      dsimp [Δ]; abel
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (by simp [P, diffOpL2NormSq_nonneg])),
      hsub, one_mul]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hΔ_le x) (norm_realToComplexVec ε).le)) 2, sq_nonneg (B - ‖ε‖)]
  have hΔ_int : Integrable (fun x : R2 ↦ ‖Δ x‖ ^ 2) uniformSquareMeasure :=
    Integrable.of_bound (hΔ_cont.norm.pow 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (hΔ_le x) 2))
  have hloss_eq : expectedLossCond uniformSquareMeasure (Measure.dirac 0)
      divDiffOp 1 witnessFHat (latToVec ∘ ωs) β =
      (∫ x : R2, ‖Δ x‖ ^ 2 ∂uniformSquareMeasure) + P := by
    rw [expectedLossCond_def, integral_prod _ hF_int]
    have hinner : (fun x : R2 ↦ ∫ ε : R2,
        ‖fourierFeatureEval (latToVec ∘ ωs) β x -
          (fourierSeriesTarget witnessFHat x + realToComplexVec ε)‖ ^ 2 + 1 * P
        ∂Measure.dirac 0) = fun x : R2 ↦ ‖Δ x‖ ^ 2 + P := by
      ext x
      rw [integral_dirac _ 0, realToComplexVec_zero, add_zero, one_mul]
    rw [hinner]
    exact (integral_add hΔ_int (integrable_const P)).trans (by simp)
  let S₀ : ℂ := ∑ k : Fin K, if ωs k = testFreq0 then β k 0 else 0
  let a : ℂ := (2 * Real.pi : ℂ)⁻¹ * witnessFHat testFreq0 0
  have hΔ0_int : Integrable (fun x : R2 ↦ ‖Δ x 0‖ ^ 2) uniformSquareMeasure :=
    Integrable.of_bound
      ((((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.comp hΔ_cont).norm.pow
        2).aestronglyMeasurable) (B ^ 2)
      (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (Δ x) 0).trans (hΔ_le x)) 2))
  have hdata_lb : ‖S₀ - a‖ ^ 2 ≤ ∫ x : R2, ‖Δ x‖ ^ 2 ∂uniformSquareMeasure := by
    have hcoeff := fourier_test_coeff_beta_sub ωs β testFreq0 witnessFHat summable_norm_witnessFHat
    have hcs := sq_norm_integral_mul_cexp_le (h := fun x : R2 ↦ Δ x 0)
      (((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.comp hΔ_cont).aestronglyMeasurable)
      hΔ0_int testFreq0
    have hm : ∫ x : R2, ‖Δ x 0‖ ^ 2 ∂uniformSquareMeasure ≤
        ∫ x : R2, ‖Δ x‖ ^ 2 ∂uniformSquareMeasure :=
      integral_mono hΔ0_int hΔ_int fun x ↦
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (Δ x) 0) 2
    dsimp only [Δ, S₀, a] at hcs hm ⊢
    simp_rw [PiLp.sub_apply] at hcs
    rw [hcoeff] at hcs
    exact hcs.trans hm
  have hdiv_cont :
      Continuous (fun x : R2 ↦ divDiffOp.apply (fourierFeatureEval (latToVec ∘ ωs) β) x) := by
    have heq : (fun x : R2 ↦ divDiffOp.apply (fourierFeatureEval (latToVec ∘ ωs) β) x) =
        fun x ↦ ∑ k : Fin K, (divDiffOp.symbol 0 (latToVec (ωs k)) * β k 0 +
          divDiffOp.symbol 1 (latToVec (ωs k)) * β k 1) *
            Complex.exp (Complex.I * (⟪latToVec (ωs k), x⟫_ℝ : ℂ)) :=
      funext fun x ↦ divDiffOp.apply_fourierFeatureEval _ _ x
    rw [heq]
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (cont_cexp_inner (latToVec (ωs k)))
  have hdiv_sq_int : Integrable (fun x : R2 ↦
      ‖divDiffOp.apply (fourierFeatureEval (latToVec ∘ ωs) β) x‖ ^ 2) uniformSquareMeasure := by
    let Bd := ∑ k : Fin K, ‖divDiffOp.symbol 0 (latToVec (ωs k)) * β k 0 +
      divDiffOp.symbol 1 (latToVec (ωs k)) * β k 1‖
    refine Integrable.of_bound (hdiv_cont.norm.pow 2).aestronglyMeasurable (Bd ^ 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), divDiffOp.apply_fourierFeatureEval]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [Function.comp_apply]
      rw [norm_mul, norm_cexp_inner, mul_one]
  have hP_eq : ∫ x : R2, ‖divDiffOp.apply (fourierFeatureEval (latToVec ∘ ωs) β) x‖ ^ 2
      ∂uniformSquareMeasure = ((2 * Real.pi) ^ 2)⁻¹ * P := by
    dsimp only [P]; rw [diffOpL2NormSq_def, uniformSquareMeasure, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hpen_lb : ‖S₀‖ ^ 2 ≤ P := by
    have hcs := sq_norm_integral_mul_cexp_le hdiv_cont.aestronglyMeasurable hdiv_sq_int testFreq0
    rw [fourier_div_test_coeff, hP_eq, norm_mul, Complex.norm_I, one_mul] at hcs
    have hmul : (2 * Real.pi) ^ 2 * ‖S₀‖ ^ 2 ≤ P := by
      have h1 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (2 * Real.pi) ^ 2)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h1
    have hpi1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    exact (le_mul_of_one_le_left (sq_nonneg _) hpi1).trans hmul
  have ha_sq : ‖a‖ ^ 2 = (16 * Real.pi ^ 2)⁻¹ := by
    have hw : witnessFHat testFreq0 0 = ((1 / 2 : ℝ) : ℂ) := by
      simp [witnessFHat, geoLatticeWeight, testFreq0]
    dsimp only [a]; rw [hw, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real]
    norm_num; ring
  have htri : ‖a‖ ≤ ‖S₀ - a‖ + ‖S₀‖ := by
    calc ‖a‖ = ‖(a - S₀) + S₀‖ := by ring_nf
      _ ≤ ‖a - S₀‖ + ‖S₀‖ := norm_add_le _ _
      _ = ‖S₀ - a‖ + ‖S₀‖ := by rw [norm_sub_rev]
  have hcomb : (32 * Real.pi ^ 2)⁻¹ ≤ ‖S₀ - a‖ ^ 2 + ‖S₀‖ ^ 2 := by
    have hsq : ‖a‖ ^ 2 ≤ 2 * (‖S₀ - a‖ ^ 2 + ‖S₀‖ ^ 2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖S₀ - a‖ - ‖S₀‖)]
    rw [ha_sq] at hsq
    calc (32 * Real.pi ^ 2)⁻¹ = (16 * Real.pi ^ 2)⁻¹ / 2 := by ring
      _ ≤ ‖S₀ - a‖ ^ 2 + ‖S₀‖ ^ 2 := by linarith
  rw [hloss_eq]
  exact hcomb.trans (add_le_add hdata_lb hpen_lb)

/-- Compiling genuine-carrier counterexample to unamended Appendix Proposition (a) under all
standing assumptions of `main.tex` (lines 440–473), including
Eq. (6) ($\rho = \rho^* \in \mathcal{P}(C, d)$) and $f \in W^{4d, 2}(X)$. -/
theorem counterexample_unamended_proposition_a :
    ∃ (d : ℕ) (C lam σ : ℝ) (L : ConstCoeffDiffOp d)
      (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)) (ρ : PMF (Fin 2 → ℤ))
      (μX μEps : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μEps),
      0 < C ∧ 0 < lam ∧ (∀ ω, 0 < ρ ω) ∧ (∀ ω, fHat ω ≠ 0) ∧
        Summable (fun ω ↦ ‖fHat ω‖) ∧
        (∀ (i : Fin 2) (m : ℕ), m ≤ 4 * d →
          Summable (fun ω : Fin 2 → ℤ ↦ |(ω i : ℝ)| ^ m * ‖fHat ω‖)) ∧
        IsBoundedMomentDist C d ρ ∧
        (∀ (hf_ne : ∀ ω, fHat ω ≠ 0) (hf_sum : Summable (fun ω ↦ ‖fHat ω‖)),
          ρ = optimalSamplingPMF fHat hf_ne hf_sum ∧
            IsBoundedMomentDist C d (optimalSamplingPMF fHat hf_ne hf_sum)) ∧
        Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3) ∧
        (∫ ε : EuclideanSpace ℝ (Fin 2), ε ∂μEps = 0) ∧
        Integrable (fun ε : EuclideanSpace ℝ (Fin 2) ↦ ‖ε‖ ^ 2) μEps ∧
        (∫ ε : EuclideanSpace ℝ (Fin 2), ‖ε‖ ^ 2 ∂μEps = σ ^ 2) ∧
        ∀ C_bar : ℝ, ∃ K : ℕ, K ≠ 0 ∧
          (1 + lam * C_bar) / ((2 * Real.pi) ^ 2 * (K : ℝ)) *
              Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) + σ ^ 2 -
            (K : ℝ)⁻¹ * ∫ x, ‖fourierSeriesTarget fHat x‖ ^ 2 ∂μX <
          ∫ ωs : Fin K → (Fin 2 → ℤ), (⨅ β : Fin K → EuclideanSpace ℂ (Fin 2),
            expectedLossCond μX μEps L lam fHat (latToVec ∘ ωs) β)
            ∂(Measure.pi fun _ : Fin K ↦ ρ.toMeasure) := by
  let ρOpt := optimalSamplingPMF witnessFHat witnessFHat_ne_zero summable_norm_witnessFHat
  refine ⟨1, 3000000, 1, 0, divDiffOp, witnessFHat, ρOpt, uniformSquareMeasure, Measure.dirac 0,
    instIsProbabilityMeasureUniformSquare, inferInstance, by norm_num, by norm_num,
    optimalSamplingPMF_pos _ _ _, witnessFHat_ne_zero, summable_norm_witnessFHat,
    fun i m hm ↦ (summable_pow_norm_witnessFHat i m (by omega)).1,
    isBoundedMomentDist_witnessFHat, fun _ _ ↦ ⟨rfl, isBoundedMomentDist_witnessFHat⟩,
    summable_fourthRatio_optimal _ _ _, by rw [integral_dirac], integrable_dirac (by simp),
    by rw [integral_dirac]; simp, fun C_bar ↦ ?_⟩
  let Q := ∫ ω : Z2, ‖witnessFHat ω‖ ^ 4 / (ρOpt ω).toReal ^ 4 ∂ρOpt.toMeasure
  let M : ℝ := |1 + 1 * C_bar| / (2 * Real.pi) ^ 2 * Real.sqrt Q
  obtain ⟨K, hKgt⟩ := exists_nat_gt (M * (32 * Real.pi ^ 2) + 1)
  have hM0 : 0 ≤ M := by positivity
  have hpi32 : 0 < 32 * Real.pi ^ 2 := by positivity
  have hK1 : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (by nlinarith) hKgt
  have hK0 : K ≠ 0 := by rintro rfl; norm_num at hK1
  refine ⟨K, hK0, ?_⟩
  have hinf_lb (ωs : Fin K → Z2) : (32 * Real.pi ^ 2)⁻¹ ≤ ⨅ β : Fin K → C2,
      expectedLossCond uniformSquareMeasure (Measure.dirac 0) divDiffOp 1 witnessFHat
        (latToVec ∘ ωs) β := by
    have : Nonempty (Fin K → C2) := ⟨0⟩
    exact le_ciInf fun β ↦ witness_expectedLossCond_ge ωs β
  let B0 : ℝ := ((2 * Real.pi)⁻¹ * ∑' ω : Z2, ‖witnessFHat ω‖) ^ 2
  have hinf_int : Integrable (fun ωs : Fin K → Z2 ↦ ⨅ β : Fin K → C2,
      expectedLossCond uniformSquareMeasure (Measure.dirac 0) divDiffOp 1 witnessFHat
        (latToVec ∘ ωs) β) (Measure.pi fun _ : Fin K ↦ ρOpt.toMeasure) := by
    refine Integrable.of_bound aesm_disc B0 (Filter.Eventually.of_forall fun ωs ↦ ?_)
    have hbdd : BddBelow (Set.range (fun β : Fin K → C2 ↦ expectedLossCond uniformSquareMeasure
        (Measure.dirac 0) divDiffOp 1 witnessFHat (latToVec ∘ ωs) β)) :=
      ⟨0, by rintro _ ⟨β, rfl⟩; exact expectedLossCond_nonneg _ _ _ zero_le_one _ _ _⟩
    have h0_nn : 0 ≤ ⨅ β : Fin K → C2, expectedLossCond uniformSquareMeasure
        (Measure.dirac 0) divDiffOp 1 witnessFHat (latToVec ∘ ωs) β :=
      le_ciInf fun β ↦ expectedLossCond_nonneg _ _ _ zero_le_one _ _ _
    have h0_le : ⨅ β : Fin K → C2, expectedLossCond uniformSquareMeasure
        (Measure.dirac 0) divDiffOp 1 witnessFHat (latToVec ∘ ωs) β ≤ B0 := by
      refine (ciInf_le hbdd 0).trans ?_
      rw [expectedLossCond_def]
      have h0_ffe : fourierFeatureEval (latToVec ∘ ωs) 0 = 0 :=
        funext (fourierFeatureEval_zero _)
      have h0_pen : diffOpL2NormSq divDiffOp (fourierFeatureEval (latToVec ∘ ωs) 0) = 0 := by
        rw [h0_ffe, diffOpL2NormSq_zero]
      have hprod_eq : ∫ p : R2 × R2, (‖fourierFeatureEval (latToVec ∘ ωs) 0 p.1 -
          (fourierSeriesTarget witnessFHat p.1 + realToComplexVec p.2)‖ ^ 2 +
          1 * diffOpL2NormSq divDiffOp (fourierFeatureEval (latToVec ∘ ωs) 0))
          ∂(uniformSquareMeasure.prod (Measure.dirac 0)) =
          ∫ x : R2, ‖fourierSeriesTarget witnessFHat x‖ ^ 2 ∂uniformSquareMeasure := by
        simp_rw [fourierFeatureEval_zero (latToVec ∘ ωs), h0_pen, zero_sub, norm_neg,
          mul_zero, add_zero]
        have hF0_int : Integrable (fun p : R2 × R2 ↦
            ‖fourierSeriesTarget witnessFHat p.1 + realToComplexVec p.2‖ ^ 2)
            (uniformSquareMeasure.prod (Measure.dirac 0)) := by
          have hmaj : Integrable (fun p : R2 × R2 ↦ 2 * B0 + 2 * ‖p.2‖ ^ 2)
              (uniformSquareMeasure.prod (Measure.dirac 0)) :=
            (integrable_const _).add (((integrable_dirac (a := (0 : R2))
              (f := fun ε : R2 ↦ ‖ε‖ ^ 2) (by simp)).comp_snd uniformSquareMeasure).const_mul 2)
          have hrc : Continuous realToComplexVec := by
            simp_rw [funext realToComplexVec_def]; continuity
          have hcont0 : Continuous (fun p : R2 × R2 ↦
              ‖fourierSeriesTarget witnessFHat p.1 + realToComplexVec p.2‖ ^ 2) :=
            Continuous.pow (Continuous.norm (((continuous_fourierSeriesTarget
              summable_norm_witnessFHat).comp continuous_fst).add (hrc.comp continuous_snd))) 2
          refine hmaj.mono' hcont0.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ⟨x, ε⟩ ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hn := norm_fourierSeriesTarget_le summable_norm_witnessFHat x
          have hr : ‖fourierSeriesTarget witnessFHat x + realToComplexVec ε‖ ≤
              Real.sqrt B0 + ‖ε‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ (norm_realToComplexVec ε).le)
            rwa [Real.sqrt_sq (by positivity)]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hr 2,
            Real.mul_self_sqrt (show 0 ≤ B0 by positivity),
            sq_nonneg (Real.sqrt B0 - ‖ε‖)]
        rw [integral_prod _ hF0_int]
        have hinner : (fun x : R2 ↦ ∫ ε : R2,
            ‖fourierSeriesTarget witnessFHat x + realToComplexVec ε‖ ^ 2
            ∂Measure.dirac 0) = fun x : R2 ↦ ‖fourierSeriesTarget witnessFHat x‖ ^ 2 := by
          ext x
          rw [integral_dirac _ 0, realToComplexVec_zero, add_zero]
        rw [hinner]
      rw [hprod_eq]
      have htf_int : Integrable (fun x : R2 ↦ ‖fourierSeriesTarget witnessFHat x‖ ^ 2)
          uniformSquareMeasure := Integrable.of_bound
        ((continuous_fourierSeriesTarget summable_norm_witnessFHat).norm.pow
          2).aestronglyMeasurable
        B0 (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
          (pow_le_pow_left₀ (norm_nonneg _)
            (norm_fourierSeriesTarget_le summable_norm_witnessFHat x) 2))
      calc ∫ x : R2, ‖fourierSeriesTarget witnessFHat x‖ ^ 2 ∂uniformSquareMeasure
          ≤ ∫ _ : R2, B0 ∂uniformSquareMeasure :=
            integral_mono htf_int (integrable_const B0) fun x ↦
              pow_le_pow_left₀ (norm_nonneg _)
                (norm_fourierSeriesTarget_le summable_norm_witnessFHat x) 2
        _ = B0 := by simp
    rw [Real.norm_of_nonneg h0_nn]
    exact h0_le
  have hlhs : (32 * Real.pi ^ 2)⁻¹ ≤ ∫ ωs : Fin K → Z2, (⨅ β : Fin K → C2,
      expectedLossCond uniformSquareMeasure (Measure.dirac 0) divDiffOp 1 witnessFHat
        (latToVec ∘ ωs) β) ∂(Measure.pi fun _ : Fin K ↦ ρOpt.toMeasure) := by
    have hc : (32 * Real.pi ^ 2)⁻¹ = ∫ _ : Fin K → Z2, (32 * Real.pi ^ 2)⁻¹
        ∂(Measure.pi fun _ : Fin K ↦ ρOpt.toMeasure) := by simp
    rw [hc]
    exact integral_mono (integrable_const _) hinf_int hinf_lb
  have hrhs_le : (1 + 1 * C_bar) / ((2 * Real.pi) ^ 2 * (K : ℝ)) * Real.sqrt Q + 0 ^ 2 -
      (K : ℝ)⁻¹ * ∫ x, ‖fourierSeriesTarget witnessFHat x‖ ^ 2 ∂uniformSquareMeasure ≤
      M / (K : ℝ) := by
    have hint_nn : 0 ≤ (K : ℝ)⁻¹ *
        ∫ x, ‖fourierSeriesTarget witnessFHat x‖ ^ 2 ∂uniformSquareMeasure :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h1 : (1 + 1 * C_bar) / ((2 * Real.pi) ^ 2 * (K : ℝ)) * Real.sqrt Q ≤ M / (K : ℝ) := by
      rw [show (1 + 1 * C_bar) / ((2 * Real.pi) ^ 2 * (K : ℝ)) * Real.sqrt Q =
          ((1 + 1 * C_bar) / (2 * Real.pi) ^ 2 * Real.sqrt Q) / (K : ℝ) by ring,
        show M / (K : ℝ) = (|1 + 1 * C_bar| / (2 * Real.pi) ^ 2 * Real.sqrt Q) / (K : ℝ) by rfl]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) (Real.sqrt_nonneg _))
        (by positivity)
    linarith
  have hMK : M / (K : ℝ) < (32 * Real.pi ^ 2)⁻¹ := by
    rw [div_lt_iff₀ (by linarith)]
    calc M < M + (32 * Real.pi ^ 2)⁻¹ := lt_add_of_pos_right _ (by positivity)
      _ = (M * (32 * Real.pi ^ 2) + 1) * (32 * Real.pi ^ 2)⁻¹ := by
          field_simp [hpi32.ne']
      _ < (K : ℝ) * (32 * Real.pi ^ 2)⁻¹ :=
          mul_lt_mul_of_pos_right hKgt (by positivity)
      _ = (32 * Real.pi ^ 2)⁻¹ * (K : ℝ) := mul_comm _ _
  exact lt_of_le_of_lt hrhs_le (lt_of_lt_of_le hMK hlhs)

end JointWitnessesAndCounterexamples

end Papers.arxiv_2102_02365
