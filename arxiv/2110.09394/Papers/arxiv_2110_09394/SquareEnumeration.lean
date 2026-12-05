module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2110_09394.ChambersAvronKreft
public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import Papers.arxiv_2110_09394.HofstadterMatrix
public import Papers.arxiv_2110_09394.LatticeWalks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_09394.ExclusionCluster
import Papers.arxiv_2110_09394.ExclusionClusterDet
import Papers.arxiv_2110_09394.ExclusionTraceBridge
import Papers.arxiv_2110_09394.ModularDeformation
import Papers.arxiv_2110_09394.PalindromicSymmetry
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Square-Lattice Quantum Trace Proportionality and Algebraic Area Enumeration (``)

Formalization of the square-lattice trace-to-cluster proportionality
(`OuvryPolychronakos.tex:306-347`), the exact algebraic binomial area enumeration formula
`` (`OuvryPolychronakos.tex:350-356`), concrete small-length evaluations, and the
square-lattice palindromic mirror-folding corollary (`OuvryPolychronakos.tex:646`) from
Ouvry--Polychronakos (*Signed area enumeration for lattice walks*, `arXiv:2110.09394v3`), proved
under standard Lean axioms:

* `kreftZ_two_eq_zero_of_div_two_lt_of_last_zero`,
  `openExclusionMatrix_two_charpolyRev_of_last_zero`, `hofstadterMatrix_charpolyRev`,
  `hofstadterMatrix_pow_trace_eq`, `hofstadterMatrix_pow_trace_eq_of_two_mul_lt`,
  `hofstadterQuantumTrace_eq_clusterCoeffB`,
  `hofstadterQuantumTrace_eq_inv_q_mul_trace_of_two_mul_lt`,
  `hofstadterQuantumTrace_eq_posCompositions`, and
  `hofstadterQuantumTrace_eq_posCompositions_product`: identification of `Tr(H_q^{2n})` with
  `(2n / q) b(n)` and its positive-composition expansion for `1 ≤ n < q` and
  `Nat.Coprime p.natAbs q`, pointwise equality `Tr(H_q^{2n}) = q^{-1} tr(H_q(kx, ky)^{2n})`
  when `2 * n < q` (`OuvryPolychronakos.tex:312`), the `n < q` pointwise refutation witness
  (`hofstadterQuantumTrace_ne_inv_q_mul_trace_witness`), and sharpness witnesses at `q = 2`
  (`n = 1` pointwise and `n = 2` integrated).
* `intChoose`, `squareEnumSum`, `squareAreaCount_even_eq_coco`, and
  `squareAreaCount_even_eq_coco_product`: exact binomial formula `` for
  `squareAreaCount (2 * n) A` for all `n ≥ 1` and `A : ℤ`, verified explicitly at lengths `2`, `4`,
  and `6`.
* `hofstadterSpectralFn_self_zero`, `hofstadterSpectralFn_sub`,
  `clusterCoeffB_hofstadter_eq_folded`, and `hofstadterQuantumTrace_eq_folded`: palindromic
  mirror-folding symmetry for the square-lattice spectral function and quantum trace.
-/

public section

namespace Papers.arxiv_2110_09394

open Finset

/-! ### 1. Quantum trace proportionality to `b(n)` (`OuvryPolychronakos.tex:306-347`) -/

private theorem gSpacedTuples_lower_bound_two {q m : ℕ} {a : Fin m → ℕ}
    (ha : a ∈ gSpacedTuples 2 q m) : ∀ i : Fin m, 1 + 2 * i.val ≤ a i := by
  rw [mem_gSpacedTuples_iff] at ha
  intro ⟨k, hk⟩
  induction k with
  | zero => simp [(ha.1 ⟨0, hk⟩).1]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := ha.2 ⟨k, by omega⟩ hk
    dsimp only at h1 h2 ⊢
    omega

/-- When `s q = 0` and `q / 2 < m`, every `2`-spaced `m`-tuple in `{1, ..., q}` (if any) must end
at `q`, forcing `kreftZ 2 s q m = 0`. -/
theorem kreftZ_two_eq_zero_of_div_two_lt_of_last_zero {R : Type*} [CommSemiring R]
    (s : ℕ → R) {q m : ℕ} (hsq : s q = 0) (hm : q / 2 < m) :
    kreftZ 2 s q m = 0 := by
  rw [kreftZ_def]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have hlb := gSpacedTuples_lower_bound_two ha ⟨m - 1, by omega⟩
  have hub := ((mem_gSpacedTuples_iff.mp ha).1 ⟨m - 1, by omega⟩).2
  have haLast : a ⟨m - 1, by omega⟩ = q := by
    dsimp only at hlb
    omega
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨m - 1, by omega⟩) (by rw [haLast, hsq])

/-- When `s q = 0`, `(openExclusionMatrix 2 s q).charpolyRev` truncates to degree `≤ 2 * (q / 2)`.
-/
theorem openExclusionMatrix_two_charpolyRev_of_last_zero {R : Type*} [CommRing R]
    (s : ℕ → R) {q : ℕ} (hsq : s q = 0) :
    (openExclusionMatrix 2 s q).charpolyRev =
      ∑ m ∈ Finset.range (q / 2 + 1),
        Polynomial.C ((-1 : R) ^ m * kreftZ 2 s q m) * Polynomial.X ^ (2 * m) := by
  rw [openExclusionMatrix_charpolyRev (by decide : 2 ≤ 2) s q]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot ↦ ?_
  simp only [Finset.mem_range] at hm hnot
  rw [kreftZ_two_eq_zero_of_div_two_lt_of_last_zero s hsq (by omega), mul_zero, map_zero, zero_mul]

/-- The Hofstadter spectral function vanishes at `k = q` (`1 ≤ q`). -/
theorem hofstadterSpectralFn_self_zero (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    hofstadterSpectralFn p q q = 0 := by
  rw [hofstadterSpectralFn_def]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi * (q : ℝ) * (p : ℝ) / (q : ℝ) = (p : ℝ) * Real.pi := by field_simp
  rw [harg, Real.sin_int_mul_pi]
  ring

/-- Palindromic symmetry `s_{q - k} = s_k` of the Hofstadter spectral function (`1 ≤ q`, `k ≤ q`).
-/
theorem hofstadterSpectralFn_sub (p : ℤ) {q k : ℕ} (hq : 1 ≤ q) (hk : k ≤ q) :
    hofstadterSpectralFn p q (q - k) = hofstadterSpectralFn p q k := by
  rw [hofstadterSpectralFn_def, hofstadterSpectralFn_def]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg :
      Real.pi * ((q - k : ℕ) : ℝ) * (p : ℝ) / (q : ℝ) =
        (p : ℝ) * Real.pi - Real.pi * (k : ℝ) * (p : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub hk]
    field_simp
  rw [harg, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub, neg_sq, mul_pow]
  have hcos : Real.cos ((p : ℝ) * Real.pi) ^ 2 = 1 := by
    have hsq := Real.sin_sq_add_cos_sq ((p : ℝ) * Real.pi)
    rw [Real.sin_int_mul_pi] at hsq
    linarith
  rw [hcos, one_mul]

private theorem eval_charpolyRev_eq_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (z : R) :
    M.charpolyRev.eval z = (1 - z • M).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, RingHom.mapMatrix_apply]
  all_goals ring

/-- Reversed characteristic polynomial of `hofstadterMatrix p q kx ky` for `1 ≤ q` and
`Nat.Coprime p.natAbs q`, relating it directly to `openExclusionMatrix 2`. -/
theorem hofstadterMatrix_charpolyRev (p : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (kx ky : ℝ) :
    (hofstadterMatrix p q kx ky).charpolyRev =
      (openExclusionMatrix 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q).charpolyRev -
        Polynomial.C (2 * (Complex.cos (q * kx) + Complex.cos (q * ky))) * Polynomial.X ^ q := by
  have hsq : (hofstadterSpectralFn p q q : ℂ) = 0 := by
    rw [hofstadterSpectralFn_self_zero p hq, Complex.ofReal_zero]
  rw [openExclusionMatrix_two_charpolyRev_of_last_zero _ hsq]
  refine Polynomial.funext fun z ↦ ?_
  rw [eval_charpolyRev_eq_det, det_one_sub_smul_hofstadterMatrix p hq hcop kx ky z,
    ← Polynomial.coe_evalRingHom, map_sub, map_sum]
  simp [Polynomial.coe_evalRingHom]

private theorem coeff_X_pow_mul_eq_zero_of_lt {A : Type*} [CommSemiring A] (q : ℕ)
    (P : PowerSeries A) {j : ℕ} (hj : j < q) :
    PowerSeries.coeff j (PowerSeries.X ^ q * P) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hp1 : p.1 ≠ q := by omega
  rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim), zero_mul]

private theorem coeff_logOf_one_sub_X_pow_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    {q : ℕ} (hq : 1 ≤ q) (P : PowerSeries A) :
    ∀ m, 1 ≤ m → m < 2 * q →
      PowerSeries.coeff m (PowerSeries.logOf (1 - PowerSeries.X ^ q * P)) =
        -PowerSeries.coeff m (PowerSeries.X ^ q * P) := by
  let W : PowerSeries A := PowerSeries.X ^ q * P
  let F : PowerSeries A := 1 - W
  have hW_lt : ∀ j, j < q → PowerSeries.coeff j W = 0 :=
    fun j hj ↦ coeff_X_pow_mul_eq_zero_of_lt q P hj
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    change PowerSeries.coeff 0 (1 - W) = 1
    rw [map_sub, PowerSeries.coeff_one, hW_lt 0 (by omega)]
    simp
  have hlogDeriv := PowerSeries.logDeriv_mul F hF0
  have hdF : PowerSeries.derivative F = -PowerSeries.derivative W := by
    change PowerSeries.derivative (1 - W) = -PowerSeries.derivative W
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hm2
    have hcoeff := congrArg (PowerSeries.coeff (m - 1)) hlogDeriv
    rw [hdF, map_neg, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      show m - 1 + 1 = m by omega] at hcoeff
    have hsum :
        (∑ p ∈ Finset.antidiagonal (m - 1),
            PowerSeries.coeff p.1 (PowerSeries.logDeriv F) * PowerSeries.coeff p.2 F) =
          PowerSeries.coeff (m - 1) (PowerSeries.logDeriv F) := by
      rw [Finset.sum_eq_single (m - 1, 0)]
      · simp only [PowerSeries.coeff_zero_eq_constantCoeff, hF0, mul_one]
      · intro p hp hpne
        rw [Finset.mem_antidiagonal] at hp
        have hp2_pos : 1 ≤ p.2 := by
          rcases p with ⟨a, b⟩
          by_contra hb
          have hb0 : b = 0 := by omega
          subst hb0
          exact hpne (Prod.ext (by omega) rfl)
        by_cases hp2_lt : p.2 < q
        · have hFp2 : PowerSeries.coeff p.2 F = 0 := by
            change PowerSeries.coeff p.2 (1 - W) = 0
            rw [map_sub, PowerSeries.coeff_one,
              ite_eq_right_iff.mpr (fun h ↦ by omega), hW_lt p.2 hp2_lt, sub_self]
          rw [hFp2, mul_zero]
        · have hp1_lt : p.1 + 1 < q := by omega
          have hp1_lt_m : p.1 + 1 < m := by omega
          rw [PowerSeries.coeff_logDeriv, ih (p.1 + 1) hp1_lt_m (by omega) (by omega),
            hW_lt (p.1 + 1) hp1_lt, neg_zero, zero_mul, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero (m - 1))) hmem
    rw [hsum, PowerSeries.coeff_logDeriv, show m - 1 + 1 = m by omega] at hcoeff
    have hcast : (((m - 1 : ℕ) : A) + 1) = (m : A) := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm1]
    rw [hcast] at hcoeff
    have hmul : (m : A) * PowerSeries.coeff m (PowerSeries.logOf F) =
        (m : A) * (-PowerSeries.coeff m W) := by
      linear_combination hcoeff
    have hscale := congrArg (fun z : A ↦ ((m : ℚ)⁻¹ • z)) hmul
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv : algebraMap ℚ A (m : ℚ)⁻¹ * (m : A) = 1 := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ hm0, map_one]
    simp only [Algebra.smul_def, ← mul_assoc, hinv, one_mul] at hscale
    exact hscale

private theorem hofstadterMatrix_pow_trace_eq_explicit (p : ℤ) {q n : ℕ} (hn : 1 ≤ n)
    (hnq : n < q) (hcop : Nat.Coprime p.natAbs q) :
    ∃ Einv : PowerSeries ℂ, ∀ kx ky : ℝ,
      (hofstadterMatrix p q kx ky ^ (2 * n)).trace =
        (2 * (n : ℂ)) *
            clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q n +
          2 * (Complex.cos (q * kx) + Complex.cos (q * ky)) *
            ((2 * (n : ℂ)) * PowerSeries.coeff (2 * n) (PowerSeries.X ^ q * Einv)) := by
  have hq : 1 ≤ q := by omega
  let s : ℕ → ℂ := fun k ↦ (hofstadterSpectralFn p q k : ℂ)
  let E : PowerSeries ℂ := (openExclusionMatrix 2 s q).charpolyRev.toPowerSeries
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    rw [Polynomial.constantCoeff_coe, Matrix.coeff_charpolyRev_zero]
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hE0]; exact isUnit_one)
  let Einv : PowerSeries ℂ := (u⁻¹ : (PowerSeries ℂ)ˣ)
  have hEEinv : E * Einv = 1 := by
    change E * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1
    rw [← hu, Units.mul_inv]
  refine ⟨Einv, fun kx ky ↦ ?_⟩
  let c : ℂ := 2 * (Complex.cos (q * kx) + Complex.cos (q * ky))
  have hpoly :
      (hofstadterMatrix p q kx ky).charpolyRev.toPowerSeries =
        E * (1 - PowerSeries.X ^ q * (PowerSeries.C c * Einv)) := by
    have hch := hofstadterMatrix_charpolyRev p hq hcop kx ky
    have hps := congrArg Polynomial.toPowerSeries hch
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X] at hps
    rw [hps]
    calc
      E - PowerSeries.C c * PowerSeries.X ^ q
          = E - PowerSeries.C c * PowerSeries.X ^ q * (E * Einv) := by rw [hEEinv, mul_one]
      _ = E * (1 - PowerSeries.X ^ q * (PowerSeries.C c * Einv)) := by ring
  have hfac0 :
      PowerSeries.constantCoeff (1 - PowerSeries.X ^ q * (PowerSeries.C c * Einv)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, PowerSeries.coeff_one,
      coeff_X_pow_mul_eq_zero_of_lt q _ (by omega)]
    simp
  have hlog := congrArg PowerSeries.logOf hpoly
  rw [PowerSeries.logOf_mul hE0 hfac0, logOf_charpolyRev, logOf_charpolyRev] at hlog
  have hcoeff := congrArg (PowerSeries.coeff (2 * n)) hlog
  have h2n0 : 2 * n ≠ 0 := by omega
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ite_eq_right_iff.mpr (fun h ↦ (h2n0 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (h2n0 h).elim),
    coeff_logOf_one_sub_X_pow_mul hq _ (2 * n) (by omega) (by omega)] at hcoeff
  have hXcomm :
      PowerSeries.X ^ q * (PowerSeries.C c * Einv) =
        PowerSeries.C c * (PowerSeries.X ^ q * Einv) := by ring
  rw [hXcomm, PowerSeries.coeff_C_mul] at hcoeff
  have hscale := congrArg (fun z : ℂ ↦ -(((2 * n : ℕ) : ℚ) • z)) hcoeff
  have hinv : ((2 * n : ℕ) : ℚ) * ((2 * n : ℕ) : ℚ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h2n0)
  simp only [smul_neg, neg_neg, smul_smul, hinv, one_smul, smul_add, neg_add] at hscale
  rw [trace_openExclusionMatrix_pow (by decide : 2 ≤ 2) s q hn] at hscale
  rw [hscale, Algebra.smul_def, map_natCast]
  dsimp only [s, c]
  push_cast
  ring

/-- Pointwise trace formula (`OuvryPolychronakos.tex:306-321`): for `1 ≤ n < q` and
`Nat.Coprime p.natAbs q`, there exists `α : ℂ` independent of `kx, ky` such that for all
`kx, ky : ℝ`, `Tr(H_q(kx, ky)^{2n}) = 2n b(n) + 2 (cos(q kx) + cos(q ky)) α`. -/
theorem hofstadterMatrix_pow_trace_eq (p : ℤ) {q n : ℕ} (hn : 1 ≤ n) (hnq : n < q)
    (hcop : Nat.Coprime p.natAbs q) :
    ∃ α : ℂ, ∀ kx ky : ℝ,
      (hofstadterMatrix p q kx ky ^ (2 * n)).trace =
        (2 * (n : ℂ)) * clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q n +
          2 * (Complex.cos (q * kx) + Complex.cos (q * ky)) * α := by
  obtain ⟨Einv, hEinv⟩ := hofstadterMatrix_pow_trace_eq_explicit p hn hnq hcop
  exact ⟨(2 * (n : ℂ)) * PowerSeries.coeff (2 * n) (PowerSeries.X ^ q * Einv), hEinv⟩

/-- **Sharp `2 * n < q` pointwise trace identity (`OuvryPolychronakos.tex:312-321`)**: when
`1 ≤ n`, `2 * n < q`, and `Nat.Coprime p.natAbs q`, the `cos(q kx) + cos(q ky)` remainder vanishes
identically, giving `Tr(H_q(kx, ky)^{2n}) = 2n b(n)` for all `kx, ky : ℝ`. -/
theorem hofstadterMatrix_pow_trace_eq_of_two_mul_lt (p : ℤ) {q n : ℕ} (hn : 1 ≤ n)
    (h2n : 2 * n < q) (hcop : Nat.Coprime p.natAbs q) (kx ky : ℝ) :
    (hofstadterMatrix p q kx ky ^ (2 * n)).trace =
      (2 * (n : ℂ)) * clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q n := by
  obtain ⟨Einv, hEinv⟩ := hofstadterMatrix_pow_trace_eq_explicit p hn (by omega) hcop
  rw [hEinv kx ky, coeff_X_pow_mul_eq_zero_of_lt q Einv h2n, mul_zero, mul_zero, add_zero]

private theorem integral_complex_cos_nat_mul {q : ℕ} (hq : 1 ≤ q) :
    ∫ t in (-Real.pi)..Real.pi, Complex.cos ((q : ℂ) * (t : ℂ)) = 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_cos_mul_complex hq0]
  have h1 : Complex.sin ((q : ℂ) * (Real.pi : ℂ)) = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
      Real.sin_nat_mul_pi, Complex.ofReal_zero]
  have h2 : Complex.sin ((q : ℂ) * ((-Real.pi : ℝ) : ℂ)) = 0 := by
    rw [Complex.ofReal_neg, mul_neg, Complex.sin_neg, h1, neg_zero]
  rw [h1, h2]
  ring

/-- **Quantum trace proportionality to `b(n)` (`OuvryPolychronakos.tex:319-321`)**: for all `p : ℤ`,
`1 ≤ n < q`, and `Nat.Coprime p.natAbs q`,
`hofstadterQuantumTrace p q (2 * n) = (2 * n) / q * clusterCoeffB 2 s q n`. -/
theorem hofstadterQuantumTrace_eq_clusterCoeffB (p : ℤ) {q n : ℕ} (hn : 1 ≤ n) (hnq : n < q)
    (hcop : Nat.Coprime p.natAbs q) :
    hofstadterQuantumTrace p q (2 * n) =
      (2 * (n : ℂ)) / (q : ℂ) *
        clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q n := by
  have hq : 1 ≤ q := by omega
  obtain ⟨α, htr⟩ := hofstadterMatrix_pow_trace_eq p hn hnq hcop
  let C₀ : ℂ :=
    (2 * (n : ℂ)) * clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q n
  rw [hofstadterQuantumTrace_eq_integral_trace]
  have hint_y (kx : ℝ) :
      (∫ ky in (-Real.pi)..Real.pi, (hofstadterMatrix p q kx ky ^ (2 * n)).trace) =
        (2 * (Real.pi : ℂ)) * (C₀ + 2 * Complex.cos ((q : ℂ) * (kx : ℂ)) * α) := by
    have hfun :
        (fun ky : ℝ ↦ (hofstadterMatrix p q kx ky ^ (2 * n)).trace) =
          fun ky : ℝ ↦
            (C₀ + 2 * Complex.cos ((q : ℂ) * (kx : ℂ)) * α) +
              (2 * α) * Complex.cos ((q : ℂ) * (ky : ℂ)) := by
      ext ky
      rw [htr kx ky]
      dsimp only [C₀]
      ring
    rw [hfun, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_complex_cos_nat_mul hq, mul_zero, add_zero, Complex.real_smul]
      push_cast
      ring
    · exact intervalIntegrable_const
    · exact (continuous_const.mul (Complex.continuous_cos.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hint_x :
      (∫ kx in (-Real.pi)..Real.pi,
          ∫ ky in (-Real.pi)..Real.pi, (hofstadterMatrix p q kx ky ^ (2 * n)).trace) =
        (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) * C₀ := by
    simp_rw [hint_y]
    rw [intervalIntegral.integral_const_mul]
    have hfun :
        (fun kx : ℝ ↦ C₀ + 2 * Complex.cos ((q : ℂ) * (kx : ℂ)) * α) =
          fun kx : ℝ ↦ C₀ + (2 * α) * Complex.cos ((q : ℂ) * (kx : ℂ)) := by
      ext kx; ring
    rw [hfun, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_complex_cos_nat_mul hq, mul_zero, add_zero, Complex.real_smul]
      push_cast
      ring
    · exact intervalIntegrable_const
    · exact (continuous_const.mul (Complex.continuous_cos.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  rw [hint_x]
  have hpi0 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [C₀]
  field_simp

/-- **Sharp `2 * n < q` pointwise quantum-trace identity (`OuvryPolychronakos.tex:312`)**:
for `1 ≤ q`, `2 * n < q`, `Nat.Coprime p.natAbs q`, and any `kx, ky : ℝ`,
`hofstadterQuantumTrace p q (2 * n) = q⁻¹ * (hofstadterMatrix p q kx ky ^ (2 * n)).trace`. -/
theorem hofstadterQuantumTrace_eq_inv_q_mul_trace_of_two_mul_lt (p : ℤ) {q n : ℕ} (hq : 1 ≤ q)
    (h2n : 2 * n < q) (hcop : Nat.Coprime p.natAbs q) (kx ky : ℝ) :
    hofstadterQuantumTrace p q (2 * n) =
      (q : ℂ)⁻¹ * (hofstadterMatrix p q kx ky ^ (2 * n)).trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [mul_zero, hofstadterQuantumTrace_zero p hq, pow_zero, Matrix.trace_one,
      Fintype.card_fin]
    exact (inv_mul_cancel₀ hq0).symm
  · rw [hofstadterQuantumTrace_eq_clusterCoeffB p hn (by omega) hcop,
      hofstadterMatrix_pow_trace_eq_of_two_mul_lt p hn h2n hcop kx ky, div_eq_mul_inv]
    ring

/-- **Composition-expanded quantum trace (`OuvryPolychronakos.tex:345-347`)**: for `1 ≤ n < q` and
`Nat.Coprime p.natAbs q`, `hofstadterQuantumTrace p q (2 * n)` equals `2n` times the sum over
positive compositions of `n` of `c(l) / q` times the trigonometric single sum. -/
theorem hofstadterQuantumTrace_eq_posCompositions (p : ℤ) {q n : ℕ} (hn : 1 ≤ n) (hnq : n < q)
    (hcop : Nat.Coprime p.natAbs q) :
    hofstadterQuantumTrace p q (2 * n) =
      (2 * (n : ℂ)) *
        ∑ l ∈ Combinatorics.posCompositions n,
          (clusterCoeffC 2 l : ℂ) *
            ((q : ℂ)⁻¹ *
              ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
                ∏ r ∈ Finset.range l.length,
                  (hofstadterSpectralFn p q (k + r) : ℂ) ^ (l.getD r 0)) := by
  rw [hofstadterQuantumTrace_eq_clusterCoeffB p hn hnq hcop,
    clusterCoeffB_two (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q hn,
    div_eq_mul_inv, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [eq_ratCast]
  ring

/-- Explicit binomial-ratio product form of `hofstadterQuantumTrace_eq_posCompositions`
(`OuvryPolychronakos.tex:345-347, 333`). -/
theorem hofstadterQuantumTrace_eq_posCompositions_product (p : ℤ) {q n : ℕ} (hn : 1 ≤ n)
    (hnq : n < q) (hcop : Nat.Coprime p.natAbs q) :
    hofstadterQuantumTrace p q (2 * n) =
      (2 * (n : ℂ)) *
        ∑ l ∈ Combinatorics.posCompositions n,
          ((if l.length = 1 then (n : ℚ)⁻¹
            else
              ((((l.getD 0 0 + l.getD 1 0).choose (l.getD 0 0) : ℕ) : ℚ) /
                  ((l.getD 0 0 + l.getD 1 0 : ℕ) : ℚ)) *
                ∏ i ∈ Finset.Ico 1 (l.length - 1),
                  ((l.getD i 0 : ℚ) *
                    (((l.getD i 0 + l.getD (i + 1) 0).choose (l.getD i 0) : ℕ) : ℚ) /
                      ((l.getD i 0 + l.getD (i + 1) 0 : ℕ) : ℚ))) : ℂ) *
            ((q : ℂ)⁻¹ *
              ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
                ∏ r ∈ Finset.range l.length,
                  (hofstadterSpectralFn p q (k + r) : ℂ) ^ (l.getD r 0)) := by
  rw [hofstadterQuantumTrace_eq_posCompositions p hn hnq hcop]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [clusterCoeffC_two_of_mem_posCompositions hn hl]
  split_ifs <;> push_cast <;> rfl

private theorem hofstadterSpectralFn_one_two_one :
    (hofstadterSpectralFn 1 2 1 : ℂ) = 4 := by
  rw [hofstadterSpectralFn_apply_cast]
  have hQ : (hofstadterQ 1 2 : ℂ) = -1 := by
    rw [hofstadterQ_val,
      show 2 * Real.pi * Complex.I * (1 : ℤ) / (2 : ℕ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hQi : ((hofstadterQ 1 2 ^ (-(1 : ℕ) : ℤ) : ℂˣ) : ℂ) = -1 := by
    rw [Nat.cast_one, _root_.zpow_neg_one, Units.val_inv_eq_inv_val, hQ, inv_neg, inv_one]
  simp only [pow_one, hQi, hQ]
  norm_num

private theorem hofstadterSpectralFn_one_two_two :
    (hofstadterSpectralFn 1 2 2 : ℂ) = 0 := by
  rw [hofstadterSpectralFn_self_zero 1 (by decide : 1 ≤ 2), Complex.ofReal_zero]

/-- **Sharpness witness (pointwise trace requires Brillouin-zone averaging)**: at `p = 1, q = 2,
n = 1, kx = 0, ky = 0`, `Tr(H_2(0, 0)^2) = 16 ≠ 8 = 2 * 1 * b(1)`. -/
theorem hofstadterMatrix_pointwise_trace_sharpness_witness :
    (hofstadterMatrix 1 2 0 0 ^ 2).trace = 16 ∧
      (2 * (1 : ℂ)) *
        clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 1 = 8 ∧
      (hofstadterMatrix 1 2 0 0 ^ 2).trace ≠
        (2 * (1 : ℂ)) *
          clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 1 := by
  have hM : hofstadterMatrix 1 2 0 0 = ![![(-2 : ℂ), 2], ![2, 2]] := by
    rw [hofstadterMatrix_two_of_odd odd_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have htr : (hofstadterMatrix 1 2 0 0 ^ 2).trace = 16 := by
    rw [sq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, hM]
    norm_num
  have hb1 : clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 1 = 4 := by
    rw [clusterCoeffB_two _ 2 le_rfl, Combinatorics.posCompositions_one, Finset.sum_singleton]
    have hc1 : clusterCoeffC 2 [1] = 1 := by
      simpa using clusterCoeffC_single (g := 2) (n := 1) (by decide) le_rfl
    have hIcc : Finset.Icc 1 (2 + 1 - [1].length) = {1, 2} := by decide
    rw [hc1, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [hofstadterSpectralFn_one_two_one, hofstadterSpectralFn_one_two_two]
  have hrhs :
      (2 * (1 : ℂ)) *
        clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 1 = 8 := by
    rw [hb1]; norm_num
  exact ⟨htr, hrhs, by rw [htr, hrhs]; norm_num⟩

/-- **Refutation witness (`OuvryPolychronakos.tex:312` pointwise identity requires `2 * n < q`)**:
at `p = 1, q = 2, n = 1, kx = 0, ky = 0`, the source hypothesis `n < q` (`1 < 2`) holds, yet
`hofstadterQuantumTrace 1 2 2 = 4 ≠ 8 = 2⁻¹ * Tr(H_2(0, 0)^2)`. -/
theorem hofstadterQuantumTrace_ne_inv_q_mul_trace_witness :
    1 < 2 ∧
      hofstadterQuantumTrace 1 2 2 = 4 ∧
      (2 : ℂ)⁻¹ * (hofstadterMatrix 1 2 0 0 ^ 2).trace = 8 ∧
      hofstadterQuantumTrace 1 2 2 ≠ (2 : ℂ)⁻¹ * (hofstadterMatrix 1 2 0 0 ^ 2).trace := by
  obtain ⟨htr, hb, _⟩ := hofstadterMatrix_pointwise_trace_sharpness_witness
  have hqtr : hofstadterQuantumTrace 1 2 2 = 4 := by
    have h := hofstadterQuantumTrace_eq_clusterCoeffB 1 (q := 2) (n := 1)
      le_rfl (by decide) (by decide)
    rw [show (2 * 1 : ℕ) = 2 from rfl] at h
    rw [h]
    have hmul :
        (2 * ((1 : ℕ) : ℂ)) / ((2 : ℕ) : ℂ) *
            clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 1 =
          (2 : ℂ)⁻¹ * ((2 * (1 : ℂ)) *
            clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 1) := by
      push_cast; ring
    rw [hmul, hb]
    norm_num
  have hhalf : (2 : ℂ)⁻¹ * (hofstadterMatrix 1 2 0 0 ^ 2).trace = 8 := by
    rw [htr]
    norm_num
  exact ⟨by decide, hqtr, hhalf, by rw [hqtr, hhalf]; norm_num⟩

/-- **Sharpness witness (`n < q` is necessary in `hofstadterQuantumTrace_eq_clusterCoeffB`)**: at
`p = 1, q = 2, n = 2`, `Tr(H_2^4) = 20 ≠ 16 = 4 / 2 * b(2)`. -/
theorem hofstadterQuantumTrace_eq_clusterCoeffB_sharpness_witness :
    hofstadterQuantumTrace 1 2 4 = 20 ∧
      (2 * (2 : ℂ)) / (2 : ℂ) *
        clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 2 = 16 ∧
      hofstadterQuantumTrace 1 2 4 ≠
        (2 * (2 : ℂ)) / (2 : ℂ) *
          clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 2 := by
  have hQ : (hofstadterQ 1 2 : ℂ) = -1 := by
    rw [hofstadterQ_val,
      show 2 * Real.pi * Complex.I * (1 : ℤ) / (2 : ℕ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hQinv : ((hofstadterQ 1 2 ^ (-1 : ℤ) : ℂˣ) : ℂ) = -1 := by
    rw [_root_.zpow_neg_one, Units.val_inv_eq_inv_val, hQ, inv_neg, inv_one]
  have htr : hofstadterQuantumTrace 1 2 4 = 20 := by
    rw [hofstadterQuantumTrace_eq_sum_squareAreaCount 1 (by decide : 1 ≤ 2) 4]
    have hIcc :
        Finset.Icc (-((4 ^ 2 / 16 : ℕ) : ℤ)) ((4 ^ 2 / 16 : ℕ) : ℤ) =
          ({-1, 0, 1} : Finset ℤ) := by
      decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      squareAreaCount_four_neg_one, squareAreaCount_four_zero, squareAreaCount_four_one,
      _root_.zpow_zero, _root_.zpow_one, Units.val_one, hQ, hQinv]
    norm_num
  have hb2 : clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 2 = 8 := by
    rw [clusterCoeffB_two _ 2 (by decide), Combinatorics.posCompositions_two,
      Finset.sum_pair (by decide : ([2] : List ℕ) ≠ [1, 1])]
    have hc2 : clusterCoeffC 2 [2] = (2 : ℚ)⁻¹ :=
      clusterCoeffC_single (g := 2) (n := 2) (by decide) (by decide)
    have hc11 : clusterCoeffC 2 [1, 1] = 1 := by
      rw [clusterCoeffC_two_of_mem_posCompositions (n := 2) (by decide)
        (by rw [Combinatorics.posCompositions_two]; simp)]
      norm_num
    have hIcc1 : Finset.Icc 1 (2 + 1 - ([2] : List ℕ).length) = {1, 2} := by decide
    have hIcc2 : Finset.Icc 1 (2 + 1 - ([1, 1] : List ℕ).length) = {1} := by decide
    rw [hc2, hc11, hIcc1, hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_singleton]
    simp [Finset.prod_range_succ, hofstadterSpectralFn_one_two_one,
      hofstadterSpectralFn_one_two_two]
    norm_num
  have hrhs :
      (2 * (2 : ℂ)) / (2 : ℂ) *
        clusterCoeffB 2 (fun k ↦ (hofstadterSpectralFn 1 2 k : ℂ)) 2 2 = 16 := by
    rw [hb2]; norm_num
  exact ⟨htr, hrhs, by rw [htr, hrhs]; norm_num⟩

/-! ### 2. Exact binomial enumeration `` (`OuvryPolychronakos.tex:350-356`) -/

/-- Integer-indexed binomial coefficient `m.choose k` vanishing for `k < 0` or `k > m`. -/
def intChoose (m : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then m.choose k.toNat else 0

/-- Definitional equation for `intChoose`. -/
theorem intChoose_def (m : ℕ) (k : ℤ) :
    intChoose m k = if 0 ≤ k then m.choose k.toNat else 0 := by
  rfl

/-- On nonnegative integers, `intChoose m k` agrees with `Nat.choose m k`. -/
@[simp]
theorem intChoose_ofNat (m k : ℕ) : intChoose m (k : ℤ) = m.choose k := by
  simp [intChoose_def]

/-- `intChoose m k` vanishes for `k < 0`. -/
@[simp]
theorem intChoose_neg (m : ℕ) {k : ℤ} (hk : k < 0) : intChoose m k = 0 := by
  rw [intChoose_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- `intChoose m k` vanishes for `m < k`. -/
@[simp]
theorem intChoose_of_lt (m : ℕ) {k : ℤ} (hk : (m : ℤ) < k) : intChoose m k = 0 := by
  rw [intChoose_def]
  split_ifs with h0
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- The explicit composition-and-binomial enumeration sum ``
(`OuvryPolychronakos.tex:350-356`) for closed square-lattice walks of even length `2 * n` enclosing
signed area `A`. -/
def squareEnumSum (n : ℕ) (A : ℤ) : ℚ :=
  (2 * (n : ℚ)) *
    ∑ l ∈ Combinatorics.posCompositions n,
      clusterCoeffC 2 l *
        ((∑ k ∈ Fintype.piFinset
            (fun r : Fin (l.length - 2) ↦ Finset.range (2 * l.getD (r.val + 2) 0 + 1)),
          (∏ r : Fin (l.length - 2), (2 * l.getD (r.val + 2) 0).choose (k r)) *
            intChoose (2 * l.getD 0 0)
              ((l.getD 0 0 : ℤ) + A +
                ∑ r : Fin (l.length - 2),
                  ((r.val + 1 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))) *
            intChoose (2 * l.getD 1 0)
              ((l.getD 1 0 : ℤ) - A -
                ∑ r : Fin (l.length - 2),
                  ((r.val + 2 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))) : ℕ) : ℚ)

/-- Definitional equation for `squareEnumSum`. -/
theorem squareEnumSum_def (n : ℕ) (A : ℤ) :
    squareEnumSum n A =
      (2 * (n : ℚ)) *
        ∑ l ∈ Combinatorics.posCompositions n,
          clusterCoeffC 2 l *
            ((∑ k ∈ Fintype.piFinset
                (fun r : Fin (l.length - 2) ↦ Finset.range (2 * l.getD (r.val + 2) 0 + 1)),
              (∏ r : Fin (l.length - 2), (2 * l.getD (r.val + 2) 0).choose (k r)) *
                intChoose (2 * l.getD 0 0)
                  ((l.getD 0 0 : ℤ) + A +
                    ∑ r : Fin (l.length - 2),
                      ((r.val + 1 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))) *
                intChoose (2 * l.getD 1 0)
                  ((l.getD 1 0 : ℤ) - A -
                    ∑ r : Fin (l.length - 2),
                      ((r.val + 2 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))) : ℕ) :
              ℚ) := by
  rfl

private noncomputable def laurentQRat : (LaurentPolynomial ℚ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

private theorem laurentQRat_zpow (A : ℤ) :
    ((laurentQRat ^ A : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) =
      LaurentPolynomial.T A := by
  rcases A with k | k
  · change ((laurentQRat ^ (k : ℕ) : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) =
      LaurentPolynomial.T k
    rw [Units.val_pow_eq_pow_val]
    change (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ^ k = LaurentPolynomial.T k
    rw [LaurentPolynomial.T_pow, mul_one]
  · change ((laurentQRat ^ (-((k + 1 : ℕ) : ℤ)) : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) =
      LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) ^ (k + 1) =
      LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ))
    rw [LaurentPolynomial.T_pow, mul_neg_one]

private theorem laurent_coeff_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (d : ℤ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  rw [AddMonoidAlgebra.coeff_sum]
  simp

private theorem prod_laurent_T {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (LaurentPolynomial.T (f i) : LaurentPolynomial R)) =
      LaurentPolynomial.T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← LaurentPolynomial.T_add]

private theorem sum_fin_max_two {M : Type*} [AddCommMonoid M] (L : ℕ)
    (f : Fin (max 2 L) → M) :
    ∑ r : Fin (max 2 L), f r =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        ∑ r : Fin (L - 2), f ⟨r.val + 2, by omega⟩ := by
  let e : Fin ((L - 2) + 2) ≃ Fin (max 2 L) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  refine congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg f (Fin.ext rfl)) (congrArg f (Fin.ext rfl)))
    (Finset.sum_congr rfl fun r _ ↦ congrArg f (Fin.ext (by simp [e])))

private theorem prod_fin_max_two {M : Type*} [CommMonoid M] (L : ℕ)
    (f : Fin (max 2 L) → M) :
    ∏ r : Fin (max 2 L), f r =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
        ∏ r : Fin (L - 2), f ⟨r.val + 2, by omega⟩ := by
  let e : Fin ((L - 2) + 2) ≃ Fin (max 2 L) := finCongr (by omega)
  rw [← Equiv.prod_comp e, Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg f (Fin.ext rfl)) (congrArg f (Fin.ext rfl)))
    (Finset.prod_congr rfl fun r _ ↦ congrArg f (Fin.ext (by simp [e])))

private noncomputable def sqLaurentS (r : ℕ) : LaurentPolynomial (LaurentPolynomial ℚ) :=
  laurentScaleQ laurentQRat (r : ℤ) (1 - LaurentPolynomial.T (-1)) *
    laurentScaleQ laurentQRat (r : ℤ) (1 - LaurentPolynomial.T 1)

private theorem sqLaurentS_eq_factor (r : ℕ) :
    sqLaurentS r =
      -(LaurentPolynomial.C (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T (-1)) *
        (1 - LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T 1) ^ 2 := by
  rw [sqLaurentS, map_sub, map_sub, map_one, laurentScaleQ_T, laurentScaleQ_T,
    mul_neg_one, mul_one, laurentQRat_zpow, laurentQRat_zpow]
  have hCT :
      (LaurentPolynomial.C (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T (-1)) *
        (LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T 1) = 1 := by
    calc
      (LaurentPolynomial.C (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T (-1)) *
          (LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
            LaurentPolynomial.T 1)
          = LaurentPolynomial.C
              ((LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
                LaurentPolynomial.T (r : ℤ)) *
              (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by
            rw [map_mul]; ring
      _ = LaurentPolynomial.C 1 * 1 := by
            rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; simp
      _ = 1 := by simp
  have haux :
      1 - LaurentPolynomial.C (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T (-1) =
        -(LaurentPolynomial.C (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
            LaurentPolynomial.T (-1)) *
          (1 - LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
            LaurentPolynomial.T 1) := by
    linear_combination -hCT
  rw [haux]
  ring

private theorem sqLaurentS_pow_eq_sum (r a : ℕ) :
    sqLaurentS r ^ a =
      ∑ k ∈ Finset.range (2 * a + 1),
        LaurentPolynomial.C
          ((-1 : LaurentPolynomial ℚ) ^ (a + k) *
            (((2 * a).choose k : ℕ) : LaurentPolynomial ℚ) *
            LaurentPolynomial.T ((r : ℤ) * ((k : ℤ) - (a : ℤ)))) *
          LaurentPolynomial.T ((k : ℤ) - (a : ℤ)) := by
  rw [sqLaurentS_eq_factor r]
  have hpow :
      (-(LaurentPolynomial.C (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
            LaurentPolynomial.T (-1)) *
          (1 - LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
            LaurentPolynomial.T 1) ^ 2) ^ a =
        (-1 : LaurentPolynomial (LaurentPolynomial ℚ)) ^ a *
          LaurentPolynomial.C (LaurentPolynomial.T (-((r : ℤ) * (a : ℤ)))) *
          LaurentPolynomial.T (-(a : ℤ)) *
          (-(LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
            LaurentPolynomial.T 1) + 1) ^ (2 * a) := by
    rw [mul_pow, ← pow_mul, mul_comm 2 a]
    have hneg :
        (-(LaurentPolynomial.C (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
            LaurentPolynomial.T (-1))) ^ a =
          (-1 : LaurentPolynomial (LaurentPolynomial ℚ)) ^ a *
            LaurentPolynomial.C (LaurentPolynomial.T (-((r : ℤ) * (a : ℤ)))) *
            LaurentPolynomial.T (-(a : ℤ)) := by
      rw [show -(LaurentPolynomial.C (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T (-1)) =
        (-1) * LaurentPolynomial.C (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T (-1) by ring,
        mul_pow, mul_pow, ← map_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
      congr 2
      · congr 2; ring
      · ring
    rw [hneg, show (1 - LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
      LaurentPolynomial.T 1) =
        -(LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T 1) + 1 by ring]
  rw [hpow, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one]
  have hterm :
      (-(LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
          LaurentPolynomial.T 1)) ^ k =
        (-1 : LaurentPolynomial (LaurentPolynomial ℚ)) ^ k *
          LaurentPolynomial.C (LaurentPolynomial.T ((r : ℤ) * (k : ℤ))) *
          LaurentPolynomial.T (k : ℤ) := by
    rw [show -(LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
        LaurentPolynomial.T 1) =
      (-1) * LaurentPolynomial.C (LaurentPolynomial.T (r : ℤ) : LaurentPolynomial ℚ) *
        LaurentPolynomial.T 1 by ring,
      mul_pow, mul_pow, ← map_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_one]
    congr 2; ring
  rw [hterm]
  have hC1 : (-1 : LaurentPolynomial (LaurentPolynomial ℚ)) ^ a *
      (-1 : LaurentPolynomial (LaurentPolynomial ℚ)) ^ k =
        LaurentPolynomial.C ((-1 : LaurentPolynomial ℚ) ^ (a + k)) := by
    rw [← pow_add, ← map_one LaurentPolynomial.C, ← map_neg, ← map_pow]
  have hCn : (((2 * a).choose k : ℕ) : LaurentPolynomial (LaurentPolynomial ℚ)) =
      LaurentPolynomial.C (((2 * a).choose k : ℕ) : LaurentPolynomial ℚ) := by
    rw [map_natCast]
  have hCT :
      LaurentPolynomial.C (LaurentPolynomial.T (-((r : ℤ) * (a : ℤ))) : LaurentPolynomial ℚ) *
          LaurentPolynomial.C (LaurentPolynomial.T ((r : ℤ) * (k : ℤ))) =
        LaurentPolynomial.C (LaurentPolynomial.T ((r : ℤ) * ((k : ℤ) - (a : ℤ)))) := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    congr 2; ring
  have hTT :
      (LaurentPolynomial.T (-(a : ℤ)) : LaurentPolynomial (LaurentPolynomial ℚ)) *
          LaurentPolynomial.T (k : ℤ) =
        LaurentPolynomial.T ((k : ℤ) - (a : ℤ)) := by
    rw [← LaurentPolynomial.T_add]; congr 1; ring
  calc
    (-1 : LaurentPolynomial (LaurentPolynomial ℚ)) ^ a *
        LaurentPolynomial.C (LaurentPolynomial.T (-((r : ℤ) * (a : ℤ)))) *
        LaurentPolynomial.T (-(a : ℤ)) *
        ((-1 : LaurentPolynomial (LaurentPolynomial ℚ)) ^ k *
          LaurentPolynomial.C (LaurentPolynomial.T ((r : ℤ) * (k : ℤ))) *
          LaurentPolynomial.T (k : ℤ) *
          (((2 * a).choose k : ℕ) : LaurentPolynomial (LaurentPolynomial ℚ)))
        = ((-1) ^ a * (-1) ^ k) *
            (((2 * a).choose k : ℕ) : LaurentPolynomial (LaurentPolynomial ℚ)) *
            (LaurentPolynomial.C (LaurentPolynomial.T (-((r : ℤ) * (a : ℤ)))) *
              LaurentPolynomial.C (LaurentPolynomial.T ((r : ℤ) * (k : ℤ)))) *
            (LaurentPolynomial.T (-(a : ℤ)) * LaurentPolynomial.T (k : ℤ)) := by ring
    _ = LaurentPolynomial.C ((-1 : LaurentPolynomial ℚ) ^ (a + k)) *
          LaurentPolynomial.C (((2 * a).choose k : ℕ) : LaurentPolynomial ℚ) *
          LaurentPolynomial.C (LaurentPolynomial.T ((r : ℤ) * ((k : ℤ) - (a : ℤ)))) *
          LaurentPolynomial.T ((k : ℤ) - (a : ℤ)) := by rw [hC1, hCn, hCT, hTT]
    _ = _ := by rw [map_mul, map_mul]

private theorem tail_sum_step {n : ℕ} (f : Fin n → ℤ) :
    (∑ r : Fin n, ((r.val + 2 : ℕ) : ℤ) * f r) - (∑ r : Fin n, f r) =
      ∑ r : Fin n, ((r.val + 1 : ℕ) : ℤ) * f r := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast; ring

private theorem coeff_neg_coeff_zero_prod_sqLaurentS (l : List ℕ) (A : ℤ) :
    ((∏ r ∈ Finset.range l.length, sqLaurentS r ^ (l.getD r 0)).coeff 0).coeff (-A) =
      ((∑ k ∈ Fintype.piFinset
          (fun r : Fin (l.length - 2) ↦ Finset.range (2 * l.getD (r.val + 2) 0 + 1)),
        (∏ r : Fin (l.length - 2), (2 * l.getD (r.val + 2) 0).choose (k r)) *
          intChoose (2 * l.getD 0 0)
            ((l.getD 0 0 : ℤ) + A +
              ∑ r : Fin (l.length - 2),
                ((r.val + 1 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))) *
          intChoose (2 * l.getD 1 0)
            ((l.getD 1 0 : ℤ) - A -
              ∑ r : Fin (l.length - 2),
                ((r.val + 2 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))) : ℕ) : ℚ) := by
  let m : ℕ := max 2 l.length
  let a : Fin m → ℕ := fun r ↦ l.getD r.val 0
  have hprod_eq :
      (∏ r ∈ Finset.range l.length, sqLaurentS r ^ (l.getD r 0)) =
        ∏ r : Fin m, sqLaurentS r.val ^ a r := by
    rw [Fin.prod_univ_eq_prod_range (fun r ↦ sqLaurentS r ^ l.getD r 0) m]
    refine Finset.prod_subset (Finset.range_mono (le_max_right 2 l.length)) fun r _ hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hnot
    rw [List.getD_eq_default _ _ hnot, pow_zero]
  rw [hprod_eq]
  simp_rw [sqLaurentS_pow_eq_sum]
  rw [Finset.prod_univ_sum, laurent_coeff_sum, laurent_coeff_sum]
  have hterm : ∀ k : Fin m → ℕ,
      ((∏ r : Fin m,
          LaurentPolynomial.C
            ((-1 : LaurentPolynomial ℚ) ^ (a r + k r) *
              (((2 * a r).choose (k r) : ℕ) : LaurentPolynomial ℚ) *
              LaurentPolynomial.T ((r.val : ℤ) * ((k r : ℤ) - (a r : ℤ)))) *
            LaurentPolynomial.T ((k r : ℤ) - (a r : ℤ))).coeff 0).coeff (-A) =
        if (∑ r : Fin m, ((k r : ℤ) - (a r : ℤ))) = 0 ∧
            (∑ r : Fin m, (r.val : ℤ) * ((k r : ℤ) - (a r : ℤ))) = -A then
          ((∏ r : Fin m, (2 * a r).choose (k r) : ℕ) : ℚ)
        else 0 := by
    intro k
    rw [Finset.prod_mul_distrib, ← map_prod LaurentPolynomial.C, prod_laurent_T,
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
    by_cases hT : ∑ r : Fin m, ((k r : ℤ) - (a r : ℤ)) = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hT).elim), mul_one]
      have hsum_eq : ∑ r : Fin m, k r = ∑ r : Fin m, a r := by
        have h1 : ((∑ r : Fin m, k r : ℕ) : ℤ) - ((∑ r : Fin m, a r : ℕ) : ℤ) = 0 := by
          push_cast; rw [← Finset.sum_sub_distrib]; exact hT
        omega
      have hsign : (∏ r : Fin m, (-1 : LaurentPolynomial ℚ) ^ (a r + k r)) = 1 := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hsum_eq, ← two_mul, pow_mul,
          neg_one_sq, one_pow]
      have hprodC :
          (∏ r : Fin m,
            ((-1 : LaurentPolynomial ℚ) ^ (a r + k r) *
              (((2 * a r).choose (k r) : ℕ) : LaurentPolynomial ℚ) *
              LaurentPolynomial.T ((r.val : ℤ) * ((k r : ℤ) - (a r : ℤ))))) =
            (((∏ r : Fin m, (2 * a r).choose (k r) : ℕ) : LaurentPolynomial ℚ) *
              LaurentPolynomial.T (∑ r : Fin m, (r.val : ℤ) * ((k r : ℤ) - (a r : ℤ)))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hsign, one_mul, prod_laurent_T,
          Nat.cast_prod]
      rw [hprodC, LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.T_apply]
      by_cases hQ : ∑ r : Fin m, (r.val : ℤ) * ((k r : ℤ) - (a r : ℤ)) = -A
      · simp [hT, hQ]
      · simp [hT, hQ]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hT h).elim), mul_zero,
        ite_eq_right_iff.mpr (fun h ↦ (hT h.1).elim)]
      simp
  simp_rw [hterm, ← Finset.sum_filter]
  let Stail : Finset (Fin (l.length - 2) → ℕ) :=
    Fintype.piFinset fun r : Fin (l.length - 2) ↦ Finset.range (2 * l.getD (r.val + 2) 0 + 1)
  let K0 : (Fin (l.length - 2) → ℕ) → ℤ := fun k ↦
    (l.getD 0 0 : ℤ) + A +
      ∑ r : Fin (l.length - 2),
        ((r.val + 1 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))
  let K1 : (Fin (l.length - 2) → ℕ) → ℤ := fun k ↦
    (l.getD 1 0 : ℤ) - A -
      ∑ r : Fin (l.length - 2),
        ((r.val + 2 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))
  have hsolve : ∀ (k : Fin m → ℕ),
      (∑ r : Fin m, ((k r : ℤ) - (a r : ℤ))) = 0 →
      (∑ r : Fin m, (r.val : ℤ) * ((k r : ℤ) - (a r : ℤ))) = -A →
      (k ⟨0, by omega⟩ : ℤ) = K0 (fun r ↦ k ⟨r.val + 2, by omega⟩) ∧
        (k ⟨1, by omega⟩ : ℤ) = K1 (fun r ↦ k ⟨r.val + 2, by omega⟩) := by
    intro k hT hQ
    rw [sum_fin_max_two l.length] at hT hQ
    dsimp only [a] at hT hQ
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] at hQ
    have hdiff := tail_sum_step (fun r : Fin (l.length - 2) ↦
      ((k ⟨r.val + 2, by omega⟩ : ℤ) - (l.getD (r.val + 2) 0 : ℤ)))
    exact ⟨by dsimp only [K0]; linarith, by dsimp only [K1]; linarith⟩
  rw [Nat.cast_sum]
  have hrhs_filter :
      (∑ k ∈ Stail,
          (((∏ r : Fin (l.length - 2), (2 * l.getD (r.val + 2) 0).choose (k r)) *
              intChoose (2 * l.getD 0 0) (K0 k) *
              intChoose (2 * l.getD 1 0) (K1 k) : ℕ) : ℚ)) =
        ∑ k ∈ Stail.filter (fun k ↦
            0 ≤ K0 k ∧ K0 k ≤ (2 * l.getD 0 0 : ℕ) ∧
            0 ≤ K1 k ∧ K1 k ≤ (2 * l.getD 1 0 : ℕ)),
          (((∏ r : Fin (l.length - 2), (2 * l.getD (r.val + 2) 0).choose (k r)) *
              intChoose (2 * l.getD 0 0) (K0 k) *
              intChoose (2 * l.getD 1 0) (K1 k) : ℕ) : ℚ) := by
    symm
    refine Finset.sum_filter_of_ne fun k _ hne ↦ ?_
    by_contra hbad
    apply hne
    have hzero : intChoose (2 * l.getD 0 0) (K0 k) = 0 ∨
        intChoose (2 * l.getD 1 0) (K1 k) = 0 := by
      rcases lt_or_ge (K0 k) 0 with h | h0
      · exact Or.inl (intChoose_neg _ h)
      · rcases lt_or_ge ((2 * l.getD 0 0 : ℕ) : ℤ) (K0 k) with h | h1
        · exact Or.inl (intChoose_of_lt _ h)
        · rcases lt_or_ge (K1 k) 0 with h | h2
          · exact Or.inr (intChoose_neg _ h)
          · rcases lt_or_ge ((2 * l.getD 1 0 : ℕ) : ℤ) (K1 k) with h | h3
            · exact Or.inr (intChoose_of_lt _ h)
            · exact (hbad ⟨h0, h1, h2, h3⟩).elim
    rcases hzero with hz | hz
    · rw [hz, mul_zero, zero_mul, Nat.cast_zero]
    · rw [hz, mul_zero, Nat.cast_zero]
  rw [hrhs_filter]
  refine Finset.sum_bij (fun k _ r ↦ k ⟨r.val + 2, by omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Stail, Fintype.mem_piFinset, Finset.mem_range] at hk ⊢
    obtain ⟨hK0, hK1⟩ := hsolve k hk.2.1 hk.2.2
    have hk0 : k ⟨0, by omega⟩ < 2 * l.getD 0 0 + 1 := hk.1 ⟨0, by omega⟩
    have hk1 : k ⟨1, by omega⟩ < 2 * l.getD 1 0 + 1 := hk.1 ⟨1, by omega⟩
    refine ⟨fun r ↦ hk.1 ⟨r.val + 2, by omega⟩, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter] at hk₁ hk₂
    obtain ⟨h10, h11⟩ := hsolve k₁ hk₁.2.1 hk₁.2.2
    obtain ⟨h20, h21⟩ := hsolve k₂ hk₂.2.1 hk₂.2.2
    rw [heq] at h10 h11
    funext ⟨rv, hrv⟩
    rcases rv with _ | _ | j
    · change k₁ ⟨0, by omega⟩ = k₂ ⟨0, by omega⟩; omega
    · change k₁ ⟨1, by omega⟩ = k₂ ⟨1, by omega⟩; omega
    · exact congrFun heq ⟨j, by omega⟩
  · intro kTail hkTail
    simp only [Finset.mem_filter, Stail, Fintype.mem_piFinset, Finset.mem_range] at hkTail
    rcases hkTail with ⟨hkr, h0lo, h0hi, h1lo, h1hi⟩
    let k : Fin m → ℕ := fun r ↦
      if _h0 : r.val = 0 then (K0 kTail).toNat
      else if _h1 : r.val = 1 then (K1 kTail).toNat
      else kTail ⟨r.val - 2, by omega⟩
    have hk0 : (k ⟨0, by omega⟩ : ℤ) = K0 kTail := by simp [k, Int.toNat_of_nonneg h0lo]
    have hk1 : (k ⟨1, by omega⟩ : ℤ) = K1 kTail := by simp [k, Int.toNat_of_nonneg h1lo]
    have hkj : ∀ r : Fin (l.length - 2), k ⟨r.val + 2, by omega⟩ = kTail r := by
      intro r; simp [k]
    refine ⟨k, ?_, funext hkj⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨rv, hrv⟩
      rcases rv with _ | _ | j
      · change k ⟨0, by omega⟩ < 2 * l.getD 0 0 + 1; omega
      · change k ⟨1, by omega⟩ < 2 * l.getD 1 0 + 1; omega
      · change k ⟨j + 2, by omega⟩ < 2 * l.getD (j + 2) 0 + 1
        rw [hkj ⟨j, by omega⟩]
        exact hkr ⟨j, by omega⟩
    · rw [sum_fin_max_two l.length]
      simp_rw [hk0, hk1, hkj]
      dsimp only [a, K0, K1]
      have hdiff := tail_sum_step (fun r : Fin (l.length - 2) ↦
        ((kTail r : ℤ) - (l.getD (r.val + 2) 0 : ℤ)))
      linarith
    · rw [sum_fin_max_two l.length]
      simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
      simp_rw [hk1, hkj]
      dsimp only [a, K1]
      linarith
  · intro k hk
    simp only [Finset.mem_filter] at hk
    obtain ⟨hK0, hK1⟩ := hsolve k hk.2.1 hk.2.2
    rw [prod_fin_max_two l.length, ← hK0, ← hK1, intChoose_ofNat, intChoose_ofNat]
    dsimp only [a]
    push_cast
    ring

/-- **Exact square-lattice algebraic area enumeration formula (``,
`OuvryPolychronakos.tex:350-356`)**: for all `n ≥ 1` and `A : ℤ`,
`(squareAreaCount (2 * n) A : ℚ) = squareEnumSum n A`. -/
theorem squareAreaCount_even_eq_coco {n : ℕ} (hn : 1 ≤ n) (A : ℤ) :
    (squareAreaCount (2 * n) A : ℚ) = squareEnumSum n A := by
  let R := LaurentPolynomial ℚ
  let F : LaurentPolynomial R := 1 - LaurentPolynomial.T 1
  let G : LaurentPolynomial R := 1 - LaurentPolynomial.T (-1)
  have htorus :
      deformedSquareHopping laurentQRat =
        quantumExclusionHamiltonian laurentQRat 2
          (torusOfLaurent laurentQRat F) (torusOfLaurent laurentQRat G) := by
    rw [deformedSquareHopping_eq_exclusion]
    simp [F, G, QuantumTorus.x_def, QuantumTorus.xInv_def]
  have hct_walk :
      (QuantumTorus.constTerm laurentQRat (deformedSquareHopping laurentQRat ^ (2 * n))).coeff
          (-A) =
        (squareAreaCount (2 * n) A : ℚ) := by
    rw [constTerm_deformedSquareHopping_pow, laurent_coeff_sum]
    have hterm : ∀ k : ℤ,
        (((squareAreaCount (2 * n) k : R) *
            ((laurentQRat ^ k : (LaurentPolynomial ℚ)ˣ) : R)).coeff (-A)) =
          if k = -A then (squareAreaCount (2 * n) k : ℚ) else 0 := by
      intro k
      rw [laurentQRat_zpow, LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.T_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' _ (-A)]
    by_cases hA :
        -A ∈ Finset.Icc (-(((2 * n) ^ 2 / 16 : ℕ) : ℤ)) (((2 * n) ^ 2 / 16 : ℕ) : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hA).elim), squareAreaCount_neg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hA h).elim),
        squareAreaCount_eq_zero_of_not_mem_Icc_div_sixteen
          (by rw [Finset.mem_Icc] at hA ⊢; omega),
        Nat.cast_zero]
  have hbridge :=
    constTerm_quantumExclusionHamiltonian_pow_eq_clusterCoeffB_sub laurentQRat
      (g := 2) (n := n) (M := n) (by decide) hn (by omega) F G
  dsimp only at hbridge
  rw [← htorus] at hbridge
  have hs_eq :
      (fun k : ℕ ↦ laurentScaleQ laurentQRat (k : ℤ) G *
          ∏ r ∈ Finset.range (2 - 1), laurentScaleQ laurentQRat ((k + r : ℕ) : ℤ) F) =
        sqLaurentS := by
    ext k
    simp [sqLaurentS, F, G]
  rw [hs_eq] at hbridge
  have hdiff :
      clusterCoeffB 2 sqLaurentS (n + 1) n - clusterCoeffB 2 sqLaurentS n n =
        ∑ l ∈ Combinatorics.posCompositions n,
          algebraMap ℚ (LaurentPolynomial R) (clusterCoeffC 2 l) *
            ∏ r ∈ Finset.range l.length,
              sqLaurentS (n + 2 - l.length + r) ^ (l.getD r 0) := by
    rw [clusterCoeffB_two sqLaurentS (n + 1) hn, clusterCoeffB_two sqLaurentS n hn,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← mul_sub]
    congr 1
    have hlen_le : l.length ≤ n := Combinatorics.length_le_of_mem_posCompositions hl
    have hIcc :
        Finset.Icc 1 (n + 1 + 1 - l.length) =
          insert (n + 2 - l.length) (Finset.Icc 1 (n + 1 - l.length)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 2 - l.length ∉ Finset.Icc 1 (n + 1 - l.length) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, add_sub_cancel_right]
  rw [hdiff, laurent_coeff_sum] at hbridge
  have hscale_shift : ∀ l : List ℕ,
      (algebraMap ℚ (LaurentPolynomial R) (clusterCoeffC 2 l) *
          ∏ r ∈ Finset.range l.length,
            sqLaurentS (n + 2 - l.length + r) ^ (l.getD r 0)).coeff 0 =
        LaurentPolynomial.C (clusterCoeffC 2 l) *
          (∏ r ∈ Finset.range l.length, sqLaurentS r ^ (l.getD r 0)).coeff 0 := by
    intro l
    have halg : algebraMap ℚ (LaurentPolynomial R) (clusterCoeffC 2 l) =
        LaurentPolynomial.C (LaurentPolynomial.C (clusterCoeffC 2 l)) := rfl
    rw [halg, LaurentPolynomial.coeff_C_mul]
    congr 1
    have hshift :
        (∏ r ∈ Finset.range l.length, sqLaurentS (n + 2 - l.length + r) ^ (l.getD r 0)) =
          laurentScaleQ laurentQRat ((n + 2 - l.length : ℕ) : ℤ)
            (∏ r ∈ Finset.range l.length, sqLaurentS r ^ (l.getD r 0)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [map_pow]
      congr 1
      simp only [sqLaurentS, map_mul, laurentScaleQ_add, Nat.cast_add]
    rw [hshift, coeff_zero_laurentScaleQ]
  simp_rw [hscale_shift] at hbridge
  rw [← hct_walk, hbridge, LaurentPolynomial.coeff_natCast_mul, laurent_coeff_sum,
    squareEnumSum_def, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LaurentPolynomial.coeff_C_mul, coeff_neg_coeff_zero_prod_sqLaurentS]

/-- Explicit binomial-ratio product form of `squareAreaCount_even_eq_coco` (``,
`OuvryPolychronakos.tex:350-356`). -/
theorem squareAreaCount_even_eq_coco_product {n : ℕ} (hn : 1 ≤ n) (A : ℤ) :
    (squareAreaCount (2 * n) A : ℚ) =
      (2 * (n : ℚ)) *
        ∑ l ∈ Combinatorics.posCompositions n,
          (if l.length = 1 then (n : ℚ)⁻¹
           else
             ((((l.getD 0 0 + l.getD 1 0).choose (l.getD 0 0) : ℕ) : ℚ) /
                 ((l.getD 0 0 + l.getD 1 0 : ℕ) : ℚ)) *
               ∏ i ∈ Finset.Ico 1 (l.length - 1),
                 ((l.getD i 0 : ℚ) *
                   (((l.getD i 0 + l.getD (i + 1) 0).choose (l.getD i 0) : ℕ) : ℚ) /
                     ((l.getD i 0 + l.getD (i + 1) 0 : ℕ) : ℚ))) *
            ((∑ k ∈ Fintype.piFinset
                (fun r : Fin (l.length - 2) ↦ Finset.range (2 * l.getD (r.val + 2) 0 + 1)),
              (∏ r : Fin (l.length - 2), (2 * l.getD (r.val + 2) 0).choose (k r)) *
                intChoose (2 * l.getD 0 0)
                  ((l.getD 0 0 : ℤ) + A +
                    ∑ r : Fin (l.length - 2),
                      ((r.val + 1 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))) *
                intChoose (2 * l.getD 1 0)
                  ((l.getD 1 0 : ℤ) - A -
                    ∑ r : Fin (l.length - 2),
                      ((r.val + 2 : ℕ) : ℤ) * ((k r : ℤ) - (l.getD (r.val + 2) 0 : ℤ))) : ℕ) :
              ℚ) := by
  rw [squareAreaCount_even_eq_coco hn A, squareEnumSum_def]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [clusterCoeffC_two_of_mem_posCompositions hn hl]

/-! ### 3. Concrete evaluations at lengths `2`, `4`, and `6` -/

private theorem piFinset_fin_zero (t : Fin 0 → Finset ℕ) :
    Fintype.piFinset t = {Fin.elim0} := by
  ext f
  simp only [Fintype.mem_piFinset, Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩

/-- Explicit evaluation of `squareAreaCount 2 0 = 4` from ``. -/
theorem squareAreaCount_two_zero : squareAreaCount 2 0 = 4 := by
  have h := squareAreaCount_even_eq_coco (n := 1) le_rfl 0
  rw [squareEnumSum_def, Combinatorics.posCompositions_one, Finset.sum_singleton] at h
  have hc1 : clusterCoeffC 2 [1] = 1 := by
    simpa using clusterCoeffC_single (g := 2) (n := 1) (by decide) le_rfl
  rw [hc1] at h
  simp only [List.length_singleton, Nat.reduceSub, piFinset_fin_zero, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, List.getD_cons_zero,
    List.getD_cons_succ, List.getD_nil] at h
  norm_num [intChoose_def] at h
  exact Nat.cast_injective h

/-- No closed 2-step square walk encloses nonzero signed area. -/
theorem squareAreaCount_two_eq_zero_of_ne_zero {A : ℤ} (hA : A ≠ 0) :
    squareAreaCount 2 A = 0 := by
  have h := squareAreaCount_even_eq_coco (n := 1) le_rfl A
  rw [squareEnumSum_def, Combinatorics.posCompositions_one, Finset.sum_singleton] at h
  simp only [List.length_singleton, Nat.reduceSub, piFinset_fin_zero, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, List.getD_cons_zero,
    List.getD_cons_succ, List.getD_nil, mul_zero, Nat.cast_zero, zero_sub, sub_zero] at h
  have hch : intChoose 0 (-A) = 0 := by
    rcases lt_or_gt_of_ne hA with hlt | hgt
    · exact intChoose_of_lt 0 (by omega)
    · exact intChoose_neg 0 (by omega)
  rw [hch] at h
  simp only [mul_zero, Nat.cast_zero] at h
  exact Nat.cast_eq_zero.mp h

/-- Consistency check of `` at `n = 2` (`4`-step walks):
`squareEnumSum 2 0 = 28`, `squareEnumSum 2 1 = 4`, `squareEnumSum 2 (-1) = 4`. -/
theorem squareEnumSum_two_values :
    squareEnumSum 2 0 = 28 ∧ squareEnumSum 2 1 = 4 ∧ squareEnumSum 2 (-1) = 4 := by
  rw [← squareAreaCount_even_eq_coco (n := 2) (by decide),
    ← squareAreaCount_even_eq_coco (n := 2) (by decide),
    ← squareAreaCount_even_eq_coco (n := 2) (by decide)]
  norm_num [squareAreaCount_four_zero, squareAreaCount_four_one, squareAreaCount_four_neg_one]

private theorem squareEnumSum_three_eval (A : ℤ) :
    squareEnumSum 3 A =
      2 * ((intChoose 6 (3 + A) * intChoose 0 (-A) : ℕ) : ℚ) +
      6 * ((intChoose 4 (2 + A) * intChoose 2 (1 - A) : ℕ) : ℚ) +
      6 * ((intChoose 2 (1 + A) * intChoose 4 (2 - A) : ℕ) : ℚ) +
      6 * (((intChoose 2 A * intChoose 2 (3 - A) +
            2 * intChoose 2 (1 + A) * intChoose 2 (1 - A) +
            intChoose 2 (2 + A) * intChoose 2 (-1 - A)) : ℕ) : ℚ) := by
  rw [squareEnumSum_def, Combinatorics.posCompositions_three]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc3 : clusterCoeffC 2 [3] = (3 : ℚ)⁻¹ :=
    clusterCoeffC_single (g := 2) (n := 3) (by decide) (by decide)
  have hc21 : clusterCoeffC 2 [2, 1] = 1 := by
    rw [clusterCoeffC_two_of_mem_posCompositions (n := 3) (by decide)
      (by rw [Combinatorics.posCompositions_three]; simp)]
    norm_num
  have hc12 : clusterCoeffC 2 [1, 2] = 1 := by
    rw [clusterCoeffC_two_of_mem_posCompositions (n := 3) (by decide)
      (by rw [Combinatorics.posCompositions_three]; simp)]
    norm_num
  have hc111 : clusterCoeffC 2 [1, 1, 1] = 1 := by
    rw [clusterCoeffC_two_of_mem_posCompositions (n := 3) (by decide)
      (by rw [Combinatorics.posCompositions_three]; simp)]
    have hIco : Finset.Ico 1 (([1, 1, 1] : List ℕ).length - 1) = {1} := by decide
    rw [hIco]
    norm_num
  rw [hc3, hc21, hc12, hc111]
  have h111 :
      (∑ k ∈ Fintype.piFinset
          (fun r : Fin (([1, 1, 1] : List ℕ).length - 2) ↦
            Finset.range (2 * ([1, 1, 1] : List ℕ).getD (r.val + 2) 0 + 1)),
        (∏ r : Fin (([1, 1, 1] : List ℕ).length - 2),
          (2 * ([1, 1, 1] : List ℕ).getD (r.val + 2) 0).choose (k r)) *
          intChoose (2 * ([1, 1, 1] : List ℕ).getD 0 0)
            ((([1, 1, 1] : List ℕ).getD 0 0 : ℤ) + A +
              ∑ r : Fin (([1, 1, 1] : List ℕ).length - 2),
                ((r.val + 1 : ℕ) : ℤ) *
                  ((k r : ℤ) - (([1, 1, 1] : List ℕ).getD (r.val + 2) 0 : ℤ))) *
          intChoose (2 * ([1, 1, 1] : List ℕ).getD 1 0)
            ((([1, 1, 1] : List ℕ).getD 1 0 : ℤ) - A -
              ∑ r : Fin (([1, 1, 1] : List ℕ).length - 2),
                ((r.val + 2 : ℕ) : ℤ) *
                  ((k r : ℤ) - (([1, 1, 1] : List ℕ).getD (r.val + 2) 0 : ℤ)))) =
        intChoose 2 A * intChoose 2 (3 - A) +
          2 * intChoose 2 (1 + A) * intChoose 2 (1 - A) +
          intChoose 2 (2 + A) * intChoose 2 (-1 - A) := by
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      List.getD_cons_zero, List.getD_cons_succ, Fin.prod_univ_one,
      Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.cast_one, one_mul, Nat.cast_ofNat]
    trans ∑ x ∈ Finset.range 3,
      (2 : ℕ).choose x *
        intChoose 2 (1 + A + ((x : ℤ) - 1)) *
        intChoose 2 (1 - A - 2 * ((x : ℤ) - 1))
    · refine Finset.sum_bij (fun k _ ↦ k 0) ?_ ?_ ?_ ?_
      · intro k hk
        simpa [Fintype.mem_piFinset] using hk
      · intro k₁ _ k₂ _ h
        funext i; rw [Fin.eq_zero i]; exact h
      · intro x hx
        exact ⟨fun _ ↦ x, by simpa [Fintype.mem_piFinset] using hx, rfl⟩
      · intro k _
        rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : intChoose 2 (1 + A + ((0 : ℕ) : ℤ) - 1) = intChoose 2 A := by congr 1; ring
      have hc0 : (2 : ℕ).choose 0 = 1 := by decide
      have hc1 : (2 : ℕ).choose 1 = 2 := by decide
      have hc2 : (2 : ℕ).choose 2 = 1 := by decide
      rw [hc0, hc1, hc2, one_mul, one_mul]
      congr 1
      · congr 1
        · congr 1 <;> (congr 1; push_cast; ring)
        · congr 1
          · congr 2; push_cast; ring
          · congr 1; push_cast; ring
      · congr 1 <;> (congr 1; push_cast; ring)
  rw [h111]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, piFinset_fin_zero,
    Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num
  ring

/-- Among the `400` closed `6`-step square walks, `C_6(0) = 232` enclose signed area `0`. -/
theorem squareAreaCount_six_zero : squareAreaCount 6 0 = 232 := by
  have h := squareAreaCount_even_eq_coco (n := 3) (by decide) 0
  rw [squareEnumSum_three_eval] at h
  have hvalN :
      2 * (intChoose 6 (3 + 0) * intChoose 0 (-0)) +
        6 * (intChoose 4 (2 + 0) * intChoose 2 (1 - 0)) +
        6 * (intChoose 2 (1 + 0) * intChoose 4 (2 - 0)) +
        6 * (intChoose 2 0 * intChoose 2 (3 - 0) +
              2 * intChoose 2 (1 + 0) * intChoose 2 (1 - 0) +
              intChoose 2 (2 + 0) * intChoose 2 (-1 - 0)) = 232 := by
    simp only [intChoose_def]; decide
  have hval :
      (2 * ((intChoose 6 (3 + 0) * intChoose 0 (-0) : ℕ) : ℚ) +
        6 * ((intChoose 4 (2 + 0) * intChoose 2 (1 - 0) : ℕ) : ℚ) +
        6 * ((intChoose 2 (1 + 0) * intChoose 4 (2 - 0) : ℕ) : ℚ) +
        6 * (((intChoose 2 0 * intChoose 2 (3 - 0) +
              2 * intChoose 2 (1 + 0) * intChoose 2 (1 - 0) +
              intChoose 2 (2 + 0) * intChoose 2 (-1 - 0)) : ℕ) : ℚ)) = (232 : ℕ) := by
    exact_mod_cast hvalN
  exact Nat.cast_injective (h.trans hval)

/-- Among the `400` closed `6`-step square walks, `C_6(1) = 72` enclose signed area `1`. -/
theorem squareAreaCount_six_one : squareAreaCount 6 1 = 72 := by
  have h := squareAreaCount_even_eq_coco (n := 3) (by decide) 1
  rw [squareEnumSum_three_eval] at h
  have hvalN :
      2 * (intChoose 6 (3 + 1) * intChoose 0 (-1)) +
        6 * (intChoose 4 (2 + 1) * intChoose 2 (1 - 1)) +
        6 * (intChoose 2 (1 + 1) * intChoose 4 (2 - 1)) +
        6 * (intChoose 2 1 * intChoose 2 (3 - 1) +
              2 * intChoose 2 (1 + 1) * intChoose 2 (1 - 1) +
              intChoose 2 (2 + 1) * intChoose 2 (-1 - 1)) = 72 := by
    simp only [intChoose_def]; decide
  have hval :
      (2 * ((intChoose 6 (3 + 1) * intChoose 0 (-1) : ℕ) : ℚ) +
        6 * ((intChoose 4 (2 + 1) * intChoose 2 (1 - 1) : ℕ) : ℚ) +
        6 * ((intChoose 2 (1 + 1) * intChoose 4 (2 - 1) : ℕ) : ℚ) +
        6 * (((intChoose 2 1 * intChoose 2 (3 - 1) +
              2 * intChoose 2 (1 + 1) * intChoose 2 (1 - 1) +
              intChoose 2 (2 + 1) * intChoose 2 (-1 - 1)) : ℕ) : ℚ)) = (72 : ℕ) := by
    exact_mod_cast hvalN
  exact Nat.cast_injective (h.trans hval)

/-- Among the `400` closed `6`-step square walks, `C_6(-1) = 72` enclose signed area `-1`. -/
theorem squareAreaCount_six_neg_one : squareAreaCount 6 (-1) = 72 := by
  rw [squareAreaCount_neg, squareAreaCount_six_one]

/-- Among the `400` closed `6`-step square walks, `C_6(2) = 12` enclose signed area `2`. -/
theorem squareAreaCount_six_two : squareAreaCount 6 2 = 12 := by
  have h := squareAreaCount_even_eq_coco (n := 3) (by decide) 2
  rw [squareEnumSum_three_eval] at h
  have hvalN :
      2 * (intChoose 6 (3 + 2) * intChoose 0 (-2)) +
        6 * (intChoose 4 (2 + 2) * intChoose 2 (1 - 2)) +
        6 * (intChoose 2 (1 + 2) * intChoose 4 (2 - 2)) +
        6 * (intChoose 2 2 * intChoose 2 (3 - 2) +
              2 * intChoose 2 (1 + 2) * intChoose 2 (1 - 2) +
              intChoose 2 (2 + 2) * intChoose 2 (-1 - 2)) = 12 := by
    simp only [intChoose_def]; decide
  have hval :
      (2 * ((intChoose 6 (3 + 2) * intChoose 0 (-2) : ℕ) : ℚ) +
        6 * ((intChoose 4 (2 + 2) * intChoose 2 (1 - 2) : ℕ) : ℚ) +
        6 * ((intChoose 2 (1 + 2) * intChoose 4 (2 - 2) : ℕ) : ℚ) +
        6 * (((intChoose 2 2 * intChoose 2 (3 - 2) +
              2 * intChoose 2 (1 + 2) * intChoose 2 (1 - 2) +
              intChoose 2 (2 + 2) * intChoose 2 (-1 - 2)) : ℕ) : ℚ)) = (12 : ℕ) := by
    exact_mod_cast hvalN
  exact Nat.cast_injective (h.trans hval)

/-- Among the `400` closed `6`-step square walks, `C_6(-2) = 12` enclose signed area `-2`. -/
theorem squareAreaCount_six_neg_two : squareAreaCount 6 (-2) = 12 := by
  rw [squareAreaCount_neg, squareAreaCount_six_two]

/-- No closed `6`-step square walk encloses signed area `|A| > 2`. -/
theorem squareAreaCount_six_eq_zero_of_two_lt_abs {A : ℤ} (hA : 2 < |A|) :
    squareAreaCount 6 A = 0 := by
  have h := squareAreaCount_even_eq_coco (n := 3) (by decide) A
  rw [squareEnumSum_three_eval] at h
  rcases lt_abs.mp hA with hgt | hlt
  · have h1 : intChoose 0 (-A) = 0 := intChoose_neg 0 (by omega)
    have h2 : intChoose 2 (1 - A) = 0 := intChoose_neg 2 (by omega)
    have h3 : intChoose 2 (1 + A) = 0 := intChoose_of_lt 2 (by omega)
    have h4 : intChoose 2 A = 0 := intChoose_of_lt 2 (by omega)
    have h5 : intChoose 2 (2 + A) = 0 := intChoose_of_lt 2 (by omega)
    rw [h1, h2, h3, h4, h5] at h
    norm_num at h
    exact Nat.cast_eq_zero.mp h
  · have h1 : intChoose 0 (-A) = 0 := intChoose_of_lt 0 (by omega)
    have h2 : intChoose 4 (2 + A) = 0 := intChoose_neg 4 (by omega)
    have h3 : intChoose 2 (1 + A) = 0 := intChoose_neg 2 (by omega)
    have h4 : intChoose 2 A = 0 := intChoose_neg 2 (by omega)
    have h5 : intChoose 2 (2 + A) = 0 := intChoose_neg 2 (by omega)
    rw [h1, h2, h3, h4, h5] at h
    norm_num at h
    exact Nat.cast_eq_zero.mp h

/-! ### 4. Palindromic mirror-folding symmetry (`OuvryPolychronakos.tex:646`) -/

/-- **Square-lattice palindromic symmetry (`OuvryPolychronakos.tex:330-334, 646`)**: for
`1 ≤ q` and `1 ≤ n`, the Hofstadter cluster coefficient
`clusterCoeffB 2 (hofstadterSpectralFn p q) q n` folds into palindromic compositions weighted once
plus canonical mirror-pair representatives (`l < l.reverse`) weighted twice. -/
theorem clusterCoeffB_hofstadter_eq_folded (p : ℤ) {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    clusterCoeffB 2 (hofstadterSpectralFn p q) q n =
      (∑ l ∈ (Combinatorics.posCompositions n).filter (fun l ↦ l.reverse = l),
          algebraMap ℚ ℝ (clusterCoeffC 2 l) *
            ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
              ∏ r ∈ Finset.range l.length,
                hofstadterSpectralFn p q (k + r) ^ (l.getD r 0)) +
        2 *
          ∑ l ∈ (Combinatorics.posCompositions n).filter (fun l ↦ l < l.reverse),
            algebraMap ℚ ℝ (clusterCoeffC 2 l) *
              ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
                ∏ r ∈ Finset.range l.length,
                  hofstadterSpectralFn p q (k + r) ^ (l.getD r 0) := by
  refine clusterCoeffB_two_eq_folded_of_palindromic (hofstadterSpectralFn p q) (M := q - 1)
    (by omega) ?_ ?_ hn
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hkq : k = q := by omega
    rw [hkq, hofstadterSpectralFn_self_zero p hq]
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [show q - 1 + 1 - k = q - k by omega]
    exact hofstadterSpectralFn_sub p hq (by omega)

/-- **Palindromic mirror-folded quantum trace (`OuvryPolychronakos.tex:345-347, 646`)**: for
`1 ≤ n < q` and `Nat.Coprime p.natAbs q`, `hofstadterQuantumTrace p q (2 * n)` folds into
palindromic compositions weighted once plus mirror representatives (`l < l.reverse`) weighted
twice. -/
theorem hofstadterQuantumTrace_eq_folded (p : ℤ) {q n : ℕ} (hn : 1 ≤ n) (hnq : n < q)
    (hcop : Nat.Coprime p.natAbs q) :
    hofstadterQuantumTrace p q (2 * n) =
      (2 * (n : ℂ)) / (q : ℂ) *
        ((∑ l ∈ (Combinatorics.posCompositions n).filter (fun l ↦ l.reverse = l),
            (clusterCoeffC 2 l : ℂ) *
              ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
                ∏ r ∈ Finset.range l.length,
                  (hofstadterSpectralFn p q (k + r) : ℂ) ^ (l.getD r 0)) +
          2 *
            ∑ l ∈ (Combinatorics.posCompositions n).filter (fun l ↦ l < l.reverse),
              (clusterCoeffC 2 l : ℂ) *
                ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
                  ∏ r ∈ Finset.range l.length,
                    (hofstadterSpectralFn p q (k + r) : ℂ) ^ (l.getD r 0)) := by
  have hq : 1 ≤ q := by omega
  rw [hofstadterQuantumTrace_eq_clusterCoeffB p hn hnq hcop]
  rw [clusterCoeffB_two_eq_folded_of_palindromic
      (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) (M := q - 1) (by omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hkq : k = q := by omega
        rw [hkq, hofstadterSpectralFn_self_zero p hq, Complex.ofReal_zero])
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [show q - 1 + 1 - k = q - k by omega, hofstadterSpectralFn_sub p hq (by omega)])
      hn]
  simp only [eq_ratCast]

end Papers.arxiv_2110_09394
