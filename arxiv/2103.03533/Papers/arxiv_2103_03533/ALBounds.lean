module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Existence and congruence of
   global attractors for damped and forced integrable and nonintegrable discrete nonlinear
   Schrödinger equations", arXiv:2103.03533, https://arxiv.org/abs/2103.03533, DOI:
   https://doi.org/10.1007/s10884-021-10104-3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2103.03533/README.md.
-/

public import Papers.arxiv_2103_03533.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dissipative Bounds, Absorbing Ball, and Monotone Norm Barrier for dfAL

Inner-product dissipation estimates, forward invariance of `Metric.closedBall 0 R_μ`, Gronwall
energy decay, the absorbing-ball theorem, and the Case-1 monotone norm repair of Lemma 4.1 for
the damped and forced Ablowitz–Ladik (dfAL) solution semigroup `{S_μ(t)}_{t ≥ 0}` in `ℓ²(ℤ; ℂ)`.

## Main declarations

- `Papers.«arxiv-2103.03533».alAsymRadiusSq`: asymptotic squared radius `(4/δ)‖g‖² / (δ - 4μR_μ²)`.
- `Papers.«arxiv-2103.03533».re_inner_alField_le`,
  `Papers.«arxiv-2103.03533».two_mul_re_inner_alField_le`,
  `Papers.«arxiv-2103.03533».re_inner_alField_nonpos_of_norm_ge`: inner-product dissipation
  bounds on `Metric.closedBall 0 R_μ` (`main.tex` equations (28)–(36)).
- `Papers.«arxiv-2103.03533».continuous_dfALSemigroup_eval`: continuity of trajectories
  `t ↦ dfALSemigroup μ δ g t ψ₀`.
- `Papers.«arxiv-2103.03533».mapsTo_dfALSemigroup_closedBall`,
  `Papers.«arxiv-2103.03533».norm_sq_dfALSemigroup_closedBall_le`,
  `Papers.«arxiv-2103.03533».absorbing_closedBall_dfALSemigroup`: forward invariance, Gronwall
  energy decay, and absorbing ball inside `Metric.closedBall 0 R_μ` (`main.tex` Lemma 4.2,
  `\label{Lemma:absorbingmu}`).
- `Papers.«arxiv-2103.03533».norm_dfALSemigroup_le_of_norm_ge`,
  `Papers.«arxiv-2103.03533».norm_dfALSemigroup_le_of_ball`: Case-1 monotone norm bound
  `‖S_μ(t) ψ₀‖ ≤ ‖ψ₀‖` under `4 μ ‖ψ₀‖² < δ` and `(2 / δ) ‖g‖ ≤ ‖ψ₀‖` (replacing the false
  forcing criterion in `main.tex` Lemma 4.1, `\label{eq:conditionglobal}`,
  `\label{eq:uniformbound}`).

## Source correspondence

- `main.tex` (`arXiv:2103.03533`), Section 4
  (`\label{eq:conditionglobal}`, `\label{Lemma:absorbingmu}`, equations (26)–(38)).

## Formalization notes

- In Lemma 4.1 (`\label{eq:conditionglobal}`, `\label{eq:uniformbound}`), `main.tex` claims
  `δ² < 3 ∑ |g_n|^{4/3}` implies `-2δ‖ψ‖² + ‖ψ‖⁴ + 3 ∑ |g_n|^{4/3} ≤ 0` and `‖ψ(t)‖ ≤ ‖ψ(0)‖`,
  whereas that quadratic is strictly positive everywhere and `‖ψ(t)‖ ≤ ‖ψ(0)‖` fails even on
  `0 < ‖ψ₀‖² < δ / (4μ)` (disproved in `Papers/arxiv-2103.03533/Congruence.lean`).
  `norm_dfALSemigroup_le_of_norm_ge` proves the sharp monotone bound under `4 μ ‖ψ₀‖² < δ` and
  `(2 / δ) ‖g‖ ≤ ‖ψ₀‖`. Similarly, `absorbing_closedBall_dfALSemigroup` repairs Lemma 4.2 under
  `alAsymRadiusSq μ δ R_μ g < r ^ 2` and `r ≤ R_μ`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2103_03533

open scoped ENNReal NNReal

public section

/-- Asymptotic squared radius `ρ² = (4 / δ) * (‖g‖² / (δ - 4 μ R_μ²))` for the dfAL system on
`Metric.closedBall 0 R_μ` (`main.tex` Section 4, display after equation (37)). -/
@[expose] noncomputable def alAsymRadiusSq (μ δ R_μ : ℝ) (g : LatticeL2) : ℝ :=
  (4 / δ) * (‖g‖ ^ 2 / (δ - 4 * μ * R_μ ^ 2))

theorem alAsymRadiusSq_def (μ δ R_μ : ℝ) (g : LatticeL2) :
    alAsymRadiusSq μ δ R_μ g = (4 / δ) * (‖g‖ ^ 2 / (δ - 4 * μ * R_μ ^ 2)) :=
  rfl

theorem alAsymRadiusSq_nonneg {μ δ R_μ : ℝ} (hδ : 0 < δ) (hR : 4 * μ * R_μ ^ 2 < δ)
    (g : LatticeL2) :
    0 ≤ alAsymRadiusSq μ δ R_μ g := by
  rw [alAsymRadiusSq_def]
  have hden : 0 < δ - 4 * μ * R_μ ^ 2 := sub_pos.mpr hR
  positivity

/-- Inner-product dissipation estimate for `alField μ δ g ψ` on `Metric.closedBall 0 R_μ`
(`main.tex` equation (32)). -/
theorem re_inner_alField_le {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) {g ψ : LatticeL2} (hψ : ‖ψ‖ ≤ R_μ) :
    RCLike.re (inner ℂ (alField μ δ g ψ) ψ) ≤
      (2 * μ * R_μ ^ 2 - δ) * ‖ψ‖ ^ 2 + ‖g‖ * ‖ψ‖ := by
  have hR0 : 0 ≤ R_μ := (norm_nonneg ψ).trans hψ
  have hsplit :
      alField μ δ g ψ =
        -Complex.I • neighborSum ψ + combinedNonlin μ 0 ψ - (δ : ℂ) • ψ - Complex.I • g :=
    rfl
  have hnonlin : RCLike.re (inner ℂ (combinedNonlin μ 0 ψ) ψ) ≤ 2 * μ * R_μ ^ 2 * ‖ψ‖ ^ 2 := by
    have hnorm_nl : ‖combinedNonlin μ 0 ψ‖ ≤ 2 * μ * R_μ ^ 2 * ‖ψ‖ := by
      have hsq : ‖combinedNonlin μ 0 ψ‖ ^ 2 ≤ (2 * μ * R_μ ^ 2 * ‖ψ‖) ^ 2 := by
        rw [norm_sq_eq_tsum]
        have hcoord : ∀ n : ℤ,
            ‖combinedNonlin μ 0 ψ n‖ ^ 2 ≤
              2 * μ ^ 2 * R_μ ^ 4 * (‖ψ (n + 1)‖ ^ 2 + ‖ψ (n - 1)‖ ^ 2) := by
          intro n
          have hψn : ‖ψ n‖ ≤ R_μ := (norm_apply_le ψ n).trans hψ
          have hψn_sq : ‖ψ n‖ ^ 2 ≤ R_μ ^ 2 := by nlinarith [norm_nonneg (ψ n)]
          simp only [combinedNonlin_apply, Complex.ofReal_zero, zero_mul, add_zero]
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_mul,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hμ, abs_of_nonneg (sq_nonneg ‖ψ n‖)]
          have hsum_nb : ‖ψ (n + 1) + ψ (n - 1)‖ ≤ ‖ψ (n + 1)‖ + ‖ψ (n - 1)‖ :=
            norm_add_le _ _
          have h1 : μ * ‖ψ n‖ ^ 2 * ‖ψ (n + 1) + ψ (n - 1)‖ ≤
              μ * R_μ ^ 2 * (‖ψ (n + 1)‖ + ‖ψ (n - 1)‖) := by
            calc
              μ * ‖ψ n‖ ^ 2 * ‖ψ (n + 1) + ψ (n - 1)‖
                ≤ μ * R_μ ^ 2 * ‖ψ (n + 1) + ψ (n - 1)‖ := by gcongr
              _ ≤ μ * R_μ ^ 2 * (‖ψ (n + 1)‖ + ‖ψ (n - 1)‖) := by gcongr
          have h2 : (‖ψ (n + 1)‖ + ‖ψ (n - 1)‖) ^ 2 ≤
              2 * (‖ψ (n + 1)‖ ^ 2 + ‖ψ (n - 1)‖ ^ 2) := by
            nlinarith [sq_nonneg (‖ψ (n + 1)‖ - ‖ψ (n - 1)‖)]
          calc
            (μ * ‖ψ n‖ ^ 2 * ‖ψ (n + 1) + ψ (n - 1)‖) ^ 2
              ≤ (μ * R_μ ^ 2 * (‖ψ (n + 1)‖ + ‖ψ (n - 1)‖)) ^ 2 := by gcongr
            _ = μ ^ 2 * R_μ ^ 4 * (‖ψ (n + 1)‖ + ‖ψ (n - 1)‖) ^ 2 := by ring
            _ ≤ μ ^ 2 * R_μ ^ 4 * (2 * (‖ψ (n + 1)‖ ^ 2 + ‖ψ (n - 1)‖ ^ 2)) := by gcongr
            _ = 2 * μ ^ 2 * R_μ ^ 4 * (‖ψ (n + 1)‖ ^ 2 + ‖ψ (n - 1)‖ ^ 2) := by ring
        have hsum_p : Summable (fun n : ℤ ↦ ‖ψ (n + 1)‖ ^ 2) :=
          ((Equiv.addRight (1 : ℤ)).summable_iff (f := fun n : ℤ ↦ ‖ψ n‖ ^ 2)).mpr
            (summable_norm_sq ψ)
        have hsum_m : Summable (fun n : ℤ ↦ ‖ψ (n - 1)‖ ^ 2) :=
          ((Equiv.subRight (1 : ℤ)).summable_iff (f := fun n : ℤ ↦ ‖ψ n‖ ^ 2)).mpr
            (summable_norm_sq ψ)
        have hle := (summable_norm_sq (combinedNonlin μ 0 ψ)).tsum_le_tsum hcoord
          ((hsum_p.add hsum_m).mul_left (2 * μ ^ 2 * R_μ ^ 4))
        have hp_eq : (∑' n : ℤ, ‖ψ (n + 1)‖ ^ 2) = ∑' n : ℤ, ‖ψ n‖ ^ 2 :=
          (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖ψ n‖ ^ 2)
        have hm_eq : (∑' n : ℤ, ‖ψ (n - 1)‖ ^ 2) = ∑' n : ℤ, ‖ψ n‖ ^ 2 :=
          (Equiv.subRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖ψ n‖ ^ 2)
        have hts : (∑' n : ℤ, ‖ψ n‖ ^ 2) = ‖ψ‖ ^ 2 := (norm_sq_eq_tsum ψ).symm
        rw [tsum_mul_left, Summable.tsum_add hsum_p hsum_m, hp_eq, hm_eq, hts] at hle
        exact hle.trans_eq (by ring)
      nlinarith [norm_nonneg (combinedNonlin μ 0 ψ), show 0 ≤ 2 * μ * R_μ ^ 2 * ‖ψ‖ by positivity]
    calc
      RCLike.re (inner ℂ (combinedNonlin μ 0 ψ) ψ)
        ≤ |RCLike.re (inner ℂ (combinedNonlin μ 0 ψ) ψ)| := le_abs_self _
      _ ≤ ‖inner ℂ (combinedNonlin μ 0 ψ) ψ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖combinedNonlin μ 0 ψ‖ * ‖ψ‖ := norm_inner_le_norm _ _
      _ ≤ (2 * μ * R_μ ^ 2 * ‖ψ‖) * ‖ψ‖ := mul_le_mul_of_nonneg_right hnorm_nl (norm_nonneg ψ)
      _ = 2 * μ * R_μ ^ 2 * ‖ψ‖ ^ 2 := by ring
  have hdamp : RCLike.re (inner ℂ ((δ : ℂ) • ψ) ψ) = δ * ‖ψ‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.conj_ofReal]
    norm_cast
  have hforce : -RCLike.re (inner ℂ (Complex.I • g) ψ) ≤ ‖g‖ * ‖ψ‖ := by
    have habs : |RCLike.re (inner ℂ (Complex.I • g) ψ)| ≤ ‖g‖ * ‖ψ‖ := by
      calc
        |RCLike.re (inner ℂ (Complex.I • g) ψ)|
          ≤ ‖inner ℂ (Complex.I • g) ψ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖Complex.I • g‖ * ‖ψ‖ := norm_inner_le_norm _ _
        _ = ‖g‖ * ‖ψ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    linarith [(abs_le.mp habs).1]
  rw [hsplit, inner_sub_left, inner_sub_left, inner_add_left,
    map_sub, map_sub, map_add, re_inner_neg_I_neighborSum_self, hdamp]
  linarith

/-- Young-inequality dissipation bound for `2 * Re ⟪alField μ δ g ψ, ψ⟫_ℂ` on
`Metric.closedBall 0 R_μ` (`main.tex` equations (33)–(36)). -/
theorem two_mul_re_inner_alField_le {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    {g ψ : LatticeL2} (hψ : ‖ψ‖ ≤ R_μ) :
    2 * RCLike.re (inner ℂ (alField μ δ g ψ) ψ) ≤
      -(δ - 4 * μ * R_μ ^ 2) * ‖ψ‖ ^ 2 + (4 / δ) * ‖g‖ ^ 2 := by
  have h1 : RCLike.re (inner ℂ (alField μ δ g ψ) ψ) ≤
      (2 * μ * R_μ ^ 2 - δ) * ‖ψ‖ ^ 2 + ‖g‖ * ‖ψ‖ :=
    re_inner_alField_le hμ hψ
  have hyoung : 2 * ‖g‖ * ‖ψ‖ ≤ δ * ‖ψ‖ ^ 2 + (4 / δ) * ‖g‖ ^ 2 := by
    have hsq : 2 * δ * ‖g‖ * ‖ψ‖ ≤ δ ^ 2 * ‖ψ‖ ^ 2 + 4 * ‖g‖ ^ 2 := by
      nlinarith [sq_nonneg (δ * ‖ψ‖ - ‖g‖), sq_nonneg ‖g‖]
    have hdiv := div_le_div_of_nonneg_right hsq hδ.le
    calc
      2 * ‖g‖ * ‖ψ‖ = (2 * δ * ‖g‖ * ‖ψ‖) / δ := by field_simp [hδ.ne']
      _ ≤ (δ ^ 2 * ‖ψ‖ ^ 2 + 4 * ‖g‖ ^ 2) / δ := hdiv
      _ = δ * ‖ψ‖ ^ 2 + (4 / δ) * ‖g‖ ^ 2 := by field_simp [hδ.ne']
  linarith

/-- Nonpositivity of `Re ⟪alField μ δ g ψ, ψ⟫_ℂ` in the regime `4 * μ * R_μ ^ 2 ≤ δ` and
`(2 / δ) * ‖g‖ ≤ ‖ψ‖` (valid sufficient condition replacing `main.tex` Lemma 4.1). -/
theorem re_inner_alField_nonpos_of_norm_ge {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR : 4 * μ * R_μ ^ 2 ≤ δ) {g ψ : LatticeL2} (hψ : ‖ψ‖ ≤ R_μ)
    (hg : (2 / δ) * ‖g‖ ≤ ‖ψ‖) :
    RCLike.re (inner ℂ (alField μ δ g ψ) ψ) ≤ 0 := by
  have h1 : RCLike.re (inner ℂ (alField μ δ g ψ) ψ) ≤
      (2 * μ * R_μ ^ 2 - δ) * ‖ψ‖ ^ 2 + ‖g‖ * ‖ψ‖ :=
    re_inner_alField_le hμ hψ
  have hg2 : 2 * ‖g‖ ≤ δ * ‖ψ‖ := by
    have hmul := mul_le_mul_of_nonneg_left hg hδ.le
    have hid : δ * ((2 / δ) * ‖g‖) = 2 * ‖g‖ := by field_simp [hδ.ne']
    linarith
  nlinarith [sq_nonneg ‖ψ‖, norm_nonneg ψ]

/-- Global continuity in time `s ↦ dfALSemigroup μ δ g s ψ₀`. -/
theorem continuous_dfALSemigroup_eval {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (g ψ₀ : LatticeL2) :
    Continuous (fun s ↦ dfALSemigroup μ δ g s ψ₀) := by
  have hcont_ici : ContinuousOn (fun s ↦ dfALSemigroup μ δ g s ψ₀) (Set.Ici 0) := fun s hs ↦
    (hasDerivWithinAt_dfALSemigroup hμ hδ g ψ₀ hs).continuousWithinAt
  have hcont_iic : ContinuousOn (fun s ↦ dfALSemigroup μ δ g s ψ₀) (Set.Iic 0) :=
    continuousOn_const.congr fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hneg
      · exact dfALSemigroup_zero μ δ g ψ₀
      · exact dfALSemigroup_of_neg μ δ g hneg ψ₀
  exact continuous_iff_continuousAt.mpr fun s ↦ by
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · exact (hcont_iic s hlt.le).continuousAt (Iic_mem_nhds hlt)
    · rw [continuousAt_iff_continuous_left'_right']
      exact ⟨(hcont_iic 0 (le_rfl : (0 : ℝ) ≤ 0)).mono Set.Iio_subset_Iic_self,
        (hcont_ici 0 (le_rfl : (0 : ℝ) ≤ 0)).mono Set.Ioi_subset_Ici_self⟩
    · exact (hcont_ici s hgt.le).continuousAt (Ici_mem_nhds hgt)

private lemma norm_sq_dfALSemigroup_closedBall_le_of_lt {μ δ R_μ : ℝ}
    (hμ : 0 ≤ μ) (hδ : 0 < δ) (hR : 4 * μ * R_μ ^ 2 < δ)
    {g : LatticeL2} (hg : alAsymRadiusSq μ δ R_μ g < R_μ ^ 2)
    {ψ₀ : LatticeL2} (hψ₀ : ψ₀ ∈ Metric.closedBall 0 R_μ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖dfALSemigroup μ δ g t ψ₀‖ ^ 2 ≤
      ‖ψ₀‖ ^ 2 * Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t) +
        alAsymRadiusSq μ δ R_μ g * (1 - Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t)) := by
  let lam : ℝ := δ - 4 * μ * R_μ ^ 2
  have hlam : 0 < lam := sub_pos.mpr hR
  let rhoSq : ℝ := alAsymRadiusSq μ δ R_μ g
  have hrho_nonneg : 0 ≤ rhoSq := alAsymRadiusSq_nonneg hδ hR g
  have hrho_mul : lam * rhoSq = (4 / δ) * ‖g‖ ^ 2 := by
    dsimp [rhoSq, alAsymRadiusSq, lam]
    field_simp [hδ.ne', hlam.ne']
  have hgap : (4 / δ) * ‖g‖ ^ 2 < lam * R_μ ^ 2 := by
    rw [← hrho_mul]
    exact mul_lt_mul_of_pos_left hg hlam
  let ψ : ℝ → LatticeL2 := fun s ↦ dfALSemigroup μ δ g s ψ₀
  have hψ0 : ψ 0 = ψ₀ := dfALSemigroup_zero μ δ g ψ₀
  have hψ0_norm : ‖ψ 0‖ ≤ R_μ := by
    rw [hψ0]
    simpa [Metric.mem_closedBall, dist_zero_right] using hψ₀
  have hcont_ψ : Continuous ψ := continuous_dfALSemigroup_eval hμ hδ g ψ₀
  have hball_all : ∀ s ∈ Set.Icc 0 t, ‖ψ s‖ ≤ R_μ := by
    intro s hs
    have hsq_le : ‖ψ s‖ ^ 2 ≤ R_μ ^ 2 := by
      by_contra hgt_s
      push Not at hgt_s
      let S := {u ∈ Set.Icc 0 s | ‖ψ u‖ ^ 2 ≤ R_μ ^ 2}
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hs.1⟩, by nlinarith [norm_nonneg (ψ 0)]⟩
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isClosed_le (hcont_ψ.norm.pow 2) continuous_const)
      have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)
      obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_comp.exists_isMaxOn hS_ne continuousOn_id
      have ht₀_lt : t₀ < s := by
        rcases eq_or_lt_of_le ht₀_mem.1.2 with rfl | hlt
        · linarith [ht₀_mem.2]
        · exact hlt
      have hgt_on : ∀ u ∈ Set.Ioc t₀ s, R_μ ^ 2 < ‖ψ u‖ ^ 2 := by
        intro u hu
        by_contra hle_u
        push Not at hle_u
        exact not_lt_of_ge (ht₀_max ⟨⟨ht₀_mem.1.1.trans hu.1.le, hu.2⟩, hle_u⟩) hu.1
      have hcont_sq : Continuous (fun u ↦ ‖ψ u‖ ^ 2) := hcont_ψ.norm.pow 2
      have hval_t₀ : ‖ψ t₀‖ ^ 2 = R_μ ^ 2 := by
        refine le_antisymm ht₀_mem.2 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        rcases Metric.continuousAt_iff.mp (hcont_sq.continuousAt (x := t₀)) ε hε with
          ⟨d, hd_pos, hd_sub⟩
        let u := min s (t₀ + d / 2)
        have hu_gt : t₀ < u := lt_min ht₀_lt (by linarith)
        have hu_le_s : u ≤ s := min_le_left _ _
        have hu_dist : dist u t₀ < d := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
          have : u ≤ t₀ + d / 2 := min_le_right _ _
          linarith
        have hdiff := hd_sub hu_dist
        rw [Real.dist_eq, abs_lt] at hdiff
        have hgt_u := hgt_on u ⟨hu_gt, hu_le_s⟩
        linarith
      let gap : ℝ := lam * R_μ ^ 2 - (4 / δ) * ‖g‖ ^ 2
      have hgap_pos : 0 < gap := sub_pos.mpr hgap
      let η : ℝ := min (gap / (4 * μ * R_μ ^ 2 + 1)) (lam / (4 * μ + 1))
      have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      rcases Metric.continuousAt_iff.mp (hcont_sq.continuousAt (x := t₀)) η hη_pos with
        ⟨d, hd_pos, hd_sub⟩
      let t₁ := min s (t₀ + d / 2)
      have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
      have ht₁_le_s : t₁ ≤ s := min_le_left _ _
      have hsub_t₁ : ∀ u ∈ Set.Icc t₀ t₁, ‖ψ u‖ ^ 2 ≤ R_μ ^ 2 + η := by
        intro u hu
        have hu_dist : dist u t₀ < d := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          have : t₁ ≤ t₀ + d / 2 := min_le_right _ _
          linarith [hu.2]
        have hdiff := hd_sub hu_dist
        rw [Real.dist_eq, abs_lt] at hdiff
        linarith [hval_t₀]
      let R₁ : ℝ := Real.sqrt (R_μ ^ 2 + η)
      have hR₁_sq : R₁ ^ 2 = R_μ ^ 2 + η := Real.sq_sqrt (by positivity)
      have hR₁_bound : ∀ u ∈ Set.Icc t₀ t₁, ‖ψ u‖ ≤ R₁ := by
        intro u hu
        have h1 := hsub_t₁ u hu
        nlinarith [norm_nonneg (ψ u), Real.sqrt_nonneg (R_μ ^ 2 + η)]
      have hdiff_on : DifferentiableOn ℝ (fun u ↦ ‖ψ u‖ ^ 2) (interior (Set.Icc t₀ t₁)) := by
        rw [interior_Icc]
        intro u hu
        have hu_pos : 0 < u := ht₀_mem.1.1.trans_lt hu.1
        have hd_sq := hasDerivAt_norm_sq_of_hasDerivAt
          (φ' := fun r ↦ alField μ δ g (ψ r))
          (hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ hu_pos)
        exact hd_sq.differentiableAt.differentiableWithinAt
      have hnonpos : ∀ u ∈ interior (Set.Icc t₀ t₁), deriv (fun r ↦ ‖ψ r‖ ^ 2) u ≤ 0 := by
        rw [interior_Icc]
        intro u hu
        have hu_pos : 0 < u := ht₀_mem.1.1.trans_lt hu.1
        have hd := hasDerivAt_norm_sq_of_hasDerivAt
          (φ' := fun r ↦ alField μ δ g (ψ r))
          (hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ hu_pos)
        rw [hd.deriv]
        have hbnd := two_mul_re_inner_alField_le hμ hδ (g := g)
          (hR₁_bound u (Set.Ioo_subset_Icc_self hu))
        have hu_gt_R : R_μ ^ 2 < ‖ψ u‖ ^ 2 :=
          hgt_on u ⟨hu.1, hu.2.le.trans ht₁_le_s⟩
        have hη_le_gap : η ≤ gap / (4 * μ * R_μ ^ 2 + 1) := min_le_left _ _
        have hη_le_lam : η ≤ lam / (4 * μ + 1) := min_le_right _ _
        have hmul_gap : η * (4 * μ * R_μ ^ 2 + 1) ≤ gap := by
          have := mul_le_mul_of_nonneg_right hη_le_gap (by positivity : 0 ≤ 4 * μ * R_μ ^ 2 + 1)
          rwa [div_mul_cancel₀ gap (by positivity)] at this
        have hmul_lam : η * (4 * μ + 1) ≤ lam := by
          have := mul_le_mul_of_nonneg_right hη_le_lam (by positivity : 0 ≤ 4 * μ + 1)
          rwa [div_mul_cancel₀ lam (by positivity)] at this
        have h4μ_eta : 4 * μ * η ≤ lam := by nlinarith [hη_pos]
        have h4μR_eta : 4 * μ * R_μ ^ 2 * η ≤ gap := by nlinarith [hη_pos]
        have hlam₁ : 0 ≤ δ - 4 * μ * R₁ ^ 2 := by
          have hrew : δ - 4 * μ * R₁ ^ 2 = lam - 4 * μ * η := by
            rw [hR₁_sq]; dsimp [lam]; ring
          linarith
        have hstep1 :
            -(δ - 4 * μ * R₁ ^ 2) * ‖ψ u‖ ^ 2 + (4 / δ) * ‖g‖ ^ 2 ≤
              -(δ - 4 * μ * R₁ ^ 2) * R_μ ^ 2 + (4 / δ) * ‖g‖ ^ 2 := by
          nlinarith
        have hstep2 :
            -(δ - 4 * μ * R₁ ^ 2) * R_μ ^ 2 + (4 / δ) * ‖g‖ ^ 2 ≤ 0 := by
          have hrew :
              -(δ - 4 * μ * R₁ ^ 2) * R_μ ^ 2 + (4 / δ) * ‖g‖ ^ 2 =
                4 * μ * R_μ ^ 2 * η - gap := by
            rw [hR₁_sq]; dsimp [gap, lam]; ring
          linarith
        linarith
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hcont_sq.continuousOn
        hdiff_on hnonpos (Set.left_mem_Icc.mpr ht₁_gt.le) (Set.right_mem_Icc.mpr ht₁_gt.le)
        ht₁_gt.le
      have ht₁_gt_R : R_μ ^ 2 < ‖ψ t₁‖ ^ 2 := hgt_on t₁ ⟨ht₁_gt, ht₁_le_s⟩
      linarith [hval_t₀]
    nlinarith [norm_nonneg (ψ s), (norm_nonneg (ψ 0)).trans hψ0_norm]
  let w : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * (‖ψ s‖ ^ 2 - rhoSq)
  have hw_cont : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hcont_ψ.norm.pow 2).sub continuous_const)
  have hw_diff : DifferentiableOn ℝ w (interior (Set.Icc 0 t)) := by
    rw [interior_Icc]
    intro s hs
    have hd_sq := hasDerivAt_norm_sq_of_hasDerivAt
      (φ' := fun r ↦ alField μ δ g (ψ r))
      (hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ hs.1)
    have hexp : HasDerivAt (fun u ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id s).const_mul lam).exp
    exact (hexp.mul (hd_sq.sub_const rhoSq)).differentiableAt.differentiableWithinAt
  have hw_nonpos : ∀ s ∈ interior (Set.Icc 0 t), deriv w s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    have hd_sq := hasDerivAt_norm_sq_of_hasDerivAt
      (φ' := fun r ↦ alField μ δ g (ψ r))
      (hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ hs.1)
    have hexp : HasDerivAt (fun u ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id s).const_mul lam).exp
    have hw_d : HasDerivAt w _ s := hexp.mul (hd_sq.sub_const rhoSq)
    rw [hw_d.deriv]
    have hbnd := two_mul_re_inner_alField_le hμ hδ (g := g)
      (hball_all s (Set.Ioo_subset_Icc_self hs))
    have hlin : lam * (‖ψ s‖ ^ 2 - rhoSq) +
        2 * RCLike.re (inner ℂ (alField μ δ g (ψ s)) (ψ s)) ≤ 0 := by
      dsimp [lam] at hbnd hrho_mul ⊢
      linarith
    calc
      Real.exp (lam * s) * lam * (‖ψ s‖ ^ 2 - rhoSq) +
          Real.exp (lam * s) * (2 * RCLike.re (inner ℂ (alField μ δ g (ψ s)) (ψ s)))
        = Real.exp (lam * s) *
            (lam * (‖ψ s‖ ^ 2 - rhoSq) +
              2 * RCLike.re (inner ℂ (alField μ δ g (ψ s)) (ψ s))) := by ring
      _ ≤ Real.exp (lam * s) * 0 := mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = 0 := mul_zero _
  have hw_anti : w t ≤ w 0 :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hw_cont.continuousOn hw_diff hw_nonpos
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  dsimp [w] at hw_anti
  simp only [mul_zero, Real.exp_zero, one_mul, hψ0] at hw_anti
  have hexp_inv : (Real.exp (lam * t))⁻¹ = Real.exp (-lam * t) := by
    rw [← Real.exp_neg]
    ring_nf
  have h1 : ‖ψ t‖ ^ 2 - rhoSq ≤ (‖ψ₀‖ ^ 2 - rhoSq) * Real.exp (-lam * t) := by
    have hmul := mul_le_mul_of_nonneg_left hw_anti (inv_nonneg.mpr (Real.exp_pos (lam * t)).le)
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (lam * t)).ne', one_mul, hexp_inv,
      mul_comm] at hmul
    exact hmul
  change ‖ψ t‖ ^ 2 ≤ ‖ψ₀‖ ^ 2 * Real.exp (-lam * t) + rhoSq * (1 - Real.exp (-lam * t))
  linarith

private lemma dist_dfALSemigroup_forcing_le {μ δ R : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    {L : ℝ≥0} {g₁ : LatticeL2}
    (hL : LipschitzOnWith L (combinedField μ 0 δ g₁) (Metric.closedBall 0 R))
    (g₂ ψ₀ : LatticeL2) {t : ℝ} (ht : 0 ≤ t)
    (h1 : ∀ s ∈ Set.Icc 0 t, ‖dfALSemigroup μ δ g₁ s ψ₀‖ ≤ R)
    (h2 : ∀ s ∈ Set.Icc 0 t, ‖dfALSemigroup μ δ g₂ s ψ₀‖ ≤ R) :
    ‖dfALSemigroup μ δ g₁ t ψ₀ - dfALSemigroup μ δ g₂ t ψ₀‖ ≤
      Real.exp (((L : ℝ) + 1) * t) * ‖g₁ - g₂‖ := by
  let K : ℝ := (L : ℝ) + 1
  have hK : 0 < K := by positivity
  let ψ₁ : ℝ → LatticeL2 := fun s ↦ dfALSemigroup μ δ g₁ s ψ₀
  let ψ₂ : ℝ → LatticeL2 := fun s ↦ dfALSemigroup μ δ g₂ s ψ₀
  let d : ℝ → LatticeL2 := fun s ↦ ψ₁ s - ψ₂ s
  have hd0 : d 0 = 0 := by simp [d, ψ₁, ψ₂]
  have hd_deriv : ∀ s ≥ 0,
      HasDerivWithinAt d (alField μ δ g₁ (ψ₁ s) - alField μ δ g₂ (ψ₂ s)) (Set.Ici 0) s :=
    fun s hs ↦
      (hasDerivWithinAt_dfALSemigroup hμ hδ g₁ ψ₀ hs).sub
        (hasDerivWithinAt_dfALSemigroup hμ hδ g₂ ψ₀ hs)
  have hcont_d : Continuous d :=
    (continuous_dfALSemigroup_eval hμ hδ g₁ ψ₀).sub
      (continuous_dfALSemigroup_eval hμ hδ g₂ ψ₀)
  let w : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * ‖d s‖
  have hw_cont : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont_d.norm
  have hw_le : ∀ s ∈ Set.Icc 0 t, w s ≤ ‖g₁ - g₂‖ := by
    intro s hs
    have hbound : ‖d s‖ ≤ ‖g₁ - g₂‖ * Real.exp (K * s) := by
      by_contra hgt
      push Not at hgt
      let B : ℝ := ‖g₁ - g₂‖
      let S := {u ∈ Set.Icc 0 s | w u ≤ B}
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hs.1⟩, by
        simp only [w, mul_zero, Real.exp_zero, hd0, norm_zero, B]
        exact norm_nonneg _⟩
      have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hw_cont continuous_const)
      have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)
      obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_comp.exists_isMaxOn hS_ne continuousOn_id
      have hws_gt : B < w s := by
        have hmul := mul_lt_mul_of_pos_left hgt (Real.exp_pos (-K * s))
        have hexp1 : Real.exp (-K * s) * (B * Real.exp (K * s)) = B := by
          rw [mul_left_comm, ← Real.exp_add]
          simp
        dsimp [w]
        linarith
      have ht₀_lt : t₀ < s := by
        rcases eq_or_lt_of_le ht₀_mem.1.2 with rfl | hlt
        · linarith [ht₀_mem.2]
        · exact hlt
      have hgt_on : ∀ u ∈ Set.Ioc t₀ s, B < w u := by
        intro u hu
        by_contra hle_u
        push Not at hle_u
        exact not_lt_of_ge (ht₀_max ⟨⟨ht₀_mem.1.1.trans hu.1.le, hu.2⟩, hle_u⟩) hu.1
      have hd_pos_on : ∀ u ∈ Set.Ioo t₀ s, 0 < ‖d u‖ := by
        intro u hu
        have hwu : B < w u := hgt_on u ⟨hu.1, hu.2.le⟩
        have hB0 : 0 ≤ B := norm_nonneg _
        by_contra hle0
        push Not at hle0
        have h0 : ‖d u‖ = 0 := le_antisymm hle0 (norm_nonneg _)
        simp [w, h0] at hwu
        linarith
      have hw_diff : DifferentiableOn ℝ w (interior (Set.Icc t₀ s)) := by
        rw [interior_Icc]
        intro u hu
        have hu_pos : 0 < u := ht₀_mem.1.1.trans_lt hu.1
        have hd_at : HasDerivAt d (alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u)) u :=
          (hd_deriv u hu_pos.le).hasDerivAt (Ici_mem_nhds hu_pos)
        have hnorm_at : DifferentiableAt ℝ (fun r ↦ ‖d r‖) u :=
          hd_at.differentiableAt.norm ℝ (norm_ne_zero_iff.mp (hd_pos_on u hu).ne')
        have hexp_at : DifferentiableAt ℝ (fun r ↦ Real.exp (-K * r)) u :=
          (Real.differentiable_exp.comp (differentiable_id.const_mul (-K))) u
        exact (hexp_at.mul hnorm_at).differentiableWithinAt
      have hw_nonpos : ∀ u ∈ interior (Set.Icc t₀ s), deriv w u ≤ 0 := by
        rw [interior_Icc]
        intro u hu
        have hu_pos : 0 < u := ht₀_mem.1.1.trans_lt hu.1
        have hd_at : HasDerivAt d (alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u)) u :=
          (hd_deriv u hu_pos.le).hasDerivAt (Ici_mem_nhds hu_pos)
        have hdiff_bound :
            ‖alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u)‖ ≤
              (L : ℝ) * ‖d u‖ + ‖g₁ - g₂‖ := by
          have hsplit_f :
              alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u) =
                (combinedField μ 0 δ g₁ (ψ₁ u) - combinedField μ 0 δ g₁ (ψ₂ u)) -
                  Complex.I • (g₁ - g₂) := by
            ext n
            simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              alField_apply, combinedField_apply, Complex.ofReal_zero, zero_mul, add_zero]
            ring
          have hmem₁ : ψ₁ u ∈ Metric.closedBall 0 R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              h1 u ⟨hu_pos.le, hu.2.le.trans hs.2⟩
          have hmem₂ : ψ₂ u ∈ Metric.closedBall 0 R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              h2 u ⟨hu_pos.le, hu.2.le.trans hs.2⟩
          have hlip := hL.dist_le_mul (ψ₁ u) hmem₁ (ψ₂ u) hmem₂
          rw [dist_eq_norm, dist_eq_norm] at hlip
          rw [hsplit_f]
          calc
            ‖(combinedField μ 0 δ g₁ (ψ₁ u) - combinedField μ 0 δ g₁ (ψ₂ u)) -
                Complex.I • (g₁ - g₂)‖
              ≤ ‖combinedField μ 0 δ g₁ (ψ₁ u) - combinedField μ 0 δ g₁ (ψ₂ u)‖ +
                  ‖Complex.I • (g₁ - g₂)‖ := norm_sub_le _ _
            _ ≤ (L : ℝ) * ‖d u‖ + ‖g₁ - g₂‖ := by
                rw [norm_smul, Complex.norm_I, one_mul]
                linarith
        have hnorm_sq_at := hasDerivAt_norm_sq_of_hasDerivAt
          (φ' := fun r ↦ alField μ δ g₁ (ψ₁ r) - alField μ δ g₂ (ψ₂ r)) hd_at
        have hdu_pos : 0 < ‖d u‖ := hd_pos_on u hu
        have hnorm_at :
            HasDerivAt (fun r ↦ ‖d r‖)
              (RCLike.re (inner ℂ (alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u)) (d u)) /
                ‖d u‖) u := by
          have hsqrt :
              HasDerivAt (fun r ↦ Real.sqrt (‖d r‖ ^ 2))
                (1 / (2 * Real.sqrt (‖d u‖ ^ 2)) *
                  (2 * RCLike.re (inner ℂ (alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u)) (d u))))
                u :=
            (Real.hasDerivAt_sqrt (sq_pos_of_pos hdu_pos).ne').comp u hnorm_sq_at
          have heq_fn : (fun r ↦ Real.sqrt (‖d r‖ ^ 2)) = fun r ↦ ‖d r‖ := by
            ext r
            exact Real.sqrt_sq (norm_nonneg _)
          rw [heq_fn] at hsqrt
          refine hsqrt.congr_deriv ?_
          rw [Real.sqrt_sq hdu_pos.le]
          field_simp [hdu_pos.ne']
        have hexp_at : HasDerivAt (fun r ↦ Real.exp (-K * r)) (Real.exp (-K * u) * (-K)) u := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            ((hasDerivAt_id u).const_mul (-K)).exp
        have hw_d : HasDerivAt w _ u := hexp_at.mul hnorm_at
        rw [hw_d.deriv]
        have hre_le :
            RCLike.re (inner ℂ (alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u)) (d u)) / ‖d u‖ ≤
              (L : ℝ) * ‖d u‖ + ‖g₁ - g₂‖ := by
          have hcs :
              RCLike.re (inner ℂ (alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u)) (d u)) ≤
                ‖alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u)‖ * ‖d u‖ :=
            (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
          exact (div_le_iff₀ hdu_pos).mpr
            (hcs.trans (mul_le_mul_of_nonneg_right hdiff_bound hdu_pos.le))
        have hwu_gt : B < w u := hgt_on u ⟨hu.1, hu.2.le⟩
        have hg_lt_du : ‖g₁ - g₂‖ < ‖d u‖ := by
          have hexp_le1 : Real.exp (-K * u) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hu_pos.le])
          have hw_le_du : w u ≤ ‖d u‖ := by
            dsimp [w]
            calc
              Real.exp (-K * u) * ‖d u‖ ≤ 1 * ‖d u‖ := by gcongr
              _ = ‖d u‖ := one_mul _
          exact hwu_gt.trans_le hw_le_du
        have h1 :
            Real.exp (-K * u) * (-K) * ‖d u‖ +
              Real.exp (-K * u) * ((L : ℝ) * ‖d u‖ + ‖g₁ - g₂‖) ≤ 0 := by
          have hrew :
              Real.exp (-K * u) * (-K) * ‖d u‖ +
                Real.exp (-K * u) * ((L : ℝ) * ‖d u‖ + ‖g₁ - g₂‖) =
                  Real.exp (-K * u) * (‖g₁ - g₂‖ - ‖d u‖) := by
            dsimp [K]
            ring
          rw [hrew]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
        calc
          Real.exp (-K * u) * (-K) * ‖d u‖ +
              Real.exp (-K * u) *
                (RCLike.re (inner ℂ (alField μ δ g₁ (ψ₁ u) - alField μ δ g₂ (ψ₂ u)) (d u)) /
                  ‖d u‖)
            ≤ Real.exp (-K * u) * (-K) * ‖d u‖ +
                Real.exp (-K * u) * ((L : ℝ) * ‖d u‖ + ‖g₁ - g₂‖) := by gcongr
          _ ≤ 0 := h1
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ s) hw_cont.continuousOn
        hw_diff hw_nonpos (Set.left_mem_Icc.mpr ht₀_lt.le) (Set.right_mem_Icc.mpr ht₀_lt.le)
        ht₀_lt.le
      linarith [ht₀_mem.2]
    have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-K * s)).le
    have hexp1 : Real.exp (-K * s) * (‖g₁ - g₂‖ * Real.exp (K * s)) = ‖g₁ - g₂‖ := by
      rw [mul_left_comm, ← Real.exp_add]
      simp
    dsimp [w]
    linarith
  have hwt := hw_le t ⟨ht, (le_rfl : t ≤ t)⟩
  have hmul := mul_le_mul_of_nonneg_left hwt (Real.exp_pos (K * t)).le
  have hexp1 : Real.exp (K * t) * w t = ‖d t‖ := by
    dsimp [w]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  linarith

/-- **Forward invariance of `Metric.closedBall 0 R_μ`**: under `0 ≤ μ`, `0 < δ`, `0 < R_μ`,
`4 * μ * R_μ ^ 2 < δ`, and `alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2`, the closed ball of radius `R_μ`
is forward invariant under `dfALSemigroup μ δ g`. -/
theorem mapsTo_dfALSemigroup_closedBall {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR_pos : 0 < R_μ) (hR : 4 * μ * R_μ ^ 2 < δ)
    {g : LatticeL2} (hg : alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    Set.MapsTo (dfALSemigroup μ δ g t) (Metric.closedBall 0 R_μ) (Metric.closedBall 0 R_μ) := by
  intro ψ₀ hψ₀
  rw [Metric.mem_closedBall, dist_zero_right]
  have hψ₀_norm : ‖ψ₀‖ ≤ R_μ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hψ₀
  rcases lt_or_eq_of_le hg with hg_lt | hg_eq
  · have hsq := norm_sq_dfALSemigroup_closedBall_le_of_lt hμ hδ hR hg_lt hψ₀ ht
    have hlam : 0 < δ - 4 * μ * R_μ ^ 2 := sub_pos.mpr hR
    have hexp_le : Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp_nonneg : 0 ≤ Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t) := (Real.exp_pos _).le
    have h1m_nonneg : 0 ≤ 1 - Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t) := by linarith
    have hsq_le : ‖dfALSemigroup μ δ g t ψ₀‖ ^ 2 ≤ R_μ ^ 2 := by
      calc
        ‖dfALSemigroup μ δ g t ψ₀‖ ^ 2
          ≤ ‖ψ₀‖ ^ 2 * Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t) +
              alAsymRadiusSq μ δ R_μ g * (1 - Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t)) := hsq
        _ ≤ R_μ ^ 2 * Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t) +
              R_μ ^ 2 * (1 - Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t)) := by
            have hψ₀_sq : ‖ψ₀‖ ^ 2 ≤ R_μ ^ 2 := by nlinarith [norm_nonneg ψ₀]
            gcongr
        _ = R_μ ^ 2 := by ring
    nlinarith [norm_nonneg (dfALSemigroup μ δ g t ψ₀)]
  · have hR1 : 0 ≤ R_μ + 1 := by linarith
    let R_big : ℝ := max (R_μ + 1) (alRadiusBound μ δ g ψ₀ t)
    have hR_big : 0 ≤ R_big := le_trans hR1 (le_max_left _ _)
    have hbdd_g : ∀ s ∈ Set.Icc 0 t, ‖dfALSemigroup μ δ g s ψ₀‖ ≤ R_big := by
      intro s hs
      have hmono : alRadiusBound μ δ g ψ₀ (max s 0) ≤ alRadiusBound μ δ g ψ₀ t :=
        alRadiusBound_mono μ hδ g ψ₀ (max_le hs.2 ht)
      have hs_eq : dfALSemigroup μ δ g s ψ₀ =
          cutoffFlow μ 0 δ g (alRadiusBound_nonneg μ δ g ψ₀ (max s 0)) ψ₀ s :=
        dfALSemigroup_of_nonneg μ δ g hs.1 ψ₀
      rw [hs_eq]
      exact (norm_cutoffFlow_al_le hμ hδ _ g ψ₀ hs.1 (le_max_left s 0)).trans
        (hmono.trans (le_max_right _ _))
    have hbdd_θ : ∀ (n : ℕ), ∀ s ∈ Set.Icc 0 t,
        ‖dfALSemigroup μ δ (((n : ℝ) / ((n : ℝ) + 1)) • g) s ψ₀‖ ≤ R_μ := by
      intro n s hs
      let θ : ℝ := (n : ℝ) / ((n : ℝ) + 1)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hgθ_lt : alAsymRadiusSq μ δ R_μ (θ • g) < R_μ ^ 2 := by
        have hnorm_θ : ‖θ • g‖ ^ 2 = θ ^ 2 * ‖g‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hθ0, mul_pow]
        have hrew : alAsymRadiusSq μ δ R_μ (θ • g) = θ ^ 2 * alAsymRadiusSq μ δ R_μ g := by
          dsimp [alAsymRadiusSq]
          rw [hnorm_θ]
          ring
        rw [hrew, hg_eq]
        have hθ_sq : θ ^ 2 < 1 := by nlinarith
        nlinarith [sq_pos_of_pos hR_pos]
      have hsq := norm_sq_dfALSemigroup_closedBall_le_of_lt hμ hδ hR hgθ_lt hψ₀ hs.1
      have hlam : 0 < δ - 4 * μ * R_μ ^ 2 := sub_pos.mpr hR
      have hexp_le : Real.exp (-(δ - 4 * μ * R_μ ^ 2) * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hexp_nonneg : 0 ≤ Real.exp (-(δ - 4 * μ * R_μ ^ 2) * s) := (Real.exp_pos _).le
      have h1m_nonneg : 0 ≤ 1 - Real.exp (-(δ - 4 * μ * R_μ ^ 2) * s) := by linarith
      have hsq_le : ‖dfALSemigroup μ δ (θ • g) s ψ₀‖ ^ 2 ≤ R_μ ^ 2 := by
        calc
          ‖dfALSemigroup μ δ (θ • g) s ψ₀‖ ^ 2
            ≤ ‖ψ₀‖ ^ 2 * Real.exp (-(δ - 4 * μ * R_μ ^ 2) * s) +
                alAsymRadiusSq μ δ R_μ (θ • g) *
                  (1 - Real.exp (-(δ - 4 * μ * R_μ ^ 2) * s)) := hsq
          _ ≤ R_μ ^ 2 * Real.exp (-(δ - 4 * μ * R_μ ^ 2) * s) +
                R_μ ^ 2 * (1 - Real.exp (-(δ - 4 * μ * R_μ ^ 2) * s)) := by
              have hψ₀_sq : ‖ψ₀‖ ^ 2 ≤ R_μ ^ 2 := by nlinarith [norm_nonneg ψ₀]
              gcongr
          _ = R_μ ^ 2 := by ring
      nlinarith [norm_nonneg (dfALSemigroup μ δ (θ • g) s ψ₀)]
    obtain ⟨L, hL⟩ := lipschitzOnWith_combinedField_closedBall μ 0 δ g hR_big
    let K : ℝ := (L : ℝ) + 1
    let C_unif : ℝ := Real.exp (K * t)
    have hC_unif : 0 ≤ C_unif := by positivity
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (C_unif * ‖g‖ / ε)
    let θ : ℝ := (n : ℝ) / ((n : ℝ) + 1)
    have hdiff_g : g - θ • g = (1 / ((n : ℝ) + 1)) • g := by
      have hid : (1 : ℝ) - θ = 1 / ((n : ℝ) + 1) := by
        dsimp [θ]
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        ring
      calc
        g - θ • g = (1 : ℝ) • g - θ • g := by rw [one_smul]
        _ = ((1 : ℝ) - θ) • g := (sub_smul 1 θ g).symm
        _ = (1 / ((n : ℝ) + 1)) • g := by rw [hid]
    have hnorm_g : ‖g - θ • g‖ = (1 / ((n : ℝ) + 1)) * ‖g‖ := by
      rw [hdiff_g, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hdist_n :
        ‖dfALSemigroup μ δ g t ψ₀ - dfALSemigroup μ δ (θ • g) t ψ₀‖ ≤
          C_unif * ‖g - θ • g‖ :=
      dist_dfALSemigroup_forcing_le hμ hδ hL (θ • g) ψ₀ ht hbdd_g
        (fun s hs ↦ (hbdd_θ n s hs).trans
          (by linarith [le_max_left (R_μ + 1) (alRadiusBound μ δ g ψ₀ t)]))
    have hsmall : C_unif * ‖g - θ • g‖ ≤ ε := by
      have hdiv : C_unif * ‖g‖ / ε < (n : ℝ) + 1 := hn.trans (by linarith)
      have hmul := (div_lt_iff₀ hε).mp hdiv
      rw [hnorm_g]
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show C_unif * ((1 / ((n : ℝ) + 1)) * ‖g‖) = (C_unif * ‖g‖) / ((n : ℝ) + 1) by ring]
      exact (div_le_iff₀ hpos_n).mpr (by nlinarith)
    calc
      ‖dfALSemigroup μ δ g t ψ₀‖
        ≤ ‖dfALSemigroup μ δ (θ • g) t ψ₀‖ +
            ‖dfALSemigroup μ δ g t ψ₀ - dfALSemigroup μ δ (θ • g) t ψ₀‖ :=
          norm_le_insert' _ _
      _ ≤ R_μ + ε :=
          add_le_add (hbdd_θ n t ⟨ht, (le_rfl : t ≤ t)⟩) (hdist_n.trans hsmall)

/-- **Gronwall energy decay on `Metric.closedBall 0 R_μ`** (`main.tex` equation (37)). -/
theorem norm_sq_dfALSemigroup_closedBall_le {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR_pos : 0 < R_μ) (hR : 4 * μ * R_μ ^ 2 < δ)
    {g : LatticeL2} (hg : alAsymRadiusSq μ δ R_μ g ≤ R_μ ^ 2)
    {ψ₀ : LatticeL2} (hψ₀ : ψ₀ ∈ Metric.closedBall 0 R_μ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖dfALSemigroup μ δ g t ψ₀‖ ^ 2 ≤
      ‖ψ₀‖ ^ 2 * Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t) +
        alAsymRadiusSq μ δ R_μ g * (1 - Real.exp (-(δ - 4 * μ * R_μ ^ 2) * t)) := by
  let lam : ℝ := δ - 4 * μ * R_μ ^ 2
  have hlam : 0 < lam := sub_pos.mpr hR
  let rhoSq : ℝ := alAsymRadiusSq μ δ R_μ g
  have hrho_mul : lam * rhoSq = (4 / δ) * ‖g‖ ^ 2 := by
    dsimp [rhoSq, alAsymRadiusSq, lam]
    field_simp [hδ.ne', hlam.ne']
  let ψ : ℝ → LatticeL2 := fun s ↦ dfALSemigroup μ δ g s ψ₀
  have hψ0 : ψ 0 = ψ₀ := dfALSemigroup_zero μ δ g ψ₀
  have hcont_ψ : Continuous ψ := continuous_dfALSemigroup_eval hμ hδ g ψ₀
  have hball_all : ∀ s ∈ Set.Icc 0 t, ‖ψ s‖ ≤ R_μ := fun s hs ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      mapsTo_dfALSemigroup_closedBall hμ hδ hR_pos hR hg hs.1 hψ₀
  let w : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * (‖ψ s‖ ^ 2 - rhoSq)
  have hw_cont : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hcont_ψ.norm.pow 2).sub continuous_const)
  have hw_diff : DifferentiableOn ℝ w (interior (Set.Icc 0 t)) := by
    rw [interior_Icc]
    intro s hs
    have hd_sq := hasDerivAt_norm_sq_of_hasDerivAt
      (φ' := fun r ↦ alField μ δ g (ψ r))
      (hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ hs.1)
    have hexp : HasDerivAt (fun u ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id s).const_mul lam).exp
    exact (hexp.mul (hd_sq.sub_const rhoSq)).differentiableAt.differentiableWithinAt
  have hw_nonpos : ∀ s ∈ interior (Set.Icc 0 t), deriv w s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    have hd_sq := hasDerivAt_norm_sq_of_hasDerivAt
      (φ' := fun r ↦ alField μ δ g (ψ r))
      (hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ hs.1)
    have hexp : HasDerivAt (fun u ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id s).const_mul lam).exp
    have hw_d : HasDerivAt w _ s := hexp.mul (hd_sq.sub_const rhoSq)
    rw [hw_d.deriv]
    have hbnd := two_mul_re_inner_alField_le hμ hδ (g := g)
      (hball_all s (Set.Ioo_subset_Icc_self hs))
    have hlin : lam * (‖ψ s‖ ^ 2 - rhoSq) +
        2 * RCLike.re (inner ℂ (alField μ δ g (ψ s)) (ψ s)) ≤ 0 := by
      linarith
    calc
      Real.exp (lam * s) * lam * (‖ψ s‖ ^ 2 - rhoSq) +
          Real.exp (lam * s) * (2 * RCLike.re (inner ℂ (alField μ δ g (ψ s)) (ψ s)))
        = Real.exp (lam * s) *
            (lam * (‖ψ s‖ ^ 2 - rhoSq) +
              2 * RCLike.re (inner ℂ (alField μ δ g (ψ s)) (ψ s))) := by ring
      _ ≤ Real.exp (lam * s) * 0 := mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = 0 := mul_zero _
  have hw_anti : w t ≤ w 0 :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hw_cont.continuousOn hw_diff hw_nonpos
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  dsimp [w] at hw_anti
  simp only [mul_zero, Real.exp_zero, one_mul, hψ0] at hw_anti
  have hexp_inv : (Real.exp (lam * t))⁻¹ = Real.exp (-lam * t) := by
    rw [← Real.exp_neg]
    ring_nf
  have h1 : ‖ψ t‖ ^ 2 - rhoSq ≤ (‖ψ₀‖ ^ 2 - rhoSq) * Real.exp (-lam * t) := by
    have hmul := mul_le_mul_of_nonneg_left hw_anti (inv_nonneg.mpr (Real.exp_pos (lam * t)).le)
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (lam * t)).ne', one_mul, hexp_inv,
      mul_comm] at hmul
    exact hmul
  change ‖ψ t‖ ^ 2 ≤ ‖ψ₀‖ ^ 2 * Real.exp (-lam * t) + rhoSq * (1 - Real.exp (-lam * t))
  linarith

/-- **Lemma 4.2 (`\label{Lemma:absorbingmu}`)**: For any `r > 0` satisfying
`alAsymRadiusSq μ δ R_μ g < r ^ 2` and `r ≤ R_μ`, the closed ball `Metric.closedBall 0 r` absorbs
every subset `B ⊆ Metric.closedBall 0 R_μ` in explicit time
`max 0 ((1 / (δ - 4 * μ * R_μ ^ 2)) * Real.log ((R_μ ^ 2 - ρ²) / (r ^ 2 - ρ²)))`. -/
theorem absorbing_closedBall_dfALSemigroup {μ δ R_μ r : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR_pos : 0 < R_μ) (hR : 4 * μ * R_μ ^ 2 < δ) (hr_pos : 0 < r)
    {g : LatticeL2} (hgr : alAsymRadiusSq μ δ R_μ g < r ^ 2) (hrR : r ≤ R_μ)
    {B : Set LatticeL2} (hB : B ⊆ Metric.closedBall 0 R_μ)
    {t : ℝ}
    (ht : max 0 ((1 / (δ - 4 * μ * R_μ ^ 2)) *
      Real.log ((R_μ ^ 2 - alAsymRadiusSq μ δ R_μ g) /
        (r ^ 2 - alAsymRadiusSq μ δ R_μ g))) ≤ t) :
    dfALSemigroup μ δ g t '' B ⊆ Metric.closedBall 0 r := by
  let lam : ℝ := δ - 4 * μ * R_μ ^ 2
  have hlam : 0 < lam := sub_pos.mpr hR
  let rhoSq : ℝ := alAsymRadiusSq μ δ R_μ g
  have hrR_sq : r ^ 2 ≤ R_μ ^ 2 := by nlinarith
  have hgR : rhoSq ≤ R_μ ^ 2 := (le_of_lt hgr).trans hrR_sq
  have hnum_pos : 0 < R_μ ^ 2 - rhoSq := sub_pos.mpr (hgr.trans_le hrR_sq)
  have hden_pos : 0 < r ^ 2 - rhoSq := sub_pos.mpr hgr
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht_log : (1 / lam) * Real.log ((R_μ ^ 2 - rhoSq) / (r ^ 2 - rhoSq)) ≤ t :=
    (le_max_right _ _).trans ht
  rintro _ ⟨ψ₀, hψ₀B, rfl⟩
  have hψ₀ : ψ₀ ∈ Metric.closedBall 0 R_μ := hB hψ₀B
  have hψ₀_norm : ‖ψ₀‖ ≤ R_μ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hψ₀
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq := norm_sq_dfALSemigroup_closedBall_le hμ hδ hR_pos hR hgR hψ₀ ht0
  have hexp_bound : Real.exp (-lam * t) ≤ (r ^ 2 - rhoSq) / (R_μ ^ 2 - rhoSq) := by
    have hmul_log : Real.log ((R_μ ^ 2 - rhoSq) / (r ^ 2 - rhoSq)) ≤ lam * t := by
      have h1 := mul_le_mul_of_nonneg_left ht_log hlam.le
      have h2 : lam * ((1 / lam) * Real.log ((R_μ ^ 2 - rhoSq) / (r ^ 2 - rhoSq))) =
          Real.log ((R_μ ^ 2 - rhoSq) / (r ^ 2 - rhoSq)) := by field_simp [hlam.ne']
      linarith
    have hneg : -lam * t ≤ -Real.log ((R_μ ^ 2 - rhoSq) / (r ^ 2 - rhoSq)) := by linarith
    have hexp1 : Real.exp (-lam * t) ≤
        Real.exp (-Real.log ((R_μ ^ 2 - rhoSq) / (r ^ 2 - rhoSq))) :=
      Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log (div_pos hnum_pos hden_pos), inv_div] at hexp1
    exact hexp1
  have hsq_le : ‖dfALSemigroup μ δ g t ψ₀‖ ^ 2 ≤ r ^ 2 := by
    have hexp_nonneg : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
    have hψ₀_sq : ‖ψ₀‖ ^ 2 ≤ R_μ ^ 2 := by nlinarith [norm_nonneg ψ₀]
    calc
      ‖dfALSemigroup μ δ g t ψ₀‖ ^ 2
        ≤ ‖ψ₀‖ ^ 2 * Real.exp (-lam * t) + rhoSq * (1 - Real.exp (-lam * t)) := hsq
      _ = rhoSq + (‖ψ₀‖ ^ 2 - rhoSq) * Real.exp (-lam * t) := by ring
      _ ≤ rhoSq + (R_μ ^ 2 - rhoSq) * Real.exp (-lam * t) := by gcongr
      _ ≤ rhoSq + (R_μ ^ 2 - rhoSq) * ((r ^ 2 - rhoSq) / (R_μ ^ 2 - rhoSq)) := by gcongr
      _ = r ^ 2 := by field_simp [hnum_pos.ne']; ring
  nlinarith [norm_nonneg (dfALSemigroup μ δ g t ψ₀)]

/-- **Case-1 repair of Lemma 4.1 (`\label{eq:uniformbound}`)**: Under `0 ≤ μ`, `0 < δ`,
`4 * μ * ‖ψ₀‖ ^ 2 < δ`, and `(2 / δ) * ‖g‖ ≤ ‖ψ₀‖`, the dfAL trajectory satisfies
`‖dfALSemigroup μ δ g t ψ₀‖ ≤ ‖ψ₀‖` for all `t ≥ 0`. -/
theorem norm_dfALSemigroup_le_of_norm_ge {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    {g ψ₀ : LatticeL2} (hR : 4 * μ * ‖ψ₀‖ ^ 2 < δ) (hg : (2 / δ) * ‖g‖ ≤ ‖ψ₀‖)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖dfALSemigroup μ δ g t ψ₀‖ ≤ ‖ψ₀‖ := by
  let ψ : ℝ → LatticeL2 := fun s ↦ dfALSemigroup μ δ g s ψ₀
  have hψ0 : ψ 0 = ψ₀ := dfALSemigroup_zero μ δ g ψ₀
  have hcont_ψ : Continuous ψ := continuous_dfALSemigroup_eval hμ hδ g ψ₀
  have hcont_sq : Continuous (fun u ↦ ‖ψ u‖ ^ 2) := hcont_ψ.norm.pow 2
  have hsq_le : ‖ψ t‖ ^ 2 ≤ ‖ψ₀‖ ^ 2 := by
    by_contra hgt_t
    push Not at hgt_t
    let S := {u ∈ Set.Icc 0 t | ‖ψ u‖ ^ 2 ≤ ‖ψ₀‖ ^ 2}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, by rw [hψ0]⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hcont_sq continuous_const)
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_comp.exists_isMaxOn hS_ne continuousOn_id
    have ht₀_lt : t₀ < t := by
      rcases eq_or_lt_of_le ht₀_mem.1.2 with rfl | hlt
      · linarith [ht₀_mem.2]
      · exact hlt
    have hgt_on : ∀ u ∈ Set.Ioc t₀ t, ‖ψ₀‖ ^ 2 < ‖ψ u‖ ^ 2 := by
      intro u hu
      by_contra hle_u
      push Not at hle_u
      exact not_lt_of_ge (ht₀_max ⟨⟨ht₀_mem.1.1.trans hu.1.le, hu.2⟩, hle_u⟩) hu.1
    have hval_t₀ : ‖ψ t₀‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
      refine le_antisymm ht₀_mem.2 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      rcases Metric.continuousAt_iff.mp (hcont_sq.continuousAt (x := t₀)) ε hε with
        ⟨d, hd_pos, hd_sub⟩
      let u := min t (t₀ + d / 2)
      have hu_gt : t₀ < u := lt_min ht₀_lt (by linarith)
      have hu_le_t : u ≤ t := min_le_left _ _
      have hu_dist : dist u t₀ < d := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
        have : u ≤ t₀ + d / 2 := min_le_right _ _
        linarith
      have hdiff := hd_sub hu_dist
      rw [Real.dist_eq, abs_lt] at hdiff
      have hgt_u := hgt_on u ⟨hu_gt, hu_le_t⟩
      linarith
    let gap : ℝ := δ - 4 * μ * ‖ψ₀‖ ^ 2
    have hgap_pos : 0 < gap := sub_pos.mpr hR
    let η : ℝ := gap / (4 * μ + 1)
    have hη_pos : 0 < η := by positivity
    rcases Metric.continuousAt_iff.mp (hcont_sq.continuousAt (x := t₀)) η hη_pos with
      ⟨d, hd_pos, hd_sub⟩
    let t₁ := min t (t₀ + d / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁_le_t : t₁ ≤ t := min_le_left _ _
    have hsub_t₁ : ∀ u ∈ Set.Icc t₀ t₁, ‖ψ u‖ ^ 2 ≤ ‖ψ₀‖ ^ 2 + η := by
      intro u hu
      have hu_dist : dist u t₀ < d := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have : t₁ ≤ t₀ + d / 2 := min_le_right _ _
        linarith [hu.2]
      have hdiff := hd_sub hu_dist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith [hval_t₀]
    let R₁ : ℝ := Real.sqrt (‖ψ₀‖ ^ 2 + η)
    have hR₁_sq : R₁ ^ 2 = ‖ψ₀‖ ^ 2 + η := Real.sq_sqrt (by positivity)
    have hR₁_bound : ∀ u ∈ Set.Icc t₀ t₁, ‖ψ u‖ ≤ R₁ := by
      intro u hu
      have h1 := hsub_t₁ u hu
      nlinarith [norm_nonneg (ψ u), Real.sqrt_nonneg (‖ψ₀‖ ^ 2 + η)]
    have hR₁_le : 4 * μ * R₁ ^ 2 ≤ δ := by
      have hmul_gap : η * (4 * μ + 1) = gap := div_mul_cancel₀ gap (by positivity)
      have h1 : 4 * μ * η ≤ gap := by nlinarith
      dsimp [gap] at h1
      have h2 : 4 * μ * R₁ ^ 2 = 4 * μ * ‖ψ₀‖ ^ 2 + 4 * μ * η := by
        rw [hR₁_sq]
        ring
      linarith
    have hdiff_on : DifferentiableOn ℝ (fun u ↦ ‖ψ u‖ ^ 2) (interior (Set.Icc t₀ t₁)) := by
      rw [interior_Icc]
      intro u hu
      have hu_pos : 0 < u := ht₀_mem.1.1.trans_lt hu.1
      exact (hasDerivAt_norm_sq_of_hasDerivAt
        (φ' := fun r ↦ alField μ δ g (ψ r))
        (hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ hu_pos)).differentiableAt.differentiableWithinAt
    have hnonpos : ∀ u ∈ interior (Set.Icc t₀ t₁), deriv (fun r ↦ ‖ψ r‖ ^ 2) u ≤ 0 := by
      rw [interior_Icc]
      intro u hu
      have hu_pos : 0 < u := ht₀_mem.1.1.trans_lt hu.1
      have hd := hasDerivAt_norm_sq_of_hasDerivAt
        (φ' := fun r ↦ alField μ δ g (ψ r))
        (hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ hu_pos)
      rw [hd.deriv]
      have hu_gt_norm : ‖ψ₀‖ ≤ ‖ψ u‖ := by
        have hgt_sq := hgt_on u ⟨hu.1, hu.2.le.trans ht₁_le_t⟩
        nlinarith [norm_nonneg ψ₀, norm_nonneg (ψ u)]
      have hre := re_inner_alField_nonpos_of_norm_ge hμ hδ hR₁_le
        (hR₁_bound u (Set.Ioo_subset_Icc_self hu)) (hg.trans hu_gt_norm)
      linarith
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hcont_sq.continuousOn
      hdiff_on hnonpos (Set.left_mem_Icc.mpr ht₁_gt.le) (Set.right_mem_Icc.mpr ht₁_gt.le)
      ht₁_gt.le
    have ht₁_gt_norm : ‖ψ₀‖ ^ 2 < ‖ψ t₁‖ ^ 2 := hgt_on t₁ ⟨ht₁_gt, ht₁_le_t⟩
    linarith [hval_t₀]
  nlinarith [norm_nonneg (ψ t), norm_nonneg ψ₀]

/-- Ball-radius variant of the Case-1 repair of Lemma 4.1 (`\label{eq:uniformbound}`): under
`0 ≤ μ`, `0 < δ`, `4 * μ * R_μ ^ 2 < δ`, `‖ψ₀‖ ≤ R_μ`, and `(2 / δ) * ‖g‖ ≤ ‖ψ₀‖`, one has
`‖dfALSemigroup μ δ g t ψ₀‖ ≤ ‖ψ₀‖` for all `t ≥ 0`. -/
theorem norm_dfALSemigroup_le_of_ball {μ δ R_μ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hR : 4 * μ * R_μ ^ 2 < δ) {g ψ₀ : LatticeL2} (hψ₀ : ‖ψ₀‖ ≤ R_μ)
    (hg : (2 / δ) * ‖g‖ ≤ ‖ψ₀‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖dfALSemigroup μ δ g t ψ₀‖ ≤ ‖ψ₀‖ := by
  have hsq : ‖ψ₀‖ ^ 2 ≤ R_μ ^ 2 := by nlinarith [norm_nonneg ψ₀]
  have hR₀ : 4 * μ * ‖ψ₀‖ ^ 2 < δ := (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_lt hR
  exact norm_dfALSemigroup_le_of_norm_ge hμ hδ hR₀ hg ht

end

end Papers.arxiv_2103_03533
