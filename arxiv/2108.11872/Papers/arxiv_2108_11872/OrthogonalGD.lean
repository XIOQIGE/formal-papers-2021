module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_11872.OrthogonalMinimax
public import Papers.arxiv_2108_11872.Setup

/-!
# Max-Min Excess Risk of Fixed-Stepsize Gradient Descent under Orthogonal Designs

Formalization of the exact worst-case excess risk of fixed-stepsize gradient descent under
orthogonal designs (Section 3.1, Appendix C.3), together with genuine-carrier counterexamples and
the sharp repaired formulation across all parameter intervals.

## Main declarations

- `Papers.arxiv_2108_11872.gdPieceSup`,
  `Papers.arxiv_2108_11872.orthoGDGrid`,
  `Papers.arxiv_2108_11872.orthoGDMaxMinRisk`,
  `Papers.arxiv_2108_11872.orthoGDStatedRisk`: interval supremum helper, gradient descent grid,
  exact max-min risk, and unscaled expression.
- `Papers.arxiv_2108_11872.ortho_gd_maxmin_excessRisk`,
  `Papers.arxiv_2108_11872.ortho_gd_maxmin_excessRisk_of_tau_le`,
  `Papers.arxiv_2108_11872.orthoGDGrid_classExcessRisk_eq`,
  `Papers.arxiv_2108_11872.ortho_gd_classExcessRisk_maxmin`,
  `Papers.arxiv_2108_11872.ortho_gd_classExcessRisk_maxmin_of_tau_le`: exact max-min excess
  risk theorem for arbitrary intervals $[\psi_-, \psi_+]$, specialization when
  $\tau_- \le \tau^{\star}$ and $y_+ \ge j_- + 2$, and their `classExcessRisk` bridges on
  `orthogonalGaussianModel`.
- `Papers.arxiv_2108_11872.ortho_gd_counterexample_missing_inv_s`,
  `Papers.arxiv_2108_11872.ortho_gd_counterexample_tau_minus_gt_tau_star`: counterexamples on
  orthogonal Gaussian models for $s \ne 1$ without $s^{-1}$ and for $\tau_- > \tau^{\star}$.

## Source correspondence

- Max-min excess risk of fixed-stepsize gradient descent: Section 3.1 and Appendix C.3.

## Formalization Notes

See `Papers/arxiv_2108_11872/README.md` (`## Formalization Notes`) for formal counterexamples
and repaired formulation of the orthogonal-design gradient descent max-min excess risk formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_11872

/-! ### Max-Min Excess Risk of Fixed-Stepsize Gradient Descent -/

section GDMaxMin

/-- Piecewise supremum of the fixed-stepsize gradient descent normalized excess risk over
$\tau \in [\mathrm{lo}, \mathrm{hi}] \subseteq [0, 1]$ on interval $j$, attained at
$\tau = \max(\mathrm{lo}, \min(\tau^{\star}, \mathrm{hi}))$. -/
def gdPieceSup (b τStar : ℝ) (j : ℕ) (lo hi : ℝ) : ℝ :=
  let τ := max lo (min τStar hi)
  b ^ ((j : ℝ) - τ) * min (1 - b ^ τ) (b * (b ^ (τ - 1) - 1)) ^ 2

theorem gdPieceSup_def (b τStar : ℝ) (j : ℕ) (lo hi : ℝ) :
    gdPieceSup b τStar j lo hi =
      let τ := max lo (min τStar hi)
      b ^ ((j : ℝ) - τ) * min (1 - b ^ τ) (b * (b ^ (τ - 1) - 1)) ^ 2 := rfl

@[simp, grind =]
theorem gdPieceSup_apply (b τStar : ℝ) (j : ℕ) (lo hi : ℝ) :
    gdPieceSup b τStar j lo hi =
      let τ := max lo (min τStar hi)
      b ^ ((j : ℝ) - τ) * min (1 - b ^ τ) (b * (b ^ (τ - 1) - 1)) ^ 2 := rfl

/-- Fixed-stepsize gradient descent estimator class $\{\Phi_{\eta, m+1}\}_{m=0}^{k-1}$ for
$k$ iterations with learning rate $\eta$. -/
def orthoGDGrid (η : ℝ) (k : ℕ) : Finset (ℝ → ℝ) :=
  @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
    (fun m : ℕ => gdShrinker η (m + 1)) (Finset.range k)

/-- Repaired max-min excess risk of fixed-stepsize gradient descent over
$\psi \in [\psi_-, \psi_+]$ under orthogonal design with common eigenvalue $s > 0$. -/
def orthoGDMaxMinRisk (s ψMin ψMax η : ℝ) : ℝ :=
  let b := 1 - η * s; let τStar := Real.log (2 / (b + 1)) / Real.log b⁻¹
  let yMin := Real.log (1 + s * ψMin) / Real.log b⁻¹
  let yMax := Real.log (1 + s * ψMax) / Real.log b⁻¹
  let jMin := Nat.floor yMin
  let piece1 := gdPieceSup b τStar jMin (yMin - jMin) (min 1 (yMax - jMin))
  let piece2 := if (jMin : ℝ) + 1 ≤ yMax then
    gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1))) else 0
  s⁻¹ * max piece1 piece2

/-- Unrepaired max-min excess risk expression from Proposition `ergd`, omitting the
$s^{-1}$ prefactor and assuming $\tau_- \le \tau^{\star}$ and $y_+ \ge j_- + 2$. -/
def orthoGDStatedRisk (s ψMin η : ℝ) : ℝ :=
  let b := 1 - η * s; let τStar := Real.log (2 / (b + 1)) / Real.log b⁻¹
  let yMin := Real.log (1 + s * ψMin) / Real.log b⁻¹
  let jMin := Nat.floor yMin; let τMin := yMin - jMin
  let τ₁ := max τMin τStar; let τ₂ := min τMin τStar
  b ^ ((jMin : ℝ) - τStar) *
    max (min (1 - b ^ τ₁) (b * (b ^ (τ₁ - 1) - 1)) ^ 2)
        (b * min (1 - b ^ τ₂) (b * (b ^ (τ₂ - 1) - 1)) ^ 2)

private lemma gd_rpow_log_eq {b u : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hu : 0 < u) :
    b ^ (Real.log u / Real.log b⁻¹) = u⁻¹ := by
  have hlogb : Real.log b ≠ 0 := (Real.log_neg hb0 hb1).ne
  rw [Real.rpow_def_of_pos hb0, Real.log_inv,
    show Real.log b * (Real.log u / -Real.log b) = -Real.log u from by field_simp,
    Real.exp_neg, Real.exp_log hu]

private lemma gd_log_rpow_eq {b y : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Real.log ((b ^ y)⁻¹) / Real.log b⁻¹ = y := by
  have hlogb : Real.log b ≠ 0 := (Real.log_neg hb0 hb1).ne
  rw [Real.log_inv, Real.log_rpow hb0, Real.log_inv]; field_simp

private lemma gd_tauStar_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    let τStar := Real.log (2 / (b + 1)) / Real.log b⁻¹
    0 < τStar ∧ τStar < 1 ∧ b ^ τStar = (b + 1) / 2 := by
  intro τStar
  have hlog_pos : 0 < Real.log b⁻¹ := Real.log_pos ((one_lt_inv₀ hb0).mpr hb1)
  have h1 : 1 < 2 / (b + 1) := (one_lt_div (by linarith)).mpr (by linarith)
  have h2 : 2 / (b + 1) < b⁻¹ := by
    rw [div_lt_iff₀ (by linarith), inv_mul_eq_div, lt_div_iff₀ hb0]; nlinarith
  refine ⟨div_pos (Real.log_pos h1) hlog_pos,
    (div_lt_one hlog_pos).mpr (Real.log_lt_log (by positivity) h2), ?_⟩
  rw [gd_rpow_log_eq hb0 hb1 (by positivity), inv_div]

private def gdVal (b : ℝ) (j : ℕ) (τ : ℝ) : ℝ :=
  b ^ ((j : ℝ) - τ) * min (1 - b ^ τ) (b * (b ^ (τ - 1) - 1)) ^ 2

private lemma gdVal_sub_eq {b τ : ℝ} (hb0 : 0 < b) :
    b * (b ^ (τ - 1) - 1) = b ^ τ - b := by
  rw [Real.rpow_sub hb0, Real.rpow_one]; field_simp

private lemma gdVal_antitone_j {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (τ : ℝ) : gdVal b j₂ τ ≤ gdVal b j₁ τ :=
  mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le (by gcongr)) (sq_nonneg _)

private lemma gdVal_mono_left {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (j : ℕ)
    {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂)
    (hstar : τ₂ ≤ Real.log (2 / (b + 1)) / Real.log b⁻¹) : gdVal b j τ₁ ≤ gdVal b j τ₂ := by
  obtain ⟨_, _, hbstar⟩ := gd_tauStar_bounds hb0 hb1
  have hmin_eq : ∀ τ : ℝ, 0 ≤ τ → τ ≤ Real.log (2 / (b + 1)) / Real.log b⁻¹ →
      gdVal b j τ = b ^ ((j : ℝ) - τ) * (1 - b ^ τ) ^ 2 := by
    intro τ hτ0 hτs
    have h1 : b ^ τ ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hτ0
    have h2 : (b + 1) / 2 ≤ b ^ τ := by
      rw [← hbstar]; exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hτs
    dsimp only [gdVal]; rw [gdVal_sub_eq hb0, min_eq_left (by linarith)]
  rw [hmin_eq τ₁ h0 (hle.trans hstar), hmin_eq τ₂ (h0.trans hle) hstar]
  have h1 : b ^ τ₁ ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le h0
  have h2 : b ^ τ₂ ≤ b ^ τ₁ := Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hle
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le (by linarith))
    (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)
    (Real.rpow_pos_of_pos hb0 _).le

private lemma gdVal_anti_right {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (j : ℕ)
    {τ₁ τ₂ : ℝ} (hstar : Real.log (2 / (b + 1)) / Real.log b⁻¹ ≤ τ₁)
    (hle : τ₁ ≤ τ₂) (h1 : τ₂ ≤ 1) : gdVal b j τ₂ ≤ gdVal b j τ₁ := by
  obtain ⟨_, _, hbstar⟩ := gd_tauStar_bounds hb0 hb1
  have hmin_eq : ∀ τ : ℝ, Real.log (2 / (b + 1)) / Real.log b⁻¹ ≤ τ → τ ≤ 1 →
      gdVal b j τ = b ^ j * ((b ^ τ - b) ^ 2 / b ^ τ) := by
    intro τ hτs hτ1
    have ha : b ≤ b ^ τ := by simpa using Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hτ1
    have hc : b ^ τ ≤ (b + 1) / 2 := by
      rw [← hbstar]; exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hτs
    dsimp only [gdVal]
    rw [gdVal_sub_eq hb0, min_eq_right (by linarith), Real.rpow_sub hb0, Real.rpow_natCast]; ring
  rw [hmin_eq τ₂ (hstar.trans hle) h1, hmin_eq τ₁ hstar (hle.trans h1)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb0.le j)
  set u₁ := b ^ τ₁; set u₂ := b ^ τ₂
  have hu1_pos : 0 < u₁ := Real.rpow_pos_of_pos hb0 τ₁
  have hu2_pos : 0 < u₂ := Real.rpow_pos_of_pos hb0 τ₂
  have hbu2 : b ≤ u₂ := by simpa using Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le h1
  have hu21 : u₂ ≤ u₁ := Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hle
  rw [← sub_nonneg, show (u₁ - b) ^ 2 / u₁ - (u₂ - b) ^ 2 / u₂ =
      (u₁ - u₂) * (u₁ * u₂ - b ^ 2) / (u₁ * u₂) from by field_simp; ring]
  have hnum : 0 ≤ (u₁ - u₂) * (u₁ * u₂ - b ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hu21) (by nlinarith)
  positivity

private lemma gdVal_le_pieceSup {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (j : ℕ)
    {lo τ hi : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ≤ τ) (hhi : τ ≤ hi) (hhi1 : hi ≤ 1) :
    gdVal b j τ ≤ gdPieceSup b (Real.log (2 / (b + 1)) / Real.log b⁻¹) j lo hi := by
  set τStar := Real.log (2 / (b + 1)) / Real.log b⁻¹; dsimp only [gdPieceSup]
  rcases le_total τStar hi with hsi | his
  · rw [min_eq_left hsi]
    rcases le_total lo τStar with hls | hsl
    · rw [max_eq_right hls]
      rcases le_total τ τStar with hts | hst
      · exact gdVal_mono_left hb0 hb1 j (hlo0.trans hlo) hts le_rfl
      · exact gdVal_anti_right hb0 hb1 j le_rfl hst (hhi.trans hhi1)
    · rw [max_eq_left hsl]; exact gdVal_anti_right hb0 hb1 j hsl hlo (hhi.trans hhi1)
  · rw [min_eq_right his, max_eq_right (hlo.trans hhi)]
    exact gdVal_mono_left hb0 hb1 j (hlo0.trans hlo) hhi his

private lemma gd_min_eq_val {s η ψ : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hη0 : 0 < η) (hηs : η * s < 1) (hψ : 0 < ψ)
    (hlo : 1 ≤ Nat.floor (Real.log (1 + s * ψ) / Real.log (1 - η * s)⁻¹))
    (hhi : Nat.floor (Real.log (1 + s * ψ) / Real.log (1 - η * s)⁻¹) < k) :
    let b := 1 - η * s; let y := Real.log (1 + s * ψ) / Real.log b⁻¹
    let j := Nat.floor y; let τ := y - j
    Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) =
      s⁻¹ * gdVal b j τ := by
  intro b y j τ
  have hb0 : 0 < b := sub_pos.mpr hηs; have hb1 : b < 1 := sub_lt_self 1 (mul_pos hη0 hs)
  have hlog_pos : 0 < Real.log b⁻¹ := Real.log_pos ((one_lt_inv₀ hb0).mpr hb1)
  have hy_nonneg : 0 ≤ y := div_nonneg (Real.log_nonneg (by nlinarith)) hlog_pos.le
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr (Nat.floor_le hy_nonneg)
  have hτ1 : τ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one y)
  have hby : b ^ y = (1 + s * ψ)⁻¹ := gd_rpow_log_eq hb0 hb1 (by positivity)
  have hby_pos : 0 < b ^ y := Real.rpow_pos_of_pos hb0 y
  have hby_split : b ^ y = b ^ j * b ^ τ := by
    rw [← Real.rpow_natCast b j, ← Real.rpow_add hb0]; congr 1; dsimp [τ]; ring
  have hterm : ∀ m : ℕ, orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s) =
      s⁻¹ * ((b ^ y)⁻¹ * (b ^ (m + 1) - b ^ y) ^ 2) := by
    intro m
    rw [mul_comm (gdShrinker η (m + 1) s) s, one_sub_mul_gdShrinker, orthoFilterExcessRisk_apply]
    have h1p : 1 + ψ * s = (b ^ y)⁻¹ := by rw [hby, inv_inv, mul_comm ψ s]
    rw [h1p]; field_simp; ring
  simp_rw [hterm]
  let i0 : Fin k := ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le j 1) hhi⟩; let i1 : Fin k := ⟨j, hhi⟩
  have hbj_pos : 0 < b ^ j := pow_pos hb0 j; have hbτ_pos : 0 < b ^ τ := Real.rpow_pos_of_pos hb0 τ
  have hdiv_tau : b ^ ((j : ℝ) - τ) = b ^ j / b ^ τ := by rw [Real.rpow_sub hb0, Real.rpow_natCast]
  have hi0_eq : (b ^ y)⁻¹ * (b ^ (i0.1 + 1) - b ^ y) ^ 2 =
      b ^ ((j : ℝ) - τ) * (1 - b ^ τ) ^ 2 := by
    rw [show i0.1 + 1 = j from Nat.sub_add_cancel hlo, hby_split, hdiv_tau]; field_simp
  have hi1_eq : (b ^ y)⁻¹ * (b ^ (i1.1 + 1) - b ^ y) ^ 2 =
      b ^ ((j : ℝ) - τ) * (b * (b ^ (τ - 1) - 1)) ^ 2 := by
    change (b ^ y)⁻¹ * (b ^ (j + 1) - b ^ y) ^ 2 = _
    rw [hby_split, gdVal_sub_eq hb0, hdiv_tau]; field_simp; ring
  have hgd_eq : gdVal b j τ =
      min (b ^ ((j : ℝ) - τ) * (1 - b ^ τ) ^ 2)
          (b ^ ((j : ℝ) - τ) * (b * (b ^ (τ - 1) - 1)) ^ 2) := by
    dsimp only [gdVal]; rw [← mul_min_of_nonneg _ _ (Real.rpow_pos_of_pos hb0 _).le]; congr 1
    rcases le_total (1 - b ^ τ) (b * (b ^ (τ - 1) - 1)) with hm | hm
    · have h1 : b ^ τ ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hτ0
      rw [min_eq_left hm, min_eq_left (pow_le_pow_left₀ (by linarith) hm 2)]
    · have h2 : b ≤ b ^ τ := by simpa using Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hτ1.le
      rw [min_eq_right hm, min_eq_right
        (pow_le_pow_left₀ (by rw [gdVal_sub_eq hb0]; linarith) hm 2)]
  refine le_antisymm ?_ ?_
  · rw [hgd_eq, mul_min_of_nonneg _ _ (inv_nonneg.mpr hs.le), ← hi0_eq, ← hi1_eq]
    exact le_min (Finset.inf'_le _ (Finset.mem_univ i0)) (Finset.inf'_le _ (Finset.mem_univ i1))
  · refine Finset.le_inf' _ _ fun m _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs.le)
    rw [hgd_eq, ← hi0_eq, ← hi1_eq]
    rcases le_or_gt (m.1 + 1) j with hmj | hjm
    · refine min_le_of_left_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ?_ ?_ 2) (inv_nonneg.mpr hby_pos.le))
      · have hby_le : b ^ y ≤ b ^ j :=
          (Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le (Nat.floor_le hy_nonneg)).trans_eq
            (Real.rpow_natCast b j)
        rw [show i0.1 + 1 = j from Nat.sub_add_cancel hlo]; linarith
      · rw [show i0.1 + 1 = j from Nat.sub_add_cancel hlo]
        linarith [pow_le_pow_of_le_one hb0.le hb1.le hmj]
    · have hlt_j1 : y ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one y).le
      have hbj1_le : b ^ (j + 1) ≤ b ^ y :=
        (Real.rpow_natCast b (j + 1)).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le hlt_j1)
      have hpow_le : b ^ (m.1 + 1) ≤ b ^ (j + 1) :=
        pow_le_pow_of_le_one hb0.le hb1.le (Nat.succ_le_of_lt hjm)
      have hsq : (b ^ y - b ^ (j + 1)) ^ 2 ≤ (b ^ y - b ^ (m.1 + 1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      rw [show (b ^ (i1.1 + 1) - b ^ y) ^ 2 = (b ^ y - b ^ (j + 1)) ^ 2 from by
          change (b ^ (j + 1) - b ^ y) ^ 2 = _; ring,
        show (b ^ (m.1 + 1) - b ^ y) ^ 2 = (b ^ y - b ^ (m.1 + 1)) ^ 2 from by ring]
      exact min_le_of_right_le (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hby_pos.le))

/-- Exact repaired max-min excess risk theorem for fixed-stepsize gradient descent under
orthogonal designs: for $0 < s$, $1 \le k$, $0 < \eta$ with $\eta s < 1$, and
$1 \le y_- \le y_+ \le k$ where $y_{\pm} = \log(1 + s\psi_{\pm}) / \log(1 - \eta s)^{-1}$, the
worst-case best-in-class excess risk over $\psi \in [\psi_-, \psi_+]$ equals
`orthoGDMaxMinRisk s ψMin ψMax η` and is attained at some $\psi \in [\psi_-, \psi_+]$. -/
theorem ortho_gd_maxmin_excessRisk {s ψMin ψMax η : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hη0 : 0 < η) (hηs : η * s < 1)
    (hψMin : 0 < ψMin) (hψ : ψMin ≤ ψMax)
    (hyMin : 1 ≤ Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹)
    (hyMax : Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ ≤ k) :
    (∀ ψ ∈ Set.Icc ψMin ψMax,
      Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) ≤
        orthoGDMaxMinRisk s ψMin ψMax η) ∧
    (∃ ψ ∈ Set.Icc ψMin ψMax,
      Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) =
        orthoGDMaxMinRisk s ψMin ψMax η) := by
  set b := 1 - η * s; set τStar := Real.log (2 / (b + 1)) / Real.log b⁻¹
  set yMin := Real.log (1 + s * ψMin) / Real.log b⁻¹
  set yMax := Real.log (1 + s * ψMax) / Real.log b⁻¹
  set jMin := Nat.floor yMin
  set piece1 := gdPieceSup b τStar jMin (yMin - jMin) (min 1 (yMax - jMin))
  set piece2 := if (jMin : ℝ) + 1 ≤ yMax then
    gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1))) else 0
  have hb0 : 0 < b := sub_pos.mpr hηs; have hb1 : b < 1 := sub_lt_self 1 (mul_pos hη0 hs)
  have hlog_pos : 0 < Real.log b⁻¹ := Real.log_pos ((one_lt_inv₀ hb0).mpr hb1)
  obtain ⟨hτs0, hτs1, _⟩ := gd_tauStar_bounds hb0 hb1
  have hy_le : yMin ≤ yMax :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by nlinarith)) hlog_pos.le
  have hjMin1 : 1 ≤ jMin := Nat.le_floor (by exact_mod_cast hyMin)
  have hjMin_le : jMin ≤ k := Nat.floor_le_of_le (hy_le.trans hyMax)
  have hτMin0 : 0 ≤ yMin - jMin := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hτMin1 : yMin - jMin < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one yMin)
  have hp1_nn : 0 ≤ piece1 := mul_nonneg (Real.rpow_pos_of_pos hb0 _).le (sq_nonneg _)
  have hattain : ∀ {m : ℕ} {τ : ℝ}, 1 ≤ m → m < k → 0 ≤ τ → τ < 1 →
      yMin ≤ (m : ℝ) + τ → (m : ℝ) + τ ≤ yMax →
      ∃ ψ ∈ Set.Icc ψMin ψMax,
        Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (i + 1) s * s)) =
          s⁻¹ * gdVal b m τ := by
    intro m τ hm1 hmk hτ0 hτ1 hlo hhi; set y := (m : ℝ) + τ
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hy_pos : 0 < y := by linarith
    have hby_lt : b ^ y < 1 := by simpa using Real.rpow_lt_rpow_of_exponent_gt hb0 hb1 hy_pos
    have hby_pos : 0 < b ^ y := Real.rpow_pos_of_pos hb0 y
    set ψ := ((b ^ y)⁻¹ - 1) / s
    have h1p : 1 + s * ψ = (b ^ y)⁻¹ := by dsimp [ψ]; field_simp; ring
    have hy_eq : Real.log (1 + s * ψ) / Real.log b⁻¹ = y := by
      rw [h1p]; exact gd_log_rpow_eq hb0 hb1
    have hψ_mem : ψ ∈ Set.Icc ψMin ψMax := by
      have hpos1 : 0 < 1 + s * ψMin := by nlinarith
      have hpos2 : 0 < 1 + s * ψ := by rw [h1p]; exact inv_pos.mpr hby_pos
      have hpos3 : 0 < 1 + s * ψMax := by nlinarith [hψ]
      have hle1 : 1 + s * ψMin ≤ 1 + s * ψ := (Real.log_le_log_iff hpos1 hpos2).mp
        ((div_le_div_iff_of_pos_right hlog_pos).mp (hy_eq ▸ hlo))
      have hle2 : 1 + s * ψ ≤ 1 + s * ψMax := (Real.log_le_log_iff hpos2 hpos3).mp
        ((div_le_div_iff_of_pos_right hlog_pos).mp (hy_eq ▸ hhi))
      exact ⟨by nlinarith, by nlinarith⟩
    have hfl : Nat.floor (Real.log (1 + s * ψ) / Real.log b⁻¹) = m :=
      hy_eq ▸ (Nat.floor_eq_iff hy_pos.le).mpr ⟨by linarith, by linarith⟩
    have hfl' : Nat.floor y = m := (Nat.floor_eq_iff hy_pos.le).mpr ⟨by linarith, by linarith⟩
    refine ⟨ψ, hψ_mem, ?_⟩
    rw [gd_min_eq_val hs hk hη0 hηs (lt_of_lt_of_le hψMin hψ_mem.1)
      (by rw [hfl]; exact hm1) (by rw [hfl]; exact hmk)]
    have hb_eq : 1 - η * s = b := rfl; rw [hb_eq, hy_eq, hfl', add_sub_cancel_left]
  have hat_k : ∀ {ψ : ℝ}, ψ ∈ Set.Icc ψMin ψMax →
      Real.log (1 + s * ψ) / Real.log b⁻¹ = k →
      Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) = 0 := by
    intro ψ ⟨hψ1, _⟩ hyk
    have hψ_pos : 0 < ψ := lt_of_lt_of_le hψMin hψ1
    have hpos : 0 < 1 + s * ψ := by positivity
    have hbk : b ^ (k : ℝ) = (1 + s * ψ)⁻¹ := by rw [← hyk]; exact gd_rpow_log_eq hb0 hb1 hpos
    let iLast : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
    have hle0 : Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) ≤ 0 := by
      refine (Finset.inf'_le _ (Finset.mem_univ iLast)).trans_eq ?_
      rw [mul_comm (gdShrinker η (iLast.1 + 1) s) s, one_sub_mul_gdShrinker,
        show iLast.1 + 1 = k from Nat.sub_add_cancel hk, ← Real.rpow_natCast b k, hbk,
        orthoFilterExcessRisk_apply, mul_comm ψ s, sub_self, sq, mul_zero, mul_zero]
    exact le_antisymm hle0
      (Finset.le_inf' _ _ fun m _ => orthoFilterExcessRisk_nonneg hψ_pos.le hs _)
  have hpiece_attain : ∀ (j : ℕ) (lo hi : ℝ), 1 ≤ j → j ≤ k → 0 ≤ lo → lo ≤ hi → hi ≤ 1 →
      lo < 1 → yMin ≤ (j : ℝ) + lo → (j : ℝ) + hi ≤ yMax →
      ∃ ψ ∈ Set.Icc ψMin ψMax,
        Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) =
          s⁻¹ * gdPieceSup b τStar j lo hi := by
    intro j lo hi hj1 hjk hlo0 hlo_hi hhi1 hlo1 hy_lo hy_hi
    rcases eq_or_lt_of_le hjk with rfl | hj_lt
    · have hhi0 : hi ≤ 0 := by linarith
      have hlo_eq : lo = 0 := le_antisymm (hlo_hi.trans hhi0) hlo0
      have hhi_eq : hi = 0 := le_antisymm hhi0 (hlo0.trans hlo_hi)
      have hτ0 : max lo (min τStar hi) = 0 := by
        rw [hlo_eq, hhi_eq, min_eq_right hτs0.le, max_self]
      have hp0 : gdPieceSup b τStar j lo hi = 0 := by
        dsimp only [gdPieceSup]
        rw [hτ0, Real.rpow_zero, sub_self, min_eq_left (by
          rw [gdVal_sub_eq hb0, Real.rpow_zero]; linarith), sq, mul_zero, mul_zero]
      have hyMax_k : yMax = j := le_antisymm hyMax (by linarith)
      refine ⟨ψMax, ⟨hψ, le_rfl⟩, ?_⟩; rw [hp0, mul_zero]; exact hat_k ⟨hψ, le_rfl⟩ hyMax_k
    · set τ := max lo (min τStar hi)
      have hτ_ge0 : 0 ≤ τ := le_trans hlo0 (le_max_left _ _)
      have hτ_lt1 : τ < 1 := max_lt hlo1 (lt_of_le_of_lt (min_le_left _ _) hτs1)
      have hτ_le_hi : τ ≤ hi := max_le hlo_hi (min_le_right _ _)
      have hτ_ge_lo : lo ≤ τ := le_max_left _ _
      exact hattain hj1 hj_lt hτ_ge0 hτ_lt1 (by linarith) (by linarith)
  refine ⟨fun ψ ⟨hψ1, hψ2⟩ => ?_, ?_⟩
  · change _ ≤ s⁻¹ * max piece1 piece2
    have hψ_pos : 0 < ψ := lt_of_lt_of_le hψMin hψ1
    set y := Real.log (1 + s * ψ) / Real.log b⁻¹
    have hy_lo : yMin ≤ y :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by nlinarith)) hlog_pos.le
    have hy_hi : y ≤ yMax :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by nlinarith)) hlog_pos.le
    by_cases hyk : y = k
    · rw [hat_k ⟨hψ1, hψ2⟩ hyk]
      exact mul_nonneg (inv_nonneg.mpr hs.le) (le_max_of_le_left hp1_nn)
    · have hy_lt : y < k := lt_of_le_of_ne (hy_hi.trans hyMax) hyk
      set j := Nat.floor y; set τ := y - j
      have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast (hyMin.trans hy_lo))
      have hj_lt : j < k := (Nat.floor_lt (by linarith)).mpr hy_lt
      have hτ0 : 0 ≤ τ := sub_nonneg.mpr (Nat.floor_le (by linarith))
      have hτ1 : τ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one y)
      rw [gd_min_eq_val hs hk hη0 hηs hψ_pos hj1 hj_lt]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs.le)
      have hjMin_le_j : jMin ≤ j := Nat.floor_mono hy_lo
      rcases eq_or_lt_of_le hjMin_le_j with hj_eq | hj_lt_j
      · refine le_max_of_le_left ?_
        have hlo' : yMin - jMin ≤ τ := by dsimp [τ]; rw [← hj_eq]; exact sub_le_sub_right hy_lo _
        have hhi' : τ ≤ min 1 (yMax - jMin) :=
          le_min hτ1.le (by dsimp [τ]; rw [← hj_eq]; exact sub_le_sub_right hy_hi _)
        have hcl := gdVal_le_pieceSup hb0 hb1 jMin hτMin0 hlo' hhi' (min_le_left _ _)
        change gdVal b j τ ≤ piece1; dsimp only [piece1]; rw [← hj_eq]; exact hcl
      · refine le_max_of_le_right ?_
        have hbranch : (jMin : ℝ) + 1 ≤ yMax := by
          have : ((jMin + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr hj_lt_j
          have := Nat.floor_le (by linarith : 0 ≤ y); push_cast at *; linarith
        have hp2_eq : piece2 = gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1))) := by
          dsimp [piece2]; split_ifs; rfl
        rw [hp2_eq]
        have hj1_le_j : jMin + 1 ≤ j := hj_lt_j
        rcases eq_or_lt_of_le hj1_le_j with hj1_eq | hj2_le
        · have hhi' : τ ≤ min 1 (yMax - (jMin + 1)) := by
            refine le_min hτ1.le ?_
            have hcast : (j : ℝ) = (jMin : ℝ) + 1 := by exact_mod_cast hj1_eq.symm
            dsimp [τ]; linarith
          have hcl := gdVal_le_pieceSup hb0 hb1 (jMin + 1) le_rfl hτ0 hhi' (min_le_left _ _)
          change gdVal b j τ ≤ gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1)))
          rw [← hj1_eq]; exact hcl
        · have h1_le : 1 ≤ yMax - (jMin + 1) := by
            have : ((jMin + 2 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr hj2_le
            have := Nat.floor_le (by linarith : 0 ≤ y); push_cast at *; linarith
          have hmin1 : min 1 (yMax - (jMin + 1)) = 1 := min_eq_left h1_le
          have hcl := gdVal_le_pieceSup hb0 hb1 j le_rfl hτ0 hτ1.le le_rfl
          have hanti := gdVal_antitone_j hb0 hb1 (by omega : jMin + 1 ≤ j)
            (max 0 (min τStar 1))
          change gdVal b j τ ≤ gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1)))
          rw [hmin1]; exact hcl.trans hanti
  · change ∃ ψ ∈ Set.Icc ψMin ψMax, _ = s⁻¹ * max piece1 piece2
    have hp1_attain : ∃ ψ ∈ Set.Icc ψMin ψMax,
        Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) =
          s⁻¹ * piece1 :=
      hpiece_attain jMin (yMin - jMin) (min 1 (yMax - jMin)) hjMin1 hjMin_le hτMin0
        (le_min hτMin1.le (sub_le_sub_right hy_le _)) (min_le_left _ _) hτMin1 (by linarith)
        (by linarith [min_le_right (1 : ℝ) (yMax - jMin)])
    by_cases hbranch : (jMin : ℝ) + 1 ≤ yMax
    · rcases le_total piece2 piece1 with hmax | hmax
      · rw [max_eq_left hmax]; exact hp1_attain
      · have hp2_eq : piece2 = gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1))) := by
          dsimp [piece2]; split_ifs; rfl
        rw [max_eq_right hmax, hp2_eq]
        have hj1_le : jMin + 1 ≤ k := by
          have : ((jMin + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
          exact Nat.cast_le.mp this
        exact hpiece_attain (jMin + 1) 0 (min 1 (yMax - (jMin + 1))) (by omega) hj1_le le_rfl
          (le_min zero_le_one (sub_nonneg.mpr hbranch)) (min_le_left _ _) zero_lt_one
          (by have := Nat.lt_floor_add_one yMin; push_cast; linarith)
          (by push_cast; linarith [min_le_right (1 : ℝ) (yMax - (jMin + 1))])
    · have hp20 : piece2 = 0 := by dsimp [piece2]; split_ifs; rfl
      rw [hp20, max_eq_left hp1_nn]; exact hp1_attain

/-- Closed-form max-min excess risk of fixed-stepsize gradient descent in the regime
$\tau_- \le \tau^{\star}$ and $j_- + 2 \le y_+ \le k$ (repaired Proposition `ergd` with
the missing $s^{-1}$ prefactor):
$$\max_{\psi \in [\psi_-, \psi_+]} \min_{m < k} \mathcal{E}(\widehat{\beta}_{\Phi_{\eta, m+1}}) =
  \frac{(1 - \eta s)^{j_-} (\eta s)^2}{2 s (2 - \eta s)}.$$ -/
theorem ortho_gd_maxmin_excessRisk_of_tau_le {s ψMin ψMax η : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hη0 : 0 < η) (hηs : η * s < 1)
    (hψMin : 0 < ψMin) (hψ : ψMin ≤ ψMax)
    (hyMin : 1 ≤ Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹)
    (hyMax : Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ ≤ k)
    (hτ : Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ -
        (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) ≤
      Real.log (2 / ((1 - η * s) + 1)) / Real.log (1 - η * s)⁻¹)
    (hspan : (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) + 2 ≤
      Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹) :
    let jMin := Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹)
    (∀ ψ ∈ Set.Icc ψMin ψMax,
      Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) ≤
        (1 - η * s) ^ jMin * (η * s) ^ 2 / (2 * s * (2 - η * s))) ∧
    (∃ ψ ∈ Set.Icc ψMin ψMax,
      Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) =
        (1 - η * s) ^ jMin * (η * s) ^ 2 / (2 * s * (2 - η * s))) := by
  intro jMin
  have hmain := ortho_gd_maxmin_excessRisk hs hk hη0 hηs hψMin hψ hyMin hyMax
  suffices hclosed : orthoGDMaxMinRisk s ψMin ψMax η =
      (1 - η * s) ^ jMin * (η * s) ^ 2 / (2 * s * (2 - η * s)) by
    simpa only [hclosed] using hmain
  set b := 1 - η * s; set τStar := Real.log (2 / (b + 1)) / Real.log b⁻¹
  set yMin := Real.log (1 + s * ψMin) / Real.log b⁻¹
  set yMax := Real.log (1 + s * ψMax) / Real.log b⁻¹
  have hb0 : 0 < b := sub_pos.mpr hηs; have hb1 : b < 1 := sub_lt_self 1 (mul_pos hη0 hs)
  obtain ⟨hτs0, hτs1, hbτs⟩ := gd_tauStar_bounds hb0 hb1
  have hmin1 : min 1 (yMax - jMin) = 1 := min_eq_left (by linarith)
  have hτ1 : max (yMin - jMin) (min τStar (min 1 (yMax - jMin))) = τStar := by
    rw [hmin1, min_eq_left hτs1.le, max_eq_right hτ]
  have hbr : (jMin : ℝ) + 1 ≤ yMax := by linarith
  have hmin2 : min 1 (yMax - (jMin + 1)) = 1 := min_eq_left (by linarith)
  have hτ2 : max 0 (min τStar (min 1 (yMax - (jMin + 1)))) = τStar := by
    rw [hmin2, min_eq_left hτs1.le, max_eq_right hτs0.le]
  have hif : (if (jMin : ℝ) + 1 ≤ yMax then
      gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1))) else 0) =
      gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1))) := by split_ifs; rfl
  change s⁻¹ * max (gdPieceSup b τStar jMin (yMin - jMin) (min 1 (yMax - jMin)))
      (if (jMin : ℝ) + 1 ≤ yMax then
        gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1))) else 0) = _
  rw [hif]
  have hp1 : gdPieceSup b τStar jMin (yMin - jMin) (min 1 (yMax - jMin)) = gdVal b jMin τStar := by
    dsimp only [gdPieceSup, gdVal]; rw [hτ1]
  have hp2 : gdPieceSup b τStar (jMin + 1) 0 (min 1 (yMax - (jMin + 1))) =
      gdVal b (jMin + 1) τStar := by dsimp only [gdPieceSup, gdVal]; rw [hτ2]
  rw [hp1, hp2, max_eq_left (gdVal_antitone_j hb0 hb1 (Nat.le_succ jMin) τStar)]
  dsimp only [gdVal]
  rw [gdVal_sub_eq hb0, hbτs,
    min_eq_left (by linarith : 1 - (b + 1) / 2 ≤ (b + 1) / 2 - b),
    Real.rpow_sub hb0, Real.rpow_natCast, hbτs]
  have hb_def : b = 1 - η * s := rfl; rw [hb_def]; field_simp; ring

/-- Exact reduction of the best-in-class excess risk of `orthoGDGrid η k` on
`orthogonalGaussianModel d s ψ hs hψ` to the minimum of `orthoFilterExcessRisk` over the
$k$ iteration counts $1, \dots, k$. -/
theorem orthoGDGrid_classExcessRisk_eq (d : ℕ) [NeZero d] {s η ψ : ℝ} {k : ℕ}
    (hs : 0 < s) (hψ : 0 < ψ) (hk : 1 ≤ k) :
    (orthogonalGaussianModel d s ψ hs hψ).classExcessRisk (orthoGDGrid η k) =
      Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) := by
  classical
  set M := orthogonalGaussianModel d s ψ hs hψ
  have hM := isOrthogonalDesign_orthogonalGaussianModel d s ψ hs hψ
  have hgrid_ne : (orthoGDGrid η k).Nonempty :=
    @Finset.Nonempty.image ℕ (ℝ → ℝ) (Classical.decEq _) (Finset.range k)
      (Finset.nonempty_range_iff.mpr (by omega)) _
  have hterm : ∀ m : ℕ, M.excessRisk (M.spectralShrinker (gdShrinker η (m + 1))) =
      orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s) := by
    intro m; rw [excessRisk_of_isOrthogonalDesign_eq_orthoFilterExcessRisk M hM hs rfl]; rfl
  rw [M.classExcessRisk_eq_min' (orthoGDGrid η k) hgrid_ne]
  refine le_antisymm (Finset.le_inf' _ _ fun m _ => ?_) ?_
  · have hmem : gdShrinker η (m.1 + 1) ∈ orthoGDGrid η k :=
      Finset.mem_image.mpr ⟨m.1, Finset.mem_range.mpr m.2, rfl⟩
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)).trans_eq (hterm m.1)
  · rw [Finset.le_min'_iff]; intro y hy
    obtain ⟨Φ, hΦ, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hΦ
    exact (Finset.inf'_le _ (Finset.mem_univ (⟨m, Finset.mem_range.mp hm⟩ : Fin k))).trans_eq
      (hterm m).symm

/-- Exact repaired max-min best-in-class excess risk theorem for `orthoGDGrid η k` on
`orthogonalGaussianModel`: for $0 < s$, $1 \le k$, $0 < \eta$ with $\eta s < 1$, and
$1 \le y_- \le y_+ \le k$ where $y_{\pm} = \log(1 + s\psi_{\pm}) / \log(1 - \eta s)^{-1}$, the
worst-case `classExcessRisk` over $\psi \in [\psi_-, \psi_+]$ equals
`orthoGDMaxMinRisk s ψMin ψMax η` and is attained at some $\psi \in [\psi_-, \psi_+]$. -/
theorem ortho_gd_classExcessRisk_maxmin (d : ℕ) [NeZero d] {s ψMin ψMax η : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hη0 : 0 < η) (hηs : η * s < 1)
    (hψMin : 0 < ψMin) (hψ : ψMin ≤ ψMax)
    (hyMin : 1 ≤ Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹)
    (hyMax : Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ ≤ k) :
    (∀ (ψ : ℝ) (hψ_pos : 0 < ψ), ψ ∈ Set.Icc ψMin ψMax →
      (orthogonalGaussianModel d s ψ hs hψ_pos).classExcessRisk (orthoGDGrid η k) ≤
        orthoGDMaxMinRisk s ψMin ψMax η) ∧
    (∃ (ψ : ℝ) (hψ_pos : 0 < ψ), ψ ∈ Set.Icc ψMin ψMax ∧
      (orthogonalGaussianModel d s ψ hs hψ_pos).classExcessRisk (orthoGDGrid η k) =
        orthoGDMaxMinRisk s ψMin ψMax η) := by
  obtain ⟨hub, ψ, hψ_mem, hex⟩ :=
    ortho_gd_maxmin_excessRisk hs hk hη0 hηs hψMin hψ hyMin hyMax
  have hψ_pos : 0 < ψ := lt_of_lt_of_le hψMin hψ_mem.1
  refine ⟨fun ψ' hψ'_pos hψ'_mem => ?_, ψ, hψ_pos, hψ_mem, ?_⟩
  · rw [orthoGDGrid_classExcessRisk_eq d hs hψ'_pos hk]
    exact hub ψ' hψ'_mem
  · rw [orthoGDGrid_classExcessRisk_eq d hs hψ_pos hk]
    exact hex

/-- Closed-form max-min best-in-class excess risk characterization for `orthoGDGrid η k` on
`orthogonalGaussianModel` in the regime $\tau_- \le \tau^{\star}$ and $j_- + 2 \le y_+ \le k$:
$$\max_{\psi \in [\psi_-, \psi_+]} \mathcal{E}^{\star}(\mathcal{C}^{\mathrm{GD}}(\eta, k)) =
  \frac{(1 - \eta s)^{j_-} (\eta s)^2}{2 s (2 - \eta s)}.$$ -/
theorem ortho_gd_classExcessRisk_maxmin_of_tau_le (d : ℕ) [NeZero d] {s ψMin ψMax η : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hη0 : 0 < η) (hηs : η * s < 1)
    (hψMin : 0 < ψMin) (hψ : ψMin ≤ ψMax)
    (hyMin : 1 ≤ Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹)
    (hyMax : Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ ≤ k)
    (hτ : Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ -
        (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) ≤
      Real.log (2 / ((1 - η * s) + 1)) / Real.log (1 - η * s)⁻¹)
    (hspan : (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) + 2 ≤
      Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹) :
    let jMin := Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹)
    (∀ (ψ : ℝ) (hψ_pos : 0 < ψ), ψ ∈ Set.Icc ψMin ψMax →
      (orthogonalGaussianModel d s ψ hs hψ_pos).classExcessRisk (orthoGDGrid η k) ≤
        (1 - η * s) ^ jMin * (η * s) ^ 2 / (2 * s * (2 - η * s))) ∧
    (∃ (ψ : ℝ) (hψ_pos : 0 < ψ), ψ ∈ Set.Icc ψMin ψMax ∧
      (orthogonalGaussianModel d s ψ hs hψ_pos).classExcessRisk (orthoGDGrid η k) =
        (1 - η * s) ^ jMin * (η * s) ^ 2 / (2 * s * (2 - η * s))) := by
  intro jMin
  obtain ⟨hub, ψ, hψ_mem, hex⟩ :=
    ortho_gd_maxmin_excessRisk_of_tau_le hs hk hη0 hηs hψMin hψ hyMin hyMax hτ hspan
  have hψ_pos : 0 < ψ := lt_of_lt_of_le hψMin hψ_mem.1
  refine ⟨fun ψ' hψ'_pos hψ'_mem => ?_, ψ, hψ_pos, hψ_mem, ?_⟩
  · rw [orthoGDGrid_classExcessRisk_eq d hs hψ'_pos hk]
    exact hub ψ' hψ'_mem
  · rw [orthoGDGrid_classExcessRisk_eq d hs hψ_pos hk]
    exact hex

private lemma orthoGDGrid_classExcessRisk_of_min (d : ℕ) [NeZero d]
    {s η ψ val : ℝ} {k : ℕ} (hs : 0 < s) (hψ : 0 < ψ) (hk : 1 ≤ k) (m₀ : Fin k)
    (hm₀ : orthoFilterExcessRisk ψ s (1 - gdShrinker η (m₀ + 1) s * s) = val)
    (hle : ∀ m : Fin k, val ≤ orthoFilterExcessRisk ψ s (1 - gdShrinker η (m + 1) s * s)) :
    (orthogonalGaussianModel d s ψ hs hψ).classExcessRisk (orthoGDGrid η k) = val := by
  rw [orthoGDGrid_classExcessRisk_eq d hs hψ hk]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ m₀)).trans_eq hm₀)
    (Finset.le_inf' _ _ fun m _ => hle m)

/-- Counterexample showing that Proposition `ergd` fails due to the missing $s^{-1}$ factor:
for $s = 2$, $k = 8$, $\eta = 1/4$, $\psi_- = 3/2$, and $\psi_+ = 8$, all hypotheses of
`mmxgrid`, `err` ($1 \le \psi_- \le \psi_+ \le k$, $\psi_- > k/(k+1)$, and
$\lfloor k / \psi_+ \rfloor + 1 \le k / \psi_-$), and `ergd` ($0 < \eta < 1/s$ and
$(1 - \eta s)^k < (1 + s \psi_+)^{-1}$) hold alongside $1 \le y_-$, $y_+ \le k$,
$\tau_- = 0 \le \tau^{\star}$, and $j_- + 2 = 4 \le y_+$, yet the unrepaired stated formula
evaluates to $1 / 48$ while `orthoGDMaxMinRisk` and the true max-min excess risk equal $1 / 96$
(attained at $\psi = 13/6$). -/
theorem ortho_gd_counterexample_missing_inv_s (d : ℕ) [NeZero d] :
    let s : ℝ := 2; let k : ℕ := 8; let η : ℝ := 1 / 4
    let ψMin : ℝ := 3 / 2; let ψMax : ℝ := 8
    0 < s ∧ 1 ≤ k ∧ 0 < η ∧ η * s < 1 ∧
      1 ≤ ψMin ∧ (k : ℝ) / (k + 1) < ψMin ∧ ψMin ≤ ψMax ∧ ψMax ≤ k ∧
      (Nat.floor ((k : ℝ) / ψMax) : ℝ) + 1 ≤ (k : ℝ) / ψMin ∧
      (1 - η * s) ^ k < (1 + s * ψMax)⁻¹ ∧
      1 ≤ Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ ∧
      Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ ≤ k ∧
      Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ -
          (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) ≤
        Real.log (2 / ((1 - η * s) + 1)) / Real.log (1 - η * s)⁻¹ ∧
      (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) + 2 ≤
        Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ ∧
      orthoGDStatedRisk s ψMin η = 1 / 48 ∧
      orthoGDMaxMinRisk s ψMin ψMax η = 1 / 96 ∧
      (∀ ψ, (hψ : ψ ∈ Set.Icc ψMin ψMax) →
        (orthogonalGaussianModel d s ψ (by norm_num)
          (by have := hψ.1; norm_num [ψMin] at this; linarith)).classExcessRisk
          (orthoGDGrid η k) ≤ 1 / 96) ∧
      (orthogonalGaussianModel d s (13 / 6) (by norm_num) (by norm_num)).classExcessRisk
        (orthoGDGrid η k) = 1 / 96 := by
  intro s k η ψMin ψMax
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hfl_err : Nat.floor ((k : ℝ) / ψMax) = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hyMin : Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ = 2 := by
    rw [show 1 + s * ψMin = (2 : ℝ) ^ (2 : ℕ) from by norm_num,
      show (1 - η * s)⁻¹ = (2 : ℝ) from by norm_num, Real.log_pow]
    push_cast; field_simp
  have hyMax_gt4 : 4 < Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ := by
    rw [show 1 + s * ψMax = (17 : ℝ) from by norm_num,
      show (1 - η * s)⁻¹ = (2 : ℝ) from by norm_num, lt_div_iff₀ hlog2_pos,
      show (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hyMax_le8 : Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ ≤ k := by
    rw [show 1 + s * ψMax = (17 : ℝ) from by norm_num,
      show (1 - η * s)⁻¹ = (2 : ℝ) from by norm_num, div_le_iff₀ hlog2_pos,
      show (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (8 : ℕ)) by rw [Real.log_pow]]
    exact Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨hτs0, hτs1, hbτs⟩ := gd_tauStar_bounds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hstated : orthoGDStatedRisk s ψMin η = 1 / 48 := by
    dsimp only [orthoGDStatedRisk]
    have hb_eq : 1 - η * s = 1 / 2 := by norm_num
    have hyMin' : Real.log (1 + s * ψMin) / Real.log (1 / 2 : ℝ)⁻¹ = 2 := by
      simpa [hb_eq] using hyMin
    have h0τ : (0 : ℝ) ≤ Real.log (2 / ((1 / 2 : ℝ) + 1)) / Real.log (1 / 2 : ℝ)⁻¹ := hτs0.le
    rw [hb_eq, hyMin', show Nat.floor (2 : ℝ) = 2 by norm_num, Nat.cast_two, sub_self,
      max_eq_right h0τ, min_eq_left h0τ, Real.rpow_zero, sub_self,
      min_eq_left (by rw [gdVal_sub_eq (by norm_num), hbτs]; norm_num),
      gdVal_sub_eq (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_two, hbτs]
    norm_num
  have hτ_le : Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ -
      (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) ≤
      Real.log (2 / ((1 - η * s) + 1)) / Real.log (1 - η * s)⁻¹ := by
    rw [hyMin, show Nat.floor (2 : ℝ) = 2 by norm_num, Nat.cast_two, sub_self]
    have hb_eq : 1 - η * s = 1 / 2 := by norm_num
    rw [hb_eq]; exact hτs0.le
  have hspan : (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) + 2 ≤
      Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ := by
    rw [hyMin, show Nat.floor (2 : ℝ) = 2 by norm_num, Nat.cast_two]
    exact le_trans (by norm_num) hyMax_gt4.le
  obtain ⟨hub, hex⟩ := ortho_gd_maxmin_excessRisk_of_tau_le (by norm_num : 0 < s)
    (by omega : 1 ≤ k) (by norm_num : 0 < η) (by norm_num : η * s < 1)
    (by norm_num : 0 < ψMin) (by norm_num : ψMin ≤ ψMax) (by rw [hyMin]; norm_num)
    hyMax_le8 hτ_le hspan
  have hval_eq : (1 - η * s) ^ Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) *
      (η * s) ^ 2 / (2 * s * (2 - η * s)) = 1 / 96 := by
    rw [hyMin, show Nat.floor (2 : ℝ) = 2 by norm_num]; norm_num
  have hmaxmin : orthoGDMaxMinRisk s ψMin ψMax η = 1 / 96 := by
    obtain ⟨ψ₀, hψ₀, heq0⟩ := (ortho_gd_maxmin_excessRisk (by norm_num : 0 < s)
      (by omega : 1 ≤ k) (by norm_num : 0 < η) (by norm_num : η * s < 1)
      (by norm_num : 0 < ψMin) (by norm_num : ψMin ≤ ψMax) (by rw [hyMin]; norm_num)
      hyMax_le8).2
    obtain ⟨ψ₁, hψ₁, heq1⟩ := hex
    exact le_antisymm (le_trans (heq0 ▸ hub ψ₀ hψ₀) hval_eq.le)
      (le_trans hval_eq.symm.le (heq1 ▸ (ortho_gd_maxmin_excessRisk (by norm_num : 0 < s)
        (by omega : 1 ≤ k) (by norm_num : 0 < η) (by norm_num : η * s < 1)
        (by norm_num : 0 < ψMin) (by norm_num : ψMin ≤ ψMax) (by rw [hyMin]; norm_num)
        hyMax_le8).1 ψ₁ hψ₁))
  have hbound : ∀ ψ, (hψ : ψ ∈ Set.Icc ψMin ψMax) →
      (orthogonalGaussianModel d s ψ (by norm_num)
        (by have := hψ.1; norm_num [ψMin] at this; linarith)).classExcessRisk
        (orthoGDGrid η k) ≤ 1 / 96 := by
    intro ψ hψ; rw [orthoGDGrid_classExcessRisk_eq d (by norm_num) _ (by omega : 1 ≤ k)]
    exact (hub ψ hψ).trans_eq hval_eq
  have h136 : (orthogonalGaussianModel d s (13 / 6) (by norm_num) (by norm_num)).classExcessRisk
      (orthoGDGrid η k) = 1 / 96 :=
    orthoGDGrid_classExcessRisk_of_min d (by norm_num) (by norm_num) (by omega) ⟨1, by omega⟩
      (by norm_num) (fun m => by fin_cases m <;> norm_num)
  exact ⟨by norm_num, by omega, by norm_num, by norm_num, by norm_num, by norm_num [k, ψMin],
    by norm_num, by norm_num [k, ψMax], by rw [hfl_err]; norm_num [k, ψMin],
    by norm_num [k, η, s, ψMax], by rw [hyMin]; norm_num, hyMax_le8, hτ_le, hspan,
    hstated, hmaxmin, hbound, h136⟩

/-- Counterexample showing that Proposition `ergd` also fails when $\tau_- > \tau^{\star}$ (and
$y_+ < j_- + 2$), even with $s = 1$ and $1 \le y_- < y_+ \le k$: for $s = 1$, $k = 5$,
$\eta = 1/2$, $\psi_- = 7/3$, and $\psi_+ = 7/2$, all hypotheses of `mmxgrid`, `err`, and `ergd`
hold alongside $\tau^{\star} < \tau_-$, `orthoGDStatedRisk` evaluates to $1 / 48$, while
`orthoGDMaxMinRisk` and the true worst-case excess risk on $[\psi_-, \psi_+]$ equal $1 / 120$
(attained at $\psi = \psi_-$). -/
theorem ortho_gd_counterexample_tau_minus_gt_tau_star (d : ℕ) [NeZero d] :
    let s : ℝ := 1; let k : ℕ := 5; let η : ℝ := 1 / 2
    let ψMin : ℝ := 7 / 3; let ψMax : ℝ := 7 / 2
    0 < s ∧ 1 ≤ k ∧ 0 < η ∧ η * s < 1 ∧
      1 ≤ ψMin ∧ (k : ℝ) / (k + 1) < ψMin ∧ ψMin ≤ ψMax ∧ ψMax ≤ k ∧
      (Nat.floor ((k : ℝ) / ψMax) : ℝ) + 1 ≤ (k : ℝ) / ψMin ∧
      (1 - η * s) ^ k < (1 + s * ψMax)⁻¹ ∧
      1 ≤ Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ ∧
      Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ ≤ k ∧
      Real.log (2 / ((1 - η * s) + 1)) / Real.log (1 - η * s)⁻¹ <
        Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ -
          (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) ∧
      orthoGDStatedRisk s ψMin η = 1 / 48 ∧
      orthoGDMaxMinRisk s ψMin ψMax η = 1 / 120 ∧
      (∀ ψ, (hψ : ψ ∈ Set.Icc ψMin ψMax) →
        (orthogonalGaussianModel d s ψ (by norm_num)
          (by have := hψ.1; norm_num [ψMin] at this; linarith)).classExcessRisk
          (orthoGDGrid η k) ≤ 1 / 120) ∧
      (orthogonalGaussianModel d s ψMin (by norm_num) (by norm_num)).classExcessRisk
        (orthoGDGrid η k) = 1 / 120 := by
  intro s k η ψMin ψMax
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl_err : Nat.floor ((k : ℝ) / ψMax) = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hb_eq : 1 - η * s = 1 / 2 := by norm_num
  set yMin := Real.log (1 + s * ψMin) / Real.log (1 / 2 : ℝ)⁻¹
  set yMax := Real.log (1 + s * ψMax) / Real.log (1 / 2 : ℝ)⁻¹
  set τStar := Real.log (2 / ((1 / 2 : ℝ) + 1)) / Real.log (1 / 2 : ℝ)⁻¹
  have hpow2 : Real.log ((2 : ℝ) ^ (2 : ℕ)) = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hpow3 : Real.log ((2 : ℝ) ^ (3 : ℕ)) = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have h2eq : Real.log ((2 : ℝ) ^ (2 : ℕ)) / Real.log 2 = 2 := by rw [hpow2]; field_simp
  have h3eq : Real.log ((2 : ℝ) ^ (3 : ℕ)) / Real.log 2 = 3 := by rw [hpow3]; field_simp
  have hyMin_gt1 : 1 < yMin := by
    rw [show yMin = Real.log (10 / 3) / Real.log 2 from by norm_num [yMin], ← div_self hlog2.ne']
    exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hlog2
  have hyMin_lt2 : yMin < 2 := by
    have hy : yMin = Real.log (10 / 3) / Real.log 2 := by norm_num [yMin]
    have hlt := div_lt_div_of_pos_right
      (Real.log_lt_log (by norm_num : (0 : ℝ) < 10 / 3)
        (by norm_num : (10 : ℝ) / 3 < (2 : ℝ) ^ (2 : ℕ))) hlog2
    linarith
  have hjMin : Nat.floor yMin = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num [hyMin_gt1.le], by norm_num [hyMin_lt2]⟩
  have hbyMin : ((1 : ℝ) / 2) ^ yMin = 3 / 10 := by
    have h1 := gd_rpow_log_eq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by norm_num : (0 : ℝ) < 10 / 3)
    rw [show yMin = Real.log (10 / 3) / Real.log (1 / 2 : ℝ)⁻¹ from by norm_num [yMin], h1]
    norm_num
  have hbτMin : ((1 : ℝ) / 2) ^ (yMin - 1) = 3 / 5 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, hbyMin]; norm_num
  obtain ⟨hτs0, hτs1, hbτs⟩ := gd_tauStar_bounds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hτ_gt : τStar < yMin - 1 := by
    by_contra hle; push Not at hle
    have h1 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hle
    rw [hbτMin, hbτs] at h1; norm_num at h1
  have hstated : orthoGDStatedRisk s ψMin η = 1 / 48 := by
    dsimp only [orthoGDStatedRisk]; rw [hb_eq]
    change (1 / 2 : ℝ) ^ ((Nat.floor yMin : ℝ) - τStar) *
      max (min (1 - (1 / 2 : ℝ) ^ max (yMin - Nat.floor yMin) τStar)
            ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (max (yMin - Nat.floor yMin) τStar - 1) - 1)) ^ 2)
          ((1 / 2 : ℝ) * min (1 - (1 / 2 : ℝ) ^ min (yMin - Nat.floor yMin) τStar)
            ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (min (yMin - Nat.floor yMin) τStar - 1) - 1)) ^ 2) =
      1 / 48
    rw [hjMin, Nat.cast_one, max_eq_left hτ_gt.le, min_eq_right hτ_gt.le,
      gdVal_sub_eq (by norm_num), gdVal_sub_eq (by norm_num), Real.rpow_sub (by norm_num),
      Real.rpow_one, hbτMin, hbτs]; norm_num
  have hyMax_gt2 : 2 < yMax := by
    have hy : yMax = Real.log (9 / 2) / Real.log 2 := by norm_num [yMax]
    have hlt := div_lt_div_of_pos_right
      (Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
        (by norm_num : (2 : ℝ) ^ (2 : ℕ) < 9 / 2)) hlog2
    linarith
  have hyMax_lt3 : yMax < 3 := by
    have hy : yMax = Real.log (9 / 2) / Real.log 2 := by norm_num [yMax]
    have hlt := div_lt_div_of_pos_right
      (Real.log_lt_log (by norm_num : (0 : ℝ) < 9 / 2)
        (by norm_num : (9 : ℝ) / 2 < (2 : ℝ) ^ (3 : ℕ))) hlog2
    linarith
  have hyMax_le_k : Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ ≤ k := by
    have heq : Real.log (1 + s * ψMax) / Real.log (1 - η * s)⁻¹ = yMax := by norm_num [yMax, s, η]
    rw [heq]; exact le_trans hyMax_lt3.le (by norm_num [k])
  have hyMin_ge1 : 1 ≤ Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ := by
    have heq : Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ = yMin := by norm_num [yMin, s, η]
    rw [heq]; exact hyMin_gt1.le
  have hbyMax : ((1 : ℝ) / 2) ^ yMax = 2 / 9 := by
    have h1 := gd_rpow_log_eq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by norm_num : (0 : ℝ) < 9 / 2)
    rw [show yMax = Real.log (9 / 2) / Real.log (1 / 2 : ℝ)⁻¹ from by norm_num [yMax], h1]
    norm_num
  have hbτ2 : ((1 : ℝ) / 2) ^ (yMax - 2) = 8 / 9 := by
    rw [Real.rpow_sub (by norm_num)]
    have h2 : ((1 : ℝ) / 2) ^ (2 : ℝ) = 1 / 4 := by norm_num
    rw [hbyMax, h2]; norm_num
  have hyMax2_lt : yMax - 2 < τStar := by
    by_contra hle; push Not at hle
    have h1 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hle
    rw [hbτ2, hbτs] at h1; norm_num at h1
  have hmaxmin : orthoGDMaxMinRisk s ψMin ψMax η = 1 / 120 := by
    dsimp only [orthoGDMaxMinRisk]; rw [hb_eq]
    change s⁻¹ * max
      (gdPieceSup (1 / 2) τStar (Nat.floor yMin) (yMin - Nat.floor yMin)
        (min 1 (yMax - Nat.floor yMin)))
      (if (Nat.floor yMin : ℝ) + 1 ≤ yMax then
        gdPieceSup (1 / 2) τStar (Nat.floor yMin + 1) 0 (min 1 (yMax - (Nat.floor yMin + 1)))
      else 0) = 1 / 120
    have hbranch : (Nat.floor yMin : ℝ) + 1 ≤ yMax := by rw [hjMin]; norm_num; linarith
    have hif : (if (Nat.floor yMin : ℝ) + 1 ≤ yMax then
        gdPieceSup (1 / 2) τStar (Nat.floor yMin + 1) 0 (min 1 (yMax - (Nat.floor yMin + 1)))
      else 0) =
        gdPieceSup (1 / 2) τStar (Nat.floor yMin + 1) 0 (min 1 (yMax - (Nat.floor yMin + 1))) := by
      split_ifs; rfl
    rw [hif, hjMin, Nat.cast_one]
    have hmin1 : min 1 (yMax - 1) = 1 := min_eq_left (by linarith)
    have hmin2 : min 1 (yMax - (1 + 1)) = yMax - 2 := by rw [min_eq_right (by linarith)]; ring
    dsimp only [gdPieceSup]
    rw [hmin1, min_eq_left hτs1.le, max_eq_left hτ_gt.le, hmin2, min_eq_right hyMax2_lt.le,
      max_eq_right (by linarith : 0 ≤ yMax - 2), gdVal_sub_eq (by norm_num),
      gdVal_sub_eq (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num),
      Real.rpow_one]
    have h2 : (1 / 2 : ℝ) ^ (yMax - 2) = 8 / 9 := hbτ2
    have hsub_eq : (↑(1 + 1 : ℕ) : ℝ) - (yMax - 2) = (2 : ℝ) - (yMax - 2) := by norm_num
    rw [hsub_eq, Real.rpow_sub (by norm_num), show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 from by norm_num,
      hbyMin, h2]; norm_num [s]
  have hbound : ∀ ψ, (hψ : ψ ∈ Set.Icc ψMin ψMax) →
      (orthogonalGaussianModel d s ψ (by norm_num)
        (by have := hψ.1; norm_num [ψMin] at this; linarith)).classExcessRisk
        (orthoGDGrid η k) ≤ 1 / 120 := by
    intro ψ hψ
    have hhub := (ortho_gd_classExcessRisk_maxmin d (by norm_num : 0 < s) (by omega : 1 ≤ k)
      (by norm_num : 0 < η) (by norm_num : η * s < 1) (by norm_num : 0 < ψMin)
      (by norm_num : ψMin ≤ ψMax) hyMin_ge1 hyMax_le_k).1 ψ
      (by have := hψ.1; norm_num [ψMin] at this; linarith) hψ
    exact hhub.trans_eq hmaxmin
  have hclass : (orthogonalGaussianModel d s ψMin (by norm_num) (by norm_num)).classExcessRisk
      (orthoGDGrid η k) = 1 / 120 :=
    orthoGDGrid_classExcessRisk_of_min d (by norm_num) (by norm_num) (by omega) ⟨1, by omega⟩
      (by norm_num) (fun m => by fin_cases m <;> norm_num)
  have hτ_out : Real.log (2 / ((1 - η * s) + 1)) / Real.log (1 - η * s)⁻¹ <
      Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ -
        (Nat.floor (Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹) : ℝ) := by
    have h1 : Real.log (2 / ((1 - η * s) + 1)) / Real.log (1 - η * s)⁻¹ = τStar := by
      norm_num [τStar, s, η]
    have h2 : Real.log (1 + s * ψMin) / Real.log (1 - η * s)⁻¹ = yMin := by
      norm_num [yMin, s, ψMin, η]
    rw [h1, h2, hjMin, Nat.cast_one]; exact hτ_gt
  exact ⟨by norm_num, by omega, by norm_num, by norm_num, by norm_num, by norm_num [k, ψMin],
    by norm_num, by norm_num [k, ψMax], by rw [hfl_err]; norm_num [k, ψMin],
    by norm_num [k, η, s, ψMax], hyMin_ge1, hyMax_le_k, hτ_out, hstated, hmaxmin, hbound, hclass⟩

end GDMaxMin

end Papers.arxiv_2108_11872
