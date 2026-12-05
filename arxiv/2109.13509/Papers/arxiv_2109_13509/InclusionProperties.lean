module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Ahuja, Asena Çetinkaya, Naveen Kumar
   Jain, "Mittag-Leffler Operator Connected with Certain Subclasses of Bazilevi\u{c} functions",
   arXiv:2109.13509 (v1), https://arxiv.org/abs/2109.13509. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.DifferentialSubordinationExt
public import PaperLib.Analysis.UnivalentFunctions.PrincipalPower
public import Papers.arxiv_2109_13509.Classes

/-!
# Inclusion Properties of the Generalized Mittag-Leffler Bazilevič Class

Formalizes Section 2 of the paper: the improved Pinchuk–Padmanabhan inclusion order
$\rho_1 = (2\vartheta\rho + \lambda\gamma) / (2\vartheta + \lambda\gamma)$, the main inclusion
theorem into $\mathcal{P}_k(\rho_1)$ via principal complex power monodromy dichotomy and Miller's
differential inequality, the specialization to Noor's class at $m = 0$, $\lambda = 1$,
$\alpha = 0$, $\beta = 1$, the nested class inclusion
$\mathcal{M}^{m,\gamma_2}_{\lambda,\alpha,\beta}(k,\vartheta,\rho) \subset
\mathcal{M}^{m,\gamma_1}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$ for $0 \le \gamma_1 < \gamma_2$
together with a strictness witness, Noor's inclusion remark, and a concrete polynomial non-vacuity
witness, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_13509.inclusionOrder`: improved Pinchuk–Padmanabhan order $\rho_1$, with
  `inclusionOrder_def`, `inclusionOrder_apply`, `inclusionOrder_zero_lam`,
  `inclusionOrder_zero_gamma`, `le_inclusionOrder`, `inclusionOrder_lt_one`, and
  `inclusionOrder_nonneg`.
- `Papers.arxiv_2109_13509.theorem_2_1`: inclusion of
  $\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$ into the Pinchuk–Padmanabhan
  condition $(dslope\,(\mathcal{E}^m_{\lambda,\alpha,\beta} f)\,0)^\vartheta \in
  \mathcal{P}_k(\rho_1)$.
- `Papers.arxiv_2109_13509.corollary_2_2`, `Papers.arxiv_2109_13509.corollary_2_2_noor`:
  specialization to $m = 0$, $\lambda = 1$, $\alpha = 0$, $\beta = 1$ and Noor's class.
- `Papers.arxiv_2109_13509.theorem_2_3`, `Papers.arxiv_2109_13509.theorem_2_3_strict`:
  monotonicity inclusion for $0 \le \gamma_1 < \gamma_2$ and strictness witness via the Cayley–
  Carathéodory kernel.
- `Papers.arxiv_2109_13509.remark_2_4`: Noor's inclusion for $\mathcal{M}^\gamma(k,\vartheta,
  \rho)$.
- `Papers.arxiv_2109_13509.nonvacuity_witness_theorem_2_1`: joint non-vacuity witness on
  $f(z) = z + \frac{1}{16} z^2$.

## Source correspondence

In `main.tex` (`arXiv:2109.13509v1`, Section 2, lines 197–278):
- `\eqref{eq:rho1}` (line 205): `inclusionOrder`.
- Theorem 2.1 (`\label{teo1}`, lines 199–253): `theorem_2_1`.
- Corollary 2.2 (lines 255–260): `corollary_2_2`, `corollary_2_2_noor`.
- Theorem 2.3 (`\label{teo2}`, lines 262–275): `theorem_2_3`, `theorem_2_3_strict`.
- Remark 2.4 (lines 277–278): `remark_2_4`.
-/

public section

namespace Papers.arxiv_2109_13509

open Complex Filter Metric Set Topology

/-! ### Improved Pinchuk–Padmanabhan Inclusion Order -/

/-- Improved Pinchuk–Padmanabhan order `(2 * ϑ * ρ + lam * γ) / (2 * ϑ + lam * γ)`. -/
noncomputable def inclusionOrder (lam γ ϑ ρ : ℝ) : ℝ :=
  (2 * ϑ * ρ + lam * γ) / (2 * ϑ + lam * γ)

/-- Unapplied definitional equation for `inclusionOrder`. -/
theorem inclusionOrder_def (lam γ ϑ : ℝ) :
    inclusionOrder lam γ ϑ = fun ρ ↦ (2 * ϑ * ρ + lam * γ) / (2 * ϑ + lam * γ) := by rfl

/-- Pointwise evaluation formula for `inclusionOrder`. -/
@[simp, grind =]
theorem inclusionOrder_apply (lam γ ϑ ρ : ℝ) :
    inclusionOrder lam γ ϑ ρ = (2 * ϑ * ρ + lam * γ) / (2 * ϑ + lam * γ) := by rfl

/-- At `lam = 0` and nonzero `ϑ`, `inclusionOrder 0 γ ϑ ρ` reduces to `ρ`. -/
theorem inclusionOrder_zero_lam (γ : ℝ) {ϑ : ℝ} (hϑ : ϑ ≠ 0) (ρ : ℝ) :
    inclusionOrder 0 γ ϑ ρ = ρ := by
  rw [inclusionOrder_apply]
  field_simp [hϑ]
  ring

/-- At `γ = 0` and nonzero `ϑ`, `inclusionOrder lam 0 ϑ ρ` reduces to `ρ`. -/
theorem inclusionOrder_zero_gamma (lam : ℝ) {ϑ : ℝ} (hϑ : ϑ ≠ 0) (ρ : ℝ) :
    inclusionOrder lam 0 ϑ ρ = ρ := by
  rw [inclusionOrder_apply]
  field_simp [hϑ]
  ring

/-- Lower bound `ρ ≤ inclusionOrder lam γ ϑ ρ` for `0 ≤ lam`, `0 ≤ γ`, `0 < ϑ`, and `ρ < 1`. -/
theorem le_inclusionOrder {lam γ ϑ ρ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (hϑ : 0 < ϑ)
    (hρ : ρ < 1) : ρ ≤ inclusionOrder lam γ ϑ ρ := by
  rw [inclusionOrder_apply]
  have hden : 0 < 2 * ϑ + lam * γ := by nlinarith
  rw [le_div_iff₀ hden]
  nlinarith [mul_nonneg hlam hγ]

/-- Upper bound `inclusionOrder lam γ ϑ ρ < 1` for `0 ≤ lam`, `0 ≤ γ`, `0 < ϑ`, and `ρ < 1`. -/
theorem inclusionOrder_lt_one {lam γ ϑ ρ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (hϑ : 0 < ϑ)
    (hρ : ρ < 1) : inclusionOrder lam γ ϑ ρ < 1 := by
  rw [inclusionOrder_apply]
  have hden : 0 < 2 * ϑ + lam * γ := by nlinarith
  rw [div_lt_one hden]
  nlinarith

/-- Nonnegativity `0 ≤ inclusionOrder lam γ ϑ ρ` when `0 ≤ lam`, `0 ≤ γ`, `0 < ϑ`, and `0 ≤ ρ`. -/
theorem inclusionOrder_nonneg {lam γ ϑ ρ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (hϑ : 0 < ϑ)
    (hρ0 : 0 ≤ ρ) : 0 ≤ inclusionOrder lam γ ϑ ρ := by
  rw [inclusionOrder_apply]
  exact div_nonneg (by nlinarith) (by nlinarith)

/-! ### Main Inclusion Theorem and Noor Specialization -/

private lemma dslope_eqOn_of_eqOn_ball {g₁ g₂ : ℂ → ℂ} (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope g₁ 0) (dslope g₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same,
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz,
      heq (mem_ball_self one_pos)]

/-- Inclusion theorem for $\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$:
if $f$ satisfies `InMittagLefflerBazilevic m lam α β (γ : ℂ) k ϑ ρ f` with `0 ≤ lam`,
`0 < α.re ∨ α = 0`, `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`, `2 ≤ k`, `0 < ϑ`, `ρ < 1`, and
`0 < γ`, then `fun z ↦ dslope (mittagLefflerOp m lam α β f) 0 z ^ (ϑ : ℂ)` belongs to
`Complex.IsPinchukPadmanabhan k (inclusionOrder lam γ ϑ ρ)`. -/
theorem theorem_2_1 (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {k ϑ ρ γ : ℝ} (hk : 2 ≤ k) (hϑ : 0 < ϑ)
    (hρ : ρ < 1) (hγ : 0 < γ) {f : ℂ → ℂ}
    (hf : InMittagLefflerBazilevic m lam α β (γ : ℂ) k ϑ ρ f) :
    Complex.IsPinchukPadmanabhan k (inclusionOrder lam γ ϑ ρ)
      (fun z ↦ dslope (mittagLefflerOp m lam α β f) 0 z ^ (ϑ : ℂ)) := by
  have hfA : IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  have hmA : IsNormalizedAnalytic (mittagLefflerOp m lam α β f) :=
    isNormalizedAnalytic_mittagLefflerOp m lam hα hβ hfA
  let g : ℂ → ℂ := dslope (mittagLefflerOp m lam α β f) 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hmA.differentiableOn_dslope
  have hg0 : g 0 = 1 := hmA.dslope_zero
  have hexpr_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 - (γ : ℂ)) * g z ^ (ϑ : ℂ) +
          (γ : ℂ) * (g z + (lam : ℂ) * z * deriv g z) * g z ^ ((ϑ - 1 : ℝ) : ℂ) =
        mittagLefflerBazilevicExpr m lam α β (γ : ℂ) ϑ f z := fun z hz ↦
    (mittagLefflerBazilevicExpr_eq_dslope_recurrence m lam hα hβ (γ : ℂ) ϑ hfA.differentiableOn
      hz).symm
  have hcont : ContinuousOn (fun z ↦ (1 - (γ : ℂ)) * g z ^ (ϑ : ℂ) +
      (γ : ℂ) * (g z + (lam : ℂ) * z * deriv g z) * g z ^ ((ϑ - 1 : ℝ) : ℂ))
      (Metric.ball 0 1) :=
    hf.isPinchukPadmanabhan.differentiableOn.continuousOn.congr fun z hz ↦ hexpr_eq z hz
  have hdich : (∃ n : ℕ, 1 ≤ n ∧ ϑ = (n : ℝ)) ∨
      ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ∈ Complex.slitPlane :=
    Complex.cpow_dichotomy_of_continuousOn one_pos hϑ hg_diff hg0 hcont
  let q : ℂ → ℂ := fun z ↦ g z ^ (ϑ : ℂ)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    Complex.differentiableOn_cpow_of_dichotomy hg_diff hdich
  let c : ℝ := lam * γ / ϑ
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hlam hγ.le) hϑ.le
  let ζ : ℂ := (c : ℂ)
  have hζ_re : 0 ≤ ζ.re := by simpa [ζ] using hc
  let H : ℂ → ℂ := fun z ↦ q z + ζ * (z * deriv q z)
  have hH_eq : Set.EqOn H (mittagLefflerBazilevicExpr m lam α β (γ : ℂ) ϑ f) (Metric.ball 0 1) :=
    fun z hz ↦ by
      have hbaz := Complex.bazilevicExpr_eq_add_mul_deriv hϑ (lam := (lam : ℂ)) (γ := (γ : ℂ))
        hg_diff hdich hz
      have hζ_eq : (lam : ℂ) * (γ : ℂ) / (ϑ : ℂ) = ζ := by dsimp [ζ, c]; push_cast; rfl
      dsimp [H, q]
      rw [← hζ_eq, ← hbaz]
      exact hexpr_eq z hz
  have hH_pp : Complex.IsPinchukPadmanabhan k ρ H :=
    hf.isPinchukPadmanabhan.congr hH_eq.symm
  obtain ⟨H₁, H₂, hH₁, hH₂, hH_rep⟩ :=
    (Complex.isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk hρ).mp hH_pp
  let ρ₁ : ℝ := inclusionOrder lam γ ϑ ρ
  have hρ₁_lt : ρ₁ < 1 := inclusionOrder_lt_one hlam hγ.le hϑ hρ
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have h1ρ₁ : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁_lt
  have h1ρ_ne : ((1 - ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1ρ.ne'
  have h1ρ₁_ne : ((1 - ρ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1ρ₁.ne'
  have hden_ne : 2 * ϑ + lam * γ ≠ 0 := by nlinarith
  have hcancel : (ρ₁ - ρ) - c * (1 - ρ₁) / 2 = 0 := by
    dsimp [ρ₁, c]
    rw [inclusionOrder_apply]
    field_simp [hden_ne, hϑ.ne']
    ring
  let Ψ : ℂ × ℂ → ℂ := fun uv ↦
    (((1 - ρ₁ : ℝ) : ℂ) * uv.1 + ((ρ₁ - ρ : ℝ) : ℂ) +
      ζ * ((1 - ρ₁ : ℝ) : ℂ) * uv.2) / ((1 - ρ : ℝ) : ℂ)
  have hΨ_im : ∀ u₂ v₁ : ℝ, ((u₂ : ℂ) * I, (v₁ : ℂ)) ∈ (Set.univ : Set (ℂ × ℂ)) →
      v₁ ≤ -(1 + u₂ ^ 2) / 2 → (Ψ ((u₂ : ℂ) * I, (v₁ : ℂ))).re ≤ 0 := by
    intro u₂ v₁ _ hv₁
    have hre_eq : (Ψ ((u₂ : ℂ) * I, (v₁ : ℂ))).re = ((ρ₁ - ρ) + c * (1 - ρ₁) * v₁) / (1 - ρ) := by
      dsimp [Ψ, ζ]
      rw [Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
      ring
    rw [hre_eq]
    have hc1 : 0 ≤ c * (1 - ρ₁) := mul_nonneg hc h1ρ₁.le
    have hmul_le : c * (1 - ρ₁) * v₁ ≤ c * (1 - ρ₁) * (-(1 + u₂ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hv₁ hc1
    have hnum_le : (ρ₁ - ρ) + c * (1 - ρ₁) * v₁ ≤ 0 := by
      have hu2 : 0 ≤ c * (1 - ρ₁) / 2 * u₂ ^ 2 :=
        mul_nonneg (div_nonneg hc1 (by norm_num)) (sq_nonneg u₂)
      linarith [hcancel]
    exact div_nonpos_of_nonpos_of_nonneg hnum_le h1ρ.le
  have hcar_inv : ∀ {Hi : ℂ → ℂ}, Complex.IsCaratheodoryOfOrder ρ Hi →
      Complex.IsCaratheodoryOfOrder ρ₁ (Complex.eulerDifferentialInverse ζ Hi) := by
    intro Hi hHi
    let qi : ℂ → ℂ := Complex.eulerDifferentialInverse ζ Hi
    let pi : ℂ → ℂ := fun z ↦ (qi z - (ρ₁ : ℂ)) / ((1 - ρ₁ : ℝ) : ℂ)
    have hqi_diff : DifferentiableOn ℂ qi (Metric.ball 0 1) :=
      Complex.differentiableOn_eulerDifferentialInverse hζ_re hHi.differentiableOn
    have hqi_zero : qi 0 = 1 := by
      dsimp [qi]
      rw [Complex.eulerDifferentialInverse_zero, hHi.map_zero]
    have hpi_diff : DifferentiableOn ℂ pi (Metric.ball 0 1) :=
      (hqi_diff.sub (differentiableOn_const _)).div_const _
    have hpi_zero : pi 0 = 1 := by
      dsimp [pi]
      rw [hqi_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub, div_self h1ρ₁_ne,
        Complex.ofReal_one]
    have hpi_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Ψ (pi z, z * deriv pi z)).re := by
      intro z hz
      have hderiv_pi : deriv pi z = deriv qi z / ((1 - ρ₁ : ℝ) : ℂ) := by
        have hqi_at := (hqi_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
        exact ((hqi_at.sub_const (ρ₁ : ℂ)).div_const ((1 - ρ₁ : ℝ) : ℂ)).deriv
      have hode := Complex.eulerDifferentialInverse_add_mul_deriv hζ_re hHi.differentiableOn hz
      change qi z + ζ * (z * deriv qi z) = Hi z at hode
      have hΨ_eq : Ψ (pi z, z * deriv pi z) = (Hi z - (ρ : ℂ)) / ((1 - ρ : ℝ) : ℂ) := by
        dsimp [Ψ, pi]
        rw [hderiv_pi, ← hode]
        field_simp [h1ρ₁_ne, h1ρ_ne]
        push_cast
        ring
      rw [hΨ_eq, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      exact div_pos (sub_pos.mpr (hHi.re_gt hz)) h1ρ
    have hpi_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (pi z).re :=
      Complex.miller_differential_inequality one_pos hΨ_im hpi_diff hpi_zero
        (fun _ _ ↦ Set.mem_univ _) hpi_pos
    have hpi_car : Complex.IsNormalizedCaratheodory pi :=
      Complex.isCaratheodoryOfOrder_zero_iff.mp
        (Complex.isCaratheodoryOfOrder_iff.mpr ⟨hpi_diff, hpi_zero, hpi_re⟩)
    exact (Complex.isCaratheodoryOfOrder_iff_isNormalizedCaratheodory hρ₁_lt).mpr hpi_car
  let q₁ : ℂ → ℂ := Complex.eulerDifferentialInverse ζ H₁
  let q₂ : ℂ → ℂ := Complex.eulerDifferentialInverse ζ H₂
  have hq₁_diff : DifferentiableOn ℂ q₁ (Metric.ball 0 1) :=
    Complex.differentiableOn_eulerDifferentialInverse hζ_re hH₁.differentiableOn
  have hq₂_diff : DifferentiableOn ℂ q₂ (Metric.ball 0 1) :=
    Complex.differentiableOn_eulerDifferentialInverse hζ_re hH₂.differentiableOn
  let qcomb : ℂ → ℂ := fun z ↦
    ((k / 4 + 1 / 2 : ℝ) : ℂ) * q₁ z - ((k / 4 - 1 / 2 : ℝ) : ℂ) * q₂ z
  have hqcomb_diff : DifferentiableOn ℂ qcomb (Metric.ball 0 1) :=
    (hq₁_diff.const_mul _).sub (hq₂_diff.const_mul _)
  have hq_inv : Set.EqOn q (Complex.eulerDifferentialInverse ζ H) (Metric.ball 0 1) :=
    Complex.eqOn_eulerDifferentialInverse_of_eq hζ_re hq_diff fun _ _ ↦ rfl
  have hqcomb_inv : Set.EqOn qcomb (Complex.eulerDifferentialInverse ζ H) (Metric.ball 0 1) := by
    refine Complex.eqOn_eulerDifferentialInverse_of_eq hζ_re hqcomb_diff fun z hz ↦ ?_
    have hd1 : DifferentiableAt ℂ q₁ z := hq₁_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hd2 : DifferentiableAt ℂ q₂ z := hq₂_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hdq : deriv qcomb z = ((k / 4 + 1 / 2 : ℝ) : ℂ) * deriv q₁ z -
        ((k / 4 - 1 / 2 : ℝ) : ℂ) * deriv q₂ z :=
      ((hd1.hasDerivAt.const_mul _).sub (hd2.hasDerivAt.const_mul _)).deriv
    have h1 := Complex.eulerDifferentialInverse_add_mul_deriv hζ_re hH₁.differentiableOn hz
    have h2 := Complex.eulerDifferentialInverse_add_mul_deriv hζ_re hH₂.differentiableOn hz
    change q₁ z + ζ * (z * deriv q₁ z) = H₁ z at h1
    change q₂ z + ζ * (z * deriv q₂ z) = H₂ z at h2
    dsimp [qcomb]
    rw [hdq, hH_rep z hz, ← h1, ← h2]
    ring
  exact (Complex.isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk hρ₁_lt).mpr
    ⟨q₁, q₂, hcar_inv hH₁, hcar_inv hH₂, fun z hz ↦ (hq_inv hz).trans (hqcomb_inv hz).symm⟩

/-- Specialization of `theorem_2_1` to `m = 0`, `lam = 1`, `α = 0`, and `β = 1`. -/
theorem corollary_2_2 {k ϑ ρ γ : ℝ} (hk : 2 ≤ k) (hϑ : 0 < ϑ) (hρ : ρ < 1) (hγ : 0 < γ)
    {f : ℂ → ℂ} (hf : InMittagLefflerBazilevic 0 1 0 1 (γ : ℂ) k ϑ ρ f) :
    Complex.IsPinchukPadmanabhan k ((2 * ϑ * ρ + γ) / (2 * ϑ + γ))
      (fun z ↦ dslope f 0 z ^ (ϑ : ℂ)) := by
  have hres := theorem_2_1 0 zero_le_one (Or.inr rfl)
    (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
    hk hϑ hρ hγ hf
  have hord : inclusionOrder 1 γ ϑ ρ = (2 * ϑ * ρ + γ) / (2 * ϑ + γ) := by
    rw [inclusionOrder_apply, one_mul]
  have hd_eq : Set.EqOn (dslope (mittagLefflerOp 0 1 0 1 f) 0) (dslope f 0) (Metric.ball 0 1) :=
    dslope_eqOn_of_eqOn_ball (mittagLefflerOp_zero_zero_one_eqOn 1 hf.isNormalizedAnalytic)
  rw [hord] at hres
  exact hres.congr fun z hz ↦ by dsimp only; rw [hd_eq hz]

/-- Noor-class form of `corollary_2_2`: if `f` satisfies `noorClass (γ : ℂ) k ϑ ρ f` with
`2 ≤ k`, `0 < ϑ`, `ρ < 1`, and `0 < γ`, then `fun z ↦ dslope f 0 z ^ (ϑ : ℂ)` belongs to
`Complex.IsPinchukPadmanabhan k ((2 * ϑ * ρ + γ) / (2 * ϑ + γ))`. -/
theorem corollary_2_2_noor {k ϑ ρ γ : ℝ} (hk : 2 ≤ k) (hϑ : 0 < ϑ) (hρ : ρ < 1) (hγ : 0 < γ)
    {f : ℂ → ℂ} (hf : noorClass (γ : ℂ) k ϑ ρ f) :
    Complex.IsPinchukPadmanabhan k ((2 * ϑ * ρ + γ) / (2 * ϑ + γ))
      (fun z ↦ dslope f 0 z ^ (ϑ : ℂ)) :=
  corollary_2_2 hk hϑ hρ hγ
    ((example_1_4 (γ : ℂ) k ϑ ρ ((noorClass_iff _ _ _ _ _).mp hf).2.1).mpr hf)

/-! ### Monotonicity Inclusion in $\gamma$ and Strictness Witness -/

/-- Nested inclusion for $\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$:
whenever `0 ≤ lam`, `0 < α.re ∨ α = 0`, `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`, `2 ≤ k`,
`0 < ϑ`, `ρ < 1`, and `0 ≤ γ₁ < γ₂`, `InMittagLefflerBazilevic m lam α β (γ₂ : ℂ) k ϑ ρ f`
implies `InMittagLefflerBazilevic m lam α β (γ₁ : ℂ) k ϑ ρ f`. -/
theorem theorem_2_3 (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {k ϑ ρ γ₁ γ₂ : ℝ} (hk : 2 ≤ k) (hϑ : 0 < ϑ)
    (hρ : ρ < 1) (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ < γ₂) {f : ℂ → ℂ}
    (hf : InMittagLefflerBazilevic m lam α β (γ₂ : ℂ) k ϑ ρ f) :
    InMittagLefflerBazilevic m lam α β (γ₁ : ℂ) k ϑ ρ f := by
  have hγ₂ : 0 < γ₂ := lt_of_le_of_lt hγ₁ hγ₁₂
  let H₁ : ℂ → ℂ := fun z ↦ dslope (mittagLefflerOp m lam α β f) 0 z ^ (ϑ : ℂ)
  let H₂ : ℂ → ℂ := mittagLefflerBazilevicExpr m lam α β (γ₂ : ℂ) ϑ f
  have hH₁_ord : Complex.IsPinchukPadmanabhan k (inclusionOrder lam γ₂ ϑ ρ) H₁ :=
    theorem_2_1 m hlam hα hβ hk hϑ hρ hγ₂ hf
  have hH₁ : Complex.IsPinchukPadmanabhan k ρ H₁ :=
    hH₁_ord.mono hk le_rfl (le_inclusionOrder hlam hγ₂.le hϑ hρ)
      (inclusionOrder_lt_one hlam hγ₂.le hϑ hρ)
  have hH₂ : Complex.IsPinchukPadmanabhan k ρ H₂ := hf.isPinchukPadmanabhan
  have ha : 0 ≤ 1 - γ₁ / γ₂ := sub_nonneg.mpr (div_le_one_of_le₀ hγ₁₂.le hγ₂.le)
  have hb : 0 ≤ γ₁ / γ₂ := div_nonneg hγ₁ hγ₂.le
  have hab : (1 - γ₁ / γ₂) + γ₁ / γ₂ = 1 := by ring
  have hconv : Complex.IsPinchukPadmanabhan k ρ ((1 - γ₁ / γ₂) • H₁ + (γ₁ / γ₂) • H₂) :=
    Complex.convex_setOf_isPinchukPadmanabhan hρ hH₁ hH₂ ha hb hab
  have hγ₂_ne : (γ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ₂.ne'
  rw [inMittagLefflerBazilevic_iff]
  refine ⟨hf.isNormalizedAnalytic, hconv.congr fun z _ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, H₁, H₂,
    mittagLefflerBazilevicExpr_apply]
  push_cast
  field_simp [hγ₂_ne]
  ring

/-- Strictness witness for `theorem_2_3`: `f(z) = z * cayleyCaratheodoryKernel z` belongs to
`InMittagLefflerBazilevic 0 1 0 1 0 2 1 0`, yet fails `InMittagLefflerBazilevic 0 1 0 1 1 2 1 0`.
-/
theorem theorem_2_3_strict :
    ∃ f : ℂ → ℂ, InMittagLefflerBazilevic 0 1 0 1 0 2 1 0 f ∧
      ¬ InMittagLefflerBazilevic 0 1 0 1 1 2 1 0 f := by
  let f : ℂ → ℂ := fun z ↦ z * Complex.cayleyCaratheodoryKernel z
  have hK : Complex.IsNormalizedCaratheodory Complex.cayleyCaratheodoryKernel :=
    Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hK_diff : DifferentiableOn ℂ Complex.cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp
      (Complex.isNormalizedCaratheodory_iff.mp hK).1).1
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := differentiableOn_id.mul hK_diff
  have hf_deriv0 : deriv f 0 = 1 := by
    have hK_at : DifferentiableAt ℂ Complex.cayleyCaratheodoryKernel 0 :=
      hK_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hmul := (hasDerivAt_id' 0).fun_mul hK_at.hasDerivAt
    simpa [f, Complex.cayleyCaratheodoryKernel_zero] using hmul.deriv
  have hfA : IsNormalizedAnalytic f :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], hf_deriv0⟩
  have hd_f : ∀ z : ℂ, dslope f 0 z = Complex.cayleyCaratheodoryKernel z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hf_deriv0, Complex.cayleyCaratheodoryKernel_zero]
    · rw [dslope_of_ne _ hz0, slope_def_field]
      simp [f, hz0]
  have hd_E0 : Set.EqOn (dslope (mittagLefflerOp 0 1 0 1 f) 0)
      Complex.cayleyCaratheodoryKernel (Metric.ball 0 1) := fun z hz ↦ by
    rw [dslope_eqOn_of_eqOn_ball (mittagLefflerOp_zero_zero_one_eqOn 1 hfA) hz, hd_f z]
  have hin0 : InMittagLefflerBazilevic 0 1 0 1 0 2 1 0 f := by
    rw [inMittagLefflerBazilevic_iff]
    refine ⟨hfA, (Complex.isPinchukPadmanabhan_two_zero_iff.mpr hK).congr fun z hz ↦ ?_⟩
    rw [mittagLefflerBazilevicExpr_apply, hd_E0 hz]
    simp
  refine ⟨f, hin0, fun hin1 ↦ ?_⟩
  obtain ⟨_, z₀, hz₀, hre_lt⟩ := Complex.exists_isNormalizedCaratheodory_re_add_mul_deriv_lt_zero
  have hexpr1 : Set.EqOn (mittagLefflerBazilevicExpr 0 1 0 1 1 1 f)
      (fun z ↦ Complex.cayleyCaratheodoryKernel z +
        z * deriv Complex.cayleyCaratheodoryKernel z) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mittagLefflerBazilevicExpr_eq_dslope_recurrence 0 1 (Or.inr rfl)
      (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
      1 1 hf_diff hz]
    dsimp only
    rw [hd_E0 hz, (hd_E0.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
      show ((1 : ℝ) - 1 : ℝ) = 0 by norm_num, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.cpow_one, Complex.cpow_zero]
    ring
  have hcara1 : Complex.IsNormalizedCaratheodory (fun z ↦
      Complex.cayleyCaratheodoryKernel z + z * deriv Complex.cayleyCaratheodoryKernel z) :=
    Complex.isPinchukPadmanabhan_two_zero_iff.mp (hin1.isPinchukPadmanabhan.congr hexpr1)
  linarith [hcara1.re_pos hz₀]

/-- Noor's inclusion remark at `m = 0`, `lam = 1`, `α = 0`, and `β = 1`: for `2 ≤ k`, `0 < ϑ`,
`ρ < 1`, and `0 ≤ γ₁ < γ₂`, `noorClass (γ₂ : ℂ) k ϑ ρ f` implies
`noorClass (γ₁ : ℂ) k ϑ ρ f`. -/
theorem remark_2_4 {k ϑ ρ γ₁ γ₂ : ℝ} (hk : 2 ≤ k) (hϑ : 0 < ϑ) (hρ : ρ < 1) (hγ₁ : 0 ≤ γ₁)
    (hγ₁₂ : γ₁ < γ₂) {f : ℂ → ℂ} (hf : noorClass (γ₂ : ℂ) k ϑ ρ f) :
    noorClass (γ₁ : ℂ) k ϑ ρ f := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
    ((noorClass_iff _ _ _ _ _).mp hf).2.1
  have hin₂ : InMittagLefflerBazilevic 0 1 0 1 (γ₂ : ℂ) k ϑ ρ f :=
    (example_1_4 (γ₂ : ℂ) k ϑ ρ hne).mpr hf
  have hin₁ : InMittagLefflerBazilevic 0 1 0 1 (γ₁ : ℂ) k ϑ ρ f :=
    theorem_2_3 0 zero_le_one (Or.inr rfl)
      (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
      hk hϑ hρ hγ₁ hγ₁₂ hin₂
  exact (example_1_4 (γ₁ : ℂ) k ϑ ρ hne).mp hin₁

/-! ### Joint Non-Vacuity Witness for Theorem 2.1 -/

/-- Joint non-vacuity witness for `theorem_2_1` on the non-identity polynomial
`f(z) = z + (1 / 16) * z^2` at `m = 1`, `lam = 1`, `α = 1`, `β = 1`, `k = 4`, `ϑ = 1`, `ρ = 0`,
and `γ = 1`. -/
theorem nonvacuity_witness_theorem_2_1 :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 16 : ℂ) * z ^ 2
    f ≠ id ∧ (0 : ℝ) ≤ 1 ∧ (0 < (1 : ℂ).re ∨ (1 : ℂ) = 0) ∧
      (∀ n k : ℕ, (1 : ℂ) * (n : ℂ) + 1 ≠ -(k : ℂ)) ∧ (2 : ℝ) ≤ 4 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 0 < inclusionOrder 1 1 1 0 ∧
      InMittagLefflerBazilevic 1 1 1 1 ((1 : ℝ) : ℂ) 4 1 0 f ∧
      Complex.IsPinchukPadmanabhan 4 (inclusionOrder 1 1 1 0)
        (fun z ↦ dslope (mittagLefflerOp 1 1 1 1 f) 0 z ^ ((1 : ℝ) : ℂ)) := by
  intro f
  have hne : f ≠ id := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [f] at h1
  have hdiff : Differentiable ℂ f :=
    differentiable_id.add ((differentiable_id.pow 2).const_mul (1 / 16 : ℂ))
  have hf_deriv0 : deriv f 0 = 1 := by
    have hd : HasDerivAt f (1 + (1 / 16 : ℂ) * (2 * 0)) 0 :=
      (hasDerivAt_id' 0).add (((hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 / 16 : ℂ)).congr_deriv
        (by ring))
    simpa using hd.deriv
  have hf_norm : IsNormalizedAnalytic f :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff.differentiableOn, by simp [f], hf_deriv0⟩
  let a : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | 1 => 1 | 2 => 1 / 16 | _ + 3 => 0
  have ha_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) :=
    fun z _ ↦ by
      have hfin : HasSum (fun n : ℕ ↦ a n * z ^ n) (∑ n ∈ Finset.range 3, a n * z ^ n) :=
        hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
          simp [a]
      simpa [a, Finset.sum_range_succ, f] using hfin
  have hcoeff : ∀ n : ℕ, taylorCoeffZero f n = a n :=
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball ha_sum
  have hE_eq : ∀ (m : ℕ) (z : ℂ),
      mittagLefflerOp m 1 1 1 f z = z + (2 ^ m / 16 : ℂ) * z ^ 2 := fun m z ↦ by
    rw [mittagLefflerOp_apply]
    have hsum :
        HasSum (fun n : ℕ ↦ mittagLefflerMultiplier m 1 1 1 n * taylorCoeffZero f n * z ^ n)
          (∑ n ∈ Finset.range 3,
            mittagLefflerMultiplier m 1 1 1 n * taylorCoeffZero f n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp [hcoeff (k + 3), a]
    rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hcoeff 0, hcoeff 1, hcoeff 2, mittagLefflerMultiplier_zero, mittagLefflerMultiplier_one,
      mittagLefflerMultiplier_add_two,
      show (1 : ℂ) * ((0 + 1 : ℕ) : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_one]
    rw [show (1 : ℂ) + ((0 + 1 : ℕ) : ℂ) * ((1 : ℝ) : ℂ) = 2 by norm_num]
    simp only [a, Nat.factorial_one, Nat.cast_one, mul_one, mul_zero, zero_mul, pow_one,
      zero_add, div_one, one_mul]
    ring
  have hdE_eq : ∀ (m : ℕ) (z : ℂ),
      dslope (mittagLefflerOp m 1 1 1 f) 0 z = 1 + (2 ^ m / 16 : ℂ) * z := fun m z ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, show deriv (mittagLefflerOp m 1 1 1 f) 0 =
        deriv (fun w : ℂ ↦ w + (2 ^ m / 16 : ℂ) * w ^ 2) 0 from
          congrArg (fun g ↦ deriv g 0) (funext (hE_eq m))]
      have hd : HasDerivAt (fun w : ℂ ↦ w + (2 ^ m / 16 : ℂ) * w ^ 2)
          (1 + (2 ^ m / 16 : ℂ) * (2 * 0)) 0 :=
        (hasDerivAt_id' 0).add (((hasDerivAt_pow 2 (0 : ℂ)).const_mul _).congr_deriv (by ring))
      simpa using hd.deriv
    · rw [dslope_of_ne _ hz0, slope_def_field, mittagLefflerOp_zero_arg, sub_zero, sub_zero,
        hE_eq m z]
      field_simp [hz0]
  have hexpr : ∀ z : ℂ,
      mittagLefflerBazilevicExpr 1 1 1 1 ((1 : ℝ) : ℂ) 1 f z = 1 + (1 / 4 : ℂ) * z := fun z ↦ by
    rw [mittagLefflerBazilevicExpr_apply, hdE_eq 2 z]
    simp only [Complex.ofReal_one, sub_self, Complex.ofReal_zero, Complex.cpow_one,
      Complex.cpow_zero, zero_mul, zero_add, one_mul, mul_one]
    norm_num
  have hcara : Complex.IsCaratheodoryOfOrder 0 (fun z : ℂ ↦ 1 + (1 / 4 : ℂ) * z) := by
    refine Complex.isCaratheodoryOfOrder_iff.mpr
      ⟨(differentiableOn_const _).add (differentiableOn_id.const_mul _), by simp,
      fun z hz ↦ ?_⟩
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : ‖(1 / 4 : ℂ) * z‖ < 1 / 4 := by
      rw [norm_mul, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) from by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hre : -(1 / 4 : ℝ) < ((1 / 4 : ℂ) * z).re := by
      linarith [neg_abs_le ((1 / 4 : ℂ) * z).re,
        (Complex.abs_re_le_norm ((1 / 4 : ℂ) * z)).trans_lt hnorm]
    rw [Complex.add_re, Complex.one_re]
    linarith
  have h2 : Complex.IsPinchukPadmanabhan 2 0
      (mittagLefflerBazilevicExpr 1 1 1 1 ((1 : ℝ) : ℂ) 1 f) :=
    ((Complex.isPinchukPadmanabhan_two_iff zero_lt_one).mpr hcara).congr fun z _ ↦ (hexpr z).symm
  have hin : InMittagLefflerBazilevic 1 1 1 1 ((1 : ℝ) : ℂ) 4 1 0 f :=
    (inMittagLefflerBazilevic_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨hf_norm, h2.mono (le_refl 2) (by norm_num) le_rfl zero_lt_one⟩
  have hβ11 : ∀ n k : ℕ, (1 : ℂ) * (n : ℂ) + 1 ≠ -(k : ℂ) :=
    (gamma_arg_ne_neg_nat_of_re_pos (α := 1) (β := 1) (Or.inl (by simp)) (by simp)).1
  refine ⟨hne, zero_le_one, Or.inl zero_lt_one, hβ11, by norm_num, zero_lt_one, zero_lt_one,
    zero_lt_one, by rw [inclusionOrder_apply]; norm_num, hin,
    theorem_2_1 1 zero_le_one (Or.inl zero_lt_one) hβ11 (by norm_num) zero_lt_one zero_lt_one
      zero_lt_one hin⟩

end Papers.arxiv_2109_13509
