module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Penalva, Mathieu Desroches, Antonio
   E. Teruel, Catalina Vich, "Slow passage through a Hopf-like bifurcation in piecewise linear
   systems: application to elliptic bursting", arXiv:2111.12416,
   https://arxiv.org/abs/2111.12416, DOI: https://doi.org/10.1063/5.0101778. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12416.BufferPoint

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Buffer-Point Slow-Manifold Connection and Spectral Regimes (`Lemma 6`)

Formalization of Lemma 6 in Section 3.1
of Penalva, Desroches, Teruel, and Vich (`arXiv:2111.12416v1`) under standard Lean axioms (see
`Papers.arxiv_2111_12416.BufferPointOrbit` for Theorem 3 `\label{th.delay.buf.point}` and
nearby-orbit blocking):

1. **Analytic slow-manifold connection (`\label{lema:m.k.bfpoint}`, Lemma 6)**: existence via the
   real-analytic Implicit Function Theorem of parameter curves $m(a, \varepsilon) =
   \frac{a\pi}{2(1 - a)} + O(\varepsilon)$, $k(a, \varepsilon) = \frac{a\pi}{2(1 - a)} +
   O(\varepsilon)$, and $\tau(a, \varepsilon) = \pi + O(\varepsilon)$ solving the rescaled
   connection equations `\eqref{eq:3eq}` for all $a \notin \{0, 1\}$ and small $\varepsilon > 0$.
   For $0 < a < \frac{4}{\pi + 4}$, $m_0 = k_0 < 2$, yielding lateral complex-conjugate focus
   factorizations (left node-focus $\alpha_L < 0, \lambda_L < 0, \lambda_L \alpha_L > 0$, right
   saddle-focus $\alpha_R > 0, \lambda_R < 0, \lambda_R \alpha_R < 0$) for small $\varepsilon > 0$.
2. **Real-root threshold**: for $\frac{4}{\pi + 4} \le a < 1$
   ($m_0 \ge 2$), the $\varepsilon = 0$ lateral characteristic polynomials factor completely over
   $\mathbb{R}$ and admit no non-real complex-conjugate factorization; at $a = \frac{4}{5}$
   ($m_0 = 2\pi > 2$), both lateral characteristic polynomials along the analytic branches have
   three distinct real roots for all sufficiently small $\varepsilon > 0$.
3. **Central-strip confinement (`exists_analytic_connection_strip`)**: for $0 < a < 1$ and small
   $\varepsilon > 0$, the connecting central-zone trajectory remains inside $[\rho, \mu]$ on
   $[0, \tau(a, \varepsilon)]$.

## Main declarations

* `Papers.arxiv_2111_12416.leftSlowEigFn`, `Papers.arxiv_2111_12416.rightSlowEigFn`,
  `Papers.arxiv_2111_12416.rescaledConnMap`, `Papers.arxiv_2111_12416.rescaledConnMap_of_ne`,
  `Papers.arxiv_2111_12416.rescaledConnMap_base_eq_zero`,
  `Papers.arxiv_2111_12416.rescaledConnJacobianMatPrinted`,
  `Papers.arxiv_2111_12416.rescaledConnJacobianDetPrinted`,
  `Papers.arxiv_2111_12416.rescaledConnJacobianMat_printed_erratum`.
* `Papers.arxiv_2111_12416.exists_analytic_connection_params`,
  `Papers.arxiv_2111_12416.bufferPoint_lemma6_real_roots_of_gt`,
  `Papers.arxiv_2111_12416.exists_analytic_connection_strip`.

## Source correspondence & errata

Corresponds to `PDTV.tex` (`arXiv:2111.12416v1`), Lemma 6
(`\label{lema:m.k.bfpoint}`, lines 639–713):

* In Lemma 6 (`PDTV.tex`, lines 705–712), the Jacobian matrix $D_{m,k,\tau}(\mathbf{s})$ prints
  $+1$ instead of $-1$ in entry $(1, 2)$ and $a\frac{a\pi}{2(a-1)}$ instead of
  $\frac{a^2\pi}{2(1-a)}$ in entry $(2, 3)$, yielding printed determinant $-a^2\pi(a-1)$ rather
  than $a^3\pi$. Both determinants are nonzero for $a \notin \{0, 1\}$, so the Implicit Function
  Theorem conclusion of Lemma 6 holds unchanged; `rescaledConnJacobianMat_printed_erratum`
  verifies the matrix entry discrepancies for all $a \notin \{0, 1\}$ and the determinant
  discrepancy at the standing parameter $a = 1/3 \in (0, 1)$.
-/

public section

open Filter Function Set
open scoped NNReal ENNReal Topology ContDiff

namespace Papers.arxiv_2111_12416

private theorem euclideanThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

private theorem toLp_three_eq_smul_add (x y z : ℝ) :
    (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3)) =
      x • PiLp.single 2 (0 : Fin 3) (1 : ℝ) + y • PiLp.single 2 (1 : Fin 3) (1 : ℝ) +
        z • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
  apply euclideanThree_ext <;> simp

private theorem hasDerivAt_toLp_three {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s, h s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f', g', h']) t := by
  simp_rw [toLp_three_eq_smul_add]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

private lemma contDiff_euclideanThree_apply (i : Fin 3) :
    ContDiff ℝ ω (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i) :=
  (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 3 ↦ ℝ) i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

private lemma contDiffAt_toLp_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f0 f1 f2 : E → ℝ} {x : E}
    (h0 : ContDiffAt ℝ ω f0 x) (h1 : ContDiffAt ℝ ω f1 x) (h2 : ContDiffAt ℝ ω f2 x) :
    ContDiffAt ℝ ω (fun q ↦ (WithLp.toLp 2 ![f0 q, f1 q, f2 q] : EuclideanSpace ℝ (Fin 3))) x := by
  simp_rw [toLp_three_eq_smul_add]
  exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)

/-! ### 5. Slow-manifold connection (`\label{lema:m.k.bfpoint}`, Lemma 6) -/

private lemma fderiv_comp_inr_real_eq {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {g : E₁ × ℝ → ℝ} {x : E₁} {y d : ℝ} (hg : DifferentiableAt ℝ g (x, y))
    (hderiv : HasDerivAt (fun t ↦ g (x, t)) d y) :
    fderiv ℝ g (x, y) ∘L ContinuousLinearMap.inr ℝ E₁ ℝ = d • ContinuousLinearMap.id ℝ ℝ := by
  ext
  have h1 : HasDerivAt (fun t ↦ g (x, t))
      ((fderiv ℝ g (x, y) ∘L ContinuousLinearMap.inr ℝ E₁ ℝ) 1) y :=
    (hg.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).hasDerivAt
  simp [h1.unique hderiv, smul_eq_mul]

private lemma smul_id_real_isInvertible {d : ℝ} (hd : d ≠ 0) :
    (d • ContinuousLinearMap.id ℝ ℝ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd), ?_⟩; ext; simp [smul_eq_mul]

private noncomputable def charPolyProd (p : (ℝ × ℝ) × ℝ) : ℝ := bufferCharPoly p.1.1 p.1.2 p.2

private lemma contDiff_charPolyProd : ContDiff ℝ ω charPolyProd := by
  unfold charPolyProd; simp only [bufferCharPoly_def]; fun_prop

private lemma charPolyProd_isInvertible (s₀ : ℝ) :
    (fderiv ℝ charPolyProd ((s₀, 0), 0) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  have hd : HasDerivAt (fun lam ↦ charPolyProd ((s₀, 0), lam)) (-1) 0 := by
    have hpoly : HasDerivAt (fun lam : ℝ ↦ -lam ^ 3 + s₀ * lam ^ 2 - lam - 0)
        (-(↑3 * (0 : ℝ) ^ (3 - 1)) + s₀ * (↑2 * (0 : ℝ) ^ (2 - 1)) - 1) 0 :=
      ((((hasDerivAt_pow 3 (0 : ℝ)).neg).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul s₀)).sub (hasDerivAt_id (0 : ℝ))).sub_const 0
    rw [show (fun lam ↦ charPolyProd ((s₀, 0), lam)) =
      fun lam : ℝ ↦ -lam ^ 3 + s₀ * lam ^ 2 - lam - 0 by
        ext lam; rw [charPolyProd, bufferCharPoly_def]]
    exact hpoly.congr_deriv (by norm_num)
  rw [fderiv_comp_inr_real_eq (contDiff_charPolyProd.differentiable (by simp)).differentiableAt hd]
  exact smul_id_real_isInvertible (by norm_num)

private noncomputable def lateralSlowEigAt (s₀ s ε : ℝ) : ℝ :=
  (contDiff_charPolyProd.contDiffAt (x := ((s₀, 0), 0))).implicitFunction
    (by simp) (charPolyProd_isInvertible s₀) (s, ε)

private lemma lateralSlowEigAt_apply_self (s₀ : ℝ) : lateralSlowEigAt s₀ s₀ 0 = 0 :=
  ContDiffAt.implicitFunction_apply_self _ _ _

private lemma contDiffAt_lateralSlowEigAt (s₀ : ℝ) :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ ↦ lateralSlowEigAt s₀ p.1 p.2) (s₀, 0) :=
  ContDiffAt.contDiffAt_implicitFunction _ _ _

private lemma eventually_lateralSlowEigAt_root (s₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), bufferCharPoly p.1 p.2 (lateralSlowEigAt s₀ p.1 p.2) = 0 := by
  have h := ContDiffAt.eventually_apply_implicitFunction
    (contDiff_charPolyProd.contDiffAt (x := ((s₀, 0), 0)))
    (by simp) (charPolyProd_isInvertible s₀)
  refine h.mono fun p hp ↦ ?_
  change bufferCharPoly p.1 p.2 (lateralSlowEigAt s₀ p.1 p.2) = bufferCharPoly s₀ 0 0 at hp
  rw [bufferCharPoly_def s₀ 0 0] at hp
  simpa using hp

private lemma lateralSlowEig_unique_small {s ε lam₁ lam₂ : ℝ}
    (h1 : |lam₁| ≤ 1 / (4 * (|s| + 1))) (h2 : |lam₂| ≤ 1 / (4 * (|s| + 1)))
    (hr1 : bufferCharPoly s ε lam₁ = 0) (hr2 : bufferCharPoly s ε lam₂ = 0) :
    lam₁ = lam₂ := by
  have hs_pos : (0 : ℝ) < 4 * (|s| + 1) := by positivity
  have hr_le : 1 / (4 * (|s| + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hs_pos (by norm_num)]; nlinarith [abs_nonneg s]
  have hl1 : |lam₁| ≤ 1 / 4 := h1.trans hr_le
  have hl2 : |lam₂| ≤ 1 / 4 := h2.trans hr_le
  have hq1 : lam₁ ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp hl1]
  have hq2 : lam₂ ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp hl2]
  have hq12 : |lam₁ * lam₂| ≤ 1 / 16 := by
    rw [abs_mul]; nlinarith [abs_nonneg lam₁, abs_nonneg lam₂]
  have hs_sum : |s * (lam₁ + lam₂)| ≤ 1 / 2 := by
    rw [abs_mul]
    have hsum : |lam₁ + lam₂| ≤ 2 / (4 * (|s| + 1)) := by
      have : (1 : ℝ) / (4 * (|s| + 1)) + 1 / (4 * (|s| + 1)) = 2 / (4 * (|s| + 1)) := by ring
      linarith [abs_add_le lam₁ lam₂]
    calc |s| * |lam₁ + lam₂|
        ≤ |s| * (2 / (4 * (|s| + 1))) := mul_le_mul_of_nonneg_left hsum (abs_nonneg s)
      _ ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ hs_pos (by norm_num)]; nlinarith [abs_nonneg s]
  have hfac_pos : 0 < 1 + lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2 - s * (lam₁ + lam₂) := by
    linarith [(abs_le.mp hq12).1, (abs_le.mp hs_sum).2, sq_nonneg lam₁, sq_nonneg lam₂]
  have hdiff :
      -(lam₁ - lam₂) * (1 + lam₁ ^ 2 + lam₁ * lam₂ + lam₂ ^ 2 - s * (lam₁ + lam₂)) = 0 := by
    rw [bufferCharPoly_def] at hr1 hr2; linear_combination hr1 - hr2
  rcases mul_eq_zero.mp hdiff with hzero | _ <;> linarith

private noncomputable def lateralSlowEigFn (s ε : ℝ) : ℝ :=
  Classical.epsilon fun lam : ℝ ↦
    |lam| ≤ 1 / (4 * (|s| + 1)) ∧ bufferCharPoly s ε lam = 0

private lemma eventuallyEq_lateralSlowEigFn (s₀ : ℝ) :
    (fun p : ℝ × ℝ ↦ lateralSlowEigFn p.1 p.2) =ᶠ[𝓝 (s₀, 0)]
      fun p : ℝ × ℝ ↦ lateralSlowEigAt s₀ p.1 p.2 := by
  have hbound : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0),
      |lateralSlowEigAt s₀ p.1 p.2| ≤ 1 / (4 * (|p.1| + 1)) := by
    have hcont_rhs : Continuous (fun p : ℝ × ℝ ↦ 1 / (4 * (|p.1| + 1))) :=
      continuous_const.div (continuous_const.mul (continuous_fst.abs.add continuous_const))
        fun p ↦ by positivity
    have hlt : |lateralSlowEigAt s₀ s₀ 0| < 1 / (4 * (|s₀| + 1)) := by
      rw [lateralSlowEigAt_apply_self, abs_zero]; positivity
    exact ((contDiffAt_lateralSlowEigAt s₀).continuousAt.abs.eventually_lt
      hcont_rhs.continuousAt hlt).mono fun _ h ↦ h.le
  filter_upwards [eventually_lateralSlowEigAt_root s₀, hbound] with p hroot hb
  obtain ⟨hb', hroot'⟩ := Classical.epsilon_spec
    (⟨lateralSlowEigAt s₀ p.1 p.2, hb, hroot⟩ :
      ∃ lam : ℝ, |lam| ≤ 1 / (4 * (|p.1| + 1)) ∧ bufferCharPoly p.1 p.2 lam = 0)
  exact lateralSlowEig_unique_small hb' hb hroot' hroot

private lemma contDiffAt_lateralSlowEigFn (s₀ : ℝ) :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ ↦ lateralSlowEigFn p.1 p.2) (s₀, 0) :=
  (contDiffAt_lateralSlowEigAt s₀).congr_of_eventuallyEq (eventuallyEq_lateralSlowEigFn s₀)

private lemma lateralSlowEigFn_zero_eps (s : ℝ) : lateralSlowEigFn s 0 = 0 :=
  (eventuallyEq_lateralSlowEigFn s).self_of_nhds.trans (lateralSlowEigAt_apply_self s)

private lemma eventually_lateralSlowEigFn_root (s₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), bufferCharPoly p.1 p.2 (lateralSlowEigFn p.1 p.2) = 0 := by
  filter_upwards [eventuallyEq_lateralSlowEigFn s₀, eventually_lateralSlowEigAt_root s₀] with
    p heq hr
  change lateralSlowEigFn p.1 p.2 = lateralSlowEigAt s₀ p.1 p.2 at heq; rwa [heq]

/-- Real-analytic slow real eigenvalue branch `λ_L(m, ε)` of the left-zone characteristic
polynomial `bufferCharPoly (-m) ε` near `λ_L(m, 0) = 0`. -/
@[expose] noncomputable def leftSlowEigFn (m ε : ℝ) : ℝ :=
  Classical.epsilon fun lam : ℝ ↦
    |lam| ≤ 1 / (4 * (|-m| + 1)) ∧ bufferCharPoly (-m) ε lam = 0

/-- Real-analytic slow real eigenvalue branch `λ_R(k, ε)` of the right-zone characteristic
polynomial `bufferCharPoly k ε` near `λ_R(k, 0) = 0`. -/
@[expose] noncomputable def rightSlowEigFn (k ε : ℝ) : ℝ :=
  Classical.epsilon fun lam : ℝ ↦
    |lam| ≤ 1 / (4 * (|k| + 1)) ∧ bufferCharPoly k ε lam = 0

private lemma contDiffAt_leftSlowEigFn (m₀ : ℝ) :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ ↦ leftSlowEigFn p.1 p.2) (m₀, 0) :=
  ContDiffAt.comp (m₀, 0) (g := fun p : ℝ × ℝ ↦ lateralSlowEigFn p.1 p.2)
    (contDiffAt_lateralSlowEigFn (-m₀)) (contDiffAt_fst.neg.prodMk contDiffAt_snd)

private lemma contDiffAt_rightSlowEigFn (k₀ : ℝ) :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ ↦ rightSlowEigFn p.1 p.2) (k₀, 0) :=
  contDiffAt_lateralSlowEigFn k₀

private lemma leftSlowEigFn_zero_eps (m : ℝ) : leftSlowEigFn m 0 = 0 :=
  lateralSlowEigFn_zero_eps (-m)

private lemma rightSlowEigFn_zero_eps (k : ℝ) : rightSlowEigFn k 0 = 0 :=
  lateralSlowEigFn_zero_eps k

private lemma eventually_leftSlowEigFn_root (m₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (m₀, 0), bufferCharPoly (-p.1) p.2 (leftSlowEigFn p.1 p.2) = 0 :=
  ((Continuous.continuousAt (x := (m₀, 0)) (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ (-p.1, p.2))).tendsto).eventually
    (eventually_lateralSlowEigFn_root (-m₀))

private lemma eventually_rightSlowEigFn_root (k₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (k₀, 0), bufferCharPoly p.1 p.2 (rightSlowEigFn p.1 p.2) = 0 :=
  eventually_lateralSlowEigFn_root k₀

private noncomputable def leftSlowQuot (m ε : ℝ) : ℝ :=
  -(leftSlowEigFn m ε) ^ 2 - m * leftSlowEigFn m ε - 1

private noncomputable def rightSlowQuot (k ε : ℝ) : ℝ :=
  -(rightSlowEigFn k ε) ^ 2 + k * rightSlowEigFn k ε - 1

private lemma leftSlowEigFn_mul_quot {m ε : ℝ}
    (hroot : bufferCharPoly (-m) ε (leftSlowEigFn m ε) = 0) :
    leftSlowEigFn m ε * leftSlowQuot m ε = ε := by
  rw [bufferCharPoly_def] at hroot; dsimp [leftSlowQuot]; linear_combination hroot

private lemma rightSlowEigFn_mul_quot {k ε : ℝ}
    (hroot : bufferCharPoly k ε (rightSlowEigFn k ε) = 0) :
    rightSlowEigFn k ε * rightSlowQuot k ε = ε := by
  rw [bufferCharPoly_def] at hroot; dsimp [rightSlowQuot]; linear_combination hroot

private lemma eventually_leftSlowQuot_ne_zero (m₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (m₀, 0), leftSlowQuot p.1 p.2 ≠ 0 := by
  have heig := (contDiffAt_leftSlowEigFn m₀).continuousAt
  have hc : ContinuousAt
      (fun p : ℝ × ℝ ↦ -(leftSlowEigFn p.1 p.2) ^ 2 - p.1 * leftSlowEigFn p.1 p.2 - 1)
      (m₀, 0) :=
    ((heig.pow 2).neg.sub (continuousAt_fst.mul heig)).sub continuousAt_const
  exact hc.tendsto.eventually_ne (by simp [leftSlowEigFn_zero_eps])

private noncomputable def unscaledConnMap (a m k τ ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := bufferThresholdLeft k ε
  let μ := bufferThresholdRight m ε
  let n := bufferCentralIntercept m k ε
  let pL : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![ρ, -m * a - (ρ - a) * (m + leftSlowEigFn m ε),
      a - (ρ - a) * (-(leftSlowEigFn m ε) ^ 2 - m * leftSlowEigFn m ε - 1)]
  let pR : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![μ, k * a + (μ - a) * (k - rightSlowEigFn k ε),
      a - (μ - a) * (-(rightSlowEigFn k ε) ^ 2 + k * rightSlowEigFn k ε - 1)]
  centralSol n a ε τ pL - pR

private lemma unscaledConnMap_eq (a m k τ ε : ℝ) :
    unscaledConnMap a m k τ ε =
      centralSol (bufferCentralIntercept m k ε) a ε τ
        (WithLp.toLp 2 ![bufferThresholdLeft k ε,
          -m * a - (bufferThresholdLeft k ε - a) * (m + leftSlowEigFn m ε),
          a - (bufferThresholdLeft k ε - a) * leftSlowQuot m ε]) -
      WithLp.toLp 2 ![bufferThresholdRight m ε,
        k * a + (bufferThresholdRight m ε - a) * (k - rightSlowEigFn k ε),
        a - (bufferThresholdRight m ε - a) * rightSlowQuot k ε] := rfl

private lemma unscaledConnMap_zero_eps (a m k τ : ℝ) :
    unscaledConnMap a m k τ 0 = 0 := by
  have hL0 : leftSlowEigFn m 0 = 0 := leftSlowEigFn_zero_eps m
  have hR0 : rightSlowEigFn k 0 = 0 := rightSlowEigFn_zero_eps k
  have hqL0 : leftSlowQuot m 0 = -1 := by simp [leftSlowQuot, hL0]
  have hqR0 : rightSlowQuot k 0 = -1 := by simp [rightSlowQuot, hR0]
  rw [unscaledConnMap_eq, bufferThresholdLeft_def, bufferThresholdRight_def,
    bufferCentralIntercept_def, hL0, hR0, hqL0, hqR0]
  apply euclideanThree_ext <;>
    (rw [centralSol_def, centralEigMat_def, centralExpJordan_def, centralEigInvMat_def,
       centralVirtualEq_def]
     simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, mat3Op_apply_zero,
       mat3Op_apply_one, mat3Op_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
       Fin.succ_zero_eq_one, neg_zero, zero_mul, Real.exp_zero]
     ring)

/-- Rescaled slow-manifold connection map `\eqref{eq:3eq}` on `(a, m, k, τ, ε)`, defined via
`dslope` at `ε = 0` so that it equals `(1 / ε) • (u_C(τ; 0, p_ε^a) - p_ε^r)` for `ε ≠ 0` and
extends real-analytically across `ε = 0`. -/
@[expose] noncomputable def rescaledConnMap (a m k τ ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  dslope (fun s ↦
    centralSol (bufferCentralIntercept m k s) a s τ
      (WithLp.toLp 2 ![bufferThresholdLeft k s,
        -m * a - (bufferThresholdLeft k s - a) * (m + leftSlowEigFn m s),
        a - (bufferThresholdLeft k s - a) *
          (-(leftSlowEigFn m s) ^ 2 - m * leftSlowEigFn m s - 1)]) -
    WithLp.toLp 2 ![bufferThresholdRight m s,
      k * a + (bufferThresholdRight m s - a) * (k - rightSlowEigFn k s),
      a - (bufferThresholdRight m s - a) *
        (-(rightSlowEigFn k s) ^ 2 + k * rightSlowEigFn k s - 1)]) 0 ε

private lemma rescaledConnMap_eq (a m k τ ε : ℝ) :
    rescaledConnMap a m k τ ε = dslope (fun s ↦ unscaledConnMap a m k τ s) 0 ε := rfl

/-- Away from `ε = 0`, `rescaledConnMap` equals `(1 / ε) • (u_C(τ; 0, p_ε^a) - p_ε^r)`
(`\eqref{eq:3eq}`) whenever `lamL = leftSlowEigFn m ε` and `lamR = rightSlowEigFn k ε` solve
their respective characteristic polynomials. -/
theorem rescaledConnMap_of_ne {a m k τ ε : ℝ} (hε : ε ≠ 0)
    (hrootL : bufferCharPoly (-m) ε (leftSlowEigFn m ε) = 0)
    (hrootR : bufferCharPoly k ε (rightSlowEigFn k ε) = 0) :
    rescaledConnMap a m k τ ε =
      (1 / ε) •
        (centralSol (bufferCentralIntercept m k ε) a ε τ
          (leftSwitchingPoint m (bufferThresholdLeft k ε) a (leftSlowEigFn m ε) ε) -
          rightSwitchingPoint k (bufferThresholdRight m ε) a (rightSlowEigFn k ε) ε) := by
  have hmulL := leftSlowEigFn_mul_quot hrootL
  have hmulR := rightSlowEigFn_mul_quot hrootR
  have hlamL_ne : leftSlowEigFn m ε ≠ 0 := left_ne_zero_of_mul (hmulL ▸ hε)
  have hlamR_ne : rightSlowEigFn k ε ≠ 0 := left_ne_zero_of_mul (hmulR ▸ hε)
  have hqL : leftSlowQuot m ε = ε / leftSlowEigFn m ε :=
    eq_div_of_mul_eq hlamL_ne (mul_comm (leftSlowEigFn m ε) (leftSlowQuot m ε) ▸ hmulL)
  have hqR : rightSlowQuot k ε = ε / rightSlowEigFn k ε :=
    eq_div_of_mul_eq hlamR_ne (mul_comm (rightSlowEigFn k ε) (rightSlowQuot k ε) ▸ hmulR)
  rw [rescaledConnMap_eq, dslope_of_ne _ hε, slope_def_module, unscaledConnMap_zero_eps, sub_zero,
    sub_zero, one_div]
  congr 1
  rw [unscaledConnMap_eq, hqL, hqR, ← leftSwitchingPoint_eq_toLp, ← rightSwitchingPoint_eq_toLp]

private noncomputable def centralMat0 (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op (Real.cos τ) (-Real.sin τ) (1 - Real.cos τ)
    (Real.sin τ) (Real.cos τ) (-Real.sin τ) 0 0 1

private noncomputable def centralMatRem (ε τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let d := 1 + ε ^ 2
  let g := dslope (fun u : ℝ ↦ Real.exp (-u)) 0 (ε * τ)
  let c := Real.cos τ
  let s := Real.sin τ
  mat3Op
    ((-s + ε - ε * c + ε ^ 2 * τ * g) / d)
    ((1 - c + ε * s + ε * τ * g) / d)
    ((s + τ * g - ε + ε * c) / d)
    0 0 0
    ((-s + ε - ε * c + ε ^ 2 * τ * g) / d)
    ((1 - c + ε * s + ε * τ * g) / d)
    ((s + τ * g - ε + ε * c) / d)

private lemma centralSol_sub_virtualEq_decomp (n a ε τ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    centralSol n a ε τ p - centralVirtualEq n a ε =
      (centralMat0 τ + ε • centralMatRem ε τ) (p - centralVirtualEq n a ε) := by
  have hd : 1 + ε ^ 2 ≠ 0 := by positivity
  have hg : Real.exp (-ε * τ) = 1 + ε * τ * dslope (fun u : ℝ ↦ Real.exp (-u)) 0 (ε * τ) := by
    have h := sub_smul_dslope (fun u : ℝ ↦ Real.exp (-u)) 0 (ε * τ)
    simp only [sub_zero, neg_zero, Real.exp_zero, smul_eq_mul] at h
    rw [show Real.exp (-(ε * τ)) = Real.exp (-ε * τ) by ring_nf] at h; linarith
  apply euclideanThree_ext <;>
    (rw [centralSol_def, centralEigMat_def, centralExpJordan_def, centralEigInvMat_def]
     simp only [PiLp.sub_apply, PiLp.add_apply, add_apply, smul_apply, PiLp.smul_apply,
       smul_eq_mul, centralMat0, centralMatRem, mat3Op_apply_zero, mat3Op_apply_one,
       mat3Op_apply_two, add_sub_cancel_right]
     rw [hg]
     field_simp [hd]; ring)

private noncomputable def baseDeltaVec (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-a, 0, -a]

private noncomputable def remDeltaLeftVec (a m k ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := bufferThresholdLeft k ε
  let qL := leftSlowQuot m ε
  WithLp.toLp 2 ![-k - ε, ε * (k + ε) - (ρ - a) / qL + a,
    (k + ε) * qL - a * (leftSlowEigFn m ε + m) / qL]

private noncomputable def remDeltaRightVec (a m k ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let μ := bufferThresholdRight m ε
  let qR := rightSlowQuot k ε
  WithLp.toLp 2 ![m - ε, -ε * (m - ε) - (μ - a) / qR + a,
    -(m - ε) * qR - a * (rightSlowEigFn k ε - k) / qR]

private noncomputable def explicitRescaledConn (a m k τ ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  centralMatRem ε τ (baseDeltaVec a) + centralMat0 τ (remDeltaLeftVec a m k ε) +
    ε • centralMatRem ε τ (remDeltaLeftVec a m k ε) - remDeltaRightVec a m k ε

private noncomputable def leftQuotVec (a m k ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := bufferThresholdLeft k ε
  WithLp.toLp 2 ![ρ, -m * a - (ρ - a) * (m + leftSlowEigFn m ε), a - (ρ - a) * leftSlowQuot m ε]

private lemma leftQuotVec_sub_virtualEq {a m k ε : ℝ}
    (hrootL : bufferCharPoly (-m) ε (leftSlowEigFn m ε) = 0) (hqL : leftSlowQuot m ε ≠ 0) :
    leftQuotVec a m k ε - centralVirtualEq (bufferCentralIntercept m k ε) a ε =
      baseDeltaVec a + ε • remDeltaLeftVec a m k ε := by
  have hmulL := leftSlowEigFn_mul_quot hrootL
  apply euclideanThree_ext
  · rw [centralVirtualEq_def]; dsimp [leftQuotVec, baseDeltaVec, remDeltaLeftVec]
    rw [bufferThresholdLeft_def]; ring
  · rw [centralVirtualEq_def]; dsimp [leftQuotVec, baseDeltaVec, remDeltaLeftVec]
    rw [bufferThresholdLeft_def, bufferCentralIntercept_def]
    field_simp [hqL]; linear_combination (a - (-k * ε - ε ^ 2)) * hmulL
  · rw [centralVirtualEq_def]; dsimp [leftQuotVec, baseDeltaVec, remDeltaLeftVec]
    rw [bufferThresholdLeft_def]; field_simp [hqL]
    have hqdef : leftSlowQuot m ε = -(leftSlowEigFn m ε) ^ 2 - m * leftSlowEigFn m ε - 1 := rfl
    linear_combination (a * leftSlowQuot m ε) * hqdef - a * (leftSlowEigFn m ε + m) * hmulL

private lemma unscaledConnMap_eq_smul_explicit {a m k τ ε : ℝ}
    (hrootL : bufferCharPoly (-m) ε (leftSlowEigFn m ε) = 0)
    (hrootR : bufferCharPoly k ε (rightSlowEigFn k ε) = 0)
    (hqL : leftSlowQuot m ε ≠ 0) (hqR : rightSlowQuot k ε ≠ 0) :
    unscaledConnMap a m k τ ε = ε • explicitRescaledConn a m k τ ε := by
  have hmulR := rightSlowEigFn_mul_quot hrootR
  set μ := bufferThresholdRight m ε
  set n := bufferCentralIntercept m k ε
  set pR : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![μ, k * a + (μ - a) * (k - rightSlowEigFn k ε),
      a - (μ - a) * rightSlowQuot k ε]
  have hpL := leftQuotVec_sub_virtualEq (a := a) (m := m) (k := k) hrootL hqL
  have hpR : pR - centralVirtualEq n a ε = baseDeltaVec a + ε • remDeltaRightVec a m k ε := by
    apply euclideanThree_ext
    · rw [centralVirtualEq_def]; dsimp [pR, baseDeltaVec, remDeltaRightVec, μ]
      rw [bufferThresholdRight_def]; ring
    · rw [centralVirtualEq_def]; dsimp [pR, baseDeltaVec, remDeltaRightVec, μ, n]
      rw [bufferThresholdRight_def, bufferCentralIntercept_def]
      field_simp [hqR]; linear_combination (a - (m * ε - ε ^ 2)) * hmulR
    · rw [centralVirtualEq_def]; dsimp [pR, baseDeltaVec, remDeltaRightVec, μ]
      rw [bufferThresholdRight_def]; field_simp [hqR]
      have hqdef : rightSlowQuot k ε = -(rightSlowEigFn k ε) ^ 2 + k * rightSlowEigFn k ε - 1 := rfl
      linear_combination (a * rightSlowQuot k ε) * hqdef - a * (rightSlowEigFn k ε - k) * hmulR
  have hM0_base : centralMat0 τ (baseDeltaVec a) = baseDeltaVec a := by
    apply euclideanThree_ext <;>
      (simp only [centralMat0, baseDeltaVec, mat3Op_apply_zero, mat3Op_apply_one, mat3Op_apply_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]; ring)
  calc unscaledConnMap a m k τ ε
      = (centralSol n a ε τ (leftQuotVec a m k ε) - centralVirtualEq n a ε) -
          (pR - centralVirtualEq n a ε) := by
          rw [unscaledConnMap_eq]; dsimp only [leftQuotVec, pR, μ, n]; abel
    _ = (centralMat0 τ + ε • centralMatRem ε τ) (baseDeltaVec a + ε • remDeltaLeftVec a m k ε) -
          (baseDeltaVec a + ε • remDeltaRightVec a m k ε) := by
          rw [centralSol_sub_virtualEq_decomp, hpL, hpR]
    _ = ε • explicitRescaledConn a m k τ ε := by
          simp only [add_apply, smul_apply, map_add, map_smul, hM0_base, explicitRescaledConn]
          module

private lemma contDiffAt_explicitRescaledConn (a m₀ k₀ τ₀ : ℝ) :
    ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) q.1)
      (0, WithLp.toLp 2 ![m₀, k₀, τ₀]) := by
  let u₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![m₀, k₀, τ₀]
  have hfst : ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q.1) (0, u₂) :=
    contDiffAt_fst
  have hqi : ∀ i : Fin 3, ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q.2 i) (0, u₂) :=
    fun i ↦ (contDiff_euclideanThree_apply i).contDiffAt.comp (0, u₂) contDiffAt_snd
  have hq0 := hqi 0; have hq1 := hqi 1; have hq2 := hqi 2
  have heigL : ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ leftSlowEigFn (q.2 0) q.1)
      (0, u₂) :=
    ContDiffAt.comp (0, u₂) (g := fun p : ℝ × ℝ ↦ leftSlowEigFn p.1 p.2)
      (contDiffAt_leftSlowEigFn m₀) (hq0.prodMk hfst)
  have heigR : ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rightSlowEigFn (q.2 1) q.1)
      (0, u₂) :=
    ContDiffAt.comp (0, u₂) (g := fun p : ℝ × ℝ ↦ rightSlowEigFn p.1 p.2)
      (contDiffAt_rightSlowEigFn k₀) (hq1.prodMk hfst)
  have hqL : ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ leftSlowQuot (q.2 0) q.1)
      (0, u₂) := ((heigL.pow 2).neg.sub (hq0.mul heigL)).sub contDiffAt_const
  have hqR : ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rightSlowQuot (q.2 1) q.1)
      (0, u₂) := ((heigR.pow 2).neg.add (hq1.mul heigR)).sub contDiffAt_const
  have hdsl : ContDiff ℝ ω (dslope (fun u : ℝ ↦ Real.exp (-u)) 0) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ (AnalyticAt.dslope (by fun_prop) 0).contDiffAt
  have hdsl_q : ContDiffAt ℝ ω
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ dslope (fun u : ℝ ↦ Real.exp (-u)) 0 (q.1 * q.2 2))
      (0, u₂) := (hdsl.contDiffAt (x := (0 : ℝ) * u₂ 2)).comp (0, u₂) (hfst.mul hq2)
  have hd_ne : (1 : ℝ) + (0 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hqL_ne : leftSlowQuot (u₂ 0) 0 ≠ 0 := by simp [u₂, leftSlowQuot, leftSlowEigFn_zero_eps]
  have hqR_ne : rightSlowQuot (u₂ 1) 0 ≠ 0 := by simp [u₂, rightSlowQuot, rightSlowEigFn_zero_eps]
  have hsin : ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.sin (q.2 2)) (0, u₂) :=
    Real.analyticAt_sin.contDiffAt.comp (0, u₂) hq2
  have hcos : ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.cos (q.2 2)) (0, u₂) :=
    Real.analyticAt_cos.contDiffAt.comp (0, u₂) hq2
  have heq_vec : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) q.1) =
      fun q ↦ WithLp.toLp 2
        ![(explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) q.1) 0,
          (explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) q.1) 1,
          (explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) q.1) 2] :=
    funext fun _ ↦ euclideanThree_ext rfl rfl rfl
  rw [heq_vec]
  refine contDiffAt_toLp_three (E := ℝ × EuclideanSpace ℝ (Fin 3)) ?_ ?_ ?_ <;>
    (simp only [explicitRescaledConn, centralMatRem, centralMat0, remDeltaLeftVec, remDeltaRightVec,
       baseDeltaVec, bufferThresholdLeft_def, bufferThresholdRight_def, mat3Op_apply_zero,
       mat3Op_apply_one, mat3Op_apply_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
       smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
       Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
     fun_prop (disch := assumption))


private lemma eventuallyEq_rescaledConnMap (a m₀ k₀ τ₀ : ℝ) :
    (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      rescaledConnMap a (q.2 0) (q.2 1) (q.2 2) q.1) =ᶠ[𝓝 (0, WithLp.toLp 2 ![m₀, k₀, τ₀])]
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) q.1 := by
  let u₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![m₀, k₀, τ₀]
  have hmapL : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (q.2 0, q.1))
      (𝓝 (0, u₂)) (𝓝 (m₀, 0)) := by
    simpa only [show u₂ 0 = m₀ from rfl] using
      (Continuous.continuousAt (x := (0, u₂)) (by fun_prop :
        Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (q.2 0, q.1))).tendsto
  have hmapR : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (q.2 1, q.1))
      (𝓝 (0, u₂)) (𝓝 (k₀, 0)) := by
    simpa only [show u₂ 1 = k₀ from rfl] using
      (Continuous.continuousAt (x := (0, u₂)) (by fun_prop :
        Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (q.2 1, q.1))).tendsto
  have hrL := hmapL.eventually (eventually_leftSlowEigFn_root m₀)
  have hrR := hmapR.eventually (eventually_rightSlowEigFn_root k₀)
  have hqL_ne := hmapL.eventually (eventually_leftSlowQuot_ne_zero m₀)
  have hqR_ne : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (0, u₂),
      rightSlowQuot (q.2 1) q.1 ≠ 0 := by
    have heig := (contDiffAt_rightSlowEigFn k₀).continuousAt
    have hcR : ContinuousAt (fun p : ℝ × ℝ ↦ -(rightSlowEigFn p.1 p.2) ^ 2 +
        p.1 * rightSlowEigFn p.1 p.2 - 1) (k₀, 0) :=
      ((heig.pow 2).neg.add (continuousAt_fst.mul heig)).sub continuousAt_const
    exact (hcR.tendsto.comp hmapR).eventually_ne (by simp [rightSlowEigFn_zero_eps])
  obtain ⟨U, hU_mem, hU_open, hU_prop⟩ :=
    eventually_nhds_iff.mp (hrL.and (hrR.and (hqL_ne.and hqR_ne)))
  refine Filter.eventually_of_mem (hU_open.mem_nhds hU_prop) fun q hqU ↦ ?_
  rcases eq_or_ne q.1 0 with hq0 | hq0
  · have hqU0 : (0, q.2) ∈ U := by rwa [show (0, q.2) = q from Prod.ext hq0.symm rfl]
    have hc_s : ContinuousAt (fun s : ℝ ↦ (s, q.2)) 0 := continuousAt_id.prodMk continuousAt_const
    have hev_s : (fun s ↦ unscaledConnMap a (q.2 0) (q.2 1) (q.2 2) s) =ᶠ[𝓝 0]
        fun s ↦ s • explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) s :=
      (hc_s.eventually_mem (hU_open.mem_nhds hqU0)).mono fun s hs ↦
        let ⟨h1, h2, h3, h4⟩ := hU_mem (s, q.2) hs
        unscaledConnMap_eq_smul_explicit h1 h2 h3 h4
    have hcont_s : ContinuousAt (fun s ↦ explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) s) 0 := by
      have hcd := (contDiffAt_explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2)).continuousAt
      have heq_u : WithLp.toLp 2 ![q.2 0, q.2 1, q.2 2] = q.2 := euclideanThree_ext rfl rfl rfl
      rw [heq_u] at hcd
      exact ContinuousAt.comp
        (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          explicitRescaledConn a (p.2 0) (p.2 1) (p.2 2) p.1)
        (f := fun s : ℝ ↦ (s, q.2)) hcd (continuousAt_id.prodMk continuousAt_const)
    have hderiv : HasDerivAt (fun s ↦ s • explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) s)
        (explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine (hcont_s.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) ↦ ?_)
      dsimp only
      rw [slope_def_module, zero_smul, sub_zero, sub_zero, smul_smul, inv_mul_cancel₀ hs, one_smul]
    change rescaledConnMap a (q.2 0) (q.2 1) (q.2 2) q.1 =
      explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) q.1
    rw [hq0, rescaledConnMap_eq, dslope_same, (hderiv.congr_of_eventuallyEq hev_s).deriv]
  · obtain ⟨h1, h2, h3, h4⟩ := hU_mem q hqU
    change rescaledConnMap a (q.2 0) (q.2 1) (q.2 2) q.1 =
      explicitRescaledConn a (q.2 0) (q.2 1) (q.2 2) q.1
    rw [rescaledConnMap_eq, dslope_of_ne _ hq0, slope_def_module, unscaledConnMap_zero_eps,
      sub_zero, sub_zero, unscaledConnMap_eq_smul_explicit h1 h2 h3 h4, inv_smul_smul₀ hq0]


/-- Limit evaluation of `rescaledConnMap` at `ε = 0`:
`(a * τ + a * m * (1 - cos τ) - (m + k), -a * m * sin τ, a * τ + (a - 1) * (m + k))`. -/
theorem rescaledConnMap_zero_eps (a m k τ : ℝ) :
    rescaledConnMap a m k τ 0 =
      WithLp.toLp 2 ![a * τ + a * m * (1 - Real.cos τ) - (m + k),
        -a * m * Real.sin τ, a * τ + (a - 1) * (m + k)] := by
  have heq := (eventuallyEq_rescaledConnMap a m k τ).self_of_nhds
  change rescaledConnMap a m k τ 0 = explicitRescaledConn a m k τ 0 at heq
  rw [heq]
  have hdsl0 : dslope (fun u : ℝ ↦ Real.exp (-u)) 0 0 = -1 := by
    rw [dslope_same]; simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).deriv
  have hL0 : leftSlowEigFn m 0 = 0 := leftSlowEigFn_zero_eps m
  have hR0 : rightSlowEigFn k 0 = 0 := rightSlowEigFn_zero_eps k
  have hqL0 : leftSlowQuot m 0 = -1 := by simp [leftSlowQuot, hL0]
  have hqR0 : rightSlowQuot k 0 = -1 := by simp [rightSlowQuot, hR0]
  apply euclideanThree_ext <;>
    (simp only [explicitRescaledConn, centralMatRem, centralMat0, remDeltaLeftVec, remDeltaRightVec,
       baseDeltaVec, bufferThresholdLeft_def, bufferThresholdRight_def, mat3Op_apply_zero,
       mat3Op_apply_one, mat3Op_apply_two, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
       smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
       Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
       zero_mul, mul_zero, hdsl0, hL0, hR0, hqL0, hqR0]
     ring)

/-- At the base point `(a, m₀, k₀, π, 0)` with `m₀ = k₀ = a * π / (2 * (1 - a))` and `a ≠ 1`,
`rescaledConnMap` vanishes (`PDTV.tex`, line 702). -/
theorem rescaledConnMap_base_eq_zero {a : ℝ} (ha1 : a ≠ 1) :
    let m₀ := a * Real.pi / (2 * (1 - a))
    rescaledConnMap a m₀ m₀ Real.pi 0 = 0 := by
  intro m₀
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  rw [rescaledConnMap_zero_eps]
  apply euclideanThree_ext
  · dsimp [m₀]; rw [Real.cos_pi]; field_simp [h1a]; ring
  · dsimp [m₀]; rw [Real.sin_pi]; ring
  · dsimp [m₀]; field_simp [h1a]; ring

/-- Real-analyticity (`ContDiffAt ℝ ω`) of `rescaledConnMap` around `(0, (m₀, k₀, τ₀))`. -/
theorem contDiffAt_rescaledConnMap (a m₀ k₀ τ₀ : ℝ) :
    ContDiffAt ℝ ω (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      rescaledConnMap a (q.2 0) (q.2 1) (q.2 2) q.1)
      (0, WithLp.toLp 2 ![m₀, k₀, τ₀]) :=
  (contDiffAt_explicitRescaledConn a m₀ k₀ τ₀).congr_of_eventuallyEq
    (eventuallyEq_rescaledConnMap a m₀ k₀ τ₀)

/-- Jacobian matrix `D_{m,k,τ} rescaledConnMap(a, m₀, k₀, π, 0)` (`PDTV.tex`, lines 706–710,
corrected for the sign slips in entries `(1, 2)` and `(2, 3)`). -/
@[expose] noncomputable def rescaledConnJacobianMat (a : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op (2 * a - 1) (-1) a 0 0 (a ^ 2 * Real.pi / (2 * (1 - a))) (a - 1) (a - 1) a

/-- Exact determinant `a ^ 3 * π` of `rescaledConnJacobianMat a`, which is nonzero for
`a ∉ {0, 1}`. -/
@[expose] noncomputable def rescaledConnJacobianDet (a : ℝ) : ℝ := a ^ 3 * Real.pi

/-- For `a ≠ 0`, `rescaledConnJacobianDet a ≠ 0`. -/
theorem rescaledConnJacobianDet_ne_zero {a : ℝ} (ha0 : a ≠ 0) :
    rescaledConnJacobianDet a ≠ 0 :=
  mul_ne_zero (pow_ne_zero 3 ha0) Real.pi_ne_zero

/-- Printed Jacobian matrix `D_{m,k,τ}(s)` in `PDTV.tex` (lines 706–710), containing sign
slips in entries `(1, 2)` and `(2, 3)`. -/
@[expose] noncomputable def rescaledConnJacobianMatPrinted (a : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op (2 * a - 1) 1 a 0 0 (a * (a * Real.pi / (2 * (a - 1)))) (a - 1) (a - 1) a

/-- Determinant `-a^2 * π * (a - 1)` printed in `PDTV.tex` (line 712) for
`rescaledConnJacobianMatPrinted a`. -/
@[expose] noncomputable def rescaledConnJacobianDetPrinted (a : ℝ) : ℝ :=
  -a ^ 2 * Real.pi * (a - 1)

/-- **Disproof of the printed Lemma 6 Jacobian (`PDTV.tex`, lines 705–712)**: for every
`a ∉ {0, 1}`, `rescaledConnJacobianMat a` differs from `rescaledConnJacobianMatPrinted a` in
entries `(1, 2)` and `(2, 3)`, and at the standing-assumption parameter `a = 1 / 3 ∈ (0, 1)` the
true determinant `a^3 * π` differs from `-a^2 * π * (a - 1)`. -/
theorem rescaledConnJacobianMat_printed_erratum {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (rescaledConnJacobianMat a (PiLp.single 2 (1 : Fin 3) (1 : ℝ))) 0 ≠
      (rescaledConnJacobianMatPrinted a (PiLp.single 2 (1 : Fin 3) (1 : ℝ))) 0 ∧
    (rescaledConnJacobianMat a (PiLp.single 2 (2 : Fin 3) (1 : ℝ))) 1 ≠
      (rescaledConnJacobianMatPrinted a (PiLp.single 2 (2 : Fin 3) (1 : ℝ))) 1 ∧
    rescaledConnJacobianDet (1 / 3) ≠ rescaledConnJacobianDetPrinted (1 / 3) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  refine ⟨?_, ?_, ?_⟩
  · simp [rescaledConnJacobianMat, rescaledConnJacobianMatPrinted]
    norm_num
  · simp only [rescaledConnJacobianMat, rescaledConnJacobianMatPrinted,
      mat3Op_apply_one, PiLp.single_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
    intro heq
    have hsum : a ^ 2 * Real.pi / (2 * (1 - a)) + a * (a * Real.pi / (2 * (a - 1))) = 0 := by
      field_simp [h1a, ha1']; ring
    rw [← heq] at hsum
    have hzero : 2 * (a ^ 2 * Real.pi / (2 * (1 - a))) = 0 := by linarith
    have hdiv : a ^ 2 * Real.pi / (2 * (1 - a)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) Real.pi_ne_zero)
        (mul_ne_zero two_ne_zero h1a)
    exact absurd hzero (mul_ne_zero two_ne_zero hdiv)
  · simp only [rescaledConnJacobianDet, rescaledConnJacobianDetPrinted]
    intro heq
    have hpi : Real.pi = 0 := by linarith
    exact Real.pi_ne_zero hpi

private noncomputable def rescaledConnJacobianInvMat (a : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mat3Op
    (1 / (2 * a)) (1 / (a * Real.pi)) (1 / (2 * a * (a - 1)))
    (-1 / (2 * a)) (1 / (a * Real.pi)) ((2 * a - 1) / (2 * a * (a - 1)))
    0 (2 * (1 - a) / (a ^ 2 * Real.pi)) 0

private lemma isInvertible_rescaledConnJacobianMat {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (rescaledConnJacobianMat a).IsInvertible := by
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    (rescaledConnJacobianMat a) (rescaledConnJacobianInvMat a) ?_ ?_, rfl⟩ <;>
    (intro u; apply euclideanThree_ext <;>
      (simp only [rescaledConnJacobianMat, rescaledConnJacobianInvMat,
         mat3Op_apply_zero, mat3Op_apply_one, mat3Op_apply_two]
       field_simp [ha0, ha1', h1a, hpi]; ring))

private lemma fderiv_rescaledConnMap_inr {a : ℝ} (ha1 : a ≠ 1) :
    let m₀ := a * Real.pi / (2 * (1 - a))
    let u₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![m₀, m₀, Real.pi]
    fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      rescaledConnMap a (q.2 0) (q.2 1) (q.2 2) q.1) (0, u₂) ∘L
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)) =
      rescaledConnJacobianMat a := by
  intro m₀ u₂
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun v ↦ rescaledConnMap a (v 0) (v 1) (v 2) 0
  let g₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun v ↦ WithLp.toLp 2 ![a * v 2 + a * v 0 * (1 - Real.cos (v 2)) - (v 0 + v 1),
      -a * v 0 * Real.sin (v 2), a * v 2 + (a - 1) * (v 0 + v 1)]
  have hgg₀ : g = g₀ := funext fun v ↦ rescaledConnMap_zero_eps a (v 0) (v 1) (v 2)
  have hdiff_F : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        rescaledConnMap a (q.2 0) (q.2 1) (q.2 2) q.1) (0, u₂) :=
    (contDiffAt_rescaledConnMap a m₀ m₀ Real.pi).differentiableAt (by simp)
  have hdiff_g₀ : DifferentiableAt ℝ g₀ u₂ := by
    have hv : ∀ i : Fin 3, ContDiffAt ℝ ω (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) u₂ :=
      fun i ↦ (contDiff_euclideanThree_apply i).contDiffAt
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
    have hcosv := Real.analyticAt_cos.contDiffAt.comp u₂ h2
    have hsinv := Real.analyticAt_sin.contDiffAt.comp u₂ h2
    exact (contDiffAt_toLp_three (E := EuclideanSpace ℝ (Fin 3))
      (by fun_prop) (by fun_prop) (by fun_prop)).differentiableAt (by simp)
  have hcol_g : ∀ {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 : ℝ} {j : Fin 3},
      HasDerivAt f0 d0 0 → HasDerivAt f1 d1 0 → HasDerivAt f2 d2 0 →
      (∀ s, WithLp.toLp 2 ![f0 s, f1 s, f2 s] = g₀ (u₂ + s • PiLp.single 2 j (1 : ℝ))) →
      d0 = (rescaledConnJacobianMat a (PiLp.single 2 j (1 : ℝ))) 0 →
      d1 = (rescaledConnJacobianMat a (PiLp.single 2 j (1 : ℝ))) 1 →
      d2 = (rescaledConnJacobianMat a (PiLp.single 2 j (1 : ℝ))) 2 →
      fderiv ℝ g₀ u₂ (PiLp.single 2 j (1 : ℝ)) =
        rescaledConnJacobianMat a (PiLp.single 2 j (1 : ℝ)) := by
    intro f0 f1 f2 d0 d1 d2 j h0 h1 h2 hev e0 e1 e2
    have hv := (hasDerivAt_toLp_three h0 h1 h2).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hev s).symm) |>.congr_deriv (euclideanThree_ext e0 e1 e2)
    have hline : HasDerivAt (fun s : ℝ ↦ u₂ + s • PiLp.single 2 j (1 : ℝ))
        (PiLp.single 2 j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (PiLp.single 2 j (1 : ℝ))).const_add u₂
    have hf0 : HasFDerivAt g₀ (fderiv ℝ g₀ u₂) (u₂ + (0 : ℝ) • PiLp.single 2 j (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using hdiff_g₀.hasFDerivAt
    have hcomp_d : HasDerivAt (fun s : ℝ ↦ g₀ (u₂ + s • PiLp.single 2 j (1 : ℝ)))
        (fderiv ℝ g₀ u₂ (PiLp.single 2 j (1 : ℝ))) 0 := by
      simpa only [Function.comp_def] using
        (hf0.comp_hasDerivAt 0 hline).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hcomp_d.unique hv
  have hcol_m : fderiv ℝ g₀ u₂ (PiLp.single 2 (0 : Fin 3) (1 : ℝ)) =
      rescaledConnJacobianMat a (PiLp.single 2 (0 : Fin 3) (1 : ℝ)) := by
    have hd0 : HasDerivAt
        (fun s : ℝ ↦ a * Real.pi + a * (m₀ + s) * (1 - Real.cos Real.pi) - (m₀ + s + m₀))
        (2 * a - 1) 0 :=
      ((((hasDerivAt_const 0 (a * Real.pi)).add
        ((((hasDerivAt_const 0 m₀).add (hasDerivAt_id 0)).const_mul a).mul_const
          (1 - Real.cos Real.pi))).sub
        (((hasDerivAt_const 0 m₀).add (hasDerivAt_id 0)).add (hasDerivAt_const 0 m₀))).congr_deriv
        (by rw [Real.cos_pi]; ring))
    have hd1 : HasDerivAt (fun s : ℝ ↦ -a * (m₀ + s) * Real.sin Real.pi) 0 0 := by
      simp [Real.sin_pi, hasDerivAt_const]
    have hd2 : HasDerivAt (fun s : ℝ ↦ a * Real.pi + (a - 1) * (m₀ + s + m₀)) (a - 1) 0 :=
      ((hasDerivAt_const 0 (a * Real.pi)).add
        ((((hasDerivAt_const 0 m₀).add (hasDerivAt_id 0)).add
          (hasDerivAt_const 0 m₀)).const_mul (a - 1))).congr_deriv (by ring)
    refine hcol_g hd0 hd1 hd2 (fun _ ↦ by apply euclideanThree_ext <;> simp [g₀, u₂]) ?_ ?_ ?_ <;>
      simp [rescaledConnJacobianMat]
  have hcol_k : fderiv ℝ g₀ u₂ (PiLp.single 2 (1 : Fin 3) (1 : ℝ)) =
      rescaledConnJacobianMat a (PiLp.single 2 (1 : Fin 3) (1 : ℝ)) := by
    have hd0 : HasDerivAt
        (fun s : ℝ ↦ a * Real.pi + a * m₀ * (1 - Real.cos Real.pi) - (m₀ + (m₀ + s)))
        (-1) 0 :=
      ((hasDerivAt_const 0 (a * Real.pi + a * m₀ * (1 - Real.cos Real.pi))).sub
        ((hasDerivAt_const 0 m₀).add ((hasDerivAt_const 0 m₀).add (hasDerivAt_id 0)))).congr_deriv
        (by ring)
    have hd1 : HasDerivAt (fun _ : ℝ ↦ -a * m₀ * Real.sin Real.pi) 0 0 := by
      simp [Real.sin_pi, hasDerivAt_const]
    have hd2 : HasDerivAt (fun s : ℝ ↦ a * Real.pi + (a - 1) * (m₀ + (m₀ + s))) (a - 1) 0 :=
      ((hasDerivAt_const 0 (a * Real.pi)).add
        (((hasDerivAt_const 0 m₀).add ((hasDerivAt_const 0 m₀).add (hasDerivAt_id 0))).const_mul
          (a - 1))).congr_deriv (by ring)
    refine hcol_g hd0 hd1 hd2 (fun _ ↦ by apply euclideanThree_ext <;> simp [g₀, u₂]) ?_ ?_ ?_ <;>
      simp [rescaledConnJacobianMat]
  have hcol_τ : fderiv ℝ g₀ u₂ (PiLp.single 2 (2 : Fin 3) (1 : ℝ)) =
      rescaledConnJacobianMat a (PiLp.single 2 (2 : Fin 3) (1 : ℝ)) := by
    have hcos0 : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi + s)) 0 0 := by
      simpa [Real.sin_pi] using ((hasDerivAt_id (0 : ℝ)).const_add Real.pi).cos
    have hsin0 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi + s)) (-1) 0 := by
      simpa [Real.cos_pi] using ((hasDerivAt_id (0 : ℝ)).const_add Real.pi).sin
    have hd0 : HasDerivAt
        (fun s : ℝ ↦ a * (Real.pi + s) + a * m₀ * (1 - Real.cos (Real.pi + s)) - (m₀ + m₀))
        a 0 :=
      (((((hasDerivAt_id 0).const_add Real.pi).const_mul a).add
        (((hasDerivAt_const 0 (1 : ℝ)).sub hcos0).const_mul (a * m₀))).sub_const
          (m₀ + m₀)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s : ℝ ↦ -a * m₀ * Real.sin (Real.pi + s))
        (a ^ 2 * Real.pi / (2 * (1 - a))) 0 := by
      refine (hsin0.const_mul (-a * m₀)).congr_deriv ?_
      rw [show m₀ = a * Real.pi / (2 * (1 - a)) from rfl]; field_simp [h1a]
    have hd2 : HasDerivAt (fun s : ℝ ↦ a * (Real.pi + s) + (a - 1) * (m₀ + m₀)) a 0 :=
      ((((hasDerivAt_id 0).const_add Real.pi).const_mul a).add_const _).congr_deriv (by ring)
    refine hcol_g hd0 hd1 hd2 (fun _ ↦ by apply euclideanThree_ext <;> simp [g₀, u₂]) ?_ ?_ ?_ <;>
      simp [rescaledConnJacobianMat]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = WithLp.toLp 2 ![v 0, v 1, v 2] := euclideanThree_ext rfl rfl rfl
  have hcomp : fderiv ℝ g u₂ v =
      (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        rescaledConnMap a (q.2 0) (q.2 1) (q.2 2) q.1) (0, u₂) ∘L
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) v :=
    DFunLike.congr_fun
      (hdiff_F.hasFDerivAt.comp u₂ (hasFDerivAt_prodMk_right (0 : ℝ) u₂)).fderiv v
  rw [← hcomp, hgg₀, hv, toLp_three_eq_smul_add, map_add, map_add, map_smul, map_smul, map_smul,
    map_add, map_add, map_smul, map_smul, map_smul, hcol_m, hcol_k, hcol_τ]

/-- Any real root `lam` of `bufferCharPoly s ε` agreeing with a complex-conjugate factorization
`-(r - lam₀) * ((r - α) ^ 2 + β ^ 2)` (`β ≠ 0`) must equal `lam₀`. -/
theorem bufferCharPoly_eq_real_root_of_vieta {s ε lam₀ α β lam : ℝ} (hβ : β ≠ 0)
    (hfac : ∀ r : ℝ, bufferCharPoly s ε r = -(r - lam₀) * ((r - α) ^ 2 + β ^ 2))
    (hroot : bufferCharPoly s ε lam = 0) : lam = lam₀ := by
  rw [hfac lam, neg_mul, neg_eq_zero, mul_eq_zero] at hroot
  rcases hroot with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hpos : 0 < (lam - α) ^ 2 + β ^ 2 := by positivity
    linarith

private lemma not_complex_factor_of_two_roots {s ε r₁ r₂ : ℝ} (hne : r₁ ≠ r₂)
    (hr₁ : bufferCharPoly s ε r₁ = 0) (hr₂ : bufferCharPoly s ε r₂ = 0) :
    ¬ ∃ lam₀ α β : ℝ, β ≠ 0 ∧
      ∀ lam : ℝ, bufferCharPoly s ε lam = -(lam - lam₀) * ((lam - α) ^ 2 + β ^ 2) := by
  rintro ⟨lam₀, α, β, hβ, hfac⟩
  exact hne ((bufferCharPoly_eq_real_root_of_vieta hβ hfac hr₁).trans
    (bufferCharPoly_eq_real_root_of_vieta hβ hfac hr₂).symm)

private lemma three_distinct_roots_of_signs {f : ℝ → ℝ} (hf : Continuous f)
    {x₀ x₁ x₂ x₃ : ℝ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hf0 : 0 < f x₀) (hf1 : f x₁ < 0) (hf2 : 0 < f x₂) (hf3 : f x₃ < 0) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ f r₁ = 0 ∧ f r₂ = 0 ∧ f r₃ = 0 := by
  obtain ⟨r₁, hr₁m, hr₁⟩ := intermediate_value_Icc' h01.le hf.continuousOn ⟨hf1.le, hf0.le⟩
  obtain ⟨r₂, hr₂m, hr₂⟩ := intermediate_value_Icc h12.le hf.continuousOn ⟨hf1.le, hf2.le⟩
  obtain ⟨r₃, hr₃m, hr₃⟩ := intermediate_value_Icc' h23.le hf.continuousOn ⟨hf3.le, hf2.le⟩
  exact ⟨r₁, r₂, r₃,
    (lt_of_le_of_ne hr₁m.2 (fun h ↦ by linarith [h ▸ hr₁])).trans
      (lt_of_le_of_ne hr₂m.1 (fun h ↦ by linarith [h ▸ hr₂])),
    (lt_of_le_of_ne hr₂m.2 (fun h ↦ by linarith [h ▸ hr₂])).trans
      (lt_of_le_of_ne hr₃m.1 (fun h ↦ by linarith [h ▸ hr₃])), hr₁, hr₂, hr₃⟩

private lemma lt_four_div_pi_add_four_iff {a : ℝ} (ha1 : a < 1) :
    a * Real.pi / (2 * (1 - a)) < 2 ↔ a < 4 / (Real.pi + 4) := by
  rw [div_lt_iff₀ (mul_pos two_pos (sub_pos.mpr ha1)), lt_div_iff₀ (by linarith [Real.pi_pos])]
  constructor <;> intro h <;> linarith

private lemma analytic_ift_curves {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    let m₀ := a * Real.pi / (2 * (1 - a))
    ∃ m_fn k_fn τ_fn : ℝ → ℝ,
      ContDiffAt ℝ ω m_fn 0 ∧ ContDiffAt ℝ ω k_fn 0 ∧ ContDiffAt ℝ ω τ_fn 0 ∧
      m_fn 0 = m₀ ∧ k_fn 0 = m₀ ∧ τ_fn 0 = Real.pi ∧
      Asymptotics.IsBigO (𝓝 0) (fun ε ↦ m_fn ε - m₀) id ∧
      Asymptotics.IsBigO (𝓝 0) (fun ε ↦ k_fn ε - m₀) id ∧
      (∀ᶠ ε in 𝓝 0, rescaledConnMap a (m_fn ε) (k_fn ε) (τ_fn ε) ε = 0) := by
  intro m₀
  let u₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![m₀, m₀, Real.pi]
  let F : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ rescaledConnMap a (q.2 0) (q.2 1) (q.2 2) q.1
  have hcdf : ContDiffAt ℝ ω F (0, u₂) := contDiffAt_rescaledConnMap a m₀ m₀ Real.pi
  have hinv : (fderiv ℝ F (0, u₂) ∘L
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))).IsInvertible := by
    rw [fderiv_rescaledConnMap_inr ha1]; exact isInvertible_rescaledConnJacobianMat ha0 ha1
  let ψ : ℝ → EuclideanSpace ℝ (Fin 3) := hcdf.implicitFunction (by simp) hinv
  let m_fn : ℝ → ℝ := fun ε ↦ (ψ ε) 0
  let k_fn : ℝ → ℝ := fun ε ↦ (ψ ε) 1
  let τ_fn : ℝ → ℝ := fun ε ↦ (ψ ε) 2
  have hψ0 : ψ 0 = u₂ := hcdf.implicitFunction_apply_self (by simp) hinv
  have hψ_cd : ContDiffAt ℝ ω ψ 0 := hcdf.contDiffAt_implicitFunction (by simp) hinv
  have hm_cd : ContDiffAt ℝ ω m_fn 0 :=
    (contDiff_euclideanThree_apply 0).contDiffAt.comp (0 : ℝ) hψ_cd
  have hk_cd : ContDiffAt ℝ ω k_fn 0 :=
    (contDiff_euclideanThree_apply 1).contDiffAt.comp (0 : ℝ) hψ_cd
  have hτ_cd : ContDiffAt ℝ ω τ_fn 0 :=
    (contDiff_euclideanThree_apply 2).contDiffAt.comp (0 : ℝ) hψ_cd
  have hm0 : m_fn 0 = m₀ := by dsimp [m_fn]; rw [hψ0]; rfl
  have hk0 : k_fn 0 = m₀ := by dsimp [k_fn]; rw [hψ0]; rfl
  have hτ0 : τ_fn 0 = Real.pi := by dsimp [τ_fn]; rw [hψ0]; rfl
  have hm_bigO : Asymptotics.IsBigO (𝓝 0) (fun ε ↦ m_fn ε - m₀) id := by
    simpa only [hm0, sub_zero, Function.id_def] using (hm_cd.differentiableAt (by simp)).isBigO_sub
  have hk_bigO : Asymptotics.IsBigO (𝓝 0) (fun ε ↦ k_fn ε - m₀) id := by
    simpa only [hk0, sub_zero, Function.id_def] using (hk_cd.differentiableAt (by simp)).isBigO_sub
  have hev_F : ∀ᶠ ε in 𝓝 0, rescaledConnMap a (m_fn ε) (k_fn ε) (τ_fn ε) ε = 0 := by
    refine (hcdf.eventually_apply_implicitFunction (by simp) hinv).mono fun ε hε ↦ ?_
    change rescaledConnMap a (m_fn ε) (k_fn ε) (τ_fn ε) ε = rescaledConnMap a m₀ m₀ Real.pi 0 at hε
    rwa [rescaledConnMap_base_eq_zero ha1] at hε
  exact ⟨m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0, hm_bigO, hk_bigO, hev_F⟩

/-- **Lemma 6**: for every `a ∉ {0, 1}`, setting
`m₀ = k₀ = a * π / (2 * (1 - a))`, there exist real-analytic functions `m_fn, k_fn, τ_fn : ℝ → ℝ`
around `ε = 0` such that:
1. `m_fn 0 = m₀`, `k_fn 0 = k₀`, `τ_fn 0 = π`, with `m_fn ε → m₀`, `k_fn ε → k₀`, `τ_fn ε → π`,
   `m_fn ε - m₀ = O(ε)`, and `k_fn ε - k₀ = O(ε)` as `ε → 0`;
2. for small `ε ≠ 0`, `(a, m_fn ε, k_fn ε, τ_fn ε, ε)` solves `\eqref{eq:3eq}` and `\eqref{eq:5eq}`
   so that `centralSol n a ε (τ_fn ε) (leftSwitchingPoint ...) = rightSwitchingPoint ...`;
3. when `0 < a < 1`, for sufficiently small `ε > 0`, `m_fn ε > 0`, `k_fn ε > 0`, `τ_fn ε > 0`,
   `ρ < 0 < μ < a`, and the lateral slow eigenvalues `λ_L, λ_R` are strictly negative;
4. when `0 < a < 4 / (π + 4)` (equivalently `m₀ < 2`), for sufficiently small `ε > 0`,
   `0 < m_fn ε, k_fn ε < 2` and both lateral characteristic polynomials admit complex-conjugate
   focus factorizations: left node-focus (`α_L < 0 < β_L`, `-m < λ_L < 0`, `0 < λ_L * α_L`) and
   right saddle-focus (`0 < α_R`, `0 < β_R`, `λ_R < 0`, `λ_R * α_R < 0`). -/
theorem exists_analytic_connection_params {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    let m₀ := a * Real.pi / (2 * (1 - a))
    ∃ m_fn k_fn τ_fn : ℝ → ℝ,
      ContDiffAt ℝ ω m_fn 0 ∧ ContDiffAt ℝ ω k_fn 0 ∧ ContDiffAt ℝ ω τ_fn 0 ∧
      m_fn 0 = m₀ ∧ k_fn 0 = m₀ ∧ τ_fn 0 = Real.pi ∧
      Tendsto m_fn (𝓝 0) (𝓝 m₀) ∧ Tendsto k_fn (𝓝 0) (𝓝 m₀) ∧
        Tendsto τ_fn (𝓝 0) (𝓝 Real.pi) ∧
      Asymptotics.IsBigO (𝓝 0) (fun ε ↦ m_fn ε - m₀) id ∧
      Asymptotics.IsBigO (𝓝 0) (fun ε ↦ k_fn ε - m₀) id ∧
      (∀ᶠ ε in 𝓝 0, rescaledConnMap a (m_fn ε) (k_fn ε) (τ_fn ε) ε = 0) ∧
      (∀ᶠ ε in 𝓝[≠] 0,
        let ρ := bufferThresholdLeft (k_fn ε) ε
        let μ := bufferThresholdRight (m_fn ε) ε
        let n := bufferCentralIntercept (m_fn ε) (k_fn ε) ε
        let lamL := leftSlowEigFn (m_fn ε) ε
        let lamR := rightSlowEigFn (k_fn ε) ε
        bufferCharPoly (-m_fn ε) ε lamL = 0 ∧ bufferCharPoly (k_fn ε) ε lamR = 0 ∧
        centralSol n a ε (τ_fn ε) (leftSwitchingPoint (m_fn ε) ρ a lamL ε) =
          rightSwitchingPoint (k_fn ε) μ a lamR ε) ∧
      (0 < a → a < 1 → ∀ᶠ ε in 𝓝[>] 0,
        0 < m_fn ε ∧ 0 < k_fn ε ∧ 0 < τ_fn ε ∧
        leftSlowEigFn (m_fn ε) ε < 0 ∧ rightSlowEigFn (k_fn ε) ε < 0 ∧
        bufferThresholdLeft (k_fn ε) ε < 0 ∧ 0 < bufferThresholdRight (m_fn ε) ε ∧
        bufferThresholdRight (m_fn ε) ε < a) ∧
      (0 < a → a < 4 / (Real.pi + 4) → ∀ᶠ ε in 𝓝[>] 0,
        0 < m_fn ε ∧ 0 < k_fn ε ∧ m_fn ε < 2 ∧ k_fn ε < 2 ∧ 0 < τ_fn ε ∧
        bufferThresholdLeft (k_fn ε) ε < 0 ∧ 0 < bufferThresholdRight (m_fn ε) ε ∧
        bufferThresholdRight (m_fn ε) ε < a ∧
        (∃ lamL αL βL : ℝ,
          lamL < 0 ∧ αL < 0 ∧ 0 < βL ∧ -m_fn ε < lamL ∧ 0 < lamL * αL ∧
          ∀ lam : ℝ, bufferCharPoly (-m_fn ε) ε lam =
            -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2)) ∧
        (∃ lamR αR βR : ℝ,
          lamR < 0 ∧ 0 < αR ∧ 0 < βR ∧ lamR * αR < 0 ∧
          ∀ lam : ℝ, bufferCharPoly (k_fn ε) ε lam =
            -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2))) := by
  intro m₀
  obtain ⟨m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0, hm_bigO, hk_bigO, hev_F⟩ :=
    analytic_ift_curves ha0 ha1
  have hm_lim : Tendsto m_fn (𝓝 0) (𝓝 m₀) := by
    dsimp only [m₀]; rw [← hm0]; exact hm_cd.continuousAt.tendsto
  have hk_lim : Tendsto k_fn (𝓝 0) (𝓝 m₀) := by
    dsimp only [m₀]; rw [← hk0]; exact hk_cd.continuousAt.tendsto
  have hτ_lim : Tendsto τ_fn (𝓝 0) (𝓝 Real.pi) := by rw [← hτ0]; exact hτ_cd.continuousAt.tendsto
  have hmapL : Tendsto (fun ε ↦ (m_fn ε, ε)) (𝓝 0) (𝓝 (m₀, 0)) := hm_lim.prodMk_nhds tendsto_id
  have hmapR : Tendsto (fun ε ↦ (k_fn ε, ε)) (𝓝 0) (𝓝 (m₀, 0)) := hk_lim.prodMk_nhds tendsto_id
  have hrootL := hmapL.eventually (eventually_leftSlowEigFn_root m₀)
  have hrootR := hmapR.eventually (eventually_rightSlowEigFn_root m₀)
  have hlamL_lim : Tendsto (fun ε ↦ leftSlowEigFn (m_fn ε) ε) (𝓝 0) (𝓝 0) := by
    have h := (contDiffAt_leftSlowEigFn m₀).continuousAt.tendsto.comp hmapL
    simpa only [Function.comp_def, leftSlowEigFn_zero_eps] using h
  have hlamR_lim : Tendsto (fun ε ↦ rightSlowEigFn (k_fn ε) ε) (𝓝 0) (𝓝 0) := by
    have h := (contDiffAt_rightSlowEigFn m₀).continuousAt.tendsto.comp hmapR
    simpa only [Function.comp_def, rightSlowEigFn_zero_eps] using h
  have hev_ne : ∀ᶠ ε in 𝓝[≠] 0,
      let ρ := bufferThresholdLeft (k_fn ε) ε; let μ := bufferThresholdRight (m_fn ε) ε
      let n := bufferCentralIntercept (m_fn ε) (k_fn ε) ε
      let lamL := leftSlowEigFn (m_fn ε) ε; let lamR := rightSlowEigFn (k_fn ε) ε
      bufferCharPoly (-m_fn ε) ε lamL = 0 ∧ bufferCharPoly (k_fn ε) ε lamR = 0 ∧
      centralSol n a ε (τ_fn ε) (leftSwitchingPoint (m_fn ε) ρ a lamL ε) =
        rightSwitchingPoint (k_fn ε) μ a lamR ε := by
    filter_upwards [hev_F.filter_mono nhdsWithin_le_nhds,
      hrootL.filter_mono nhdsWithin_le_nhds, hrootR.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with ε hF hL hR hε0
    refine ⟨hL, hR, ?_⟩; rw [rescaledConnMap_of_ne hε0 hL hR, smul_eq_zero] at hF
    exact hF.elim (fun h ↦ absurd h (one_div_ne_zero hε0)) sub_eq_zero.mp
  have hpos_ev : 0 < a → a < 1 → ∀ᶠ ε in 𝓝[>] 0,
      0 < m_fn ε ∧ 0 < k_fn ε ∧ 0 < τ_fn ε ∧
      leftSlowEigFn (m_fn ε) ε < 0 ∧ rightSlowEigFn (k_fn ε) ε < 0 ∧
      bufferThresholdLeft (k_fn ε) ε < 0 ∧ 0 < bufferThresholdRight (m_fn ε) ε ∧
      bufferThresholdRight (m_fn ε) ε < a := by
    intro ha_pos ha_lt
    have hm₀_pos : 0 < m₀ := div_pos (mul_pos ha_pos Real.pi_pos) (by linarith)
    filter_upwards [(hm_lim.eventually (Ioi_mem_nhds hm₀_pos)).filter_mono nhdsWithin_le_nhds,
      (hk_lim.eventually (Ioi_mem_nhds hm₀_pos)).filter_mono nhdsWithin_le_nhds,
      (hτ_lim.eventually (Ioi_mem_nhds Real.pi_pos)).filter_mono nhdsWithin_le_nhds,
      (tendsto_id.eventually_lt hm_lim hm₀_pos).filter_mono nhdsWithin_le_nhds,
      ((by simpa [bufferThresholdRight_def] using (hm_lim.mul tendsto_id).sub (tendsto_id.pow 2) :
        Tendsto (fun ε ↦ bufferThresholdRight (m_fn ε) ε) (𝓝 0) (𝓝 0)).eventually
        (Iio_mem_nhds ha_pos)).filter_mono nhdsWithin_le_nhds,
      hrootL.filter_mono nhdsWithin_le_nhds, hrootR.filter_mono nhdsWithin_le_nhds,
      (((tendsto_const_nhds.add (hm_lim.mul hlamL_lim)).add (hlamL_lim.pow 2)).eventually
        (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 + m₀ * 0 + 0 ^ 2))).filter_mono
        nhdsWithin_le_nhds,
      (((tendsto_const_nhds.sub (hk_lim.mul hlamR_lim)).add (hlamR_lim.pow 2)).eventually
        (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 - m₀ * 0 + 0 ^ 2))).filter_mono
        nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with ε hm hk hτ hmε hμa hL hR hqL hqR hε_pos
    have hε0 : (0 : ℝ) < ε := hε_pos; dsimp only [id] at hmε
    have hlamL_neg : leftSlowEigFn (m_fn ε) ε < 0 := by
      by_contra! hnn; rw [bufferCharPoly_def] at hL
      have : leftSlowEigFn (m_fn ε) ε *
          (1 + m_fn ε * leftSlowEigFn (m_fn ε) ε + leftSlowEigFn (m_fn ε) ε ^ 2) = -ε := by
        linear_combination -hL
      nlinarith [mul_nonneg hnn hqL.le]
    have hlamR_neg : rightSlowEigFn (k_fn ε) ε < 0 := by
      by_contra! hnn; rw [bufferCharPoly_def] at hR
      have : rightSlowEigFn (k_fn ε) ε *
          (1 - k_fn ε * rightSlowEigFn (k_fn ε) ε + rightSlowEigFn (k_fn ε) ε ^ 2) = -ε := by
        linear_combination -hR
      nlinarith [mul_nonneg hnn hqR.le]
    exact ⟨hm, hk, hτ, hlamL_neg, hlamR_neg,
      by rw [bufferThresholdLeft_def]; nlinarith,
      by rw [bufferThresholdRight_def]; nlinarith, hμa⟩
  refine ⟨m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0,
    hm_lim, hk_lim, hτ_lim, hm_bigO, hk_bigO, hev_F, hev_ne, hpos_ev, ?_⟩
  intro ha_pos ha_lt4
  have ha_lt : a < 1 := ha_lt4.trans
    ((div_lt_one (by linarith [Real.pi_pos])).mpr (by linarith [Real.pi_pos]))
  have hm₀_pos : 0 < m₀ := div_pos (mul_pos ha_pos Real.pi_pos) (by linarith)
  have hm₀_lt2 : m₀ < 2 := (lt_four_div_pi_add_four_iff ha_lt).mpr ha_lt4
  let αL_fn : ℝ → ℝ := fun ε ↦ (-m_fn ε - leftSlowEigFn (m_fn ε) ε) / 2
  let βsqL_fn : ℝ → ℝ := fun ε ↦ (4 - m_fn ε ^ 2) / 4 +
    (m_fn ε / 2) * leftSlowEigFn (m_fn ε) ε + (3 / 4) * leftSlowEigFn (m_fn ε) ε ^ 2
  have hαL_lim : Tendsto αL_fn (𝓝 0) (𝓝 (-m₀ / 2)) := by
    simpa [αL_fn] using ((hm_lim.neg.sub hlamL_lim).div_const 2)
  have hβsqL_lim : Tendsto βsqL_fn (𝓝 0) (𝓝 ((4 - m₀ ^ 2) / 4)) := by
    simpa [βsqL_fn] using ((((tendsto_const_nhds (x := (4 : ℝ))).sub (hm_lim.pow 2)).div_const
      4).add ((hm_lim.div_const 2).mul hlamL_lim)).add ((hlamL_lim.pow 2).const_mul (3 / 4))
  filter_upwards [hpos_ev ha_pos ha_lt,
    hrootL.filter_mono nhdsWithin_le_nhds, hrootR.filter_mono nhdsWithin_le_nhds,
    (hm_lim.eventually (Iio_mem_nhds hm₀_lt2)).filter_mono nhdsWithin_le_nhds,
    (hk_lim.eventually (Iio_mem_nhds hm₀_lt2)).filter_mono nhdsWithin_le_nhds,
    (hm_lim.neg.eventually_lt hlamL_lim (by linarith)).filter_mono nhdsWithin_le_nhds,
    (hαL_lim.eventually (Iio_mem_nhds (show -m₀ / 2 < 0 by linarith))).filter_mono
      nhdsWithin_le_nhds,
    (hβsqL_lim.eventually (Ioi_mem_nhds (show (0 : ℝ) < (4 - m₀ ^ 2) / 4 by nlinarith))).filter_mono
      nhdsWithin_le_nhds] with
    ε ⟨hm, hk, hτ, hlamL_neg, hlamR_neg, hρ, hμ, hμa⟩ hL hR hm2 hk2 hm_gt hαL hβsqL
  refine ⟨hm, hk, hm2, hk2, hτ, hρ, hμ, hμa, ?_, ?_⟩
  · have hβsq_eq : Real.sqrt (βsqL_fn ε) ^ 2 = βsqL_fn ε := Real.sq_sqrt hβsqL.le
    rw [bufferCharPoly_def] at hL
    exact ⟨leftSlowEigFn (m_fn ε) ε, αL_fn ε, Real.sqrt (βsqL_fn ε), hlamL_neg, hαL,
      Real.sqrt_pos.mpr hβsqL, hm_gt, mul_pos_of_neg_of_neg hlamL_neg hαL,
      bufferCharPoly_eq_factor_of_vieta (by dsimp [αL_fn]; ring)
        (by rw [hβsq_eq]; dsimp [αL_fn, βsqL_fn]; ring)
        (by rw [hβsq_eq]; dsimp [αL_fn, βsqL_fn]; linear_combination hL)⟩
  · let αR : ℝ := (k_fn ε - rightSlowEigFn (k_fn ε) ε) / 2
    let βsqR : ℝ := (4 - k_fn ε ^ 2) / 4 - (k_fn ε / 2) * rightSlowEigFn (k_fn ε) ε +
      (3 / 4) * rightSlowEigFn (k_fn ε) ε ^ 2
    have hαR : 0 < αR := by dsimp [αR]; linarith
    have hβsqR : 0 < βsqR := by dsimp [βsqR]; nlinarith [sq_nonneg (rightSlowEigFn (k_fn ε) ε)]
    have hβsq_eq : Real.sqrt βsqR ^ 2 = βsqR := Real.sq_sqrt hβsqR.le
    rw [bufferCharPoly_def] at hR
    exact ⟨rightSlowEigFn (k_fn ε) ε, αR, Real.sqrt βsqR, hlamR_neg, hαR,
      Real.sqrt_pos.mpr hβsqR, mul_neg_of_neg_of_pos hlamR_neg hαR,
      bufferCharPoly_eq_factor_of_vieta (by dsimp [αR]; ring)
        (by rw [hβsq_eq]; dsimp [αR, βsqR]; ring)
        (by rw [hβsq_eq]; dsimp [αR, βsqR]; linear_combination hR)⟩

private lemma lemma6_real_roots_two_pi {m_fn k_fn : ℝ → ℝ}
    (hm_lim : Tendsto m_fn (𝓝 0) (𝓝 (2 * Real.pi)))
    (hk_lim : Tendsto k_fn (𝓝 0) (𝓝 (2 * Real.pi))) :
    ∀ᶠ ε in 𝓝[>] 0,
      (∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
        bufferCharPoly (-m_fn ε) ε r₁ = 0 ∧ bufferCharPoly (-m_fn ε) ε r₂ = 0 ∧
        bufferCharPoly (-m_fn ε) ε r₃ = 0) ∧
      (¬ ∃ lamL αL βL : ℝ, βL ≠ 0 ∧
        ∀ lam : ℝ, bufferCharPoly (-m_fn ε) ε lam = -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2)) ∧
      (∃ s₁ s₂ s₃ : ℝ, s₁ < s₂ ∧ s₂ < s₃ ∧
        bufferCharPoly (k_fn ε) ε s₁ = 0 ∧ bufferCharPoly (k_fn ε) ε s₂ = 0 ∧
        bufferCharPoly (k_fn ε) ε s₃ = 0) ∧
      (¬ ∃ lamR αR βR : ℝ, βR ≠ 0 ∧
        ∀ lam : ℝ, bufferCharPoly (k_fn ε) ε lam =
          -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2)) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpoly_lim : ∀ (s₀ x : ℝ) {s_fn : ℝ → ℝ}, Tendsto s_fn (𝓝 0) (𝓝 s₀) →
      Tendsto (fun ε ↦ bufferCharPoly (s_fn ε) ε x) (𝓝 0) (𝓝 (bufferCharPoly s₀ 0 x)) :=
    fun s₀ x s_fn hs ↦ by
      simp only [bufferCharPoly_def]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        -x ^ 3 + p.1 * x ^ 2 - x - p.2).continuousAt.tendsto.comp (hs.prodMk_nhds tendsto_id)
  have hinv_pos : 0 < 1 / (2 * Real.pi) := by positivity
  have hinv_lt : 1 / (2 * Real.pi) < Real.pi := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hL2 : 0 < bufferCharPoly (-(2 * Real.pi)) 0 (-1 / (2 * Real.pi)) := by
    rw [bufferCharPoly_def, show -(-1 / (2 * Real.pi)) ^ 3 + -(2 * Real.pi) *
        (-1 / (2 * Real.pi)) ^ 2 - (-1 / (2 * Real.pi)) - 0 = 1 / (8 * Real.pi ^ 3) by
      field_simp [Real.pi_ne_zero]; ring]; positivity
  have hR1 : bufferCharPoly (2 * Real.pi) 0 (1 / (2 * Real.pi)) < 0 := by
    rw [bufferCharPoly_def, show -(1 / (2 * Real.pi)) ^ 3 + (2 * Real.pi) *
        (1 / (2 * Real.pi)) ^ 2 - (1 / (2 * Real.pi)) - 0 = -(1 / (8 * Real.pi ^ 3)) by
      field_simp [Real.pi_ne_zero]; ring]
    have hpos : (0 : ℝ) < 1 / (8 * Real.pi ^ 3) := by positivity
    linarith
  have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hL_gt : ∀ {x : ℝ}, 0 < bufferCharPoly (-(2 * Real.pi)) 0 x →
      ∀ᶠ ε in 𝓝[>] 0, 0 < bufferCharPoly (-m_fn ε) ε x := fun hx ↦
    ((hpoly_lim _ _ hm_lim.neg).eventually (Ioi_mem_nhds hx)).filter_mono nhdsWithin_le_nhds
  have hL_lt : ∀ {x : ℝ}, bufferCharPoly (-(2 * Real.pi)) 0 x < 0 →
      ∀ᶠ ε in 𝓝[>] 0, bufferCharPoly (-m_fn ε) ε x < 0 := fun hx ↦
    ((hpoly_lim _ _ hm_lim.neg).eventually (Iio_mem_nhds hx)).filter_mono nhdsWithin_le_nhds
  have hR_gt : ∀ {x : ℝ}, 0 < bufferCharPoly (2 * Real.pi) 0 x →
      ∀ᶠ ε in 𝓝[>] 0, 0 < bufferCharPoly (k_fn ε) ε x := fun hx ↦
    ((hpoly_lim _ _ hk_lim).eventually (Ioi_mem_nhds hx)).filter_mono nhdsWithin_le_nhds
  have hR_lt : ∀ {x : ℝ}, bufferCharPoly (2 * Real.pi) 0 x < 0 →
      ∀ᶠ ε in 𝓝[>] 0, bufferCharPoly (k_fn ε) ε x < 0 := fun hx ↦
    ((hpoly_lim _ _ hk_lim).eventually (Iio_mem_nhds hx)).filter_mono nhdsWithin_le_nhds
  filter_upwards [
    hL_gt (x := -2 * Real.pi) (by rw [bufferCharPoly_def]; ring_nf; linarith),
    hL_lt (x := -Real.pi) (by rw [bufferCharPoly_def]; nlinarith),
    hL_gt hL2,
    hL_lt (x := 1) (by rw [bufferCharPoly_def]; linarith),
    hR_gt (x := -1) (by rw [bufferCharPoly_def]; linarith),
    hR_lt hR1,
    hR_gt (x := Real.pi) (by rw [bufferCharPoly_def]; nlinarith),
    hR_lt (x := 2 * Real.pi) (by rw [bufferCharPoly_def]; ring_nf; linarith)] with
    ε hεL0 hεL1 hεL2 hεL3 hεR0 hεR1 hεR2 hεR3
  have hcont : ∀ s : ℝ, Continuous (bufferCharPoly s ε) := fun s ↦ by
    rw [show bufferCharPoly s ε = fun lam ↦ -lam ^ 3 + s * lam ^ 2 - lam - ε from
      funext (bufferCharPoly_def s ε)]; fun_prop
  obtain ⟨r₁, r₂, r₃, hr12, hr23, hr1, hr2, hr3⟩ := three_distinct_roots_of_signs
    (hcont (-m_fn ε)) (by linarith) (by rw [neg_div]; linarith [hinv_lt])
    (by rw [neg_div]; linarith [hinv_pos]) hεL0 hεL1 hεL2 hεL3
  obtain ⟨s₁, s₂, s₃, hs12, hs23, hs1, hs2, hs3⟩ := three_distinct_roots_of_signs
    (hcont (k_fn ε)) (by linarith) hinv_lt (by linarith) hεR0 hεR1 hεR2 hεR3
  exact ⟨⟨r₁, r₂, r₃, hr12, hr23, hr1, hr2, hr3⟩, not_complex_factor_of_two_roots hr12.ne hr1 hr2,
    ⟨s₁, s₂, s₃, hs12, hs23, hs1, hs2, hs3⟩, not_complex_factor_of_two_roots hs12.ne hs1 hs2⟩


/-- **Real-root spectral regime for `4 / (π + 4) ≤ a < 1`**:
1. For every `4 / (π + 4) ≤ a < 1`, at `ε = 0` (`m₀ = a * π / (2 * (1 - a)) ≥ 2`), both
   `bufferCharPoly (-m₀) 0` and `bufferCharPoly m₀ 0` split into explicit real linear factors over
   `ℝ` (with roots `0` and `(-m₀ ± √(m₀^2 - 4))/2`, resp. `(m₀ ± √(m₀^2 - 4))/2`), so neither
   admits any complex-conjugate factorization with `β ≠ 0`.
2. At `a = 4 / 5 ∈ (4 / (π + 4), 1)` (where `m₀ = 2 * π > 2`), along any branches
   `m_fn, k_fn → 2 * π` — and in particular along the analytic connection curves from
   `exists_analytic_connection_params` — for all sufficiently small `ε > 0`, both
   `bufferCharPoly (-m_fn ε) ε` and `bufferCharPoly (k_fn ε) ε` possess three distinct real roots
   and admit no complex-conjugate factorization with `β ≠ 0`. -/
theorem bufferPoint_lemma6_real_roots_of_gt :
    (∀ {a : ℝ}, 4 / (Real.pi + 4) ≤ a → a < 1 →
      let m₀ := a * Real.pi / (2 * (1 - a))
      let d := Real.sqrt (m₀ ^ 2 - 4)
      2 ≤ m₀ ∧ 0 ≤ m₀ ^ 2 - 4 ∧
      (∀ lam : ℝ, bufferCharPoly (-m₀) 0 lam =
        -lam * (lam - (-m₀ - d) / 2) * (lam - (-m₀ + d) / 2)) ∧
      (∀ lam : ℝ, bufferCharPoly m₀ 0 lam =
        -lam * (lam - (m₀ - d) / 2) * (lam - (m₀ + d) / 2)) ∧
      (¬ ∃ lamL αL βL : ℝ, βL ≠ 0 ∧
        ∀ lam : ℝ, bufferCharPoly (-m₀) 0 lam = -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2)) ∧
      (¬ ∃ lamR αR βR : ℝ, βR ≠ 0 ∧
        ∀ lam : ℝ, bufferCharPoly m₀ 0 lam = -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2))) ∧
    ((4 / (Real.pi + 4) < (4 : ℝ) / 5 ∧ (4 : ℝ) / 5 < 1 ∧
        (4 : ℝ) / 5 * Real.pi / (2 * (1 - (4 : ℝ) / 5)) = 2 * Real.pi) ∧
      (∀ {m_fn k_fn : ℝ → ℝ},
        Tendsto m_fn (𝓝 0) (𝓝 (2 * Real.pi)) →
        Tendsto k_fn (𝓝 0) (𝓝 (2 * Real.pi)) →
        ∀ᶠ ε in 𝓝[>] 0,
          (∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
            bufferCharPoly (-m_fn ε) ε r₁ = 0 ∧ bufferCharPoly (-m_fn ε) ε r₂ = 0 ∧
            bufferCharPoly (-m_fn ε) ε r₃ = 0) ∧
          (¬ ∃ lamL αL βL : ℝ, βL ≠ 0 ∧
            ∀ lam : ℝ, bufferCharPoly (-m_fn ε) ε lam =
              -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2)) ∧
          (∃ s₁ s₂ s₃ : ℝ, s₁ < s₂ ∧ s₂ < s₃ ∧
            bufferCharPoly (k_fn ε) ε s₁ = 0 ∧ bufferCharPoly (k_fn ε) ε s₂ = 0 ∧
            bufferCharPoly (k_fn ε) ε s₃ = 0) ∧
          (¬ ∃ lamR αR βR : ℝ, βR ≠ 0 ∧
            ∀ lam : ℝ, bufferCharPoly (k_fn ε) ε lam =
              -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2))) ∧
      (∃ m_fn k_fn τ_fn : ℝ → ℝ,
        ContDiffAt ℝ ω m_fn 0 ∧ ContDiffAt ℝ ω k_fn 0 ∧ ContDiffAt ℝ ω τ_fn 0 ∧
        m_fn 0 = 2 * Real.pi ∧ k_fn 0 = 2 * Real.pi ∧ τ_fn 0 = Real.pi ∧
        (∀ᶠ ε in 𝓝 0, rescaledConnMap (4 / 5) (m_fn ε) (k_fn ε) (τ_fn ε) ε = 0) ∧
        (∀ᶠ ε in 𝓝[>] 0,
          let ρ := bufferThresholdLeft (k_fn ε) ε
          let μ := bufferThresholdRight (m_fn ε) ε
          let n := bufferCentralIntercept (m_fn ε) (k_fn ε) ε
          let lamL := leftSlowEigFn (m_fn ε) ε
          let lamR := rightSlowEigFn (k_fn ε) ε
          0 < m_fn ε ∧ 0 < k_fn ε ∧ 0 < τ_fn ε ∧
          lamL < 0 ∧ lamR < 0 ∧ ρ < 0 ∧ 0 < μ ∧ μ < 4 / 5 ∧
          centralSol n (4 / 5) ε (τ_fn ε) (leftSwitchingPoint (m_fn ε) ρ (4 / 5) lamL ε) =
            rightSwitchingPoint (k_fn ε) μ (4 / 5) lamR ε ∧
          (∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
            bufferCharPoly (-m_fn ε) ε r₁ = 0 ∧ bufferCharPoly (-m_fn ε) ε r₂ = 0 ∧
            bufferCharPoly (-m_fn ε) ε r₃ = 0) ∧
          (¬ ∃ lamL' αL βL : ℝ, βL ≠ 0 ∧
            ∀ lam : ℝ, bufferCharPoly (-m_fn ε) ε lam =
              -(lam - lamL') * ((lam - αL) ^ 2 + βL ^ 2)) ∧
          (∃ s₁ s₂ s₃ : ℝ, s₁ < s₂ ∧ s₂ < s₃ ∧
            bufferCharPoly (k_fn ε) ε s₁ = 0 ∧ bufferCharPoly (k_fn ε) ε s₂ = 0 ∧
            bufferCharPoly (k_fn ε) ε s₃ = 0) ∧
          (¬ ∃ lamR' αR βR : ℝ, βR ≠ 0 ∧
            ∀ lam : ℝ, bufferCharPoly (k_fn ε) ε lam =
              -(lam - lamR') * ((lam - αR) ^ 2 + βR ^ 2))))) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h45_range : 4 / (Real.pi + 4) < (4 : ℝ) / 5 ∧ (4 : ℝ) / 5 < 1 ∧
      (4 : ℝ) / 5 * Real.pi / (2 * (1 - (4 : ℝ) / 5)) = 2 * Real.pi :=
    ⟨by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith, by norm_num, by ring⟩
  refine ⟨?_, h45_range, @lemma6_real_roots_two_pi, ?_⟩
  · intro a ha_ge ha_lt m₀ d
    have hm₀_ge : 2 ≤ m₀ := by
      rw [div_le_iff₀ (by linarith [Real.pi_pos])] at ha_ge
      change 2 ≤ a * Real.pi / (2 * (1 - a))
      rw [le_div_iff₀ (mul_pos two_pos (sub_pos.mpr ha_lt))]; linarith
    have hdisc_nn : 0 ≤ m₀ ^ 2 - 4 := by nlinarith
    have hd_sq : d ^ 2 = m₀ ^ 2 - 4 := Real.sq_sqrt hdisc_nn
    have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
    have hfacL : ∀ lam : ℝ, bufferCharPoly (-m₀) 0 lam =
        -lam * (lam - (-m₀ - d) / 2) * (lam - (-m₀ + d) / 2) := fun lam ↦ by
      rw [bufferCharPoly_def]; linear_combination (-lam / 4) * hd_sq
    have hfacR : ∀ lam : ℝ, bufferCharPoly m₀ 0 lam =
        -lam * (lam - (m₀ - d) / 2) * (lam - (m₀ + d) / 2) := fun lam ↦ by
      rw [bufferCharPoly_def]; linear_combination (-lam / 4) * hd_sq
    exact ⟨hm₀_ge, hdisc_nn, hfacL, hfacR,
      not_complex_factor_of_two_roots (r₁ := 0) (r₂ := (-m₀ - d) / 2) (by linarith)
        (by rw [hfacL 0]; ring) (by rw [hfacL ((-m₀ - d) / 2)]; ring),
      not_complex_factor_of_two_roots (r₁ := 0) (r₂ := (m₀ + d) / 2) (by linarith)
        (by rw [hfacR 0]; ring) (by rw [hfacR ((m₀ + d) / 2)]; ring)⟩
  obtain ⟨m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0, hm_lim, hk_lim, _, _, _,
      hev_F, hev_ne, hpos_ev, _⟩ :=
    exists_analytic_connection_params (a := (4 : ℝ) / 5) (by norm_num) (by norm_num)
  rw [h45_range.2.2] at hm0 hk0 hm_lim hk_lim
  refine ⟨m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0, hev_F, ?_⟩
  filter_upwards [hpos_ev (by norm_num) (by norm_num),
    hev_ne.filter_mono (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h),
    lemma6_real_roots_two_pi hm_lim hk_lim] with
    ε ⟨hm, hk, hτ, hlamL, hlamR, hρ, hμ, hμa⟩ ⟨_, _, hconn⟩ ⟨hr1, hr2, hs1, hs2⟩
  exact ⟨hm, hk, hτ, hlamL, hlamR, hρ, hμ, hμa, hconn, hr1, hr2, hs1, hs2⟩

private noncomputable def centralRescaledSol (a m k s ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  centralMatRem ε s (baseDeltaVec a) + centralMat0 s (remDeltaLeftVec a m k ε) +
    ε • centralMatRem ε s (remDeltaLeftVec a m k ε)

private noncomputable def centralStripDerivCoeff (a m k s ε : ℝ) : ℝ :=
  a - ε * (centralRescaledSol a m k s ε) 0 - (centralMat0 s (remDeltaLeftVec a m k ε)) 1

private lemma hasDerivAt_centralSol_zero_rescaled {a m k ε : ℝ} (hε : ε ≠ 0)
    (hrootL : bufferCharPoly (-m) ε (leftSlowEigFn m ε) = 0)
    (hqL : leftSlowQuot m ε ≠ 0) (s : ℝ) :
    let n := bufferCentralIntercept m k ε
    let ρ := bufferThresholdLeft k ε
    let pL := leftSwitchingPoint m ρ a (leftSlowEigFn m ε) ε
    HasDerivAt (fun r ↦ (centralSol n a ε r pL) 0)
      (ε * centralStripDerivCoeff a m k s ε) s := by
  intro n ρ pL
  have hmulL := leftSlowEigFn_mul_quot hrootL
  have hqL_eq : ε / leftSlowEigFn m ε = leftSlowQuot m ε :=
    (eq_div_of_mul_eq (left_ne_zero_of_mul (hmulL ▸ hε))
      (mul_comm (leftSlowEigFn m ε) (leftSlowQuot m ε) ▸ hmulL)).symm
  have hpL_eq : pL = leftQuotVec a m k ε := by
    dsimp only [pL]; rw [leftSwitchingPoint_eq_toLp, leftQuotVec, hqL_eq]
  have hpL_sub : pL - centralVirtualEq n a ε = baseDeltaVec a + ε • remDeltaLeftVec a m k ε :=
    hpL_eq ▸ leftQuotVec_sub_virtualEq (a := a) (m := m) (k := k) hrootL hqL
  have hM0_base : centralMat0 s (baseDeltaVec a) = baseDeltaVec a := by
    apply euclideanThree_ext <;>
      (simp only [centralMat0, baseDeltaVec, mat3Op_apply_zero, mat3Op_apply_one, mat3Op_apply_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]; ring)
  have hsol_decomp : centralSol n a ε s pL - centralVirtualEq n a ε =
      baseDeltaVec a + ε • centralRescaledSol a m k s ε := by
    rw [centralSol_sub_virtualEq_decomp, hpL_sub]
    simp only [add_apply, smul_apply, map_add, map_smul, hM0_base, centralRescaledSol]; module
  have hx_eq : (centralSol n a ε s pL) 0 = ε * (centralRescaledSol a m k s ε) 0 := by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hsol_decomp
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      centralVirtualEq_def, baseDeltaVec, Matrix.cons_val_zero] at h0; linarith
  have hy_eq : (centralSol n a ε s pL) 1 =
      n - ε * a + ε * (centralMat0 s (remDeltaLeftVec a m k ε)) 1 := by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hsol_decomp
    have hrem1 : ∀ v : EuclideanSpace ℝ (Fin 3), (centralMatRem ε s v) 1 = 0 :=
      fun _ ↦ by simp [centralMatRem]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      centralVirtualEq_def, baseDeltaVec, centralRescaledSol, Matrix.cons_val_one,
      Matrix.cons_val_zero, hrem1, zero_add] at h1; linarith
  refine ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_centralSol n a ε s pL)).congr_deriv ?_
  change (centralMat ε (centralSol n a ε s pL) + centralConstVec n a ε) 0 =
    ε * centralStripDerivCoeff a m k s ε
  rw [PiLp.add_apply, centralMat_def, centralConstVec_def, mat3Op_apply_zero]
  simp only [Matrix.cons_val_zero, hx_eq, hy_eq, centralStripDerivCoeff]; ring

private lemma centralStripDerivCoeff_zero_eps (a m k s : ℝ) :
    centralStripDerivCoeff a m k s 0 = a + a * m * Real.sin s := by
  have hL0 : leftSlowEigFn m 0 = 0 := leftSlowEigFn_zero_eps m
  have hqL0 : leftSlowQuot m 0 = -1 := by simp [leftSlowQuot, hL0]
  simp only [centralStripDerivCoeff, zero_mul, sub_zero, centralMat0, remDeltaLeftVec,
    bufferThresholdLeft_def, mat3Op_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, hL0, hqL0]
  ring

private lemma continuousAt_centralStripDerivCoeff (a m₀ s : ℝ) :
    ContinuousAt
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ centralStripDerivCoeff a p.1.2.1 p.1.2.2 p.2 p.1.1)
      ((0, m₀, m₀), s) := by
  let p₀ : (ℝ × ℝ × ℝ) × ℝ := ((0, m₀, m₀), s)
  have heps : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.1) p₀ :=
    continuousAt_fst.comp continuousAt_fst
  have hm : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.1) p₀ :=
    continuousAt_fst.comp (continuousAt_snd.comp continuousAt_fst)
  have hk : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.2) p₀ :=
    continuousAt_snd.comp (continuousAt_snd.comp continuousAt_fst)
  have hs : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ p.2) p₀ := continuousAt_snd
  have heig : ContinuousAt (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ leftSlowEigFn p.1.2.1 p.1.1) p₀ :=
    ContinuousAt.comp_of_eq (g := fun q : ℝ × ℝ ↦ leftSlowEigFn q.1 q.2)
      (contDiffAt_leftSlowEigFn m₀).continuousAt (hm.prodMk heps) (by dsimp [p₀])
  have hqL_ne : -(leftSlowEigFn p₀.1.2.1 p₀.1.1) ^ 2 -
      p₀.1.2.1 * leftSlowEigFn p₀.1.2.1 p₀.1.1 - 1 ≠ 0 := by
    simp [p₀, leftSlowEigFn_zero_eps]
  have hdsl : ContDiff ℝ ω (dslope (fun u : ℝ ↦ Real.exp (-u)) 0) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ (AnalyticAt.dslope (by fun_prop) 0).contDiffAt
  have hdsl_p : ContinuousAt
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ dslope (fun u : ℝ ↦ Real.exp (-u)) 0 (p.1.1 * p.2)) p₀ :=
    ContinuousAt.comp_of_eq (g := dslope (fun u : ℝ ↦ Real.exp (-u)) 0)
      (hdsl.continuous.continuousAt (x := 0)) (heps.mul hs) (by simp [p₀])
  have hd_ne : (1 : ℝ) + p₀.1.1 ^ 2 ≠ 0 := by norm_num [p₀]
  have hsin := Real.continuous_sin.continuousAt.comp hs
  have hcos := Real.continuous_cos.continuousAt.comp hs
  simp only [centralStripDerivCoeff, centralRescaledSol, centralMatRem, centralMat0,
    remDeltaLeftVec, baseDeltaVec, leftSlowQuot, bufferThresholdLeft_def, mat3Op_apply_zero,
    mat3Op_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  fun_prop (disch := assumption)

/-- **Analytic connection with central-strip confinement**: for every
`0 < a < 1`, along the real-analytic connection parameter curves `(m_fn ε, k_fn ε, τ_fn ε)` from
`exists_analytic_connection_params`, for sufficiently small `ε > 0`, the central-zone trajectory
starting at `leftSwitchingPoint` stays inside the central strip `[ρ, μ]` across `[0, τ_fn ε]` and
hits `rightSwitchingPoint` at `τ_fn ε`; when `a < 4 / (π + 4)`, both lateral regions also admit
complex-conjugate focus factorizations directly at `lamL = leftSlowEigFn (m_fn ε) ε` and
`lamR = rightSlowEigFn (k_fn ε) ε`. -/
theorem exists_analytic_connection_strip {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ m_fn k_fn τ_fn : ℝ → ℝ,
      ContDiffAt ℝ ω m_fn 0 ∧ ContDiffAt ℝ ω k_fn 0 ∧ ContDiffAt ℝ ω τ_fn 0 ∧
      m_fn 0 = a * Real.pi / (2 * (1 - a)) ∧
      k_fn 0 = a * Real.pi / (2 * (1 - a)) ∧
      τ_fn 0 = Real.pi ∧
      (∀ᶠ ε in 𝓝 0, rescaledConnMap a (m_fn ε) (k_fn ε) (τ_fn ε) ε = 0) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        let ρ := bufferThresholdLeft (k_fn ε) ε
        let μ := bufferThresholdRight (m_fn ε) ε
        let n := bufferCentralIntercept (m_fn ε) (k_fn ε) ε
        let lamL := leftSlowEigFn (m_fn ε) ε
        let lamR := rightSlowEigFn (k_fn ε) ε
        0 < m_fn ε ∧ 0 < k_fn ε ∧ 0 < τ_fn ε ∧
        lamL < 0 ∧ lamR < 0 ∧ ρ < 0 ∧ 0 < μ ∧ μ < a ∧
        bufferCharPoly (-m_fn ε) ε lamL = 0 ∧ bufferCharPoly (k_fn ε) ε lamR = 0 ∧
        centralSol n a ε (τ_fn ε) (leftSwitchingPoint (m_fn ε) ρ a lamL ε) =
          rightSwitchingPoint (k_fn ε) μ a lamR ε ∧
        (∀ s ∈ Icc 0 (τ_fn ε),
          (centralSol n a ε s (leftSwitchingPoint (m_fn ε) ρ a lamL ε)) 0 ∈ Icc ρ μ) ∧
        (a < 4 / (Real.pi + 4) →
          m_fn ε < 2 ∧ k_fn ε < 2 ∧
          (∃ αL βL : ℝ, αL < 0 ∧ 0 < βL ∧ -m_fn ε < lamL ∧ 0 < lamL * αL ∧
            ∀ lam : ℝ, bufferCharPoly (-m_fn ε) ε lam =
              -(lam - lamL) * ((lam - αL) ^ 2 + βL ^ 2)) ∧
          (∃ αR βR : ℝ, 0 < αR ∧ 0 < βR ∧ lamR * αR < 0 ∧
            ∀ lam : ℝ, bufferCharPoly (k_fn ε) ε lam =
              -(lam - lamR) * ((lam - αR) ^ 2 + βR ^ 2)))) := by
  obtain ⟨m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0,
      hm_lim, hk_lim, hτ_lim, _, _, hev_F, hev_ne, hpos_ev, hfocus_ev⟩ :=
    exists_analytic_connection_params ha0.ne' ha1.ne
  refine ⟨m_fn, k_fn, τ_fn, hm_cd, hk_cd, hτ_cd, hm0, hk0, hτ0, hev_F, ?_⟩
  let m₀ := a * Real.pi / (2 * (1 - a))
  have hm₀_pos : 0 < m₀ := div_pos (mul_pos ha0 Real.pi_pos) (mul_pos two_pos (sub_pos.mpr ha1))
  set δ := min (1 / 2) (1 / (2 * (m₀ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hcoeff_base : ∀ s ∈ Icc 0 (Real.pi + δ),
      a / 2 < centralStripDerivCoeff a m₀ m₀ s 0 := fun s hs ↦ by
    rw [centralStripDerivCoeff_zero_eps]
    rcases le_or_gt s Real.pi with hle | hgt
    · have := mul_nonneg (mul_pos ha0 hm₀_pos).le (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hle)
      linarith
    · have hsin : -δ ≤ Real.sin s := by
        have h1 := Real.sin_le (sub_pos.mpr hgt).le; rw [Real.sin_sub_pi] at h1; linarith [hs.2]
      have hm₀δ : m₀ * δ < 1 / 2 :=
        calc m₀ * δ ≤ m₀ * (1 / (2 * (m₀ + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hm₀_pos.le
          _ = m₀ / (2 * (m₀ + 1)) := by ring
          _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have h1 := mul_le_mul_of_nonneg_left hsin (mul_pos ha0 hm₀_pos).le
      nlinarith [mul_lt_mul_of_pos_left hm₀δ ha0]
  let G : (ℝ × ℝ × ℝ) × ℝ → ℝ :=
    fun p ↦ centralStripDerivCoeff a p.1.2.1 p.1.2.2 p.2 p.1.1
  have hnhds : ∀ s ∈ Icc 0 (Real.pi + δ), ∃ U ∈ 𝓝 (0, m₀, m₀), ∃ V : Set ℝ,
      IsOpen V ∧ s ∈ V ∧ ∀ p ∈ U, ∀ r ∈ V, a / 4 < G (p, r) := fun s hs ↦ by
    have hlt : a / 4 < G ((0, m₀, m₀), s) := by
      have hb := hcoeff_base s hs; change centralStripDerivCoeff a m₀ m₀ s 0 > a / 2 at hb; linarith
    have hmp := (continuousAt_centralStripDerivCoeff a m₀ s).tendsto (Ioi_mem_nhds hlt)
    rw [nhds_prod_eq, Filter.mem_map, Filter.mem_prod_iff] at hmp
    rcases hmp with ⟨U, hU, V', hV', hsub⟩
    obtain ⟨V, hVs, hVo, hsV⟩ := mem_nhds_iff.mp hV'
    exact ⟨U, hU, V, hVo, hsV, fun p hp r hr ↦ hsub ⟨hp, hVs hr⟩⟩
  classical
  choose U_s hU_s V_s hV_open hsV_s hG_s using hnhds
  let cover : ℝ → Set ℝ := fun s ↦ if h : s ∈ Icc 0 (Real.pi + δ) then V_s s h else ∅
  have hcov_open : ∀ s, IsOpen (cover s) := fun s ↦ by
    dsimp [cover]; split_ifs with h; exacts [hV_open s h, isOpen_empty]
  have hcov_sub : Icc 0 (Real.pi + δ) ⊆ ⋃ s ∈ Icc 0 (Real.pi + δ), cover s := fun s hs ↦
    mem_iUnion₂.mpr ⟨s, hs, by dsimp [cover]; simp only [hs, ↓reduceDIte]; exact hsV_s s hs⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun s _ ↦ hcov_open s) hcov_sub
  let U : Set (ℝ × ℝ × ℝ) := ⋂ s ∈ t, if h : s ∈ Icc 0 (Real.pi + δ) then U_s s h else univ
  have hU_mem : U ∈ 𝓝 (0, m₀, m₀) := (Filter.biInter_mem ht_fin).mpr fun s _ ↦ by
    split_ifs with h; exacts [hU_s s h, Filter.univ_mem]
  have hG_unif : ∀ p ∈ U, ∀ r ∈ Icc 0 (Real.pi + δ), 0 < G (p, r) := fun p hp r hr ↦ by
    obtain ⟨s, hst, hrs⟩ := mem_iUnion₂.mp (ht_cov hr)
    have hsm : s ∈ Icc 0 (Real.pi + δ) := ht_sub hst
    have hp_s : p ∈ U_s s hsm := by
      have hp' := mem_iInter₂.mp hp s hst; simp only [hsm, ↓reduceDIte] at hp'; exact hp'
    have hr_s : r ∈ V_s s hsm := by
      dsimp only [cover] at hrs; simp only [hsm, ↓reduceDIte] at hrs; exact hrs
    exact lt_trans (by positivity) (hG_s s hsm p hp_s r hr_s)
  have hfocus_cond : ∀ᶠ ε in 𝓝[>] 0, a < 4 / (Real.pi + 4) →
      m_fn ε < 2 ∧ k_fn ε < 2 ∧
      (∃ αL βL : ℝ, αL < 0 ∧ 0 < βL ∧ -m_fn ε < leftSlowEigFn (m_fn ε) ε ∧
        0 < leftSlowEigFn (m_fn ε) ε * αL ∧
        ∀ lam : ℝ, bufferCharPoly (-m_fn ε) ε lam =
          -(lam - leftSlowEigFn (m_fn ε) ε) * ((lam - αL) ^ 2 + βL ^ 2)) ∧
      (∃ αR βR : ℝ, 0 < αR ∧ 0 < βR ∧ rightSlowEigFn (k_fn ε) ε * αR < 0 ∧
        ∀ lam : ℝ, bufferCharPoly (k_fn ε) ε lam =
          -(lam - rightSlowEigFn (k_fn ε) ε) * ((lam - αR) ^ 2 + βR ^ 2)) := by
    by_cases ha4 : a < 4 / (Real.pi + 4)
    · filter_upwards [hfocus_ev ha0 ha4,
        hev_ne.filter_mono (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)] with ε hf ⟨hL, hR, _⟩ _
      rcases hf with ⟨_, _, hm2, hk2, _, _, _, _, ⟨lamL, αL, βL, _, hαL, hβL, hgt, hLA, hfacL⟩,
        ⟨lamR, αR, βR, _, hαR, hβR, hRA, hfacR⟩⟩
      obtain rfl := (bufferCharPoly_eq_real_root_of_vieta hβL.ne' hfacL hL).symm
      obtain rfl := (bufferCharPoly_eq_real_root_of_vieta hβR.ne' hfacR hR).symm
      exact ⟨hm2, hk2, ⟨αL, βL, hαL, hβL, hgt, hLA, hfacL⟩, ⟨αR, βR, hαR, hβR, hRA, hfacR⟩⟩
    · exact Eventually.of_forall fun _ h ↦ absurd h ha4
  filter_upwards [hpos_ev ha0 ha1,
    hev_ne.filter_mono (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h),
    ((tendsto_id.prodMk_nhds (hm_lim.prodMk_nhds hk_lim)).eventually hU_mem).filter_mono
      nhdsWithin_le_nhds,
    ((hτ_lim.eventually (Iio_mem_nhds (show Real.pi < Real.pi + δ by linarith))).mono
      fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds,
    ((hm_lim.prodMk_nhds tendsto_id).eventually
      (eventually_leftSlowQuot_ne_zero m₀)).filter_mono nhdsWithin_le_nhds,
    hfocus_cond, self_mem_nhdsWithin] with
    ε ⟨hm, hk, hτ, hlamL_neg, hlamR_neg, hρ, hμ, hμa⟩ ⟨hcharL, hcharR, hconn⟩
    hU_ε hτ_le hqL hfc hε_pos
  refine ⟨hm, hk, hτ, hlamL_neg, hlamR_neg, hρ, hμ, hμa, hcharL, hcharR, hconn, ?_, hfc⟩
  set n := bufferCentralIntercept (m_fn ε) (k_fn ε) ε
  set pL := leftSwitchingPoint (m_fn ε) (bufferThresholdLeft (k_fn ε) ε) a
    (leftSlowEigFn (m_fn ε) ε) ε
  set pR := rightSwitchingPoint (k_fn ε) (bufferThresholdRight (m_fn ε) ε) a
    (rightSlowEigFn (k_fn ε) ε) ε
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ (centralSol n a ε r pL) 0)
      (ε * centralStripDerivCoeff a (m_fn ε) (k_fn ε) s ε) s :=
    fun s ↦ hasDerivAt_centralSol_zero_rescaled (ne_of_gt hε_pos) hcharL hqL s
  have hmono : StrictMonoOn (fun r ↦ (centralSol n a ε r pL) 0) (Icc 0 (τ_fn ε)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (τ_fn ε))
      (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt).continuousOn
      fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hderiv s).deriv]
        change (ε, m_fn ε, k_fn ε) ∈ U at hU_ε
        exact mul_pos hε_pos (hG_unif _ hU_ε s ⟨hs.1.le, hs.2.le.trans hτ_le⟩)
  have h0_eq : (centralSol n a ε 0 pL) 0 = bufferThresholdLeft (k_fn ε) ε := by
    rw [centralSol_zero]; dsimp only [pL]; rw [leftSwitchingPoint_eq_toLp]; rfl
  have hτ_eq : (centralSol n a ε (τ_fn ε) pL) 0 = bufferThresholdRight (m_fn ε) ε := by
    rw [hconn]; dsimp only [pR]; rw [rightSwitchingPoint_eq_toLp]; rfl
  exact fun s hs ↦ ⟨h0_eq ▸ hmono.monotoneOn ⟨le_rfl, hτ.le⟩ hs hs.1,
    hτ_eq ▸ hmono.monotoneOn hs ⟨hτ.le, le_rfl⟩ hs.2⟩

end Papers.arxiv_2111_12416
