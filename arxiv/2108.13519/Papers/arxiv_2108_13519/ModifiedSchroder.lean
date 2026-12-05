module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Infinite Compositions
   and Complex Dynamics; Generalizing Schr\"{o}der and Abel Functions", arXiv:2108.13519,
   https://arxiv.org/abs/2108.13519. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13519.InfiniteComposition
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Modified Schröder Theorem and Local Abel Change of Variables

This module formalizes Section 2 of Nixon (`arXiv:2108.13519`) following Theorem 2.1:
given holomorphic self-maps $f : \mathbb{D} \to \mathbb{D}$ and $p : \mathbb{D} \to \mathbb{D}$ with
$p(0) = 0$, the infinite right-composition
$$P_\lambda(w) = \Omega_{j=1}^\infty p(\lambda^j w) f(z) \bullet z
  = \lim_{n \to \infty} p(\lambda w) f(p(\lambda^2 w) f(\dots p(\lambda^n w) f(0)))$$
converges uniformly on compact polydisks in $\mathbb{D}$ to a holomorphic map
$(\lambda, w) \mapsto P_\lambda(w) \in \mathbb{D}$ satisfying the modified Schröder functional
equation $P_\lambda(w / \lambda) = p(w) f(P_\lambda(w))$ (Theorem 2.2), its
differentiated chain-rule identity and infinite-composition derivative representation, and the
logarithmic change of variables $w = \lambda^{-s}$ to the local modified Abel equation
$F_\lambda(s + 1) = u(s) f(F_\lambda(s))$ under standard Lean axioms.

## Main declarations

* `schroderTerm`: step map $H_j((\lambda, w), z) = p(\lambda^{j+1} w) f(z)$.
* `modifiedSchroder`: limit $P_\lambda(w) = \Omega_{j=1}^\infty p(\lambda^j w) f(z) \bullet 0$.
* `modifiedSchroder_tendstoUniformlyOn_and_differentiableOn`: Theorem 2.2,
  establishing uniform convergence on compact subsets, joint and slice holomorphy on $\mathbb{D}$,
  disk invariance, and the functional equations
  $P_\lambda(w) = p(\lambda w) f(P_\lambda(\lambda w))$
  and $P_\lambda(w / \lambda) = p(w) f(P_\lambda(w))$.
* `deriv_modifiedSchroder_div_eq`: differentiated functional equation for $P'_\lambda(w / \lambda)$.
* `modifiedSchroderDerivTerm`, `modifiedSchroderDerivTerm_tendstoLocallyUniformlyOn`,
  `deriv_modifiedSchroder_eq_omegaCompLimit`: infinite right-composition representation of
  $P'_\lambda(w)$ on $\mathbb{D} \times \mathbb{D}$.
* `modifiedSchroderDerivTerm_literal_counterexample`: genuine-carrier counterexample refuting the
  literal line-170 formula with an extra $\lambda^j$ factor on the second summand.
* `localAbelFromSchroder`, `localAbelWeight`, `localAbelHalfPlane`: logarithmic change of variables
  $F_\lambda(s) = P_\lambda(\exp(-s \log \lambda))$ and $u(s) = p(\exp(-s \log \lambda))$.
* `localAbelFromSchroder_halfPlane`: holomorphy and functional equation on the rotated half-plane
  $\{s \in \mathbb{C} \mid \mathrm{Re}(-s \log \lambda) < 0\}$ for any $0 < \|\lambda\| < 1$.
* `localAbelFromSchroder_re_lt_zero`: specialization to
  $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$ for positive real multipliers $\lambda \in (0, 1)$.
* `localAbelFromSchroder_counterexample_re_lt_zero`: genuine-carrier counterexample at
  $\lambda = -1/2$ showing that for non-positive-real multipliers $0 < \|\lambda\| < 1$,
  $F_\lambda$ need not extend holomorphically to $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$.

## Source correspondence

* `main.tex`, Section 2, lines 88–184: geometric summability on
  $\mathbb{D}_\rho$ (lines 113–117), Theorem 2.2 (`\label{thmSCH}`, lines 137–149), differentiated
  functional equation (lines 163–165), infinite-composition representation of $P'_\lambda(w)$
  (line 170), and local Abel change of variables (lines 177–184).

## Formalization Notes

* In Section 2, line 170 of `arXiv:2108.13519`, the infinite-composition formula for $P'_\lambda(w)$
  is written with $\lambda^j$ multiplying both summands,
  $\lambda^j p'(\lambda^j w) f(P_\lambda(\lambda^j w)) + \lambda^j p(\lambda^j w)
  f'(P_\lambda(\lambda^j w)) z$. Differentiating $P_\lambda(\lambda^k w) = p(\lambda^{k+1} w)
  f(P_\lambda(\lambda^{k+1} w))$ and setting $Q_k(w) = \lambda^k P'_\lambda(\lambda^k w)$ yields
  $Q_{j-1}(w) = \lambda^j p'(\lambda^j w) f(P_\lambda(\lambda^j w)) + p(\lambda^j w)
  f'(P_\lambda(\lambda^j w)) Q_j(w)$ without the extra $\lambda^j$ factor on the second summand
  (still summable since $p(0) = 0$ implies $|p(\lambda^j w)| \le |\lambda^j w|$ by the Schwarz
  lemma). For $p(w) = w$, $f(z) = (1 + z) / 2$, and $\lambda = 1 / 2$, the literal line-170
  infinite composition has derivative $3 / 64$ at $w = 0$ whereas $P''_\lambda(0) = 1 / 16$
  (`modifiedSchroderDerivTerm_literal_counterexample`). The sharp corrected formula is proved in
  `deriv_modifiedSchroder_eq_omegaCompLimit`.
* In Section 2, lines 177–181 of `arXiv:2108.13519`, after constructing $P_\lambda(w)$ for complex
  $\lambda \in \mathbb{D}$ ($0 < |\lambda| < 1$), the change of variables
  $w = \lambda^{-s} = \exp(-s \log \lambda)$ is stated to yield a function $F_\lambda(s)$
  holomorphic on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$. Since
  $|\exp(-s \log \lambda)| = \exp(-\mathrm{Re}(s) \ln |\lambda| + \mathrm{Im}(s) \arg \lambda)$,
  the condition $\exp(-s \log \lambda) \in \mathbb{D}$ defines the rotated open half-plane
  $\{s \in \mathbb{C} \mid \mathrm{Re}(-s \log \lambda) < 0\}$, which coincides with
  $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$ when $\lambda \in (0, 1)$ is positive real
  ($\arg \lambda = 0$). Both sharp repairs (`localAbelFromSchroder_halfPlane` and
  `localAbelFromSchroder_re_lt_zero`) and a genuine-carrier counterexample at $\lambda = -1/2$
  (`localAbelFromSchroder_counterexample_re_lt_zero`) are formalized below.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2108_13519

/-- Step map $H_j((\lambda, w), z) = p(\lambda^{j+1} w) f(z)$ of the modified Schröder infinite
right-composition (indexed from `j = 0` so `j + 1` ranges over `1, 2, ...`). -/
def schroderTerm (p f : ℂ → ℂ) (j : ℕ) (lw : ℂ × ℂ) (z : ℂ) : ℂ :=
  p (lw.1 ^ (j + 1) * lw.2) * f z

theorem schroderTerm_def (p f : ℂ → ℂ) :
    schroderTerm p f = fun j lw z ↦ p (lw.1 ^ (j + 1) * lw.2) * f z := by
  rfl

@[simp]
theorem schroderTerm_apply (p f : ℂ → ℂ) (j : ℕ) (lw : ℂ × ℂ) (z : ℂ) :
    schroderTerm p f j lw z = p (lw.1 ^ (j + 1) * lw.2) * f z := by
  rfl

/-- Shifting the index `j ↦ j + 1` in `schroderTerm` replaces `lw.2` by `lw.1 * lw.2`. -/
theorem schroderTerm_succ (p f : ℂ → ℂ) (j : ℕ) (lw : ℂ × ℂ) (z : ℂ) :
    schroderTerm p f (j + 1) lw z = schroderTerm p f j (lw.1, lw.1 * lw.2) z := by
  simp only [schroderTerm_apply, pow_succ, mul_assoc]

/-- Modified Schröder function
$P_\lambda(w) = \Omega_{j=1}^\infty p(\lambda^j w) f(z) \bullet 0$. -/
noncomputable def modifiedSchroder (p f : ℂ → ℂ) (lam w : ℂ) : ℂ :=
  omegaCompLimit (schroderTerm p f) (lam, w) 0

theorem modifiedSchroder_def (p f : ℂ → ℂ) (lam w : ℂ) :
    modifiedSchroder p f lam w = omegaCompLimit (schroderTerm p f) (lam, w) 0 := by
  rfl

/-- Base-point identity $P_\lambda(0) = 0$ when $p(0) = 0$. -/
theorem modifiedSchroder_zero_right {p f : ℂ → ℂ} (hp₀ : p 0 = 0) (lam : ℂ) :
    modifiedSchroder p f lam 0 = 0 := by
  rw [modifiedSchroder_def, omegaCompLimit_def]
  have hconst : ∀ n : ℕ, omegaCompParam (schroderTerm p f) n (lam, 0) 0 = 0 := fun n ↦ by
    cases n with | zero => simp | succ m => simp [hp₀]
  simp_rw [hconst]; exact tendsto_const_nhds.limUnder_eq

/-- Multiplier-zero identity $P_0(w) = 0$ when $p(0) = 0$. -/
theorem modifiedSchroder_zero_left {p f : ℂ → ℂ} (hp₀ : p 0 = 0) (w : ℂ) :
    modifiedSchroder p f 0 w = 0 := by
  rw [modifiedSchroder_def, omegaCompLimit_def]
  have hconst : ∀ n : ℕ, omegaCompParam (schroderTerm p f) n (0, w) 0 = 0 := fun n ↦ by
    cases n with | zero => simp | succ m => simp [hp₀]
  simp_rw [hconst]; exact tendsto_const_nhds.limUnder_eq

private lemma pow_succ_mul_mem_ball {lam w : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (j : ℕ) : lam ^ (j + 1) * w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hlam hw ⊢; rw [norm_mul, norm_pow]
  exact (mul_lt_mul'' (pow_lt_one₀ (norm_nonneg lam) hlam (Nat.succ_ne_zero j)) hw
    (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans_eq (one_mul 1)

/-- Joint holomorphy of `(lw, z) ↦ schroderTerm p f j lw z` on `(𝔻 × 𝔻) × 𝔻`. -/
theorem schroderTerm_differentiableOn {p f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1)) (j : ℕ) :
    DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ schroderTerm p f j q.1 q.2)
      ((ball 0 1 ×ˢ ball 0 1) ×ˢ ball 0 1) := by
  let U : Set ((ℂ × ℂ) × ℂ) := (ball 0 1 ×ˢ ball 0 1) ×ˢ ball 0 1
  have h1 : DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1) U :=
    differentiableOn_fst.comp differentiableOn_fst fun _ hq ↦ hq.1
  have h2 : DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ q.1.2) U :=
    differentiableOn_snd.comp differentiableOn_fst fun _ hq ↦ hq.1
  have harg_diff := (h1.pow (j + 1)).mul h2
  have harg_maps : MapsTo (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1 ^ (j + 1) * q.1.2) U (ball 0 1) :=
    fun q hq ↦ pow_succ_mul_mem_ball hq.1.1 hq.1.2 j
  exact (hp_diff.comp harg_diff harg_maps).mul (hf_diff.comp differentiableOn_snd fun _ hq ↦ hq.2)

/-- Disk invariance of `schroderTerm p f j` on `(𝔻 × 𝔻) × 𝔻`. -/
theorem schroderTerm_mapsTo {p f : ℂ → ℂ}
    (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_maps : MapsTo p (ball 0 1) (ball 0 1)) (j : ℕ) :
    MapsTo (fun q : (ℂ × ℂ) × ℂ ↦ schroderTerm p f j q.1 q.2)
      ((ball 0 1 ×ˢ ball 0 1) ×ˢ ball 0 1) (ball 0 1) := fun q hq ↦ by
  have hp_mem := mem_ball_zero_iff.mp (hp_maps (pow_succ_mul_mem_ball hq.1.1 hq.1.2 j))
  have hf_mem := mem_ball_zero_iff.mp (hf_maps hq.2)
  dsimp only; rw [mem_ball_zero_iff, schroderTerm_apply, norm_mul]
  exact (mul_lt_mul'' hp_mem hf_mem (norm_nonneg _) (norm_nonneg _)).trans_eq (one_mul 1)

/-- Schwarz-lemma geometric bound $\|p(\lambda^{j+1} w) f(z)\| \le \rho^{j+2}$ on
$\overline{\mathbb{D}}_\rho \times \overline{\mathbb{D}}_\rho \times \mathbb{D}$. -/
theorem schroderTerm_norm_le_pow {p f : ℂ → ℂ}
    (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1))
    (hp_maps : MapsTo p (ball 0 1) (ball 0 1))
    (hp₀ : p 0 = 0) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (j : ℕ)
    {lam w z : ℂ} (hlam : lam ∈ closedBall 0 ρ) (hw : w ∈ closedBall 0 ρ)
    (hz : z ∈ ball 0 1) :
    ‖schroderTerm p f j (lam, w) z‖ ≤ ρ ^ (j + 2) := by
  rw [mem_closedBall_zero_iff] at hlam hw
  have harg_le : ‖lam ^ (j + 1) * w‖ ≤ ρ ^ (j + 2) := by
    rw [norm_mul, norm_pow, show j + 2 = (j + 1) + 1 by omega, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlam (j + 1)) hw (norm_nonneg _)
      (pow_nonneg hρ₀ (j + 1))
  have hp_le : ‖p (lam ^ (j + 1) * w)‖ ≤ ‖lam ^ (j + 1) * w‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hp_diff (hp_maps.mono_right ball_subset_closedBall)
      hp₀ (harg_le.trans_lt (pow_lt_one₀ hρ₀ hρ₁ (by omega)))
  have hf_le : ‖f z‖ ≤ 1 := (mem_ball_zero_iff.mp (hf_maps hz)).le
  rw [schroderTerm_apply, norm_mul]
  exact (mul_le_mul (hp_le.trans harg_le) hf_le (norm_nonneg _) (pow_nonneg hρ₀ _)).trans_eq
    (mul_one _)

/-- Summability of the geometric majorant $\sum_{j=0}^\infty \rho^{j+2}$ for $0 \le \rho < 1$. -/
theorem summable_schroderTerm_bound {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun j : ℕ ↦ ρ ^ (j + 2)) :=
  ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (ρ ^ 2)).congr fun _ ↦ by ring

/-- Uniform convergence of finite modified Schröder compositions on
$(\overline{\mathbb{D}}_\rho \times \overline{\mathbb{D}}_\rho) \times N$ for any $0 \le \rho < 1$
and compact $N \subseteq \mathbb{D}$, together with disk membership and the outer shift equation. -/
theorem modifiedSchroder_closedBall_properties {p f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1))
    (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1))
    (hp_maps : MapsTo p (ball 0 1) (ball 0 1))
    (hp₀ : p 0 = 0) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∀ N ⊆ ball 0 1, IsCompact N →
      TendstoUniformlyOn
        (fun n (q : (ℂ × ℂ) × ℂ) ↦ omegaCompParam (schroderTerm p f) n q.1 q.2)
        (fun q ↦ modifiedSchroder p f q.1.1 q.1.2) atTop
        ((closedBall 0 ρ ×ˢ closedBall 0 ρ) ×ˢ N)) ∧
    (∀ lw ∈ closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ,
      modifiedSchroder p f lw.1 lw.2 ∈ ball 0 1) ∧
    (∀ lw ∈ closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ,
      modifiedSchroder p f lw.1 lw.2 =
        p (lw.1 * lw.2) * f (modifiedSchroder p f lw.1 (lw.1 * lw.2))) := by
  let S : Set (ℂ × ℂ) := closedBall 0 ρ ×ˢ closedBall 0 ρ
  have hS_sub : S ⊆ ball 0 1 ×ˢ ball 0 1 :=
    prod_mono (closedBall_subset_ball hρ₁) (closedBall_subset_ball hρ₁)
  obtain ⟨hunif, hmem, hshift⟩ := infiniteComposition_tendstoUniformlyOn_of_relCompact
    isOpen_ball (mem_ball_self zero_lt_one)
    (fun j ↦ (schroderTerm_differentiableOn hf_diff hp_diff j).mono (prod_mono_left hS_sub))
    (fun j ↦ (schroderTerm_mapsTo hf_maps hp_maps j).mono_left (prod_mono_left hS_sub))
    (fun N hN_sub _ ↦ ⟨fun j ↦ ρ ^ (j + 2), summable_schroderTerm_bound hρ₀ hρ₁,
      fun j lw hlw z hz ↦ by
        rw [sub_zero]
        exact schroderTerm_norm_le_pow hf_maps hp_diff hp_maps hp₀ hρ₀ hρ₁ j
          hlw.1 hlw.2 (hN_sub hz)⟩)
    (fun j K hK_sub _ ↦ ⟨closedBall 0 (ρ ^ 2),
      closedBall_subset_ball (pow_lt_one₀ hρ₀ hρ₁ (by norm_num)), isCompact_closedBall 0 (ρ ^ 2),
      fun lw hlw z hz ↦ mem_closedBall_zero_iff.mpr
        ((schroderTerm_norm_le_pow hf_maps hp_diff hp_maps hp₀ hρ₀ hρ₁ j hlw.1 hlw.2
          (hK_sub hz)).trans (pow_le_pow_of_le_one hρ₀ hρ₁.le (by omega)))⟩)
  refine ⟨hunif, hmem, fun lw hlw ↦ ?_⟩
  have htail_eq : omegaCompLimit (fun j ↦ schroderTerm p f (j + 1)) lw 0 =
      modifiedSchroder p f lw.1 (lw.1 * lw.2) := by
    rw [modifiedSchroder_def, omegaCompLimit_def, omegaCompLimit_def]
    simp_rw [omegaCompParam_def, schroderTerm_succ]
  have h0_eq := hshift lw hlw
  rw [← modifiedSchroder_def, htail_eq] at h0_eq
  simpa [schroderTerm_apply] using h0_eq

private lemma exists_radius_mem_ball_prod {lam w : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (lam, w) ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ := by
  rw [mem_ball_zero_iff] at hlam hw
  set m : ℝ := max ‖lam‖ ‖w‖
  have hm_nn : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
  have hm_lt : m < 1 := max_lt hlam hw
  refine ⟨(m + 1) / 2, by linarith, by linarith,
    mem_ball_zero_iff.mpr (by linarith [le_max_left ‖lam‖ ‖w‖]),
    mem_ball_zero_iff.mpr (by linarith [le_max_right ‖lam‖ ‖w‖])⟩

/-- For holomorphic self-maps $f, p : \mathbb{D} \to \mathbb{D}$ with $p(0) = 0$, the finite
right-compositions of `schroderTerm p f` converge uniformly on
$(\mathbb{D}_\rho \times \mathbb{D}_\rho) \times N$ for every $0 < \rho < 1$ and compact
$N \subseteq \mathbb{D}$ to $P_\lambda(w) = \mathrm{modifiedSchroder}\ p\ f\ \lambda\ w$, which is
jointly holomorphic on $\mathbb{D} \times \mathbb{D}$, holomorphic in $w \in \mathbb{D}$ and
$\mathbb{D}$-valued for each $\lambda \in \mathbb{D}$, and satisfies both
$P_\lambda(w) = p(\lambda w) f(P_\lambda(\lambda w))$ for $\lambda, w \in \mathbb{D}$ and
$P_\lambda(w / \lambda) = p(w) f(P_\lambda(w))$ whenever $\lambda \in \mathbb{D} \setminus \{0\}$
and $w / \lambda \in \mathbb{D}$. -/
theorem modifiedSchroder_tendstoUniformlyOn_and_differentiableOn {p f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1))
    (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1))
    (hp_maps : MapsTo p (ball 0 1) (ball 0 1))
    (hp₀ : p 0 = 0) :
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ N ⊆ ball 0 1, IsCompact N →
      TendstoUniformlyOn
        (fun n (q : (ℂ × ℂ) × ℂ) ↦ omegaCompParam (schroderTerm p f) n q.1 q.2)
        (fun q ↦ modifiedSchroder p f q.1.1 q.1.2) atTop
        ((ball 0 ρ ×ˢ ball 0 ρ) ×ˢ N)) ∧
    DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ modifiedSchroder p f q.1 q.2)
      (ball 0 1 ×ˢ ball 0 1) ∧
    (∀ lam ∈ ball 0 1, DifferentiableOn ℂ (modifiedSchroder p f lam) (ball 0 1)) ∧
    (∀ lam ∈ ball 0 1, MapsTo (modifiedSchroder p f lam) (ball 0 1) (ball 0 1)) ∧
    (∀ lam ∈ ball 0 1, ∀ w ∈ ball 0 1,
      modifiedSchroder p f lam w = p (lam * w) * f (modifiedSchroder p f lam (lam * w))) ∧
    (∀ lam ∈ ball 0 1, lam ≠ 0 → ∀ w : ℂ, w / lam ∈ ball 0 1 →
      modifiedSchroder p f lam (w / lam) = p w * f (modifiedSchroder p f lam w)) := by
  have hunif_ball : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ N ⊆ ball 0 1, IsCompact N →
      TendstoUniformlyOn
        (fun n (q : (ℂ × ℂ) × ℂ) ↦ omegaCompParam (schroderTerm p f) n q.1 q.2)
        (fun q ↦ modifiedSchroder p f q.1.1 q.1.2) atTop
        ((ball 0 ρ ×ˢ ball 0 ρ) ×ˢ N) := fun ρ hρ₀ hρ₁ N hN_sub hN_comp ↦
    ((modifiedSchroder_closedBall_properties hf_diff hf_maps hp_diff hp_maps hp₀ hρ₀.le hρ₁).1
      N hN_sub hN_comp).mono
      (prod_mono_left (prod_mono ball_subset_closedBall ball_subset_closedBall))
  have hdiff_prod : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ modifiedSchroder p f q.1 q.2)
      (ball 0 1 ×ˢ ball 0 1) := fun q hq ↦ by
    obtain ⟨ρ, hρ₀, hρ₁, hq_ρ⟩ := exists_radius_mem_ball_prod hq.1 hq.2
    let S : Set (ℂ × ℂ) := ball 0 ρ ×ˢ ball 0 ρ
    have hS_open : IsOpen S := isOpen_ball.prod isOpen_ball
    have hS_sub : S ⊆ ball 0 1 ×ˢ ball 0 1 := prod_mono (ball_subset_ball hρ₁.le)
      (ball_subset_ball hρ₁.le)
    have hdiff_S := (infiniteComposition_tendstoLocallyUniformlyOn_and_differentiableOn
      hS_open isOpen_ball (mem_ball_self zero_lt_one)
      (fun j ↦ (schroderTerm_differentiableOn hf_diff hp_diff j).mono (prod_mono_left hS_sub))
      (fun j ↦ (schroderTerm_mapsTo hf_maps hp_maps j).mono_left (prod_mono_left hS_sub))
      (fun N hN_sub _ ↦ ⟨fun j ↦ ρ ^ (j + 2), summable_schroderTerm_bound hρ₀.le hρ₁,
        fun j lw hlw z hz ↦ by
          rw [sub_zero]
          exact schroderTerm_norm_le_pow hf_maps hp_diff hp_maps hp₀ hρ₀.le hρ₁ j
            (ball_subset_closedBall hlw.1) (ball_subset_closedBall hlw.2) (hN_sub hz)⟩)).2.2.1
    exact ((hdiff_S q hq_ρ).differentiableAt (hS_open.mem_nhds hq_ρ)).differentiableWithinAt
  have hdiff_slice : ∀ lam ∈ ball 0 1,
      DifferentiableOn ℂ (modifiedSchroder p f lam) (ball 0 1) := fun lam hlam w hw ↦ by
    have hF_at := (hdiff_prod (lam, w) ⟨hlam, hw⟩).differentiableAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hlam, hw⟩)
    exact (hF_at.comp w ((differentiableAt_const lam).prodMk
      differentiableAt_id)).differentiableWithinAt
  have hmaps : ∀ lam ∈ ball 0 1, MapsTo (modifiedSchroder p f lam) (ball 0 1) (ball 0 1) :=
    fun lam hlam w hw ↦ by
      obtain ⟨ρ, hρ₀, hρ₁, hq_ρ⟩ := exists_radius_mem_ball_prod hlam hw
      exact (modifiedSchroder_closedBall_properties hf_diff hf_maps hp_diff hp_maps hp₀
        hρ₀.le hρ₁).2.1 (lam, w) ⟨ball_subset_closedBall hq_ρ.1, ball_subset_closedBall hq_ρ.2⟩
  have hfeq_mul : ∀ lam ∈ ball 0 1, ∀ w ∈ ball 0 1,
      modifiedSchroder p f lam w = p (lam * w) * f (modifiedSchroder p f lam (lam * w)) :=
    fun lam hlam w hw ↦ by
      obtain ⟨ρ, hρ₀, hρ₁, hq_ρ⟩ := exists_radius_mem_ball_prod hlam hw
      exact (modifiedSchroder_closedBall_properties hf_diff hf_maps hp_diff hp_maps hp₀
        hρ₀.le hρ₁).2.2 (lam, w) ⟨ball_subset_closedBall hq_ρ.1, ball_subset_closedBall hq_ρ.2⟩
  exact ⟨hunif_ball, hdiff_prod, hdiff_slice, hmaps, hfeq_mul, fun lam hlam hlam_ne w hw_div ↦ by
    have h := hfeq_mul lam hlam (w / lam) hw_div; rwa [mul_div_cancel₀ w hlam_ne] at h⟩

/-- Differentiated modified Schröder functional equation:
$P'_\lambda(w / \lambda) / \lambda = p'(w) f(P_\lambda(w)) + p(w) f'(P_\lambda(w)) P'_\lambda(w)$
whenever $\lambda \in \mathbb{D} \setminus \{0\}$ and $w / \lambda \in \mathbb{D}$. -/
theorem deriv_modifiedSchroder_div_eq {p f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1))
    (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1))
    (hp_maps : MapsTo p (ball 0 1) (ball 0 1))
    (hp₀ : p 0 = 0) {lam w : ℂ} (hlam : lam ∈ ball 0 1) (hlam_ne : lam ≠ 0)
    (hw_div : w / lam ∈ ball 0 1) :
    deriv (modifiedSchroder p f lam) (w / lam) / lam =
      deriv p w * f (modifiedSchroder p f lam w) +
        p w * deriv f (modifiedSchroder p f lam w) * deriv (modifiedSchroder p f lam) w := by
  obtain ⟨_, _, hdiff_slice, hmaps, _, hfeq_div⟩ :=
    modifiedSchroder_tendstoUniformlyOn_and_differentiableOn hf_diff hf_maps hp_diff hp_maps hp₀
  have hw_mem : w ∈ ball (0 : ℂ) 1 := by
    have hmul : lam * (w / lam) ∈ ball (0 : ℂ) 1 := by
      simpa using pow_succ_mul_mem_ball hlam hw_div 0
    rwa [mul_div_cancel₀ w hlam_ne] at hmul
  have hev : (fun z ↦ modifiedSchroder p f lam (z / lam)) =ᶠ[𝓝 w]
      (fun z ↦ p z * f (modifiedSchroder p f lam z)) :=
    eventually_of_mem ((isOpen_ball.preimage (continuous_id.div_const lam)).mem_nhds hw_div)
      fun z hz ↦ hfeq_div lam hlam hlam_ne z hz
  have hlhs := HasDerivAt.comp (h := fun z ↦ z / lam) w
    ((hdiff_slice lam hlam (w / lam) hw_div).differentiableAt
      (isOpen_ball.mem_nhds hw_div)).hasDerivAt ((hasDerivAt_id' w).div_const lam)
  have hrhs := ((hp_diff w hw_mem).differentiableAt (isOpen_ball.mem_nhds hw_mem)).hasDerivAt.mul
    (((hf_diff _ (hmaps lam hlam hw_mem)).differentiableAt
      (isOpen_ball.mem_nhds (hmaps lam hlam hw_mem))).hasDerivAt.comp w
      ((hdiff_slice lam hlam w hw_mem).differentiableAt (isOpen_ball.mem_nhds hw_mem)).hasDerivAt)
  dsimp only [Function.comp_def] at hlhs hrhs
  linear_combination (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs


/-- Local modified Abel function $F_\lambda(s) = P_\lambda(\exp(-s \log \lambda))$ obtained from
`modifiedSchroder` via the change of variables $w = \lambda^{-s}$. -/
noncomputable def localAbelFromSchroder (p f : ℂ → ℂ) (lam s : ℂ) : ℂ :=
  modifiedSchroder p f lam (Complex.exp (-s * Complex.log lam))

theorem localAbelFromSchroder_def (p f : ℂ → ℂ) (lam s : ℂ) :
    localAbelFromSchroder p f lam s =
      modifiedSchroder p f lam (Complex.exp (-s * Complex.log lam)) := by
  rfl

/-- Local Abel multiplier weight $u(s) = p(\exp(-s \log \lambda))$. -/
noncomputable def localAbelWeight (p : ℂ → ℂ) (lam s : ℂ) : ℂ :=
  p (Complex.exp (-s * Complex.log lam))

theorem localAbelWeight_def (p : ℂ → ℂ) (lam s : ℂ) :
    localAbelWeight p lam s = p (Complex.exp (-s * Complex.log lam)) := by
  rfl

/-- Natural open half-plane $\{s \in \mathbb{C} \mid \mathrm{Re}(-s \log \lambda) < 0\}$ on which
$\exp(-s \log \lambda)$ lies in the unit disk $\mathbb{D}$. -/
def localAbelHalfPlane (lam : ℂ) : Set ℂ :=
  {s : ℂ | (-s * Complex.log lam).re < 0}

theorem localAbelHalfPlane_def (lam : ℂ) :
    localAbelHalfPlane lam = {s : ℂ | (-s * Complex.log lam).re < 0} := by
  rfl

theorem mem_localAbelHalfPlane_iff {lam s : ℂ} :
    s ∈ localAbelHalfPlane lam ↔ (-s * Complex.log lam).re < 0 := by
  rfl

/-- `localAbelHalfPlane lam` is an open subset of `ℂ`. -/
theorem isOpen_localAbelHalfPlane (lam : ℂ) : IsOpen (localAbelHalfPlane lam) :=
  isOpen_lt (Complex.continuous_re.comp ((continuous_id.neg).mul continuous_const)) continuous_const

/-- Exact characterization: $\exp(-s \log \lambda) \in \mathbb{D}$ if and only if
$s \in \mathrm{localAbelHalfPlane}\ \lambda$. -/
theorem exp_neg_mul_log_mem_ball_iff {lam s : ℂ} :
    Complex.exp (-s * Complex.log lam) ∈ ball (0 : ℂ) 1 ↔ s ∈ localAbelHalfPlane lam := by
  rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff, mem_localAbelHalfPlane_iff]

/-- Backward shift invariance: if $0 < \|\lambda\| < 1$ and $s + 1 \in
\mathrm{localAbelHalfPlane}\ \lambda$, then $s \in \mathrm{localAbelHalfPlane}\ \lambda$. -/
theorem mem_localAbelHalfPlane_of_add_one {lam s : ℂ} (hlam₀ : 0 < ‖lam‖) (hlam₁ : ‖lam‖ < 1)
    (hs1 : s + 1 ∈ localAbelHalfPlane lam) :
    s ∈ localAbelHalfPlane lam := by
  rw [mem_localAbelHalfPlane_iff] at hs1 ⊢
  have hlog_neg : Real.log ‖lam‖ < 0 := Real.log_neg hlam₀ hlam₁
  have hre : (-(s + 1) * Complex.log lam).re = (-s * Complex.log lam).re - Real.log ‖lam‖ := by
    rw [show -(s + 1) * Complex.log lam = -s * Complex.log lam - Complex.log lam by ring,
      Complex.sub_re, Complex.log_re]
  linarith

/-- Local Abel change of variables for arbitrary $0 < \|\lambda\| < 1$ on the rotated open
half-plane `localAbelHalfPlane lam`: `exp (-s * log lam)` maps `localAbelHalfPlane lam` into
$\mathbb{D}$, `localAbelFromSchroder p f lam` is holomorphic and $\mathbb{D}$-valued on
`localAbelHalfPlane lam`, and $F_\lambda(s + 1) = u(s) f(F_\lambda(s))$ whenever
$s + 1 \in \mathrm{localAbelHalfPlane}\ \lambda$. -/
theorem localAbelFromSchroder_halfPlane {p f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1))
    (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1))
    (hp_maps : MapsTo p (ball 0 1) (ball 0 1))
    (hp₀ : p 0 = 0) {lam : ℂ} (hlam₀ : 0 < ‖lam‖) (hlam₁ : ‖lam‖ < 1) :
    (∀ s ∈ localAbelHalfPlane lam, Complex.exp (-s * Complex.log lam) ∈ ball 0 1) ∧
    DifferentiableOn ℂ (localAbelFromSchroder p f lam) (localAbelHalfPlane lam) ∧
    MapsTo (localAbelFromSchroder p f lam) (localAbelHalfPlane lam) (ball 0 1) ∧
    (∀ s : ℂ, s + 1 ∈ localAbelHalfPlane lam →
      localAbelFromSchroder p f lam (s + 1) =
        localAbelWeight p lam s * f (localAbelFromSchroder p f lam s)) := by
  obtain ⟨_, _, hdiff_slice, hmaps, _, hfeq_div⟩ :=
    modifiedSchroder_tendstoUniformlyOn_and_differentiableOn hf_diff hf_maps hp_diff hp_maps hp₀
  have hlam_ball : lam ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlam₁
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam₀
  have hexp_maps : MapsTo (fun s : ℂ ↦ Complex.exp (-s * Complex.log lam))
      (localAbelHalfPlane lam) (ball 0 1) := fun _ hs ↦ exp_neg_mul_log_mem_ball_iff.mpr hs
  have hexp_diff : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.exp (-s * Complex.log lam))
      (localAbelHalfPlane lam) :=
    (Complex.differentiable_exp.comp
      (differentiable_id.neg.mul_const (Complex.log lam))).differentiableOn
  refine ⟨hexp_maps,
    ((hdiff_slice lam hlam_ball).comp hexp_diff hexp_maps).congr
      (fun s _ ↦ localAbelFromSchroder_def p f lam s),
    (hmaps lam hlam_ball).comp hexp_maps, fun s hs1 ↦ ?_⟩
  have hexp_shift : Complex.exp (-(s + 1) * Complex.log lam) =
      Complex.exp (-s * Complex.log lam) / lam := by
    rw [show -(s + 1) * Complex.log lam = -s * Complex.log lam - Complex.log lam by ring,
      Complex.exp_sub, Complex.exp_log hlam_ne]
  rw [localAbelFromSchroder_def, localAbelFromSchroder_def, localAbelWeight_def, hexp_shift]
  exact hfeq_div lam hlam_ball hlam_ne _ (hexp_shift ▸ exp_neg_mul_log_mem_ball_iff.mpr hs1)

/-- For a positive real multiplier $\lambda$ ($0 < \mathrm{Re}(\lambda) < 1$ and
$\mathrm{Im}(\lambda) = 0$), `localAbelHalfPlane lam` coincides with the left half-plane
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$. -/
theorem localAbelHalfPlane_eq_re_lt_zero {lam : ℂ} (hre_pos : 0 < lam.re) (him : lam.im = 0)
    (hre_lt : lam.re < 1) :
    localAbelHalfPlane lam = {s : ℂ | s.re < 0} := by
  have hlam_eq : lam = (lam.re : ℂ) := by rw [← Complex.re_add_im lam, him]; simp
  have hnorm : ‖lam‖ = lam.re := by
    nth_rw 1 [hlam_eq]; rw [Complex.norm_real, Real.norm_of_nonneg hre_pos.le]
  have hlog_im : (Complex.log lam).im = 0 := by
    rw [Complex.log_im, hlam_eq, Complex.arg_ofReal_of_nonneg hre_pos.le]
  have hlog_neg : Real.log ‖lam‖ < 0 := by rw [hnorm]; exact Real.log_neg hre_pos hre_lt
  ext s
  rw [mem_localAbelHalfPlane_iff, Set.mem_ofPred, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.log_re, hlog_im, mul_zero, sub_zero]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Local Abel change of variables on the left half-plane
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$ for a positive real multiplier $\lambda$
($0 < \mathrm{Re}(\lambda) < 1$, $\mathrm{Im}(\lambda) = 0$): for $\mathrm{Re}(s) < 0$ we have
$\exp(-s \log \lambda) \in \mathbb{D}$, $F_\lambda$ is holomorphic and $\mathbb{D}$-valued on
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$, and whenever $\mathrm{Re}(s + 1) < 0$,
$F_\lambda(s + 1) = u(s) f(F_\lambda(s))$. -/
theorem localAbelFromSchroder_re_lt_zero {p f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1))
    (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1))
    (hp_maps : MapsTo p (ball 0 1) (ball 0 1))
    (hp₀ : p 0 = 0) {lam : ℂ} (hre_pos : 0 < lam.re) (him : lam.im = 0)
    (hre_lt : lam.re < 1) :
    (∀ s : ℂ, s.re < 0 → Complex.exp (-s * Complex.log lam) ∈ ball 0 1) ∧
    DifferentiableOn ℂ (localAbelFromSchroder p f lam) {s : ℂ | s.re < 0} ∧
    MapsTo (localAbelFromSchroder p f lam) {s : ℂ | s.re < 0} (ball 0 1) ∧
    (∀ s : ℂ, (s + 1).re < 0 →
      localAbelFromSchroder p f lam (s + 1) =
        localAbelWeight p lam s * f (localAbelFromSchroder p f lam s)) := by
  have hlam_eq : lam = (lam.re : ℂ) := by rw [← Complex.re_add_im lam, him]; simp
  have hnorm : ‖lam‖ = lam.re := by
    nth_rw 1 [hlam_eq]; rw [Complex.norm_real, Real.norm_of_nonneg hre_pos.le]
  have hhp := localAbelHalfPlane_eq_re_lt_zero hre_pos him hre_lt
  obtain ⟨h1, h2, h3, h4⟩ := localAbelFromSchroder_halfPlane hf_diff hf_maps hp_diff hp_maps hp₀
    (by linarith) (by linarith)
  rw [hhp] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Counterexample showing that for non-positive-real multipliers $0 < \|\lambda\| < 1$,
`localAbelFromSchroder` need not be holomorphic on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$:
taking $\lambda = -1/2$, $p(w) = w / (4 - 2 w)$, and $f(z) = 1/2$, both $f$ and $p$ are
holomorphic self-maps of $\mathbb{D}$ with $p(0) = 0$, yet (1) $\exp(-s \log \lambda) \notin
\mathbb{D}$ at $s = -1 + i \in \{s \mid \mathrm{Re}(s) < 0\}$, (2) no holomorphic function $G$ on
$\{s \mid \mathrm{Re}(s) < 0\}$ agrees with $F_\lambda(s)$ on the subdomain where
$\exp(-s \log \lambda) \in \mathbb{D}$, and in particular (3) $F_\lambda$ is not holomorphic on
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$. -/
theorem localAbelFromSchroder_counterexample_re_lt_zero :
    ∃ (p f : ℂ → ℂ) (lam : ℂ),
      DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1) ∧
      DifferentiableOn ℂ p (ball 0 1) ∧ MapsTo p (ball 0 1) (ball 0 1) ∧
      p 0 = 0 ∧ 0 < ‖lam‖ ∧ ‖lam‖ < 1 ∧
      (∃ s : ℂ, s.re < 0 ∧ Complex.exp (-s * Complex.log lam) ∉ ball 0 1) ∧
      (¬ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | s.re < 0} ∧
        ∀ s : ℂ, s.re < 0 → Complex.exp (-s * Complex.log lam) ∈ ball 0 1 →
          G s = localAbelFromSchroder p f lam s) ∧
      ¬ DifferentiableOn ℂ (localAbelFromSchroder p f lam) {s : ℂ | s.re < 0} := by
  let p : ℂ → ℂ := fun w ↦ w / (4 - 2 * w)
  let f : ℂ → ℂ := fun _ ↦ (1 : ℂ) / 2
  let lam : ℂ := -(1 : ℂ) / 2
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := differentiableOn_const _
  have hf_maps : MapsTo f (ball 0 1) (ball 0 1) := fun _ _ ↦ by
    rw [mem_ball_zero_iff]; norm_num [f]
  have hden_gt : ∀ w ∈ ball (0 : ℂ) 1, 2 < ‖(4 : ℂ) - 2 * w‖ := fun w hw ↦ by
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    have h2w : ‖2 * w‖ < 2 := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [mem_ball_zero_iff.mp hw]
    linarith [norm_sub_norm_le (4 : ℂ) (2 * w)]
  have hden_ne : ∀ w ∈ ball (0 : ℂ) 1, (4 : ℂ) - 2 * w ≠ 0 :=
    fun w hw ↦ norm_ne_zero_iff.mp (by linarith [hden_gt w hw])
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    differentiableOn_id.div ((differentiableOn_const 4).sub (differentiableOn_id.const_mul 2))
      hden_ne
  have hp_maps : MapsTo p (ball 0 1) (ball 0 1) := fun w hw ↦ by
    have hd := hden_gt w hw
    rw [mem_ball_zero_iff] at hw ⊢; dsimp only [p]
    rw [norm_div, div_lt_one (by linarith)]; linarith
  have hp₀ : p 0 = 0 := by norm_num [p]
  have hlam_norm : ‖lam‖ = 1 / 2 := by norm_num [lam]
  have hlam_pos : 0 < ‖lam‖ := by rw [hlam_norm]; norm_num
  have hlam_lt : ‖lam‖ < 1 := by rw [hlam_norm]; norm_num
  have hlam_ne : lam ≠ 0 := by norm_num [lam]
  have hlog_lam_re : (Complex.log lam).re = -Real.log 2 := by
    rw [Complex.log_re, hlam_norm, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv]
  have hlog_lam_im : (Complex.log lam).im = Real.pi := by
    rw [Complex.log_im, show lam = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.arg_ofReal_of_neg (by norm_num)]
  have hexp_out : ∃ s : ℂ, s.re < 0 ∧ Complex.exp (-s * Complex.log lam) ∉ ball 0 1 := by
    refine ⟨-1 + Complex.I, by simp, ?_⟩
    rw [exp_neg_mul_log_mem_ball_iff, mem_localAbelHalfPlane_iff]
    have hre : (-(-1 + Complex.I) * Complex.log lam).re = Real.pi - Real.log 2 := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, hlog_lam_re, hlog_lam_im]; ring
    have hlog2 : Real.log 2 < 1 := by
      linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
    rw [hre, not_lt]; linarith [Real.pi_gt_three]
  have hP_eval : ∀ w : ℂ, modifiedSchroder p f lam w = p (lam * w) * (1 / 2) := fun w ↦ by
    rw [modifiedSchroder_def, omegaCompLimit_def]
    have hev : (fun n : ℕ ↦ omegaCompParam (schroderTerm p f) n (lam, w) 0) =ᶠ[atTop]
        fun _ ↦ p (lam * w) * (1 / 2) := eventually_atTop.mpr ⟨1, fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); simp [f]⟩
    exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq
  have hno_ext : ¬ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | s.re < 0} ∧
      ∀ s : ℂ, s.re < 0 → Complex.exp (-s * Complex.log lam) ∈ ball 0 1 →
        G s = localAbelFromSchroder p f lam s := by
    rintro ⟨G, hG_diff, hG_eq⟩
    let H : Set ℂ := {s : ℂ | s.re < 0}
    have hH_open : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
    let E : ℂ → ℂ := fun s ↦ lam * Complex.exp (-s * Complex.log lam)
    have hE_diff : Differentiable ℂ E := (Complex.differentiable_exp.comp
      (differentiable_id.neg.mul_const (Complex.log lam))).const_mul lam
    let D : ℂ → ℂ := fun s ↦ 2 * (4 - 2 * E s) * G s - E s
    have hD_diff : DifferentiableOn ℂ D H := (((differentiableOn_const 4).sub
      (hE_diff.differentiableOn.const_mul 2)).const_mul 2).mul hG_diff |>.sub
        hE_diff.differentiableOn
    have hm1_ball : Complex.exp (-(-1 : ℂ) * Complex.log lam) ∈ ball (0 : ℂ) 1 := by
      rw [neg_neg, one_mul, Complex.exp_log hlam_ne, mem_ball_zero_iff]; exact hlam_lt
    have hD_ev : D =ᶠ[𝓝 (-1 : ℂ)] 0 := by
      filter_upwards [(hH_open.inter (isOpen_ball.preimage
        (Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)))).mem_nhds
        ⟨by simp [H], hm1_ball⟩] with s ⟨hs_re, hs_ball⟩
      have hG_s : G s = p (E s) * (1 / 2) := by
        rw [hG_eq s hs_re hs_ball, localAbelFromSchroder_def, hP_eval]
      have hEs_ball : E s ∈ ball (0 : ℂ) 1 := by
        simpa [E] using pow_succ_mul_mem_ball (mem_ball_zero_iff.mpr hlam_lt) hs_ball 0
      change 2 * (4 - 2 * E s) * G s - E s = 0
      rw [hG_s]; dsimp only [p]; field_simp [hden_ne (E s) hEs_ball]; ring
    have hD_zero : EqOn D 0 H :=
      (hD_diff.analyticOnNhd hH_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_halfSpace_re_lt 0).isPreconnected (by simp [H]) hD_ev
    have hlog_ne : Complex.log lam ≠ 0 := fun h0 ↦ by
      have him := congr_arg Complex.im h0
      rw [hlog_lam_im, Complex.zero_im] at him; linarith [Real.pi_gt_three]
    let s_star : ℂ := 1 - ((Real.log 2 : ℂ) + 2 * Real.pi * Complex.I) / Complex.log lam
    have hs_star_H : s_star ∈ H := by
      have hlog2_lt : Real.log 2 < 1 := by
        linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hden_pos : 0 < (Real.log 2) ^ 2 + Real.pi ^ 2 := by positivity
      have hre_div : (((Real.log 2 : ℂ) + 2 * Real.pi * Complex.I) / Complex.log lam).re =
          (2 * Real.pi ^ 2 - (Real.log 2) ^ 2) / ((Real.log 2) ^ 2 + Real.pi ^ 2) := by
        rw [Complex.div_re, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat, hlog_lam_re, hlog_lam_im]; ring
      change s_star.re < 0; dsimp only [s_star]; rw [Complex.sub_re, Complex.one_re, hre_div]
      have hgt1 : 1 < (2 * Real.pi ^ 2 - (Real.log 2) ^ 2) /
          ((Real.log 2) ^ 2 + Real.pi ^ 2) := by rw [one_lt_div hden_pos]; nlinarith
      linarith
    have hE_star : E s_star = 2 := by
      dsimp only [E]; nth_rw 1 [← Complex.exp_log hlam_ne]; rw [← Complex.exp_add]
      have hexp_arg : Complex.log lam + (-s_star * Complex.log lam) =
          (Real.log 2 : ℂ) + 2 * Real.pi * Complex.I := by
        dsimp only [s_star]; field_simp [hlog_ne]; ring
      rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (by norm_num : (0 : ℝ) < 2),
        show Complex.exp (2 * Real.pi * Complex.I) = 1 from by
          simpa [mul_assoc] using Complex.exp_two_pi_mul_I]; norm_num
    have h0 := hD_zero hs_star_H
    dsimp only [D, Pi.zero_apply] at h0; rw [hE_star] at h0; norm_num at h0
  exact ⟨p, f, lam, hf_diff, hf_maps, hp_diff, hp_maps, hp₀, hlam_pos, hlam_lt, hexp_out,
    hno_ext, fun hdiff ↦ hno_ext ⟨localAbelFromSchroder p f lam, hdiff, fun _ _ _ ↦ rfl⟩⟩

/-- Non-vacuity witness for the modified Schröder functional equation on non-constant holomorphic
disk self-maps $p(w) = w / 2$ and $f(z) = (1 + z) / 2$ at multiplier $\lambda = 1 / 3$. -/
theorem modifiedSchroder_nonvacuous_example :
    ∃ (p f : ℂ → ℂ) (lam w : ℂ),
      DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1) ∧
      DifferentiableOn ℂ p (ball 0 1) ∧ MapsTo p (ball 0 1) (ball 0 1) ∧
      p 0 = 0 ∧ lam ∈ ball (0 : ℂ) 1 ∧ lam ≠ 0 ∧ w / lam ∈ ball (0 : ℂ) 1 ∧
      modifiedSchroder p f lam (w / lam) = p w * f (modifiedSchroder p f lam w) := by
  let p : ℂ → ℂ := fun w ↦ w / 2
  let f : ℂ → ℂ := fun z ↦ (1 + z) / 2
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) :=
    ((differentiableOn_const 1).add differentiableOn_id).div_const 2
  have hf_maps : MapsTo f (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢; dsimp only [f]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_lt_one (by norm_num)]
    have h1 : ‖(1 : ℂ)‖ = 1 := norm_one; linarith [norm_add_le (1 : ℂ) z]
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) := differentiableOn_id.div_const 2
  have hp_maps : MapsTo p (ball 0 1) (ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢; dsimp only [p]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_lt_one (by norm_num)]; linarith
  have hp₀ : p 0 = 0 := by norm_num [p]
  have hlam : ((1 : ℂ) / 3) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hw_div : ((1 : ℂ) / 6) / ((1 : ℂ) / 3) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hfeq := (modifiedSchroder_tendstoUniformlyOn_and_differentiableOn hf_diff hf_maps hp_diff
    hp_maps hp₀).2.2.2.2.2
  exact ⟨p, f, 1 / 3, 1 / 6, hf_diff, hf_maps, hp_diff, hp_maps, hp₀, hlam, by norm_num, hw_div,
    hfeq (1 / 3) hlam (by norm_num) (1 / 6) hw_div⟩

/-! ### Infinite-Composition Derivative Representation -/

/-- Step map
$H_j((\lambda, w), z) = \lambda^{j+1} p'(\lambda^{j+1} w) f(P_\lambda(\lambda^{j+1} w)) +
p(\lambda^{j+1} w) f'(P_\lambda(\lambda^{j+1} w)) z$
for the infinite right-composition representation of $P'_\lambda(w)$. -/
noncomputable def modifiedSchroderDerivTerm (p f : ℂ → ℂ) (j : ℕ) (lw : ℂ × ℂ) (z : ℂ) : ℂ :=
  lw.1 ^ (j + 1) * deriv p (lw.1 ^ (j + 1) * lw.2) *
      f (modifiedSchroder p f lw.1 (lw.1 ^ (j + 1) * lw.2)) +
    p (lw.1 ^ (j + 1) * lw.2) *
      deriv f (modifiedSchroder p f lw.1 (lw.1 ^ (j + 1) * lw.2)) * z

theorem modifiedSchroderDerivTerm_def (p f : ℂ → ℂ) :
    modifiedSchroderDerivTerm p f = fun j lw z ↦
      lw.1 ^ (j + 1) * deriv p (lw.1 ^ (j + 1) * lw.2) *
          f (modifiedSchroder p f lw.1 (lw.1 ^ (j + 1) * lw.2)) +
        p (lw.1 ^ (j + 1) * lw.2) *
          deriv f (modifiedSchroder p f lw.1 (lw.1 ^ (j + 1) * lw.2)) * z := by
  rfl

@[simp]
theorem modifiedSchroderDerivTerm_apply (p f : ℂ → ℂ) (j : ℕ) (lw : ℂ × ℂ) (z : ℂ) :
    modifiedSchroderDerivTerm p f j lw z =
      lw.1 ^ (j + 1) * deriv p (lw.1 ^ (j + 1) * lw.2) *
          f (modifiedSchroder p f lw.1 (lw.1 ^ (j + 1) * lw.2)) +
        p (lw.1 ^ (j + 1) * lw.2) *
          deriv f (modifiedSchroder p f lw.1 (lw.1 ^ (j + 1) * lw.2)) * z := by
  rfl

private noncomputable def schroderDerivGenTerm (p f : ℂ → ℂ) (k : ℕ → ℕ) (c : ℕ → ℂ → ℂ)
    (j : ℕ) (lw : ℂ × ℂ) (z : ℂ) : ℂ :=
  lw.1 ^ (k j + 1) * deriv p (lw.1 ^ (k j + 1) * lw.2) *
      f (modifiedSchroder p f lw.1 (lw.1 ^ (k j + 1) * lw.2)) +
    c j lw.1 * p (lw.1 ^ (k j + 1) * lw.2) *
      deriv f (modifiedSchroder p f lw.1 (lw.1 ^ (k j + 1) * lw.2)) * z

private lemma schroderDerivGen_on_ball {p f : ℂ → ℂ} {k : ℕ → ℕ} {c : ℕ → ℂ → ℂ} {ρ : ℝ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1)) (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1)) (hp_maps : MapsTo p (ball 0 1) (ball 0 1))
    (hp₀ : p 0 = 0) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hk : ∀ j, j ≤ k j)
    (hc_diff : ∀ j, DifferentiableOn ℂ (c j) (ball 0 ρ))
    (hc_bdd : ∀ j, ∀ lam ∈ ball (0 : ℂ) ρ, ‖c j lam‖ ≤ 1) :
    let S : Set (ℂ × ℂ) := ball 0 ρ ×ˢ ball 0 ρ
    let H := schroderDerivGenTerm p f k c
    TendstoLocallyUniformlyOn (fun n (q : (ℂ × ℂ) × ℂ) ↦ omegaCompParam H n q.1 q.2)
      (fun q ↦ omegaCompLimit H q.1 0) atTop (S ×ˢ Set.univ) ∧
    (∀ s ∈ S, omegaCompLimit H s 0 ∈ Set.univ) ∧
    DifferentiableOn ℂ (fun s ↦ omegaCompLimit H s 0) S ∧
    (∀ s ∈ S, omegaCompLimit H s 0 = H 0 s (omegaCompLimit (fun j ↦ H (j + 1)) s 0)) := by
  intro S H
  obtain ⟨_, hdiff_prod, _, hmaps, _, _⟩ :=
    modifiedSchroder_tendstoUniformlyOn_and_differentiableOn hf_diff hf_maps hp_diff hp_maps hp₀
  have hdp_diff : DifferentiableOn ℂ (deriv p) (ball 0 1) :=
    (hp_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hdf_diff : DifferentiableOn ℂ (deriv f) (ball 0 1) :=
    (hf_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hS_open : IsOpen S := isOpen_ball.prod isOpen_ball
  have hS_sub : S ⊆ ball 0 1 ×ˢ ball 0 1 :=
    prod_mono (ball_subset_ball hρ₁.le) (ball_subset_ball hρ₁.le)
  let U : Set ((ℂ × ℂ) × ℂ) := S ×ˢ Set.univ
  have hH_diff : ∀ j, DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ H j q.1 q.2) U := fun j ↦ by
    have hq1 : DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1) U :=
      differentiableOn_fst.fun_comp differentiableOn_fst fun _ hq ↦ hq.1
    have harg_diff : DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1 ^ (k j + 1) * q.1.2) U :=
      (hq1.fun_pow (k j + 1)).fun_mul
        (differentiableOn_snd.fun_comp differentiableOn_fst fun _ hq ↦ hq.1)
    have harg_maps : MapsTo (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1 ^ (k j + 1) * q.1.2) U (ball 0 1) :=
      fun q hq ↦ pow_succ_mul_mem_ball (hS_sub hq.1).1 (hS_sub hq.1).2 (k j)
    have hP_comp : DifferentiableOn ℂ
        (fun q : (ℂ × ℂ) × ℂ ↦ modifiedSchroder p f q.1.1 (q.1.1 ^ (k j + 1) * q.1.2)) U :=
      hdiff_prod.fun_comp (hq1.prodMk harg_diff) fun q hq ↦ ⟨(hS_sub hq.1).1, harg_maps hq⟩
    have hP_maps : MapsTo
        (fun q : (ℂ × ℂ) × ℂ ↦ modifiedSchroder p f q.1.1 (q.1.1 ^ (k j + 1) * q.1.2))
        U (ball 0 1) := fun q hq ↦ hmaps _ (hS_sub hq.1).1 (harg_maps hq)
    exact (((hq1.fun_pow (k j + 1)).fun_mul (hdp_diff.fun_comp harg_diff harg_maps)).fun_mul
      (hf_diff.fun_comp hP_comp hP_maps)).fun_add
        ((((hc_diff j).fun_comp hq1 fun _ hq ↦ hq.1.1).fun_mul
          (hp_diff.fun_comp harg_diff harg_maps)).fun_mul
            (hdf_diff.fun_comp hP_comp hP_maps) |>.fun_mul differentiableOn_snd)
  have hH_sum : ∀ N ⊆ (Set.univ : Set ℂ), IsCompact N →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ lw ∈ S, ∀ z ∈ N, ‖H j lw z - 0‖ ≤ M j := by
    intro N _ hN_comp
    have hcb_sub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ₁
    obtain ⟨Mdp, hMdp⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
      (hdp_diff.mono hcb_sub).continuousOn
    let K_P : Set ℂ := (fun q : ℂ × ℂ ↦ modifiedSchroder p f q.1 q.2) ''
      (closedBall 0 ρ ×ˢ closedBall 0 ρ)
    have hKP_comp : IsCompact K_P :=
      ((isCompact_closedBall (0 : ℂ) ρ).prod (isCompact_closedBall (0 : ℂ) ρ)).image_of_continuousOn
        (hdiff_prod.mono (prod_mono hcb_sub hcb_sub)).continuousOn
    have hKP_sub : K_P ⊆ ball 0 1 := fun _ ⟨_, ⟨hq1, hq2⟩, hq_eq⟩ ↦
      hq_eq ▸ hmaps _ (hcb_sub hq1) (hcb_sub hq2)
    obtain ⟨Mdf, hMdf⟩ := hKP_comp.exists_bound_of_continuousOn (hdf_diff.mono hKP_sub).continuousOn
    obtain ⟨MN, hMN⟩ := hN_comp.exists_bound_of_continuousOn continuousOn_id
    let C : ℝ := max Mdp 0 + ρ * (max Mdf 0 * max MN 0)
    refine ⟨fun j ↦ ρ ^ (j + 1) * C,
      ((summable_geometric_of_lt_one hρ₀.le hρ₁).mul_left (ρ * C)).congr fun j ↦ by ring,
      fun j lw hlw z hz ↦ ?_⟩
    have hpow_le : ‖lw.1 ^ (k j + 1)‖ ≤ ρ ^ (j + 1) := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hlw.1).le _).trans
        (pow_le_pow_of_le_one hρ₀.le hρ₁.le (by have := hk j; omega))
    have harg_le : ‖lw.1 ^ (k j + 1) * lw.2‖ ≤ ρ ^ (j + 1) * ρ :=
      (norm_mul _ _).le.trans (mul_le_mul hpow_le (mem_ball_zero_iff.mp hlw.2).le
        (norm_nonneg _) (pow_nonneg hρ₀.le _))
    have harg_cb : lw.1 ^ (k j + 1) * lw.2 ∈ closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.mpr
      (harg_le.trans (mul_le_of_le_one_left hρ₀.le (pow_le_one₀ hρ₀.le hρ₁.le)))
    have hP_mem_KP : modifiedSchroder p f lw.1 (lw.1 ^ (k j + 1) * lw.2) ∈ K_P :=
      ⟨(lw.1, lw.1 ^ (k j + 1) * lw.2), ⟨ball_subset_closedBall hlw.1, harg_cb⟩, rfl⟩
    have hp_le := (Complex.norm_le_norm_of_mapsTo_ball hp_diff
      (hp_maps.mono_right ball_subset_closedBall) hp₀
      (mem_ball_zero_iff.mp (hcb_sub harg_cb))).trans harg_le
    rw [sub_zero]; dsimp only [H, schroderDerivGenTerm]
    have ht1 : ‖lw.1 ^ (k j + 1) * deriv p (lw.1 ^ (k j + 1) * lw.2) *
        f (modifiedSchroder p f lw.1 (lw.1 ^ (k j + 1) * lw.2))‖ ≤ ρ ^ (j + 1) * max Mdp 0 * 1 := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hpow_le ((hMdp _ harg_cb).trans (le_max_left Mdp 0))
        (norm_nonneg _) (pow_nonneg hρ₀.le _))
        (mem_ball_zero_iff.mp (hf_maps (hKP_sub hP_mem_KP))).le (norm_nonneg _) (by positivity)
    have ht2 : ‖c j lw.1 * p (lw.1 ^ (k j + 1) * lw.2) *
        deriv f (modifiedSchroder p f lw.1 (lw.1 ^ (k j + 1) * lw.2)) * z‖ ≤
        1 * (ρ ^ (j + 1) * ρ) * max Mdf 0 * max MN 0 := by
      rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul (hc_bdd j lw.1 hlw.1) hp_le (norm_nonneg _)
        zero_le_one) ((hMdf _ hP_mem_KP).trans (le_max_left Mdf 0)) (norm_nonneg _) (by positivity))
        ((hMN z hz).trans (le_max_left MN 0)) (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [C]; ring))
  exact infiniteComposition_tendstoLocallyUniformlyOn_and_differentiableOn
    hS_open isOpen_univ (mem_univ (0 : ℂ)) hH_diff (fun _ ↦ mapsTo_univ _ _) hH_sum

/-- Locally uniform convergence on `(𝔻 × 𝔻) × ℂ` of the finite right-compositions of
`modifiedSchroderDerivTerm p f` to `omegaCompLimit (modifiedSchroderDerivTerm p f) q.1 0`. -/
theorem modifiedSchroderDerivTerm_tendstoLocallyUniformlyOn {p f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1)) (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1)) (hp_maps : MapsTo p (ball 0 1) (ball 0 1))
    (hp₀ : p 0 = 0) :
    TendstoLocallyUniformlyOn
      (fun n (q : (ℂ × ℂ) × ℂ) ↦ omegaCompParam (modifiedSchroderDerivTerm p f) n q.1 q.2)
      (fun q ↦ omegaCompLimit (modifiedSchroderDerivTerm p f) q.1 0) atTop
      ((ball 0 1 ×ˢ ball 0 1) ×ˢ Set.univ) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact
    ((isOpen_ball.prod isOpen_ball).prod isOpen_univ)]
  intro K hK_sub hK_comp
  by_cases hKe : K = ∅
  · subst hKe; exact tendstoUniformlyOn_empty
  · obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := hK_comp.exists_isMaxOn (nonempty_iff_ne_empty.mpr hKe)
      ((continuous_norm.comp (continuous_fst.comp continuous_fst)).max
        (continuous_norm.comp (continuous_snd.comp continuous_fst))).continuousOn
    dsimp only [Function.comp_def] at hq₀_max
    set m : ℝ := max ‖q₀.1.1‖ ‖q₀.1.2‖
    have hm_nn : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
    have hm_lt : m < 1 :=
      max_lt (mem_ball_zero_iff.mp (hK_sub hq₀_mem).1.1)
        (mem_ball_zero_iff.mp (hK_sub hq₀_mem).1.2)
    set ρ : ℝ := (m + 1) / 2
    have hρ₀ : 0 < ρ := by dsimp only [ρ]; linarith
    have hρ₁ : ρ < 1 := by dsimp only [ρ]; linarith
    have hloc := (schroderDerivGen_on_ball hf_diff hf_maps hp_diff hp_maps hp₀
      hρ₀ hρ₁ (fun _ ↦ le_rfl) (fun _ ↦ differentiableOn_const 1)
      (fun _ _ _ ↦ by norm_num)).1
    have hH_eq : schroderDerivGenTerm p f (fun x ↦ x) (fun _ _ ↦ 1) =
        modifiedSchroderDerivTerm p f := by
      ext j lw z; simp [schroderDerivGenTerm, modifiedSchroderDerivTerm]
    rw [hH_eq] at hloc
    refine ((tendstoLocallyUniformlyOn_iff_forall_isCompact
      ((isOpen_ball.prod isOpen_ball).prod isOpen_univ)).mp hloc) K (fun q hq ↦ ⟨⟨
      mem_ball_zero_iff.mpr (by
        have := (le_max_left ‖q.1.1‖ ‖q.1.2‖).trans (hq₀_max hq); dsimp only [ρ, m] at *; linarith),
      mem_ball_zero_iff.mpr (by
        have := (le_max_right ‖q.1.1‖ ‖q.1.2‖).trans (hq₀_max hq)
        dsimp only [ρ, m] at *; linarith)⟩, mem_univ _⟩) hK_comp

/-- Infinite right-composition representation of the derivative $P'_\lambda(w)$ on
$\mathbb{D} \times \mathbb{D}$:
$P'_\lambda(w) = \Omega_{j=1}^\infty (\lambda^j p'(\lambda^j w) f(P_\lambda(\lambda^j w)) +
p(\lambda^j w) f'(P_\lambda(\lambda^j w)) z) \bullet 0$. -/
theorem deriv_modifiedSchroder_eq_omegaCompLimit {p f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball 0 1)) (hf_maps : MapsTo f (ball 0 1) (ball 0 1))
    (hp_diff : DifferentiableOn ℂ p (ball 0 1)) (hp_maps : MapsTo p (ball 0 1) (ball 0 1))
    (hp₀ : p 0 = 0) {lam w : ℂ} (hlam : lam ∈ ball 0 1) (hw : w ∈ ball 0 1) :
    deriv (modifiedSchroder p f lam) w =
      omegaCompLimit (modifiedSchroderDerivTerm p f) (lam, w) 0 := by
  obtain ⟨_, _, hdiff_slice, hmaps, hfeq_mul, _⟩ :=
    modifiedSchroder_tendstoUniformlyOn_and_differentiableOn hf_diff hf_maps hp_diff hp_maps hp₀
  have hP_diff : DifferentiableOn ℂ (modifiedSchroder p f lam) (ball 0 1) := hdiff_slice lam hlam
  have hpow_mem : ∀ k : ℕ, lam ^ k * w ∈ ball (0 : ℂ) 1 := fun k ↦ by
    cases k with
    | zero => simpa using hw
    | succ k => exact pow_succ_mul_mem_ball hlam hw k
  have hderiv_step : ∀ x ∈ ball (0 : ℂ) 1,
      deriv (modifiedSchroder p f lam) x =
        lam * deriv p (lam * x) * f (modifiedSchroder p f lam (lam * x)) +
          p (lam * x) * deriv f (modifiedSchroder p f lam (lam * x)) *
            (lam * deriv (modifiedSchroder p f lam) (lam * x)) := fun x hx ↦ by
    have hlx : lam * x ∈ ball (0 : ℂ) 1 := by simpa using pow_succ_mul_mem_ball hlam hx 0
    have hev : modifiedSchroder p f lam =ᶠ[𝓝 x]
        fun z ↦ p (lam * z) * f (modifiedSchroder p f lam (lam * z)) :=
      eventually_of_mem (isOpen_ball.mem_nhds hx) fun z hz ↦ hfeq_mul lam hlam z hz
    have hmul_x : HasDerivAt (fun z ↦ lam * z) lam x := by
      simpa using HasDerivAt.const_mul lam (hasDerivAt_id x)
    have hrhs := (((hp_diff _ hlx).differentiableAt (isOpen_ball.mem_nhds hlx)).hasDerivAt.comp x
      hmul_x).fun_mul
      (((hf_diff _ (hmaps lam hlam hlx)).differentiableAt
        (isOpen_ball.mem_nhds (hmaps lam hlam hlx))).hasDerivAt.comp x
        (((hP_diff _ hlx).differentiableAt (isOpen_ball.mem_nhds hlx)).hasDerivAt.comp x hmul_x))
    dsimp only [Function.comp_def] at hrhs
    linear_combination (((hP_diff x hx).differentiableAt
      (isOpen_ball.mem_nhds hx)).hasDerivAt.congr_of_eventuallyEq hev.symm).unique hrhs
  have hQ_step : ∀ k : ℕ,
      lam ^ k * deriv (modifiedSchroder p f lam) (lam ^ k * w) =
        modifiedSchroderDerivTerm p f k (lam, w)
          (lam ^ (k + 1) * deriv (modifiedSchroder p f lam) (lam ^ (k + 1) * w)) := fun k ↦ by
    have h1 := congr_arg (fun u ↦ lam ^ k * u) (hderiv_step (lam ^ k * w) (hpow_mem k))
    rw [show lam * (lam ^ k * w) = lam ^ (k + 1) * w by rw [pow_succ']; ring] at h1
    rw [h1, modifiedSchroderDerivTerm_apply, pow_succ]; ring
  have hiter : ∀ n : ℕ, deriv (modifiedSchroder p f lam) w =
      omegaCompParam (modifiedSchroderDerivTerm p f) n (lam, w)
        (lam ^ n * deriv (modifiedSchroder p f lam) (lam ^ n * w)) := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [omegaCompParam_succ_right, ← hQ_step n, ← ih]
  let zseq : ℕ → ℂ := fun n ↦ lam ^ n * deriv (modifiedSchroder p f lam) (lam ^ n * w)
  have hpow_lim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_ball_zero_iff.mp hlam)
  have hdP_cont : ContinuousAt (deriv (modifiedSchroder p f lam)) 0 :=
    ((hP_diff.analyticOnNhd isOpen_ball).deriv (0 : ℂ) (mem_ball_self zero_lt_one)).continuousAt
  have hz_lim : Tendsto zseq atTop (𝓝 0) := by
    simpa [zseq] using hpow_lim.mul (hdP_cont.tendsto.comp (by simpa using hpow_lim.mul_const w))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz_lim.eventually (ball_mem_nhds 0 zero_lt_one))
  let B : ℝ := 1 + ∑ i ∈ Finset.range N, ‖zseq i‖
  have hB_mem : ∀ n : ℕ, zseq n ∈ closedBall (0 : ℂ) B := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    by_cases hn : n < N
    · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hn)).trans (by linarith)
    · have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, ‖zseq i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith [mem_ball_zero_iff.mp (hN n (not_lt.mp hn))]
  have hunif_K := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformlyOn_iff_forall_isCompact
    ((isOpen_ball.prod isOpen_ball).prod isOpen_univ)).mp
    (modifiedSchroderDerivTerm_tendstoLocallyUniformlyOn hf_diff hf_maps hp_diff hp_maps hp₀)
    ({(lam, w)} ×ˢ closedBall (0 : ℂ) B)
    (fun ⟨lw, z⟩ ⟨hlw, _⟩ ↦ ⟨by rw [mem_singleton_iff.mp hlw]; exact ⟨hlam, hw⟩, mem_univ _⟩)
    (isCompact_singleton.prod (isCompact_closedBall (0 : ℂ) B)))
  have hlim_seq : Tendsto (fun _ : ℕ ↦ deriv (modifiedSchroder p f lam) w) atTop
      (𝓝 (omegaCompLimit (modifiedSchroderDerivTerm p f) (lam, w) 0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunif_K ε hε)
    exact ⟨N₁, fun n hn ↦ by
      rw [hiter n, dist_comm]; exact hN₁ n hn ((lam, w), zseq n) ⟨mem_singleton _, hB_mem n⟩⟩
  exact tendsto_nhds_unique tendsto_const_nhds hlim_seq

/-- Genuine-carrier counterexample showing that multiplying the second summand of
`modifiedSchroderDerivTerm` by an extra `lw.1 ^ (j + 1)` factor fails to represent
`deriv (modifiedSchroder p f lam) w`: for `p w = w`, `f z = (1 + z) / 2`, and `lam = 1 / 2`,
the modified Schröder derivative has second derivative `1 / 16` at `0`, whereas the shifted
infinite composition has derivative `3 / 64` at `0`. -/
theorem modifiedSchroderDerivTerm_literal_counterexample :
    let p : ℂ → ℂ := id
    let f : ℂ → ℂ := fun z ↦ (1 + z) / 2
    let lam : ℂ := 1 / 2
    let H_lit : ℕ → ℂ × ℂ → ℂ → ℂ := fun j lw z ↦
      lw.1 ^ (j + 1) * deriv p (lw.1 ^ (j + 1) * lw.2) *
          f (modifiedSchroder p f lw.1 (lw.1 ^ (j + 1) * lw.2)) +
        lw.1 ^ (j + 1) * p (lw.1 ^ (j + 1) * lw.2) *
          deriv f (modifiedSchroder p f lw.1 (lw.1 ^ (j + 1) * lw.2)) * z
    DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1) ∧
    DifferentiableOn ℂ p (ball 0 1) ∧ MapsTo p (ball 0 1) (ball 0 1) ∧ p 0 = 0 ∧
    lam ∈ ball (0 : ℂ) 1 ∧
    ∃ w ∈ ball (0 : ℂ) 1,
      deriv (modifiedSchroder p f lam) w ≠ omegaCompLimit H_lit (lam, w) 0 := by
  intro p f lam H_lit
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) :=
    ((differentiableOn_const 1).add differentiableOn_id).div_const 2
  have hf_maps : MapsTo f (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢; dsimp only [f]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_lt_one (by norm_num)]
    have h1 : ‖(1 : ℂ)‖ = 1 := norm_one; linarith [norm_add_le (1 : ℂ) z]
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) := differentiableOn_id
  have hp_maps : MapsTo p (ball 0 1) (ball 0 1) := mapsTo_id _
  have hlam : lam ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  refine ⟨hf_diff, hf_maps, hp_diff, hp_maps, rfl, hlam, ?_⟩
  obtain ⟨_, _, hdiff_slice, _, hfeq_mul, _⟩ :=
    modifiedSchroder_tendstoUniformlyOn_and_differentiableOn hf_diff hf_maps hp_diff hp_maps rfl
  have hP_diff : DifferentiableOn ℂ (modifiedSchroder p f lam) (ball 0 1) := hdiff_slice lam hlam
  have hP0 : modifiedSchroder p f lam 0 = 0 := modifiedSchroder_zero_right rfl lam
  have hdf_const : ∀ u : ℂ, deriv f u = 1 / 2 := fun u ↦ by simp [f]
  have hdP_eq : ∀ w ∈ ball (0 : ℂ) 1,
      deriv (modifiedSchroder p f lam) w =
        lam * ((1 + modifiedSchroder p f lam (lam * w)) / 2) +
          (lam ^ 2 / 2) * w * deriv (modifiedSchroder p f lam) (lam * w) := fun w hw ↦ by
    have hlx : lam * w ∈ ball (0 : ℂ) 1 := by simpa using pow_succ_mul_mem_ball hlam hw 0
    have hev : modifiedSchroder p f lam =ᶠ[𝓝 w]
        fun z ↦ (lam * z) * ((1 + modifiedSchroder p f lam (lam * z)) / 2) :=
      eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz ↦ hfeq_mul lam hlam z hz
    have hmul_w : HasDerivAt (fun z ↦ lam * z) lam w := by
      simpa using HasDerivAt.const_mul lam (hasDerivAt_id w)
    have hP_lw := ((hP_diff _ hlx).differentiableAt (isOpen_ball.mem_nhds hlx)).hasDerivAt
    have hfac2 : HasDerivAt (fun z ↦ (1 + modifiedSchroder p f lam (lam * z)) / 2)
        ((deriv (modifiedSchroder p f lam) (lam * w) * lam) / 2) w := by
      simpa using
        HasDerivAt.div_const ((hasDerivAt_const w (1 : ℂ)).fun_add (hP_lw.comp w hmul_w)) 2
    linear_combination (((hP_diff w hw).differentiableAt
      (isOpen_ball.mem_nhds hw)).hasDerivAt.congr_of_eventuallyEq hev.symm).unique
      (hmul_w.fun_mul hfac2)
  have hdP0 : deriv (modifiedSchroder p f lam) 0 = 1 / 4 := by
    rw [hdP_eq 0 (mem_ball_self zero_lt_one), mul_zero, hP0]; norm_num [lam]
  have hmul0 : HasDerivAt (fun w ↦ lam * w) lam 0 := by
    simpa using HasDerivAt.const_mul lam (hasDerivAt_id (0 : ℂ))
  have hP0_at : HasDerivAt (modifiedSchroder p f lam) (1 / 4) (lam * 0) := by
    rw [mul_zero, ← hdP0]
    exact ((hP_diff 0 (mem_ball_self zero_lt_one)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  have hterm1 : HasDerivAt (fun w ↦ lam * ((1 + modifiedSchroder p f lam (lam * w)) / 2))
      (lam * ((1 / 4 * lam) / 2)) 0 := by
    simpa using HasDerivAt.const_mul lam (HasDerivAt.div_const
      ((hasDerivAt_const (0 : ℂ) 1).fun_add (hP0_at.comp 0 hmul0)) 2)
  have hddP0 : deriv (deriv (modifiedSchroder p f lam)) 0 = 1 / 16 := by
    have hev := eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hdP_eq
    have hdP0_at : HasDerivAt (deriv (modifiedSchroder p f lam))
        (deriv (deriv (modifiedSchroder p f lam)) 0) (lam * 0) := by
      simpa only [mul_zero] using ((hP_diff.analyticOnNhd isOpen_ball).deriv (0 : ℂ)
        (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
    have hterm2 : HasDerivAt
        (fun w ↦ (lam ^ 2 / 2) * w * deriv (modifiedSchroder p f lam) (lam * w))
        ((lam ^ 2 / 2) * deriv (modifiedSchroder p f lam) 0) 0 := by
      have hlin : HasDerivAt (fun w ↦ (lam ^ 2 / 2) * w) (lam ^ 2 / 2) 0 := by
        simpa using HasDerivAt.const_mul (lam ^ 2 / 2) (hasDerivAt_id (0 : ℂ))
      simpa [mul_zero] using hlin.fun_mul (hdP0_at.comp 0 hmul0)
    rw [(hterm1.fun_add hterm2).congr_of_eventuallyEq hev |>.deriv, hdP0]; norm_num [lam]
  have hlit_shift : ∀ shift : ℕ,
      DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ omegaCompLimit (fun j ↦ H_lit (shift + j)) q 0)
        (ball 0 (3 / 4) ×ˢ ball 0 (3 / 4)) ∧
      (∀ q ∈ ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (3 / 4),
        omegaCompLimit (fun j ↦ H_lit (shift + j)) q 0 =
          H_lit shift q (omegaCompLimit (fun j ↦ H_lit (shift + j + 1)) q 0)) := fun shift ↦ by
    have hres := schroderDerivGen_on_ball (k := fun j ↦ shift + j)
      (c := fun j lam' ↦ lam' ^ (shift + j + 1)) hf_diff hf_maps hp_diff hp_maps rfl
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
      (fun j ↦ Nat.le_add_left j shift) (fun j ↦ differentiableOn_id.pow _) fun j u hu ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _)
          ((mem_ball_zero_iff.mp hu).le.trans (by norm_num))
    have hH_eq : schroderDerivGenTerm p f (fun j ↦ shift + j)
        (fun j lam' ↦ lam' ^ (shift + j + 1)) = fun j ↦ H_lit (shift + j) := by ext j lw z; rfl
    rw [hH_eq] at hres
    exact ⟨hres.2.2.1, fun q hq ↦ by simpa [Nat.add_assoc] using hres.2.2.2 q hq⟩
  let L : ℂ → ℂ := fun w ↦ omegaCompLimit H_lit (lam, w) 0
  let L₁ : ℂ → ℂ := fun w ↦ omegaCompLimit (fun j ↦ H_lit (j + 1)) (lam, w) 0
  have hL₁_diff : DifferentiableOn ℂ L₁ (ball 0 (3 / 4)) := fun w hw ↦ by
    have hq_mem : (lam, w) ∈ ball (0 : ℂ) (3 / 4) ×ˢ ball (0 : ℂ) (3 / 4) :=
      ⟨by rw [mem_ball_zero_iff]; norm_num [lam], hw⟩
    have h1_diff := (hlit_shift 1).1
    rw [show (fun j ↦ H_lit (1 + j)) = fun j ↦ H_lit (j + 1) by
      ext j lw z; rw [Nat.add_comm]] at h1_diff
    exact ((h1_diff (lam, w) hq_mem).differentiableAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hq_mem) |>.comp w
      ((differentiableAt_const lam).prodMk differentiableAt_id)).differentiableWithinAt
  have hL₁_0 : L₁ 0 = 1 / 8 := by
    have hconst : ∀ n : ℕ, omegaCompParam (fun j ↦ H_lit (j + 1)) (n + 1) (lam, 0) 0 = 1 / 8 :=
      fun n ↦ by
        rw [omegaCompParam_succ]; dsimp only [H_lit]
        simp only [deriv_id', hdf_const, p, f, id_eq, mul_zero, hP0]; norm_num [lam]
    rw [show L₁ 0 = omegaCompLimit (fun j ↦ H_lit (j + 1)) (lam, 0) 0 from rfl, omegaCompLimit_def]
    exact ((tendsto_add_atTop_iff_nat 1).mp
      (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)).limUnder_eq
  have hdL0 : deriv L 0 = 3 / 64 := by
    have hL_eq : L =ᶠ[𝓝 0] fun w ↦
        lam * ((1 + modifiedSchroder p f lam (lam * w)) / 2) + (lam ^ 2 / 2) * w * L₁ w := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 3 / 4))]
        with w hw
      have hsh := (hlit_shift 0).2 (lam, w) ⟨by rw [mem_ball_zero_iff]; norm_num [lam], hw⟩
      rw [show (fun j ↦ H_lit (0 + j)) = H_lit by ext j lw z; simp,
        show (fun j ↦ H_lit (0 + j + 1)) = fun j ↦ H_lit (j + 1) by ext j lw z; simp] at hsh
      change L w = H_lit 0 (lam, w) (L₁ w) at hsh
      rw [hsh]; dsimp only [H_lit]; rw [hdf_const]; dsimp only [p, f]
      simp only [deriv_id', id_eq]; ring
    have hL₁_at := ((hL₁_diff 0 (mem_ball_self (by norm_num : (0 : ℝ) < 3 / 4))).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 3 / 4)))).hasDerivAt
    have hterm2 : HasDerivAt (fun w ↦ (lam ^ 2 / 2) * w * L₁ w) ((lam ^ 2 / 2) * L₁ 0) 0 := by
      have hlin : HasDerivAt (fun w ↦ (lam ^ 2 / 2) * w) (lam ^ 2 / 2) 0 := by
        simpa using HasDerivAt.const_mul (lam ^ 2 / 2) (hasDerivAt_id (0 : ℂ))
      simpa using hlin.fun_mul hL₁_at
    rw [(hterm1.fun_add hterm2).congr_of_eventuallyEq hL_eq |>.deriv, hL₁_0]; norm_num [lam]
  by_contra h_all; push Not at h_all
  have heq := Filter.EventuallyEq.deriv_eq (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) h_all)
  rw [hddP0, hdL0] at heq; norm_num at heq

end Papers.arxiv_2108_13519
