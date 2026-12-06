module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horacio Leyva, B. Aguirre-Hernández, Jesús
   F. Espinoza, "Stabilization of affine systems with polytopic control value sets",
   arXiv:2112.02451 (arXiv:2112.02451v2), https://arxiv.org/abs/2112.02451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2112_02451.HyperboxFeedback

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Closed-Loop Hyperbox Stabilization, High-Gain Limit, and Planar Witness

Formalization under standard Lean axioms of the closed-loop hyperbox global asymptotic
stabilization theorem, the high-gain optimal-vertex convergence limit, and a concrete planar
asymmetric-hyperbox stabilization witness from `arXiv:2112.02451v2` (Sections 2.3 and 3):

* `Papers.arxiv_2112_02451.leyvaHyperbox_globalAsymptoticallyStable`: global forward ODE
  existence and global asymptotic stability of the closed-loop control-affine system under
  `leyvaHyperboxControl`.
* `Papers.arxiv_2112_02451.tendsto_leyvaRho_atTop`,
  `Papers.arxiv_2112_02451.tendsto_leyvaHyperboxControl_atTop`,
  `Papers.arxiv_2112_02451.tendsto_leyvaHyperboxControl_atTop_and_vertex`: convergence of
  $u^\varepsilon(x)$ to the bang-bang optimal vertex $\overline{\omega}(\beta(x))$ as
  $\varepsilon \to +\infty$.
* `Papers.arxiv_2112_02451.planarAsymmetricDrift`,
  `Papers.arxiv_2112_02451.planarStandardInputs`,
  `Papers.arxiv_2112_02451.planarAsymmetric_stabilization_witness`: concrete non-degenerate
  open-loop unstable planar nonlinear witness on $[-2, 1] \times [-3, 2]$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.02451v2`):

* Section 2.3, Eq. (4) (lines 216–247):
  `leyvaHyperbox_globalAsymptoticallyStable`.
* Section 3, high-gain limit (lines 310–336):
  `tendsto_leyvaRho_atTop`, `tendsto_leyvaHyperboxControl_atTop`,
  `tendsto_leyvaHyperboxControl_atTop_and_vertex`.

## Formalization Notes

None (see `Papers/arxiv_2112_02451/HyperboxFeedback.lean` and `README.md#formalization-notes`
for the asymmetric hyperbox radius note).
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2112_02451

section LeyvaHyperbox

/-- **Closed-Loop Global Asymptotic Stabilization on the Asymmetric Hyperbox**: if $f$ and each
$G_i$ are continuous with $f(0) = 0$, $V$ is a proper $C^1$ Lyapunov function satisfying `IsCLF` on
the hyperbox $H = \prod_{i=1}^m [-r_i^-, r_i^+]$ and `HasHyperboxSmallControl`, then for every
$\varepsilon > 0$ the feedback `leyvaHyperboxControl rNeg rPos f G V ε` is continuous, takes values
in $H$, vanishes at $0$, makes the closed-loop Lie derivative strictly negative away from $0$, and
globally asymptotically stabilizes $\dot{x} = f(x) + G(x) u^\varepsilon(x)$ on $\mathbb{R}^n$ with
global forward trajectory existence from every $x_0 \in \mathbb{R}^n$. -/
theorem leyvaHyperbox_globalAsymptoticallyStable {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : Continuous f) (hf0 : f 0 = 0) (hG : ∀ i, Continuous (G i))
    (hV : IsProperLyapunov V)
    (hclf : IsCLF f G {u | ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i} V)
    (hscp : HasHyperboxSmallControl rNeg rPos f G V) :
    let u := leyvaHyperboxControl rNeg rPos f G V ε
    let F_cl := fun x ↦ affineSystemField f G (u x) x
    Continuous u ∧
    (∀ x i, -rNeg i ≤ u x i ∧ u x i ≤ rPos i) ∧
    u 0 = 0 ∧
    (∀ x ≠ 0, Dynamics.lieDeriv F_cl V x < 0) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol F_cl univ x₀ x) ∧
    ODE.IsGloballyAsymptoticallyStableIn F_cl univ 0 := by
  intro u F_cl
  have hclf_scalar : ∀ x ≠ 0,
      driftLieDeriv f V x - leyvaBetaR rNeg rPos (inputLieDeriv G V x) < 0 :=
    (isCLF_box_iff (fun i ↦ (hrNeg i).le) (fun i ↦ (hrPos i).le)).mp hclf
  have hu_cont : Continuous u :=
    continuous_leyvaHyperboxControl hrNeg hrPos hε hf hG hV.contDiff hV.map_zero hV.nonneg
      hclf_scalar hscp
  have h0_le : driftLieDeriv f V 0 ≤ leyvaBetaR rNeg rPos (inputLieDeriv G V 0) := by
    rw [hV.driftLieDeriv_zero f, hV.inputLieDeriv_zero G, leyvaBetaR_zero]
  have hu_box : ∀ x i, -rNeg i ≤ u x i ∧ u x i ≤ rPos i :=
    fun x ↦ (leyvaHyperboxControl_mem_box hrNeg hrPos hε hclf_scalar h0_le x).1
  have hu0 : u 0 = 0 :=
    leyvaHyperboxControl_zero rNeg rPos f G ε (hV.differentiable 0) hV.map_zero hV.nonneg
  have hF_cont : Continuous F_cl := continuous_affineSystemField hf hG hu_cont
  have hF0 : F_cl 0 = 0 := by
    dsimp [F_cl]; rw [hu0, affineSystemField_zero_control, hf0]
  have hF_dec : ∀ x ≠ 0, Dynamics.lieDeriv F_cl V x < 0 := fun x hx ↦ by
    dsimp [F_cl]; rw [lieDeriv_affineSystemField]
    exact lieDeriv_leyvaHyperboxControl_neg hrNeg hrPos hε hclf_scalar hx
  obtain ⟨hex, hgas⟩ := globalAsymptoticallyStable_of_properLyapunov hF_cont hF0 hV hF_dec
  exact ⟨hu_cont, hu_box, hu0, hF_dec, hex, hgas⟩

/-- High-gain limit $\lim_{\varepsilon \to \infty} \varrho_i^\varepsilon = 1$ at any active input
channel $b_i \neq 0$. -/
theorem tendsto_leyvaRho_atTop {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ j, 0 < rNeg j) (hrPos : ∀ j, 0 < rPos j)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) {i : Fin m} (hbi : b i ≠ 0) :
    Tendsto
      (fun ε ↦ leyvaRho m ε a (leyvaBetaR rNeg rPos b) (leyvaCoordTerm rNeg rPos b i))
      atTop (𝓝 1) := by
  let q_i := leyvaCoordTerm rNeg rPos b i
  let S := leyvaBetaR rNeg rPos b
  have hq_pos : 0 < q_i := (leyvaCoordTerm_pos_iff hrNeg hrPos b i).mpr hbi
  have hS_pos : 0 < S := lt_of_lt_of_le hq_pos
    (leyvaCoordTerm_le_leyvaBetaR (fun j ↦ (hrNeg j).le) (fun j ↦ (hrPos j).le) b i)
  have hθ_pos : 0 < q_i / S := div_pos hq_pos hS_pos
  let C₁ : ℝ := ((m : ℝ) * (Real.log (leyvaLambda a S) / leyvaLambda a S)) * (q_i / S)
  let C₂ : ℝ := q_i * (q_i / S)
  have hC₂_pos : 0 < C₂ := mul_pos hq_pos hθ_pos
  have heq : (fun ε : ℝ ↦ leyvaRho m ε a S q_i) =
      fun ε : ℝ ↦ 1 - (1 - ((|a| + a) / (2 * S)) * (q_i / S)) * Real.exp (C₁ - C₂ * ε) := by
    ext ε
    rw [leyvaRho_def, ite_eq_left_iff.mpr (fun h ↦ (h hq_pos).elim),
      leyvaTau_def, ite_eq_left_iff.mpr (fun h ↦ (h hS_pos).elim)]
    congr 1; congr 1; congr 1; dsimp [C₁, C₂]; ring
  rw [heq]
  have hatBot : Tendsto (fun ε : ℝ ↦ C₁ - C₂ * ε) atTop atBot := by
    have hmul : Tendsto (fun ε : ℝ ↦ (-C₂) * ε) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hC₂_pos) tendsto_id
    have hadd : Tendsto (fun ε : ℝ ↦ C₁ + (-C₂) * ε) atTop atBot :=
      tendsto_const_nhds.add_atBot hmul
    simpa only [sub_eq_add_neg, neg_mul] using hadd
  have hexp0 : Tendsto (fun ε : ℝ ↦ Real.exp (C₁ - C₂ * ε)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hatBot
  simpa using tendsto_const_nhds.sub (hexp0.const_mul _)

/-- **High-gain optimal-vertex limit**: for every state $x \in \mathbb{R}^n$, as the tuning gain
$\varepsilon \to +\infty$, `leyvaHyperboxControl rNeg rPos f G V ε x` converges to
`leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x)`. -/
theorem tendsto_leyvaHyperboxControl_atTop {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ j, 0 < rNeg j) (hrPos : ∀ j, 0 < rPos j)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ leyvaHyperboxControl rNeg rPos f G V ε x) atTop
      (𝓝 (leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x))) := by
  rw [show leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) =
      (WithLp.equiv 2 (Fin m → ℝ)).symm
        (fun i ↦ leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i) from rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ ?_)
  simp_rw [leyvaHyperboxControl_apply]
  rcases eq_or_ne (inputLieDeriv G V x i) 0 with hbi0 | hbi
  · have hq0 : leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i = 0 :=
      (leyvaCoordTerm_eq_zero_iff hrNeg hrPos (inputLieDeriv G V x) i).mpr hbi0
    have hω0 : leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i = 0 := by
      rw [leyvaOptimalVertex_apply, hbi0]; simp
    have hconst : (fun ε : ℝ ↦
        leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
          (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) *
          leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i) = fun _ ↦ 0 := by
      ext ε
      rw [hq0, leyvaRho_eq_zero_of_nonpos m ε _ _ le_rfl, zero_mul]
    rw [hconst, hω0]
    exact tendsto_const_nhds
  · simpa only [one_mul] using
      (tendsto_leyvaRho_atTop hrNeg hrPos (driftLieDeriv f V x) (inputLieDeriv G V x) hbi).mul_const
        (leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i)

/-- When all control Lie derivatives $\beta_i(x)$ are nonzero, the high-gain limit
`leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x)` attains an extreme corner of
$\prod_{i=1}^m [-r_i^-, r_i^+]$ in every coordinate (`-rNeg i` or `rPos i`). -/
theorem tendsto_leyvaHyperboxControl_atTop_and_vertex {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ j, 0 < rNeg j) (hrPos : ∀ j, 0 < rPos j)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i, inputLieDeriv G V x i ≠ 0) :
    Tendsto (fun ε ↦ leyvaHyperboxControl rNeg rPos f G V ε x) atTop
      (𝓝 (leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x))) ∧
    ∀ i, leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i = -rNeg i ∨
      leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i = rPos i := by
  refine ⟨tendsto_leyvaHyperboxControl_atTop hrNeg hrPos f G V x, fun i ↦ ?_⟩
  rcases lt_or_gt_of_ne (hb i) with hlt | hgt
  · right
    rw [leyvaOptimalVertex_apply]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hlt.not_gt h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
  · left
    rw [leyvaOptimalVertex_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hgt).elim)]

/-- Nonlinear planar drift $f(x_0, x_1) = \left(\frac{x_0^2}{1 + \|x\|^2},
\frac{x_1^2}{1 + \|x\|^2}\right)$ on `EuclideanSpace ℝ (Fin 2)`, which is open-loop unstable in the
positive quadrant ($L_f V(x) = \frac{x_0^3 + x_1^3}{1 + \|x\|^2} > 0$ for $x_0, x_1 > 0$). -/
noncomputable def planarAsymmetricDrift (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ x i ^ 2 / (1 + ‖x‖ ^ 2))

/-- Definitional equality for `planarAsymmetricDrift`. -/
theorem planarAsymmetricDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarAsymmetricDrift x =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i ↦ x i ^ 2 / (1 + ‖x‖ ^ 2)) := by rfl

/-- Standard basis control input channels $g_i(x) = e_i$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarStandardInputs (i : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Definitional equality for `planarStandardInputs`. -/
theorem planarStandardInputs_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarStandardInputs i x = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with genuinely asymmetric hyperbox
bounds $[-2, 1] \times [-3, 2]$ (`rNeg = ![2, 3]`, `rPos = ![1, 2]`): `planarAsymmetricDrift` has
strictly positive open-loop quadratic Lie derivative at $(1, 1)$, yet satisfies `IsProperLyapunov`,
`IsCLF`, and `HasHyperboxSmallControl`, so `leyvaHyperboxControl` globally asymptotically stabilizes
the closed-loop system for every $\varepsilon > 0$. -/
theorem planarAsymmetric_stabilization_witness (ε : ℝ) (hε : 0 < ε) :
    let rNeg : Fin 2 → ℝ := ![2, 3]
    let rPos : Fin 2 → ℝ := ![1, 2]
    let u := leyvaHyperboxControl rNeg rPos planarAsymmetricDrift planarStandardInputs
      quadraticLyapunov ε
    let F_cl := fun x ↦ affineSystemField planarAsymmetricDrift planarStandardInputs (u x) x
    (∃ x_un : EuclideanSpace ℝ (Fin 2),
      0 < driftLieDeriv planarAsymmetricDrift quadraticLyapunov x_un) ∧
    IsCLF planarAsymmetricDrift planarStandardInputs
      {v | ∀ i, -rNeg i ≤ v i ∧ v i ≤ rPos i} quadraticLyapunov ∧
    HasHyperboxSmallControl rNeg rPos planarAsymmetricDrift planarStandardInputs quadraticLyapunov ∧
    Continuous u ∧
    (∀ x i, -rNeg i ≤ u x i ∧ u x i ≤ rPos i) ∧
    u 0 = 0 ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin 2),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), ODE.IsGlobalForwardODESol F_cl univ x₀ x) ∧
    ODE.IsGloballyAsymptoticallyStableIn F_cl univ 0 := by
  intro rNeg rPos u F_cl
  have hrNeg : ∀ i, 0 < rNeg i := fun i ↦ by fin_cases i <;> simp [rNeg]
  have hrPos : ∀ i, 0 < rPos i := fun i ↦ by fin_cases i <;> simp [rPos]
  have hf_cont : Continuous planarAsymmetricDrift := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    exact (((PiLp.continuous_apply 2 _ i).pow 2).div
      (continuous_const.add (continuous_norm.pow 2)) fun x ↦ by positivity)
  have hf0 : planarAsymmetricDrift 0 = 0 := by ext i; simp [planarAsymmetricDrift]
  have hG_cont : ∀ i, Continuous (planarStandardInputs i) := fun _ ↦ continuous_const
  have hb_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      inputLieDeriv planarStandardInputs quadraticLyapunov x = x := by
    intro x; ext i
    rw [inputLieDeriv_quadraticLyapunov_apply, planarStandardInputs, PiLp.inner_apply,
      Fin.sum_univ_two]
    fin_cases i <;> simp
  have ha_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      driftLieDeriv planarAsymmetricDrift quadraticLyapunov x =
        (x 0 ^ 3 + x 1 ^ 3) / (1 + ‖x‖ ^ 2) := by
    intro x
    rw [driftLieDeriv_quadraticLyapunov, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [planarAsymmetricDrift, WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
    change (x 0 ^ 2 / (1 + ‖x‖ ^ 2)) * x 0 + (x 1 ^ 2 / (1 + ‖x‖ ^ 2)) * x 1 = _
    ring
  have hq_ge_abs : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      |x i| ≤ leyvaCoordTerm rNeg rPos x i := by
    intro x i; rw [leyvaCoordTerm_def]
    have hr1 : 1 ≤ rNeg i := by fin_cases i <;> simp [rNeg]
    have hr2 : 1 ≤ rPos i := by fin_cases i <;> simp [rPos]
    rcases le_or_gt 0 (x i) with hge | hlt
    · rw [abs_of_nonneg hge, max_eq_right hge, max_eq_left (neg_nonpos.mpr hge)]; nlinarith
    · rw [abs_of_neg hlt, max_eq_left hlt.le, max_eq_right (neg_nonneg.mpr hlt.le)]; nlinarith
  have hS_ge_l1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      |x 0| + |x 1| ≤
        leyvaBetaR rNeg rPos (inputLieDeriv planarStandardInputs quadraticLyapunov x) := by
    intro x; rw [hb_eq x, leyvaBetaR_def, Fin.sum_univ_two]
    linarith [hq_ge_abs x 0, hq_ge_abs x 1]
  have ha_le : ∀ x : EuclideanSpace ℝ (Fin 2),
      driftLieDeriv planarAsymmetricDrift quadraticLyapunov x ≤
        (|x 0| ^ 3 + |x 1| ^ 3) / (1 + ‖x‖ ^ 2) := by
    intro x; rw [ha_eq x]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h0 : x 0 ^ 3 ≤ |x 0| ^ 3 := by
      rcases le_or_gt 0 (x 0) with h | h
      · rw [abs_of_nonneg h]
      · have hn : x 0 ^ 3 < 0 := Odd.pow_neg (by decide) h
        have hp : 0 ≤ |x 0| ^ 3 := by positivity
        linarith
    have h1 : x 1 ^ 3 ≤ |x 1| ^ 3 := by
      rcases le_or_gt 0 (x 1) with h | h
      · rw [abs_of_nonneg h]
      · have hn : x 1 ^ 3 < 0 := Odd.pow_neg (by decide) h
        have hp : 0 ≤ |x 1| ^ 3 := by positivity
        linarith
    linarith
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hclf : IsCLF planarAsymmetricDrift planarStandardInputs
      {v | ∀ i, -rNeg i ≤ v i ∧ v i ≤ rPos i} quadraticLyapunov := by
    rw [isCLF_box_iff (fun i ↦ (hrNeg i).le) (fun i ↦ (hrPos i).le)]
    intro x hx
    have hsum_pos : 0 < |x 0| + |x 1| := by
      by_contra hle
      have h0 : x 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
      have h1 : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
      apply hx; ext i; fin_cases i <;> simp [h0, h1]
    have hnum_lt : |x 0| ^ 3 + |x 1| ^ 3 < (|x 0| + |x 1|) * (1 + ‖x‖ ^ 2) := by
      have hsq0 : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hnorm_sq x]; nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
      have hsq1 : |x 1| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hnorm_sq x]; nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
      have hc0 : |x 0| ^ 3 ≤ |x 0| * ‖x‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hsq0 (abs_nonneg (x 0))
        linarith [show |x 0| * |x 0| ^ 2 = |x 0| ^ 3 by ring]
      have hc1 : |x 1| ^ 3 ≤ |x 1| * ‖x‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hsq1 (abs_nonneg (x 1))
        linarith [show |x 1| * |x 1| ^ 2 = |x 1| ^ 3 by ring]
      nlinarith
    have hdiv_lt : (|x 0| ^ 3 + |x 1| ^ 3) / (1 + ‖x‖ ^ 2) < |x 0| + |x 1| :=
      (div_lt_iff₀ (by positivity)).mpr hnum_lt
    linarith [ha_le x, hS_ge_l1 x]
  have hscp : HasHyperboxSmallControl rNeg rPos planarAsymmetricDrift planarStandardInputs
      quadraticLyapunov := by
    rw [hasHyperboxSmallControl_iff]
    intro η hη
    refine ⟨Real.sqrt η, Real.sqrt_pos.mpr hη, fun x hx0 hxd ↦ ?_⟩
    have hx_sq_lt : ‖x‖ ^ 2 < η := by
      have hsq : ‖x‖ ^ 2 < (Real.sqrt η) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg x), abs_of_pos (Real.sqrt_pos.mpr hη)]
        exact hxd)
      rwa [Real.sq_sqrt hη.le] at hsq
    have hsum_pos : 0 < |x 0| + |x 1| := by
      by_contra hle
      have h0 : x 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
      have h1 : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
      have hnx : ‖x‖ = 0 := by
        have hs : ‖x‖ ^ 2 = 0 := by rw [hnorm_sq x, h0, h1]; ring
        exact sq_eq_zero_iff.mp hs
      linarith
    have hsq0 : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hnorm_sq x]; nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
    have hsq1 : |x 1| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hnorm_sq x]; nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
    have hnum_le : |x 0| ^ 3 + |x 1| ^ 3 ≤ (|x 0| + |x 1|) * ‖x‖ ^ 2 := by
      have hc0 := mul_le_mul_of_nonneg_left hsq0 (abs_nonneg (x 0))
      have hc1 := mul_le_mul_of_nonneg_left hsq1 (abs_nonneg (x 1))
      nlinarith
    have hdiv_le : (|x 0| ^ 3 + |x 1| ^ 3) / (1 + ‖x‖ ^ 2) ≤ (|x 0| + |x 1|) * ‖x‖ ^ 2 := by
      have hden_ge : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      calc (|x 0| ^ 3 + |x 1| ^ 3) / (1 + ‖x‖ ^ 2)
          ≤ |x 0| ^ 3 + |x 1| ^ 3 := div_le_self (by positivity) hden_ge
        _ ≤ (|x 0| + |x 1|) * ‖x‖ ^ 2 := hnum_le
    have hstrict : (|x 0| + |x 1|) * ‖x‖ ^ 2 < η * (|x 0| + |x 1|) := by
      nlinarith [hsum_pos, hx_sq_lt]
    have hS_ge := mul_le_mul_of_nonneg_left (hS_ge_l1 x) hη.le
    linarith [ha_le x]
  have h_un : ∃ x_un : EuclideanSpace ℝ (Fin 2),
      0 < driftLieDeriv planarAsymmetricDrift quadraticLyapunov x_un := by
    let x_un : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
    refine ⟨x_un, ?_⟩
    rw [ha_eq x_un]
    have hx0 : x_un 0 = 1 := by simp [x_un]
    have hx1 : x_un 1 = 1 := by simp [x_un]
    rw [hx0, hx1]
    positivity
  obtain ⟨hu_cont, hu_box, hu0, _, hex, hgas⟩ :=
    leyvaHyperbox_globalAsymptoticallyStable hrNeg hrPos hε hf_cont hf0 hG_cont
      (isProperLyapunov_quadraticLyapunov 2) hclf hscp
  exact ⟨h_un, hclf, hscp, hu_cont, hu_box, hu0, hex, hgas⟩

end LeyvaHyperbox

end Papers.arxiv_2112_02451
