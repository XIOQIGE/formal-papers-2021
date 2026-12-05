module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.InverseSelfSimilarFlows
public import Papers.arxiv_2109_03677.OdeSystem

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# ODE Correspondence for Self-Similar CF and ICF Solutions

Formalization of Propositions `c4p1`, `c4p2` (repaired on regions $H, C, S$), Remark `ob1`,
and Proposition `propinvers` (with ODE system `\eqref{s3}`) from Section 2 of
`Self_similar_cone2021.tex`.

## Main declarations

- `canonicalEi`, `cor_selfSimilar_reduce_to_canonicalEi`: canonical vectors $e_1, e_2, e_3$ and
  orbit/orientation reduction of nonzero $v \in \mathbb{R}_1^3 \setminus \{0\}$.
- `prop_c4p1`: equivalence between $k(s) = c + a \tau(s)$ along a unit-speed spacelike curve and
  system `\eqref{s2}` (`\eqref{c4e1}`–`\eqref{e_i2}`).
- `prop_c4p2`: repaired curve reconstruction from a solution of `\eqref{s2}` in $H, C, S$ via the
  Frenet linear ODE integrated by `ODE.nonautFlowGlobal`.
- `remark_ob1`: coordinate and Euclidean-height interpretations of $\alpha(s)$ and $\eta(s)$.
- `icfVecField`, `IsIcfSsSolOn`, `prop_propinvers`: ODE system `\eqref{s3}` and bidirectional
  correspondence for self-similar ICF curves.

## Source correspondence & errata

- `Self_similar_cone2021.tex` Section 2 (`\label{c4p1}`, `\label{c4p2}`, `\label{ob1}`,
  `\label{propinvers}`, `\eqref{s3}`, lines 380–490).
- `Proposition c4p2` (lines 439–445): requires $\alpha(0) < 0$ when $e = e_1$ (i.e.
  $\psi(0) \in H$) and $\alpha(0) \le 0, \eta(0) \ge 0$ when $e = e_2$ (i.e. $\psi(0) \in C$);
  without these sign conditions no $Q_+^2$-curve exists (counterexample in `Errata.lean`).
- `Proposition propinvers` (line 489): `\tilde{\eta}(s) = \langle \tilde{T}(s), e \rangle` in
  the source denotes $\langle \tilde{Y}(s), e \rangle$.
-/

public section

open Filter Function Set Topology
open scoped ContDiff

namespace Papers.arxiv_2109_03677

/-! ### 1. Canonical Vectors and Orbit Reduction -/

/-- Canonical reference vectors $e_0 = (1,0,0), e_1 = (1,1,0), e_2 = (0,0,1)$ (`\eqref{e_i}`). -/
def canonicalEi : Fin 3 → (Fin 3 → ℝ) := ![e1Vec, e2Vec, e3Vec]

@[simp] lemma canonicalEi_zero : canonicalEi 0 = e1Vec := by rw [canonicalEi]; rfl
@[simp] lemma canonicalEi_one : canonicalEi 1 = e2Vec := by rw [canonicalEi]; rfl
@[simp] lemma canonicalEi_two : canonicalEi 2 = e3Vec := by rw [canonicalEi]; rfl

lemma canonicalEi_ne_zero (i : Fin 3) : canonicalEi i ≠ 0 := by
  fin_cases i
  · intro h
    have h0 : canonicalEi 0 0 = 0 := congrFun h 0
    rw [canonicalEi_zero, e1Vec_def] at h0; simp at h0
  · intro h
    have h0 : canonicalEi 1 0 = 0 := congrFun h 0
    rw [canonicalEi_one, e2Vec_def] at h0; simp at h0
  · intro h
    have h2 : canonicalEi 2 2 = 0 := congrFun h 2
    rw [canonicalEi_two, e3Vec_def] at h2; simp at h2

lemma minkowski3Inner_canonicalEi_self (i : Fin 3) :
    minkowski3Inner (canonicalEi i) (canonicalEi i) =
      match i with | 0 => -1 | 1 => 0 | 2 => 1 := by
  fin_cases i
  · change minkowski3Inner (canonicalEi 0) (canonicalEi 0) = -1
    rw [canonicalEi_zero]; exact minkowski3Inner_e1Vec_self
  · change minkowski3Inner (canonicalEi 1) (canonicalEi 1) = 0
    rw [canonicalEi_one]; exact minkowski3Inner_e2Vec_self
  · change minkowski3Inner (canonicalEi 2) (canonicalEi 2) = 1
    rw [canonicalEi_two]; exact minkowski3Inner_e3Vec_self

/-- **Orbit and orientation reduction**: given any nonzero $v \in \mathbb{R}_1^3 \setminus \{0\}$
and a spacelike curve $X : I \to Q_+^2$ satisfying $k = c + \langle T, v \rangle$, there exist
$Q \in O_1^+(3)$, $a > 0$, $\sigma \in \{1, -1\}$, and $i \in \{0, 1, 2\}$ such that the
transformed curve $\tilde{X}(u) = Q(X(\sigma u))$ on $\sigma \cdot I$ satisfies
$\tilde{k}(u) = c + a \langle \tilde{T}(u), e_i \rangle$. -/
theorem cor_selfSimilar_reduce_to_canonicalEi {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} {v : Fin 3 → ℝ}
    {c : ℝ} (hX : IsSpacelikeCurveOn X I) (hv : v ≠ 0)
    (hk : ∀ s ∈ I, curvature X s = c + minkowski3Inner (unitTangent X s) v) :
    ∃ (Q : O13) (a σ : ℝ) (i : Fin 3), IsPosLightConeIsometry Q ∧ 0 < a ∧ (σ = 1 ∨ σ = -1) ∧
      let Xtilde : ℝ → Fin 3 → ℝ :=
        fun u ↦ (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X (σ * u))
      let Itilde : Set ℝ := (fun u ↦ σ * u) ⁻¹' I
      IsSpacelikeCurveOn Xtilde Itilde ∧
        ∀ u ∈ Itilde, curvature Xtilde u = c + a * minkowski3Inner (unitTangent Xtilde u)
          (canonicalEi i) := by
  obtain ⟨Q, hQ, a, σ, ha, hσ, horb⟩ := exists_posLightConeIsometry_map_eq hv
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let X₁ : ℝ → Fin 3 → ℝ := fun u ↦ X (σ * u)
  let I₁ : Set ℝ := (fun u ↦ σ * u) ⁻¹' I
  have hI₁_open : IsOpen I₁ := hX.isOpen.preimage (continuous_const.mul continuous_id)
  have hI₁_ord : I₁.OrdConnected := ⟨fun u₁ hu₁ u₂ hu₂ u hu ↦ by
    change σ * u ∈ I
    rcases hσ with rfl | rfl
    · exact hX.ordConnected.out hu₁ hu₂ ⟨by simpa using hu.1, by simpa using hu.2⟩
    · exact hX.ordConnected.out hu₂ hu₁ ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩
  have hI₁_ne : I₁.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hX.nonempty
    exact ⟨σ * s₀, by change σ * (σ * s₀) ∈ I; rw [← mul_assoc, hσsq, one_mul]; exact hs₀⟩
  have hX₁_sm : ContDiffOn ℝ ∞ X₁ I₁ :=
    hX.contDiffOn.comp (contDiff_const.mul contDiff_id).contDiffOn fun _ hu ↦ hu
  have hX₁_d : ∀ u ∈ I₁, deriv X₁ u = σ • deriv X (σ * u) := fun u hu ↦ by
    have hd := (hX.hasDerivAt_X hu).scomp u (by simpa using (hasDerivAt_id u).const_mul σ)
    simpa only [X₁, Function.comp_def] using hd.deriv
  have hX₁_sp : IsSpacelikeCurveOn X₁ I₁ := by
    refine IsSpacelikeCurveOn.mk hI₁_open hI₁_ord hI₁_ne hX₁_sm (fun _ hu ↦ hX.mem_posLightCone hu)
      fun u hu ↦ ?_
    rw [hX₁_d u hu, minkowski3Inner_smul_left, minkowski3Inner_smul_right, ← mul_assoc, hσsq,
      one_mul]
    exact hX.inner_deriv_pos hu
  have hX₁_frame : ∀ u ∈ I₁,
      unitTangent X₁ u = σ • unitTangent X (σ * u) ∧ curvature X₁ u = curvature X (σ * u) := by
    intro u hu
    have hT_ev : ∀ v ∈ I₁, unitTangent X₁ v = σ • unitTangent X (σ * v) := fun v hv ↦ by
      rw [unitTangent_def, hX₁_d v hv, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
        ← mul_assoc, hσsq, one_mul, unitTangent_def, smul_smul, mul_comm _ σ, ← smul_smul]
    have hTu := hT_ev u hu
    have hT_nhds : unitTangent X₁ =ᶠ[𝓝 u] fun v ↦ σ • unitTangent X (σ * v) := by
      filter_upwards [hI₁_open.mem_nhds hu] with v hv; exact hT_ev v hv
    have hdT_X : HasDerivAt (unitTangent X) (deriv (unitTangent X) (σ * u)) (σ * u) :=
      ((contDiffOn_unitTangent_of_isSpacelike hX).differentiableOn (by simp) (σ * u)
        hu).differentiableAt (hX.isOpen.mem_nhds hu) |>.hasDerivAt
    have hdT₁ : deriv (unitTangent X₁) u = σ ^ 2 • deriv (unitTangent X) (σ * u) := by
      have hd := (hdT_X.scomp u (by simpa using (hasDerivAt_id u).const_mul σ)).const_smul σ
      have hd₁ : HasDerivAt (unitTangent X₁) (σ • (σ • deriv (unitTangent X) (σ * u))) u :=
        hd.congr_of_eventuallyEq hT_nhds
      simpa only [smul_smul, pow_two] using hd₁.deriv
    have harc₁ : arcDerivUnitTangent X₁ u = arcDerivUnitTangent X (σ * u) := by
      rw [arcDerivUnitTangent_def, hX₁_d u hu, minkowski3Inner_smul_left,
        minkowski3Inner_smul_right, ← mul_assoc, hσsq, one_mul, hdT₁, smul_smul,
        show σ ^ 2 = 1 by nlinarith [hσsq], mul_one, arcDerivUnitTangent_def]
    refine ⟨hTu, ?_⟩
    rw [curvature_def, harc₁, curvature_def]
  let Xtilde : ℝ → Fin 3 → ℝ :=
    fun u ↦ (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (X (σ * u))
  have hXtilde_sp : IsSpacelikeCurveOn Xtilde I₁ := by
    simpa [Xtilde, X₁] using isSpacelikeCurveOn_smul_o13 hX₁_sp one_pos hQ
  have hQ_frame : ∀ u ∈ I₁,
      unitTangent Xtilde u = (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (unitTangent X₁ u) ∧
      curvature Xtilde u = curvature X₁ u := fun u hu ↦ by
    obtain ⟨hT, _, hkQ, _⟩ := frame_smul_o13 hX₁_sp one_pos Q hu
    exact ⟨by simpa [Xtilde, X₁] using hT, by simpa [Xtilde, X₁] using hkQ⟩
  have finish : ∀ (i : Fin 3),
      (Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) v = (σ * a) • canonicalEi i →
      ∀ u ∈ I₁, curvature Xtilde u =
        c + a * minkowski3Inner (unitTangent Xtilde u) (canonicalEi i) := by
    intro i hQeq u hu
    rw [(hQ_frame u hu).2, (hX₁_frame u hu).2, hk (σ * u) hu, (hQ_frame u hu).1,
      (hX₁_frame u hu).1]
    have h1 : minkowski3Inner ((Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (σ • unitTangent X (σ * u)))
        (canonicalEi i) =
        σ * minkowski3Inner ((Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (unitTangent X (σ * u)))
          (canonicalEi i) := by
      rw [map_smul, minkowski3Inner_smul_left]
    rw [h1]
    have h2 : a * (σ * minkowski3Inner ((Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
        (unitTangent X (σ * u))) (canonicalEi i)) =
        minkowski3Inner ((Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (unitTangent X (σ * u)))
          ((σ * a) • canonicalEi i) := by
      rw [minkowski3Inner_smul_right]; ring
    rw [h2, ← hQeq, o13_apply_inner]
  rcases horb with ⟨_, hQeq⟩ | ⟨_, hQeq⟩ | ⟨_, hσ1, hQeq⟩
  · exact ⟨Q, a, σ, 0, hQ, ha, hσ, hXtilde_sp, finish 0 (by simpa using hQeq)⟩
  · exact ⟨Q, a, σ, 1, hQ, ha, hσ, hXtilde_sp, finish 1 (by simpa using hQeq)⟩
  · exact ⟨Q, a, σ, 2, hQ, ha, hσ, hXtilde_sp, finish 2 (by simpa [hσ1] using hQeq)⟩

/-! ### 2. Unit-Speed ODE Correspondence (`Proposition c4p1`) -/

private lemma frame_inner_system {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hU : IsUnitSpeedOn X I) (e : Fin 3 → ℝ) :
    let α : ℝ → ℝ := fun s ↦ minkowski3Inner (X s) e
    let τ : ℝ → ℝ := fun s ↦ minkowski3Inner (unitTangent X s) e
    let η : ℝ → ℝ := fun s ↦ minkowski3Inner (assocCurve X s) e
    (∀ s ∈ I,
      HasDerivAt α (τ s) s ∧
      HasDerivAt τ (curvature X s * α s - η s) s ∧
      HasDerivAt η (-curvature X s * τ s) s) ∧
    (∀ s ∈ I, e = η s • X s + τ s • unitTangent X s + α s • assocCurve X s) ∧
    (∀ s ∈ I, ssInvariant (α s, τ s, η s) = minkowski3Inner e e) := by
  intro α τ η
  have hderiv : ∀ s ∈ I,
      HasDerivAt α (τ s) s ∧
      HasDerivAt τ (curvature X s * α s - η s) s ∧
      HasDerivAt η (-curvature X s * τ s) s := fun s hs ↦ by
    have hXd : HasDerivAt X (unitTangent X s) s := by
      rw [unitTangent_eq_deriv_of_unitSpeed hU hs]; exact hX.hasDerivAt_X hs
    have hTd := hasDerivAt_unitTangent_of_unitSpeed hX hU hs
    have hYd := hasDerivAt_assocCurve_of_unitSpeed hX hU hs
    refine ⟨?_, ?_, ?_⟩
    · have h := hasDerivAt_minkowski3Inner hXd (hasDerivAt_const s e)
      simpa only [α, τ, minkowski3Inner_zero_right, add_zero] using h
    · have h := hasDerivAt_minkowski3Inner hTd (hasDerivAt_const s e)
      simpa only [τ, α, η, minkowski3Inner_sub_left, minkowski3Inner_smul_left,
        minkowski3Inner_zero_right, add_zero] using h
    · have h := hasDerivAt_minkowski3Inner hYd (hasDerivAt_const s e)
      simpa only [η, τ, minkowski3Inner_smul_left, minkowski3Inner_zero_right, neg_mul,
        add_zero] using h
  have hexp : ∀ s ∈ I, e = η s • X s + τ s • unitTangent X s + α s • assocCurve X s :=
    fun s hs ↦ by
      have h := eq_frame_linearCombo (mem_posLightCone_iff.mp (hX.mem_posLightCone hs)).2.1
        (minkowski3Inner_assocCurve_self hX hs) (minkowski3Inner_unitTangent_self hX hs)
        (minkowski3Inner_X_unitTangent hX hs)
        (by rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX hs)
        (minkowski3Inner_X_assocCurve hX hs) e
      rwa [minkowski3Inner_comm e (assocCurve X s), minkowski3Inner_comm e (unitTangent X s),
        minkowski3Inner_comm e (X s)] at h
  have hinv : ∀ s ∈ I, ssInvariant (α s, τ s, η s) = minkowski3Inner e e := fun s hs ↦ by
    conv_rhs => rw [hexp s hs]
    simp only [minkowski3Inner_add_left, minkowski3Inner_add_right, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, (mem_posLightCone_iff.mp (hX.mem_posLightCone hs)).2.1,
      minkowski3Inner_assocCurve_self hX hs, minkowski3Inner_unitTangent_self hX hs,
      minkowski3Inner_X_unitTangent hX hs, minkowski3Inner_assocCurve_unitTangent hX hs,
      minkowski3Inner_X_assocCurve hX hs, ssInvariant_mk]
    rw [minkowski3Inner_comm (unitTangent X s) (X s), minkowski3Inner_X_unitTangent hX hs,
      minkowski3Inner_comm (assocCurve X s) (X s), minkowski3Inner_X_assocCurve hX hs,
      minkowski3Inner_comm (unitTangent X s) (assocCurve X s),
      minkowski3Inner_assocCurve_unitTangent hX hs]
    ring
  exact ⟨hderiv, hexp, hinv⟩

/-- Coordinate signs for a $Q_+^2$-curve along `canonicalEi`: any frame satisfies
$(\alpha, \tau, \eta) \in H$ (for $i = 0$), $\in C$ (for $i = 1$), and $\in S$ (for $i = 2$). -/
lemma frame_mem_region_canonicalEi {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hU : IsUnitSpeedOn X I) (i : Fin 3) {s : ℝ} (hs : s ∈ I) :
    let ψ : ℝ × ℝ × ℝ :=
      (minkowski3Inner (X s) (canonicalEi i),
       minkowski3Inner (unitTangent X s) (canonicalEi i),
       minkowski3Inner (assocCurve X s) (canonicalEi i))
    match i with
    | 0 => ψ ∈ setH
    | 1 => ψ ∈ setC
    | 2 => ψ ∈ setS := by
  intro ψ
  obtain ⟨_, hexp, hinv⟩ := frame_inner_system hX hU (canonicalEi i)
  have hne : ψ ≠ 0 := fun h0 ↦ by
    have h1 := hexp s hs
    have hα : ψ.1 = 0 := congrArg Prod.fst h0
    have hτ : ψ.2.1 = 0 := congrArg (fun p ↦ p.2.1) h0
    have hη : ψ.2.2 = 0 := congrArg (fun p ↦ p.2.2) h0
    change minkowski3Inner (X s) (canonicalEi i) = 0 at hα
    change minkowski3Inner (unitTangent X s) (canonicalEi i) = 0 at hτ
    change minkowski3Inner (assocCurve X s) (canonicalEi i) = 0 at hη
    dsimp only at h1
    rw [hα, hτ, hη, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h1
    exact canonicalEi_ne_zero i h1
  have hinv_s := hinv s hs
  rw [minkowski3Inner_canonicalEi_self] at hinv_s
  fin_cases i
  · have hp := (mem_posLightCone_iff.mp (hX.mem_posLightCone hs)).2.2
    have hα : minkowski3Inner (X s) (canonicalEi 0) = -(X s 0) := by
      rw [canonicalEi_zero, e1Vec_def, minkowski3Inner_apply]; simp
    exact mem_setH_iff.mpr ⟨hinv_s, by
      change minkowski3Inner (X s) (canonicalEi 0) < 0; linarith⟩
  · have he2 : e2Vec ∈ posLightCone := by
      rw [posLightCone_eq_coord, e2Vec_def]; norm_num
    have hα_le : ψ.1 ≤ 0 := by
      simpa [ψ] using minkowski3Inner_nonpos_of_mem_posLightCone (hX.mem_posLightCone hs) he2
    have hη_ge : 0 ≤ ψ.2.2 := by
      have hY := assocCurve_mem_negLightCone hX hs
      have hpos : -assocCurve X s ∈ posLightCone := neg_mem_posLightCone_iff.mpr hY
      have hle := minkowski3Inner_nonpos_of_mem_posLightCone hpos he2
      rw [minkowski3Inner_neg_left] at hle
      change 0 ≤ minkowski3Inner (assocCurve X s) (canonicalEi 1)
      rw [canonicalEi_one]; linarith
    exact mem_setC_iff.mpr ⟨hne, hinv_s, hα_le, hη_ge⟩
  · exact mem_setS_iff.mpr hinv_s

/-- **Proposition `c4p1`** (`\label{c4p1}`, lines 380–412): along a unit-speed spacelike curve
$X : I \to Q_+^2$ ($0 \in I$) and canonical vector $e = e_i$, let
$\psi(s) = (\alpha(s), \tau(s), \eta(s)) = (\langle X(s), e \rangle, \langle T(s), e \rangle,
\langle Y(s), e \rangle)$. For $a > 0$ and $c \in \mathbb{R}$, $k(s) = c + a \tau(s)$ on $I$
iff $\psi$ solves `\eqref{s2}` (`\eqref{c4e1}`) on $I$ with $\psi(0) \neq 0$ and
$2\alpha(0)\eta(0) + \tau^2(0) = \langle e, e \rangle \in \{-1, 0, 1\}$, in which case $X$ is
self-similar for the CF and $\psi(s)$ remains in $H, C,$ or $S$ for all $s \in I$. -/
theorem prop_c4p1 (i : Fin 3) {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} {a c : ℝ}
    (hX : IsSpacelikeCurveOn X I) (hU : IsUnitSpeedOn X I) (h0I : (0 : ℝ) ∈ I) (ha : 0 < a) :
    let e := canonicalEi i
    let ψ : ℝ → ℝ × ℝ × ℝ :=
      fun s ↦ (minkowski3Inner (X s) e, minkowski3Inner (unitTangent X s) e,
        minkowski3Inner (assocCurve X s) e)
    ((∀ s ∈ I, curvature X s = c + a * (ψ s).2.1) ↔
      (IsSsSolOn a c ψ I ∧ ψ 0 ≠ 0 ∧ ssInvariant (ψ 0) = minkowski3Inner e e)) ∧
    ((∀ s ∈ I, curvature X s = c + a * (ψ s).2.1) →
      IsSelfSimilarCurvatureFlowSol X I ∧
      (∀ s ∈ I, ssInvariant (ψ s) = minkowski3Inner e e) ∧
      (∀ s ∈ I, match i with | 0 => ψ s ∈ setH | 1 => ψ s ∈ setC | 2 => ψ s ∈ setS)) := by
  intro e ψ
  obtain ⟨hderiv, hexp, hinv⟩ := frame_inner_system hX hU e
  have hne0 : ψ 0 ≠ 0 := fun h0 ↦ by
    have h1 := hexp 0 h0I
    have hα : (ψ 0).1 = 0 := congrArg Prod.fst h0
    have hτ : (ψ 0).2.1 = 0 := congrArg (fun p ↦ p.2.1) h0
    have hη : (ψ 0).2.2 = 0 := congrArg (fun p ↦ p.2.2) h0
    change minkowski3Inner (X 0) e = 0 at hα
    change minkowski3Inner (unitTangent X 0) e = 0 at hτ
    change minkowski3Inner (assocCurve X 0) e = 0 at hη
    dsimp only at h1
    rw [hα, hτ, hη, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h1
    exact canonicalEi_ne_zero i h1
  have hiff : (∀ s ∈ I, curvature X s = c + a * (ψ s).2.1) ↔
      (IsSsSolOn a c ψ I ∧ ψ 0 ≠ 0 ∧ ssInvariant (ψ 0) = minkowski3Inner e e) := by
    constructor
    · intro hk
      refine ⟨isSsSolOn_iff.mpr ⟨hX.isOpen, hX.ordConnected, h0I, fun s hs ↦ ?_⟩,
        hne0, hinv 0 h0I⟩
      obtain ⟨hα, hτ, hη⟩ := hderiv s hs
      rw [hk s hs] at hτ hη
      have hα' : HasDerivAt (fun t ↦ (ψ t).1) (ψ s).2.1 s := hα
      have hτ' : HasDerivAt (fun t ↦ (ψ t).2.1)
          ((c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2) s := hτ
      have hη' : HasDerivAt (fun t ↦ (ψ t).2.2) (-(c + a * (ψ s).2.1) * (ψ s).2.1) s :=
        hη.congr_deriv (by dsimp only [ψ])
      rw [ssVecField_def]
      exact hα'.prodMk (hτ'.prodMk hη')
    · rintro ⟨hsol, _, _⟩ s hs
      by_contra hne
      have hk_cont : ContinuousOn (fun t ↦ c + a * (ψ t).2.1 - curvature X t) I :=
        ((continuousOn_const.add (continuousOn_const.mul
          ((continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn))).sub
          (contDiffOn_curvature_of_isSpacelike hX).continuousOn)
      have hopen : IsOpen {t ∈ I | c + a * (ψ t).2.1 - curvature X t ≠ 0} :=
        hk_cont.isOpen_inter_preimage hX.isOpen isOpen_ne
      have hmem : s ∈ {t ∈ I | c + a * (ψ t).2.1 - curvature X t ≠ 0} := ⟨hs, fun h0 ↦ hne (by
        linarith)⟩
      have hvanish : ∀ t ∈ {t ∈ I | c + a * (ψ t).2.1 - curvature X t ≠ 0},
          (ψ t).1 = 0 ∧ (ψ t).2.1 = 0 := fun t ⟨ht, htn⟩ ↦ by
        obtain ⟨_, hτ_curv, _⟩ := hderiv t ht
        have hτ_sol := hasDerivAt_tau hsol ht
        have hτ_eq := hτ_curv.unique hτ_sol
        have hη_eq := (hderiv t ht).2.2.unique (hasDerivAt_eta hsol ht)
        have hmul1 : (c + a * (ψ t).2.1 - curvature X t) * (ψ t).1 = 0 := by linarith
        have hmul2 : (c + a * (ψ t).2.1 - curvature X t) * (ψ t).2.1 = 0 := by linarith
        exact ⟨(mul_eq_zero.mp hmul1).resolve_left htn, (mul_eq_zero.mp hmul2).resolve_left htn⟩
      have hτ_nhds : (fun t ↦ (ψ t).2.1) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with t ht; exact (hvanish t ht).2
      have hdτ0 : deriv (fun t ↦ (ψ t).2.1) s = 0 := by
        rw [hτ_nhds.deriv_eq, deriv_const']
      have hη0 : (ψ s).2.2 = 0 := by
        have hd := (hderiv s hs).2.1.deriv
        change deriv (fun t ↦ (ψ t).2.1) s = curvature X s * (ψ s).1 - (ψ s).2.2 at hd
        rw [(hvanish s hmem).1, hdτ0] at hd
        linarith
      have he0 := hexp s hs
      change e = (ψ s).2.2 • X s + (ψ s).2.1 • unitTangent X s + (ψ s).1 • assocCurve X s at he0
      rw [(hvanish s hmem).1, (hvanish s hmem).2, hη0, zero_smul, zero_smul, zero_smul, add_zero,
        add_zero] at he0
      exact canonicalEi_ne_zero i he0
  refine ⟨hiff, fun hk ↦ ⟨(thm_c3t2 hX).1.mpr ⟨a • e, c, smul_ne_zero ha.ne'
    (canonicalEi_ne_zero i), fun s hs ↦ by
      rw [hk s hs, minkowski3Inner_smul_right]⟩, fun s hs ↦ hinv s hs,
    fun s hs ↦ frame_mem_region_canonicalEi hX hU i hs⟩⟩

/-! ### 3. Curve Reconstruction (`Proposition c4p2`, Repaired) -/

private lemma exists_frame_init_of_mem_region (i : Fin 3) {ψ₀ : ℝ × ℝ × ℝ}
    (hψ₀ : match i with | 0 => ψ₀ ∈ setH | 1 => ψ₀ ∈ setC | 2 => ψ₀ ∈ setS) :
    ∃ X₀ T₀ Y₀ : Fin 3 → ℝ,
      X₀ ∈ posLightCone ∧ minkowski3Inner Y₀ Y₀ = 0 ∧ minkowski3Inner T₀ T₀ = 1 ∧
      minkowski3Inner X₀ T₀ = 0 ∧ minkowski3Inner T₀ Y₀ = 0 ∧ minkowski3Inner X₀ Y₀ = 1 ∧
      minkowski3Inner X₀ (canonicalEi i) = ψ₀.1 ∧
      minkowski3Inner T₀ (canonicalEi i) = ψ₀.2.1 ∧
      minkowski3Inner Y₀ (canonicalEi i) = ψ₀.2.2 := by
  rcases ψ₀ with ⟨α₀, τ₀, η₀⟩
  fin_cases i
  · change (α₀, τ₀, η₀) ∈ setH at hψ₀
    obtain ⟨hinv, hα⟩ := mem_setH_iff.mp hψ₀
    rw [ssInvariant_mk] at hinv
    let X₀ : Fin 3 → ℝ := ![-α₀, -α₀, 0]
    let T₀ : Fin 3 → ℝ := ![-τ₀, -τ₀, 1]
    let Y₀ : Fin 3 → ℝ := ![-η₀, -η₀ - α₀⁻¹, -(τ₀ * α₀⁻¹)]
    refine ⟨X₀, T₀, Y₀, posLightCone_eq_coord.mpr ⟨by simp [X₀]; linarith, by simp [X₀]⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Y₀, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hαne : α₀ ≠ 0 := hα.ne
      field_simp [hαne]; linarith
    · simp [T₀, minkowski3Inner_apply]
    · simp [X₀, T₀, minkowski3Inner_apply]
    · simp only [T₀, Y₀, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · simp only [X₀, Y₀, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hαne : α₀ ≠ 0 := hα.ne
      field_simp [hαne]; ring
    · simp [X₀, canonicalEi_zero, e1Vec_def, minkowski3Inner_apply]
    · simp [T₀, canonicalEi_zero, e1Vec_def, minkowski3Inner_apply]
    · simp [Y₀, canonicalEi_zero, e1Vec_def, minkowski3Inner_apply]
  · change (α₀, τ₀, η₀) ∈ setC at hψ₀
    obtain ⟨hne, hinv, hα, hη⟩ := mem_setC_iff.mp hψ₀
    rw [ssInvariant_mk] at hinv
    rcases lt_or_eq_of_le hα with hαneg | hα0
    · let X₀ : Fin 3 → ℝ := ![-α₀ / 2, α₀ / 2, 0]
      let T₀ : Fin 3 → ℝ := ![-τ₀ / 2, τ₀ / 2, 1]
      let Y₀ : Fin 3 → ℝ := ![α₀⁻¹ - η₀ / 2, α₀⁻¹ + η₀ / 2, -(τ₀ * α₀⁻¹)]
      refine ⟨X₀, T₀, Y₀, posLightCone_eq_coord.mpr ⟨by simp [X₀]; linarith, by simp [X₀]; ring⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Y₀, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hαne : α₀ ≠ 0 := hαneg.ne
        field_simp [hαne]; linarith
      · simp [T₀, minkowski3Inner_apply]; ring
      · simp [X₀, T₀, minkowski3Inner_apply]; ring
      · simp only [T₀, Y₀, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      · simp only [X₀, Y₀, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hαne : α₀ ≠ 0 := hαneg.ne
        field_simp [hαne]; ring
      · simp [X₀, canonicalEi_one, e2Vec_def, minkowski3Inner_apply]; ring
      · simp [T₀, canonicalEi_one, e2Vec_def, minkowski3Inner_apply]; ring
      · simp [Y₀, canonicalEi_one, e2Vec_def, minkowski3Inner_apply]; ring
    · subst hα0
      have hτ0 : τ₀ = 0 := by
        have hsq : τ₀ ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hsq
      subst hτ0
      have hηpos : 0 < η₀ := lt_of_le_of_ne hη fun h0 ↦ hne (by simp [← h0])
      let X₀ : Fin 3 → ℝ := ![η₀⁻¹, η₀⁻¹, 0]
      let T₀ : Fin 3 → ℝ := ![0, 0, 1]
      let Y₀ : Fin 3 → ℝ := ![-η₀ / 2, η₀ / 2, 0]
      refine ⟨X₀, T₀, Y₀, posLightCone_eq_coord.mpr ⟨by
        change 0 < η₀⁻¹; positivity, by simp [X₀]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Y₀, minkowski3Inner_apply]; ring
      · simp [T₀, minkowski3Inner_apply]
      · simp [X₀, T₀, minkowski3Inner_apply]
      · simp [T₀, Y₀, minkowski3Inner_apply]
      · simp only [X₀, Y₀, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hηpos.ne']; ring
      · simp [X₀, canonicalEi_one, e2Vec_def, minkowski3Inner_apply]
      · simp [T₀, canonicalEi_one, e2Vec_def, minkowski3Inner_apply]
      · simp [Y₀, canonicalEi_one, e2Vec_def, minkowski3Inner_apply]; ring
  · change (α₀, τ₀, η₀) ∈ setS at hψ₀
    rw [mem_setS_iff, ssInvariant_mk] at hψ₀
    by_cases hα0 : α₀ = 0
    · subst hα0
      have hτsq : τ₀ ^ 2 = 1 := by linarith
      let X₀ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
      let T₀ : Fin 3 → ℝ := ![-(τ₀ * η₀ / 2), -(τ₀ * η₀ / 2), τ₀]
      let Y₀ : Fin 3 → ℝ := ![-1 - η₀ ^ 2 / 4, 1 - η₀ ^ 2 / 4, η₀]
      refine ⟨X₀, T₀, Y₀, posLightCone_eq_coord.mpr ⟨by simp [X₀], by simp [X₀]⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Y₀, minkowski3Inner_apply]; ring
      · simp only [T₀, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        linarith
      · simp [X₀, T₀, minkowski3Inner_apply]
      · simp [T₀, Y₀, minkowski3Inner_apply]; ring
      · simp [X₀, Y₀, minkowski3Inner_apply]; ring
      · simp [X₀, canonicalEi_two, e3Vec_def, minkowski3Inner_apply]
      · simp [T₀, canonicalEi_two, e3Vec_def, minkowski3Inner_apply]
      · simp [Y₀, canonicalEi_two, e3Vec_def, minkowski3Inner_apply]
    · let X₀ : Fin 3 → ℝ := ![(1 + α₀ ^ 2) / 2, (1 - α₀ ^ 2) / 2, α₀]
      let uT : ℝ := (1 + τ₀) / α₀
      let vT : ℝ := α₀ * (τ₀ - 1)
      let T₀ : Fin 3 → ℝ := ![(uT + vT) / 2, (uT - vT) / 2, τ₀]
      let Y₀ : Fin 3 → ℝ := α₀⁻¹ • (e3Vec - η₀ • X₀ - τ₀ • T₀)
      have hXX : minkowski3Inner X₀ X₀ = 0 := by
        simp [X₀, minkowski3Inner_apply]; ring
      have hTT : minkowski3Inner T₀ T₀ = 1 := by
        simp only [T₀, uT, vT, minkowski3Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hα0]; ring
      have hXT : minkowski3Inner X₀ T₀ = 0 := by
        simp only [X₀, T₀, uT, vT, minkowski3Inner_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hα0]; ring
      have hXe : minkowski3Inner X₀ e3Vec = α₀ := by
        simp [X₀, e3Vec_def, minkowski3Inner_apply]
      have hTe : minkowski3Inner T₀ e3Vec = τ₀ := by
        simp [T₀, e3Vec_def, minkowski3Inner_apply]
      have hXY : minkowski3Inner X₀ Y₀ = 1 := by
        simp only [Y₀, minkowski3Inner_smul_right, minkowski3Inner_sub_right, hXe, hXX, hXT]
        field_simp [hα0]; ring
      have hTY : minkowski3Inner T₀ Y₀ = 0 := by
        simp only [Y₀, minkowski3Inner_smul_right, minkowski3Inner_sub_right, hTe,
          minkowski3Inner_comm T₀ X₀, hXT, hTT]
        ring
      have hYe : minkowski3Inner Y₀ e3Vec = η₀ := by
        simp only [Y₀, minkowski3Inner_smul_left, minkowski3Inner_sub_left,
          minkowski3Inner_e3Vec_self, hXe, hTe]
        field_simp [hα0]; linarith
      have hYY : minkowski3Inner Y₀ Y₀ = 0 := by
        have h1 : minkowski3Inner e3Vec Y₀ =
            η₀ * minkowski3Inner X₀ Y₀ + τ₀ * minkowski3Inner T₀ Y₀ +
              α₀ * minkowski3Inner Y₀ Y₀ := by
          have hdecomp : e3Vec = η₀ • X₀ + τ₀ • T₀ + α₀ • Y₀ := by
            simp only [Y₀, smul_inv_smul₀ hα0]; abel
          conv_lhs => rw [hdecomp]
          simp only [minkowski3Inner_add_left, minkowski3Inner_smul_left]
        rw [minkowski3Inner_comm e3Vec Y₀, hYe, hXY, hTY, mul_one, mul_zero, add_zero] at h1
        exact (mul_eq_zero.mp (by linarith)).resolve_left hα0
      refine ⟨X₀, T₀, Y₀, posLightCone_eq_coord.mpr ⟨by
        change 0 < (1 + α₀ ^ 2) / 2; positivity, by simp [X₀]; ring⟩,
        hYY, hTT, hXT, hTY, hXY, ?_, ?_, ?_⟩
      · change minkowski3Inner X₀ (canonicalEi 2) = α₀; rw [canonicalEi_two]; exact hXe
      · change minkowski3Inner T₀ (canonicalEi 2) = τ₀; rw [canonicalEi_two]; exact hTe
      · change minkowski3Inner Y₀ (canonicalEi 2) = η₀; rw [canonicalEi_two]; exact hYe

private abbrev FrenetState := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

private def frenetField (k : ℝ → ℝ) (s : ℝ) (z : FrenetState) : FrenetState :=
  (z.2.1, k s • z.1 - z.2.2, -(k s) • z.2.1)

private def frameResidualField (k : ℝ → ℝ) (s : ℝ) (d : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![2 * d 3, -2 * k s * d 4, 2 * k s * d 3 - 2 * d 4, d 2 + k s * d 0 - d 5,
    k s * d 5 - d 1 - k s * d 2, d 4 - k s * d 3]

private lemma exists_unitSpeed_curve_of_curvature {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    {k : ℝ → ℝ} (hk_smooth : ContDiffOn ℝ ∞ k I) {X₀ T₀ Y₀ : Fin 3 → ℝ}
    (hX₀ : X₀ ∈ posLightCone) (hY₀ : minkowski3Inner Y₀ Y₀ = 0)
    (hT₀ : minkowski3Inner T₀ T₀ = 1) (hXT₀ : minkowski3Inner X₀ T₀ = 0)
    (hTY₀ : minkowski3Inner T₀ Y₀ = 0) (hXY₀ : minkowski3Inner X₀ Y₀ = 1) :
    ∃ X : ℝ → Fin 3 → ℝ, IsSpacelikeCurveOn X I ∧ IsUnitSpeedOn X I ∧
      X 0 = X₀ ∧ unitTangent X 0 = T₀ ∧ assocCurve X 0 = Y₀ ∧
      ∀ s ∈ I, curvature X s = k s := by
  have hk_cont : ContinuousOn k I := hk_smooth.continuousOn
  let Z : ℝ → FrenetState := ODE.nonautFlowGlobal (frenetField k) 0 (X₀, T₀, Y₀)
  have hZ0 : Z 0 = (X₀, T₀, Y₀) := ODE.nonautFlowGlobal_init _ _ _
  have hIcc_sub : ∀ s ∈ I, ∃ a b K₀ : ℝ, (0 : ℝ) ∈ Icc a b ∧ s ∈ Ioo a b ∧ Icc a b ⊆ I ∧
      0 ≤ K₀ ∧ ∀ t ∈ Icc a b, |k t| ≤ K₀ := fun s hs ↦ by
    obtain ⟨δ₀, hδ₀, hb0⟩ := Metric.isOpen_iff.mp hI_open 0 h0I
    obtain ⟨δs, hδs, hbs⟩ := Metric.isOpen_iff.mp hI_open s hs
    let δ : ℝ := min (δ₀ / 2) (δs / 2)
    have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hδs)
    let a : ℝ := min 0 s - δ
    let b : ℝ := max 0 s + δ
    have haI : a ∈ I := by
      rcases le_total 0 s with hle | hle
      · dsimp only [a]; rw [min_eq_left hle]; exact hb0 (by
          rw [Metric.mem_ball, Real.dist_eq, zero_sub, sub_zero, abs_neg, abs_of_pos hδ]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))
      · dsimp only [a]; rw [min_eq_right hle]; exact hbs (by
          rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδs))
    have hbI : b ∈ I := by
      rcases le_total 0 s with hle | hle
      · dsimp only [b]; rw [max_eq_right hle]; exact hbs (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδs))
      · dsimp only [b]; rw [max_eq_left hle]; exact hb0 (by
          rw [Metric.mem_ball, Real.dist_eq, zero_add, sub_zero, abs_of_pos hδ]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))
    have hab : Icc a b ⊆ I := hI_ord.out haI hbI
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hk_cont.mono hab)
    refine ⟨a, b, max M 0, ⟨by linarith [min_le_left 0 s], by linarith [le_max_left 0 s]⟩,
      ⟨by linarith [min_le_right 0 s], by linarith [le_max_right 0 s]⟩, hab, le_max_right _ _,
      fun t ht ↦ ((Real.norm_eq_abs (k t)) ▸ hM t ht).trans (le_max_left _ _)⟩
  have hF_lip : ∀ {a b K₀ : ℝ}, Icc a b ⊆ I → (∀ t ∈ Icc a b, |k t| ≤ K₀) → 0 ≤ K₀ →
      ContinuousOn (uncurry (frenetField k)) (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, ∀ x y : FrenetState,
        ‖frenetField k t x - frenetField k t y‖ ≤ (K₀ + 1) * ‖x - y‖ := by
    intro a b K₀ hab hK hK0
    constructor
    · have hk_ab : ContinuousOn (fun p : ℝ × FrenetState ↦ k p.1) (Icc a b ×ˢ univ) :=
        (hk_cont.mono hab).comp continuousOn_fst fun p hp ↦ hp.1
      have h1 : ContinuousOn (fun p : ℝ × FrenetState ↦ p.2.1) (Icc a b ×ˢ univ) :=
        (continuous_fst.comp continuous_snd).continuousOn
      have h2 : ContinuousOn (fun p : ℝ × FrenetState ↦ p.2.2.1) (Icc a b ×ˢ univ) :=
        ((continuous_fst.comp continuous_snd).comp continuous_snd).continuousOn
      have h3 : ContinuousOn (fun p : ℝ × FrenetState ↦ p.2.2.2) (Icc a b ×ˢ univ) :=
        ((continuous_snd.comp continuous_snd).comp continuous_snd).continuousOn
      exact h2.prodMk (((hk_ab.smul h1).sub h3).prodMk (hk_ab.neg.smul h2))
    · intro t ht x y
      have hk_le : |k t| ≤ K₀ := hK t ht
      have hnx1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := by simp [Prod.norm_def]
      have hnx2 : ‖x.2.1 - y.2.1‖ ≤ ‖x - y‖ := by
        have h1 : ‖x.2.1 - y.2.1‖ ≤ ‖x.2 - y.2‖ := by simp [Prod.norm_def]
        have h2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := by simp [Prod.norm_def]
        exact h1.trans h2
      have hnx3 : ‖x.2.2 - y.2.2‖ ≤ ‖x - y‖ := by
        have h1 : ‖x.2.2 - y.2.2‖ ≤ ‖x.2 - y.2‖ := by simp [Prod.norm_def]
        have h2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := by simp [Prod.norm_def]
        exact h1.trans h2
      have hb1 : ‖x.2.1 - y.2.1‖ ≤ (K₀ + 1) * ‖x - y‖ :=
        hnx2.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
      have hb2 : ‖(k t • x.1 - x.2.2) - (k t • y.1 - y.2.2)‖ ≤ (K₀ + 1) * ‖x - y‖ := by
        calc ‖(k t • x.1 - x.2.2) - (k t • y.1 - y.2.2)‖
            = ‖k t • (x.1 - y.1) - (x.2.2 - y.2.2)‖ := by
              congr 1; simp [smul_sub]; abel
          _ ≤ ‖k t • (x.1 - y.1)‖ + ‖x.2.2 - y.2.2‖ := norm_sub_le _ _
          _ = |k t| * ‖x.1 - y.1‖ + ‖x.2.2 - y.2.2‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ K₀ * ‖x - y‖ + 1 * ‖x - y‖ := add_le_add
              (mul_le_mul hk_le hnx1 (norm_nonneg _) hK0) (by simpa using hnx3)
          _ = (K₀ + 1) * ‖x - y‖ := by ring
      have hb3 : ‖-(k t) • x.2.1 - -(k t) • y.2.1‖ ≤ (K₀ + 1) * ‖x - y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg]
        exact (mul_le_mul hk_le hnx2 (norm_nonneg _) hK0).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      exact max_le hb1 (max_le hb2 hb3)
  have hZ_deriv : ∀ s ∈ I, HasDerivAt Z (frenetField k s (Z s)) s := fun s hs ↦ by
    obtain ⟨a, b, K₀, h0ab, hsab, hab, hK0, hK⟩ := hIcc_sub s hs
    obtain ⟨hFc, hFl⟩ := hF_lip hab hK hK0
    have hev : Z =ᶠ[𝓝 s] ODE.nonautFlow (frenetField k) a b 0 (X₀, T₀, Y₀) := by
      filter_upwards [Icc_mem_nhds hsab.1 hsab.2] with t ht
      exact ODE.nonautFlowGlobal_eq_nonautFlow h0ab ht hFc hFl (X₀, T₀, Y₀)
    have hd := ODE.hasDerivAt_nonautFlow h0ab hFc hFl (X₀, T₀, Y₀) hsab
    have hZs : Z s = ODE.nonautFlow (frenetField k) a b 0 (X₀, T₀, Y₀) s :=
      ODE.nonautFlowGlobal_eq_nonautFlow h0ab (Ioo_subset_Icc_self hsab) hFc hFl (X₀, T₀, Y₀)
    rw [← hZs] at hd
    exact hd.congr_of_eventuallyEq hev
  let X : ℝ → Fin 3 → ℝ := fun s ↦ (Z s).1
  let T : ℝ → Fin 3 → ℝ := fun s ↦ (Z s).2.1
  let Y : ℝ → Fin 3 → ℝ := fun s ↦ (Z s).2.2
  have hXd : ∀ s ∈ I, HasDerivAt X (T s) s := fun s hs ↦
    ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ((Fin 3 → ℝ) × (Fin 3 → ℝ))).hasFDerivAt.comp_hasDerivAt
      s (hZ_deriv s hs)).congr_deriv (by simp [frenetField, T])
  have hTd : ∀ s ∈ I, HasDerivAt T (k s • X s - Y s) s := fun s hs ↦
    ((((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)).hasFDerivAt).comp_hasDerivAt s
      (hZ_deriv s hs)).congr_deriv (by simp [frenetField, X, Y])
  have hYd : ∀ s ∈ I, HasDerivAt Y (-(k s) • T s) s := fun s hs ↦
    ((((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)).hasFDerivAt).comp_hasDerivAt s
      (hZ_deriv s hs)).congr_deriv (by simp [frenetField, T])
  let d : ℝ → Fin 6 → ℝ := fun s ↦
    ![minkowski3Inner (X s) (X s), minkowski3Inner (Y s) (Y s),
      minkowski3Inner (T s) (T s) - 1, minkowski3Inner (X s) (T s),
      minkowski3Inner (T s) (Y s), minkowski3Inner (X s) (Y s) - 1]
  have hd_zero : d 0 = 0 := by
    have hX0 : X 0 = X₀ := congrArg Prod.fst hZ0
    have hT0 : T 0 = T₀ := congrArg (fun p ↦ p.2.1) hZ0
    have hY0 : Y 0 = Y₀ := congrArg (fun p ↦ p.2.2) hZ0
    ext j; fin_cases j <;> dsimp [d] <;> simp only [hX0, hT0, hY0]
    · exact (mem_posLightCone_iff.mp hX₀).2.1
    · exact hY₀
    · exact sub_eq_zero.mpr hT₀
    · exact hXT₀
    · exact hTY₀
    · exact sub_eq_zero.mpr hXY₀
  have hd_deriv : ∀ s ∈ I, HasDerivAt d (frameResidualField k s (d s)) s := fun s hs ↦ by
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    have h1 := hasDerivAt_minkowski3Inner (hXd s hs) (hXd s hs)
    have h2 := hasDerivAt_minkowski3Inner (hYd s hs) (hYd s hs)
    have h3 := (hasDerivAt_minkowski3Inner (hTd s hs) (hTd s hs)).sub_const (1 : ℝ)
    have h4 := hasDerivAt_minkowski3Inner (hXd s hs) (hTd s hs)
    have h5 := hasDerivAt_minkowski3Inner (hTd s hs) (hYd s hs)
    have h6 := (hasDerivAt_minkowski3Inner (hXd s hs) (hYd s hs)).sub_const (1 : ℝ)
    rw [minkowski3Inner_comm (T s) (X s)] at h1
    rw [minkowski3Inner_comm (-(k s) • T s) (Y s), minkowski3Inner_smul_right,
      minkowski3Inner_comm (Y s) (T s)] at h2
    rw [minkowski3Inner_comm (k s • X s - Y s) (T s)] at h3
    simp only [minkowski3Inner_sub_left, minkowski3Inner_sub_right, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_comm (T s) (X s)] at h3 h4 h5 h6
    fin_cases j
    · refine h1.congr_deriv ?_
      change _ = 2 * minkowski3Inner (X s) (T s); ring
    · refine h2.congr_deriv ?_
      change _ = -2 * k s * minkowski3Inner (T s) (Y s); ring
    · refine h3.congr_deriv ?_
      change _ = 2 * k s * minkowski3Inner (X s) (T s) - 2 * minkowski3Inner (T s) (Y s); ring
    · refine h4.congr_deriv ?_
      change _ = (minkowski3Inner (T s) (T s) - 1) + k s * minkowski3Inner (X s) (X s) -
        (minkowski3Inner (X s) (Y s) - 1); ring
    · refine h5.congr_deriv ?_
      change _ = k s * (minkowski3Inner (X s) (Y s) - 1) - minkowski3Inner (Y s) (Y s) -
        k s * (minkowski3Inner (T s) (T s) - 1); ring
    · refine h6.congr_deriv ?_
      change _ = minkowski3Inner (T s) (Y s) - k s * minkowski3Inner (X s) (T s); ring
  have hd_eq0 : ∀ s ∈ I, d s = 0 := fun s hs ↦ by
    obtain ⟨a, b, K₀, h0ab, hsab, hab, hK0, hK⟩ := hIcc_sub s hs
    have hDc : ContinuousOn (uncurry (frameResidualField k)) (Icc a b ×ˢ univ) := by
      rw [continuousOn_pi]; intro j
      have hk_ab : ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ k p.1) (Icc a b ×ˢ univ) :=
        (hk_cont.mono hab).comp continuousOn_fst fun p hp ↦ hp.1
      have hc : ∀ idx : Fin 6,
          ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) ↦ p.2 idx) (Icc a b ×ˢ univ) := fun idx ↦
        ((continuous_apply idx).comp continuous_snd).continuousOn
      fin_cases j
      · exact continuousOn_const.mul (hc 3)
      · exact (continuousOn_const.mul hk_ab).mul (hc 4)
      · exact ((continuousOn_const.mul hk_ab).mul (hc 3)).sub (continuousOn_const.mul (hc 4))
      · exact ((hc 2).add (hk_ab.mul (hc 0))).sub (hc 5)
      · exact ((hk_ab.mul (hc 5)).sub (hc 1)).sub (hk_ab.mul (hc 2))
      · exact (hc 4).sub (hk_ab.mul (hc 3))
    have hDl : ∀ t ∈ Icc a b, ∀ u v : Fin 6 → ℝ,
        ‖frameResidualField k t u - frameResidualField k t v‖ ≤ (2 * K₀ + 2) * ‖u - v‖ := by
      intro t ht u v
      have hk_le : |k t| ≤ K₀ := hK t ht
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hu : ∀ idx : Fin 6, |u idx - v idx| ≤ ‖u - v‖ := fun idx ↦ by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) idx
      have hk_mul : ∀ a₁ a₂ : ℝ, |k t * a₁ - k t * a₂| ≤ K₀ * |a₁ - a₂| := fun a₁ a₂ ↦ by
        rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
      fin_cases j
      · change |2 * u 3 - 2 * v 3| ≤ (2 * K₀ + 2) * ‖u - v‖
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [hu 3, hK0, norm_nonneg (u - v)]
      · change |-2 * k t * u 4 - -2 * k t * v 4| ≤ (2 * K₀ + 2) * ‖u - v‖
        calc |-2 * k t * u 4 - -2 * k t * v 4| = 2 * |k t * u 4 - k t * v 4| := by
              rw [show -2 * k t * u 4 - -2 * k t * v 4 = -(2 * (k t * u 4 - k t * v 4)) by ring,
                abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * (K₀ * |u 4 - v 4|) := by gcongr; exact hk_mul _ _
          _ ≤ 2 * (K₀ * ‖u - v‖) := by gcongr; exact hu 4
          _ ≤ (2 * K₀ + 2) * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
      · change |(2 * k t * u 3 - 2 * u 4) - (2 * k t * v 3 - 2 * v 4)| ≤ (2 * K₀ + 2) * ‖u - v‖
        have heq : (2 * k t * u 3 - 2 * u 4) - (2 * k t * v 3 - 2 * v 4) =
            2 * (k t * u 3 - k t * v 3) - 2 * (u 4 - v 4) := by ring
        rw [heq]
        calc |2 * (k t * u 3 - k t * v 3) - 2 * (u 4 - v 4)|
            ≤ |2 * (k t * u 3 - k t * v 3)| + |2 * (u 4 - v 4)| := abs_sub _ _
          _ = 2 * |k t * u 3 - k t * v 3| + 2 * |u 4 - v 4| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * (K₀ * ‖u - v‖) + 2 * ‖u - v‖ := by
              gcongr
              · exact (hk_mul _ _).trans (mul_le_mul_of_nonneg_left (hu 3) hK0)
              · exact hu 4
          _ = (2 * K₀ + 2) * ‖u - v‖ := by ring
      · change |(u 2 + k t * u 0 - u 5) - (v 2 + k t * v 0 - v 5)| ≤ (2 * K₀ + 2) * ‖u - v‖
        have heq : (u 2 + k t * u 0 - u 5) - (v 2 + k t * v 0 - v 5) =
            (u 2 - v 2) + (k t * u 0 - k t * v 0) - (u 5 - v 5) := by ring
        rw [heq]
        calc |(u 2 - v 2) + (k t * u 0 - k t * v 0) - (u 5 - v 5)|
            ≤ |u 2 - v 2| + |k t * u 0 - k t * v 0| + |u 5 - v 5| :=
              (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
          _ ≤ ‖u - v‖ + K₀ * ‖u - v‖ + ‖u - v‖ := by
              gcongr
              · exact hu 2
              · exact (hk_mul _ _).trans (mul_le_mul_of_nonneg_left (hu 0) hK0)
              · exact hu 5
          _ ≤ (2 * K₀ + 2) * ‖u - v‖ := by nlinarith [hK0, norm_nonneg (u - v)]
      · change |(k t * u 5 - u 1 - k t * u 2) - (k t * v 5 - v 1 - k t * v 2)| ≤
            (2 * K₀ + 2) * ‖u - v‖
        have heq : (k t * u 5 - u 1 - k t * u 2) - (k t * v 5 - v 1 - k t * v 2) =
            (k t * u 5 - k t * v 5) - (u 1 - v 1) - (k t * u 2 - k t * v 2) := by ring
        rw [heq]
        calc |(k t * u 5 - k t * v 5) - (u 1 - v 1) - (k t * u 2 - k t * v 2)|
            ≤ |k t * u 5 - k t * v 5| + |u 1 - v 1| + |k t * u 2 - k t * v 2| :=
              (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
          _ ≤ K₀ * ‖u - v‖ + ‖u - v‖ + K₀ * ‖u - v‖ := by
              gcongr
              · exact (hk_mul _ _).trans (mul_le_mul_of_nonneg_left (hu 5) hK0)
              · exact hu 1
              · exact (hk_mul _ _).trans (mul_le_mul_of_nonneg_left (hu 2) hK0)
          _ ≤ (2 * K₀ + 2) * ‖u - v‖ := by nlinarith [hK0, norm_nonneg (u - v)]
      · change |(u 4 - k t * u 3) - (v 4 - k t * v 3)| ≤ (2 * K₀ + 2) * ‖u - v‖
        have heq : (u 4 - k t * u 3) - (v 4 - k t * v 3) =
            (u 4 - v 4) - (k t * u 3 - k t * v 3) := by ring
        rw [heq]
        calc |(u 4 - v 4) - (k t * u 3 - k t * v 3)|
            ≤ |u 4 - v 4| + |k t * u 3 - k t * v 3| := abs_sub _ _
          _ ≤ ‖u - v‖ + K₀ * ‖u - v‖ := by
              gcongr
              · exact hu 4
              · exact (hk_mul _ _).trans (mul_le_mul_of_nonneg_left (hu 3) hK0)
          _ ≤ (2 * K₀ + 2) * ‖u - v‖ := by nlinarith [hK0, norm_nonneg (u - v)]
    have h1 := ODE.eq_nonautFlow_of_hasDerivAt h0ab hDc hDl
      (fun t ht ↦ (hd_deriv t (hab ht)).continuousAt.continuousWithinAt) hd_zero
      (fun t ht ↦ hd_deriv t (hab (Ioo_subset_Icc_self ht))) (Ioo_subset_Icc_self hsab)
    have h2 := ODE.eq_nonautFlow_of_hasDerivAt h0ab hDc hDl (γ := fun _ ↦ (0 : Fin 6 → ℝ))
      continuousOn_const rfl (fun t _ ↦ by
        rw [show frameResidualField k t (0 : Fin 6 → ℝ) = 0 by
          ext j; fin_cases j <;> simp [frameResidualField]]
        exact hasDerivAt_const t (0 : Fin 6 → ℝ)) (Ioo_subset_Icc_self hsab)
    exact h1.trans h2.symm
  have hframe : ∀ s ∈ I,
      minkowski3Inner (X s) (X s) = 0 ∧ minkowski3Inner (Y s) (Y s) = 0 ∧
      minkowski3Inner (T s) (T s) = 1 ∧ minkowski3Inner (X s) (T s) = 0 ∧
      minkowski3Inner (T s) (Y s) = 0 ∧ minkowski3Inner (X s) (Y s) = 1 := fun s hs ↦ by
    have hds := hd_eq0 s hs
    have h0 := congrFun hds 0; have h1 := congrFun hds 1; have h2 := congrFun hds 2
    have h3 := congrFun hds 3; have h4 := congrFun hds 4; have h5 := congrFun hds 5
    change minkowski3Inner (X s) (X s) = 0 at h0
    change minkowski3Inner (Y s) (Y s) = 0 at h1
    change minkowski3Inner (T s) (T s) - 1 = 0 at h2
    change minkowski3Inner (X s) (T s) = 0 at h3
    change minkowski3Inner (T s) (Y s) = 0 at h4
    change minkowski3Inner (X s) (Y s) - 1 = 0 at h5
    exact ⟨h0, h1, sub_eq_zero.mp h2, h3, h4, sub_eq_zero.mp h5⟩
  have hZ_smooth : ContDiffOn ℝ ∞ Z I := by
    rw [contDiffOn_infty]; intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun s hs ↦ (hZ_deriv s hs).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hI_open]
      refine ⟨fun s hs ↦ (hZ_deriv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hkn : ContDiffOn ℝ n k I := hk_smooth.of_le (by simp)
      have h1 : ContDiffOn ℝ n X I := contDiffOn_fst.comp ih (mapsTo_univ _ _)
      have h2 : ContDiffOn ℝ n T I :=
        contDiffOn_fst.comp (contDiffOn_snd.comp ih (mapsTo_univ _ _)) (mapsTo_univ _ _)
      have h3 : ContDiffOn ℝ n Y I :=
        contDiffOn_snd.comp (contDiffOn_snd.comp ih (mapsTo_univ _ _)) (mapsTo_univ _ _)
      exact (h2.prodMk (((hkn.smul h1).sub h3).prodMk (hkn.neg.smul h2))).congr
        fun s hs ↦ (hZ_deriv s hs).deriv
  have hX_smooth : ContDiffOn ℝ ∞ X I := contDiffOn_fst.comp hZ_smooth (mapsTo_univ _ _)
  have hX_pos : ∀ s ∈ I, X s ∈ posLightCone := fun s hs ↦ by
    obtain ⟨hXX, _, _, _, _, hXY⟩ := hframe s hs
    have hne : X s ≠ 0 := fun h0 ↦ by
      rw [h0, minkowski3Inner_zero_left] at hXY; norm_num at hXY
    have hx0_ne : ∀ t ∈ I, X t 0 ≠ 0 := fun t ht h0 ↦ by
      obtain ⟨hXXt, _, _, _, _, hXYt⟩ := hframe t ht
      rw [minkowski3Inner_apply, h0] at hXXt
      have hsq : X t 1 ^ 2 + X t 2 ^ 2 = 0 := by linarith
      have ht1 : X t 1 = 0 := by nlinarith [sq_nonneg (X t 1), sq_nonneg (X t 2)]
      have ht2 : X t 2 = 0 := by nlinarith [sq_nonneg (X t 1), sq_nonneg (X t 2)]
      have ht0 : X t = 0 := by ext i; fin_cases i <;> simp [h0, ht1, ht2]
      rw [ht0, minkowski3Inner_zero_left] at hXYt; norm_num at hXYt
    have hX0_pos : 0 < X 0 0 := by
      have h := (mem_posLightCone_iff.mp hX₀).2.2
      rwa [show X 0 = X₀ from congrArg Prod.fst hZ0]
    have hx0_pos : 0 < X s 0 := by
      by_contra hnot; have hle : X s 0 ≤ 0 := not_lt.mp hnot
      have hXc : ContinuousOn (fun t ↦ X t 0) I :=
        (continuous_apply 0).comp_continuousOn hX_smooth.continuousOn
      rcases le_total 0 s with h0s | hs0
      · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' h0s (hXc.mono (hI_ord.out h0I hs))
          ⟨hle, hX0_pos.le⟩
        exact hx0_ne t (hI_ord.out h0I hs ht) h0
      · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hs0 (hXc.mono (hI_ord.out hs h0I))
          ⟨hle, hX0_pos.le⟩
        exact hx0_ne t (hI_ord.out hs h0I ht) h0
    exact mem_posLightCone_iff.mpr ⟨hne, hXX, hx0_pos⟩
  have hX_sp : IsSpacelikeCurveOn X I :=
    IsSpacelikeCurveOn.mk hI_open hI_ord ⟨0, h0I⟩ hX_smooth hX_pos fun s hs ↦ by
      rw [(hXd s hs).deriv, (hframe s hs).2.2.1]; norm_num
  have hX_U : IsUnitSpeedOn X I := isUnitSpeedOn_iff.mpr fun s hs ↦ by
    rw [(hXd s hs).deriv, (hframe s hs).2.2.1]
  have hT_eq : ∀ s ∈ I, unitTangent X s = T s := fun s hs ↦ by
    rw [unitTangent_eq_deriv_of_unitSpeed hX_U hs, (hXd s hs).deriv]
  have harc_eq : ∀ s ∈ I, arcDerivUnitTangent X s = k s • X s - Y s := fun s hs ↦ by
    have hev : unitTangent X =ᶠ[𝓝 s] T := by
      filter_upwards [hI_open.mem_nhds hs] with t ht; exact hT_eq t ht
    rw [arcDerivUnitTangent_def, isUnitSpeedOn_iff.mp hX_U s hs, Real.sqrt_one, inv_one,
      one_smul, hev.deriv_eq, (hTd s hs).deriv]
  have hk_eq : ∀ s ∈ I, curvature X s = k s := fun s hs ↦ by
    obtain ⟨hXX, hYY, _, _, _, hXY⟩ := hframe s hs
    rw [curvature_def, harc_eq s hs]
    simp only [minkowski3Inner_sub_left, minkowski3Inner_sub_right, minkowski3Inner_smul_left,
      minkowski3Inner_smul_right, minkowski3Inner_comm (Y s) (X s), hXX, hYY, hXY]
    ring
  have hY_eq : ∀ s ∈ I, assocCurve X s = Y s := fun s hs ↦ by
    rw [assocCurve_def, hk_eq s hs, harc_eq s hs]; abel
  refine ⟨X, hX_sp, hX_U, congrArg Prod.fst hZ0, (hT_eq 0 h0I).trans (congrArg (fun p ↦ p.2.1) hZ0),
    (hY_eq 0 h0I).trans (congrArg (fun p ↦ p.2.2) hZ0), hk_eq⟩

private lemma frame_inner_const_of_sol {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} {k α τ η : ℝ → ℝ}
    {e X₀ T₀ Y₀ : Fin 3 → ℝ} (hX : IsSpacelikeCurveOn X I) (hU : IsUnitSpeedOn X I)
    (h0I : (0 : ℝ) ∈ I) (hk : ∀ s ∈ I, curvature X s = k s)
    (hαd : ∀ s ∈ I, HasDerivAt α (τ s) s)
    (hτd : ∀ s ∈ I, HasDerivAt τ (k s * α s - η s) s)
    (hηd : ∀ s ∈ I, HasDerivAt η (-k s * τ s) s)
    (hX0 : X 0 = X₀) (hT0 : unitTangent X 0 = T₀) (hY0 : assocCurve X 0 = Y₀)
    (hXe0 : minkowski3Inner X₀ e = α 0) (hTe0 : minkowski3Inner T₀ e = τ 0)
    (hYe0 : minkowski3Inner Y₀ e = η 0) :
    ∀ s ∈ I, minkowski3Inner (X s) e = α s ∧ minkowski3Inner (unitTangent X s) e = τ s ∧
      minkowski3Inner (assocCurve X s) e = η s := by
  let W : ℝ → Fin 3 → ℝ := fun s ↦ η s • X s + τ s • unitTangent X s + α s • assocCurve X s
  have hW0 : W 0 = e := by
    dsimp only [W]
    rw [hX0, hT0, hY0]
    have h0 := eq_frame_linearCombo
      (mem_posLightCone_iff.mp (hX0 ▸ hX.mem_posLightCone h0I)).2.1
      (hY0 ▸ minkowski3Inner_assocCurve_self hX h0I)
      (hT0 ▸ minkowski3Inner_unitTangent_self hX h0I)
      (hX0 ▸ hT0 ▸ minkowski3Inner_X_unitTangent hX h0I)
      (by
        rw [minkowski3Inner_comm]
        exact hT0 ▸ hY0 ▸ minkowski3Inner_assocCurve_unitTangent hX h0I)
      (hX0 ▸ hY0 ▸ minkowski3Inner_X_assocCurve hX h0I) e
    rw [minkowski3Inner_comm e Y₀, hYe0, minkowski3Inner_comm e T₀, hTe0,
      minkowski3Inner_comm e X₀, hXe0] at h0
    exact h0.symm
  have hWd : ∀ s ∈ I, HasDerivAt W 0 s := fun s hs ↦ by
    have hXd : HasDerivAt X (unitTangent X s) s := by
      rw [unitTangent_eq_deriv_of_unitSpeed hU hs]; exact hX.hasDerivAt_X hs
    have hTd := hasDerivAt_unitTangent_of_unitSpeed hX hU hs
    have hYd := hasDerivAt_assocCurve_of_unitSpeed hX hU hs
    rw [hk s hs] at hTd hYd
    have h1 := (hηd s hs).smul hXd
    have h2 := (hτd s hs).smul hTd
    have h3 := (hαd s hs).smul hYd
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    ext j; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hW_eq : ∀ s ∈ I, W s = e := fun s hs ↦
    (hX.isOpen.is_const_of_deriv_eq_zero hX.ordConnected.isPreconnected
      (fun t ht ↦ (hWd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hWd t ht).deriv) hs h0I).trans hW0
  intro s hs
  have h1 := congrArg (fun w ↦ minkowski3Inner (X s) w) (hW_eq s hs)
  have h2 := congrArg (fun w ↦ minkowski3Inner (unitTangent X s) w) (hW_eq s hs)
  have h3 := congrArg (fun w ↦ minkowski3Inner (assocCurve X s) w) (hW_eq s hs)
  simp only [W, minkowski3Inner_add_right, minkowski3Inner_smul_right,
    (mem_posLightCone_iff.mp (hX.mem_posLightCone hs)).2.1,
    minkowski3Inner_X_unitTangent hX hs, minkowski3Inner_X_assocCurve hX hs,
    minkowski3Inner_unitTangent_self hX hs, minkowski3Inner_assocCurve_unitTangent hX hs,
    minkowski3Inner_assocCurve_self hX hs, minkowski3Inner_comm (unitTangent X s) (X s),
    minkowski3Inner_comm (assocCurve X s) (X s)] at h1 h2 h3
  rw [minkowski3Inner_comm (unitTangent X s) (assocCurve X s),
    minkowski3Inner_assocCurve_unitTangent hX hs] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Repaired Proposition `c4p2`** (`\label{c4p2}`, lines 439–445): given a solution
$\psi(s) = (\alpha(s), \tau(s), \eta(s))$ of `\eqref{s2}` on an open interval $I \ni 0$ with
$a > 0$, $c \in \mathbb{R}$, and initial condition $\psi(0) \in H$ (for $i = 0$), $\in C$
(for $i = 1$), or $\in S$ (for $i = 2$), there exists a unit-speed smooth spacelike curve
$X : I \to Q_+^2$ which is a self-similar CF solution with curvature $k(s) = c + a \tau(s)$
and frame coordinates $\langle X(s), e_i \rangle = \alpha(s)$,
$\langle T(s), e_i \rangle = \tau(s)$, and $\langle Y(s), e_i \rangle = \eta(s)$. -/
theorem prop_c4p2 (i : Fin 3) {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I)
    (hψ₀ : match i with | 0 => ψ 0 ∈ setH | 1 => ψ 0 ∈ setC | 2 => ψ 0 ∈ setS) :
    ∃ X : ℝ → Fin 3 → ℝ, IsSpacelikeCurveOn X I ∧ IsUnitSpeedOn X I ∧
      IsSelfSimilarCurvatureFlowSol X I ∧
      (∀ s ∈ I, curvature X s = c + a * (ψ s).2.1) ∧
      (∀ s ∈ I, minkowski3Inner (X s) (canonicalEi i) = (ψ s).1 ∧
        minkowski3Inner (unitTangent X s) (canonicalEi i) = (ψ s).2.1 ∧
        minkowski3Inner (assocCurve X s) (canonicalEi i) = (ψ s).2.2) := by
  obtain ⟨X₀, T₀, Y₀, hX₀, hY₀, hT₀, hXT₀, hTY₀, hXY₀, hXe₀, hTe₀, hYe₀⟩ :=
    exists_frame_init_of_mem_region i hψ₀
  let k : ℝ → ℝ := fun s ↦ c + a * (ψ s).2.1
  have hk_sm : ContDiffOn ℝ ∞ k I :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((contDiff_fst.comp contDiff_snd).contDiffOn.comp (contDiffOn_of_isSsSolOn hψ)
        (mapsTo_univ _ _)))
  obtain ⟨X, hX_sp, hX_U, hX0, hT0, hY0, hk_eq⟩ :=
    exists_unitSpeed_curve_of_curvature hψ.isOpen hψ.ordConnected hψ.zero_mem hk_sm
      hX₀ hY₀ hT₀ hXT₀ hTY₀ hXY₀
  have hcoords := frame_inner_const_of_sol
    (α := fun t ↦ (ψ t).1) (τ := fun t ↦ (ψ t).2.1) (η := fun t ↦ (ψ t).2.2)
    hX_sp hX_U hψ.zero_mem hk_eq
    (fun s hs ↦ hasDerivAt_alpha hψ hs) (fun s hs ↦ hasDerivAt_tau hψ hs)
    (fun s hs ↦ hasDerivAt_eta hψ hs)
    hX0 hT0 hY0 hXe₀ hTe₀ hYe₀
  refine ⟨X, hX_sp, hX_U, ?_, hk_eq, hcoords⟩
  exact (thm_c3t2 hX_sp).1.mpr ⟨a • canonicalEi i, c,
    smul_ne_zero ha.ne' (canonicalEi_ne_zero i), fun s hs ↦ by
      rw [hk_eq s hs, minkowski3Inner_smul_right, (hcoords s hs).2.1]⟩

/-! ### 4. Geometric Height Remark (`Remark ob1`) -/

/-- **Remark `ob1`** (`\label{ob1}`, lines 467–474): coordinate expressions and signs of
$\alpha(s) = \langle X(s), e_i \rangle$ and $\eta(s) = \langle Y(s), e_i \rangle$ for the three
canonical types $e_1 = (1,0,0)$, $e_2 = (1,1,0)$, and $e_3 = (0,0,1)$. -/
theorem remark_ob1 {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (hU : IsUnitSpeedOn X I) :
    (∀ s ∈ I, minkowski3Inner (X s) e1Vec = -(X s 0) ∧ -(X s 0) < 0 ∧
      minkowski3Inner (assocCurve X s) e1Vec = -(assocCurve X s 0) ∧ 0 < -(assocCurve X s 0)) ∧
    (∀ s ∈ I, minkowski3Inner (X s) e2Vec = -(X s 0) + X s 1 ∧ -(X s 0) + X s 1 ≤ 0 ∧
      minkowski3Inner (assocCurve X s) e2Vec = -(assocCurve X s 0) + assocCurve X s 1 ∧
      0 ≤ -(assocCurve X s 0) + assocCurve X s 1 ∧
      minkowski3Inner (X s) e2Vec / Real.sqrt 2 =
        -(1 / Real.sqrt 2) * X s 0 + (1 / Real.sqrt 2) * X s 1) ∧
    (∀ s ∈ I, minkowski3Inner (X s) e3Vec = X s 2) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s _ ↦ ?_⟩
  · have h0 := frame_mem_region_canonicalEi hX hU 0 hs
    change (minkowski3Inner (X s) e1Vec, minkowski3Inner (unitTangent X s) e1Vec,
      minkowski3Inner (assocCurve X s) e1Vec) ∈ setH at h0
    have h0' := mem_setH_iff.mp h0
    have hη := setH_eta_pos h0
    have hα_eq : minkowski3Inner (X s) e1Vec = -(X s 0) := by
      simp [e1Vec_def, minkowski3Inner_apply]
    have hη_eq : minkowski3Inner (assocCurve X s) e1Vec = -(assocCurve X s 0) := by
      simp [e1Vec_def, minkowski3Inner_apply]
    exact ⟨hα_eq, hα_eq ▸ h0'.2, hη_eq, hη_eq ▸ hη⟩
  · have h1 := frame_mem_region_canonicalEi hX hU 1 hs
    change (minkowski3Inner (X s) e2Vec, minkowski3Inner (unitTangent X s) e2Vec,
      minkowski3Inner (assocCurve X s) e2Vec) ∈ setC at h1
    have h1' := mem_setC_iff.mp h1
    have hα_eq : minkowski3Inner (X s) e2Vec = -(X s 0) + X s 1 := by
      simp [e2Vec_def, minkowski3Inner_apply]
    have hη_eq : minkowski3Inner (assocCurve X s) e2Vec =
        -(assocCurve X s 0) + assocCurve X s 1 := by
      simp [e2Vec_def, minkowski3Inner_apply]
    refine ⟨hα_eq, hα_eq ▸ h1'.2.2.1, hη_eq, hη_eq ▸ h1'.2.2.2, ?_⟩
    rw [hα_eq]; ring
  · simp [e3Vec_def, minkowski3Inner_apply]

/-! ### 5. ICF ODE System `\eqref{s3}` and `Proposition propinvers` -/

/-- Autonomous vector field of `\eqref{s3}` for self-similar ICF solutions
$(\tilde{\alpha}, \tilde{\tau}, \tilde{\eta})$. -/
noncomputable def icfVecField (a c : ℝ) (ψ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (ψ.2.1, ψ.1 / (c + a * ψ.2.1) - ψ.2.2, -(ψ.2.1 / (c + a * ψ.2.1)))

@[simp] lemma icfVecField_fst (a c : ℝ) (ψ : ℝ × ℝ × ℝ) :
    (icfVecField a c ψ).1 = ψ.2.1 := by rfl
@[simp] lemma icfVecField_snd_fst (a c : ℝ) (ψ : ℝ × ℝ × ℝ) :
    (icfVecField a c ψ).2.1 = ψ.1 / (c + a * ψ.2.1) - ψ.2.2 := by rfl
@[simp] lemma icfVecField_snd_snd (a c : ℝ) (ψ : ℝ × ℝ × ℝ) :
    (icfVecField a c ψ).2.2 = -(ψ.2.1 / (c + a * ψ.2.1)) := by rfl

/-- A solution $\tilde{\psi} = (\tilde{\alpha}, \tilde{\tau}, \tilde{\eta})$ to `\eqref{s3}` on
an open interval $I \ni 0$ with $c + a \tilde{\tau}(s) \neq 0$ throughout $I$. -/
def IsIcfSsSolOn (a c : ℝ) (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ (0 : ℝ) ∈ I ∧ (∀ s ∈ I, c + a * (ψ s).2.1 ≠ 0) ∧
    ∀ s ∈ I, HasDerivAt ψ (icfVecField a c (ψ s)) s

lemma IsIcfSsSolOn.isOpen {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (h : IsIcfSsSolOn a c ψ I) :
    IsOpen I := h.1
lemma IsIcfSsSolOn.ordConnected {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsIcfSsSolOn a c ψ I) : I.OrdConnected := h.2.1
lemma IsIcfSsSolOn.zero_mem {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (h : IsIcfSsSolOn a c ψ I) :
    (0 : ℝ) ∈ I := h.2.2.1
lemma IsIcfSsSolOn.denom_ne_zero {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsIcfSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) : c + a * (ψ s).2.1 ≠ 0 := h.2.2.2.1 s hs
lemma IsIcfSsSolOn.hasDerivAt {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsIcfSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt ψ (icfVecField a c (ψ s)) s := h.2.2.2.2 s hs
lemma IsIcfSsSolOn.continuousOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsIcfSsSolOn a c ψ I) : ContinuousOn ψ I :=
  fun _ hs ↦ (h.hasDerivAt hs).continuousAt.continuousWithinAt

lemma hasDerivAt_icf_alpha {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsIcfSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun t ↦ (ψ t).1) (ψ s).2.1 s :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
    (hψ.hasDerivAt hs)).congr_deriv (by simp)

lemma hasDerivAt_icf_tau {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsIcfSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun t ↦ (ψ t).2.1) ((ψ s).1 / (c + a * (ψ s).2.1) - (ψ s).2.2) s :=
  ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).comp_hasDerivAt s
    (hψ.hasDerivAt hs)).congr_deriv (by simp)

lemma hasDerivAt_icf_eta {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsIcfSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun t ↦ (ψ t).2.2) (-((ψ s).2.1 / (c + a * (ψ s).2.1))) s :=
  ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).comp_hasDerivAt s
    (hψ.hasDerivAt hs)).congr_deriv (by simp)

theorem contDiffOn_of_isIcfSsSolOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsIcfSsSolOn a c ψ I) : ContDiffOn ℝ ∞ ψ I := by
  rw [contDiffOn_infty]; intro n
  induction n with
  | zero => rw [Nat.cast_zero, contDiffOn_zero]; exact hψ.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hψ.isOpen]
    refine ⟨fun _ hs ↦ (hψ.hasDerivAt hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hα : ContDiffOn ℝ n (fun t ↦ (ψ t).1) I := contDiffOn_fst.comp ih (mapsTo_univ _ _)
    have hτ : ContDiffOn ℝ n (fun t ↦ (ψ t).2.1) I :=
      contDiffOn_fst.comp (contDiffOn_snd.comp ih (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have hη : ContDiffOn ℝ n (fun t ↦ (ψ t).2.2) I :=
      contDiffOn_snd.comp (contDiffOn_snd.comp ih (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have hden : ContDiffOn ℝ n (fun t ↦ c + a * (ψ t).2.1) I :=
      contDiffOn_const.add (contDiffOn_const.mul hτ)
    refine (hτ.prodMk (((hα.div hden fun t ht ↦ hψ.denom_ne_zero ht).sub hη).prodMk
      (hτ.div hden fun t ht ↦ hψ.denom_ne_zero ht).neg)).congr fun s hs ↦ ?_
    exact (hψ.hasDerivAt hs).deriv

theorem ssInvariant_eq_of_isIcfSsSolOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsIcfSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) : ssInvariant (ψ s) = ssInvariant (ψ 0) := by
  have hd : ∀ t ∈ I, HasDerivAt (fun r ↦ ssInvariant (ψ r)) 0 t := fun t ht ↦ by
    rw [show (fun r ↦ ssInvariant (ψ r)) = fun r ↦ 2 * (ψ r).1 * (ψ r).2.2 + (ψ r).2.1 ^ 2 by
      funext r; rw [ssInvariant_def]]
    refine ((((hasDerivAt_icf_alpha hψ ht).const_mul 2).fun_mul
      (hasDerivAt_icf_eta hψ ht)).fun_add ((hasDerivAt_icf_tau hψ ht).pow 2)).congr_deriv ?_
    have hne := hψ.denom_ne_zero ht
    field_simp [hne]; ring
  exact hψ.isOpen.is_const_of_deriv_eq_zero hψ.ordConnected.isPreconnected
    (fun _ ht ↦ (hd _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (hd _ ht).deriv) hs hψ.zero_mem

/-- **Proposition `propinvers`** (`\label{propinvers}`, lines 478–490): characterization and
repaired curve reconstruction for self-similar ICF solutions
$1/\tilde{k}(s) = c + a \tilde{\tau}(s)$ in terms of the ODE system `\eqref{s3}` (`icfVecField`)
on $H, C, S$. -/
theorem prop_propinvers (i : Fin 3) {a c : ℝ} (ha : 0 < a) :
    (∀ {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}, IsSpacelikeCurveOn X I → IsUnitSpeedOn X I →
      (0 : ℝ) ∈ I → (∀ s ∈ I, curvature X s ≠ 0) →
      let e := canonicalEi i
      let ψ : ℝ → ℝ × ℝ × ℝ :=
        fun s ↦ (minkowski3Inner (X s) e, minkowski3Inner (unitTangent X s) e,
          minkowski3Inner (assocCurve X s) e)
      ((∀ s ∈ I, (curvature X s)⁻¹ = c + a * (ψ s).2.1) ↔
        (IsIcfSsSolOn a c ψ I ∧ ψ 0 ≠ 0 ∧ ssInvariant (ψ 0) = minkowski3Inner e e)) ∧
      ((∀ s ∈ I, (curvature X s)⁻¹ = c + a * (ψ s).2.1) →
        IsSelfSimilarInverseCurvatureFlowSol X I ∧
        (∀ s ∈ I, ssInvariant (ψ s) = minkowski3Inner e e) ∧
        (∀ s ∈ I, match i with | 0 => ψ s ∈ setH | 1 => ψ s ∈ setC | 2 => ψ s ∈ setS))) ∧
    (∀ {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}, IsIcfSsSolOn a c ψ I →
      (match i with | 0 => ψ 0 ∈ setH | 1 => ψ 0 ∈ setC | 2 => ψ 0 ∈ setS) →
      ∃ X : ℝ → Fin 3 → ℝ, IsSpacelikeCurveOn X I ∧ IsUnitSpeedOn X I ∧
        (∀ s ∈ I, curvature X s ≠ 0) ∧ IsSelfSimilarInverseCurvatureFlowSol X I ∧
        (∀ s ∈ I, (curvature X s)⁻¹ = c + a * (ψ s).2.1) ∧
        (∀ s ∈ I, minkowski3Inner (X s) (canonicalEi i) = (ψ s).1 ∧
          minkowski3Inner (unitTangent X s) (canonicalEi i) = (ψ s).2.1 ∧
          minkowski3Inner (assocCurve X s) (canonicalEi i) = (ψ s).2.2)) := by
  constructor
  · intro X I hX hU h0I hk_ne e ψ
    obtain ⟨hderiv, hexp, hinv⟩ := frame_inner_system hX hU e
    have hne0 : ψ 0 ≠ 0 := fun h0 ↦ by
      have h1 := hexp 0 h0I
      have hα : (ψ 0).1 = 0 := congrArg Prod.fst h0
      have hτ : (ψ 0).2.1 = 0 := congrArg (fun p ↦ p.2.1) h0
      have hη : (ψ 0).2.2 = 0 := congrArg (fun p ↦ p.2.2) h0
      change minkowski3Inner (X 0) e = 0 at hα
      change minkowski3Inner (unitTangent X 0) e = 0 at hτ
      change minkowski3Inner (assocCurve X 0) e = 0 at hη
      dsimp only at h1
      rw [hα, hτ, hη, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h1
      exact canonicalEi_ne_zero i h1
    have hiff : (∀ s ∈ I, (curvature X s)⁻¹ = c + a * (ψ s).2.1) ↔
        (IsIcfSsSolOn a c ψ I ∧ ψ 0 ≠ 0 ∧ ssInvariant (ψ 0) = minkowski3Inner e e) := by
      constructor
      · intro hk
        have hden : ∀ s ∈ I, c + a * (ψ s).2.1 ≠ 0 := fun s hs ↦ by
          rw [← hk s hs]; exact inv_ne_zero (hk_ne s hs)
        refine ⟨⟨hX.isOpen, hX.ordConnected, h0I, hden, fun s hs ↦ ?_⟩, hne0, hinv 0 h0I⟩
        obtain ⟨hα, hτ, hη⟩ := hderiv s hs
        have hkeq : curvature X s = (c + a * (ψ s).2.1)⁻¹ := by
          rw [← hk s hs, inv_inv]
        rw [hkeq] at hτ hη
        have hτ' : HasDerivAt (fun t ↦ (ψ t).2.1)
            ((ψ s).1 / (c + a * (ψ s).2.1) - (ψ s).2.2) s := by
          refine hτ.congr_deriv ?_
          change (c + a * (ψ s).2.1)⁻¹ * (ψ s).1 - (ψ s).2.2 =
            (ψ s).1 / (c + a * (ψ s).2.1) - (ψ s).2.2
          ring
        have hη' : HasDerivAt (fun t ↦ (ψ t).2.2)
            (-((ψ s).2.1 / (c + a * (ψ s).2.1))) s := by
          refine hη.congr_deriv ?_
          change -((c + a * (ψ s).2.1)⁻¹) * (ψ s).2.1 = -((ψ s).2.1 / (c + a * (ψ s).2.1))
          ring
        exact hα.prodMk (hτ'.prodMk hη')
      · rintro ⟨hsol, _, _⟩ s hs
        by_contra hne
        have hdiff : ContinuousOn (fun t ↦ (curvature X t)⁻¹ - (c + a * (ψ t).2.1)) I :=
          ((contDiffOn_curvature_of_isSpacelike hX).continuousOn.inv₀ hk_ne).sub
            (continuousOn_const.add (continuousOn_const.mul
              ((continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn)))
        have hopen : IsOpen {t ∈ I | (curvature X t)⁻¹ - (c + a * (ψ t).2.1) ≠ 0} :=
          hdiff.isOpen_inter_preimage hX.isOpen isOpen_ne
        have hmem : s ∈ {t ∈ I | (curvature X t)⁻¹ - (c + a * (ψ t).2.1) ≠ 0} :=
          ⟨hs, fun h0 ↦ hne (sub_eq_zero.mp h0)⟩
        have hvanish : ∀ t ∈ {t ∈ I | (curvature X t)⁻¹ - (c + a * (ψ t).2.1) ≠ 0},
            (ψ t).1 = 0 ∧ (ψ t).2.1 = 0 := fun t ⟨ht, htn⟩ ↦ by
          have hτ_eq := (hderiv t ht).2.1.unique (hasDerivAt_icf_tau hsol ht)
          have hη_eq := (hderiv t ht).2.2.unique (hasDerivAt_icf_eta hsol ht)
          change curvature X t * (ψ t).1 - (ψ t).2.2 =
            (ψ t).1 / (c + a * (ψ t).2.1) - (ψ t).2.2 at hτ_eq
          change -curvature X t * (ψ t).2.1 = -((ψ t).2.1 / (c + a * (ψ t).2.1)) at hη_eq
          have hcoef : curvature X t - (c + a * (ψ t).2.1)⁻¹ ≠ 0 := fun heq ↦ htn (by
            have : curvature X t = (c + a * (ψ t).2.1)⁻¹ := sub_eq_zero.mp heq
            rw [this, inv_inv, sub_self])
          have hmul1 : (curvature X t - (c + a * (ψ t).2.1)⁻¹) * (ψ t).1 = 0 := by
            calc (curvature X t - (c + a * (ψ t).2.1)⁻¹) * (ψ t).1
                = curvature X t * (ψ t).1 - (ψ t).1 / (c + a * (ψ t).2.1) := by ring
              _ = 0 := by linarith
          have hmul2 : (curvature X t - (c + a * (ψ t).2.1)⁻¹) * (ψ t).2.1 = 0 := by
            calc (curvature X t - (c + a * (ψ t).2.1)⁻¹) * (ψ t).2.1
                = curvature X t * (ψ t).2.1 - (ψ t).2.1 / (c + a * (ψ t).2.1) := by ring
              _ = 0 := by linarith
          exact ⟨(mul_eq_zero.mp hmul1).resolve_left hcoef,
            (mul_eq_zero.mp hmul2).resolve_left hcoef⟩
        have hτ_nhds : (fun t ↦ (ψ t).2.1) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hmem] with t ht; exact (hvanish t ht).2
        have hdτ0 : deriv (fun t ↦ (ψ t).2.1) s = 0 := by
          rw [hτ_nhds.deriv_eq, deriv_const']
        have hη0 : (ψ s).2.2 = 0 := by
          have hd := (hderiv s hs).2.1.deriv
          change deriv (fun t ↦ (ψ t).2.1) s = curvature X s * (ψ s).1 - (ψ s).2.2 at hd
          rw [(hvanish s hmem).1, hdτ0] at hd
          linarith
        have he0 := hexp s hs
        change e = (ψ s).2.2 • X s + (ψ s).2.1 • unitTangent X s + (ψ s).1 • assocCurve X s at he0
        rw [(hvanish s hmem).1, (hvanish s hmem).2, hη0, zero_smul, zero_smul, zero_smul,
          add_zero, add_zero] at he0
        exact canonicalEi_ne_zero i he0
    refine ⟨hiff, fun hk ↦ ⟨(thm_c3t3 hX hk_ne).1.mpr ⟨a • e, c, smul_ne_zero ha.ne'
      (canonicalEi_ne_zero i), fun s hs ↦ by
        rw [hk s hs, minkowski3Inner_smul_right]⟩, fun s hs ↦ hinv s hs,
      fun s hs ↦ frame_mem_region_canonicalEi hX hU i hs⟩⟩
  · intro ψ I hψ hψ₀
    obtain ⟨X₀, T₀, Y₀, hX₀, hY₀, hT₀, hXT₀, hTY₀, hXY₀, hXe₀, hTe₀, hYe₀⟩ :=
      exists_frame_init_of_mem_region i hψ₀
    let k : ℝ → ℝ := fun s ↦ (c + a * (ψ s).2.1)⁻¹
    have hk_sm : ContDiffOn ℝ ∞ k I :=
      (contDiffOn_const.add (contDiffOn_const.mul
        ((contDiff_fst.comp contDiff_snd).contDiffOn.comp (contDiffOn_of_isIcfSsSolOn hψ)
          (mapsTo_univ _ _)))).inv fun s hs ↦ hψ.denom_ne_zero hs
    obtain ⟨X, hX_sp, hX_U, hX0, hT0, hY0, hk_eq⟩ :=
      exists_unitSpeed_curve_of_curvature hψ.isOpen hψ.ordConnected hψ.zero_mem hk_sm
        hX₀ hY₀ hT₀ hXT₀ hTY₀ hXY₀
    have hk_ne : ∀ s ∈ I, curvature X s ≠ 0 := fun s hs ↦ by
      rw [hk_eq s hs]; exact inv_ne_zero (hψ.denom_ne_zero hs)
    have hcoords := frame_inner_const_of_sol
      (α := fun t ↦ (ψ t).1) (τ := fun t ↦ (ψ t).2.1) (η := fun t ↦ (ψ t).2.2)
      hX_sp hX_U hψ.zero_mem hk_eq
      (fun s hs ↦ hasDerivAt_icf_alpha hψ hs)
      (fun s hs ↦ by
        refine (hasDerivAt_icf_tau hψ hs).congr_deriv ?_
        dsimp only [k]; ring)
      (fun s hs ↦ by
        refine (hasDerivAt_icf_eta hψ hs).congr_deriv ?_
        dsimp only [k]; ring)
      hX0 hT0 hY0 hXe₀ hTe₀ hYe₀
    refine ⟨X, hX_sp, hX_U, hk_ne, ?_, fun s hs ↦ by rw [hk_eq s hs, inv_inv], hcoords⟩
    exact (thm_c3t3 hX_sp hk_ne).1.mpr ⟨a • canonicalEi i, c,
      smul_ne_zero ha.ne' (canonicalEi_ne_zero i), fun s hs ↦ by
        rw [hk_eq s hs]; dsimp only [k]
        rw [inv_inv, minkowski3Inner_smul_right, (hcoords s hs).2.1]⟩

end Papers.arxiv_2109_03677
