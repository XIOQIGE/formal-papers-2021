module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Energy balance for
   nonholonomic nonlinear systems", arXiv:2107.04595 (v1), https://arxiv.org/abs/2107.04595.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2107_04595.SpecialConstraints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Worked Examples for Special Classes of Nonholonomic Constraints
Concrete `HolonomicSystem` models, linear and affine kinematic constraints, restricted kinetic
energies and Lagrangians, Jacobi integrals, velocity-constraint equivalences, and conservation laws
for Section 4 Examples 8–11 (`arXiv:2107.04595v1`), under standard Lean axioms.
## Main declarations
* Example 8: `ex8System`, `contDiff_ex8System`, `isRegularAt_ex8System`, `ex8System_dist`,
  `metricG_ex8System`, `linearB_ex8System`, `scalarC_ex8System`, `ex8_kineticEnergy`, `ex8LinCoeff`,
  `ex8Alpha`, `ex8_constraint_iff`, `ex8_restrictedKinetic`, `ex8Potential`,
  `ex8Potential_eq_restrictedPotential`, `ex8Potential_eq_mass`, `ex8Energy`, `ex8_systemEnergy`,
  `ex8_systemEnergy_eq_mass`, `ex8_energy_conserved`, `ex8_equal_speed_iff`.
* Example 9: `ex9System`, `contDiff_ex9System`, `isRegularAt_ex9System`, `metricG_ex9System`,
  `linearB_ex9System`, `scalarC_ex9System`, `ex9LinCoeff`, `ex9Alpha`, `ex9_constraint_iff`,
  `ex9Energy`, `ex9_systemEnergy`, `ex9_energy_conserved`.
* Example 10: `ex10VelPerp`, `ex10CondC₁`, `ex10CondC₂`, `ex10_velPerp_and_C₁_iff`,
  `ex10_velPerp_and_C₂_iff`, `ex10LinCoeff`, `ex10Alpha`, `ex10_constraint_iff`, `ex10Energy`,
  `ex10_systemEnergy`, `ex10_energy_conserved`.
* Example 11: `ex11LinCoeff`, `ex11Alpha`, `ex11_constraint_iff`, `ex11_constrainedLagrangian`,
  `ex11Energy`, `ex11_systemEnergy`, `ex11_energy_conserved`.
## Source correspondence
* Sec. 4.1 Examples 8–10 (`main.tex:994-1049`) and Sec. 4.3 Example 11 (`main.tex:1106-1115`).
## Formalization Notes
* Sec. 4.1 Example 8 (`main.tex:996-1000`): swaps `q₁ ↔ q₃`, writes `-ℓ sin q₃` in `x₂`, and prints
  `-(M₁ + M₂ g) q₃` (omitting `g` on `M₁` and `-(M₁ - M₂) g ℓ sin q₁`); `q₀` as angle and `(q₁, q₂)`
  as midpoint makes the skate constraint, `T*`, `U`, and `E*` consistent.
* Sec. 4.1 Example 9 (`main.tex:1017`): `α_{2,1} = α_{2,2} = 0` is a typo for
  `α_{1,2} = α_{2,1} = 0`.
* Sec. 4.3 Example 11 (`main.tex:1109, 1113`): squaring `q̇₃ = a q₁ q̇₂ + b q₂ q̇₁ + c` gives
  `(1 + b² q₂²) q̇₁² + (1 + a² q₁²) q̇₂² + … + c²` in `L*`, and `ex11Energy` has `+` before
  `(1/2) M (a q₁ q̇₂ + b q₂ q̇₁ + c)(a q₁ q̇₂ + b q₂ q̇₁ - c)` plus `+ V(q₁, q₂)`.
-/
namespace Papers.arxiv_2107_04595
public section
open scoped Topology ContDiff RealInnerProductSpace
/-! ### Internal calculus and Euclidean coordinate helpers -/
private lemma fderiv_apply_eq_zero_of_line_const {P G : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] {F : P → G} {p w : P}
    (hc : ∀ s : ℝ, F (p + s • w) = F p) : fderiv ℝ F p w = 0 := by
  by_cases hF : DifferentiableAt ℝ F p
  · have h1 : HasDerivAt (fun s : ℝ ↦ F (p + s • w)) (fderiv ℝ F p w) 0 :=
      hF.hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p) (by simp)
    simp_rw [hc] at h1; exact h1.unique (hasDerivAt_const (0 : ℝ) (F p))
  · simp [fderiv_zero_of_not_differentiableAt hF]
private lemma partialT_eq_zero_of_stat {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : ConfigTime n → G} (h : ∀ q₀ t₁ t₂, F (q₀, t₁) = F (q₀, t₂))
    (pc : ConfigTime n) : partialT F pc = 0 := by
  rw [partialT_apply]; refine fderiv_apply_eq_zero_of_line_const fun s ↦ ?_
  have hp : pc + s • ((0 : Fin n → ℝ), (1 : ℝ)) = (pc.1, pc.2 + s) := by ext <;> simp
  rw [hp]; exact h pc.1 (pc.2 + s) pc.2
private noncomputable def projParticleCLM {N : ℕ} (a : Fin N) (c : Fin 3) :
    ParticleSpace N →L[ℝ] ℝ := (ContinuousLinearMap.proj c).comp
  ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp (ContinuousLinearMap.proj a))
@[simp] private lemma projParticleCLM_apply {N : ℕ} (a : Fin N) (c : Fin 3) (U : ParticleSpace N) :
    projParticleCLM a c U = (U a).ofLp c := rfl
private noncomputable def mkParticleCLM (N : ℕ) : (Fin N → Fin 3 → ℝ) →L[ℝ] ParticleSpace N :=
  ContinuousLinearMap.pi fun a ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.proj a)
private lemma partialQ_ofLp {N n : ℕ} {U : ConfigTime n → ParticleSpace N} {p : ConfigTime n}
    (hU : DifferentiableAt ℝ U p) (j : Fin n) (a : Fin N) (c : Fin 3) :
    (partialQ U j p a).ofLp c = partialQ (fun x ↦ (U x a).ofLp c) j p := by
  rw [partialQ_apply, partialQ_apply]
  have hc := ((projParticleCLM a c).hasFDerivAt.comp p hU.hasFDerivAt).fderiv
  exact (congrFun (congrArg DFunLike.coe hc) (Pi.single j 1, 0)).symm
private lemma contDiffAt_tan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ∞ω}
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ r f x) (hcos : Real.cos (f x) ≠ 0) :
    ContDiffAt ℝ r (fun y ↦ Real.tan (f y)) x := by
  simp_rw [Real.tan_eq_sin_div_cos]
  exact (Real.contDiff_sin.contDiffAt.comp x hf).div (Real.contDiff_cos.contDiffAt.comp x hf) hcos
private lemma linearB_of_partialT_zero {N n : ℕ} (sys : HolonomicSystem N n)
    (ht0 : ∀ p, partialT sys.config p = 0) (i : Fin n) (p : ConfigTime n) :
    linearB sys i p = 0 := by rw [linearB_def, ht0 p, euclidDot_zero_right]
private lemma scalarC_of_partialT_zero {N n : ℕ} (sys : HolonomicSystem N n)
    (ht0 : ∀ p, partialT sys.config p = 0) (p : ConfigTime n) : scalarC sys p = 0 := by
  rw [scalarC_def, ht0 p, euclidDot_zero_right, mul_zero]
private lemma phasePartialT_linear_stat {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {U : ConfigTime (m + k) → ℝ}
    (hc : ContDiff ℝ ⊤ sys.config) (hc_s : ∀ q₀ t₁ t₂, sys.config (q₀, t₁) = sys.config (q₀, t₂))
    (ha_s : ∀ ν j q₀ t₁ t₂, a ν j (q₀, t₁) = a ν j (q₀, t₂))
    (hU_s : ∀ q₀ t₁ t₂, U (q₀, t₁) = U (q₀, t₂)) (p : PhaseTime (m + k) m) :
    phasePartialT (constrainedLagrangian (kineticEnergy sys) (linearConstraint a) U) p = 0 := by
  let π : ConfigTime (m + k) →L[ℝ] ConfigTime (m + k) :=
    (ContinuousLinearMap.inl ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  have hcfg : sys.config = sys.config ∘ π := funext fun pc ↦ hc_s pc.1 pc.2 0
  have hpQ : ∀ j q₀ s, partialQ sys.config j (q₀, s) =
      fderiv ℝ sys.config (q₀, 0) (Pi.single j 1, 0) := fun j q₀ s ↦ by
    rw [partialQ_apply]; nth_rw 1 [hcfg]
    rw [(((hc.contDiffAt (x := π (q₀, s))).differentiableAt (by simp)).hasFDerivAt.comp (q₀, s)
      π.hasFDerivAt).fderiv]; rfl
  have hKE : ∀ q₀ w s₁ s₂, kineticEnergy sys ((q₀, w), s₁) = kineticEnergy sys ((q₀, w), s₂) :=
    fun q₀ w s₁ s₂ ↦ by simp only [kineticEnergy_def, linearMomentum_def, configVel_def,
      partialT_eq_zero_of_stat hc_s, hpQ]
  rw [phasePartialT_apply]; refine fderiv_apply_eq_zero_of_line_const fun s ↦ ?_
  have hp : p + s • ((0, 0), 1) = (p.1, p.2 + s) := by ext <;> simp
  have ha_eq : (fun ν ↦ linearConstraint a ν (p.1, p.2 + s)) = fun ν ↦ linearConstraint a ν p :=
    funext fun ν ↦ by
      rw [linearConstraint_apply, linearConstraint_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp; rw [ha_s ν j p.1.1 (p.2 + s) p.2]
  simp only [hp, constrainedLagrangian_apply, restrictedKinetic_apply, restrictToConstraints_apply]
  rw [ha_eq, hKE p.1.1 _ (p.2 + s) p.2, hU_s p.1.1 (p.2 + s) p.2]
/-! ### Planar rigid-rod skate on a vertical plane -/
/-- Planar rigid-rod dumbbell system of two particles of masses `M₁, M₂ > 0` at separation `2ℓ`. -/
noncomputable def ex8System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ℓ : ℝ) :
    HolonomicSystem 2 (2 + 1) where
  mass := ![M₁, M₂]
  mass_pos := fun a ↦ by fin_cases a <;> simpa using ‹_›
  config := fun p a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun c ↦
    if a = 0 then if c = 0 then p.1 1 + ℓ * Real.cos (p.1 0)
      else if c = 1 then p.1 2 + ℓ * Real.sin (p.1 0) else 0
    else if c = 0 then p.1 1 - ℓ * Real.cos (p.1 0)
      else if c = 1 then p.1 2 - ℓ * Real.sin (p.1 0) else 0
/-- Smoothness of the rigid-rod configuration map `ex8System`. -/
theorem contDiff_ex8System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ℓ : ℝ) :
    ContDiff ℝ ⊤ (ex8System M₁ M₂ hM₁ hM₂ ℓ).config := by
  refine (mkParticleCLM 2).contDiff.comp (contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun c ↦ ?_)
  fin_cases a <;> fin_cases c <;> [
    exact (by fun_prop : ContDiff ℝ ⊤ fun p : ConfigTime 3 ↦ p.1 1 + ℓ * Real.cos (p.1 0));
    exact (by fun_prop : ContDiff ℝ ⊤ fun p : ConfigTime 3 ↦ p.1 2 + ℓ * Real.sin (p.1 0));
    exact contDiff_const;
    exact (by fun_prop : ContDiff ℝ ⊤ fun p : ConfigTime 3 ↦ p.1 1 - ℓ * Real.cos (p.1 0));
    exact (by fun_prop : ContDiff ℝ ⊤ fun p : ConfigTime 3 ↦ p.1 2 - ℓ * Real.sin (p.1 0));
    exact contDiff_const]
private lemma partialQ_comp_coord0 {f : ℝ → ℝ} {d : ℝ} (j : Fin (2 + 1)) (p : ConfigTime (2 + 1))
    (hf : HasDerivAt f d (p.1 0)) :
    partialQ (fun x : ConfigTime (2 + 1) ↦ f (x.1 0)) j p = if j = 0 then d else 0 := by
  let proj0 : ConfigTime (2 + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin (2 + 1))).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  rw [partialQ_apply, show (fun x : ConfigTime (2 + 1) ↦ f (x.1 0)) = f ∘ proj0 from rfl,
    (hf.hasFDerivAt.comp p proj0.hasFDerivAt).fderiv]; fin_cases j <;> simp [proj0]
private lemma partialQ_ex8System_ofLp (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ℓ : ℝ)
    (j : Fin (2 + 1)) (p : ConfigTime (2 + 1)) (a : Fin 2) (c : Fin 3) :
    (partialQ (ex8System M₁ M₂ hM₁ hM₂ ℓ).config j p a).ofLp c =
      if j = 0 then if a = 0 then if c = 0 then -(ℓ * Real.sin (p.1 0))
          else if c = 1 then ℓ * Real.cos (p.1 0) else 0
        else if c = 0 then ℓ * Real.sin (p.1 0) else if c = 1 then -(ℓ * Real.cos (p.1 0)) else 0
      else if j = 1 then if c = 0 then 1 else 0 else if c = 1 then 1 else 0 := by
  have hd := ((contDiff_ex8System M₁ M₂ hM₁ hM₂ ℓ).contDiffAt (x := p)).differentiableAt (by simp)
  have hc := partialQ_comp_coord0 j p (Real.hasDerivAt_cos _)
  have hs := partialQ_comp_coord0 j p (Real.hasDerivAt_sin _)
  rw [partialQ_ofLp hd]; fin_cases a <;> fin_cases c
  · change partialQ (fun x : ConfigTime 3 ↦ x.1 1 + ℓ * Real.cos (x.1 0)) j p = _
    rw [partialQ_add j (by fun_prop) (by fun_prop), partialQ_coord, partialQ_const_mul ℓ j
      (by fun_prop), hc]; fin_cases j <;> simp
  · change partialQ (fun x : ConfigTime 3 ↦ x.1 2 + ℓ * Real.sin (x.1 0)) j p = _
    rw [partialQ_add j (by fun_prop) (by fun_prop), partialQ_coord, partialQ_const_mul ℓ j
      (by fun_prop), hs]; fin_cases j <;> simp
  · exact (partialQ_const (0 : ℝ) j p).trans (by fin_cases j <;> simp)
  · change partialQ (fun x : ConfigTime 3 ↦ x.1 1 - ℓ * Real.cos (x.1 0)) j p = _
    rw [partialQ_sub j (by fun_prop) (by fun_prop), partialQ_coord, partialQ_const_mul ℓ j
      (by fun_prop), hc]; fin_cases j <;> simp
  · change partialQ (fun x : ConfigTime 3 ↦ x.1 2 - ℓ * Real.sin (x.1 0)) j p = _
    rw [partialQ_sub j (by fun_prop) (by fun_prop), partialQ_coord, partialQ_const_mul ℓ j
      (by fun_prop), hs]; fin_cases j <;> simp
  · exact (partialQ_const (0 : ℝ) j p).trans (by fin_cases j <;> simp)
/-- Regularity of `ex8System` at every configuration-time point when `ℓ ≠ 0`. -/
theorem isRegularAt_ex8System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (p : ConfigTime (2 + 1)) : (ex8System M₁ M₂ hM₁ hM₂ ℓ).IsRegularAt p := by
  rw [HolonomicSystem.isRegularAt_iff, Fintype.linearIndependent_iff]; intro coef hc
  have hev : ∀ (a : Fin 2) (c : Fin 3), ∑ k : Fin (2 + 1),
      coef k * (partialQ (ex8System M₁ M₂ hM₁ hM₂ ℓ).config k p a).ofLp c = 0 := fun a c ↦ by
    simpa [map_sum, map_smul, smul_eq_mul] using congr_arg (projParticleCLM a c) hc
  have h00 := hev 0 0; have h10 := hev 1 0; have h01 := hev 0 1; have h11 := hev 1 1
  simp only [Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_one, partialQ_ex8System_ofLp,
    show (Fin.castAdd 1 (0 : Fin 2) : Fin (2 + 1)) = 0 from rfl,
    show (Fin.castAdd 1 (1 : Fin 2) : Fin (2 + 1)) = 1 from rfl,
    show (Fin.natAdd 2 (0 : Fin 1) : Fin (2 + 1)) = 2 from rfl] at h00 h10 h01 h11
  simp only [Fin.isValue, ↓reduceIte, Nat.reduceAdd, mul_neg, one_ne_zero, mul_one, Fin.reduceEq,
    zero_ne_one, mul_zero, add_zero] at h00 h10 h01 h11
  have hsq : (coef 0 * ℓ) ^ 2 = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (p.1 0), show coef 0 * ℓ * Real.sin (p.1 0) = 0 by linarith,
      show coef 0 * ℓ * Real.cos (p.1 0) = 0 by linarith]
  have hc0 : coef 0 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_right hℓ
  intro k; fin_cases k <;>
    [exact hc0; exact (by linarith : coef 1 = 0); exact (by linarith : coef 2 = 0)]
/-- Constant inter-particle Euclidean distance `‖P₁ - P₂‖ = 2 * ℓ` for `ex8System` when `0 ≤ ℓ`. -/
theorem ex8System_dist (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (p : ConfigTime (2 + 1)) : ‖(ex8System M₁ M₂ hM₁ hM₂ ℓ).config p 0 -
      (ex8System M₁ M₂ hM₁ hM₂ ℓ).config p 1‖ = 2 * ℓ := by
  have hsq : ‖(ex8System M₁ M₂ hM₁ hM₂ ℓ).config p 0 -
      (ex8System M₁ M₂ hM₁ hM₂ ℓ).config p 1‖ ^ 2 = (2 * ℓ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs]; change (p.1 1 + ℓ * Real.cos (p.1 0) - (p.1 1 - ℓ * Real.cos (p.1 0))) ^ 2 +
      (p.1 2 + ℓ * Real.sin (p.1 0) - (p.1 2 - ℓ * Real.sin (p.1 0))) ^ 2 + (0 - 0) ^ 2 = _
    nlinarith [Real.sin_sq_add_cos_sq (p.1 0)]
  nlinarith [norm_nonneg ((ex8System M₁ M₂ hM₁ hM₂ ℓ).config p 0 -
    (ex8System M₁ M₂ hM₁ hM₂ ℓ).config p 1)]
/-- Explicit `3 × 3` mass-metric tensor `metricG` of `ex8System`. -/
theorem metricG_ex8System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ℓ : ℝ)
    (i j : Fin (2 + 1)) (p : ConfigTime (2 + 1)) :
    metricG (ex8System M₁ M₂ hM₁ hM₂ ℓ) i j p =
      if i = 0 then if j = 0 then (M₁ + M₂) * ℓ ^ 2 else if j = 1 then
        -(M₁ - M₂) * ℓ * Real.sin (p.1 0) else (M₁ - M₂) * ℓ * Real.cos (p.1 0)
      else if i = 1 then if j = 0 then -(M₁ - M₂) * ℓ * Real.sin (p.1 0)
        else if j = 1 then M₁ + M₂ else 0
      else if j = 0 then (M₁ - M₂) * ℓ * Real.cos (p.1 0) else if j = 2 then M₁ + M₂ else 0 := by
  rw [metricG_def, partialQ_massWeight_fn, euclidDot_def]
  simp only [Fin.sum_univ_two, massWeight_apply, show (ex8System M₁ M₂ hM₁ hM₂ ℓ).mass = ![M₁, M₂]
    from rfl, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, partialQ_ex8System_ofLp]
  fin_cases i <;> fin_cases j
  · suffices M₁ * ((-(ℓ * Real.sin (p.1 0))) * -(ℓ * Real.sin (p.1 0)) +
        ℓ * Real.cos (p.1 0) * (ℓ * Real.cos (p.1 0)) + 0 * 0) + M₂ *
        (ℓ * Real.sin (p.1 0) * (ℓ * Real.sin (p.1 0)) + (-(ℓ * Real.cos (p.1 0))) *
          -(ℓ * Real.cos (p.1 0)) + 0 * 0) = (M₁ + M₂) * ℓ ^ 2 by simpa using this
    calc _ = (M₁ + M₂) * ℓ ^ 2 * (Real.sin (p.1 0) ^ 2 + Real.cos (p.1 0) ^ 2) := by ring
      _ = (M₁ + M₂) * ℓ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  all_goals first | (simp; done) | (simp; ring)
/-- Linear kinetic-energy coefficients `b_i` vanish identically for `ex8System`. -/
theorem linearB_ex8System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ℓ : ℝ)
    (i : Fin (2 + 1)) (p : ConfigTime (2 + 1)) : linearB (ex8System M₁ M₂ hM₁ hM₂ ℓ) i p = 0 :=
  linearB_of_partialT_zero _ (partialT_eq_zero_of_stat fun _ _ _ ↦ rfl) i p
/-- Zeroth-order kinetic-energy term `c` vanishes identically for `ex8System`. -/
theorem scalarC_ex8System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ℓ : ℝ)
    (p : ConfigTime (2 + 1)) : scalarC (ex8System M₁ M₂ hM₁ hM₂ ℓ) p = 0 :=
  scalarC_of_partialT_zero _ (partialT_eq_zero_of_stat fun _ _ _ ↦ rfl) p
/-- Unconstrained kinetic energy of `ex8System`. -/
theorem ex8_kineticEnergy (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ℓ : ℝ)
    (p : PhaseTime (2 + 1) (2 + 1)) : kineticEnergy (ex8System M₁ M₂ hM₁ hM₂ ℓ) p =
      (1 / 2 : ℝ) * (M₁ + M₂) * (ℓ ^ 2 * (p.1.2 0) ^ 2 + (p.1.2 1) ^ 2 + (p.1.2 2) ^ 2) +
        (M₁ - M₂) * ℓ * p.1.2 0 * (-(p.1.2 1 * Real.sin (p.1.1 0)) +
          p.1.2 2 * Real.cos (p.1.1 0)) := by
  rw [kineticEnergy_eq_quad_affine]
  simp [Fin.sum_univ_three, metricG_ex8System, linearB_ex8System, scalarC_ex8System]; ring
/-- Linear skate-constraint coefficient matrix `(0, tan q₀)` for midpoint motion along `P₁ - P₂`. -/
noncomputable def ex8LinCoeff : Fin 1 → Fin 2 → ConfigTime (2 + 1) → ℝ :=
  fun _ j pc ↦ if j = 0 then 0 else Real.tan (pc.1 0)
/-- Pointwise evaluation formula for `ex8LinCoeff`. -/
@[simp, grind =] theorem ex8LinCoeff_apply (ν : Fin 1) (j : Fin 2) (pc : ConfigTime (2 + 1)) :
    ex8LinCoeff ν j pc = if j = 0 then 0 else Real.tan (pc.1 0) := by rfl
/-- Explicit linear skate constraint `q̇₂ = q̇₁ tan q₀` on `PhaseTime (2 + 1) 2`. -/
noncomputable def ex8Alpha : Fin 1 → PhaseTime (2 + 1) 2 → ℝ := linearConstraint ex8LinCoeff
/-- Definitional formula for `ex8Alpha`. -/
theorem ex8Alpha_def : ex8Alpha = linearConstraint ex8LinCoeff := by rfl
/-- Pointwise evaluation formula for `ex8Alpha`. -/
@[simp, grind =] theorem ex8Alpha_apply (ν : Fin 1) (p : PhaseTime (2 + 1) 2) :
    ex8Alpha ν p = p.1.2 1 * Real.tan (p.1.1 0) := by
  rw [ex8Alpha_def, linearConstraint_apply, Fin.sum_univ_two]; simp [mul_comm]
/-- Equivalence between `q̇₁ sin q₀ - q̇₂ cos q₀ = 0` and `q̇₂ = q̇₁ tan q₀` when `cos q₀ ≠ 0`. -/
theorem ex8_constraint_iff {q : Fin (2 + 1) → ℝ} {v : Fin 2 → ℝ} {w : Fin 1 → ℝ}
    (hcos : Real.cos (q 0) ≠ 0) : v 1 * Real.sin (q 0) - w 0 * Real.cos (q 0) = 0 ↔
      w 0 = v 1 * Real.tan (q 0) := by
  rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; constructor <;> intro h <;> linarith
/-- Restricted kinetic energy `T*` of the rigid-rod skate when `cos q₀ ≠ 0`. -/
theorem ex8_restrictedKinetic (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ℓ : ℝ)
    {p : PhaseTime (2 + 1) 2} (hcos : Real.cos (p.1.1 0) ≠ 0) : restrictedKinetic
      (kineticEnergy (ex8System M₁ M₂ hM₁ hM₂ ℓ)) ex8Alpha p = (1 / 2 : ℝ) * (M₁ + M₂) *
      (ℓ ^ 2 * (p.1.2 0) ^ 2 + (1 + Real.tan (p.1.1 0) ^ 2) * (p.1.2 1) ^ 2) := by
  rw [restrictedKinetic_apply, restrictToConstraints_apply, ex8_kineticEnergy]; dsimp only
  have lv0 : liftVel p.1.2 (fun ν ↦ ex8Alpha ν p) 0 = p.1.2 0 := liftVel_castAdd p.1.2 _ 0
  have lv1 : liftVel p.1.2 (fun ν ↦ ex8Alpha ν p) 1 = p.1.2 1 := liftVel_castAdd p.1.2 _ 1
  have lv2 : liftVel p.1.2 (fun ν ↦ ex8Alpha ν p) 2 = p.1.2 1 * Real.tan (p.1.1 0) :=
    (liftVel_natAdd p.1.2 (fun ν ↦ ex8Alpha ν p) 0).trans (ex8Alpha_apply 0 p)
  rw [lv0, lv1, lv2, Real.tan_eq_sin_div_cos]; field_simp [hcos]; ring
/-- Force potential `U` induced by upward-vertical gravity `-M₁ g y₁ - M₂ g y₂` on `ex8System`. -/
noncomputable def ex8Potential (M₁ M₂ g ℓ : ℝ) (pc : ConfigTime (2 + 1)) : ℝ :=
  -(M₁ + M₂) * g * pc.1 2 - (M₁ - M₂) * g * ℓ * Real.sin (pc.1 0)
/-- Pointwise evaluation formula for `ex8Potential`. -/
@[simp, grind =] theorem ex8Potential_apply (M₁ M₂ g ℓ : ℝ) (pc : ConfigTime (2 + 1)) :
    ex8Potential M₁ M₂ g ℓ pc =
      -(M₁ + M₂) * g * pc.1 2 - (M₁ - M₂) * g * ℓ * Real.sin (pc.1 0) := by rfl
/-- Identification of `ex8Potential` with `restrictedPotential` of `-M₁ g y₁ - M₂ g y₂`. -/
theorem ex8Potential_eq_restrictedPotential (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (g ℓ : ℝ)
    (pc : ConfigTime (2 + 1)) : ex8Potential M₁ M₂ g ℓ pc = restrictedPotential
      (ex8System M₁ M₂ hM₁ hM₂ ℓ) (fun Xt ↦ -M₁ * g * (Xt.1 0).ofLp 1 - M₂ * g * (Xt.1 1).ofLp 1)
      pc := by
  rw [ex8Potential_apply, restrictedPotential_apply]; change _ = -M₁ * g *
    (pc.1 2 + ℓ * Real.sin (pc.1 0)) - M₂ * g * (pc.1 2 - ℓ * Real.sin (pc.1 0)); ring
/-- Equal-mass simplification `ex8Potential M M g ℓ pc = -(M + M) * g * pc.1 2`. -/
theorem ex8Potential_eq_mass (M g ℓ : ℝ) (pc : ConfigTime (2 + 1)) :
    ex8Potential M M g ℓ pc = -(M + M) * g * pc.1 2 := by simp [ex8Potential_apply]
/-- Jacobi energy integral `E*` of the rigid-rod skate in a vertical gravitational field. -/
noncomputable def ex8Energy (M₁ M₂ g ℓ : ℝ) (p : PhaseTime (2 + 1) 2) : ℝ :=
  (1 / 2 : ℝ) * (M₁ + M₂) * (ℓ ^ 2 * (p.1.2 0) ^ 2 + (1 + Real.tan (p.1.1 0) ^ 2) * (p.1.2 1) ^ 2) +
    (M₁ + M₂) * g * p.1.1 2 + (M₁ - M₂) * g * ℓ * Real.sin (p.1.1 0)
/-- Pointwise evaluation formula for `ex8Energy`. -/
@[simp, grind =] theorem ex8Energy_apply (M₁ M₂ g ℓ : ℝ) (p : PhaseTime (2 + 1) 2) :
    ex8Energy M₁ M₂ g ℓ p = (1 / 2 : ℝ) * (M₁ + M₂) *
      (ℓ ^ 2 * (p.1.2 0) ^ 2 + (1 + Real.tan (p.1.1 0) ^ 2) * (p.1.2 1) ^ 2) +
      (M₁ + M₂) * g * p.1.1 2 + (M₁ - M₂) * g * ℓ * Real.sin (p.1.1 0) := by rfl
private lemma contDiffAt_ex8LinCoeff {r : ℕ∞ω} {pc : ConfigTime (2 + 1)}
    (hcos : Real.cos (pc.1 0) ≠ 0) (ν : Fin 1) (j : Fin 2) :
    ContDiffAt ℝ r (ex8LinCoeff ν j) pc := by
  fin_cases j <;> [exact contDiffAt_const;
    exact contDiffAt_tan (f := fun x : ConfigTime 3 ↦ x.1 0) (by fun_prop) hcos]
private lemma contDiff_ex8Potential (M₁ M₂ g ℓ : ℝ) : ContDiff ℝ ⊤ (ex8Potential M₁ M₂ g ℓ) := by
  rw [funext (ex8Potential_apply M₁ M₂ g ℓ)]; fun_prop
/-- Explicit Jacobi energy evaluation `systemEnergy = ex8Energy` when `cos q₀ ≠ 0`. -/
theorem ex8_systemEnergy (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (g ℓ : ℝ)
    {p : PhaseTime (2 + 1) 2} (hcos : Real.cos (p.1.1 0) ≠ 0) : systemEnergy
      (constrainedLagrangian (kineticEnergy (ex8System M₁ M₂ hM₁ hM₂ ℓ)) ex8Alpha
        (ex8Potential M₁ M₂ g ℓ)) p = ex8Energy M₁ M₂ g ℓ p := by
  rw [ex8Alpha_def, systemEnergy_linear_stationary_eq _ ex8LinCoeff (ex8Potential M₁ M₂ g ℓ) p
    ((contDiff_ex8System M₁ M₂ hM₁ hM₂ ℓ).contDiffAt.of_le le_top)
    (fun ν j ↦ (contDiffAt_ex8LinCoeff (r := 1) hcos ν j).differentiableAt one_ne_zero)
    ((contDiff_ex8Potential M₁ M₂ g ℓ).contDiffAt.differentiableAt (by simp))]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, metricG_ex8System, scalarC_ex8System,
    ex8LinCoeff_apply, ex8Potential_apply, ex8Energy_apply,
    show (Fin.castAdd 1 (0 : Fin 2) : Fin (2 + 1)) = 0 from rfl,
    show (Fin.castAdd 1 (1 : Fin 2) : Fin (2 + 1)) = 1 from rfl,
    show (Fin.natAdd 2 (0 : Fin 1) : Fin (2 + 1)) = 2 from rfl]
  simp only [Fin.isValue, ↓reduceIte, Nat.reduceAdd, one_ne_zero, Fin.reduceEq,
    Real.tan_eq_sin_div_cos]; field_simp [hcos]; ring
/-- Equal-mass corollary for the Jacobi energy integral of the rigid-rod skate. -/
theorem ex8_systemEnergy_eq_mass (M : ℝ) (hM : 0 < M) (g ℓ : ℝ) {p : PhaseTime (2 + 1) 2}
    (hcos : Real.cos (p.1.1 0) ≠ 0) : systemEnergy (constrainedLagrangian
      (kineticEnergy (ex8System M M hM hM ℓ)) ex8Alpha (ex8Potential M M g ℓ)) p = (1 / 2 : ℝ) *
      (M + M) * (ℓ ^ 2 * (p.1.2 0) ^ 2 + (1 + Real.tan (p.1.1 0) ^ 2) * (p.1.2 1) ^ 2) +
      (M + M) * g * p.1.1 2 := by rw [ex8_systemEnergy M M hM hM g ℓ hcos, ex8Energy_apply]; ring
/-- Conservation of `ex8Energy` along smooth Voronec trajectories where `cos (q t 0) ≠ 0`. -/
theorem ex8_energy_conserved (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (g ℓ : ℝ)
    {q : ℝ → Fin (2 + 1) → ℝ} {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hcon : SatisfiesConstraints ex8Alpha q I) (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t)
    (hcos : ∀ t ∈ I, Real.cos (q t 0) ≠ 0) (hvor : ∀ t ∈ I, ∀ i : Fin 2,
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (ex8System M₁ M₂ hM₁ hM₂ ℓ))
          ex8Alpha) i (phasePoint q s)) t - phasePartialQ (restrictedKinetic
          (kineticEnergy (ex8System M₁ M₂ hM₁ hM₂ ℓ)) ex8Alpha) (Fin.castAdd 1 i) (phasePoint q t) -
        (∑ ν, phasePartialQ (restrictedKinetic (kineticEnergy (ex8System M₁ M₂ hM₁ hM₂ ℓ)) ex8Alpha)
          (Fin.natAdd 2 ν) (phasePoint q t) * phasePartialV (ex8Alpha ν) i (phasePoint q t)) -
        (∑ ν, coeffB ex8Alpha i ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (ex8System M₁ M₂ hM₁ hM₂ ℓ)) ex8Alpha ν (phasePoint q t)) =
      partialQ (ex8Potential M₁ M₂ g ℓ) (Fin.castAdd 1 i) (q t, t) + ∑ ν,
        phasePartialV (ex8Alpha ν) i (phasePoint q t) *
          partialQ (ex8Potential M₁ M₂ g ℓ) (Fin.natAdd 2 ν) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ex8Energy M₁ M₂ g ℓ (phasePoint q t₁) = ex8Energy M₁ M₂ g ℓ (phasePoint q t₂) := by
  have heq := energy_conserved_linear_stationary (U := ex8Potential M₁ M₂ g ℓ) hI hconn
    (by rwa [← ex8Alpha_def]) hq (fun _ _ ↦ contDiffAt_kineticEnergy _
      ((contDiff_ex8System M₁ M₂ hM₁ hM₂ ℓ).contDiffAt.of_le le_top))
    (fun t ht ν j ↦ contDiffAt_ex8LinCoeff (hcos t ht) ν j)
    (fun _ _ ↦ (contDiff_ex8Potential M₁ M₂ g ℓ).contDiffAt.of_le le_top)
    (fun t _ ↦ phasePartialT_linear_stat _ (contDiff_ex8System M₁ M₂ hM₁ hM₂ ℓ)
      (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (phasePoint q t))
    (fun t _ _ _ ↦ partialT_eq_zero_of_stat (fun _ _ _ ↦ rfl) (q t, t))
    (by rwa [← ex8Alpha_def]) ht₁ ht₂
  rw [← ex8Alpha_def, ex8_systemEnergy M₁ M₂ hM₁ hM₂ g ℓ (by simpa using hcos t₁ ht₁),
    ex8_systemEnergy M₁ M₂ hM₁ hM₂ g ℓ (by simpa using hcos t₂ ht₂)] at heq; exact heq
/-- Equal squared speeds `‖Ṗ₁‖² = ‖Ṗ₂‖²` (`ℓ ≠ 0`) iff `q̇₀ (q̇₁ sin q₀ - q̇₂ cos q₀) = 0`. -/
theorem ex8_equal_speed_iff (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (p : PhaseTime (2 + 1) (2 + 1)) : ‖configVel (ex8System M₁ M₂ hM₁ hM₂ ℓ) p 0‖ ^ 2 =
      ‖configVel (ex8System M₁ M₂ hM₁ hM₂ ℓ) p 1‖ ^ 2 ↔
      p.1.2 0 * (p.1.2 1 * Real.sin (p.1.1 0) - p.1.2 2 * Real.cos (p.1.1 0)) = 0 := by
  have hvel : ∀ (a : Fin 2) (c : Fin 3), (configVel (ex8System M₁ M₂ hM₁ hM₂ ℓ) p a).ofLp c =
      ∑ j : Fin (2 + 1), p.1.2 j *
        (partialQ (ex8System M₁ M₂ hM₁ hM₂ ℓ).config j (p.1.1, p.2) a).ofLp c := fun a c ↦ by
    simpa [partialT_eq_zero_of_stat (F := (ex8System M₁ M₂ hM₁ hM₂ ℓ).config)
      (fun _ _ _ ↦ rfl), map_sum, map_smul, smul_eq_mul] using
      congr_arg (projParticleCLM a c) (configVel_def (ex8System M₁ M₂ hM₁ hM₂ ℓ) p)
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hvel,
    Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_one, partialQ_ex8System_ofLp,
    show (Fin.castAdd 1 (0 : Fin 2) : Fin (2 + 1)) = 0 from rfl,
    show (Fin.castAdd 1 (1 : Fin 2) : Fin (2 + 1)) = 1 from rfl,
    show (Fin.natAdd 2 (0 : Fin 1) : Fin (2 + 1)) = 2 from rfl]
  set L := (-(p.1.2 0 * (ℓ * Real.sin (p.1.1 0))) + p.1.2 1) ^ 2 +
    (p.1.2 0 * (ℓ * Real.cos (p.1.1 0)) + p.1.2 2) ^ 2
  set R := (p.1.2 0 * (ℓ * Real.sin (p.1.1 0)) + p.1.2 1) ^ 2 +
    (-(p.1.2 0 * (ℓ * Real.cos (p.1.1 0))) + p.1.2 2) ^ 2
  suffices L = R ↔ p.1.2 0 * (p.1.2 1 * Real.sin (p.1.1 0) - p.1.2 2 * Real.cos (p.1.1 0)) = 0 by
    convert this using 1; simp [L, R]
  rw [← sub_eq_zero, show L - R = -(4 * ℓ) *
    (p.1.2 0 * (p.1.2 1 * Real.sin (p.1.1 0) - p.1.2 2 * Real.cos (p.1.1 0))) by
    simp only [L, R]; ring, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hℓ))]
/-! ### Two planar particles orthogonal to their joining line -/
/-- Two-particle planar system with coordinates `(q₀, q₁, q₂, q₃) = (x₁, x₂, y₁, y₂)`. -/
noncomputable def ex9System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    HolonomicSystem 2 (2 + 2) where
  mass := ![M₁, M₂]
  mass_pos := fun a ↦ by fin_cases a <;> simpa using ‹_›
  config := fun p a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm fun c ↦
    if a = 0 then if c = 0 then p.1 0 else if c = 1 then p.1 2 else 0
    else if c = 0 then p.1 1 else if c = 1 then p.1 3 else 0
/-- Smoothness of the planar two-particle configuration map `ex9System`. -/
theorem contDiff_ex9System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    ContDiff ℝ ⊤ (ex9System M₁ M₂ hM₁ hM₂).config := by
  refine (mkParticleCLM 2).contDiff.comp (contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun c ↦ ?_)
  fin_cases a <;> fin_cases c <;> [
    exact (by fun_prop : ContDiff ℝ ⊤ fun p : ConfigTime 4 ↦ p.1 0);
    exact (by fun_prop : ContDiff ℝ ⊤ fun p : ConfigTime 4 ↦ p.1 2); exact contDiff_const;
    exact (by fun_prop : ContDiff ℝ ⊤ fun p : ConfigTime 4 ↦ p.1 1);
    exact (by fun_prop : ContDiff ℝ ⊤ fun p : ConfigTime 4 ↦ p.1 3); exact contDiff_const]
private lemma partialQ_ex9System_ofLp (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (j : Fin (2 + 2)) (p : ConfigTime (2 + 2)) (a : Fin 2) (c : Fin 3) :
    (partialQ (ex9System M₁ M₂ hM₁ hM₂).config j p a).ofLp c =
      if a = 0 then if c = 0 then (if j = 0 then 1 else 0)
        else if c = 1 then (if j = 2 then 1 else 0) else 0
      else if c = 0 then (if j = 1 then 1 else 0)
        else if c = 1 then (if j = 3 then 1 else 0) else 0 := by
  have hd := ((contDiff_ex9System M₁ M₂ hM₁ hM₂).contDiffAt (x := p)).differentiableAt (by simp)
  let f (i : Fin 4) (x : ConfigTime 4) := x.1 i
  rw [partialQ_ofLp hd]; fin_cases a <;> fin_cases c <;> [
    change partialQ (f 0) j p = _; change partialQ (f 2) j p = _;
    change partialQ (fun _ : ConfigTime 4 ↦ (0 : ℝ)) j p = _;
    change partialQ (f 1) j p = _; change partialQ (f 3) j p = _;
    change partialQ (fun _ : ConfigTime 4 ↦ (0 : ℝ)) j p = _] <;> simp [f]
/-- Regularity of `ex9System` at every configuration-time point. -/
theorem isRegularAt_ex9System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (p : ConfigTime (2 + 2)) :
    (ex9System M₁ M₂ hM₁ hM₂).IsRegularAt p := by
  rw [HolonomicSystem.isRegularAt_iff, Fintype.linearIndependent_iff]; intro coef hc
  have hev : ∀ (a : Fin 2) (c : Fin 3), ∑ k : Fin (2 + 2),
      coef k * (partialQ (ex9System M₁ M₂ hM₁ hM₂).config k p a).ofLp c = 0 := fun a c ↦ by
    simpa [map_sum, map_smul, smul_eq_mul] using congr_arg (projParticleCLM a c) hc
  have h0 := hev 0 0; have h1 := hev 1 0; have h2 := hev 0 1; have h3 := hev 1 1
  simp only [partialQ_ex9System_ofLp] at h0 h1 h2 h3; simp at h0 h1 h2 h3
  intro j; fin_cases j <;> assumption
/-- Diagonal mass-metric tensor `diag(M₁, M₂, M₁, M₂)` of `ex9System`. -/
theorem metricG_ex9System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (i j : Fin (2 + 2))
    (p : ConfigTime (2 + 2)) : metricG (ex9System M₁ M₂ hM₁ hM₂) i j p =
      if i = j then (if i = 0 ∨ i = 2 then M₁ else M₂) else 0 := by
  rw [metricG_def, partialQ_massWeight_fn, euclidDot_def]
  simp only [Fin.sum_univ_two, massWeight_apply, show (ex9System M₁ M₂ hM₁ hM₂).mass = ![M₁, M₂]
    from rfl, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, partialQ_ex9System_ofLp]; fin_cases i <;> fin_cases j <;> simp
/-- Linear kinetic-energy coefficients `b_i` vanish identically for `ex9System`. -/
theorem linearB_ex9System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (i : Fin (2 + 2))
    (p : ConfigTime (2 + 2)) : linearB (ex9System M₁ M₂ hM₁ hM₂) i p = 0 :=
  linearB_of_partialT_zero _ (partialT_eq_zero_of_stat fun _ _ _ ↦ rfl) i p
/-- Zeroth-order kinetic-energy term `c` vanishes identically for `ex9System`. -/
theorem scalarC_ex9System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (p : ConfigTime (2 + 2)) :
    scalarC (ex9System M₁ M₂ hM₁ hM₂) p = 0 :=
  scalarC_of_partialT_zero _ (partialT_eq_zero_of_stat fun _ _ _ ↦ rfl) p
/-- Linear constraint coefficient matrix `diag((q₁ - q₀)/(q₂ - q₃), (q₁ - q₀)/(q₂ - q₃))`. -/
noncomputable def ex9LinCoeff : Fin 2 → Fin 2 → ConfigTime (2 + 2) → ℝ :=
  fun ν j pc ↦ if ν = j then (pc.1 1 - pc.1 0) / (pc.1 2 - pc.1 3) else 0
/-- Pointwise evaluation formula for `ex9LinCoeff`. -/
@[simp, grind =] theorem ex9LinCoeff_apply (ν j : Fin 2) (pc : ConfigTime (2 + 2)) :
    ex9LinCoeff ν j pc = if ν = j then (pc.1 1 - pc.1 0) / (pc.1 2 - pc.1 3) else 0 := by rfl
/-- Explicit linear constraints `q̇_{2+ν} = ((q₁ - q₀)/(q₂ - q₃)) q̇_ν` on `PhaseTime (2 + 2) 2`. -/
noncomputable def ex9Alpha : Fin 2 → PhaseTime (2 + 2) 2 → ℝ := linearConstraint ex9LinCoeff
/-- Definitional formula for `ex9Alpha`. -/
theorem ex9Alpha_def : ex9Alpha = linearConstraint ex9LinCoeff := by rfl
/-- Pointwise evaluation of `ex9Alpha` at `ν`. -/
@[simp, grind =] theorem ex9Alpha_apply (ν : Fin 2) (p : PhaseTime (2 + 2) 2) :
    ex9Alpha ν p = (p.1.1 1 - p.1.1 0) / (p.1.1 2 - p.1.1 3) * p.1.2 ν := by
  rw [ex9Alpha_def, linearConstraint_apply, Fin.sum_univ_two]; fin_cases ν <;> simp
/-- Equivalence between joining-line orthogonality conditions and `ex9Alpha` when `q₂ ≠ q₃`. -/
theorem ex9_constraint_iff {q : Fin (2 + 2) → ℝ} {v w : Fin 2 → ℝ} {t : ℝ} (hq : q 2 ≠ q 3) :
    (v 0 * (q 1 - q 0) + w 0 * (q 3 - q 2) = 0 ∧ v 1 * (q 1 - q 0) + w 1 * (q 3 - q 2) = 0) ↔
      ∀ ν : Fin 2, w ν = ex9Alpha ν ((q, v), t) := by
  have hsub : q 2 - q 3 ≠ 0 := sub_ne_zero.mpr hq
  rw [Fin.forall_fin_two]; simp only [ex9Alpha_apply]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨by rw [div_mul_eq_mul_div, eq_div_iff hsub]; linarith,
    by rw [div_mul_eq_mul_div, eq_div_iff hsub]; linarith⟩, ?_⟩
  rintro ⟨h0, h1⟩; rw [h0, h1]; exact ⟨by field_simp [hsub]; ring, by field_simp [hsub]; ring⟩
/-- Jacobi energy integral `E*` for two planar particles orthogonal to their joining line. -/
noncomputable def ex9Energy (M₁ M₂ : ℝ) (U₀ : (Fin (2 + 2) → ℝ) → ℝ) (p : PhaseTime (2 + 2) 2) :
    ℝ := (1 / 2 : ℝ) * (M₁ * (p.1.2 0) ^ 2 + M₂ * (p.1.2 1) ^ 2) *
    (1 + ((p.1.1 1 - p.1.1 0) / (p.1.1 2 - p.1.1 3)) ^ 2) - U₀ p.1.1
/-- Pointwise evaluation formula for `ex9Energy`. -/
@[simp, grind =] theorem ex9Energy_apply (M₁ M₂ : ℝ) (U₀ : (Fin (2 + 2) → ℝ) → ℝ)
    (p : PhaseTime (2 + 2) 2) : ex9Energy M₁ M₂ U₀ p =
      (1 / 2 : ℝ) * (M₁ * (p.1.2 0) ^ 2 + M₂ * (p.1.2 1) ^ 2) *
        (1 + ((p.1.1 1 - p.1.1 0) / (p.1.1 2 - p.1.1 3)) ^ 2) - U₀ p.1.1 := by rfl
private lemma contDiffAt_ex9LinCoeff {r : ℕ∞ω} {pc : ConfigTime (2 + 2)}
    (hq : pc.1 2 ≠ pc.1 3) (ν j : Fin 2) : ContDiffAt ℝ r (ex9LinCoeff ν j) pc := by
  rw [funext (ex9LinCoeff_apply ν j)]; by_cases h : ν = j <;> simp only [h, ↓reduceIte]
  · exact ContDiffAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hq)
  · exact contDiffAt_const
/-- Explicit Jacobi energy evaluation `systemEnergy = ex9Energy` whenever `q₂ ≠ q₃`. -/
theorem ex9_systemEnergy (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {U₀ : (Fin (2 + 2) → ℝ) → ℝ} {p : PhaseTime (2 + 2) 2} (hq : p.1.1 2 ≠ p.1.1 3)
    (hU₀ : DifferentiableAt ℝ U₀ p.1.1) : systemEnergy (constrainedLagrangian
      (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂)) ex9Alpha (fun pc ↦ U₀ pc.1)) p =
      ex9Energy M₁ M₂ U₀ p := by
  rw [ex9Alpha_def, systemEnergy_linear_stationary_eq _ ex9LinCoeff (fun pc ↦ U₀ pc.1) p
    ((contDiff_ex9System M₁ M₂ hM₁ hM₂).contDiffAt.of_le le_top)
    (fun ν j ↦ (contDiffAt_ex9LinCoeff (r := 1) hq ν j).differentiableAt one_ne_zero)
    (hU₀.comp (p.1.1, p.2) differentiableAt_fst)]
  simp [Fin.sum_univ_two, metricG_ex9System, scalarC_ex9System, ex9LinCoeff_apply, ex9Energy_apply,
    show (Fin.castAdd 2 (0 : Fin 2) : Fin (2 + 2)) = 0 from rfl,
    show (Fin.castAdd 2 (1 : Fin 2) : Fin (2 + 2)) = 1 from rfl]; ring
/-- Conservation of `ex9Energy` along smooth Voronec trajectories where `q t 2 ≠ q t 3`. -/
theorem ex9_energy_conserved (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {U₀ : (Fin (2 + 2) → ℝ) → ℝ} {q : ℝ → Fin (2 + 2) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hcon : SatisfiesConstraints ex9Alpha q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hU₀ : ∀ t ∈ I, ContDiffAt ℝ 1 U₀ (q t))
    (hne : ∀ t ∈ I, q t 2 ≠ q t 3) (hvor : ∀ t ∈ I, ∀ i : Fin 2,
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂))
          ex9Alpha) i (phasePoint q s)) t - phasePartialQ (restrictedKinetic
          (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂)) ex9Alpha) (Fin.castAdd 2 i) (phasePoint q t) -
        (∑ ν, phasePartialQ (restrictedKinetic (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂)) ex9Alpha)
          (Fin.natAdd 2 ν) (phasePoint q t) * phasePartialV (ex9Alpha ν) i (phasePoint q t)) -
        (∑ ν, coeffB ex9Alpha i ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂)) ex9Alpha ν (phasePoint q t)) =
      partialQ (fun pc : ConfigTime (2 + 2) ↦ U₀ pc.1) (Fin.castAdd 2 i) (q t, t) + ∑ ν,
        phasePartialV (ex9Alpha ν) i (phasePoint q t) *
          partialQ (fun pc : ConfigTime (2 + 2) ↦ U₀ pc.1) (Fin.natAdd 2 ν) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ex9Energy M₁ M₂ U₀ (phasePoint q t₁) = ex9Energy M₁ M₂ U₀ (phasePoint q t₂) := by
  have heq := energy_conserved_linear_stationary (U := fun pc ↦ U₀ pc.1) hI hconn
    (by rwa [← ex9Alpha_def]) hq (fun _ _ ↦ contDiffAt_kineticEnergy _
      ((contDiff_ex9System M₁ M₂ hM₁ hM₂).contDiffAt.of_le le_top))
    (fun t ht ν j ↦ contDiffAt_ex9LinCoeff (hne t ht) ν j)
    (fun t ht ↦ (hU₀ t ht).comp (q t, t) contDiffAt_fst)
    (fun t _ ↦ phasePartialT_linear_stat _ (contDiff_ex9System M₁ M₂ hM₁ hM₂)
      (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (phasePoint q t))
    (fun t _ _ _ ↦ partialT_eq_zero_of_stat (fun _ _ _ ↦ rfl) (q t, t))
    (by rwa [← ex9Alpha_def]) ht₁ ht₂
  rw [← ex9Alpha_def, ex9_systemEnergy M₁ M₂ hM₁ hM₂ (by simpa using hne t₁ ht₁)
      (by simpa using (hU₀ t₁ ht₁).differentiableAt one_ne_zero),
    ex9_systemEnergy M₁ M₂ hM₁ hM₂ (by simpa using hne t₂ ht₂)
      (by simpa using (hU₀ t₂ ht₂).differentiableAt one_ne_zero)] at heq; exact heq

/-! ### Perpendicular planar velocities coupled with joining-line conditions -/
/-- Planar velocity perpendicularity condition `vx₁ * vx₂ + vy₁ * vy₂ = 0`. -/
def ex10VelPerp (vx₁ vx₂ vy₁ vy₂ : ℝ) : Prop := vx₁ * vx₂ + vy₁ * vy₂ = 0
/-- Unfolding equivalence for `ex10VelPerp`. -/
@[simp, grind =] theorem ex10VelPerp_iff (vx₁ vx₂ vy₁ vy₂ : ℝ) :
    ex10VelPerp vx₁ vx₂ vy₁ vy₂ ↔ vx₁ * vx₂ + vy₁ * vy₂ = 0 := by rfl
/-- Orthogonality of the first planar velocity `(vx₁, vy₁)` to `(x₂ - x₁, y₂ - y₁)`. -/
def ex10CondC₁ (x₁ x₂ y₁ y₂ vx₁ vy₁ : ℝ) : Prop := vx₁ * (x₂ - x₁) + vy₁ * (y₂ - y₁) = 0
/-- Unfolding equivalence for `ex10CondC₁`. -/
@[simp, grind =] theorem ex10CondC₁_iff (x₁ x₂ y₁ y₂ vx₁ vy₁ : ℝ) :
    ex10CondC₁ x₁ x₂ y₁ y₂ vx₁ vy₁ ↔ vx₁ * (x₂ - x₁) + vy₁ * (y₂ - y₁) = 0 := by rfl
/-- Parallelism of the second planar velocity `(vx₂, vy₂)` to `(x₂ - x₁, y₂ - y₁)`. -/
def ex10CondC₂ (x₁ x₂ y₁ y₂ vx₂ vy₂ : ℝ) : Prop := vx₂ * (y₂ - y₁) - vy₂ * (x₂ - x₁) = 0
/-- Unfolding equivalence for `ex10CondC₂`. -/
@[simp, grind =] theorem ex10CondC₂_iff (x₁ x₂ y₁ y₂ vx₂ vy₂ : ℝ) :
    ex10CondC₂ x₁ x₂ y₁ y₂ vx₂ vy₂ ↔ vx₂ * (y₂ - y₁) - vy₂ * (x₂ - x₁) = 0 := by rfl
private lemma pair_sq_ne_zero {a b : ℝ} (h : (a, b) ≠ (0, 0)) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro hsq; apply h; ext <;> dsimp <;> nlinarith [sq_nonneg a, sq_nonneg b]
private lemma ex10_velPerp_of_C₁_C₂ {x₁ x₂ y₁ y₂ vx₁ vx₂ vy₁ vy₂ : ℝ}
    (hΔ : (x₂ - x₁, y₂ - y₁) ≠ (0, 0)) (hc₁ : vx₁ * (x₂ - x₁) + vy₁ * (y₂ - y₁) = 0)
    (hc₂ : vx₂ * (y₂ - y₁) - vy₂ * (x₂ - x₁) = 0) : vx₁ * vx₂ + vy₁ * vy₂ = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left (pair_sq_ne_zero hΔ)
  calc ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * (vx₁ * vx₂ + vy₁ * vy₂) =
      (vx₁ * (x₂ - x₁) + vy₁ * (y₂ - y₁)) * (vx₂ * (x₂ - x₁) + vy₂ * (y₂ - y₁)) +
        (vx₂ * (y₂ - y₁) - vy₂ * (x₂ - x₁)) * (vx₁ * (y₂ - y₁) - vy₁ * (x₂ - x₁)) := by ring
    _ = 0 := by rw [hc₁, hc₂]; ring
/-- Equivalence `(ex10VelPerp ∧ ex10CondC₁) ↔ (ex10CondC₁ ∧ ex10CondC₂)` for nonzero `v₁`, `Δq`. -/
theorem ex10_velPerp_and_C₁_iff {x₁ x₂ y₁ y₂ vx₁ vx₂ vy₁ vy₂ : ℝ}
    (hv₁ : (vx₁, vy₁) ≠ (0, 0)) (hΔ : (x₂ - x₁, y₂ - y₁) ≠ (0, 0)) :
    (ex10VelPerp vx₁ vx₂ vy₁ vy₂ ∧ ex10CondC₁ x₁ x₂ y₁ y₂ vx₁ vy₁) ↔
      (ex10CondC₁ x₁ x₂ y₁ y₂ vx₁ vy₁ ∧ ex10CondC₂ x₁ x₂ y₁ y₂ vx₂ vy₂) := by
  simp only [ex10VelPerp_iff, ex10CondC₁_iff, ex10CondC₂_iff]
  refine ⟨fun ⟨hp, hc₁⟩ ↦ ⟨hc₁, (mul_eq_zero.mp ?_).resolve_left (pair_sq_ne_zero hv₁)⟩,
    fun ⟨hc₁, hc₂⟩ ↦ ⟨ex10_velPerp_of_C₁_C₂ hΔ hc₁ hc₂, hc₁⟩⟩
  calc (vx₁ ^ 2 + vy₁ ^ 2) * (vx₂ * (y₂ - y₁) - vy₂ * (x₂ - x₁)) =
      (vx₁ * (x₂ - x₁) + vy₁ * (y₂ - y₁)) * (vx₂ * vy₁ - vy₂ * vx₁) -
        (vx₁ * vx₂ + vy₁ * vy₂) * (vy₁ * (x₂ - x₁) - vx₁ * (y₂ - y₁)) := by ring
    _ = 0 := by rw [hc₁, hp]; ring
/-- Equivalence `(ex10VelPerp ∧ ex10CondC₂) ↔ (ex10CondC₁ ∧ ex10CondC₂)` for nonzero `v₂`, `Δq`. -/
theorem ex10_velPerp_and_C₂_iff {x₁ x₂ y₁ y₂ vx₁ vx₂ vy₁ vy₂ : ℝ}
    (hv₂ : (vx₂, vy₂) ≠ (0, 0)) (hΔ : (x₂ - x₁, y₂ - y₁) ≠ (0, 0)) :
    (ex10VelPerp vx₁ vx₂ vy₁ vy₂ ∧ ex10CondC₂ x₁ x₂ y₁ y₂ vx₂ vy₂) ↔
      (ex10CondC₁ x₁ x₂ y₁ y₂ vx₁ vy₁ ∧ ex10CondC₂ x₁ x₂ y₁ y₂ vx₂ vy₂) := by
  simp only [ex10VelPerp_iff, ex10CondC₁_iff, ex10CondC₂_iff]
  refine ⟨fun ⟨hp, hc₂⟩ ↦ ⟨(mul_eq_zero.mp ?_).resolve_left (pair_sq_ne_zero hv₂), hc₂⟩,
    fun ⟨hc₁, hc₂⟩ ↦ ⟨ex10_velPerp_of_C₁_C₂ hΔ hc₁ hc₂, hc₂⟩⟩
  calc (vx₂ ^ 2 + vy₂ ^ 2) * (vx₁ * (x₂ - x₁) + vy₁ * (y₂ - y₁)) =
      (vx₁ * vx₂ + vy₁ * vy₂) * (vx₂ * (x₂ - x₁) + vy₂ * (y₂ - y₁)) +
        (vx₂ * (y₂ - y₁) - vy₂ * (x₂ - x₁)) * (vy₁ * vx₂ - vx₁ * vy₂) := by ring
    _ = 0 := by rw [hp, hc₂]; ring
/-- Linear constraint coefficient matrix `diag(-(q₁ - q₀)/(q₃ - q₂), (q₃ - q₂)/(q₁ - q₀))`. -/
noncomputable def ex10LinCoeff : Fin 2 → Fin 2 → ConfigTime (2 + 2) → ℝ :=
  fun ν j pc ↦ if ν = 0 then if j = 0 then -(pc.1 1 - pc.1 0) / (pc.1 3 - pc.1 2) else 0
    else if j = 1 then (pc.1 3 - pc.1 2) / (pc.1 1 - pc.1 0) else 0
/-- Pointwise evaluation formula for `ex10LinCoeff`. -/
@[simp, grind =] theorem ex10LinCoeff_apply (ν j : Fin 2) (pc : ConfigTime (2 + 2)) :
    ex10LinCoeff ν j pc = if ν = 0 then if j = 0 then -(pc.1 1 - pc.1 0) / (pc.1 3 - pc.1 2) else 0
      else if j = 1 then (pc.1 3 - pc.1 2) / (pc.1 1 - pc.1 0) else 0 := by rfl
/-- Explicit linear constraints `ex10Alpha` on `PhaseTime (2 + 2) 2`. -/
noncomputable def ex10Alpha : Fin 2 → PhaseTime (2 + 2) 2 → ℝ := linearConstraint ex10LinCoeff
/-- Definitional formula for `ex10Alpha`. -/
theorem ex10Alpha_def : ex10Alpha = linearConstraint ex10LinCoeff := by rfl
/-- Pointwise evaluation formula for `ex10Alpha`. -/
@[simp, grind =] theorem ex10Alpha_apply (ν : Fin 2) (p : PhaseTime (2 + 2) 2) :
    ex10Alpha ν p = if ν = 0 then -(p.1.1 1 - p.1.1 0) / (p.1.1 3 - p.1.1 2) * p.1.2 0
      else (p.1.1 3 - p.1.1 2) / (p.1.1 1 - p.1.1 0) * p.1.2 1 := by
  rw [ex10Alpha_def, linearConstraint_apply, Fin.sum_univ_two]; fin_cases ν <;> simp
/-- Equivalence between `ex10CondC₁ ∧ ex10CondC₂` and `ex10Alpha` when `q₀ ≠ q₁`, `q₂ ≠ q₃`. -/
theorem ex10_constraint_iff {q : Fin (2 + 2) → ℝ} {v w : Fin 2 → ℝ} {t : ℝ}
    (hqx : q 0 ≠ q 1) (hqy : q 2 ≠ q 3) : (ex10CondC₁ (q 0) (q 1) (q 2) (q 3) (v 0) (w 0) ∧
      ex10CondC₂ (q 0) (q 1) (q 2) (q 3) (v 1) (w 1)) ↔
      ∀ ν : Fin 2, w ν = ex10Alpha ν ((q, v), t) := by
  have hx : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr hqx.symm
  have hy : q 3 - q 2 ≠ 0 := sub_ne_zero.mpr hqy.symm
  rw [Fin.forall_fin_two]; simp only [ex10CondC₁_iff, ex10CondC₂_iff, ex10Alpha_apply, Fin.isValue,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [div_mul_eq_mul_div, eq_div_iff hy]; linarith,
    by rw [div_mul_eq_mul_div, eq_div_iff hx]; linarith⟩, ?_⟩
  rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨by field_simp [hy]; ring, by field_simp [hx]; ring⟩
/-- Jacobi energy integral `E*` for the coupled perpendicular-velocity planar system. -/
noncomputable def ex10Energy (M₁ M₂ : ℝ) (U₀ : (Fin (2 + 2) → ℝ) → ℝ) (p : PhaseTime (2 + 2) 2) :
    ℝ := (1 / 2 : ℝ) * M₁ * (p.1.2 0) ^ 2 * (1 + ((p.1.1 1 - p.1.1 0) / (p.1.1 3 - p.1.1 2)) ^ 2) +
    (1 / 2 : ℝ) * M₂ * (p.1.2 1) ^ 2 * (1 + ((p.1.1 3 - p.1.1 2) / (p.1.1 1 - p.1.1 0)) ^ 2) -
    U₀ p.1.1
/-- Pointwise evaluation formula for `ex10Energy`. -/
@[simp, grind =] theorem ex10Energy_apply (M₁ M₂ : ℝ) (U₀ : (Fin (2 + 2) → ℝ) → ℝ)
    (p : PhaseTime (2 + 2) 2) : ex10Energy M₁ M₂ U₀ p =
      (1 / 2 : ℝ) * M₁ * (p.1.2 0) ^ 2 * (1 + ((p.1.1 1 - p.1.1 0) / (p.1.1 3 - p.1.1 2)) ^ 2) +
        (1 / 2 : ℝ) * M₂ * (p.1.2 1) ^ 2 * (1 + ((p.1.1 3 - p.1.1 2) / (p.1.1 1 - p.1.1 0)) ^ 2) -
        U₀ p.1.1 := by rfl
private lemma contDiffAt_ex10LinCoeff {r : ℕ∞ω} {pc : ConfigTime (2 + 2)}
    (hqx : pc.1 0 ≠ pc.1 1) (hqy : pc.1 2 ≠ pc.1 3) (ν j : Fin 2) :
    ContDiffAt ℝ r (ex10LinCoeff ν j) pc := by
  fin_cases ν <;> fin_cases j <;> [
    exact (ContDiffAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hqy.symm) :
      ContDiffAt ℝ r (fun x : ConfigTime 4 ↦ -(x.1 1 - x.1 0) / (x.1 3 - x.1 2)) pc);
    exact contDiffAt_const; exact contDiffAt_const;
    exact (ContDiffAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hqx.symm) :
      ContDiffAt ℝ r (fun x : ConfigTime 4 ↦ (x.1 3 - x.1 2) / (x.1 1 - x.1 0)) pc)]
/-- Explicit Jacobi energy evaluation `systemEnergy = ex10Energy` when `q₀ ≠ q₁` and `q₂ ≠ q₃`. -/
theorem ex10_systemEnergy (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {U₀ : (Fin (2 + 2) → ℝ) → ℝ} {p : PhaseTime (2 + 2) 2} (hqx : p.1.1 0 ≠ p.1.1 1)
    (hqy : p.1.1 2 ≠ p.1.1 3) (hU₀ : DifferentiableAt ℝ U₀ p.1.1) : systemEnergy
      (constrainedLagrangian (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂)) ex10Alpha
        (fun pc ↦ U₀ pc.1)) p = ex10Energy M₁ M₂ U₀ p := by
  rw [ex10Alpha_def, systemEnergy_linear_stationary_eq _ ex10LinCoeff (fun pc ↦ U₀ pc.1) p
    ((contDiff_ex9System M₁ M₂ hM₁ hM₂).contDiffAt.of_le le_top)
    (fun ν j ↦ (contDiffAt_ex10LinCoeff (r := 1) hqx hqy ν j).differentiableAt one_ne_zero)
    (hU₀.comp (p.1.1, p.2) differentiableAt_fst)]
  simp [Fin.sum_univ_two, metricG_ex9System, scalarC_ex9System, ex10LinCoeff_apply,
    ex10Energy_apply, show (Fin.castAdd 2 (0 : Fin 2) : Fin (2 + 2)) = 0 from rfl,
    show (Fin.castAdd 2 (1 : Fin 2) : Fin (2 + 2)) = 1 from rfl]; ring
/-- Conservation of `ex10Energy` along smooth Voronec trajectories where `q t 0 ≠ q t 1`,
`q t 2 ≠ q t 3`. -/
theorem ex10_energy_conserved (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {U₀ : (Fin (2 + 2) → ℝ) → ℝ} {q : ℝ → Fin (2 + 2) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hcon : SatisfiesConstraints ex10Alpha q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hU₀ : ∀ t ∈ I, ContDiffAt ℝ 1 U₀ (q t))
    (hqx : ∀ t ∈ I, q t 0 ≠ q t 1) (hqy : ∀ t ∈ I, q t 2 ≠ q t 3) (hvor : ∀ t ∈ I, ∀ i : Fin 2,
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂))
          ex10Alpha) i (phasePoint q s)) t - phasePartialQ (restrictedKinetic
          (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂)) ex10Alpha) (Fin.castAdd 2 i) (phasePoint q t) -
        (∑ ν, phasePartialQ (restrictedKinetic (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂)) ex10Alpha)
          (Fin.natAdd 2 ν) (phasePoint q t) * phasePartialV (ex10Alpha ν) i (phasePoint q t)) -
        (∑ ν, coeffB ex10Alpha i ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (ex9System M₁ M₂ hM₁ hM₂)) ex10Alpha ν (phasePoint q t)) =
      partialQ (fun pc : ConfigTime (2 + 2) ↦ U₀ pc.1) (Fin.castAdd 2 i) (q t, t) + ∑ ν,
        phasePartialV (ex10Alpha ν) i (phasePoint q t) *
          partialQ (fun pc : ConfigTime (2 + 2) ↦ U₀ pc.1) (Fin.natAdd 2 ν) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ex10Energy M₁ M₂ U₀ (phasePoint q t₁) = ex10Energy M₁ M₂ U₀ (phasePoint q t₂) := by
  have heq := energy_conserved_linear_stationary (U := fun pc ↦ U₀ pc.1) hI hconn
    (by rwa [← ex10Alpha_def]) hq (fun _ _ ↦ contDiffAt_kineticEnergy _
      ((contDiff_ex9System M₁ M₂ hM₁ hM₂).contDiffAt.of_le le_top))
    (fun t ht ν j ↦ contDiffAt_ex10LinCoeff (hqx t ht) (hqy t ht) ν j)
    (fun t ht ↦ (hU₀ t ht).comp (q t, t) contDiffAt_fst)
    (fun t _ ↦ phasePartialT_linear_stat _ (contDiff_ex9System M₁ M₂ hM₁ hM₂)
      (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (phasePoint q t))
    (fun t _ _ _ ↦ partialT_eq_zero_of_stat (fun _ _ _ ↦ rfl) (q t, t))
    (by rwa [← ex10Alpha_def]) ht₁ ht₂
  rw [← ex10Alpha_def, ex10_systemEnergy M₁ M₂ hM₁ hM₂ (by simpa using hqx t₁ ht₁)
      (by simpa using hqy t₁ ht₁) (by simpa using (hU₀ t₁ ht₁).differentiableAt one_ne_zero),
    ex10_systemEnergy M₁ M₂ hM₁ hM₂ (by simpa using hqx t₂ ht₂)
      (by simpa using hqy t₂ ht₂) (by simpa using (hU₀ t₂ ht₂).differentiableAt one_ne_zero)] at heq
  exact heq

/-! ### Three-dimensional particle with stationary affine constraint -/
private lemma singleParticle3D_partialQ_ofLp (M : ℝ) (hM : 0 < M) (j : Fin 3) (pc : ConfigTime 3)
    (a : Fin 1) (c : Fin 3) :
    (partialQ (singleParticle3DSystem M hM).config j pc a).ofLp c = if j = c then 1 else 0 := by
  rw [partialQ_ofLp (((contDiff_singleParticle3DSystem M hM).contDiffAt).differentiableAt
    (by simp))]; fin_cases a; simp
private lemma singleParticle3D_metricG (M : ℝ) (hM : 0 < M) (i j : Fin 3) (pc : ConfigTime 3) :
    metricG (singleParticle3DSystem M hM) i j pc = if i = j then M else 0 := by
  rw [metricG_def, partialQ_massWeight_fn, euclidDot_def]
  simp only [Fin.sum_univ_one, massWeight_apply, singleParticle3DSystem_mass, inner_smul_left,
    RCLike.conj_to_real, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    singleParticle3D_partialQ_ofLp]; fin_cases i <;> fin_cases j <;> simp
private lemma singleParticle3D_linearB (M : ℝ) (hM : 0 < M) (i : Fin 3) (pc : ConfigTime 3) :
    linearB (singleParticle3DSystem M hM) i pc = 0 :=
  linearB_of_partialT_zero _ (partialT_eq_zero_of_stat fun _ _ _ ↦ by ext a; fin_cases a; simp) i pc
private lemma singleParticle3D_scalarC (M : ℝ) (hM : 0 < M) (pc : ConfigTime 3) :
    scalarC (singleParticle3DSystem M hM) pc = 0 :=
  scalarC_of_partialT_zero _ (partialT_eq_zero_of_stat fun _ _ _ ↦ by ext a; fin_cases a; simp) pc
/-- Linear velocity coefficients `(b * q₁, a * q₀)` of the 3D stationary affine constraint. -/
def ex11LinCoeff (a b : ℝ) : Fin 1 → Fin 2 → ConfigTime (2 + 1) → ℝ :=
  fun _ j pc ↦ if j = 0 then b * pc.1 1 else a * pc.1 0
/-- Pointwise evaluation formula for `ex11LinCoeff`. -/
@[simp, grind =] theorem ex11LinCoeff_apply (a b : ℝ) (ν : Fin 1) (j : Fin 2)
    (pc : ConfigTime (2 + 1)) : ex11LinCoeff a b ν j pc =
      if j = 0 then b * pc.1 1 else a * pc.1 0 := by rfl
/-- Explicit stationary affine constraint `q̇₂ = a * q₀ * q̇₁ + b * q₁ * q̇₀ + c`. -/
def ex11Alpha (a b c : ℝ) : Fin 1 → PhaseTime (2 + 1) 2 → ℝ :=
  affineConstraint (ex11LinCoeff a b) (fun _ _ ↦ c)
/-- Definitional formula for `ex11Alpha`. -/
theorem ex11Alpha_def (a b c : ℝ) : ex11Alpha a b c =
    affineConstraint (ex11LinCoeff a b) (fun _ _ ↦ c) := by rfl
/-- Pointwise evaluation formula for `ex11Alpha`. -/
@[simp, grind =] theorem ex11Alpha_apply (a b c : ℝ) (ν : Fin 1) (p : PhaseTime (2 + 1) 2) :
    ex11Alpha a b c ν p = a * p.1.1 0 * p.1.2 1 + b * p.1.1 1 * p.1.2 0 + c := by
  rw [ex11Alpha_def, affineConstraint_apply, Fin.sum_univ_two]; simp; ring
/-- Equivalence between `a * q₀ * q̇₁ + b * q̇₀ * q₁ + c - q̇₂ = 0` and `ex11Alpha`. -/
theorem ex11_constraint_iff (a b c : ℝ) (q : Fin (2 + 1) → ℝ) (v : Fin 2 → ℝ) (w : Fin 1 → ℝ)
    (t : ℝ) : a * q 0 * v 1 + b * v 0 * q 1 + c - w 0 = 0 ↔
      w 0 = ex11Alpha a b c 0 ((q, v), t) := by
  rw [ex11Alpha_apply]; constructor <;> intro h <;> linarith
/-- Exact constrained Lagrangian `L* = T* - V` for a 3D particle of mass `M` under `ex11Alpha`. -/
theorem ex11_constrainedLagrangian (M : ℝ) (hM : 0 < M) (a b c : ℝ) (V : (Fin (2 + 1) → ℝ) → ℝ)
    (p : PhaseTime (2 + 1) 2) : constrainedLagrangian (kineticEnergy (singleParticle3DSystem M hM))
      (ex11Alpha a b c) (fun pc ↦ -V pc.1) p = (1 / 2 : ℝ) * M *
      ((1 + b ^ 2 * (p.1.1 1) ^ 2) * (p.1.2 0) ^ 2 + (1 + a ^ 2 * (p.1.1 0) ^ 2) * (p.1.2 1) ^ 2 +
        2 * a * b * p.1.1 0 * p.1.1 1 * p.1.2 0 * p.1.2 1 +
        2 * c * (a * p.1.1 0 * p.1.2 1 + b * p.1.1 1 * p.1.2 0) + c ^ 2) - V p.1.1 := by
  rw [constrainedLagrangian_apply, restrictedKinetic_apply, restrictedKineticEnergy_eq_tmobile]
  simp [Fin.sum_univ_two, singleParticle3D_metricG, singleParticle3D_linearB,
    singleParticle3D_scalarC, ex11Alpha_apply,
    show (Fin.castAdd 1 (0 : Fin 2) : Fin 3) = 0 from rfl,
    show (Fin.castAdd 1 (1 : Fin 2) : Fin 3) = 1 from rfl,
    show (Fin.natAdd 2 (0 : Fin 1) : Fin 3) = 2 from rfl]; ring
/-- Mechanical energy `E*` of a 3D particle of mass `M` under `ex11Alpha` and potential `V`. -/
noncomputable def ex11Energy (M a b c : ℝ) (V : (Fin (2 + 1) → ℝ) → ℝ) (p : PhaseTime (2 + 1) 2) :
    ℝ := (1 / 2 : ℝ) * M * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) +
    (1 / 2 : ℝ) * M * (a * p.1.1 0 * p.1.2 1 + b * p.1.1 1 * p.1.2 0 + c) *
      (a * p.1.1 0 * p.1.2 1 + b * p.1.1 1 * p.1.2 0 - c) + V p.1.1
/-- Pointwise evaluation formula for `ex11Energy`. -/
@[simp, grind =] theorem ex11Energy_apply (M a b c : ℝ) (V : (Fin (2 + 1) → ℝ) → ℝ)
    (p : PhaseTime (2 + 1) 2) : ex11Energy M a b c V p =
      (1 / 2 : ℝ) * M * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) +
        (1 / 2 : ℝ) * M * (a * p.1.1 0 * p.1.2 1 + b * p.1.1 1 * p.1.2 0 + c) *
          (a * p.1.1 0 * p.1.2 1 + b * p.1.1 1 * p.1.2 0 - c) + V p.1.1 := by rfl
private lemma contDiff_ex11LinCoeff (a b : ℝ) (ν : Fin 1) (j : Fin 2) :
    ContDiff ℝ ⊤ (ex11LinCoeff a b ν j) := by
  fin_cases j <;> [exact (by fun_prop : ContDiff ℝ ⊤ fun x : ConfigTime 3 ↦ b * x.1 1);
    exact (by fun_prop : ContDiff ℝ ⊤ fun x : ConfigTime 3 ↦ a * x.1 0)]
/-- Exact Legendre mechanical energy evaluation `systemEnergy = ex11Energy` under `ex11Alpha`. -/
theorem ex11_systemEnergy (M : ℝ) (hM : 0 < M) (a b c : ℝ) {V : (Fin (2 + 1) → ℝ) → ℝ}
    {p : PhaseTime (2 + 1) 2} (hV : DifferentiableAt ℝ V p.1.1) : systemEnergy
      (constrainedLagrangian (kineticEnergy (singleParticle3DSystem M hM)) (ex11Alpha a b c)
        (fun pc ↦ -V pc.1)) p = ex11Energy M a b c V p := by
  have had : ∀ ν j, DifferentiableAt ℝ (ex11LinCoeff a b ν j) (p.1.1, p.2) := fun ν j ↦
    ((contDiff_ex11LinCoeff a b ν j).contDiffAt (x := (p.1.1, p.2))).differentiableAt (by simp)
  have hα : ∀ ν, DifferentiableAt ℝ (ex11Alpha a b c ν) p := fun ν ↦ by
    rw [ex11Alpha_def]; exact differentiableAt_affineConstraint (had ν) (differentiableAt_const c)
  have hbar : barAlpha (ex11Alpha a b c) 0 p = ex11Alpha a b c 0 p - c := by
    rw [ex11Alpha_def]; exact barAlpha_affineConstraint (had 0) (differentiableAt_const c)
  rw [systemEnergy_kineticEnergy_eq_explicit _ (ex11Alpha a b c) (fun pc ↦ -V pc.1) p
    ((contDiff_singleParticle3DSystem M hM).contDiffAt.of_le le_top) hα
    ((hV.comp (p.1.1, p.2) differentiableAt_fst).neg)]
  simp [Fin.sum_univ_two, singleParticle3D_metricG, singleParticle3D_linearB,
    singleParticle3D_scalarC, hbar, ex11Alpha_apply, ex11Energy_apply,
    show (Fin.castAdd 1 (0 : Fin 2) : Fin 3) = 0 from rfl,
    show (Fin.castAdd 1 (1 : Fin 2) : Fin 3) = 1 from rfl,
    show (Fin.natAdd 2 (0 : Fin 1) : Fin 3) = 2 from rfl]; ring
/-- Conservation of `ex11Energy` along smooth Voronec trajectories when `V(q) = V₀ (q 0) (q 1)`. -/
theorem ex11_energy_conserved (M : ℝ) (hM : 0 < M) (a b c : ℝ) {V₀ : ℝ → ℝ → ℝ}
    {q : ℝ → Fin (2 + 1) → ℝ} {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hcon : SatisfiesConstraints (ex11Alpha a b c) q I) (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t)
    (hV₀ : ∀ t ∈ I, ContDiffAt ℝ 1 (Function.uncurry V₀) (q t 0, q t 1))
    (hvor : ∀ t ∈ I, ∀ i : Fin 2,
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (singleParticle3DSystem M hM))
          (ex11Alpha a b c)) i (phasePoint q s)) t - phasePartialQ (restrictedKinetic
          (kineticEnergy (singleParticle3DSystem M hM)) (ex11Alpha a b c)) (Fin.castAdd 1 i)
          (phasePoint q t) - (∑ ν, phasePartialQ (restrictedKinetic
          (kineticEnergy (singleParticle3DSystem M hM)) (ex11Alpha a b c)) (Fin.natAdd 2 ν)
          (phasePoint q t) * phasePartialV (ex11Alpha a b c ν) i (phasePoint q t)) -
        (∑ ν, coeffB (ex11Alpha a b c) i ν (phasePoint q t) (indepAccel q t) * depMomentum
          (kineticEnergy (singleParticle3DSystem M hM)) (ex11Alpha a b c) ν (phasePoint q t)) =
      partialQ (fun pc : ConfigTime (2 + 1) ↦ -V₀ (pc.1 0) (pc.1 1)) (Fin.castAdd 1 i) (q t, t) +
        ∑ ν, phasePartialV (ex11Alpha a b c ν) i (phasePoint q t) *
          partialQ (fun pc : ConfigTime (2 + 1) ↦ -V₀ (pc.1 0) (pc.1 1)) (Fin.natAdd 2 ν) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ex11Energy M a b c (fun x ↦ V₀ (x 0) (x 1)) (phasePoint q t₁) =
      ex11Energy M a b c (fun x ↦ V₀ (x 0) (x 1)) (phasePoint q t₂) := by
  let V : (Fin (2 + 1) → ℝ) → ℝ := fun x ↦ V₀ (x 0) (x 1)
  have hVq : ∀ t ∈ I, ContDiffAt ℝ 1 V (q t) := fun t ht ↦ ContDiffAt.comp (q t) (hV₀ t ht)
    ((contDiffAt_pi.mp contDiffAt_id 0).prodMk (contDiffAt_pi.mp contDiffAt_id 1))
  have heq := energy_conserved_affine_stationary (U := fun pc ↦ -V pc.1) hI hconn
    (by rwa [← ex11Alpha_def]) hq (fun _ _ ↦ contDiffAt_kineticEnergy _
      ((contDiff_singleParticle3DSystem M hM).contDiffAt.of_le le_top))
    (fun _ _ ν j ↦ (contDiff_ex11LinCoeff a b ν j).contDiffAt.of_le le_top)
    (fun _ _ _ ↦ contDiffAt_const) (fun t ht ↦ ((hVq t ht).comp (q t, t) contDiffAt_fst).neg)
    (fun t _ _ _ ↦ partialT_eq_zero_of_stat (fun _ _ _ ↦ rfl) (q t, t))
    (fun t _ ↦ by
      rw [phasePartialT_apply, ← ex11Alpha_def]
      refine fderiv_apply_eq_zero_of_line_const fun s ↦ ?_
      rw [ex11_constrainedLagrangian M hM a b c V, ex11_constrainedLagrangian M hM a b c V]; simp)
    (fun t _ ↦ by
      have hLQ : phasePartialQ (constrainedLagrangian (kineticEnergy (singleParticle3DSystem M hM))
          (ex11Alpha a b c) (fun pc ↦ -V pc.1)) 2 (phasePoint q t) = 0 := by
        rw [phasePartialQ_apply]; refine fderiv_apply_eq_zero_of_line_const fun s ↦ ?_
        rw [ex11_constrainedLagrangian M hM a b c V, ex11_constrainedLagrangian M hM a b c V]
        simp [V]
      have haQ : ∀ j : Fin 2, partialQ (ex11LinCoeff a b 0 j) 2 (q t, t) = 0 := fun j ↦ by
        rw [partialQ_apply]
        exact fderiv_apply_eq_zero_of_line_const fun s ↦ by fin_cases j <;> simp
      simp [Fin.sum_univ_two, ← ex11Alpha_def, hLQ, haQ])
    (by rw [← ex11Alpha_def]; exact hvor) ht₁ ht₂
  rw [← ex11Alpha_def, ex11_systemEnergy M hM a b c (V := V)
      (by simpa using (hVq t₁ ht₁).differentiableAt one_ne_zero),
    ex11_systemEnergy M hM a b c (V := V)
      (by simpa using (hVq t₂ ht₂).differentiableAt one_ne_zero)] at heq; exact heq
end
end Papers.arxiv_2107_04595
