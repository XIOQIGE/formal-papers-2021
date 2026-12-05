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

public import Papers.arxiv_2107_04595.EnergyBalance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Worked Planar Energy-Balance Examples for Nonlinear Nonholonomic Systems

Shared diagonal-Cartesian holonomic-system infrastructure together with concrete holonomic
systems, explicit nonlinear constraints `α`, restricted kinetic energies `T*`, Euler contractions
`barAlpha` and `barB`, explicit mechanical energies `systemEnergy`, and first-integral
conservation theorems for the nonholonomic pendulum and `N`-particle parallel-velocity systems
(`arXiv:2107.04595v1`, Section 3, Examples 4–5).

## Main declarations

* Diagonal-Cartesian helpers: `isRegularAt_of_slot`, `linearB_of_clm_zero`, `scalarC_of_clm_zero`,
  `metricG_of_slot`, `contDiff_kineticEnergy_of_diag`, `restrictedKinetic_of_diag`,
  `phasePartialT_indep_time`, `phasePartialT_constrained_zero`, `barB_eq_zero_of_eventuallyEq`,
  `systemEnergy_eq_restrictedKinetic_sub`.
* Nonholonomic pendulum: `ex4System`, `ex4Alpha`, `ex4Energy`, `contDiff_ex4System`,
  `isRegularAt_ex4System`, `metricG_ex4System`, `linearB_ex4System`, `scalarC_ex4System`,
  `ex4_restrictedKinetic`, `ex4_barAlpha`, `ex4_barB`, `ex4_systemEnergy`, `ex4_energy_conserved`.
* Planar particles with parallel velocities: `ex5System`, `ex5CoordMass`, `ex5Alpha`, `ex5Energy`,
  `contDiff_ex5System`, `isRegularAt_ex5System`, `metricG_ex5System`, `linearB_ex5System`,
  `scalarC_ex5System`, `ex5_restrictedKinetic`, `ex5_barAlpha`, `ex5_barB`, `ex5_systemEnergy`,
  `ex5_energy_conserved`.

## Source correspondence and errata

* Sec. 3 Example 4 (`main.tex:847-867`): nonholonomic pendulum energy balance and first integral.
  In `main.tex:864`, the displayed integral `I` prints a spurious duplicated `+ \frac{1}{2} M_2`
  term; `ex4Energy` and `ex4_systemEnergy` formalize the exact formula `T* - U₀(q)`.
* Sec. 3 Example 5 (`main.tex:869-889`): `N` planar particles with parallel velocities.
-/

namespace Papers.arxiv_2107_04595

public section

open scoped Topology ContDiff RealInnerProductSpace

/-! ### Common infrastructure for time-independent Cartesian systems and energy balances -/

private lemma linearIndependent_clm_coord {N n : ℕ} (L : ConfigTime n →L[ℝ] ParticleSpace N)
    (hcoord : ∀ j : Fin n, ∃ (a : Fin N) (c : Fin 3),
      ∀ k : Fin n, (L (Pi.single k 1, 0) a).ofLp c = (Pi.single k (1 : ℝ) : Fin n → ℝ) j)
    (p : ConfigTime n) : LinearIndependent ℝ (fun k : Fin n ↦ partialQ L k p) := by
  rw [Fintype.linearIndependent_iff]; intro coef hc j; obtain ⟨a, c, hac⟩ := hcoord j
  have hpart : ∀ k : Fin n, partialQ L k p = L (Pi.single k 1, 0) := fun k ↦ by
    rw [partialQ_apply, L.hasFDerivAt.fderiv]
  let proj : ParticleSpace N →ₗ[ℝ] ℝ :=
    { toFun := fun U ↦ (U a).ofLp c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev := congr_arg proj hc
  simp only [map_sum, map_smul, smul_eq_mul, hpart] at hev
  change ∑ k : Fin n, coef k * (L (Pi.single k 1, 0) a).ofLp c = 0 at hev
  simp only [hac, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hev
  exact hev

/-- Regularity of a holonomic system whose configuration map assigns injective Cartesian particle
coordinate slots via a continuous linear map. -/
theorem isRegularAt_of_slot {N n : ℕ} (sys : HolonomicSystem N n)
    (L : ConfigTime n →L[ℝ] ParticleSpace N) (slot : Fin n → Fin N × Fin 3)
    (hcfg : sys.config = L) (hslot : Function.Injective slot)
    (hbasis : ∀ k a c, (L (Pi.single k 1, 0) a).ofLp c = if (a, c) = slot k then 1 else 0)
    (p : ConfigTime n) : sys.IsRegularAt p := by
  rw [HolonomicSystem.isRegularAt_iff, hcfg]
  refine linearIndependent_clm_coord L (fun j ↦ ⟨(slot j).1, (slot j).2, fun k ↦ ?_⟩) p
  rw [hbasis, Prod.mk.eta]; simp [hslot.eq_iff, Pi.single_apply]

private lemma partialT_of_clm_zero {N n : ℕ} (sys : HolonomicSystem N n)
    (L : ConfigTime n →L[ℝ] ParticleSpace N) (hcfg : sys.config = L) (ht0 : L (0, 1) = 0)
    (p : ConfigTime n) : partialT sys.config p = 0 := by
  rw [partialT_apply, hcfg, L.hasFDerivAt.fderiv, ht0]

/-- Vanishing linear velocity coefficient `b_i` for a stationary linear configuration map. -/
theorem linearB_of_clm_zero {N n : ℕ} (sys : HolonomicSystem N n)
    (L : ConfigTime n →L[ℝ] ParticleSpace N) (hcfg : sys.config = L) (ht0 : L (0, 1) = 0)
    (i : Fin n) (p : ConfigTime n) : linearB sys i p = 0 := by
  rw [linearB_def, partialT_of_clm_zero sys L hcfg ht0 p, euclidDot_zero_right]

/-- Vanishing zeroth-order kinetic term `c` for a time-independent linear configuration map. -/
theorem scalarC_of_clm_zero {N n : ℕ} (sys : HolonomicSystem N n)
    (L : ConfigTime n →L[ℝ] ParticleSpace N) (hcfg : sys.config = L) (ht0 : L (0, 1) = 0)
    (p : ConfigTime n) : scalarC sys p = 0 := by
  rw [scalarC_def, partialT_of_clm_zero sys L hcfg ht0 p, euclidDot_zero_right, mul_zero]

/-- Diagonal mass-metric tensor formula for a linear Cartesian slot-indexed configuration map. -/
theorem metricG_of_slot {N n : ℕ} (sys : HolonomicSystem N n)
    (L : ConfigTime n →L[ℝ] ParticleSpace N) (slot : Fin n → Fin N × Fin 3)
    (hcfg : sys.config = L) (hslot : Function.Injective slot)
    (hbasis : ∀ k a c, (L (Pi.single k 1, 0) a).ofLp c = if (a, c) = slot k then 1 else 0)
    (i j : Fin n) (p : ConfigTime n) :
    metricG sys i j p = if i = j then sys.mass (slot i).1 else 0 := by
  rw [metricG_def, partialQ_massWeight_fn, euclidDot_def]
  have hq : ∀ k, partialQ sys.config k p = L (Pi.single k 1, 0) := fun k ↦ by
    rw [partialQ_apply, hcfg, L.hasFDerivAt.fderiv]
  simp only [massWeight_apply, hq, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply,
    RCLike.inner_apply, hbasis]
  split_ifs with hij
  · subst hij
    have hterm (a : Fin N) : (∑ c : Fin 3, (if (a, c) = slot i then (1 : ℝ) else 0) *
        (if (a, c) = slot i then 1 else 0)) = if a = (slot i).1 then 1 else 0 := by
      by_cases ha : a = (slot i).1 <;> [subst ha; skip] <;> simp [Prod.ext_iff, *]
    simp_rw [hterm]; simp
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hinner : ∑ c : Fin 3, (if (a, c) = slot j then (1 : ℝ) else 0) *
        (if (a, c) = slot i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        by_cases hj : (a, c) = slot j
        · simp [hj, show slot j ≠ slot i from fun heq ↦ hij (hslot heq.symm)]
        · simp [hj]
    rw [hinner, mul_zero]

private lemma kineticEnergy_of_diag {N n : ℕ} (sys : HolonomicSystem N n) (diag : Fin n → ℝ)
    (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (hb : ∀ i pc, linearB sys i pc = 0) (hc : ∀ pc, scalarC sys pc = 0)
    (p : PhaseTime n n) :
    kineticEnergy sys p = (1 / 2 : ℝ) * ∑ i : Fin n, diag i * (p.1.2 i) ^ 2 := by
  rw [kineticEnergy_eq_quad_affine]
  simp only [hb, zero_mul, Finset.sum_const_zero, add_zero, hc]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [hg i]; ring

/-- Smoothness of `kineticEnergy` for a stationary system with constant diagonal metric. -/
theorem contDiff_kineticEnergy_of_diag {N n : ℕ} (sys : HolonomicSystem N n)
    (diag : Fin n → ℝ) (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (hb : ∀ i pc, linearB sys i pc = 0) (hc : ∀ pc, scalarC sys pc = 0) :
    ContDiff ℝ ⊤ (kineticEnergy sys) := by
  rw [show kineticEnergy sys = fun p ↦ (1 / 2 : ℝ) * ∑ i : Fin n, diag i * (p.1.2 i) ^ 2 from
    funext (kineticEnergy_of_diag sys diag hg hb hc)]
  fun_prop

/-- Restricted kinetic energy formula for a stationary system with diagonal metric `diag`. -/
theorem restrictedKinetic_of_diag {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (diag : Fin (m + k) → ℝ) (α : Fin k → PhaseTime (m + k) m → ℝ)
    (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (hb : ∀ i pc, linearB sys i pc = 0) (hc : ∀ pc, scalarC sys pc = 0)
    (p : PhaseTime (m + k) m) :
    restrictedKinetic (kineticEnergy sys) α p = (1 / 2 : ℝ) *
      ((∑ r : Fin m, diag (Fin.castAdd k r) * (p.1.2 r) ^ 2) +
        ∑ ν : Fin k, diag (Fin.natAdd m ν) * (α ν p) ^ 2) := by
  rw [restrictedKinetic_apply, restrictedKineticEnergy_eq_tmobile]
  simp only [hb, zero_mul, Finset.sum_const_zero, add_zero, hc]
  have hr : (∑ r : Fin m, ∑ s : Fin m,
      metricG sys (Fin.castAdd k r) (Fin.castAdd k s) (p.1.1, p.2) * p.1.2 r * p.1.2 s) =
      ∑ r : Fin m, diag (Fin.castAdd k r) * (p.1.2 r) ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by simp [hg, Fin.castAdd_inj]; ring
  have hν : (∑ ν : Fin k, ∑ μ : Fin k,
      metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) * α ν p * α μ p) =
      ∑ ν : Fin k, diag (Fin.natAdd m ν) * (α ν p) ^ 2 :=
    Finset.sum_congr rfl fun ν _ ↦ by simp [hg, Fin.natAdd_inj]; ring
  have hcross : (∑ r : Fin m, ∑ ν : Fin k,
      metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * p.1.2 r * α ν p) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun ν _ ↦ by
      have hne : Fin.castAdd k r ≠ Fin.natAdd m ν := fun h ↦ by
        have := congr_arg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
      simp [hg, hne]
  rw [hr, hν, hcross, add_zero]

/-- Vanishing time partial derivative of a phase-space observable independent of explicit time. -/
theorem phasePartialT_indep_time {n m : ℕ} (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (p : PhaseTime n m) : phasePartialT (fun x : PhaseTime n m ↦ g x.1) p = 0 := by
  by_cases h : DifferentiableAt ℝ (fun x : PhaseTime n m ↦ g x.1) p
  · rw [phasePartialT_eq_deriv h]; simp
  · rw [phasePartialT_apply, fderiv_zero_of_not_differentiableAt h]; simp

/-- Vanishing `∂L*/∂t` for a stationary diagonal-metric system with stationary constraints and
potential. -/
theorem phasePartialT_constrained_zero {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (diag : Fin (m + k) → ℝ) (α : Fin k → PhaseTime (m + k) m → ℝ)
    (U₀ : (Fin (m + k) → ℝ) → ℝ) (p : PhaseTime (m + k) m)
    (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (hb : ∀ i pc, linearB sys i pc = 0) (hc : ∀ pc, scalarC sys pc = 0)
    (hαd : ∀ ν : Fin k, DifferentiableAt ℝ (α ν) p) (hαt : ∀ ν : Fin k, phasePartialT (α ν) p = 0)
    (hU₀ : DifferentiableAt ℝ U₀ p.1.1) :
    phasePartialT (constrainedLagrangian (kineticEnergy sys) α (fun pc ↦ U₀ pc.1)) p = 0 := by
  have hTd : DifferentiableAt ℝ (kineticEnergy sys)
      ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) :=
    (contDiff_kineticEnergy_of_diag sys diag hg hb hc).contDiffAt.differentiableAt (by simp)
  have hTstar : DifferentiableAt ℝ (restrictedKinetic (kineticEnergy sys) α) p := by
    rw [restrictedKinetic_def]; exact differentiableAt_restrictToConstraints hTd hαd
  have hUp : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ U₀ x.1.1) p :=
    hU₀.comp p differentiableAt_fst.fst
  rw [constrainedLagrangian_def, phasePartialT_add hTstar hUp,
    phasePartialT_indep_time (fun uv : (Fin (m + k) → ℝ) × (Fin m → ℝ) ↦ U₀ uv.1) p, add_zero,
    restrictedKinetic_def, phasePartialT_restrictToConstraints hTd hαd]
  have hT0 : phasePartialT (kineticEnergy sys)
      ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) = 0 := by
    rw [show kineticEnergy sys = fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin (m + k), diag i * (x.1.2 i) ^ 2
      from funext (kineticEnergy_of_diag sys diag hg hb hc)]
    exact phasePartialT_indep_time (fun uv : (Fin (m + k) → ℝ) × (Fin (m + k) → ℝ) ↦
      (1 / 2 : ℝ) * ∑ i : Fin (m + k), diag i * (uv.2 i) ^ 2) _
  simp [hT0, hαt]

/-- Vanishing kinematic coefficient `B̄_ν` when `ᾱ_ν = α_ν` on a neighborhood of `p` and `α` is
stationary at `p`. -/
theorem barB_eq_zero_of_eventuallyEq {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {p : PhaseTime (m + k) m} (ν : Fin k)
    (hnhds : barAlpha α ν =ᶠ[𝓝 p] α ν) (hμ : ∀ μ : Fin k, barAlpha α μ p = α μ p)
    (ht0 : phasePartialT (α ν) p = 0) (accel : Fin m → ℝ) : barB α ν p accel = 0 := by
  have hT : phasePartialT (barAlpha α ν) p = 0 := by
    rw [phasePartialT_apply, hnhds.fderiv_eq, ← phasePartialT_apply, ht0]
  rw [barB_def]
  simp only [hT, phasePartialQ_apply, phasePartialV_apply, hnhds.fderiv_eq, hμ, sub_self,
    mul_zero, Finset.sum_const_zero, add_zero]

/-- Identity `E_{L*} = T* - U₀(q)` for a stationary system when `ᾱ_ν = α_ν` for all `ν`. -/
theorem systemEnergy_eq_restrictedKinetic_sub {N m k : ℕ}
    (sys : HolonomicSystem N (m + k)) (α : Fin k → PhaseTime (m + k) m → ℝ)
    (U₀ : (Fin (m + k) → ℝ) → ℝ) (p : PhaseTime (m + k) m)
    (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2))
    (hb : ∀ j pc, linearB sys j pc = 0) (hC : ∀ pc, scalarC sys pc = 0)
    (hα : ∀ ν : Fin k, DifferentiableAt ℝ (α ν) p) (hbar : ∀ ν : Fin k, barAlpha α ν p = α ν p)
    (hU₀ : DifferentiableAt ℝ U₀ p.1.1) :
    systemEnergy (constrainedLagrangian (kineticEnergy sys) α (fun pc ↦ U₀ pc.1)) p =
      restrictedKinetic (kineticEnergy sys) α p - U₀ p.1.1 := by
  rw [systemEnergy_kineticEnergy_eq_explicit sys α (fun pc ↦ U₀ pc.1) p hc hα
      (hU₀.comp (p.1.1, p.2) differentiableAt_fst),
    restrictedKinetic_apply, restrictedKineticEnergy_eq_tmobile]
  simp only [hb, hC, hbar, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  have h1 : (∑ ν : Fin k, ∑ μ : Fin k,
      metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) *
        (α ν p * α μ p - (1 / 2 : ℝ) * α ν p * α μ p)) =
      (1 / 2 : ℝ) * ∑ ν : Fin k, ∑ μ : Fin k,
        metricG sys (Fin.natAdd m ν) (Fin.natAdd m μ) (p.1.1, p.2) * α ν p * α μ p := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ r : Fin m, ∑ ν : Fin k,
      metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * α ν p * p.1.2 r) =
      ∑ r : Fin m, ∑ ν : Fin k,
        metricG sys (Fin.castAdd k r) (Fin.natAdd m ν) (p.1.1, p.2) * p.1.2 r * α ν p :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

private lemma energy_conserved_stationary_diag {N m k : ℕ}
    (sys : HolonomicSystem N (m + k)) (diag : Fin (m + k) → ℝ)
    (α : Fin k → PhaseTime (m + k) m → ℝ) (U₀ : (Fin (m + k) → ℝ) → ℝ)
    (E : PhaseTime (m + k) m → ℝ) {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hcon : SatisfiesConstraints α q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hU₀ : ∀ t ∈ I, ContDiffAt ℝ 1 U₀ (q t))
    (hg : ∀ i j pc, metricG sys i j pc = if i = j then diag i else 0)
    (hb : ∀ i pc, linearB sys i pc = 0) (hc : ∀ pc, scalarC sys pc = 0)
    (hα : ∀ t ∈ I, ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hαt : ∀ t ∈ I, ∀ ν : Fin k, phasePartialT (α ν) (phasePoint q t) = 0)
    (hbar : ∀ t ∈ I, ∀ ν : Fin k, barAlpha α ν (phasePoint q t) = α ν (phasePoint q t))
    (hbarB : ∀ t ∈ I, ∀ ν : Fin k, barB α ν (phasePoint q t) (indepAccel q t) = 0)
    (hE : ∀ t ∈ I, DifferentiableAt ℝ U₀ (phasePoint q t).1.1 →
      systemEnergy (constrainedLagrangian (kineticEnergy sys) α (fun pc ↦ U₀ pc.1))
        (phasePoint q t) = E (phasePoint q t))
    (hvor : ∀ t ∈ I, ∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
          (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd k i)
          (phasePoint q t) -
        (∑ ν : Fin k, phasePartialQ (restrictedKinetic (kineticEnergy sys) α)
          (Fin.natAdd m ν) (phasePoint q t) * phasePartialV (α ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
      partialQ (fun pc : ConfigTime (m + k) ↦ U₀ pc.1) (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
          partialQ (fun pc : ConfigTime (m + k) ↦ U₀ pc.1) (Fin.natAdd m ν) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : E (phasePoint q t₁) = E (phasePoint q t₂) := by
  have hU₀' (t) (ht : t ∈ I) : DifferentiableAt ℝ U₀ (phasePoint q t).1.1 := by
    simpa only [phasePoint_fst_fst] using (hU₀ t ht).differentiableAt one_ne_zero
  have hT (t) (_ : t ∈ I) : ContDiffAt ℝ 2 (kineticEnergy sys) (fullPhasePoint q t) :=
    (contDiff_kineticEnergy_of_diag sys diag hg hb hc).contDiffAt.of_le le_top
  have hU (t) (ht : t ∈ I) : ContDiffAt ℝ 1 (fun pc : ConfigTime (m + k) ↦ U₀ pc.1) (q t, t) :=
    (hU₀ t ht).comp (q t, t) contDiffAt_fst
  have hbal (t) (ht : t ∈ I) :
      (∑ ν : Fin k, (barAlpha α ν (phasePoint q t) - α ν (phasePoint q t)) *
          phasePartialQ (constrainedLagrangian (kineticEnergy sys) α (fun pc ↦ U₀ pc.1))
            (Fin.natAdd m ν) (phasePoint q t)) +
        (∑ ν : Fin k, barB α ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy sys) α ν (phasePoint q t)) -
        phasePartialT (constrainedLagrangian (kineticEnergy sys) α (fun pc ↦ U₀ pc.1))
          (phasePoint q t) = 0 := by
    have hLT := phasePartialT_constrained_zero sys diag α U₀ (phasePoint q t) hg hb hc
      (fun ν ↦ (hα t ht ν).differentiableAt (by simp)) (hαt t ht) (hU₀' t ht)
    simp only [hbar t ht, hbarB t ht, hLT, sub_self, zero_mul, Finset.sum_const_zero, add_zero]
  have heq := energy_conserved_voronec hI hconn hcon hq hT hα hU hvor hbal ht₁ ht₂
  rwa [hE t₁ ht₁ (hU₀' t₁ ht₁), hE t₂ ht₂ (hU₀' t₂ ht₂)] at heq

/-! ### Nonholonomic pendulum -/

/-- Two-particle planar system `(q₀, q₁, q₂, q₃) = (x₁, y₁, y₂, x₂)` for the nonholonomic
pendulum, with particle `0` at `(q₀, q₁, 0)` of mass `M₁` and particle `1` at `(q₃, q₂, 0)` of
mass `M₂`. -/
noncomputable def ex4System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    HolonomicSystem 2 (3 + 1) where
  mass := ![M₁, M₂]
  mass_pos := fun a ↦ by fin_cases a <;> simpa using ‹_›
  config := fun p a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (Fin.cases ![p.1 0, p.1 1, 0] (fun _ ↦ ![p.1 3, p.1 2, 0]) a)

/-- Mass vector of `ex4System`. -/
@[simp] theorem ex4System_mass (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (ex4System M₁ M₂ hM₁ hM₂).mass = ![M₁, M₂] := by rfl

/-- Configuration map of `ex4System`. -/
@[simp] theorem ex4System_config (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (p : ConfigTime (3 + 1)) (a : Fin 2) :
    (ex4System M₁ M₂ hM₁ hM₂).config p a = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (Fin.cases ![p.1 0, p.1 1, 0] (fun _ ↦ ![p.1 3, p.1 2, 0]) a) := by rfl

private noncomputable def ex4CLM : ConfigTime (3 + 1) →L[ℝ] ParticleSpace 2 :=
  ContinuousLinearMap.pi fun a ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun c : Fin 3 ↦
        ((if a = 0 then ![ContinuousLinearMap.proj (0 : Fin 4), ContinuousLinearMap.proj 1, 0] c
          else ![ContinuousLinearMap.proj (3 : Fin 4), ContinuousLinearMap.proj 2, 0] c)).comp
          (ContinuousLinearMap.fst ℝ _ _))

private lemma ex4System_config_eq_clm (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (ex4System M₁ M₂ hM₁ hM₂).config = ex4CLM := by
  ext p a c; fin_cases a <;> fin_cases c <;> rfl

private def ex4Slot : Fin (3 + 1) → Fin 2 × Fin 3 := ![(0, 0), (0, 1), (1, 1), (1, 0)]

private lemma ex4Slot_injective : Function.Injective ex4Slot := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [ex4Slot]

private lemma ex4CLM_basis (k : Fin (3 + 1)) (a : Fin 2) (c : Fin 3) :
    (ex4CLM (Pi.single k 1, 0) a).ofLp c = if (a, c) = ex4Slot k then 1 else 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases c <;> simp [ex4CLM, ex4Slot]

/-- Smoothness of the nonholonomic pendulum configuration map `ex4System`. -/
theorem contDiff_ex4System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    ContDiff ℝ ⊤ (ex4System M₁ M₂ hM₁ hM₂).config := by
  rw [ex4System_config_eq_clm]; exact ex4CLM.contDiff

/-- Regularity of `ex4System` at every configuration-time point. -/
theorem isRegularAt_ex4System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (p : ConfigTime (3 + 1)) : (ex4System M₁ M₂ hM₁ hM₂).IsRegularAt p :=
  isRegularAt_of_slot _ ex4CLM ex4Slot (ex4System_config_eq_clm M₁ M₂ hM₁ hM₂)
    ex4Slot_injective ex4CLM_basis p

/-- Mass-metric tensor entries of `ex4System`: diagonal with `(M₁, M₁, M₂, M₂)`. -/
theorem metricG_ex4System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (i j : Fin (3 + 1)) (p : ConfigTime (3 + 1)) :
    metricG (ex4System M₁ M₂ hM₁ hM₂) i j p = if i = j then ![M₁, M₁, M₂, M₂] i else 0 := by
  rw [metricG_of_slot _ ex4CLM ex4Slot (ex4System_config_eq_clm M₁ M₂ hM₁ hM₂)
    ex4Slot_injective ex4CLM_basis i j p]
  split_ifs with hij
  · subst hij; fin_cases i <;> simp [ex4Slot]
  · rfl

/-- Linear velocity coefficients `b_i` of `ex4System` vanish identically. -/
theorem linearB_ex4System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (i : Fin (3 + 1)) (p : ConfigTime (3 + 1)) :
    linearB (ex4System M₁ M₂ hM₁ hM₂) i p = 0 :=
  linearB_of_clm_zero _ ex4CLM (ex4System_config_eq_clm M₁ M₂ hM₁ hM₂)
    (by ext a c; fin_cases a <;> fin_cases c <;> simp [ex4CLM]) i p

/-- Zeroth-order kinetic term `c` of `ex4System` vanishes identically. -/
theorem scalarC_ex4System (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (p : ConfigTime (3 + 1)) : scalarC (ex4System M₁ M₂ hM₁ hM₂) p = 0 :=
  scalarC_of_clm_zero _ ex4CLM (ex4System_config_eq_clm M₁ M₂ hM₁ hM₂)
    (by ext a c; fin_cases a <;> fin_cases c <;> simp [ex4CLM]) p

/-- Explicit nonholonomic pendulum constraint `q̇₃ = (q̇₂ / q₃) (q₁ - q₂ + q₀ q̇₀ / q̇₁)`. -/
noncomputable def ex4Alpha : Fin 1 → PhaseTime (3 + 1) 3 → ℝ := fun _ p ↦
  (p.1.2 2 / p.1.1 3) * (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1)

/-- Definitional formula for `ex4Alpha`. -/
theorem ex4Alpha_def : ex4Alpha = fun _ p ↦
    (p.1.2 2 / p.1.1 3) * (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) := by rfl

/-- Evaluation formula for `ex4Alpha`. -/
@[simp, grind =] theorem ex4Alpha_apply (ν : Fin 1) (p : PhaseTime (3 + 1) 3) :
    ex4Alpha ν p =
      (p.1.2 2 / p.1.1 3) * (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) := by rfl

private lemma contDiffAt_ex4Alpha {p : PhaseTime (3 + 1) 3}
    (hq₃ : p.1.1 3 ≠ 0) (hv₁ : p.1.2 1 ≠ 0) : ContDiffAt ℝ ⊤ (ex4Alpha 0) p := by
  rw [show ex4Alpha 0 = fun x ↦ (x.1.2 2 / x.1.1 3) *
      (x.1.1 1 - x.1.1 2 + x.1.1 0 * x.1.2 0 / x.1.2 1) from funext (ex4Alpha_apply 0)]
  have h1 : ContDiffAt ℝ ⊤ (fun x : PhaseTime 4 3 ↦ x.1.2 2 / x.1.1 3) p :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hq₃
  have h2 : ContDiffAt ℝ ⊤ (fun x : PhaseTime 4 3 ↦ x.1.1 0 * x.1.2 0 / x.1.2 1) p :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hv₁
  have h3 : ContDiffAt ℝ ⊤ (fun x : PhaseTime 4 3 ↦ x.1.1 1 - x.1.1 2) p := by fun_prop
  exact h1.mul (h3.add h2)

/-- Explicit restricted kinetic energy `T*` for the nonholonomic pendulum. -/
theorem ex4_restrictedKinetic (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (p : PhaseTime (3 + 1) 3) :
    restrictedKinetic (kineticEnergy (ex4System M₁ M₂ hM₁ hM₂)) ex4Alpha p =
      (1 / 2 : ℝ) * M₁ * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) +
        (1 / 2 : ℝ) * M₂ * (p.1.2 2) ^ 2 *
          (1 + (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) ^ 2 / (p.1.1 3) ^ 2) := by
  rw [restrictedKinetic_of_diag _ ![M₁, M₁, M₂, M₂] ex4Alpha (metricG_ex4System M₁ M₂ hM₁ hM₂)
    (linearB_ex4System M₁ M₂ hM₁ hM₂) (scalarC_ex4System M₁ M₂ hM₁ hM₂) p,
    Fin.sum_univ_three, Fin.sum_univ_one]
  change (1 / 2 : ℝ) * ((M₁ * (p.1.2 0) ^ 2 + M₁ * (p.1.2 1) ^ 2 + M₂ * (p.1.2 2) ^ 2) +
    M₂ * (ex4Alpha 0 p) ^ 2) = _
  rw [ex4Alpha_apply, mul_pow, div_pow]; ring

/-- Euler contraction identity `ᾱ₀ = α₀` for `ex4Alpha` when `q₃ ≠ 0` and `q̇₁ ≠ 0`. -/
theorem ex4_barAlpha {p : PhaseTime (3 + 1) 3} (hq₃ : p.1.1 3 ≠ 0) (hv₁ : p.1.2 1 ≠ 0) :
    barAlpha ex4Alpha 0 p = ex4Alpha 0 p := by
  rw [barAlpha_def, Fin.sum_univ_three]
  have hdc (j : Fin 4) : DifferentiableAt ℝ (fun x : PhaseTime 4 3 ↦ x.1.1 j) p := by fun_prop
  have hdv (s : Fin 3) : DifferentiableAt ℝ (fun x : PhaseTime 4 3 ↦ x.1.2 s) p := by fun_prop
  have hca : ContDiffAt ℝ ⊤ (fun x : PhaseTime 4 3 ↦ x.1.2 2 / x.1.1 3) p :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hq₃
  have hcq : ContDiffAt ℝ ⊤ (fun x : PhaseTime 4 3 ↦ x.1.1 0 * x.1.2 0 / x.1.2 1) p :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hv₁
  have hda := hca.differentiableAt (by simp)
  have hdq := hcq.differentiableAt (by simp)
  have hds : DifferentiableAt ℝ (fun x : PhaseTime 4 3 ↦ x.1.1 1 - x.1.1 2) p := by fun_prop
  have hdm : DifferentiableAt ℝ (fun x : PhaseTime 4 3 ↦ x.1.1 0 * x.1.2 0) p := by fun_prop
  have hdb : DifferentiableAt ℝ
      (fun x : PhaseTime 4 3 ↦ x.1.1 1 - x.1.1 2 + x.1.1 0 * x.1.2 0 / x.1.2 1) p := hds.add hdq
  have hpart (r : Fin 3) : phasePartialV (ex4Alpha 0) r p =
      ((if r = 2 then 1 else 0) / p.1.1 3) * (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) +
        (p.1.2 2 / p.1.1 3) * (p.1.1 0 * (((if r = 0 then 1 else 0) * p.1.2 1 -
          p.1.2 0 * (if r = 1 then 1 else 0)) / (p.1.2 1) ^ 2)) := by
    rw [show ex4Alpha 0 = fun x ↦ (x.1.2 2 / x.1.1 3) *
        (x.1.1 1 - x.1.1 2 + x.1.1 0 * x.1.2 0 / x.1.2 1) from funext (ex4Alpha_apply 0),
      phasePartialV_mul r hda hdb, phasePartialV_div r (hdv 2) (hdc 3) hq₃,
      phasePartialV_add r hds hdq, phasePartialV_sub r (hdc 1) (hdc 2),
      phasePartialV_div r hdm (hdv 1) hv₁, phasePartialV_mul r (hdc 0) (hdv 0)]
    simp; field_simp; fin_cases r <;> simp <;> ring
  simp only [hpart, ex4Alpha_apply]; norm_num; field_simp; ring

/-- Kinematic coefficient `B̄₀` vanishes for `ex4Alpha` when `q₃ ≠ 0` and `q̇₁ ≠ 0`. -/
theorem ex4_barB {p : PhaseTime (3 + 1) 3} (hq₃ : p.1.1 3 ≠ 0) (hv₁ : p.1.2 1 ≠ 0)
    (accel : Fin 3 → ℝ) : barB ex4Alpha 0 p accel = 0 := by
  have hopen : IsOpen {x : PhaseTime (3 + 1) 3 | x.1.1 3 ≠ 0 ∧ x.1.2 1 ≠ 0} :=
    (isOpen_ne.preimage (by fun_prop : Continuous fun x : PhaseTime (3 + 1) 3 ↦ x.1.1 3)).inter
      (isOpen_ne.preimage (by fun_prop : Continuous fun x : PhaseTime (3 + 1) 3 ↦ x.1.2 1))
  have hnhds : barAlpha ex4Alpha 0 =ᶠ[𝓝 p] ex4Alpha 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hq₃, hv₁⟩) fun _ hx ↦ ex4_barAlpha hx.1 hx.2
  have ht0 : phasePartialT (ex4Alpha 0) p = 0 :=
    phasePartialT_indep_time (n := 3 + 1) (m := 3) (fun uv ↦ (uv.2 2 / uv.1 3) *
      (uv.1 1 - uv.1 2 + uv.1 0 * uv.2 0 / uv.2 1)) p
  exact barB_eq_zero_of_eventuallyEq 0 hnhds (fun μ ↦ by fin_cases μ; exact ex4_barAlpha hq₃ hv₁)
    ht0 accel

/-- Explicit mechanical energy `T* - U₀(q)` for the nonholonomic pendulum. -/
noncomputable def ex4Energy (M₁ M₂ : ℝ) (U₀ : (Fin (3 + 1) → ℝ) → ℝ)
    (p : PhaseTime (3 + 1) 3) : ℝ :=
  (1 / 2 : ℝ) * M₁ * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) +
    (1 / 2 : ℝ) * M₂ * (p.1.2 2) ^ 2 *
      (1 + (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) ^ 2 / (p.1.1 3) ^ 2) - U₀ p.1.1

/-- Definitional formula for `ex4Energy`. -/
theorem ex4Energy_def (M₁ M₂ : ℝ) (U₀ : (Fin (3 + 1) → ℝ) → ℝ) (p : PhaseTime (3 + 1) 3) :
    ex4Energy M₁ M₂ U₀ p = (1 / 2 : ℝ) * M₁ * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) +
      (1 / 2 : ℝ) * M₂ * (p.1.2 2) ^ 2 *
        (1 + (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) ^ 2 / (p.1.1 3) ^ 2) -
      U₀ p.1.1 := by rfl

/-- Explicit `systemEnergy` formula for `ex4System` with stationary potential `U(q, t) = U₀ q`. -/
theorem ex4_systemEnergy (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {U₀ : (Fin (3 + 1) → ℝ) → ℝ} {p : PhaseTime (3 + 1) 3}
    (hq₃ : p.1.1 3 ≠ 0) (hv₁ : p.1.2 1 ≠ 0) (hU₀ : DifferentiableAt ℝ U₀ p.1.1) :
    systemEnergy (constrainedLagrangian (kineticEnergy (ex4System M₁ M₂ hM₁ hM₂))
        ex4Alpha (fun pc ↦ U₀ pc.1)) p = ex4Energy M₁ M₂ U₀ p := by
  rw [systemEnergy_eq_restrictedKinetic_sub _ ex4Alpha U₀ p
      ((contDiff_ex4System M₁ M₂ hM₁ hM₂).contDiffAt.of_le le_top)
      (linearB_ex4System M₁ M₂ hM₁ hM₂) (scalarC_ex4System M₁ M₂ hM₁ hM₂)
      (fun ν ↦ by fin_cases ν; exact (contDiffAt_ex4Alpha hq₃ hv₁).differentiableAt (by simp))
      (fun ν ↦ by fin_cases ν; exact ex4_barAlpha hq₃ hv₁) hU₀,
    ex4_restrictedKinetic, ex4Energy_def]

/-- Conservation of `ex4Energy` along `C^2` nonholonomic-pendulum trajectories satisfying the
Voronec equations with stationary potential `U₀`, `q₃ ≠ 0`, and `q̇₁ ≠ 0`. -/
theorem ex4_energy_conserved (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {U₀ : (Fin (3 + 1) → ℝ) → ℝ} {q : ℝ → Fin (3 + 1) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hcon : SatisfiesConstraints ex4Alpha q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hU₀ : ∀ t ∈ I, ContDiffAt ℝ 1 U₀ (q t))
    (hq₃ : ∀ t ∈ I, q t 3 ≠ 0) (hv₁ : ∀ t ∈ I, indepVel q t 1 ≠ 0)
    (hvor : ∀ t ∈ I, ∀ i : Fin 3,
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (ex4System M₁ M₂ hM₁ hM₂))
          ex4Alpha) i (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic (kineticEnergy (ex4System M₁ M₂ hM₁ hM₂)) ex4Alpha)
          (Fin.castAdd 1 i) (phasePoint q t) -
        phasePartialQ (restrictedKinetic (kineticEnergy (ex4System M₁ M₂ hM₁ hM₂)) ex4Alpha)
          (Fin.natAdd 3 0) (phasePoint q t) * phasePartialV (ex4Alpha 0) i (phasePoint q t) -
        coeffB ex4Alpha i 0 (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (ex4System M₁ M₂ hM₁ hM₂)) ex4Alpha 0 (phasePoint q t) =
      partialQ (fun pc : ConfigTime (3 + 1) ↦ U₀ pc.1) (Fin.castAdd 1 i) (q t, t) +
        phasePartialV (ex4Alpha 0) i (phasePoint q t) *
          partialQ (fun pc : ConfigTime (3 + 1) ↦ U₀ pc.1) (Fin.natAdd 3 0) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ex4Energy M₁ M₂ U₀ (phasePoint q t₁) = ex4Energy M₁ M₂ U₀ (phasePoint q t₂) := by
  have hq₃' (t) (ht : t ∈ I) : (phasePoint q t).1.1 3 ≠ 0 := by
    simpa only [phasePoint_fst_fst] using hq₃ t ht
  have hv₁' (t) (ht : t ∈ I) : (phasePoint q t).1.2 1 ≠ 0 := by
    simpa only [phasePoint_fst_snd] using hv₁ t ht
  exact energy_conserved_stationary_diag _ ![M₁, M₁, M₂, M₂] ex4Alpha U₀
    (ex4Energy M₁ M₂ U₀) hI hconn hcon hq hU₀ (metricG_ex4System M₁ M₂ hM₁ hM₂)
    (linearB_ex4System M₁ M₂ hM₁ hM₂) (scalarC_ex4System M₁ M₂ hM₁ hM₂)
    (fun t ht ν ↦ by
      fin_cases ν; exact (contDiffAt_ex4Alpha (hq₃' t ht) (hv₁' t ht)).of_le le_top)
    (fun _ _ ν ↦ by
      fin_cases ν; exact phasePartialT_indep_time (n := 3 + 1) (m := 3)
        (fun uv ↦ (uv.2 2 / uv.1 3) * (uv.1 1 - uv.1 2 + uv.1 0 * uv.2 0 / uv.2 1)) _)
    (fun t ht ν ↦ by fin_cases ν; exact ex4_barAlpha (hq₃' t ht) (hv₁' t ht))
    (fun t ht ν ↦ by fin_cases ν; exact ex4_barB (hq₃' t ht) (hv₁' t ht) _)
    (fun t ht hU' ↦ ex4_systemEnergy M₁ M₂ hM₁ hM₂ (hq₃' t ht) (hv₁' t ht) hU')
    (fun t ht i ↦ by simpa only [Fin.sum_univ_one] using hvor t ht i) ht₁ ht₂

/-! ### `N = k + 1` planar particles with parallel velocities -/

/-- Planar system of `N = k + 1` particles with coordinates
`(x₀, …, x_k, y₀, y₁, …, y_k)` (`m = k + 2` independent, `k` dependent). -/
noncomputable def ex5System (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a) :
    HolonomicSystem (k + 1) ((k + 2) + k) where
  mass := M
  mass_pos := hM
  config := fun p a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (Fin.cases (p.1 (Fin.castAdd k (Fin.castSucc a)))
      (Fin.cases (Fin.cases (p.1 (Fin.castAdd k (Fin.last (k + 1))))
        (fun ν ↦ p.1 (Fin.natAdd (k + 2) ν)) a) (fun _ ↦ 0)))

/-- Mass vector of `ex5System`. -/
@[simp] theorem ex5System_mass (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a) :
    (ex5System k M hM).mass = M := by rfl

/-- Configuration map of `ex5System`. -/
@[simp] theorem ex5System_config (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a)
    (p : ConfigTime ((k + 2) + k)) (a : Fin (k + 1)) :
    (ex5System k M hM).config p a = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (Fin.cases (p.1 (Fin.castAdd k (Fin.castSucc a)))
        (Fin.cases (Fin.cases (p.1 (Fin.castAdd k (Fin.last (k + 1))))
          (fun ν ↦ p.1 (Fin.natAdd (k + 2) ν)) a) (fun _ ↦ 0))) := by rfl

/-- Particle mass corresponding to coordinate `j` in `ex5System`. -/
def ex5CoordMass (k : ℕ) (M : Fin (k + 1) → ℝ) (j : Fin ((k + 2) + k)) : ℝ :=
  Fin.addCases (Fin.snoc M (M 0)) (fun ν : Fin k ↦ M ν.succ) j

/-- Definitional formula for `ex5CoordMass`. -/
theorem ex5CoordMass_def (k : ℕ) (M : Fin (k + 1) → ℝ) (j : Fin ((k + 2) + k)) :
    ex5CoordMass k M j = Fin.addCases (Fin.snoc M (M 0)) (fun ν : Fin k ↦ M ν.succ) j := by rfl

private noncomputable def ex5CLM (k : ℕ) :
    ConfigTime ((k + 2) + k) →L[ℝ] ParticleSpace (k + 1) :=
  ContinuousLinearMap.pi fun a ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun c : Fin 3 ↦
        if c = 0 then
          (ContinuousLinearMap.proj (Fin.castAdd k (Fin.castSucc a))).comp
            (ContinuousLinearMap.fst ℝ _ _)
        else if c = 1 then
          Fin.cases ((ContinuousLinearMap.proj (Fin.castAdd k (Fin.last (k + 1)))).comp
              (ContinuousLinearMap.fst ℝ _ _))
            (fun ν ↦ (ContinuousLinearMap.proj (Fin.natAdd (k + 2) ν)).comp
              (ContinuousLinearMap.fst ℝ _ _)) a
        else 0)

private lemma ex5System_config_eq_clm (k : ℕ) (M : Fin (k + 1) → ℝ)
    (hM : ∀ a : Fin (k + 1), 0 < M a) : (ex5System k M hM).config = ex5CLM k := by
  ext p a c; fin_cases c <;> [rfl; exact Fin.cases rfl (fun _ ↦ rfl) a; rfl]

private def ex5Slot (k : ℕ) : Fin ((k + 2) + k) → Fin (k + 1) × Fin 3 :=
  Fin.addCases (Fin.snoc (fun a : Fin (k + 1) ↦ (a, 0)) (0, 1)) (fun ν : Fin k ↦ (ν.succ, 1))

@[elab_as_elim]
private lemma finEx5Cases {k : ℕ} {P : Fin ((k + 2) + k) → Prop}
    (hlast : P (Fin.castAdd k (Fin.last (k + 1))))
    (hcast : ∀ a : Fin (k + 1), P (Fin.castAdd k a.castSucc))
    (hnat : ∀ ν : Fin k, P (Fin.natAdd (k + 2) ν)) (i : Fin ((k + 2) + k)) : P i :=
  i.addCases (fun r ↦ r.lastCases hlast hcast) hnat

private lemma ex5Slot_injective (k : ℕ) : Function.Injective (ex5Slot k) := by
  intro i j h; induction i using finEx5Cases <;> induction j using finEx5Cases <;>
    simp_all [ex5Slot, (Fin.succ_ne_zero _).symm]

private lemma ex5CLM_basis (k : ℕ) (i : Fin ((k + 2) + k)) (a : Fin (k + 1)) (c : Fin 3) :
    (ex5CLM k (Pi.single i 1, 0) a).ofLp c = if (a, c) = ex5Slot k i then 1 else 0 := by
  let e : Fin ((k + 2) + k) → ℝ := Pi.single i 1
  fin_cases c
  · change e (Fin.castAdd k a.castSucc) = if (a, 0) = ex5Slot k i then 1 else 0
    rw [show (a, (0 : Fin 3)) = ex5Slot k (Fin.castAdd k a.castSucc) by simp [ex5Slot]]
    simp [e, (ex5Slot_injective k).eq_iff, Pi.single_apply]
  · refine a.cases ?_ fun μ ↦ ?_
    · change e (Fin.castAdd k (Fin.last (k + 1))) = if (0, 1) = ex5Slot k i then 1 else 0
      rw [show ((0 : Fin (k + 1)), (1 : Fin 3)) = ex5Slot k (Fin.castAdd k (Fin.last (k + 1))) by
        simp [ex5Slot]]
      simp [e, (ex5Slot_injective k).eq_iff, Pi.single_apply]
    · change e (Fin.natAdd (k + 2) μ) = if (μ.succ, 1) = ex5Slot k i then 1 else 0
      rw [show (μ.succ, (1 : Fin 3)) = ex5Slot k (Fin.natAdd (k + 2) μ) by simp [ex5Slot]]
      simp [e, (ex5Slot_injective k).eq_iff, Pi.single_apply]
  · induction i using finEx5Cases <;> simp [ex5CLM, ex5Slot]

/-- Smoothness of `ex5System`. -/
theorem contDiff_ex5System (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a) :
    ContDiff ℝ ⊤ (ex5System k M hM).config := by
  rw [ex5System_config_eq_clm]; exact (ex5CLM k).contDiff

/-- Regularity of `ex5System` at every configuration-time point. -/
theorem isRegularAt_ex5System (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a)
    (p : ConfigTime ((k + 2) + k)) : (ex5System k M hM).IsRegularAt p :=
  isRegularAt_of_slot _ (ex5CLM k) (ex5Slot k) (ex5System_config_eq_clm k M hM)
    (ex5Slot_injective k) (ex5CLM_basis k) p

/-- Mass-metric tensor entries of `ex5System`: diagonal with `ex5CoordMass k M`. -/
theorem metricG_ex5System (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a)
    (i j : Fin ((k + 2) + k)) (p : ConfigTime ((k + 2) + k)) :
    metricG (ex5System k M hM) i j p = if i = j then ex5CoordMass k M i else 0 := by
  rw [metricG_of_slot _ (ex5CLM k) (ex5Slot k) (ex5System_config_eq_clm k M hM)
    (ex5Slot_injective k) (ex5CLM_basis k) i j p]
  split_ifs with hij
  · subst hij; induction i using finEx5Cases <;> simp [ex5Slot, ex5CoordMass_def]
  · rfl

/-- Linear velocity coefficients `b_i` of `ex5System` vanish identically. -/
theorem linearB_ex5System (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a)
    (i : Fin ((k + 2) + k)) (p : ConfigTime ((k + 2) + k)) :
    linearB (ex5System k M hM) i p = 0 :=
  linearB_of_clm_zero _ (ex5CLM k) (ex5System_config_eq_clm k M hM)
    (by ext a c; fin_cases c <;> [simp [ex5CLM]; refine a.cases ?_ (fun _ ↦ ?_) <;>
      simp [ex5CLM]; simp [ex5CLM]]) i p

/-- Zeroth-order kinetic term `c` of `ex5System` vanishes identically. -/
theorem scalarC_ex5System (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a)
    (p : ConfigTime ((k + 2) + k)) : scalarC (ex5System k M hM) p = 0 :=
  scalarC_of_clm_zero _ (ex5CLM k) (ex5System_config_eq_clm k M hM)
    (by ext a c; fin_cases c <;> [simp [ex5CLM]; refine a.cases ?_ (fun _ ↦ ?_) <;>
      simp [ex5CLM]; simp [ex5CLM]]) p

/-- Explicit parallel-velocity constraint `α_ν = (q̇_{ν+1} / q̇₀) q̇_{k+1}` for `N = k + 1` planar
particles. -/
noncomputable def ex5Alpha (k : ℕ) : Fin k → PhaseTime ((k + 2) + k) (k + 2) → ℝ :=
  fun ν p ↦ (p.1.2 (Fin.castSucc ν.succ) / p.1.2 0) * p.1.2 (Fin.last (k + 1))

/-- Definitional formula for `ex5Alpha`. -/
theorem ex5Alpha_def (k : ℕ) : ex5Alpha k =
    fun ν p ↦ (p.1.2 (Fin.castSucc ν.succ) / p.1.2 0) * p.1.2 (Fin.last (k + 1)) := by rfl

/-- Evaluation formula for `ex5Alpha`. -/
@[simp, grind =] theorem ex5Alpha_apply (k : ℕ) (ν : Fin k)
    (p : PhaseTime ((k + 2) + k) (k + 2)) :
    ex5Alpha k ν p = (p.1.2 (Fin.castSucc ν.succ) / p.1.2 0) * p.1.2 (Fin.last (k + 1)) := by rfl

private lemma contDiffAt_ex5Alpha (k : ℕ) (ν : Fin k)
    {p : PhaseTime ((k + 2) + k) (k + 2)} (hv₀ : p.1.2 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (ex5Alpha k ν) p := by
  rw [show ex5Alpha k ν = fun x ↦ (x.1.2 (Fin.castSucc ν.succ) / x.1.2 0) *
    x.1.2 (Fin.last (k + 1)) from funext (ex5Alpha_apply k ν)]
  exact ContDiffAt.mul (ContDiffAt.div (by fun_prop) (by fun_prop) hv₀) (by fun_prop)

/-- Explicit restricted kinetic energy `T*` for `N = k + 1` planar particles with parallel
velocities when `q̇₀ ≠ 0`. -/
theorem ex5_restrictedKinetic (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a)
    {p : PhaseTime ((k + 2) + k) (k + 2)} (hv₀ : p.1.2 0 ≠ 0) :
    restrictedKinetic (kineticEnergy (ex5System k M hM)) (ex5Alpha k) p =
      (1 / 2 : ℝ) * ∑ a : Fin (k + 1),
        M a * (p.1.2 (Fin.castSucc a)) ^ 2 * (1 + (p.1.2 (Fin.last (k + 1)) / p.1.2 0) ^ 2) := by
  rw [restrictedKinetic_of_diag _ (ex5CoordMass k M) (ex5Alpha k)
    (metricG_ex5System k M hM) (linearB_ex5System k M hM) (scalarC_ex5System k M hM) p]
  have hr : (∑ r : Fin (k + 2), ex5CoordMass k M (Fin.castAdd k r) * (p.1.2 r) ^ 2) =
      (∑ a : Fin (k + 1), M a * (p.1.2 (Fin.castSucc a)) ^ 2) +
        M 0 * (p.1.2 (Fin.last (k + 1))) ^ 2 := by
    rw [Fin.sum_univ_castSucc]; simp [ex5CoordMass_def]
  have hν : (∑ ν : Fin k, ex5CoordMass k M (Fin.natAdd (k + 2) ν) * (ex5Alpha k ν p) ^ 2) =
      ∑ ν : Fin k, M ν.succ * (p.1.2 (Fin.castSucc ν.succ)) ^ 2 *
        (p.1.2 (Fin.last (k + 1)) / p.1.2 0) ^ 2 :=
    Finset.sum_congr rfl fun ν _ ↦ by simp [ex5CoordMass_def, ex5Alpha_apply]; ring
  rw [hr, hν, Fin.sum_univ_succ (f := fun a : Fin (k + 1) ↦ M a * (p.1.2 (Fin.castSucc a)) ^ 2),
    Fin.sum_univ_succ (f := fun a : Fin (k + 1) ↦
      M a * (p.1.2 (Fin.castSucc a)) ^ 2 * (1 + (p.1.2 (Fin.last (k + 1)) / p.1.2 0) ^ 2))]
  have h0 : Fin.castSucc (0 : Fin (k + 1)) = (0 : Fin (k + 2)) := rfl
  have h0term : M 0 * (p.1.2 (Fin.castSucc 0)) ^ 2 + M 0 * (p.1.2 (Fin.last (k + 1))) ^ 2 =
      M 0 * (p.1.2 (Fin.castSucc 0)) ^ 2 * (1 + (p.1.2 (Fin.last (k + 1)) / p.1.2 0) ^ 2) := by
    rw [h0]; field_simp
  have htail : (∑ ν : Fin k, M ν.succ * (p.1.2 (Fin.castSucc ν.succ)) ^ 2) +
      ∑ ν : Fin k, M ν.succ * (p.1.2 (Fin.castSucc ν.succ)) ^ 2 *
        (p.1.2 (Fin.last (k + 1)) / p.1.2 0) ^ 2 =
      ∑ ν : Fin k, M ν.succ * (p.1.2 (Fin.castSucc ν.succ)) ^ 2 *
        (1 + (p.1.2 (Fin.last (k + 1)) / p.1.2 0) ^ 2) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Euler contraction identity `ᾱ_ν = α_ν` for `ex5Alpha` when `q̇₀ ≠ 0`. -/
theorem ex5_barAlpha (k : ℕ) (ν : Fin k) {p : PhaseTime ((k + 2) + k) (k + 2)}
    (hv₀ : p.1.2 0 ≠ 0) : barAlpha (ex5Alpha k) ν p = ex5Alpha k ν p := by
  rw [barAlpha_def]
  have hdv (s : Fin (k + 2)) :
      DifferentiableAt ℝ (fun x : PhaseTime ((k + 2) + k) (k + 2) ↦ x.1.2 s) p := by fun_prop
  have hcd : ContDiffAt ℝ ⊤
      (fun x : PhaseTime ((k + 2) + k) (k + 2) ↦ x.1.2 (Fin.castSucc ν.succ) / x.1.2 0) p :=
    ContDiffAt.div (by fun_prop) (by fun_prop) hv₀
  have hd := hcd.differentiableAt (by simp)
  have hpart (r : Fin (k + 2)) : phasePartialV (ex5Alpha k ν) r p =
      (((if r = Fin.castSucc ν.succ then 1 else 0) * p.1.2 0 -
          p.1.2 (Fin.castSucc ν.succ) * (if r = 0 then 1 else 0)) / (p.1.2 0) ^ 2) *
          p.1.2 (Fin.last (k + 1)) +
        (p.1.2 (Fin.castSucc ν.succ) / p.1.2 0) * (if r = Fin.last (k + 1) then 1 else 0) := by
    rw [show ex5Alpha k ν = fun x ↦ (x.1.2 (Fin.castSucc ν.succ) / x.1.2 0) *
        x.1.2 (Fin.last (k + 1)) from funext (ex5Alpha_apply k ν),
      phasePartialV_mul r hd (hdv _), phasePartialV_div r (hdv _) (hdv 0) hv₀]
    simp
  have hmul (r : Fin (k + 2)) : p.1.2 r * phasePartialV (ex5Alpha k ν) r p =
      (if r = Fin.castSucc ν.succ then p.1.2 r else 0) *
          (p.1.2 0 * p.1.2 (Fin.last (k + 1)) / (p.1.2 0) ^ 2) -
        (if r = 0 then p.1.2 r else 0) *
          (p.1.2 (Fin.castSucc ν.succ) * p.1.2 (Fin.last (k + 1)) / (p.1.2 0) ^ 2) +
        (if r = Fin.last (k + 1) then p.1.2 r else 0) *
          (p.1.2 (Fin.castSucc ν.succ) / p.1.2 0) := by rw [hpart r]; split_ifs <;> ring
  simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ex5Alpha_apply]; field_simp; ring

/-- Energy-balance kinematic coefficient `B̄_ν` vanishes for `ex5Alpha` when `q̇₀ ≠ 0`. -/
theorem ex5_barB (k : ℕ) (ν : Fin k) {p : PhaseTime ((k + 2) + k) (k + 2)}
    (hv₀ : p.1.2 0 ≠ 0) (accel : Fin (k + 2) → ℝ) : barB (ex5Alpha k) ν p accel = 0 := by
  have hopen : IsOpen {x : PhaseTime ((k + 2) + k) (k + 2) | x.1.2 0 ≠ 0} :=
    isOpen_ne.preimage
      (by fun_prop : Continuous fun x : PhaseTime ((k + 2) + k) (k + 2) ↦ x.1.2 0)
  have hnhds : barAlpha (ex5Alpha k) ν =ᶠ[𝓝 p] ex5Alpha k ν :=
    Filter.eventually_of_mem (hopen.mem_nhds hv₀) fun _ hx ↦ ex5_barAlpha k ν hx
  have ht0 : phasePartialT (ex5Alpha k ν) p = 0 :=
    phasePartialT_indep_time (n := (k + 2) + k) (m := k + 2) (fun uv ↦
      (uv.2 (Fin.castSucc ν.succ) / uv.2 0) * uv.2 (Fin.last (k + 1))) p
  exact barB_eq_zero_of_eventuallyEq ν hnhds (fun μ ↦ ex5_barAlpha k μ hv₀) ht0 accel

/-- Explicit mechanical energy `T* - U₀(q)` for `N = k + 1` planar particles with parallel
velocities. -/
noncomputable def ex5Energy (k : ℕ) (M : Fin (k + 1) → ℝ)
    (U₀ : (Fin ((k + 2) + k) → ℝ) → ℝ) (p : PhaseTime ((k + 2) + k) (k + 2)) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : Fin (k + 1),
      M a * (p.1.2 (Fin.castSucc a)) ^ 2 * (1 + (p.1.2 (Fin.last (k + 1)) / p.1.2 0) ^ 2)) -
    U₀ p.1.1

/-- Definitional formula for `ex5Energy`. -/
theorem ex5Energy_def (k : ℕ) (M : Fin (k + 1) → ℝ) (U₀ : (Fin ((k + 2) + k) → ℝ) → ℝ)
    (p : PhaseTime ((k + 2) + k) (k + 2)) :
    ex5Energy k M U₀ p = (1 / 2 : ℝ) * (∑ a : Fin (k + 1),
      M a * (p.1.2 (Fin.castSucc a)) ^ 2 * (1 + (p.1.2 (Fin.last (k + 1)) / p.1.2 0) ^ 2)) -
        U₀ p.1.1 := by rfl

/-- Explicit `systemEnergy` formula for `ex5System` with stationary potential `U(q, t) = U₀ q`. -/
theorem ex5_systemEnergy (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a)
    {U₀ : (Fin ((k + 2) + k) → ℝ) → ℝ} {p : PhaseTime ((k + 2) + k) (k + 2)}
    (hv₀ : p.1.2 0 ≠ 0) (hU₀ : DifferentiableAt ℝ U₀ p.1.1) :
    systemEnergy (constrainedLagrangian (kineticEnergy (ex5System k M hM))
        (ex5Alpha k) (fun pc ↦ U₀ pc.1)) p = ex5Energy k M U₀ p := by
  rw [systemEnergy_eq_restrictedKinetic_sub _ (ex5Alpha k) U₀ p
      ((contDiff_ex5System k M hM).contDiffAt.of_le le_top)
      (linearB_ex5System k M hM) (scalarC_ex5System k M hM)
      (fun ν ↦ (contDiffAt_ex5Alpha k ν hv₀).differentiableAt (by simp))
      (fun ν ↦ ex5_barAlpha k ν hv₀) hU₀,
    ex5_restrictedKinetic k M hM hv₀, ex5Energy_def]

/-- Conservation of `ex5Energy` along `C^2` trajectories of `ex5System` satisfying the Voronec
equations with stationary potential `U₀` and `q̇₀ ≠ 0`. -/
theorem ex5_energy_conserved (k : ℕ) (M : Fin (k + 1) → ℝ) (hM : ∀ a : Fin (k + 1), 0 < M a)
    {U₀ : (Fin ((k + 2) + k) → ℝ) → ℝ} {q : ℝ → Fin ((k + 2) + k) → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (hcon : SatisfiesConstraints (ex5Alpha k) q I)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 2 q t) (hU₀ : ∀ t ∈ I, ContDiffAt ℝ 1 U₀ (q t))
    (hv₀ : ∀ t ∈ I, indepVel q t 0 ≠ 0)
    (hvor : ∀ t ∈ I, ∀ i : Fin (k + 2),
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy (ex5System k M hM))
          (ex5Alpha k)) i (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic (kineticEnergy (ex5System k M hM)) (ex5Alpha k))
          (Fin.castAdd k i) (phasePoint q t) -
        (∑ ν : Fin k, phasePartialQ (restrictedKinetic (kineticEnergy (ex5System k M hM))
          (ex5Alpha k)) (Fin.natAdd (k + 2) ν) (phasePoint q t) *
          phasePartialV (ex5Alpha k ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB (ex5Alpha k) i ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy (ex5System k M hM)) (ex5Alpha k) ν (phasePoint q t)) =
      partialQ (fun pc : ConfigTime ((k + 2) + k) ↦ U₀ pc.1) (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (ex5Alpha k ν) i (phasePoint q t) *
          partialQ (fun pc : ConfigTime ((k + 2) + k) ↦ U₀ pc.1) (Fin.natAdd (k + 2) ν) (q t, t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ex5Energy k M U₀ (phasePoint q t₁) = ex5Energy k M U₀ (phasePoint q t₂) := by
  have hv₀' (t) (ht : t ∈ I) : (phasePoint q t).1.2 0 ≠ 0 := by
    simpa only [phasePoint_fst_snd] using hv₀ t ht
  exact energy_conserved_stationary_diag _ (ex5CoordMass k M) (ex5Alpha k) U₀
    (ex5Energy k M U₀) hI hconn hcon hq hU₀ (metricG_ex5System k M hM)
    (linearB_ex5System k M hM) (scalarC_ex5System k M hM)
    (fun t ht ν ↦ (contDiffAt_ex5Alpha k ν (hv₀' t ht)).of_le le_top)
    (fun _ _ ν ↦ phasePartialT_indep_time (n := (k + 2) + k) (m := k + 2)
      (fun uv ↦ (uv.2 (Fin.castSucc ν.succ) / uv.2 0) * uv.2 (Fin.last (k + 1))) _)
    (fun t ht ν ↦ ex5_barAlpha k ν (hv₀' t ht))
    (fun t ht ν ↦ ex5_barB k ν (hv₀' t ht) _)
    (fun t ht hU' ↦ ex5_systemEnergy k M hM (hv₀' t ht) hU') hvor ht₁ ht₂

end

end Papers.arxiv_2107_04595
