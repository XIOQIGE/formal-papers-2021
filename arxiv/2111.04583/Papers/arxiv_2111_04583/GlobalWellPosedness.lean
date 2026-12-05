module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.GlobalContinuation

/-!
# Global Well-Posedness, Global Magnetic Confinement, and Non-Vacuity

This module establishes the two main theorems of Jang, Strain, and Wong (`arXiv:2111.04583`) under
standard Lean axioms, together with a concrete non-vacuous smooth plasma witness:

- `Papers.arxiv_2111_04583.global_well_posedness`:
  existence and uniqueness of global non-negative classical $C^1$ solutions on
  $[0, \infty) \times [r_1, r_2] \times \mathbb{R}^2$ (Theorem 1.12).
- `Papers.arxiv_2111_04583.global_magnetic_confinement`:
  global confinement inside the time-dependent sublevel region $U_{\delta_0}(t)$ and strict
  $\delta$-clearance from $\partial\Omega$ for all $t \ge 0$
  (Theorem 1.13, Remark 1.14).
- `Papers.arxiv_2111_04583.global_magnetic_confinement_of_nontrivial`:
  nonemptiness of $\mathrm{supp}_x(f)(t)$ and strict set-distance inequality
  $\mathrm{dist}(\mathrm{supp}_x(f)(t), \partial\Omega) > \delta$ whenever $f^0 \not\equiv 0$.
- `Papers.arxiv_2111_04583.exists_nonvacuous_global_vlasov_maxwell_solution`:
  concrete non-vacuous global $C^1$ plasma solution on an annulus with positive initial particle
  density, positive initial angular current, nonzero radial boundary electric field, and
  all-time magnetic confinement.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- Theorem 1.12 (`\label{maintheorem1}`), Section 6 (`\label{sec:global}`):
  `global_well_posedness`.
- Theorem 1.13 (`\label{maintheorem2}`), Remark 1.14 (`\label{rem:ConfinementDistance}`):
  `global_magnetic_confinement`, `global_magnetic_confinement_of_nontrivial`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ContDiff

/-- **Theorem 1.12 (`\label{maintheorem1}`) — Global well-posedness of the Cauchy problem**:
under a finite-in-time truncated external magnetic potential `IsExternalPotential`, compactly
supported non-negative $C^1$ initial particle data `f₀`, $C^1$ initial fields `(Eθ₀, B₀)`, $C^1$
boundary electric data `Eb` at $r_1, r_2$, and `HasCornerCompatibility`, there exists a global
non-negative classical $C^1$ solution `(f, Er, Eθ, B)` to the axisymmetric relativistic
Vlasov–Maxwell system on $[0, \infty) \times [r_1, r_2] \times \mathbb{R}^2$, and any two global
solutions agree identically on $[0, \infty) \times [r_1, r_2] \times \mathbb{R}^2$. -/
theorem global_well_posedness {r₁ r₂ δ δ₀ M₀ lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2) (hM₀ : 0 ≤ M₀)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hf₀_c1 : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) (Ioo r₁ r₂ ×ˢ univ))
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p)
    (hEθ₀_c1 : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀_c1 : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Ici 0))
    (hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Ici 0))
    (hcompat : HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb) :
    ∃ f Er Eθ B,
      IsGlobalVlasovMaxwellSolution r₁ r₂ lam f₀ Eθ₀ B₀ Eb
        (externalMagField r₁ r₂ ψext) f Er Eθ B ∧
      ∀ f' Er' Eθ' B',
        IsGlobalVlasovMaxwellSolution r₁ r₂ lam f₀ Eθ₀ B₀ Eb
          (externalMagField r₁ r₂ ψext) f' Er' Eθ' B' →
        ∀ t ≥ 0, ∀ r ∈ Icc r₁ r₂,
          (∀ p : Vec2, f' t r p = f t r p) ∧
          Er' t r = Er t r ∧ Eθ' t r = Eθ t r ∧ B' t r = B t r := by
  have hr : r₁ < r₂ := by linarith
  obtain ⟨f, Er, Eθ, B, hsol⟩ := exists_global_vlasov_maxwell_solution hr₁ hδ hδ₀ hδ₀_lt hM₀
    hψext hf₀_c1 hsupp₀ hf₀_nn hEθ₀_c1 hB₀_c1 hEb₁_c1 hEb₂_c1 hcompat
  refine ⟨f, Er, Eθ, B, hsol, fun f' Er' Eθ' B' hsol' t ht r hr_m ↦ ?_⟩
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp only [T]; linarith
  have hBext : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ externalMagField r₁ r₂ ψext q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_externalMagField hr₁ hr hT hψext.2.1
  exact ibvp_unique_on hr₁ hr hT hsupp₀ hBext (hsol'.2 T hT) (hsol.2 T hT)
    t ⟨ht, by dsimp only [T]; linarith⟩ r hr_m

/-- **Theorem 1.13 (`\label{maintheorem2}`) and Remark 1.14 (`\label{rem:ConfinementDistance}`) —
Global magnetic confinement**: for any global classical solution `(f, Er, Eθ, B)` with compact
initial support `HasInitialSupport r₁ r₂ δ₀ M₀ f₀` and truncated external magnetic potential
`IsExternalPotential`, and for every $t \ge 0$, the spatial support $\mathrm{supp}_x(f)(t)$ lies
inside $U_{\delta_0}(t)$ (`confinementRegion`), every point $x \in \mathrm{supp}_x(f)(t)$ satisfies
$\mathrm{dist}(x, \partial\Omega) > \delta$, and whenever $\mathrm{supp}_x(f)(t)$ is nonempty,
$\mathrm{dist}(\mathrm{supp}_x(f)(t), \partial\Omega) > \delta$. -/
theorem global_magnetic_confinement {r₁ r₂ δ δ₀ M₀ lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2) (hM₀ : 0 ≤ M₀)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hsol : IsGlobalVlasovMaxwellSolution r₁ r₂ lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B)
    {t : ℝ} (ht : 0 ≤ t) :
    spatialSupport r₁ r₂ f t ⊆
        confinementRegion r₁ r₂ δ δ₀ M₀ ψbase (fieldGrowthRate r₁ r₂ Eb t)
          (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) t ∧
      (∀ x ∈ spatialSupport r₁ r₂ f t,
        δ < Metric.infDist x (frontier (annulus r₁ r₂))) ∧
      ((spatialSupport r₁ r₂ f t).Nonempty →
        δ < setDist (spatialSupport r₁ r₂ f t) (frontier (annulus r₁ r₂))) := by
  have hr : r₁ < r₂ := by linarith
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp only [T]; linarith
  have htT : t ∈ Icc 0 T := ⟨ht, by dsimp only [T]; linarith⟩
  have hibvp := hsol.2 T hT
  have hEθ_c : ContinuousOn (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hibvp.2.1.2.1.continuousOn
  have hEb_cont : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 T) ∧
      ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 T) := by
    refine ⟨?_, ?_⟩
    · exact (hEθ_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hτ, left_mem_Icc.mpr hr.le⟩).congr
        fun τ hτ ↦ (hibvp.2.2.2.2.2.2.1 τ hτ).1.symm
    · exact (hEθ_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hτ, right_mem_Icc.mpr hr.le⟩).congr
        fun τ hτ ↦ (hibvp.2.2.2.2.2.2.1 τ hτ).2.symm
  have hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p := fun r hr_m p ↦ by
    rw [← hibvp.2.2.1 r hr_m p]
    exact hsol.1 0 le_rfl r hr_m p
  obtain ⟨η_T, _, _, hη_pos, _, _, _, _, _, hEB, _, hconf_pt⟩ :=
    ibvp_hbdry_and_field_bounds hr₁ hδ hδ₀ hδ₀_lt hT hT le_rfl hM₀ hEb_cont hψext hsupp₀
      hf₀_nn hibvp
  have hsub := (confined_support_of_ibvp hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp hsupp₀ htT).1
  have hdist_le : ∀ x ∈ spatialSupport r₁ r₂ f t,
      δ + η_T ≤ Metric.infDist x (frontier (annulus r₁ r₂)) := fun x hx ↦ by
    rw [mem_spatialSupport_iff] at hx
    obtain ⟨hx_ann, p, hp_ne⟩ := hx
    have hx_Icc : ‖x‖ ∈ Icc r₁ r₂ := ⟨hx_ann.1.le, hx_ann.2.le⟩
    have hcol := (hconf_pt t htT ‖x‖ hx_Icc p hp_ne).1
    rw [infDist_frontier_annulus hr₁ hr hx_ann, le_min_iff]
    exact ⟨by linarith [hcol.1], by linarith [hcol.2]⟩
  refine ⟨hsub, fun x hx ↦ lt_of_lt_of_le (by linarith) (hdist_le x hx), fun hne ↦ ?_⟩
  rw [setDist_apply]
  have hcs := le_csInf (hne.image (fun x ↦ Metric.infDist x (frontier (annulus r₁ r₂))))
    (by rintro _ ⟨x, hx, rfl⟩; exact hdist_le x hx)
  linarith

/-- Corollary of Theorem 1.13 (`\label{maintheorem2}`) for nontrivial initial particle
distributions ($f^0 \not\equiv 0$): for every $t \ge 0$, the spatial support
$\mathrm{supp}_x(f)(t)$ is nonempty (via propagation along a confined forward characteristic) and
satisfies the strict set-distance bound
$\mathrm{dist}(\mathrm{supp}_x(f)(t), \partial\Omega) > \delta$. -/
theorem global_magnetic_confinement_of_nontrivial {r₁ r₂ δ δ₀ M₀ lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2) (hM₀ : 0 ≤ M₀)
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hinit : ∃ r₀ : ℝ, ∃ p₀ : Vec2, f₀ r₀ p₀ ≠ 0)
    (hsol : IsGlobalVlasovMaxwellSolution r₁ r₂ lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (spatialSupport r₁ r₂ f t).Nonempty ∧
      δ < setDist (spatialSupport r₁ r₂ f t) (frontier (annulus r₁ r₂)) := by
  have hr : r₁ < r₂ := by linarith
  obtain ⟨r₀, p₀, hf₀_ne⟩ := hinit
  obtain ⟨hr₀_supp, hp₀_bd⟩ := hsupp₀ r₀ p₀ hf₀_ne
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp only [T]; linarith
  have htT : t ∈ Icc 0 T := ⟨ht, by dsimp only [T]; linarith⟩
  have hibvp := hsol.2 T hT
  have hEθ_c : ContinuousOn (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hibvp.2.1.2.1.continuousOn
  have hEb_cont : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 T) ∧
      ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 T) := by
    refine ⟨?_, ?_⟩
    · exact (hEθ_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hτ, left_mem_Icc.mpr hr.le⟩).congr
        fun τ hτ ↦ (hibvp.2.2.2.2.2.2.1 τ hτ).1.symm
    · exact (hEθ_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨hτ, right_mem_Icc.mpr hr.le⟩).congr
        fun τ hτ ↦ (hibvp.2.2.2.2.2.2.1 τ hτ).2.symm
  have hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p := fun r hr_m p ↦ by
    rw [← hibvp.2.2.1 r hr_m p]
    exact hsol.1 0 le_rfl r hr_m p
  obtain ⟨_, _, _, _, _, _, _, _, _, hEB, _, _⟩ :=
    ibvp_hbdry_and_field_bounds hr₁ hδ hδ₀ hδ₀_lt hT hT le_rfl hM₀ hEb_cont hψext hsupp₀
      hf₀_nn hibvp
  obtain ⟨R, P, hchar, hR0, hP0, hR_range, _⟩ :=
    exists_unique_confined_characteristic hr₁ hδ hδ₀ hδ₀_lt hT hM₀ hibvp.2.1 hψext hEB
      hr₀_supp hp₀_bd
  have hconst := vlasov_const_along_characteristic hr hT.le Subset.rfl hibvp.1 hchar t htT
  have hr₀_Icc : r₀ ∈ Icc r₁ r₂ := ⟨by linarith [hr₀_supp.1], by linarith [hr₀_supp.2]⟩
  have hf_t_ne : f t (R t) (P t) ≠ 0 := by
    rw [hconst, hR0, hP0, hibvp.2.2.1 r₀ hr₀_Icc p₀]
    exact hf₀_ne
  have hRt_oo : R t ∈ Ioo (r₁ + δ) (r₂ - δ) := (hR_range t htT).1
  have hRt_pos : 0 < R t := by linarith [hRt_oo.1]
  let x : Vec2 := R t • radialUnit 0
  have hx_norm : ‖x‖ = R t := by
    rw [norm_smul, norm_radialUnit, mul_one, Real.norm_of_nonneg hRt_pos.le]
  have hx_sp : x ∈ spatialSupport r₁ r₂ f t := by
    rw [mem_spatialSupport_iff, mem_annulus_iff, hx_norm]
    exact ⟨⟨by linarith [hRt_oo.1], by linarith [hRt_oo.2]⟩, P t, hf_t_ne⟩
  have hne : (spatialSupport r₁ r₂ f t).Nonempty := ⟨x, hx_sp⟩
  exact ⟨hne, (global_magnetic_confinement hr₁ hδ hδ₀ hδ₀_lt hM₀ hψext hsupp₀ hsol ht).2.2 hne⟩

/-- Concrete non-vacuous global $C^1$ confined plasma witness inhabiting all hypotheses of
Theorems 1.12 and 1.13 with strictly positive $M_0 > 0$, nonzero initial boundary radial field
$\lambda = 1$, positive particle density $f(0, 5/2, (0, 1)) = 1$, positive initial angular current
$j_\theta(0, 5/2) > 0$, nonempty spatial support, and all-time $\delta$-confinement
$\mathrm{dist}(\mathrm{supp}_x(f)(t), \partial\Omega) > \delta$ for all $t \ge 0$. -/
theorem exists_nonvacuous_global_vlasov_maxwell_solution :
    ∃ (r₁ r₂ δ δ₀ M₀ lam : ℝ) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ)
      (Eb ψext : ℝ → ℝ → ℝ) (ψbase : ℝ → ℝ)
      (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ),
      0 < r₁ ∧ 0 < δ ∧ δ < δ₀ ∧ δ₀ < (r₂ - r₁) / 2 ∧ 0 < M₀ ∧
      IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext ∧
      HasInitialSupport r₁ r₂ δ₀ M₀ f₀ ∧
      HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb ∧
      IsGlobalVlasovMaxwellSolution r₁ r₂ lam f₀ Eθ₀ B₀ Eb
        (externalMagField r₁ r₂ ψext) f Er Eθ B ∧
      f 0 (5 / 2) (vec2 0 1) = 1 ∧
      0 < angularCurrent f 0 (5 / 2) ∧
      (∀ t ≥ 0,
        spatialSupport r₁ r₂ f t ⊆
          confinementRegion r₁ r₂ δ δ₀ M₀ ψbase (fieldGrowthRate r₁ r₂ Eb t)
            (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) t ∧
        (spatialSupport r₁ r₂ f t).Nonempty ∧
        δ < setDist (spatialSupport r₁ r₂ f t) (frontier (annulus r₁ r₂))) := by
  obtain ⟨r₁, r₂, δ, δ₀, M₀, f₀, Eθ₀, B₀, Eb, ψbase,
    hr₁, hδ, hδ₀, hδ₀_lt, hM₀, hf₀_c2, hf₀_nn_all, hf₀_one,
    hEθ₀_c2, hB₀_c2, hEb_c2, hψbase, hsupp₀, hcompat, hjθ_pos⟩ :=
    exists_nonvacuous_plasma_setup
  have hr : r₁ < r₂ := by linarith
  have hEb_cont : ContinuousOn (fun t ↦ Eb t r₁) (Ici 0) ∧
      ContinuousOn (fun t ↦ Eb t r₂) (Ici 0) :=
    ⟨(hEb_c2.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn,
      (hEb_c2.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn⟩
  obtain ⟨ψext, hψext⟩ := exists_smooth_externalPotential (lam := 1) hr₁ hδ hδ₀ hδ₀_lt
    hM₀ f₀ Eθ₀ B₀ Eb hEb_cont hψbase
  have hf₀_c1 : ContDiffOn ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) (Ioo r₁ r₂ ×ˢ univ) :=
    (hf₀_c2.of_le one_le_two).contDiffOn
  have hEθ₀_c1 : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂) := (hEθ₀_c2.of_le one_le_two).contDiffOn
  have hB₀_c1 : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂) := (hB₀_c2.of_le one_le_two).contDiffOn
  have hEb₁_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₁) (Ici 0) :=
    ((hEb_c2.comp (contDiff_id.prodMk contDiff_const)).of_le one_le_two).contDiffOn
  have hEb₂_c1 : ContDiffOn ℝ 1 (fun τ ↦ Eb τ r₂) (Ici 0) :=
    ((hEb_c2.comp (contDiff_id.prodMk contDiff_const)).of_le one_le_two).contDiffOn
  obtain ⟨f, Er, Eθ, B, hsol, _⟩ := global_well_posedness hr₁ hδ hδ₀ hδ₀_lt hM₀ hψext
    hf₀_c1 hsupp₀ (fun r _ p ↦ hf₀_nn_all r p) hEθ₀_c1 hB₀_c1 hEb₁_c1 hEb₂_c1 hcompat
  have hf₀_ne : f₀ (5 / 2) (vec2 0 1) ≠ 0 := by rw [hf₀_one]; exact one_ne_zero
  obtain ⟨hr52_supp, hp01_bd⟩ := hsupp₀ (5 / 2) (vec2 0 1) hf₀_ne
  have hM₀_pos : 0 < M₀ := by
    have hnorm : ‖vec2 0 1‖ = 1 := by rw [norm_vec2]; norm_num
    linarith
  have hr52_Icc : (5 / 2 : ℝ) ∈ Icc r₁ r₂ :=
    ⟨by linarith [hr52_supp.1], by linarith [hr52_supp.2]⟩
  have hibvp1 := hsol.2 1 one_pos
  have hf_one : f 0 (5 / 2) (vec2 0 1) = 1 := by
    rw [hibvp1.2.2.1 (5 / 2) hr52_Icc (vec2 0 1), hf₀_one]
  have hjθ_eq : angularCurrent f 0 (5 / 2) = angularCurrent (fun _ ↦ f₀) 0 (5 / 2) := by
    rw [angularCurrent_apply, angularCurrent_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only
      rw [hibvp1.2.2.1 (5 / 2) hr52_Icc p])
  refine ⟨r₁, r₂, δ, δ₀, M₀, 1, f₀, Eθ₀, B₀, Eb, ψext, ψbase, f, Er, Eθ, B,
    hr₁, hδ, hδ₀, hδ₀_lt, hM₀_pos, hψext, hsupp₀, hcompat, hsol, hf_one, hjθ_eq ▸ hjθ_pos,
    fun t ht ↦ ?_⟩
  have hconf := global_magnetic_confinement hr₁ hδ hδ₀ hδ₀_lt hM₀ hψext hsupp₀ hsol ht
  have hnt := global_magnetic_confinement_of_nontrivial hr₁ hδ hδ₀ hδ₀_lt hM₀ hψext hsupp₀
    ⟨5 / 2, vec2 0 1, hf₀_ne⟩ hsol ht
  exact ⟨hconf.1, hnt.1, hnt.2⟩

end Papers.arxiv_2111_04583
