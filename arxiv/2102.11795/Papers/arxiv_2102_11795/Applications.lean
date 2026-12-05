module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.ElementaryPotentials
public import Papers.arxiv_2102_11795.GreensRegularity
public import Papers.arxiv_2102_11795.HarmonicOscillatorPotential
public import Papers.arxiv_2102_11795.PoschlTellerPotential
public import Papers.arxiv_2102_11795.SupershiftEvolution

/-!
# Unified Applications to Four Benchmark Schrödinger Potentials (Section 5, Theorem 5.1)

This module formalizes Section 5 (`EXAMP`, `main.tex:901-948`) of Aharonov, Behrndt, Colombo, and
Schlosser (`arXiv:2102.11795`), unifying the four potentials:

* `(I)` Free particle $V(t, x) = 0$ (`ApplicationPotential.freeParticle`);
* `(II)` Time-dependent uniform electric field $V(t, x) = \lambda(t) x$
  (`ApplicationPotential.electricField`);
* `(III)` Time-dependent harmonic oscillator $V(t, x) = \lambda(t) x^2$
  (`ApplicationPotential.harmonicOscillator`);
* `(IV)` Reflectionless Pöschl–Teller potential $V(t, x) = -l(l+1)/\cosh^2(x)$
  (`ApplicationPotential.poschlTeller`).

## Main declarations

* `Papers.«arxiv-2102.11795».ApplicationPotential`: Inductive specification of the four benchmark
  potentials `(I)`–`(IV)` together with their potentials, positive time horizons, Green's
  functions, and verified `GreensFunctionAssumptions`.
* `Papers.«arxiv-2102.11795».ApplicationPotential.isSchrodingerSolution`,
  `Papers.«arxiv-2102.11795».ApplicationPotential.tendsto_uniformlyOn_compact`, and
  `Papers.«arxiv-2102.11795».ApplicationPotential.differentiableOn_param`: Specializations of
  Theorem 3.4, Theorem 3.6, and Theorem 4.7 (`main.tex:905`).
* `Papers.«arxiv-2102.11795».schrodinger_application_supershift` and
  `Papers.«arxiv-2102.11795».schrodinger_application_supershift_of_sSup`: Theorem 5.1 (`aayy`,
  `main.tex:910-942`), proving Schrödinger Cauchy problem solutions, finite linear splitting,
  compact uniform convergence on $[0, T) \times \mathbb{R}$, and supershift persistence on both
  $\Omega$ and $[0, T) \times \mathbb{R}$.
* `Papers.«arxiv-2102.11795».freeParticle_superexp_not_schrodingerSolution`: Machine-checked
  counterexample for Source discrepancy 3 (`main.tex:925-937`), showing that without the standing
  exponential growth bound $|\varphi_\kappa(z)| \le A(\kappa) e^{B(\kappa)|z|}$, super-exponential
  entire data $\varphi_\kappa(z) = e^{z^3} + \kappa$ violate Gaussian-regularized Fresnel
  integrability and fail to solve the free-particle Schrödinger Cauchy problem.

## Source correspondence

* `main.tex:905` (Theorems 3.4, 3.6, 4.7 for `(I)`–`(IV)`):
  `ApplicationPotential.isSchrodingerSolution`,
  `ApplicationPotential.tendsto_uniformlyOn_compact`,
  `ApplicationPotential.differentiableOn_param`.
* Theorem 5.1 (`main.tex:910-938`) and supershift persistence (`main.tex:940-942`):
  `schrodinger_application_supershift` and `schrodinger_application_supershift_of_sSup`.
  See `README.md` (`## Formalization Notes`, §3) and `freeParticle_superexp_not_schrodingerSolution`
  for the necessity of the exponential growth bound $|\varphi_\kappa(z)| \le A(\kappa)
  e^{B(\kappa)|z|}$
  in Theorem 5.1 (`main.tex:925-937`).
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Domain and Sector-Angle Restriction for `GreensFunctionAssumptions` -/

private lemma doubleSector_mono_angle {β α : ℝ} (hβα : β ≤ α) :
    doubleSector β ⊆ doubleSector α := by
  intro z hz
  rw [mem_doubleSector_iff] at hz ⊢
  rcases hz with hz | hz
  · left
    rw [mem_sectorPlus_iff] at hz ⊢
    exact ⟨hz.1, hz.2.trans hβα⟩
  · right
    rw [mem_sectorPlus_iff] at hz ⊢
    exact ⟨hz.1, hz.2.trans hβα⟩

/-- Restricting `GreensFunctionAssumptions` to a smaller opening angle `α' ∈ (0, hG.α]` and an open
subdomain `Ω' ⊆ hG.Ω` containing `doubleSector α'`. -/
noncomputable def GreensFunctionAssumptions.restrictDomainAndAngle
    {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G)
    {α' : ℝ} (hα'₀ : 0 < α') (hα'_le : α' ≤ hG.α)
    {Ω' : Set ℂ} (hΩ' : IsOpen Ω') (hS' : doubleSector α' ⊆ Ω') (hΩ'_sub : Ω' ⊆ hG.Ω) :
    GreensFunctionAssumptions T V G where
  hT := hG.hT
  α := α'
  hα₀ := hα'₀
  hαπ := hα'_le.trans_lt hG.hαπ
  Ω := Ω'
  hΩ := hΩ'
  hS := hS'
  hholo := fun t ht x => (hG.hholo t ht x).mono hΩ'_sub
  hpde := fun z hz => hG.hpde z (doubleSector_mono_angle hα'_le hz)
  a := hG.a
  ha_ac := hG.ha_ac
  ha_pos := hG.ha_pos
  ha_lim := hG.ha_lim
  Gtilde := hG.Gtilde
  hdecomp := fun t ht x z hz => hG.hdecomp t ht x z (hΩ'_sub hz)
  A₀ := hG.A₀
  B₀ := hG.B₀
  hA₀_nn := hG.hA₀_nn
  hB₀_nn := hG.hB₀_nn
  hbound₀ := fun t ht x z hz => hG.hbound₀ t ht x z (hΩ'_sub hz)
  A₀_ext := hG.A₀_ext
  B₀_ext := hG.B₀_ext
  hA₀_cont := hG.hA₀_cont
  hB₀_cont := hG.hB₀_cont
  hA₀_eq := hG.hA₀_eq
  hB₀_eq := hG.hB₀_eq
  hinit := fun x z hz => hG.hinit x z (hΩ'_sub hz)
  A₁ := hG.A₁
  B₁ := hG.B₁
  hA₁_nn := hG.hA₁_nn
  hA₁_loc := hG.hA₁_loc
  hA₁_slice_t := hG.hA₁_slice_t
  hA₁_slice_x := hG.hA₁_slice_x
  hB₁_nn := hG.hB₁_nn
  hB₁_cont := hG.hB₁_cont
  hbound_dx := fun t ht x z hz => hG.hbound_dx t ht x z (doubleSector_mono_angle hα'_le hz)
  hbound_dxx := fun t ht x z hz => hG.hbound_dxx t ht x z (doubleSector_mono_angle hα'_le hz)
  hbound_dt := fun t ht x z hz => hG.hbound_dt t ht x z (doubleSector_mono_angle hα'_le hz)

/-! ### Unified Specification of Potentials (I)–(IV) (`main.tex:919-924`) -/

/-- The four benchmark Schrödinger potential classes `(I)`–`(IV)` studied in Section 5
(`Theorem 5.1` / `aayy`, `main.tex:919-924`). -/
inductive ApplicationPotential : Type where
  /-- `(I)` Free particle $V(t, x) = 0$. -/
  | freeParticle : ApplicationPotential
  /-- `(II)` Time-dependent uniform electric field $V(t, x) = \lambda(t) x$ with
  $\lambda : [0, \infty) \to \mathbb{R}$ continuous. -/
  | electricField (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Ici 0)) : ApplicationPotential
  /-- `(III)` Time-dependent harmonic oscillator $V(t, x) = \lambda(t) x^2$ with
  $\lambda : [0, \infty) \to \mathbb{R}$ continuous. -/
  | harmonicOscillator (lam : ℝ → ℝ) (hlam : ContinuousOn lam (Ici 0)) : ApplicationPotential
  /-- `(IV)` Reflectionless Pöschl–Teller potential $V(t, x) = -l(l+1)/\cosh^2(x)$ ($l \in
  \mathbb{N}$). -/
  | poschlTeller (l : ℕ) : ApplicationPotential

/-- Potential function $V : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ associated to an
`ApplicationPotential` (`main.tex:919-924`). -/
@[expose] noncomputable def ApplicationPotential.potential : ApplicationPotential → ℝ → ℝ → ℂ
  | .freeParticle => fun _ _ => 0
  | .electricField lam _ => fun t x => (lam t : ℂ) * (x : ℂ)
  | .harmonicOscillator lam _ => fun t x => (lam t : ℂ) * (x : ℂ) ^ 2
  | .poschlTeller l => poschlTellerPotential l

/-- Positive time horizon $T \in (0, \infty]$ associated to an `ApplicationPotential`
(`T = ⊤` for `(I)`, `(II)`, `(IV)`, and `harmonicOscillatorTimeHorizon` for `(III)`). -/
@[expose] noncomputable def ApplicationPotential.timeHorizon : ApplicationPotential → EReal
  | .freeParticle => ⊤
  | .electricField _ _ => ⊤
  | .harmonicOscillator _ hlam =>
      harmonicOscillatorTimeHorizon (harmonicOscillatorAlpha hlam) (harmonicOscillatorBeta hlam)
  | .poschlTeller _ => ⊤

/-- Holomorphically extended Green's function $G(t, x, z)$ associated to an
`ApplicationPotential`. -/
@[expose] noncomputable def ApplicationPotential.greensFunction :
    ApplicationPotential → ℝ → ℝ → ℂ → ℂ
  | .freeParticle => freeParticleGreen
  | .electricField lam _ =>
      electricFieldGreen (electricFieldAlpha lam) (electricFieldBeta lam)
  | .harmonicOscillator _ hlam =>
      harmonicOscillatorGreen (harmonicOscillatorAlpha hlam) (harmonicOscillatorBeta hlam)
  | .poschlTeller l => poschlTellerGreen l

/-- Effective open holomorphy domain $\Omega_{\mathrm{eff}} \subseteq \Omega$ on which
`GreensFunctionAssumptions` holds for a given user domain $\Omega \supseteq S_\alpha$. -/
@[expose] def ApplicationPotential.effectiveDomain (P : ApplicationPotential) (α : ℝ)
    (Ω : Set ℂ) : Set ℂ :=
  match P with
  | .poschlTeller _ => Ω ∩ poschlTellerSectorDomain α
  | _ => Ω

lemma ApplicationPotential.effectiveDomain_subset (P : ApplicationPotential) (α : ℝ)
    (Ω : Set ℂ) : P.effectiveDomain α Ω ⊆ Ω := by
  cases P <;> simp [ApplicationPotential.effectiveDomain]

/-- Verification of `GreensFunctionAssumptions` (`Assumption 3.1`) for all four benchmark
potentials `(I)`–`(IV)` adapted to any sector angle $\alpha \in (0, \pi/2)$ and open domain
$\Omega \supseteq S_\alpha$. -/
noncomputable def ApplicationPotential.greensFunctionAssumptions (P : ApplicationPotential)
    {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hS : doubleSector α ⊆ Ω) :
    GreensFunctionAssumptions P.timeHorizon P.potential P.greensFunction :=
  match P with
  | .freeParticle =>
      freeParticle_greensFunctionAssumptions.restrictDomainAndAngle
        (α' := min α (Real.pi / 4)) (lt_min hα₀ (by positivity))
        (by rw [freeParticle_greensFunctionAssumptions_alpha]; exact min_le_right _ _)
        hΩ ((doubleSector_mono_angle (min_le_left _ _)).trans hS)
        (by rw [freeParticle_greensFunctionAssumptions_domain]; exact subset_univ _)
  | .electricField _ hlam =>
      (electricField_greensFunctionAssumptions hlam).restrictDomainAndAngle
        (α' := min α (Real.pi / 4)) (lt_min hα₀ (by positivity))
        (by rw [electricField_greensFunctionAssumptions_alpha]; exact min_le_right _ _)
        hΩ ((doubleSector_mono_angle (min_le_left _ _)).trans hS)
        (by rw [electricField_greensFunctionAssumptions_domain]; exact subset_univ _)
  | .harmonicOscillator _ hlam =>
      (harmonicOscillator_greensFunctionAssumptions hlam
        (harmonicOscillatorAlpha_spec hlam)
        (harmonicOscillatorBeta_spec hlam)).restrictDomainAndAngle
        (α' := min α (Real.pi / 4)) (lt_min hα₀ (by positivity))
        (by rw [harmonicOscillator_greensFunctionAssumptions_alpha]; exact min_le_right _ _)
        hΩ ((doubleSector_mono_angle (min_le_left _ _)).trans hS)
        (by rw [harmonicOscillator_greensFunctionAssumptions_domain]; exact subset_univ _)
  | .poschlTeller l =>
      poschlTeller_greensFunctionAssumptions l hα₀ hαπ
        (hΩ.inter (isOpen_poschlTellerSectorDomain α))
        (subset_inter hS (doubleSector_subset_poschlTellerSectorDomain hα₀ hαπ))
        inter_subset_right

lemma ApplicationPotential.greensFunctionAssumptions_domain_subset (P : ApplicationPotential)
    {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hS : doubleSector α ⊆ Ω) :
    (P.greensFunctionAssumptions hα₀ hαπ hΩ hS).Ω ⊆ Ω := by
  cases P
  · exact Subset.rfl
  · exact Subset.rfl
  · exact Subset.rfl
  · dsimp only [ApplicationPotential.greensFunctionAssumptions]
    rw [poschlTeller_greensFunctionAssumptions_domain]
    exact inter_subset_left

lemma ApplicationPotential.timeHorizon_pos (P : ApplicationPotential) :
    (0 : EReal) < P.timeHorizon := by
  have hG := P.greensFunctionAssumptions (α := Real.pi / 4) (by positivity)
    (by linarith [Real.pi_pos]) isOpen_univ (subset_univ _)
  exact hG.hT

/-! ### Immediate Consequences for Potentials (I)–(IV) (`main.tex:905`) -/

/-- Specialization of **Theorem 3.4** (`satz_Greensfunction`, `main.tex:905`) to any potential
`P : ApplicationPotential`. -/
theorem ApplicationPotential.isSchrodingerSolution (P : ApplicationPotential)
    {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hS : doubleSector α ⊆ Ω) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) :
    IsSchrodingerSolution P.timeHorizon P.potential (fun x : ℝ => F x)
      (waveFunction P.greensFunction (fun y : ℝ => F y)) := by
  let hG := P.greensFunctionAssumptions hα₀ hαπ hΩ hS
  have hsub := P.greensFunctionAssumptions_domain_subset hα₀ hαπ hΩ hS
  exact greensFunction_isSchrodingerSolution hG (hf.mono hsub) hA hB
    (fun z hz => hbound z (hsub hz))

/-- Specialization of **Theorem 3.6** (`satz_Convergence_wavefunction`, `main.tex:905`) to any
potential `P : ApplicationPotential`. -/
theorem ApplicationPotential.tendsto_uniformlyOn_compact (P : ApplicationPotential)
    {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hS : doubleSector α ⊆ Ω)
    {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {Fn : ℕ → ℂ → ℂ} (hfn : ∀ n : ℕ, DifferentiableOn ℂ (Fn n) Ω)
    {An Bn : ℕ → ℝ} (hAn : ∀ n : ℕ, 0 ≤ An n) (hBn : ∀ n : ℕ, 0 ≤ Bn n)
    (hboundn : ∀ n : ℕ, ∀ z ∈ Ω, ‖Fn n z‖ ≤ An n * Real.exp (Bn n * ‖z‖))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {L : ℕ → ℝ} (hL_nn : ∀ n : ℕ, 0 ≤ L n)
    (hL_bound : ∀ n : ℕ, ∀ z ∈ Ω, ‖F z - Fn n z‖ ≤ L n * Real.exp (C₀ * ‖z‖))
    (hL_lim : Tendsto L atTop (𝓝 0))
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ timeIntervalZero P.timeHorizon ×ˢ univ) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => waveFunctionExt P.greensFunction (fun y : ℝ => Fn n y) p.1 p.2)
      (fun (p : ℝ × ℝ) => waveFunctionExt P.greensFunction (fun y : ℝ => F y) p.1 p.2)
      atTop K := by
  let hG := P.greensFunctionAssumptions hα₀ hαπ hΩ hS
  have hsub := P.greensFunctionAssumptions_domain_subset hα₀ hαπ hΩ hS
  exact waveFunction_tendsto_uniformlyOn_compact hG (hf.mono hsub) hA hB
    (fun z hz => hbound z (hsub hz)) (fun n => (hfn n).mono hsub) hAn hBn
    (fun n z hz => hboundn n z (hsub hz)) hC₀ hL_nn (fun n z hz => hL_bound n z (hsub hz))
    hL_lim hK_comp hK_sub

/-- Specialization of **Theorem 4.7** (`satz_Analyticity`, `main.tex:905`) to any potential
`P : ApplicationPotential`. -/
theorem ApplicationPotential.differentiableOn_param (P : ApplicationPotential)
    {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hS : doubleSector α ⊆ Ω) {O : Set ℂ} (hO : IsOpen O)
    {φ : ℂ → ℂ → ℂ} (hφ_holo : ∀ κ ∈ O, DifferentiableOn ℂ (φ κ) Ω)
    {A B : ℂ → ℝ} (hA_nn : ∀ κ ∈ O, 0 ≤ A κ) (hB_nn : ∀ κ ∈ O, 0 ≤ B κ)
    (hA_cont : ContinuousOn A O) (hB_cont : ContinuousOn B O)
    (hφ_bound : ∀ κ ∈ O, ∀ z ∈ Ω, ‖φ κ z‖ ≤ A κ * Real.exp (B κ * ‖z‖))
    (hφ_param : ∀ z ∈ Ω, DifferentiableOn ℂ (fun κ => φ κ z) O)
    {t : ℝ} (ht : t ∈ timeInterval P.timeHorizon) (x : ℝ) :
    DifferentiableOn ℂ (fun κ => waveFunction P.greensFunction (fun y : ℝ => φ κ y) t x) O := by
  let hG := P.greensFunctionAssumptions hα₀ hαπ hΩ hS
  have hsub := P.greensFunctionAssumptions_domain_subset hα₀ hαπ hΩ hS
  exact differentiableOn_waveFunction_param hG hO (fun κ hκ => (hφ_holo κ hκ).mono hsub)
    hA_nn hB_nn hA_cont hB_cont (fun κ hκ z hz => hφ_bound κ hκ z (hsub hz))
    (fun z hz => hφ_param z (hsub hz)) ht x

/-! ### Main Unified Application Theorem (Theorem 5.1 / `aayy`, `main.tex:910-942`) -/

/-- **Theorem 5.1** (`aayy`, `main.tex:910-942`):
For any of the four potentials `(I)`–`(IV)` (`P : ApplicationPotential`), let
$\mathcal{U} \subsetneqq \mathcal{O} \subseteq \mathbb{C}$, let $\alpha \in (0, \pi/2)$ and
$\Omega \subseteq \mathbb{C}$ be an open set containing $S_\alpha$, and let
$(\varphi_\omega)_{\omega \in \mathcal{O}}$ be a family of holomorphic functions on $\Omega$
satisfying the standing exponential growth bound $|\varphi_\omega(z)| \le A(\omega)
e^{B(\omega)|z|}$ (see `README.md`, `## Formalization Notes`, §3). For
$F_n(z) = \sum_{l=0}^n C_l(n) \varphi_{\kappa_l(n)}(z)$ with $\kappa_l(n) \in \mathcal{U}$, if
$|F_n(z) - \varphi_\kappa(z)| \le L_n e^{C_0 |z|}$ on $\Omega$ with $L_n \to 0$ for some
$\kappa \in \mathcal{O} \setminus \mathcal{U}$, then for $T = P.\mathrm{timeHorizon} \in (0,
\infty]$:
1. $0 < T$;
2. For every $n \in \mathbb{N}$, $\Psi(\cdot, \cdot; F_n)$ solves the Schrödinger Cauchy problem
   (`Eq_Schroedinger_app`) on $(0, T) \times \mathbb{R}$ with initial datum $F_n$;
3. For every $\omega \in \mathcal{O}$, $\Psi(\cdot, \cdot; \varphi_\omega)$ solves the Schrödinger
   Cauchy problem on $(0, T) \times \mathbb{R}$ with initial datum $\varphi_\omega$;
4. $\Psi(t, x; F_n) = \sum_{l=0}^n C_l(n) \Psi(t, x; \varphi_{\kappa_l(n)})$ on
   $[0, T) \times \mathbb{R}$;
5. $\Psi(t, x; F_n) \to \Psi(t, x; \varphi_\kappa)$ uniformly on every compact subset
   $K \subseteq [0, T) \times \mathbb{R}$ (`Eq_Psi_convergence_app`);
6. Both $(F_n)_n$ on $\Omega$ and $(\Psi(\cdot, \cdot; F_n))_n$ on $[0, T) \times \mathbb{R}$ admit
   a supershift (`AdmitsSupershift`, `main.tex:940-942`). -/
theorem schrodinger_application_supershift (P : ApplicationPotential)
    {O U : Set ℂ} (hUO : U ⊂ O)
    {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hS : doubleSector α ⊆ Ω)
    {φ : ℂ → ℂ → ℂ} (hφ_holo : ∀ ω ∈ O, DifferentiableOn ℂ (φ ω) Ω)
    {A B : ℂ → ℝ} (hA_nn : ∀ ω ∈ O, 0 ≤ A ω) (hB_nn : ∀ ω ∈ O, 0 ≤ B ω)
    (hφ_bound : ∀ ω ∈ O, ∀ z ∈ Ω, ‖φ ω z‖ ≤ A ω * Real.exp (B ω * ‖z‖))
    {C : ℕ → ℕ → ℂ} {κ_seq : ℕ → ℕ → ℂ}
    (hκ_seq : ∀ n l, l ≤ n → κ_seq n l ∈ U)
    {κ : ℂ} (hκ : κ ∈ O \ U)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {L : ℕ → ℝ} (hL_nn : ∀ n, 0 ≤ L n)
    (hL_bound : ∀ n z, z ∈ Ω → ‖supershiftApprox φ C κ_seq n z - φ κ z‖ ≤
      L n * Real.exp (C₀ * ‖z‖))
    (hL_lim : Tendsto L atTop (𝓝 0)) :
    let T := P.timeHorizon
    let G := P.greensFunction
    (0 : EReal) < T ∧
    (∀ n : ℕ, IsSchrodingerSolution T P.potential
      (fun x : ℝ => supershiftApprox φ C κ_seq n x)
      (waveFunction G (fun y : ℝ => supershiftApprox φ C κ_seq n y))) ∧
    (∀ ω ∈ O, IsSchrodingerSolution T P.potential
      (fun x : ℝ => φ ω x)
      (waveFunction G (fun y : ℝ => φ ω y))) ∧
    (∀ (n : ℕ) {t : ℝ}, t ∈ timeIntervalZero T → ∀ x : ℝ,
      waveFunctionExt G (fun y : ℝ => supershiftApprox φ C κ_seq n y) t x =
        supershiftApprox (fun ω (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => φ ω y) p.1 p.2)
          C κ_seq n (t, x)) ∧
    (∀ {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ timeIntervalZero T ×ˢ univ →
      TendstoUniformlyOn
        (fun n (p : ℝ × ℝ) =>
          waveFunctionExt G (fun y : ℝ => supershiftApprox φ C κ_seq n y) p.1 p.2)
        (fun (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => φ κ y) p.1 p.2)
        atTop K) ∧
    AdmitsSupershift Ω O U (fun ω (z : Ω) => φ ω (z : ℂ)) C κ_seq ∧
    AdmitsSupershift (timeIntervalZero T ×ˢ univ) O U
      (fun ω (p : timeIntervalZero T ×ˢ univ) =>
        waveFunctionExt G (fun y : ℝ => φ ω y) p.1.1 p.1.2) C κ_seq := by
  dsimp only
  let hG := P.greensFunctionAssumptions hα₀ hαπ hΩ hS
  have hsub := P.greensFunctionAssumptions_domain_subset hα₀ hαπ hΩ hS
  have hκ_seq_O : ∀ n l, l ≤ n → κ_seq n l ∈ O := fun n l hl => hUO.1 (hκ_seq n l hl)
  -- Holomorphy & exponential growth of F_n on Ω
  have hFn_holo : ∀ n : ℕ, DifferentiableOn ℂ (supershiftApprox φ C κ_seq n) Ω := by
    intro n z hz
    rw [supershiftApprox_def]
    exact DifferentiableWithinAt.fun_sum fun l hl =>
      ((hφ_holo _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) z hz).const_mul _)
  let An : ℕ → ℝ := fun n => ∑ l ∈ Finset.range (n + 1), ‖C n l‖ * A (κ_seq n l)
  let Bn : ℕ → ℝ := fun n => ∑ l ∈ Finset.range (n + 1), B (κ_seq n l)
  have hAn_nn : ∀ n : ℕ, 0 ≤ An n := fun n =>
    Finset.sum_nonneg fun l hl =>
      mul_nonneg (norm_nonneg _)
        (hA_nn _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))
  have hBn_nn : ∀ n : ℕ, 0 ≤ Bn n := fun n =>
    Finset.sum_nonneg fun l hl =>
      hB_nn _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
  have hFn_bound : ∀ n : ℕ, ∀ z ∈ Ω,
      ‖supershiftApprox φ C κ_seq n z‖ ≤ An n * Real.exp (Bn n * ‖z‖) := by
    intro n z hz
    rw [supershiftApprox_apply]
    calc
      ‖∑ l ∈ Finset.range (n + 1), C n l * φ (κ_seq n l) z‖
        ≤ ∑ l ∈ Finset.range (n + 1), ‖C n l‖ * ‖φ (κ_seq n l) z‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul]
      _ ≤ ∑ l ∈ Finset.range (n + 1), ‖C n l‖ * A (κ_seq n l) * Real.exp (Bn n * ‖z‖) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hBle : B (κ_seq n l) ≤ Bn n :=
            Finset.single_le_sum (fun m hm =>
              hB_nn _ (hκ_seq_O n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))) hl
          have hexp_le : Real.exp (B (κ_seq n l) * ‖z‖) ≤ Real.exp (Bn n * ‖z‖) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hBle (norm_nonneg z))
          calc
            ‖C n l‖ * ‖φ (κ_seq n l) z‖
              ≤ ‖C n l‖ * (A (κ_seq n l) * Real.exp (B (κ_seq n l) * ‖z‖)) :=
                mul_le_mul_of_nonneg_left (hφ_bound _ (hκ_seq_O n l hln) z hz) (norm_nonneg _)
            _ ≤ ‖C n l‖ * (A (κ_seq n l) * Real.exp (Bn n * ‖z‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_le (hA_nn _ (hκ_seq_O n l hln)))
                  (norm_nonneg _)
            _ = ‖C n l‖ * A (κ_seq n l) * Real.exp (Bn n * ‖z‖) := by ring
      _ = An n * Real.exp (Bn n * ‖z‖) := by dsimp only [An]; rw [← Finset.sum_mul]
  obtain ⟨_, hlin_ext, hunif_sum⟩ := waveFunction_supershift_property hG hUO
    (fun ω hω => (hφ_holo ω hω).mono hsub) hA_nn hB_nn
    (fun ω hω z hz => hφ_bound ω hω z (hsub hz)) hκ_seq hκ hC₀ hL_nn
    (fun n z hz => hL_bound n z (hsub hz)) hL_lim
  obtain ⟨_, hss_wave⟩ := waveFunction_admitsSupershift hG hUO
    (fun ω hω => (hφ_holo ω hω).mono hsub) hA_nn hB_nn
    (fun ω hω z hz => hφ_bound ω hω z (hsub hz)) hκ_seq hκ hC₀ hL_nn
    (fun n z hz => hL_bound n z (hsub hz)) hL_lim
  refine ⟨hG.hT, ?_, ?_, hlin_ext, ?_, ?_, hss_wave⟩
  · intro n
    exact P.isSchrodingerSolution hα₀ hαπ hΩ hS (hFn_holo n) (hAn_nn n) (hBn_nn n) (hFn_bound n)
  · intro ω hω
    exact P.isSchrodingerSolution hα₀ hαπ hΩ hS (hφ_holo ω hω) (hA_nn ω hω) (hB_nn ω hω)
      (hφ_bound ω hω)
  · intro K hK_comp hK_sub
    have hconv := hunif_sum hK_comp hK_sub
    rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro ε hε
    filter_upwards [hconv ε hε] with n hn p hpK
    rw [hlin_ext n (hK_sub hpK).1 p.2]
    exact hn p hpK
  · rw [admitsSupershift_iff]
    refine ⟨hUO, hκ_seq, κ, hκ, fun K hK => ?_⟩
    let K' : Set ℂ := Subtype.val '' K
    have hK'_comp : IsCompact K' := hK.image continuous_subtype_val
    obtain ⟨R, hR⟩ := hK'_comp.isBounded.exists_norm_le
    let R₀ : ℝ := max R 0
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim' : Tendsto (fun n : ℕ => L n * Real.exp (C₀ * R₀)) atTop (𝓝 0) := by
      simpa using hL_lim.mul_const (Real.exp (C₀ * R₀))
    filter_upwards [hlim' (Iio_mem_nhds hε)] with n hn z hz
    have hzR₀ : ‖(z : ℂ)‖ ≤ R₀ := (hR (z : ℂ) ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    rw [dist_comm, dist_eq_norm]
    calc
      ‖supershiftApprox (fun ω (w : Ω) => φ ω (w : ℂ)) C κ_seq n z - φ κ (z : ℂ)‖
        = ‖supershiftApprox φ C κ_seq n (z : ℂ) - φ κ (z : ℂ)‖ := rfl
      _ ≤ L n * Real.exp (C₀ * ‖(z : ℂ)‖) := hL_bound n (z : ℂ) z.2
      _ ≤ L n * Real.exp (C₀ * R₀) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzR₀ hC₀)) (hL_nn n)
      _ < ε := hn

/-- Variant of **Theorem 5.1** (`aayy`, `Eq_phi_kappa_convergence_app`, `main.tex:931`) phrased
directly in terms of `sSup ((fun z => ‖F_n z - φ κ z‖ * exp (-C₀ * ‖z‖)) '' Ω) → 0`. -/
theorem schrodinger_application_supershift_of_sSup (P : ApplicationPotential)
    {O U : Set ℂ} (hUO : U ⊂ O)
    {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hS : doubleSector α ⊆ Ω)
    {φ : ℂ → ℂ → ℂ} (hφ_holo : ∀ ω ∈ O, DifferentiableOn ℂ (φ ω) Ω)
    {A B : ℂ → ℝ} (hA_nn : ∀ ω ∈ O, 0 ≤ A ω) (hB_nn : ∀ ω ∈ O, 0 ≤ B ω)
    (hφ_bound : ∀ ω ∈ O, ∀ z ∈ Ω, ‖φ ω z‖ ≤ A ω * Real.exp (B ω * ‖z‖))
    {C : ℕ → ℕ → ℂ} {κ_seq : ℕ → ℕ → ℂ}
    (hκ_seq : ∀ n l, l ≤ n → κ_seq n l ∈ U)
    {κ : ℂ} (hκ : κ ∈ O \ U)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbdd : ∀ n : ℕ, BddAbove ((fun z : ℂ =>
      ‖supershiftApprox φ C κ_seq n z - φ κ z‖ * Real.exp (-C₀ * ‖z‖)) '' Ω))
    (hsup_lim : Tendsto (fun n : ℕ => sSup ((fun z : ℂ =>
      ‖supershiftApprox φ C κ_seq n z - φ κ z‖ * Real.exp (-C₀ * ‖z‖)) '' Ω)) atTop (𝓝 0)) :
    let T := P.timeHorizon
    let G := P.greensFunction
    (0 : EReal) < T ∧
    (∀ n : ℕ, IsSchrodingerSolution T P.potential
      (fun x : ℝ => supershiftApprox φ C κ_seq n x)
      (waveFunction G (fun y : ℝ => supershiftApprox φ C κ_seq n y))) ∧
    (∀ ω ∈ O, IsSchrodingerSolution T P.potential
      (fun x : ℝ => φ ω x)
      (waveFunction G (fun y : ℝ => φ ω y))) ∧
    (∀ (n : ℕ) {t : ℝ}, t ∈ timeIntervalZero T → ∀ x : ℝ,
      waveFunctionExt G (fun y : ℝ => supershiftApprox φ C κ_seq n y) t x =
        supershiftApprox (fun ω (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => φ ω y) p.1 p.2)
          C κ_seq n (t, x)) ∧
    (∀ {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ timeIntervalZero T ×ˢ univ →
      TendstoUniformlyOn
        (fun n (p : ℝ × ℝ) =>
          waveFunctionExt G (fun y : ℝ => supershiftApprox φ C κ_seq n y) p.1 p.2)
        (fun (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => φ κ y) p.1 p.2)
        atTop K) ∧
    AdmitsSupershift Ω O U (fun ω (z : Ω) => φ ω (z : ℂ)) C κ_seq ∧
    AdmitsSupershift (timeIntervalZero T ×ˢ univ) O U
      (fun ω (p : timeIntervalZero T ×ˢ univ) =>
        waveFunctionExt G (fun y : ℝ => φ ω y) p.1.1 p.1.2) C κ_seq := by
  let L : ℕ → ℝ := fun n =>
    sSup ((fun z : ℂ =>
      ‖supershiftApprox φ C κ_seq n z - φ κ z‖ * Real.exp (-C₀ * ‖z‖)) '' Ω)
  have h0Ω : (0 : ℂ) ∈ Ω := hS (by simpa using ofReal_mem_doubleSector (x := 0) hα₀.le)
  have hL_nn : ∀ n : ℕ, 0 ≤ L n := fun n =>
    le_trans (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      (le_csSup (hbdd n) ⟨0, h0Ω, rfl⟩)
  have hL_bound : ∀ n z, z ∈ Ω →
      ‖supershiftApprox φ C κ_seq n z - φ κ z‖ ≤ L n * Real.exp (C₀ * ‖z‖) := by
    intro n z hz
    have hle := le_csSup (hbdd n) ⟨z, hz, rfl⟩
    calc
      ‖supershiftApprox φ C κ_seq n z - φ κ z‖
        = (‖supershiftApprox φ C κ_seq n z - φ κ z‖ * Real.exp (-C₀ * ‖z‖)) *
            Real.exp (C₀ * ‖z‖) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ L n * Real.exp (C₀ * ‖z‖) := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
  exact schrodinger_application_supershift P hUO hα₀ hαπ hΩ hS hφ_holo hA_nn hB_nn hφ_bound
    hκ_seq hκ hC₀ hL_nn hL_bound hsup_lim

/-! ### Source discrepancy 3 Counterexample (`main.tex:925-937`) -/

/-- Super-exponential entire family $\varphi_\kappa(z) = e^{z^3} + \kappa$ used in
`freeParticle_superexp_not_schrodingerSolution`. -/
@[expose] noncomputable def superexpFamily (κ z : ℂ) : ℂ :=
  Complex.exp (z ^ 3) + κ

/-- **Counterexample for Source discrepancy 3** (`main.tex:925-937`):
Take `(I)` $V = 0$ (`freeParticleGreen`), $\mathcal{O} = \mathbb{C}$,
$\mathcal{U} = \mathbb{C} \setminus \{0\}$ ($\mathcal{U} \subsetneqq \mathcal{O}$),
$\Omega = \mathbb{C} \supseteq S_{\pi/4}$, $\varphi_\kappa(z) = e^{z^3} + \kappa$, $C_0(n) = 1$,
$C_l(n) = 0$ ($l \ge 1$), $\kappa_l(n) = (n + 1)^{-1} \in \mathcal{U}$, and
$\kappa = 0 \in \mathcal{O} \setminus \mathcal{U}$. All hypotheses literally written in Theorem 5.1
(`aayy`) hold with $\sup_{z \in \mathbb{C}} |F_n(z) - \varphi_0(z)| e^{-0 \cdot |z|} =
(n + 1)^{-1} \to 0$, yet for every $t > 0$, $\varepsilon > 0$, and $n \in \mathbb{N}$ the
Gaussian-regularized integrand $y \mapsto e^{-\varepsilon y^2} G_{\mathrm{free}}(t, 0, y) F_n(y)$ is
not Lebesgue integrable on $\mathbb{R}$, so $\Psi(t, 0; F_n) = 0$ for all $t > 0$ and $\Psi(\cdot,
\cdot; F_n)$ fails `IsSchrodingerSolution` on $(0, T) \times \mathbb{R}$ for every $T > 0$. -/
theorem freeParticle_superexp_not_schrodingerSolution :
    let O : Set ℂ := univ
    let U : Set ℂ := {(0 : ℂ)}ᶜ
    let Ω : Set ℂ := univ
    let α : ℝ := Real.pi / 4
    let C_triv : ℕ → ℕ → ℂ := fun _ l => if l = 0 then 1 else 0
    let κ_triv : ℕ → ℕ → ℂ := fun n _ => 1 / ((n : ℂ) + 1)
    U ⊂ O ∧
    0 < α ∧ α < Real.pi / 2 ∧ IsOpen Ω ∧ doubleSector α ⊆ Ω ∧
    (∀ ω ∈ O, DifferentiableOn ℂ (superexpFamily ω) Ω) ∧
    (∀ n l, l ≤ n → κ_triv n l ∈ U) ∧
    (0 : ℂ) ∈ O \ U ∧
    (∀ n : ℕ, BddAbove ((fun z : ℂ =>
      ‖supershiftApprox superexpFamily C_triv κ_triv n z - superexpFamily 0 z‖ *
        Real.exp (-0 * ‖z‖)) '' Ω)) ∧
    Tendsto (fun n : ℕ => sSup ((fun z : ℂ =>
      ‖supershiftApprox superexpFamily C_triv κ_triv n z - superexpFamily 0 z‖ *
        Real.exp (-0 * ‖z‖)) '' Ω)) atTop (𝓝 0) ∧
    (∀ (n : ℕ) {t ε : ℝ}, 0 < t → 0 < ε →
      ¬ Integrable (fun y : ℝ =>
        Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * freeParticleGreen t 0 y *
          supershiftApprox superexpFamily C_triv κ_triv n y) volume) ∧
    (∀ {T : EReal}, (0 : EReal) < T → ∀ n : ℕ,
      ¬ IsSchrodingerSolution T (fun _ _ => 0)
        (fun x : ℝ => supershiftApprox superexpFamily C_triv κ_triv n x)
        (waveFunction freeParticleGreen
          (fun y : ℝ => supershiftApprox superexpFamily C_triv κ_triv n y))) := by
  dsimp only
  let C_triv : ℕ → ℕ → ℂ := fun _ l => if l = 0 then 1 else 0
  let κ_triv : ℕ → ℕ → ℂ := fun n _ => 1 / ((n : ℂ) + 1)
  have hFn_eq : ∀ (n : ℕ) (z : ℂ),
      supershiftApprox superexpFamily C_triv κ_triv n z =
        Complex.exp (z ^ 3) + 1 / ((n : ℂ) + 1) := by
    intro n z
    rw [supershiftApprox_apply, Finset.sum_range_succ']
    simp [C_triv, κ_triv, superexpFamily]
  have hdiff_img : ∀ n : ℕ,
      ((fun z : ℂ =>
        ‖supershiftApprox superexpFamily C_triv κ_triv n z - superexpFamily 0 z‖ *
          Real.exp (-0 * ‖z‖)) '' (univ : Set ℂ)) = {1 / ((n : ℝ) + 1)} := by
    intro n
    have hconst : (fun z : ℂ =>
        ‖supershiftApprox superexpFamily C_triv κ_triv n z - superexpFamily 0 z‖ *
          Real.exp (-0 * ‖z‖)) = fun _ : ℂ => 1 / ((n : ℝ) + 1) := by
      ext z
      rw [hFn_eq]
      dsimp only [superexpFamily]
      have hsub : Complex.exp (z ^ 3) + 1 / ((n : ℂ) + 1) - (Complex.exp (z ^ 3) + 0) =
          (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp
    rw [hconst]
    ext r
    simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    exact ⟨fun ⟨_, hr⟩ => hr.symm, fun hr => ⟨0, hr.symm⟩⟩
  have hnot_int : ∀ (n : ℕ) {t ε : ℝ}, 0 < t → 0 < ε →
      ¬ Integrable (fun y : ℝ =>
        Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * freeParticleGreen t 0 y *
          supershiftApprox superexpFamily C_triv κ_triv n y) volume := by
    intro n t ε ht hε hg
    let c : ℝ := 1 / (2 * Real.sqrt (Real.pi * t))
    have hc_pos : 0 < c := by positivity
    let M : ℝ := max 1 (ε + 1)
    have hlow : ∀ y ∈ Ioi M, c ≤
        ‖Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * freeParticleGreen t 0 y *
          supershiftApprox superexpFamily C_triv κ_triv n y‖ := by
      intro y hy
      rw [mem_Ioi] at hy
      have hyε : ε + 1 ≤ y := (le_max_right 1 (ε + 1)).trans hy.le
      have hexp1 : ‖Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2)‖ = Real.exp (-ε * y ^ 2) := by
        rw [Complex.norm_exp]
        congr 1
        simp [sq]
      have hG_norm : ‖freeParticleGreen t 0 y‖ = c := by
        dsimp only [c]
        rw [freeParticleGreen_def, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          mul_assoc Complex.I, ← Complex.ofReal_mul,
          norm_sqrt_I_mul_ofReal (mul_nonneg Real.pi_pos.le ht.le), Complex.norm_exp]
        have hre0 : (-(((y : ℂ) - ((0 : ℝ) : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ))).re = 0 := by
          have heq : -(((y : ℂ) - ((0 : ℝ) : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ)) =
              (((y ^ 2 / (4 * t) : ℝ) : ℂ)) * Complex.I := by
            have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
            push_cast
            field_simp [htc, Complex.I_ne_zero]
            rw [Complex.I_sq]
            ring
          rw [heq, mul_re, I_re, mul_zero, ofReal_im, zero_mul, sub_self]
        rw [hre0, Real.exp_zero, mul_one]
      have hF_norm : Real.exp (y ^ 3) ≤ ‖supershiftApprox superexpFamily C_triv κ_triv n y‖ := by
        rw [hFn_eq]
        have hre_eq : (Complex.exp ((y : ℂ) ^ 3) + 1 / ((n : ℂ) + 1)).re =
            Real.exp (y ^ 3) + 1 / ((n : ℝ) + 1) := by
          have h1 : (1 / ((n : ℂ) + 1)) = (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by push_cast; rfl
          have h2 : ((y : ℂ) ^ 3) = (((y ^ 3 : ℝ) : ℂ)) := by push_cast; rfl
          rw [h1, h2, ← Complex.ofReal_exp, add_re, ofReal_re, ofReal_re]
        have hpos_n : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        exact (by linarith : Real.exp (y ^ 3) ≤
          (Complex.exp ((y : ℂ) ^ 3) + 1 / ((n : ℂ) + 1)).re).trans (Complex.re_le_norm _)
      rw [norm_mul, norm_mul, hexp1, hG_norm]
      have hcub : 0 ≤ y ^ 3 - ε * y ^ 2 := by
        have hsq : 0 ≤ y ^ 2 := sq_nonneg y
        have hdiff : 0 ≤ y - ε := by linarith
        have : 0 ≤ y ^ 2 * (y - ε) := mul_nonneg hsq hdiff
        linarith
      calc
        c = c * 1 := (mul_one c).symm
        _ ≤ c * Real.exp (y ^ 3 - ε * y ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp hcub) hc_pos.le
        _ = Real.exp (-ε * y ^ 2) * c * Real.exp (y ^ 3) := by
            have : Real.exp (-ε * y ^ 2) * Real.exp (y ^ 3) = Real.exp (y ^ 3 - ε * y ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              c * Real.exp (y ^ 3 - ε * y ^ 2)
                = c * (Real.exp (-ε * y ^ 2) * Real.exp (y ^ 3)) := by rw [this]
              _ = Real.exp (-ε * y ^ 2) * c * Real.exp (y ^ 3) := by ring
        _ ≤ Real.exp (-ε * y ^ 2) * c *
              ‖supershiftApprox superexpFamily C_triv κ_triv n y‖ :=
            mul_le_mul_of_nonneg_left hF_norm (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt ((∫ y : ℝ,
      ‖Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * freeParticleGreen t 0 y *
        supershiftApprox superexpFamily C_triv κ_triv n y‖) / c)
    have hK_gt : ∫ y : ℝ,
        ‖Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * freeParticleGreen t 0 y *
          supershiftApprox superexpFamily C_triv κ_triv n y‖ < (K : ℝ) * c :=
      (div_lt_iff₀ hc_pos).mp hK
    have hconst_int : IntegrableOn (fun _ : ℝ => c) (Ioc M (M + (K : ℝ))) volume :=
      (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hmono1 : ∫ _ in Ioc M (M + (K : ℝ)), c ≤
        ∫ y in Ioc M (M + (K : ℝ)),
          ‖Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * freeParticleGreen t 0 y *
            supershiftApprox superexpFamily C_triv κ_triv n y‖ :=
      setIntegral_mono_on hconst_int hg.norm.integrableOn measurableSet_Ioc
        fun y hy => hlow y hy.1
    have hmono2 : ∫ y in Ioc M (M + (K : ℝ)),
          ‖Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * freeParticleGreen t 0 y *
            supershiftApprox superexpFamily C_triv κ_triv n y‖ ≤
        ∫ y : ℝ,
          ‖Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * freeParticleGreen t 0 y *
            supershiftApprox superexpFamily C_triv κ_triv n y‖ :=
      setIntegral_le_integral hg.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    have hval : (∫ _ in Ioc M (M + (K : ℝ)), c) = (K : ℝ) * c := by
      rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right (Nat.cast_nonneg K)),
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    linarith
  refine ⟨?_, by positivity, by linarith [Real.pi_pos], isOpen_univ, subset_univ _, ?_, ?_, ?_,
    ?_, ?_, hnot_int, ?_⟩
  · refine ⟨subset_univ _, fun hsub => ?_⟩
    have h0 : (0 : ℂ) ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := hsub (mem_univ 0)
    exact h0 rfl
  · intro ω _
    exact ((differentiable_id.pow 3).cexp.add (differentiable_const ω)).differentiableOn
  · intro n _ _
    simp only [mem_compl_iff, mem_singleton_iff]
    exact one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  · simp
  · intro n
    rw [hdiff_img n]
    exact bddAbove_singleton
  · have hfn_sup : (fun n : ℕ => sSup ((fun z : ℂ =>
        ‖supershiftApprox superexpFamily C_triv κ_triv n z - superexpFamily 0 z‖ *
          Real.exp (-0 * ‖z‖)) '' (univ : Set ℂ))) = fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      ext n
      rw [hdiff_img n, csSup_singleton]
    rw [hfn_sup]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro T _ n hsol
    have hwave0 : ∀ {t : ℝ}, 0 < t →
        waveFunction freeParticleGreen
          (fun y : ℝ => supershiftApprox superexpFamily C_triv κ_triv n y) t 0 = 0 := by
      intro t ht
      rw [waveFunction_def]
      have hev : (fun ε : ℝ => ∫ y : ℝ,
          Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * freeParticleGreen t 0 y *
            supershiftApprox superexpFamily C_triv κ_triv n y) =ᶠ[𝓝[>] 0] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact integral_undef (hnot_int n ht hε)
      exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq
    have hlim0 : Tendsto
        (fun t : ℝ => waveFunction freeParticleGreen
          (fun y : ℝ => supershiftApprox superexpFamily C_triv κ_triv n y) t 0)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht using (hwave0 ht).symm)
    have hlimF := hsol.2 0
    have hF0_zero : supershiftApprox superexpFamily C_triv κ_triv n 0 = 0 :=
      tendsto_nhds_unique hlimF hlim0
    rw [hFn_eq] at hF0_zero
    have hre := congr_arg Complex.re hF0_zero
    have h1 : (Complex.exp ((0 : ℂ) ^ 3) + 1 / ((n : ℂ) + 1)).re = 1 + 1 / ((n : ℝ) + 1) := by
      have hc : (1 / ((n : ℂ) + 1)) = (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by push_cast; rfl
      rw [zero_pow (by norm_num), Complex.exp_zero, hc, add_re, one_re, ofReal_re]
    rw [h1, zero_re] at hre
    have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    linarith

end Papers.arxiv_2102_11795
