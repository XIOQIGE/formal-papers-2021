module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.SpacesKInfty

import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Unrestricted (`K = ∞`) Energies, Local Flat Convergence, and Counterexample (`arXiv:2106.06470v2`)

Localized flat norm `flatNormOnOpen`, unrestricted product convergence `TendstoL0FlatLoc`
(`main.tex:484`), unrestricted energies (`approxEnergyKInfty`, `limitEnergyKInfty`,
`limitEnergyKInftyRelaxed`, `minApproxEnergyKInfty`, `minLimitEnergyKInfty`), Remark 2.4
(`memBV_of_limitEnergyKInfty_lt_top_of_memL1`), and the finite-atomic mismatch counterexample
(`tendsto_zero_dirac_counterexample`).

## Main declarations

- `Papers.«arxiv-2106.06470».IsFlatTestFunOn`, `flatNormOnOpen`, `TendstoL0FlatLoc`.
- `Papers.«arxiv-2106.06470».IsApproxAdmissibleKInfty`, `approxEnergyOnKInftyENNReal`,
  `approxEnergyKInfty`, `IsLimitAdmissibleKInfty`, `IsLimitAdmissibleKInftyRelaxed`,
  `limitEnergyKInfty`, `limitEnergyKInftyRelaxed`, `minApproxEnergyKInfty`, `minLimitEnergyKInfty`.
- `Papers.«arxiv-2106.06470».memBV_of_limitEnergyKInfty_lt_top_of_memL1`,
  `tendsto_zero_dirac_counterexample`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:settingoned` (lines 475–494, 511–525), Corollary 5.7
  (lines 1199–1213).

## Formalization notes

See `README.md#formalization-notes` regarding finite-atomic perturbations in `𝓕(u)` under
`TendstoL0FlatLoc` (`main.tex:484`, Theorem 2.3, Corollary 5.7); formalized via
`tendsto_zero_dirac_counterexample` and `limitEnergyKInftyRelaxed`.
-/

@[expose] public section
open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Localized flat norm and `TendstoL0FlatLoc` (`main.tex:484`) -/

/-- `1`-Lipschitz flat test functions bounded by `1` and vanishing outside `A`. -/
def IsFlatTestFunOn (A : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  LipschitzWith 1 φ ∧ (∀ x, |φ x| ≤ 1) ∧ ∀ x ∉ A, φ x = 0

/-- Localized flat norm of `μ : SignedMeasure (Ioo a b)` on `A ⊆ ℝ` (`main.tex:484, 598`). -/
noncomputable def flatNormOnOpen (a b : ℝ) (A : Set ℝ) (μ : SignedMeasure (Ioo a b)) : ℝ :=
  sSup {r : ℝ | ∃ φ : ℝ → ℝ, IsFlatTestFunOn (A ∩ Ioo a b) φ ∧ r = |signedIntegralIoo μ φ|}

/-- Convergence `(u_n, γ_n) → (u, γ)` in `L⁰((a, b); EReal) × 𝓜(a, b)` (`main.tex:484`):
`u_n → u` a.e. on `(a, b)` and `γ_n ⌞ A → γ ⌞ A` in the flat norm on every open
`A ⋐ 𝓕(u) \ {x_1, ..., x_{m-1}}` for some `(x_0, ..., x_m) ∈ 𝒫`. -/
def TendstoL0FlatLoc (a b : ℝ) (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) : Prop :=
  TendstoAEL0 a b uSeq u ∧ ∃ P : IntervalPartition a b, ∀ A : Set ℝ,
    IsOpen A → IsCompact (closure A) → closure A ⊆ finiteLocus a b u \ P.interiorPts →
      Tendsto (fun n ↦ flatNormOnOpen a b A (γSeq n - γ)) atTop (𝓝 0)

/-! ### 2. Unrestricted approximate, limiting, relaxed, and minimal energies (`K = ∞`) -/

/-- Admissibility for finite approximate energy `E_ε(u, γ)` when `K = ∞`. -/
def IsApproxAdmissibleKInfty (a b : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : Prop :=
  ∃ u₀ : L1Ioo a b, u = L1Ioo.toL0EReal u₀ ∧ MemW11Ioo a b u₀ ∧
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioo a b) volume ∧ γ = lebesgueDensityMeasure a b g ∧
      MemLp (fun x ↦ bvACDeriv a b u₀ x - g x) 2 (volume.restrict (Ioo a b))

/-- `ℝ≥0∞`-valued localized approximate energy `E_ε(u, γ, A)` for `K = ∞`. -/
noncomputable def approxEnergyOnKInftyENNReal (a b c₀ ε : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) : ℝ≥0∞ := by
  classical
  exact if h : IsApproxAdmissibleKInfty a b u γ then
    let u₀ := h.choose
    let g := measureACDensity a b γ
    (∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal ((bvACDeriv a b u₀ x - g x) ^ 2)) + ENNReal.ofReal ε⁻¹ *
      ∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal (cohesiveF c₀ (ε * nonlocalAvg a b ε g x))
  else ⊤

/-- Global approximate energy `E_ε(u, γ)` on `L⁰((a, b); EReal) × 𝓜(a, b)` for `K = ∞`. -/
noncomputable def approxEnergyKInfty (a b c₀ ε : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : EReal :=
  (approxEnergyOnKInftyENNReal a b c₀ ε u γ (Ioo a b)).toEReal

/-- Admissibility for finite limiting energy `E(u, γ)` when `K = ∞` (`main.tex:478–480`). -/
def IsLimitAdmissibleKInfty (a b : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : Prop :=
  MemBVInftyP a b u ∧
    let F := finiteLocus a b u
    let F_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' F
    let w := finitePartFun a b u
    ∃ g : ℝ → ℝ, IntegrableOn g F volume ∧
      γ.restrict F_sub =
        (bvSingularPart a b w + lebesgueDensityMeasure a b (F.indicator g)).restrict F_sub ∧
      MemLp (fun x ↦ bvACDeriv a b w x - g x) 2 (volume.restrict F)

/-- Finite-set relaxed admissibility for `E_∞^♯(u, γ)`: relaxes `γ ⌞ 𝓕(u) = (D^s u + g ℒ¹) ⌞ 𝓕(u)`
to agreement away from a finite subset `S ⊆ 𝓕(u)` (matching `TendstoL0FlatLoc` globally). -/
def IsLimitAdmissibleKInftyRelaxed (a b : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : Prop :=
  MemBVInftyP a b u ∧
    let F := finiteLocus a b u
    let w := finitePartFun a b u
    ∃ (S : Set ℝ) (g : ℝ → ℝ), S.Finite ∧ IntegrableOn g F volume ∧
      γ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' (F \ S)) =
        (bvSingularPart a b w + lebesgueDensityMeasure a b (F.indicator g)).restrict
          (((↑) : Ioo a b → ℝ) ⁻¹' (F \ S)) ∧
      MemLp (fun x ↦ bvACDeriv a b w x - g x) 2 (volume.restrict F)

/-- Core `ℝ≥0∞` energy integrand on `L⁰((a, b); EReal) × 𝓜(a, b)` (`main.tex:478–480`). -/
noncomputable def limitEnergyKInftyCoreENNReal (a b c₀ : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : ℝ≥0∞ :=
  let F := finiteLocus a b u
  let F_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' F
  let w := finitePartFun a b u
  let g := measureACDensity a b γ
  (∫⁻ x in F, ENNReal.ofReal ((bvACDeriv a b w x - g x) ^ 2)) +
    ENNReal.ofReal c₀ * (∫⁻ x in F, ENNReal.ofReal |g x|) +
    2 * (∑' x : extJumpSet a b u, cohesiveFExt c₀ (extJumpAbs a b u x.1 / 2)) +
    ENNReal.ofReal c₀ * (bvCantorPart a b w).totalVariation F_sub

/-- Limiting energy `E(u, γ)` on `L⁰((a, b); EReal) × 𝓜(a, b)` for `K = ∞` (`main.tex:476–482`). -/
noncomputable def limitEnergyKInfty (a b c₀ : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : EReal := by
  classical
  exact if IsLimitAdmissibleKInfty a b u γ then
    (limitEnergyKInftyCoreENNReal a b c₀ u γ).toEReal
  else ⊤

/-- Finite-set relaxed limiting energy `E_∞^♯(u, γ)` on `L⁰((a, b); EReal) × 𝓜(a, b)` (`K = ∞`). -/
noncomputable def limitEnergyKInftyRelaxed (a b c₀ : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : EReal := by
  classical
  exact if IsLimitAdmissibleKInftyRelaxed a b u γ then
    (limitEnergyKInftyCoreENNReal a b c₀ u γ).toEReal
  else ⊤

/-- Minimal approximate energy `Ẽ_ε(u)` on `L⁰((a, b); EReal)` for `K = ∞`
(`eq. def_minimal_energy_eps`). -/
noncomputable def minApproxEnergyKInfty (a b c₀ ε : ℝ) (u : L0ERealIoo a b) : EReal :=
  ⨅ γ : SignedMeasure (Ioo a b), approxEnergyKInfty a b c₀ ε u γ

/-- Minimal limiting energy `Ẽ(u) = inf_{g ∈ L¹(a,b)} E(u, D^s u + g ℒ¹)` on `L⁰((a, b); EReal)`
for `K = ∞` (`eq. def_minimal_energy_limit`, `main.tex:519`). -/
noncomputable def minLimitEnergyKInfty (a b c₀ : ℝ) (u : L0ERealIoo a b) : EReal :=
  ⨅ g : L1Ioo a b,
    limitEnergyKInfty a b c₀ u (bvSingularPart a b (finitePartFun a b u) +
      lebesgueDensityMeasure a b g)

/-! ### 3. Energy comparison, Remark 2.4, and finite-atomic mismatch counterexample -/

section EnergiesKInftyAPI
variable {a b c₀ ε : ℝ}

/-- Defining equivalence for `IsFlatTestFunOn`. -/
theorem isFlatTestFunOn_iff (A : Set ℝ) (φ : ℝ → ℝ) :
    IsFlatTestFunOn A φ ↔ LipschitzWith 1 φ ∧ (∀ x, |φ x| ≤ 1) ∧ ∀ x ∉ A, φ x = 0 := Iff.rfl
/-- Unfolding identity for `flatNormOnOpen`. -/
theorem flatNormOnOpen_def (a b : ℝ) (A : Set ℝ) (μ : SignedMeasure (Ioo a b)) :
    flatNormOnOpen a b A μ =
      sSup {r : ℝ | ∃ φ : ℝ → ℝ, IsFlatTestFunOn (A ∩ Ioo a b) φ ∧ r = |signedIntegralIoo μ φ|} :=
  rfl
/-- Defining equivalence for `TendstoL0FlatLoc`. -/
theorem tendstoL0FlatLoc_iff (a b : ℝ) (uSeq : ℕ → L0ERealIoo a b)
    (γSeq : ℕ → SignedMeasure (Ioo a b)) (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    TendstoL0FlatLoc a b uSeq γSeq u γ ↔ TendstoAEL0 a b uSeq u ∧
      ∃ P : IntervalPartition a b, ∀ A : Set ℝ, IsOpen A → IsCompact (closure A) →
        closure A ⊆ finiteLocus a b u \ P.interiorPts →
          Tendsto (fun n ↦ flatNormOnOpen a b A (γSeq n - γ)) atTop (𝓝 0) := Iff.rfl
/-- Defining equivalence for `IsApproxAdmissibleKInfty`. -/
theorem isApproxAdmissibleKInfty_iff (a b : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) :
    IsApproxAdmissibleKInfty a b u γ ↔ ∃ u₀ : L1Ioo a b, u = L1Ioo.toL0EReal u₀ ∧
      MemW11Ioo a b u₀ ∧ ∃ g : ℝ → ℝ, IntegrableOn g (Ioo a b) volume ∧
        γ = lebesgueDensityMeasure a b g ∧
        MemLp (fun x ↦ bvACDeriv a b u₀ x - g x) 2 (volume.restrict (Ioo a b)) := Iff.rfl
/-- Unfolding identity for `approxEnergyKInfty`. -/
theorem approxEnergyKInfty_def (a b c₀ ε : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) :
    approxEnergyKInfty a b c₀ ε u γ =
      (approxEnergyOnKInftyENNReal a b c₀ ε u γ (Ioo a b)).toEReal := rfl
/-- Outside `IsApproxAdmissibleKInfty`, `approxEnergyOnKInftyENNReal` takes value `⊤`. -/
theorem approxEnergyOnKInftyENNReal_of_not_admissible {u : L0ERealIoo a b}
    {γ : SignedMeasure (Ioo a b)} (h : ¬IsApproxAdmissibleKInfty a b u γ) (A : Set ℝ) :
    approxEnergyOnKInftyENNReal a b c₀ ε u γ A = ⊤ := by
  classical rw [approxEnergyOnKInftyENNReal, dite_eq_right h]
/-- Outside `IsApproxAdmissibleKInfty`, `approxEnergyKInfty` takes value `⊤`. -/
theorem approxEnergyKInfty_of_not_admissible {u : L0ERealIoo a b}
    {γ : SignedMeasure (Ioo a b)} (h : ¬IsApproxAdmissibleKInfty a b u γ) :
    approxEnergyKInfty a b c₀ ε u γ = ⊤ := by
  rw [approxEnergyKInfty_def, approxEnergyOnKInftyENNReal_of_not_admissible h,
    EReal.coe_ennreal_top]
/-- Defining equivalence for `IsLimitAdmissibleKInfty`. -/
theorem isLimitAdmissibleKInfty_iff (a b : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) :
    IsLimitAdmissibleKInfty a b u γ ↔ MemBVInftyP a b u ∧
      ∃ g : ℝ → ℝ, IntegrableOn g (finiteLocus a b u) volume ∧
        γ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u) =
          (bvSingularPart a b (finitePartFun a b u) +
            lebesgueDensityMeasure a b ((finiteLocus a b u).indicator g)).restrict
            (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u) ∧
        MemLp (fun x ↦ bvACDeriv a b (finitePartFun a b u) x - g x) 2
          (volume.restrict (finiteLocus a b u)) := Iff.rfl
/-- Defining equivalence for `IsLimitAdmissibleKInftyRelaxed`. -/
theorem isLimitAdmissibleKInftyRelaxed_iff (a b : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) :
    IsLimitAdmissibleKInftyRelaxed a b u γ ↔ MemBVInftyP a b u ∧
      ∃ (S : Set ℝ) (g : ℝ → ℝ), S.Finite ∧ IntegrableOn g (finiteLocus a b u) volume ∧
        γ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' (finiteLocus a b u \ S)) =
          (bvSingularPart a b (finitePartFun a b u) +
            lebesgueDensityMeasure a b ((finiteLocus a b u).indicator g)).restrict
            (((↑) : Ioo a b → ℝ) ⁻¹' (finiteLocus a b u \ S)) ∧
        MemLp (fun x ↦ bvACDeriv a b (finitePartFun a b u) x - g x) 2
          (volume.restrict (finiteLocus a b u)) := Iff.rfl
/-- Unfolding identity for `limitEnergyKInftyCoreENNReal`. -/
theorem limitEnergyKInftyCoreENNReal_def (a b c₀ : ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) :
    limitEnergyKInftyCoreENNReal a b c₀ u γ =
      (∫⁻ x in finiteLocus a b u, ENNReal.ofReal
        ((bvACDeriv a b (finitePartFun a b u) x - measureACDensity a b γ x) ^ 2)) +
        ENNReal.ofReal c₀ *
          (∫⁻ x in finiteLocus a b u, ENNReal.ofReal |measureACDensity a b γ x|) +
        2 * (∑' x : extJumpSet a b u, cohesiveFExt c₀ (extJumpAbs a b u x.1 / 2)) +
        ENNReal.ofReal c₀ * (bvCantorPart a b (finitePartFun a b u)).totalVariation
          (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u) :=
  rfl
/-- Evaluation of `limitEnergyKInfty` on an admissible pair `(u, γ)`. -/
theorem limitEnergyKInfty_of_admissible {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)}
    (h : IsLimitAdmissibleKInfty a b u γ) :
    limitEnergyKInfty a b c₀ u γ = (limitEnergyKInftyCoreENNReal a b c₀ u γ).toEReal := by
  classical rw [limitEnergyKInfty, ite_eq_left h]
/-- Evaluation of `limitEnergyKInfty` outside `IsLimitAdmissibleKInfty`. -/
theorem limitEnergyKInfty_of_not_admissible {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)}
    (h : ¬IsLimitAdmissibleKInfty a b u γ) :
    limitEnergyKInfty a b c₀ u γ = ⊤ := by
  classical rw [limitEnergyKInfty, ite_eq_right h]
/-- Evaluation of `limitEnergyKInftyRelaxed` on a relaxed-admissible pair `(u, γ)`. -/
theorem limitEnergyKInftyRelaxed_of_admissible {u : L0ERealIoo a b}
    {γ : SignedMeasure (Ioo a b)} (h : IsLimitAdmissibleKInftyRelaxed a b u γ) :
    limitEnergyKInftyRelaxed a b c₀ u γ = (limitEnergyKInftyCoreENNReal a b c₀ u γ).toEReal := by
  classical rw [limitEnergyKInftyRelaxed, ite_eq_left h]
/-- Evaluation of `limitEnergyKInftyRelaxed` outside `IsLimitAdmissibleKInftyRelaxed`. -/
theorem limitEnergyKInftyRelaxed_of_not_admissible {u : L0ERealIoo a b}
    {γ : SignedMeasure (Ioo a b)} (h : ¬IsLimitAdmissibleKInftyRelaxed a b u γ) :
    limitEnergyKInftyRelaxed a b c₀ u γ = ⊤ := by
  classical rw [limitEnergyKInftyRelaxed, ite_eq_right h]
/-- Unfolding identity for `minApproxEnergyKInfty`. -/
theorem minApproxEnergyKInfty_def (a b c₀ ε : ℝ) (u : L0ERealIoo a b) :
    minApproxEnergyKInfty a b c₀ ε u =
      ⨅ γ : SignedMeasure (Ioo a b), approxEnergyKInfty a b c₀ ε u γ := rfl
/-- Unfolding identity for `minLimitEnergyKInfty`. -/
theorem minLimitEnergyKInfty_def (a b c₀ : ℝ) (u : L0ERealIoo a b) :
    minLimitEnergyKInfty a b c₀ u = ⨅ g : L1Ioo a b,
      limitEnergyKInfty a b c₀ u (bvSingularPart a b (finitePartFun a b u) +
        lebesgueDensityMeasure a b g) := rfl

/-- Every `IsLimitAdmissibleKInfty` pair is `IsLimitAdmissibleKInftyRelaxed` (with `S = ∅`). -/
theorem IsLimitAdmissibleKInfty.toRelaxed {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)}
    (h : IsLimitAdmissibleKInfty a b u γ) : IsLimitAdmissibleKInftyRelaxed a b u γ := by
  obtain ⟨hbv, g, hg, hγ, hl2⟩ := h
  exact ⟨hbv, ∅, g, finite_empty, hg, by simpa using hγ, hl2⟩

/-- Inequality `E_∞^♯(u, γ) ≤ E(u, γ)` everywhere on `L⁰((a, b); EReal) × 𝓜(a, b)`. -/
theorem limitEnergyKInftyRelaxed_le (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    limitEnergyKInftyRelaxed a b c₀ u γ ≤ limitEnergyKInfty a b c₀ u γ := by
  classical
  by_cases h : IsLimitAdmissibleKInfty a b u γ
  · rw [limitEnergyKInfty, ite_eq_left h, limitEnergyKInftyRelaxed, ite_eq_left h.toRelaxed]
  · rw [limitEnergyKInfty, ite_eq_right h]; exact le_top

/-- Equality `E_∞^♯(u, γ) = E(u, γ)` on admissible pairs. -/
theorem limitEnergyKInftyRelaxed_eq_of_admissible {u : L0ERealIoo a b}
    {γ : SignedMeasure (Ioo a b)} (h : IsLimitAdmissibleKInfty a b u γ) :
    limitEnergyKInftyRelaxed a b c₀ u γ = limitEnergyKInfty a b c₀ u γ := by
  classical rw [limitEnergyKInfty, ite_eq_left h, limitEnergyKInftyRelaxed, ite_eq_left h.toRelaxed]

private lemma isFlatTestFunOn_zero (S : Set ℝ) : IsFlatTestFunOn S 0 :=
  ⟨(LipschitzWith.const 0).weaken zero_le_one, fun _ ↦ by simp, fun _ _ ↦ rfl⟩

/-- Nonnegativity and total-variation bound of `flatNormOnOpen`. -/
theorem flatNormOnOpen_nonneg_and_le_radonNorm (A : Set ℝ) (μ : SignedMeasure (Ioo a b)) :
    0 ≤ flatNormOnOpen a b A μ ∧ flatNormOnOpen a b A μ ≤ μ.radonNorm := by
  let T : Set ℝ := {r : ℝ | ∃ φ : ℝ → ℝ,
    IsFlatTestFunOn (A ∩ Ioo a b) φ ∧ r = |signedIntegralIoo μ φ|}
  have h0_mem : (0 : ℝ) ∈ T := ⟨0, isFlatTestFunOn_zero _, by simp⟩
  have hbdd : BddAbove T := by
    refine ⟨μ.radonNorm, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    simpa using abs_signedIntegralIoo_le_radonNorm_mul μ (fun x _ ↦ hφ.2.1 x)
  exact ⟨le_csSup hbdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ ⟨φ, hφ, hrfl⟩ ↦
    hrfl ▸ by simpa using abs_signedIntegralIoo_le_radonNorm_mul μ (fun x _ ↦ hφ.2.1 x)⟩

/-- Monotonicity of `flatNormOnOpen` with respect to set inclusion `A₁ ⊆ A₂`. -/
theorem flatNormOnOpen_mono {A₁ A₂ : Set ℝ} (hsub : A₁ ⊆ A₂) (μ : SignedMeasure (Ioo a b)) :
    flatNormOnOpen a b A₁ μ ≤ flatNormOnOpen a b A₂ μ := by
  let T₁ : Set ℝ := {r : ℝ | ∃ φ : ℝ → ℝ,
    IsFlatTestFunOn (A₁ ∩ Ioo a b) φ ∧ r = |signedIntegralIoo μ φ|}
  let T₂ : Set ℝ := {r : ℝ | ∃ φ : ℝ → ℝ,
    IsFlatTestFunOn (A₂ ∩ Ioo a b) φ ∧ r = |signedIntegralIoo μ φ|}
  have h0_mem : (0 : ℝ) ∈ T₁ := ⟨0, isFlatTestFunOn_zero _, by simp⟩
  have hbdd : BddAbove T₂ := by
    refine ⟨μ.radonNorm, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    simpa using abs_signedIntegralIoo_le_radonNorm_mul μ (fun x _ ↦ hφ.2.1 x)
  refine csSup_le ⟨0, h0_mem⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact le_csSup hbdd ⟨φ, ⟨hφ.1, hφ.2.1, fun x hx ↦ hφ.2.2 x
    (fun hm ↦ hx ⟨hsub hm.1, hm.2⟩)⟩, rfl⟩

/-- On `(a, b)` itself, `flatNormOnOpen a b (Ioo a b) μ = flatNormIoo a b μ`. -/
theorem flatNormOnOpen_Ioo_eq (μ : SignedMeasure (Ioo a b)) :
    flatNormOnOpen a b (Ioo a b) μ = flatNormIoo a b μ := by
  rw [flatNormOnOpen, inter_self, flatNormIoo_def]; rfl

/-- Compatibility of `approxEnergyKInfty` with `approxEnergy` on `u₀ ∈ L¹(a, b)` when
`‖u₀‖_{L^∞} ≤ K`. -/
theorem approxEnergyKInfty_toL0EReal_eq_of_memLinftyLe {K : ℝ} {u₀ : L1Ioo a b}
    (hK : MemLinftyLe a b K u₀) (γ : SignedMeasure (Ioo a b)) :
    approxEnergyKInfty a b c₀ ε (L1Ioo.toL0EReal u₀) γ = approxEnergy a b c₀ K ε u₀ γ := by
  classical
  rw [approxEnergyKInfty, approxEnergy_def, approxEnergyOn_def]
  congr 1
  by_cases hadm : IsApproxAdmissible a b K u₀ γ
  · have hadm_inf : IsApproxAdmissibleKInfty a b (L1Ioo.toL0EReal u₀) γ :=
      ⟨u₀, rfl, hadm.1, hadm.2.2⟩
    have hu_eq : hadm_inf.choose = u₀ := L1Ioo.toL0EReal_injective hadm_inf.choose_spec.1.symm
    rw [approxEnergyOnKInftyENNReal, dite_eq_left hadm_inf,
      approxEnergyOnENNReal_of_admissible hadm]
    dsimp only; rw [hu_eq]
  · have hnot_inf : ¬IsApproxAdmissibleKInfty a b (L1Ioo.toL0EReal u₀) γ := by
      rintro ⟨u₁, hu₁, hw₁, hg₁⟩
      have heq : u₁ = u₀ := L1Ioo.toL0EReal_injective hu₁.symm
      subst heq
      exact hadm ⟨hw₁, hK, hg₁⟩
    rw [approxEnergyOnKInftyENNReal, dite_eq_right hnot_inf,
      approxEnergyOnENNReal_of_not_admissible hadm]

/-- Remark 2.4 (`main.tex:491–493`): if `u₀ ∈ L¹(a, b)` has `limitEnergyKInftyRelaxed < ⊤`
(in particular if `limitEnergyKInfty < ⊤`), then `u₀ ∈ BV(a, b)`. -/
theorem memBV_of_limitEnergyKInfty_lt_top_of_memL1 {u₀ : L1Ioo a b} {γ : SignedMeasure (Ioo a b)}
    (hfin : limitEnergyKInftyRelaxed a b c₀ (L1Ioo.toL0EReal u₀) γ < ⊤) :
    MemBV volume (iooOpens a b) u₀ := by
  classical
  have hadm : IsLimitAdmissibleKInftyRelaxed a b (L1Ioo.toL0EReal u₀) γ := by
    by_contra hnot; rw [limitEnergyKInftyRelaxed, ite_eq_right hnot] at hfin; exact lt_irrefl ⊤ hfin
  obtain ⟨⟨rep⟩, -⟩ := hadm
  have hae : finitePartFun a b (L1Ioo.toL0EReal u₀) =ᵐ[volume.restrict (Ioo a b)] u₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, L1Ioo.coeFn_toL0EReal u₀] with x hx hcoe
    have hxF : x ∈ finiteLocus a b (L1Ioo.toL0EReal u₀) := by
      rwa [finiteLocus_toL0EReal u₀]
    rw [finitePartFun_of_mem hxF, hcoe, EReal.toReal_coe]
  exact (memBV_congr_ae hae).mp rep.memBV_finitePartFun

/-- Concrete counterexample for `README.md#formalization-notes` (`main.tex:484`, Theorem 2.3,
Corollary 5.7):
on `(0, 2)` with `c₀ = 1` and `ε_n = (n + 1)⁻¹ → 0⁺`, the constant zero sequence `(0, 0)`
converges in `TendstoL0FlatLoc 0 2` to `(0, δ_1)` (via the two-interval partition `(0, 1, 2)`),
has `E_{ε_n}(0, 0) = 0` for all `n`, yet `E(0, δ_1) = ⊤` while `E_∞^♯(0, δ_1) = 0`. -/
theorem tendsto_zero_dirac_counterexample :
    let u₀ : L0ERealIoo 0 2 := L1Ioo.toL0EReal (0 : L1Ioo 0 2)
    let x₁ : Ioo (0 : ℝ) 2 := ⟨1, by norm_num, by norm_num⟩
    let δ₁ : SignedMeasure (Ioo (0 : ℝ) 2) := (Measure.dirac x₁).toSignedMeasure
    let εSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    Tendsto εSeq atTop (𝓝[>] 0) ∧
      TendstoL0FlatLoc 0 2 (fun _ ↦ u₀) (fun _ ↦ 0) u₀ δ₁ ∧
      (∀ n, approxEnergyKInfty 0 2 1 (εSeq n) u₀ 0 = 0) ∧
      limitEnergyKInfty 0 2 1 u₀ δ₁ = ⊤ ∧
      limitEnergyKInftyRelaxed 0 2 1 u₀ δ₁ = 0 := by
  classical
  intro u₀ x₁ δ₁ εSeq
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hε_pos (n : ℕ) : 0 < εSeq n := inv_pos.mpr (by positivity)
  have hε_tend : Tendsto εSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds), Filter.Eventually.of_forall hε_pos⟩
  have hloc : TendstoL0FlatLoc 0 2 (fun _ ↦ u₀) (fun _ ↦ 0) u₀ δ₁ := by
    refine ⟨Filter.Eventually.of_forall fun _ ↦ tendsto_const_nhds,
      IntervalPartition.twoPt (c := 1) (by norm_num) (by norm_num), fun A _ _ hcl ↦ ?_⟩
    have h1_mem : (1 : ℝ) ∈ (IntervalPartition.twoPt (a := 0) (b := 2) (c := 1)
        (by norm_num) (by norm_num)).interiorPts :=
      ⟨⟨by norm_num, by norm_num⟩, 1, rfl⟩
    have h1_notA : (1 : ℝ) ∉ A := fun hm ↦ (hcl (subset_closure hm)).2 h1_mem
    have hfn0 : flatNormOnOpen 0 2 A (0 - δ₁) = 0 := by
      refine le_antisymm ?_ (flatNormOnOpen_nonneg_and_le_radonNorm A (0 - δ₁)).1
      refine csSup_le ⟨0, 0, isFlatTestFunOn_zero _, by simp⟩ ?_
      rintro _ ⟨φ, hφ, rfl⟩
      have hφ1 : φ 1 = 0 := hφ.2.2 1 fun hm ↦ h1_notA hm.1
      rw [zero_sub, signedIntegralIoo_measure_neg, signedIntegralIoo_dirac, hφ1, neg_zero,
        abs_zero]
    simpa only [hfn0] using tendsto_const_nhds
  have hac_zero : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (0 : ℝ)) 0 2 :=
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hw0_fun : MemW11Ioo 0 2 (0 : ℝ → ℝ) :=
    (memW11Ioo_iff_exists_absolutelyContinuous h02).mpr
      ⟨fun _ ↦ 0, hac_zero, by simpa only [deriv_const'] using integrableOn_zero,
        Filter.EventuallyEq.rfl⟩
  have hw0 : MemW11Ioo 0 2 (0 : L1Ioo 0 2) := hw0_fun.congr_ae (Lp.coeFn_zero ℝ 1 _).symm
  have hK0 : MemLinftyLe 0 2 0 (0 : L1Ioo 0 2) :=
    (Lp.coeFn_zero ℝ 1 _).mono fun _ hx ↦ by rw [hx]; simp
  have hl0 : lebesgueDensityMeasure 0 2 (fun _ ↦ 0) = 0 := by
    have hrn : (lebesgueDensityMeasure 0 2 fun _ ↦ (0 : ℝ)).radonNorm = 0 := by
      rw [radonNorm_lebesgueDensityMeasure integrableOn_zero]; simp
    exact flatNormIoo_eq_zero_iff.mp <| le_antisymm
      ((flatNormIoo_le_radonNorm _).trans_eq hrn) (flatNormIoo_nonneg _)
  have hderiv0_ae :
      bvACDeriv 0 2 (0 : L1Ioo 0 2) =ᵐ[volume.restrict (Ioo 0 2)] (fun _ ↦ (0 : ℝ)) := by
    have h := MemW11Ioo.deriv_ae_eq_bvACDeriv h02 hac_zero (Lp.coeFn_zero ℝ 1 _).symm
    exact h.symm.trans (Filter.Eventually.of_forall fun _ ↦ deriv_const _ (0 : ℝ))
  have happ (n : ℕ) : approxEnergyKInfty 0 2 1 (εSeq n) u₀ 0 = 0 := by
    rw [approxEnergyKInfty_toL0EReal_eq_of_memLinftyLe hK0, ← hl0]
    have hl2_0 : MemLp (fun x ↦ bvACDeriv 0 2 (0 : L1Ioo 0 2) x - (0 : ℝ)) 2
        (volume.restrict (Ioo 0 2)) :=
      MemLp.zero'.ae_eq (hderiv0_ae.mono fun x hx ↦ by
        change 0 = bvACDeriv 0 2 (0 : L1Ioo 0 2) x - 0
        change bvACDeriv 0 2 (0 : L1Ioo 0 2) x = 0 at hx
        rw [hx, sub_self])
    rw [approxEnergy_eq_of_admissible zero_le_one (hε_pos n) hw0 hK0 integrableOn_zero hl2_0]
    have hint_sq : (∫ x in Ioo (0 : ℝ) 2, (bvACDeriv 0 2 (0 : L1Ioo 0 2) x) ^ 2) = 0 := by
      have hcongr : (fun x ↦ (bvACDeriv 0 2 (0 : L1Ioo 0 2) x) ^ 2) =ᵐ[volume.restrict (Ioo 0 2)]
          fun _ ↦ (0 : ℝ) := hderiv0_ae.mono fun x hx ↦ by
        change (bvACDeriv 0 2 (0 : L1Ioo 0 2) x) ^ 2 = 0
        change bvACDeriv 0 2 (0 : L1Ioo 0 2) x = 0 at hx
        rw [hx, zero_pow two_ne_zero]
      rw [integral_congr_ae hcongr]; simp
    have hnavg : ∀ x, nonlocalAvg 0 2 (εSeq n) (fun _ ↦ (0 : ℝ)) x = 0 :=
      fun x ↦ by rw [nonlocalAvg_def]; simp
    simpa [hnavg] using hint_sq
  have hF : finiteLocus 0 2 u₀ = Ioo 0 2 := finiteLocus_toL0EReal 0
  have hfp_ae : finitePartFun 0 2 u₀ =ᵐ[volume.restrict (Ioo 0 2)] (0 : ℝ → ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, L1Ioo.coeFn_toL0EReal (0 : L1Ioo 0 2),
      Lp.coeFn_zero ℝ 1 (volume.restrict (Ioo (0 : ℝ) 2))] with x hx h1 h2
    have hxF : x ∈ finiteLocus 0 2 u₀ := by rwa [hF]
    rw [finitePartFun_of_mem hxF, h1, h2, Pi.zero_apply, EReal.coe_zero, EReal.toReal_zero]
  have hsing0 : bvSingularPart 0 2 (finitePartFun 0 2 u₀) = 0 :=
    (bvSingularPart_congr_ae hfp_ae).trans hw0_fun.bvSingularPart_eq_zero
  have hfp_deriv0_ae :
      bvACDeriv 0 2 (finitePartFun 0 2 u₀) =ᵐ[volume.restrict (Ioo 0 2)] (fun _ ↦ (0 : ℝ)) := by
    rw [bvACDeriv_congr_ae (hfp_ae.trans (Lp.coeFn_zero ℝ 1 _).symm)]
    exact hderiv0_ae
  have hnot_adm : ¬IsLimitAdmissibleKInfty 0 2 u₀ δ₁ := by
    rintro ⟨_, g, _, hγ_eq, -⟩
    have hpre : ((↑) : Ioo (0 : ℝ) 2 → ℝ) ⁻¹' finiteLocus 0 2 u₀ = univ := by
      rw [hF]; ext y; simp
    rw [hpre, VectorMeasure.restrict_univ, VectorMeasure.restrict_univ, hsing0, zero_add] at hγ_eq
    have hlhs : δ₁ {x₁} = 1 := by
      simp [δ₁, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x₁)]
    have hrhs : lebesgueDensityMeasure 0 2 ((finiteLocus 0 2 u₀).indicator g) {x₁} = 0 := by
      have hac := Measure.withDensityᵥ_absolutelyContinuous (lebesgueIoo 0 2)
        (fun x : Ioo (0 : ℝ) 2 ↦ ((finiteLocus 0 2 u₀).indicator g) x.1)
      exact hac (by simp [Measure.toENNRealVectorMeasure_apply_measurable
        (measurableSet_singleton x₁)])
    linarith [congrArg (fun μ : SignedMeasure (Ioo (0 : ℝ) 2) ↦ μ {x₁}) hγ_eq]
  have hlim_top : limitEnergyKInfty 0 2 1 u₀ δ₁ = ⊤ := by
    rw [limitEnergyKInfty, ite_eq_right hnot_adm]
  have hadm_rel : IsLimitAdmissibleKInftyRelaxed 0 2 u₀ δ₁ := by
    refine ⟨memBVInftyP_of_memBV h02 hw0.memBV, {1}, fun _ ↦ 0, finite_singleton 1,
      integrableOn_zero, ?_, ?_⟩
    · have hld0 : lebesgueDensityMeasure 0 2
          ((finiteLocus 0 2 u₀).indicator fun _ ↦ (0 : ℝ)) = 0 := by
        have hind : ((finiteLocus 0 2 u₀).indicator fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
          ext x; by_cases hx : x ∈ finiteLocus 0 2 u₀ <;> simp [hx]
        rw [hind]; exact hl0
      rw [hsing0, hld0, add_zero, VectorMeasure.restrict_zero]
      let M_sub : Set (Ioo (0 : ℝ) 2) := ((↑) : Ioo (0 : ℝ) 2 → ℝ) ⁻¹' (finiteLocus 0 2 u₀ \ {1})
      have hM_open : IsOpen M_sub :=
        (isOpen_finiteLocus.sdiff isClosed_singleton).preimage continuous_subtype_val
      have hM_meas : MeasurableSet M_sub := hM_open.measurableSet
      ext E hE
      rw [VectorMeasure.restrict_apply _ hM_meas hE, zero_apply,
        Measure.toSignedMeasure_apply_measurable (hE.inter hM_meas)]
      have hx1_not : x₁ ∉ E ∩ M_sub := fun hm ↦ hm.2.2 rfl
      simp [Measure.real, Measure.dirac_apply' x₁ (hE.inter hM_meas), hx1_not]
    · rw [hF]
      refine MemLp.zero'.ae_eq (hfp_deriv0_ae.mono fun x hx ↦ ?_)
      change 0 = bvACDeriv 0 2 (finitePartFun 0 2 u₀) x - 0
      change bvACDeriv 0 2 (finitePartFun 0 2 u₀) x = 0 at hx
      rw [hx, sub_self]
  have hrel0 : limitEnergyKInftyRelaxed 0 2 1 u₀ δ₁ = 0 := by
    rw [limitEnergyKInftyRelaxed, ite_eq_left hadm_rel]
    suffices hcore : limitEnergyKInftyCoreENNReal 0 2 1 u₀ δ₁ = 0 by simp [hcore]
    dsimp only [limitEnergyKInftyCoreENNReal]
    have hcantor0 : bvCantorPart 0 2 (finitePartFun 0 2 u₀) = 0 :=
      (bvCantorPart_congr_ae hfp_ae).trans hw0_fun.memSBV.2
    have hg_ae : measureACDensity 0 2 δ₁ =ᵐ[volume.restrict (Ioo 0 2)] (fun _ ↦ (0 : ℝ)) := by
      have hms : δ₁ ⟂ᵥ (lebesgueIoo 0 2).toENNRealVectorMeasure := by
        rw [SignedMeasure.mutuallySingular_ennreal_iff,
          VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
        have hjd : δ₁.toJordanDecomposition =
            ⟨Measure.dirac x₁, 0, Measure.MutuallySingular.zero_right⟩ :=
          SignedMeasure.toJordanDecomposition_eq
            (by simp [δ₁, JordanDecomposition.toSignedMeasure])
        have htv : δ₁.totalVariation = Measure.dirac x₁ := by
          simp [SignedMeasure.totalVariation, hjd]
        rw [htv]
        exact ⟨{x₁}ᶜ, (measurableSet_singleton x₁).compl, by simp, by simp⟩
      have hz_int : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioo 0 2) volume := integrableOn_zero
      have hprops := singular_add_lebesgueDensityMeasure_props (a := 0) (b := 2) hms hz_int
      rw [hl0, add_zero] at hprops
      exact hprops.2.1
    have hint1 : (∫⁻ x in finiteLocus 0 2 u₀, ENNReal.ofReal
        ((bvACDeriv 0 2 (finitePartFun 0 2 u₀) x - measureACDensity 0 2 δ₁ x) ^ 2)) = 0 := by
      rw [hF]
      refine (lintegral_congr_ae ((hfp_deriv0_ae.and hg_ae).mono fun x ⟨hx1, hx2⟩ ↦ ?_)).trans
        lintegral_zero
      rw [hx1, hx2, sub_self, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    have hint2 : (∫⁻ x in finiteLocus 0 2 u₀, ENNReal.ofReal |measureACDensity 0 2 δ₁ x|) = 0 := by
      rw [hF]
      refine (lintegral_congr_ae (hg_ae.mono fun x hx ↦ ?_)).trans lintegral_zero
      rw [hx, abs_zero, ENNReal.ofReal_zero]
    have hjump_empty : extJumpSet 0 2 u₀ = ∅ := by
      ext x
      simp only [mem_extJumpSet_iff, mem_empty_iff_false, iff_false, not_and, not_not]
      intro hx
      have hae0 : (u₀ : ℝ → EReal) =ᵐ[volume.restrict (Ioo 0 2)] (fun _ ↦ (0 : EReal)) :=
        (L1Ioo.coeFn_toL0EReal 0).trans ((Lp.coeFn_zero ℝ 1 _).mono fun y hy ↦ by
          change (((0 : L1Ioo 0 2) : ℝ → ℝ) y : EReal) = 0
          rw [hy, Pi.zero_apply, EReal.coe_zero])
      have hr : HasExtApproxRightLim 0 2 u₀ x 0 := fun U hU ↦ by
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun ρ ↦ ?_)
        let B : Set ℝ := {y ∈ Ioo x (x + ρ) ∩ Ioo 0 2 | (u₀ : ℝ → EReal) y ∉ U}
        let C : Set ℝ := {y | ¬(u₀ : ℝ → EReal) y ∈ U} ∩ Ioo 0 2
        have hnull : volume B = 0 := by
          have hae_sub : ∀ᵐ y ∂volume.restrict (Ioo 0 2), (u₀ : ℝ → EReal) y ∈ U :=
            hae0.mono fun y hy ↦ hy ▸ mem_of_mem_nhds hU
          have hC0 : volume C = 0 := by
            rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae_sub
          exact measure_mono_null (fun y (hy : y ∈ B) ↦ (⟨hy.2, hy.1.2⟩ : y ∈ C)) hC0
        dsimp only; change 0 = volume.real B / ρ
        rw [Measure.real, hnull, ENNReal.toReal_zero, zero_div]
      have hl : HasExtApproxLeftLim 0 2 u₀ x 0 := fun U hU ↦ by
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun ρ ↦ ?_)
        let B : Set ℝ := {y ∈ Ioo (x - ρ) x ∩ Ioo 0 2 | (u₀ : ℝ → EReal) y ∉ U}
        let C : Set ℝ := {y | ¬(u₀ : ℝ → EReal) y ∈ U} ∩ Ioo 0 2
        have hnull : volume B = 0 := by
          have hae_sub : ∀ᵐ y ∂volume.restrict (Ioo 0 2), (u₀ : ℝ → EReal) y ∈ U :=
            hae0.mono fun y hy ↦ hy ▸ mem_of_mem_nhds hU
          have hC0 : volume C = 0 := by
            rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae_sub
          exact measure_mono_null (fun y (hy : y ∈ B) ↦ (⟨hy.2, hy.1.2⟩ : y ∈ C)) hC0
        dsimp only; change 0 = volume.real B / ρ
        rw [Measure.real, hnull, ENNReal.toReal_zero, zero_div]
      rw [hr.extRightLim_eq ⟨hx.1.le, hx.2⟩, hl.extLeftLim_eq ⟨hx.1, hx.2.le⟩]
    have htsum0 : (∑' x : extJumpSet 0 2 u₀,
        cohesiveFExt 1 (extJumpAbs 0 2 u₀ x.1 / 2)) = 0 := by
      have : IsEmpty (extJumpSet 0 2 u₀) := by rw [hjump_empty]; infer_instance
      simp
    rw [hint1, hint2, htsum0, hcantor0, SignedMeasure.totalVariation_zero]; simp
  exact ⟨hε_tend, hloc, happ, hlim_top, hrel0⟩

end EnergiesKInftyAPI

end Papers.arxiv_2106_06470
