module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, "Dirac
   Hamiltonian in a supersymmetric framework", arXiv:2101.03922,
   https://arxiv.org/abs/2101.03922, DOI: https://doi.org/10.1063/5.0043854. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03922.SingularIsochronous

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Singular Isochronous Schrödinger Spectrum and Special Cases

This module formalizes the singular isochronous Schrödinger eigenvalue problem, general-$\hbar$
and $\hbar = 1$ two-branch Flügge spectra, isospectrality, and $\beta = 0, -1$ specializations of
Section 5.2 ("Isochronous potentials") of Bijan Bagchi and Rahul Ghosh, *Dirac Hamiltonian in a
supersymmetric framework* (`main.tex`, lines 325--358,
Eqs. (5.9) and (5.13)--(5.16)), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_03922.singularSchrodingerOp`,
  `Papers.arxiv_2101_03922.singularIsoEnergy`,
  `Papers.arxiv_2101_03922.singularIsoEnergyHbar`,
  `Papers.arxiv_2101_03922.singularIsoEnergy_iff_quantization`,
  `Papers.arxiv_2101_03922.singularIsoEnergyHbar_iff_quantization`,
  `Papers.arxiv_2101_03922.singularIsoEnergy_isochronous`: stationary Schrödinger operator,
  repaired two-branch isochronous spectra ($\hbar = 1$ and general $\hbar > 0$), quantization
  equivalences, and uniform level spacing.
- `Papers.arxiv_2101_03922.singularSchrodingerOp_eigenfun`,
  `Papers.arxiv_2101_03922.singularSchrodingerOp_eigenfun_regular`,
  `Papers.arxiv_2101_03922.singularSchrodingerOp_eigenfun_hbar`,
  `Papers.arxiv_2101_03922.singularSchrodingerOp_eigenfun_regular_hbar`,
  `Papers.arxiv_2101_03922.singularIsoEnergy_isospectral_of_half_le`,
  `Papers.arxiv_2101_03922.singularIso_beta_zero`,
  `Papers.arxiv_2101_03922.singularIso_beta_neg_one`: exact $L^2(0, \infty)$ eigenfunction
  theorems, isospectrality for $\beta \ge 1/2$, and $\beta = 0, -1$ specializations.
- `Papers.arxiv_2101_03922.erratum_singularSchrodingerOp_hbar_one`,
  `Papers.arxiv_2101_03922.erratum_singularIsoEnergy_eq514`,
  `Papers.arxiv_2101_03922.erratum_singularIso_beta_neg_one_minus`: compiling counterexamples
  and Rayleigh-quotient spectral lower bounds documenting discrepancies in Eqs. (5.9)/(5.13),
  (5.14), and (5.16).

## Source correspondence

Corresponds to `main.tex` Section 5 (lines 325--358):
- Eq. (5.9) (lines 327--329): `singularSchrodingerOp`, `singularSchrodingerOp_eigenfun`,
  `singularSchrodingerOp_eigenfun_regular`, `singularSchrodingerOp_eigenfun_hbar`,
  `singularSchrodingerOp_eigenfun_regular_hbar`, `erratum_singularSchrodingerOp_hbar_one`.
- Eqs. (5.13)--(5.16) (lines 345--357): `singularIsoEnergy`, `singularIsoEnergyHbar`,
  `sqrt_one_add_four_centrifugal`, `singularIsoEnergy_iff_quantization`,
  `singularIsoEnergyHbar_iff_quantization`, `singularIsoEnergy_isochronous`,
  `singularIsoEnergy_isospectral_of_half_le`, `singularIso_beta_zero`, `singularIso_beta_neg_one`,
  `fluggeSolution_beta_neg_one_plus_ground`, `fluggeSolution_beta_neg_one_minus_ground`,
  `singularIso_beta_neg_one_minus_energy_ge`.

## Formalization Notes

1. **Erratum 5.4 (units)** (`main.tex` lines 328, 346, Eqs. (5.9) and (5.13)): Eq. (5.9) retains
   $-\hbar^2 \partial^2$, whereas Eq. (5.13) sets $a = 1$, $b = 2\beta - q - \mathcal{E}$,
   $c = \beta^2 + q\beta$, matching only $\hbar = 1$. Disproved for $\hbar = 2$ in
   `erratum_singularSchrodingerOp_hbar_one` and generalized to all $\hbar > 0$ in
   `singularSchrodingerOp_eigenfun_regular_hbar`.
2. **Erratum 5.5** (`main.tex` line 350, Eq. (5.14)): the combined eigenvalue formula
   $\mathcal{E} = 4n + 2(\beta + 1) - q(\sqrt{1 + 4(\beta^2 + q\beta)} - 1)$ reverses the sign
   on $-q$ and couples the branch sign to $q$. Disproved in `erratum_singularIsoEnergy_eq514`
   and corrected in `singularIsoEnergy`.
3. **Erratum 5.6** (`main.tex` line 356, Eq. (5.16)): at $\beta = -1$, $V_-(x) = x^2 + 2/x^2 - 1
   \ge 2\sqrt{2} - 1 > 0$ on $(0, \infty)$, ruling out $\mathcal{E}_- = 0$ (the $n = 0$ level of
   $\mathcal{E}_- = 4n$); the regular $L^2(0, \infty)$ branch gives $\mathcal{E}_- = 4n + 4$.
   Proved in `erratum_singularIso_beta_neg_one_minus`.
-/

public section

open scoped Nat Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2101_03922

section SchrodingerSpectrum

/-- Stationary Schrödinger operator
$-\hbar^2 \partial^2 \psi(x) + V_q(x) \psi(x)$ for the unit-scale singular isochronous potential
$V_q(x) = (2\beta - q) + x^2 + (\beta^2 + q\beta)/x^2$ ($q = \pm 1$). -/
noncomputable def singularSchrodingerOp (ℏ β : ℝ) (qPlus : Bool) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x + (singularIsoPot qPlus β x : ℂ) * ψ x

/-- Definitional expansion of `singularSchrodingerOp`. -/
lemma singularSchrodingerOp_def (ℏ β : ℝ) (qPlus : Bool) :
    singularSchrodingerOp ℏ β qPlus =
      fun ψ x ↦ -((ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x + (singularIsoPot qPlus β x : ℂ) * ψ x :=
  (rfl)

/-- Pointwise evaluation of `singularSchrodingerOp`. -/
@[simp, grind =] lemma singularSchrodingerOp_apply (ℏ β : ℝ) (qPlus : Bool) (ψ : ℝ → ℂ)
    (x : ℝ) :
    singularSchrodingerOp ℏ β qPlus ψ x =
      -((ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x + (singularIsoPot qPlus β x : ℂ) * ψ x := (rfl)

/-- Repaired two-branch energy spectrum of the singular isochronous partner potentials at
$\hbar = 1$:
$\mathcal{E}_{q,\pm}(\beta, n) = 4n + 2(\beta + 1) - q \pm \sqrt{1 + 4(\beta^2 + q\beta)}$,
where `qPlus` selects $q \in \{+1, -1\}$ and `branchPlus` independently selects the sign branch
of the Flügge radial exponent. -/
noncomputable def singularIsoEnergy (qPlus branchPlus : Bool) (β : ℝ) (n : ℕ) : ℝ :=
  4 * (n : ℝ) + 2 * (β + 1) - (if qPlus then 1 else -1) +
    (if branchPlus then 1 else -1) *
      Real.sqrt (1 + 4 * (β ^ 2 + (if qPlus then 1 else -1) * β))

/-- Definitional expansion of `singularIsoEnergy`. -/
lemma singularIsoEnergy_def (qPlus branchPlus : Bool) (β : ℝ) :
    singularIsoEnergy qPlus branchPlus β = fun n : ℕ ↦
      4 * (n : ℝ) + 2 * (β + 1) - (if qPlus then 1 else -1) +
        (if branchPlus then 1 else -1) *
          Real.sqrt (1 + 4 * (β ^ 2 + (if qPlus then 1 else -1) * β)) := (rfl)

/-- Pointwise evaluation of `singularIsoEnergy`. -/
@[simp, grind =] lemma singularIsoEnergy_apply (qPlus branchPlus : Bool) (β : ℝ) (n : ℕ) :
    singularIsoEnergy qPlus branchPlus β n =
      4 * (n : ℝ) + 2 * (β + 1) - (if qPlus then 1 else -1) +
        (if branchPlus then 1 else -1) *
          Real.sqrt (1 + 4 * (β ^ 2 + (if qPlus then 1 else -1) * β)) := (rfl)

/-- Exact square-root simplification of the centrifugal discriminant: for $q \in \{+1, -1\}$,
$\sqrt{1 + 4(\beta^2 + q\beta)} = |2\beta + q|$. -/
theorem sqrt_one_add_four_centrifugal (β q : ℝ) (hq : q = 1 ∨ q = -1) :
    Real.sqrt (1 + 4 * (β ^ 2 + q * β)) = |2 * β + q| := by
  rcases hq with rfl | rfl
  · rw [show 1 + 4 * (β ^ 2 + 1 * β) = (2 * β + 1) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  · rw [show 1 + 4 * (β ^ 2 + -1 * β) = (2 * β + -1) ^ 2 by ring, Real.sqrt_sq_eq_abs]

private lemma two_mul_fluggeParamS (c : ℝ) :
    2 * fluggeParamS c = Real.sqrt (1 + 4 * c) := by
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [fluggeParamS_apply, h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  ring

private lemma neg_quarter_le_centrifugal (β : ℝ) (qPlus : Bool) :
    -1 / 4 ≤ β ^ 2 + (if qPlus then 1 else -1) * β := by
  cases qPlus
  · simp only [Bool.false_eq_true, ↓reduceIte]
    nlinarith [sq_nonneg (β - 1 / 2)]
  · simp only [↓reduceIte]
    nlinarith [sq_nonneg (β + 1 / 2)]

/-- Exact equivalence between the repaired two-branch eigenvalue formula `singularIsoEnergy` and
the Flügge polynomial termination quantization condition $A = -n$ at $a = 1$,
$b = 2\beta - q - E$, $c = \beta^2 + q\beta$. -/
theorem singularIsoEnergy_iff_quantization (qPlus branchPlus : Bool) (β E : ℝ) (n : ℕ) :
    E = singularIsoEnergy qPlus branchPlus β n ↔
      fluggeKummerA branchPlus 1 (2 * β - (if qPlus then 1 else -1) - E)
        (β ^ 2 + (if qPlus then 1 else -1) * β) = -(n : ℝ) := by
  rw [singularIsoEnergy_apply, fluggeKummerA_apply, ← two_mul_fluggeParamS]
  cases branchPlus <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
    intro h <;> linarith

/-- Isochronicity of the singular partner spectrum: adjacent energy levels are uniformly spaced
by $4$ for every $\beta \in \mathbb{R}$ and every choice of partner and branch signs. -/
theorem singularIsoEnergy_isochronous (qPlus branchPlus : Bool) (β : ℝ) (n : ℕ) :
    singularIsoEnergy qPlus branchPlus β (n + 1) -
      singularIsoEnergy qPlus branchPlus β n = 4 := by
  simp only [singularIsoEnergy_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Eigenfunction theorem for the singular isochronous Schrödinger operator at $\hbar = 1$:
whenever the Flügge parameter $B$ avoids non-positive integer poles, the quantized Flügge
wavefunction solves $(-\partial^2 + V_q(x))\psi(x) = \mathcal{E}_{q,\pm}(\beta, n)\psi(x)$ for
every $x > 0$. -/
theorem singularSchrodingerOp_eigenfun (qPlus branchPlus : Bool) (β : ℝ) (n : ℕ)
    (hb_pole : ∀ m : ℕ,
      (fluggeKummerB branchPlus (β ^ 2 + (if qPlus then 1 else -1) * β) : ℂ) + m ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    let q : ℝ := if qPlus then 1 else -1
    let E : ℝ := singularIsoEnergy qPlus branchPlus β n
    let ψ : ℝ → ℂ := fluggeSolution branchPlus 1 (2 * β - q - E) (β ^ 2 + q * β)
    singularSchrodingerOp 1 β qPlus ψ x = (E : ℂ) * ψ x := by
  intro q E ψ
  have hode := fluggeSolution_ode (plus := branchPlus) (a := 1) (b := 2 * β - q - E)
    (c := β ^ 2 + q * β) (by norm_num) (neg_quarter_le_centrifugal β qPlus) hb_pole hx
  have hpot :
      (1 ^ 2 * x ^ 4 + (2 * β - q - E) * x ^ 2 + (β ^ 2 + q * β)) / x ^ 2 =
        singularIsoPot qPlus β x - E := by
    rw [singularIsoPot_apply]
    change (1 ^ 2 * x ^ 4 + (2 * β - q - E) * x ^ 2 + (β ^ 2 + q * β)) / x ^ 2 =
      (2 * β - q) + x ^ 2 + (β ^ 2 + q * β) / x ^ 2 - E
    field_simp [hx.ne']
    ring
  rw [hpot] at hode
  rw [singularSchrodingerOp_apply]
  push_cast at hode ⊢
  linear_combination -hode

/-- Regular $L^2(0, \infty)$ eigenfunction theorem (`branchPlus = true`): for every
$\beta \in \mathbb{R}$, $n \in \mathbb{N}$, and $q \in \{+1, -1\}$, the positive-branch Flügge
wavefunction unconditionally avoids all poles, solves the stationary Schrödinger equation on
$(0, \infty)$, lies in $L^2(0, \infty)$, and is nonzero on $(0, \infty)$. -/
theorem singularSchrodingerOp_eigenfun_regular (qPlus : Bool) (β : ℝ) (n : ℕ) :
    let q : ℝ := if qPlus then 1 else -1
    let E : ℝ := singularIsoEnergy qPlus true β n
    let ψ : ℝ → ℂ := fluggeSolution true 1 (2 * β - q - E) (β ^ 2 + q * β)
    (∀ x > 0, singularSchrodingerOp 1 β qPlus ψ x = (E : ℂ) * ψ x) ∧
      MemLp ψ 2 (volume.restrict (Ioi 0)) ∧
      ∃ x > 0, ψ x ≠ 0 := by
  intro q E ψ
  have hquant : fluggeKummerA true 1 (2 * β - q - E) (β ^ 2 + q * β) = -(n : ℝ) :=
    (singularIsoEnergy_iff_quantization qPlus true β E n).mp rfl
  have hmem := memLp_fluggeSolution_of_terminating (plus := true) (a := 1) (b := 2 * β - q - E)
    (c := β ^ 2 + q * β) (n := n) (by norm_num) (neg_half_lt_fluggeExponent_true _) hquant
    (fluggeKummerB_true_add_nat_ne_zero _)
  refine ⟨fun x hx ↦ singularSchrodingerOp_eigenfun qPlus true β n
    (fluggeKummerB_true_add_nat_ne_zero _) hx, hmem.1, hmem.2⟩

/-- General-$\hbar$ two-branch energy spectrum of `singularSchrodingerOp`:
$\mathcal{E}_{q,\pm}(\hbar, \beta, n) = 4\hbar n + 2(\beta + \hbar) - q \pm
\sqrt{\hbar^2 + 4(\beta^2 + q\beta)}$, reducing to `singularIsoEnergy` at $\hbar = 1$. -/
noncomputable def singularIsoEnergyHbar (qPlus branchPlus : Bool) (ℏ β : ℝ) (n : ℕ) : ℝ :=
  4 * ℏ * (n : ℝ) + 2 * (β + ℏ) - (if qPlus then 1 else -1) +
    (if branchPlus then 1 else -1) *
      Real.sqrt (ℏ ^ 2 + 4 * (β ^ 2 + (if qPlus then 1 else -1) * β))

/-- Definitional expansion of `singularIsoEnergyHbar`. -/
lemma singularIsoEnergyHbar_def (qPlus branchPlus : Bool) (ℏ β : ℝ) :
    singularIsoEnergyHbar qPlus branchPlus ℏ β = fun n : ℕ ↦
      4 * ℏ * (n : ℝ) + 2 * (β + ℏ) - (if qPlus then 1 else -1) +
        (if branchPlus then 1 else -1) *
          Real.sqrt (ℏ ^ 2 + 4 * (β ^ 2 + (if qPlus then 1 else -1) * β)) := (rfl)

/-- Pointwise evaluation of `singularIsoEnergyHbar`. -/
@[simp, grind =] lemma singularIsoEnergyHbar_apply (qPlus branchPlus : Bool) (ℏ β : ℝ) (n : ℕ) :
    singularIsoEnergyHbar qPlus branchPlus ℏ β n =
      4 * ℏ * (n : ℝ) + 2 * (β + ℏ) - (if qPlus then 1 else -1) +
        (if branchPlus then 1 else -1) *
          Real.sqrt (ℏ ^ 2 + 4 * (β ^ 2 + (if qPlus then 1 else -1) * β)) := (rfl)

/-- Specialization of `singularIsoEnergyHbar` to $\hbar = 1$ recovers `singularIsoEnergy`. -/
lemma singularIsoEnergyHbar_one (qPlus branchPlus : Bool) (β : ℝ) (n : ℕ) :
    singularIsoEnergyHbar qPlus branchPlus 1 β n = singularIsoEnergy qPlus branchPlus β n := by
  simp [singularIsoEnergyHbar_apply, singularIsoEnergy_apply]

/-- Equivalence between `singularIsoEnergyHbar` and the Flügge quantization condition $A = -n$
with general-$\hbar$ parameters $a = 1/\hbar$, $b = (2\beta - q - E)/\hbar^2$, and
$c = (\beta^2 + q\beta)/\hbar^2$ for $\hbar > 0$. -/
theorem singularIsoEnergyHbar_iff_quantization (qPlus branchPlus : Bool) {ℏ : ℝ} (hℏ : 0 < ℏ)
    (β E : ℝ) (n : ℕ) :
    E = singularIsoEnergyHbar qPlus branchPlus ℏ β n ↔
      fluggeKummerA branchPlus (1 / ℏ)
        ((2 * β - (if qPlus then 1 else -1) - E) / ℏ ^ 2)
        ((β ^ 2 + (if qPlus then 1 else -1) * β) / ℏ ^ 2) = -(n : ℝ) := by
  set q : ℝ := if qPlus then 1 else -1
  set c₀ : ℝ := β ^ 2 + q * β
  have hrad : 2 * ℏ * fluggeParamS (c₀ / ℏ ^ 2) = Real.sqrt (ℏ ^ 2 + 4 * c₀) := by
    have h2ℏ : 2 * ℏ = Real.sqrt ((2 * ℏ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [fluggeParamS_apply, h2ℏ, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [hℏ.ne']; ring
  have hmul : 4 * ℏ * fluggeKummerA branchPlus (1 / ℏ) ((2 * β - q - E) / ℏ ^ 2) (c₀ / ℏ ^ 2) =
      (2 * β - q - E) + 2 * ℏ + (if branchPlus then 1 else -1) * Real.sqrt (ℏ ^ 2 + 4 * c₀) := by
    rw [fluggeKummerA_apply, ← hrad]
    cases branchPlus <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp [hℏ.ne'] <;> ring
  rw [singularIsoEnergyHbar_apply]
  constructor
  · intro hE
    apply mul_left_cancel₀ (show (4 * ℏ : ℝ) ≠ 0 by positivity)
    rw [hmul, hE]; ring
  · intro hA
    have h4 := congrArg (fun t ↦ 4 * ℏ * t) hA
    rw [hmul] at h4; linarith

/-- General-$\hbar$ eigenfunction theorem for `singularSchrodingerOp` ($\hbar > 0$,
$-\hbar^2/4 \le \beta^2 + q\beta$): the rescaled Flügge wavefunction with $a = 1/\hbar$,
$b = (2\beta - q - E)/\hbar^2$, $c = (\beta^2 + q\beta)/\hbar^2$ satisfies
$-\hbar^2 \psi''(x) + V_q(x)\psi(x) = \mathcal{E}_{q,\pm}(\hbar, \beta, n)\psi(x)$ for $x > 0$. -/
theorem singularSchrodingerOp_eigenfun_hbar (qPlus branchPlus : Bool) {ℏ : ℝ} (hℏ : 0 < ℏ)
    (β : ℝ) (n : ℕ) (hdisc : -(ℏ ^ 2 / 4) ≤ β ^ 2 + (if qPlus then 1 else -1) * β)
    (hb_pole : ∀ m : ℕ, (fluggeKummerB branchPlus
      ((β ^ 2 + (if qPlus then 1 else -1) * β) / ℏ ^ 2) : ℂ) + m ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    let q : ℝ := if qPlus then 1 else -1
    let E : ℝ := singularIsoEnergyHbar qPlus branchPlus ℏ β n
    let ψ : ℝ → ℂ := fluggeSolution branchPlus (1 / ℏ) ((2 * β - q - E) / ℏ ^ 2)
      ((β ^ 2 + q * β) / ℏ ^ 2)
    singularSchrodingerOp ℏ β qPlus ψ x = (E : ℂ) * ψ x := by
  intro q E ψ
  have hc : -1 / 4 ≤ (β ^ 2 + q * β) / ℏ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hℏ)]; linarith
  have hode := fluggeSolution_ode (plus := branchPlus) (a := 1 / ℏ)
    (b := (2 * β - q - E) / ℏ ^ 2) (c := (β ^ 2 + q * β) / ℏ ^ 2) (by positivity) hc hb_pole hx
  have hpot : ((1 / ℏ) ^ 2 * x ^ 4 + (2 * β - q - E) / ℏ ^ 2 * x ^ 2 +
      (β ^ 2 + q * β) / ℏ ^ 2) / x ^ 2 = (singularIsoPot qPlus β x - E) / ℏ ^ 2 := by
    rw [singularIsoPot_apply]
    change ((1 / ℏ) ^ 2 * x ^ 4 + (2 * β - q - E) / ℏ ^ 2 * x ^ 2 +
      (β ^ 2 + q * β) / ℏ ^ 2) / x ^ 2 = ((2 * β - q) + x ^ 2 + (β ^ 2 + q * β) / x ^ 2 - E) / ℏ ^ 2
    field_simp [hx.ne', hℏ.ne']; ring
  rw [hpot] at hode
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  rw [singularSchrodingerOp_apply]
  have hmul := congrArg (fun z : ℂ ↦ -((ℏ ^ 2 : ℝ) : ℂ) * z) hode
  push_cast at hmul ⊢
  have hsimp : -((ℏ : ℂ) ^ 2) * (((singularIsoPot qPlus β x : ℂ) - (E : ℂ)) / (ℏ : ℂ) ^ 2) =
      -((singularIsoPot qPlus β x : ℂ) - (E : ℂ)) := by field_simp [hℏC]
  linear_combination hmul + ψ x * hsimp

/-- General-$\hbar$ regular $L^2(0, \infty)$ eigenfunction theorem (`branchPlus = true`): for
every $\hbar > 0$, $\beta \in \mathbb{R}$, $n \in \mathbb{N}$, and $q \in \{+1, -1\}$ with
$-\hbar^2/4 \le \beta^2 + q\beta$, the positive-branch rescaled Flügge state solves the
Schrödinger equation on $(0, \infty)$, lies in $L^2(0, \infty)$, and is nonzero on $(0, \infty)$. -/
theorem singularSchrodingerOp_eigenfun_regular_hbar (qPlus : Bool) {ℏ : ℝ} (hℏ : 0 < ℏ)
    (β : ℝ) (n : ℕ) (hdisc : -(ℏ ^ 2 / 4) ≤ β ^ 2 + (if qPlus then 1 else -1) * β) :
    let q : ℝ := if qPlus then 1 else -1
    let E : ℝ := singularIsoEnergyHbar qPlus true ℏ β n
    let ψ : ℝ → ℂ := fluggeSolution true (1 / ℏ) ((2 * β - q - E) / ℏ ^ 2)
      ((β ^ 2 + q * β) / ℏ ^ 2)
    (∀ x > 0, singularSchrodingerOp ℏ β qPlus ψ x = (E : ℂ) * ψ x) ∧
      MemLp ψ 2 (volume.restrict (Ioi 0)) ∧ ∃ x > 0, ψ x ≠ 0 := by
  intro q E ψ
  have hquant := (singularIsoEnergyHbar_iff_quantization qPlus true hℏ β E n).mp rfl
  have hmem := memLp_fluggeSolution_of_terminating (plus := true) (a := 1 / ℏ)
    (b := (2 * β - q - E) / ℏ ^ 2) (c := (β ^ 2 + q * β) / ℏ ^ 2) (n := n)
    (by positivity) (neg_half_lt_fluggeExponent_true _) hquant
    (fluggeKummerB_true_add_nat_ne_zero _)
  exact ⟨fun x hx ↦ singularSchrodingerOp_eigenfun_hbar qPlus true hℏ β n hdisc
    (fluggeKummerB_true_add_nat_ne_zero _) hx, hmem.1, hmem.2⟩

/-- **Unit-specialization ($\hbar = 1$) discrepancy between the singular Schrödinger equation and
its Flügge parameter map**: at $\beta = 0, q = +1, n = 0$, the $a = 1$ Flügge state
$\psi_1$ solves `singularSchrodingerOp 1 0 true` with eigenvalue $E_1 = 2$, but at $\hbar = 2$
it fails (`singularSchrodingerOp 2 0 true ψ₁ 1 ≠ 2 * ψ₁ 1`), whereas the general-$\hbar$
Flügge state with $a = 1/2$ solves `singularSchrodingerOp 2 0 true` with eigenvalue $E_2 = 5$. -/
theorem erratum_singularSchrodingerOp_hbar_one :
    let E₁ : ℝ := singularIsoEnergy true true 0 0
    let ψ₁ : ℝ → ℂ := fluggeSolution true 1 (2 * 0 - 1 - E₁) (0 ^ 2 + 1 * 0)
    let E₂ : ℝ := singularIsoEnergyHbar true true 2 0 0
    let ψ₂ : ℝ → ℂ := fluggeSolution true (1 / 2) ((2 * 0 - 1 - E₂) / 2 ^ 2)
      ((0 ^ 2 + 1 * 0) / 2 ^ 2)
    (∀ x > 0, singularSchrodingerOp 1 0 true ψ₁ x = (E₁ : ℂ) * ψ₁ x) ∧
      singularSchrodingerOp 2 0 true ψ₁ 1 ≠ (E₁ : ℂ) * ψ₁ 1 ∧
      E₂ = 5 ∧
      ∀ x > 0, singularSchrodingerOp 2 0 true ψ₂ x = (E₂ : ℂ) * ψ₂ x := by
  intro E₁ ψ₁ E₂ ψ₂
  have h1 := (singularSchrodingerOp_eigenfun_regular true 0 0).1
  have hE₁ : E₁ = 2 := by simp [E₁, singularIsoEnergy_apply]
  have hE₂ : E₂ = 5 := by
    simp only [E₂, singularIsoEnergyHbar_apply, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add]
    rw [show (2 : ℝ) ^ 2 + 4 * ((0 : ℝ) ^ 2 + 0) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h2 := (singularSchrodingerOp_eigenfun_regular_hbar true two_pos 0 0 (by norm_num)).1
  refine ⟨h1, ?_, hE₂, h2⟩
  have h1_at1 := h1 1 zero_lt_one
  have hV1 : singularIsoPot true 0 1 = 0 := by simp [singularIsoPot_apply]
  have hψ1_ne : ψ₁ 1 ≠ 0 := by
    have hA : fluggeKummerA true 1 (2 * 0 - 1 - E₁) (0 ^ 2 + 1 * 0) = 0 := by
      rw [hE₁, fluggeKummerA_apply, fluggeParamS_apply]
      rw [show (1 / 4 : ℝ) + (0 ^ 2 + 1 * 0) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    dsimp only [ψ₁]
    rw [fluggeSolution_apply, hA, Complex.ofReal_zero, Complex.kummerM_zero_left, mul_one]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  intro hbad
  have h1_eq : singularSchrodingerOp 1 0 true ψ₁ 1 = (E₁ : ℂ) * ψ₁ 1 := h1_at1
  simp only [singularSchrodingerOp_apply, hV1, Complex.ofReal_zero, zero_mul, add_zero,
    hE₁] at h1_eq hbad
  push_cast at h1_eq hbad
  have h6 : (6 : ℂ) * ψ₁ 1 = 0 := by linear_combination hbad - 4 * h1_eq
  exact mul_ne_zero (by norm_num : (6 : ℂ) ≠ 0) hψ1_ne h6

/-- Exact isospectrality of the singular partner potentials on the regular $L^2(0, \infty)$ branch
for $\beta \ge \frac{1}{2}$: both partners share the identical spectrum
$\mathcal{E}_{\pm,+}(\beta, n) = 4n + 4\beta + 2$. -/
theorem singularIsoEnergy_isospectral_of_half_le {β : ℝ} (hβ : 1 / 2 ≤ β) (n : ℕ) :
    singularIsoEnergy true true β n = 4 * (n : ℝ) + 4 * β + 2 ∧
      singularIsoEnergy false true β n = 4 * (n : ℝ) + 4 * β + 2 := by
  constructor
  · rw [singularIsoEnergy_apply]
    simp only [↓reduceIte, one_mul]
    rw [show 1 + 4 * (β ^ 2 + β) = (2 * β + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring
  · rw [singularIsoEnergy_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [show 1 + 4 * (β ^ 2 + -1 * β) = (2 * β - 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring

/-- Literal combined energy expression printed in the source paper:
$\mathcal{E}_{\mathrm{src}}(q, \beta, n) = 4n + 2(\beta + 1) - q(\sqrt{1 + 4(\beta^2 + q\beta)}
- 1)$. -/
noncomputable def sourceSingularIsoEnergy (qPlus : Bool) (β : ℝ) (n : ℕ) : ℝ :=
  4 * (n : ℝ) + 2 * (β + 1) -
    (if qPlus then 1 else -1) *
      (Real.sqrt (1 + 4 * (β ^ 2 + (if qPlus then 1 else -1) * β)) - 1)

/-- Definitional expansion of `sourceSingularIsoEnergy`. -/
lemma sourceSingularIsoEnergy_def (qPlus : Bool) (β : ℝ) :
    sourceSingularIsoEnergy qPlus β = fun n : ℕ ↦
      4 * (n : ℝ) + 2 * (β + 1) -
        (if qPlus then 1 else -1) *
          (Real.sqrt (1 + 4 * (β ^ 2 + (if qPlus then 1 else -1) * β)) - 1) := (rfl)

/-- Pointwise evaluation of `sourceSingularIsoEnergy`. -/
@[simp, grind =] lemma sourceSingularIsoEnergy_apply (qPlus : Bool) (β : ℝ) (n : ℕ) :
    sourceSingularIsoEnergy qPlus β n =
      4 * (n : ℝ) + 2 * (β + 1) -
        (if qPlus then 1 else -1) *
          (Real.sqrt (1 + 4 * (β ^ 2 + (if qPlus then 1 else -1) * β)) - 1) := (rfl)

/-- **Discrepancy in the printed singular-isochronous eigenvalue formula**:
at $\beta = 0, q = +1, n = 0$, `sourceSingularIsoEnergy` evaluates to $2 \ne 0$, disagreeing
with the paper's own $\mathcal{E}_+ = 4n$ specialization; at $\beta = 1, q = +1, n = 0$, it
evaluates to $2$, whereas the Flügge quantization condition gives $6$ (regular branch) and $0$
(singular branch), so the printed expression satisfies the quantization condition for neither
branch sign. -/
theorem erratum_singularIsoEnergy_eq514 :
    sourceSingularIsoEnergy true 0 0 = 2 ∧
      singularIsoEnergy true false 0 0 = 0 ∧
      sourceSingularIsoEnergy true 0 0 ≠ singularIsoEnergy true false 0 0 ∧
      sourceSingularIsoEnergy true 1 0 = 2 ∧
      singularIsoEnergy true true 1 0 = 6 ∧
      singularIsoEnergy true false 1 0 = 0 ∧
      ∀ branchPlus : Bool,
        fluggeKummerA branchPlus 1 (2 * 1 - 1 - sourceSingularIsoEnergy true 1 0)
          (1 ^ 2 + 1 * 1) ≠ -(0 : ℝ) := by
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsrc0 : sourceSingularIsoEnergy true 0 0 = 2 := by
    rw [sourceSingularIsoEnergy_apply]; norm_num
  have hrep0 : singularIsoEnergy true false 0 0 = 0 := by
    rw [singularIsoEnergy_apply]; norm_num
  have hsrc1 : sourceSingularIsoEnergy true 1 0 = 2 := by
    rw [sourceSingularIsoEnergy_apply]
    simp only [↓reduceIte, Nat.cast_zero]
    rw [show 1 + 4 * ((1 : ℝ) ^ 2 + 1 * 1) = 9 by norm_num, hsqrt9]
    norm_num
  have hrep1t : singularIsoEnergy true true 1 0 = 6 := by
    rw [singularIsoEnergy_apply]
    simp only [↓reduceIte, Nat.cast_zero]
    rw [show 1 + 4 * ((1 : ℝ) ^ 2 + 1 * 1) = 9 by norm_num, hsqrt9]
    norm_num
  have hrep1f : singularIsoEnergy true false 1 0 = 0 := by
    rw [singularIsoEnergy_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
    rw [show 1 + 4 * ((1 : ℝ) ^ 2 + 1 * 1) = 9 by norm_num, hsqrt9]
    norm_num
  refine ⟨hsrc0, hrep0, by linarith, hsrc1, hrep1t, hrep1f, ?_⟩
  intro branchPlus hq
  have heq := (singularIsoEnergy_iff_quantization true branchPlus 1
    (sourceSingularIsoEnergy true 1 0) 0).mpr (by simpa using hq)
  cases branchPlus <;> linarith

/-- Harmonic-oscillator specialization at $\beta = 0$: partner potentials $V_\pm(x) = x^2 \mp 1$
and complete two-branch spectra $\mathcal{E}_{+,-} = 4n$, $\mathcal{E}_{-,-} = 4n + 2$,
$\mathcal{E}_{+,+} = 4n + 2$, and $\mathcal{E}_{-,+} = 4n + 4$. -/
theorem singularIso_beta_zero (x : ℝ) (n : ℕ) :
    singularIsoPot true 0 x = x ^ 2 - 1 ∧
      singularIsoPot false 0 x = x ^ 2 + 1 ∧
      singularIsoEnergy true false 0 n = 4 * (n : ℝ) ∧
      singularIsoEnergy false false 0 n = 4 * (n : ℝ) + 2 ∧
      singularIsoEnergy true true 0 n = 4 * (n : ℝ) + 2 ∧
      singularIsoEnergy false true 0 n = 4 * (n : ℝ) + 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [singularIsoPot_apply]; ring
  · simp [singularIsoPot_apply]; ring
  · rw [singularIsoEnergy_apply]; norm_num; ring
  · rw [singularIsoEnergy_apply]; norm_num
  · rw [singularIsoEnergy_apply]; norm_num
  · rw [singularIsoEnergy_apply]; norm_num; ring

/-- Singular superpotential specialization at $\beta = -1$ ($W(x) = x - 1/x$):
$V_+(x) = x^2 - 3$ with spectra $4n - 2$ (even branch) and $4n$ (odd/Dirichlet branch), and
$V_-(x) = x^2 + 2/x^2 - 1$ with spectra $4n + 4$ (regular $L^2(0, \infty)$ branch) and
$4n - 2$ (singular branch). -/
theorem singularIso_beta_neg_one (x : ℝ) (n : ℕ) :
    singularIsoPot true (-1) x = x ^ 2 - 3 ∧
      singularIsoPot false (-1) x = x ^ 2 + 2 / x ^ 2 - 1 ∧
      singularIsoEnergy true false (-1) n = 4 * (n : ℝ) - 2 ∧
      singularIsoEnergy true true (-1) n = 4 * (n : ℝ) ∧
      singularIsoEnergy false true (-1) n = 4 * (n : ℝ) + 4 ∧
      singularIsoEnergy false false (-1) n = 4 * (n : ℝ) - 2 := by
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [singularIsoPot_apply]; ring
  · simp [singularIsoPot_apply]; ring
  · rw [singularIsoEnergy_apply]; norm_num; ring
  · rw [singularIsoEnergy_apply]; norm_num
  · rw [singularIsoEnergy_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show 1 + 4 * ((-1 : ℝ) ^ 2 + -1 * -1) = 9 by norm_num, hsqrt9]
    ring
  · rw [singularIsoEnergy_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show 1 + 4 * ((-1 : ℝ) ^ 2 + -1 * -1) = 9 by norm_num, hsqrt9]
    ring

/-- Explicit Dirichlet ground-state wavefunction $x e^{-x^2/2}$ of $V_+(x) = x^2 - 3$ at
$\beta = -1$, $n = 0$, $\mathcal{E} = 0$. -/
theorem fluggeSolution_beta_neg_one_plus_ground (x : ℝ) :
    fluggeSolution true 1 (-3) 0 x = ((x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
  have hs : fluggeParamS 0 = 1 / 2 := by
    rw [fluggeParamS_apply, show (1 / 4 : ℝ) + 0 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hA : fluggeKummerA true 1 (-3) 0 = 0 := by rw [fluggeKummerA_apply, hs]; norm_num
  have hα : fluggeExponent true 0 = 1 := by rw [fluggeExponent_apply, hs]; norm_num
  rw [fluggeSolution_apply, hA, hα, Complex.ofReal_zero, Complex.kummerM_zero_left, mul_one]
  simp [Real.rpow_one]

/-- Explicit regular $L^2(0, \infty)$ ground-state wavefunction $x^2 e^{-x^2/2}$ of
$V_-(x) = x^2 + 2/x^2 - 1$ at $\beta = -1$, $n = 0$, $\mathcal{E} = 4$. -/
theorem fluggeSolution_beta_neg_one_minus_ground (x : ℝ) :
    fluggeSolution true 1 (-5) 2 x = ((x ^ 2 * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
  have hs : fluggeParamS 2 = 3 / 2 := by
    rw [fluggeParamS_apply, show (1 / 4 : ℝ) + 2 = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hA : fluggeKummerA true 1 (-5) 2 = 0 := by rw [fluggeKummerA_apply, hs]; norm_num
  have hα : fluggeExponent true 2 = 2 := by rw [fluggeExponent_apply, hs]; norm_num
  rw [fluggeSolution_apply, hA, hα, Complex.ofReal_zero, Complex.kummerM_zero_left, mul_one]
  have hx2 : x ^ (2 : ℝ) = x ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp [hx2]

/-- Strict pointwise lower bound $V_-(x) = x^2 + 2/x^2 - 1 \ge 2\sqrt{2} - 1 > 0$ on
$(0, \infty)$ at $\beta = -1$. -/
theorem singularIsoPot_beta_neg_one_minus_ge {x : ℝ} (hx : 0 < x) :
    2 * Real.sqrt 2 - 1 ≤ singularIsoPot false (-1) x ∧ 0 < 2 * Real.sqrt 2 - 1 := by
  have hpos : 0 < 2 * Real.sqrt 2 - 1 := by
    have hlt : (1 : ℝ) < 2 * Real.sqrt 2 := by
      have hsq : (1 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  refine ⟨?_, hpos⟩
  rw [(singularIso_beta_neg_one x 0).2.1]
  have hsq : 0 ≤ (x - Real.sqrt 2 / x) ^ 2 := sq_nonneg _
  have hident :
      x ^ 2 + 2 / x ^ 2 - 1 - (2 * Real.sqrt 2 - 1) = (x - Real.sqrt 2 / x) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hx.ne']
    nlinarith [h2]
  linarith

/-- Neither sign branch of `singularIsoEnergy` produces $\mathcal{E} = 0$ for $V_-$ at
$\beta = -1$. -/
theorem singularIsoEnergy_beta_neg_one_minus_ne_zero (n : ℕ) (b : Bool) :
    singularIsoEnergy false b (-1) n ≠ 0 := by
  have h := singularIso_beta_neg_one 1 n
  cases b
  · rw [h.2.2.2.2.2]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
  · rw [h.2.2.2.2.1]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- Direct Rayleigh-quotient spectral lower bound for $V_-(x) = x^2 + 2/x^2 - 1$ on $(0, \infty)$:
every nontrivial real $C^2$ eigenfunction with finite kinetic, potential, and $L^2$ norms and
vanishing boundary flux $\psi(x)\psi'(x) \to 0$ at $0^+$ and $+\infty$ satisfies
$E \ge 2\sqrt{2} - 1 > 0$, hence $E \ne 0$. -/
theorem singularIso_beta_neg_one_minus_energy_ge {ψ : ℝ → ℝ} {E : ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (heig : ∀ x > 0, -deriv (deriv ψ) x + singularIsoPot false (-1) x * ψ x = E * ψ x)
    (hnorm_pos : 0 < ∫ x in Ioi (0 : ℝ), ψ x ^ 2)
    (hint_sq : IntegrableOn (fun x ↦ ψ x ^ 2) (Ioi 0))
    (hint_deriv : IntegrableOn (fun x ↦ deriv ψ x ^ 2) (Ioi 0))
    (hint_pot : IntegrableOn (fun x ↦ singularIsoPot false (-1) x * ψ x ^ 2) (Ioi 0))
    (hbc0 : Tendsto (fun x ↦ ψ x * deriv ψ x) (𝓝[>] 0) (𝓝 0))
    (hbcInf : Tendsto (fun x ↦ ψ x * deriv ψ x) atTop (𝓝 0)) :
    2 * Real.sqrt 2 - 1 ≤ E ∧ E ≠ 0 := by
  let g : ℝ → ℝ :=
    fun x ↦ deriv ψ x ^ 2 + singularIsoPot false (-1) x * ψ x ^ 2 - E * ψ x ^ 2
  have hg_int : IntegrableOn g (Ioi 0) :=
    (hint_deriv.add hint_pot).sub (hint_sq.const_mul E)
  have hψ_diff : ∀ x : ℝ, HasDerivAt ψ (deriv ψ x) x :=
    fun x ↦ (hψ.differentiable (by norm_num) x).hasDerivAt
  have hψ'_diff : ∀ x : ℝ, HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := by
    intro x
    have hc1 : ContDiff ℝ 1 (deriv ψ) := by
      simpa using (contDiff_succ_iff_deriv.mp hψ).2.2
    exact (hc1.differentiable (by norm_num) x).hasDerivAt
  have hF_deriv : ∀ x > 0, HasDerivAt (fun t ↦ ψ t * deriv ψ t) (g x) x := by
    intro x hx
    have hprod := (hψ_diff x).mul (hψ'_diff x)
    convert hprod using 1
    have hmul := congrArg (fun r ↦ r * ψ x) (heig x hx)
    simp only [g]
    linarith
  have hIoi_eq : ∀ a > 0, ∫ x in Ioi a, g x = -(ψ a * deriv ψ a) := by
    intro a ha
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := a) (f := fun t ↦ ψ t * deriv ψ t) (f' := g) (m := 0)
      (fun x hx ↦ hF_deriv x (lt_of_lt_of_le ha hx))
      (hg_int.mono_set (Ioi_subset_Ioi ha.le))
      hbcInf
    simpa using hftc
  have hg_zero : ∫ x in Ioi (0 : ℝ), g x = 0 := by
    have hcov : AECover (volume.restrict (Ioi (0 : ℝ))) (𝓝[>] (0 : ℝ)) (fun a ↦ Ioi a) :=
      aecover_Ioi_of_Ioi (μ := volume) (A := (0 : ℝ)) (l := 𝓝[>] (0 : ℝ))
        continuousWithinAt_id
    refine hcov.integral_eq_of_tendsto 0 hg_int ?_
    have hlim : Tendsto (fun a ↦ -(ψ a * deriv ψ a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hbc0.neg
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ha.le)]
    exact (hIoi_eq a ha).symm
  have hsplit :
      ∫ x in Ioi (0 : ℝ), g x =
        (∫ x in Ioi (0 : ℝ), deriv ψ x ^ 2) +
          (∫ x in Ioi (0 : ℝ), singularIsoPot false (-1) x * ψ x ^ 2) -
          E * ∫ x in Ioi (0 : ℝ), ψ x ^ 2 := by
    have hadd_int :
        Integrable (fun x ↦ deriv ψ x ^ 2 + singularIsoPot false (-1) x * ψ x ^ 2)
          (volume.restrict (Ioi 0)) :=
      Integrable.add hint_deriv hint_pot
    have hsub := integral_sub hadd_int (hint_sq.const_mul E)
    have hadd := integral_add hint_deriv hint_pot
    rw [show ∫ x in Ioi (0 : ℝ), g x =
        ∫ x in Ioi (0 : ℝ),
          ((deriv ψ x ^ 2 + singularIsoPot false (-1) x * ψ x ^ 2) - E * ψ x ^ 2) from rfl,
      hsub, hadd, integral_const_mul]
  have hderiv_nonneg : 0 ≤ ∫ x in Ioi (0 : ℝ), deriv ψ x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ sq_nonneg _
  have hpot_ge :
      (2 * Real.sqrt 2 - 1) * ∫ x in Ioi (0 : ℝ), ψ x ^ 2 ≤
        ∫ x in Ioi (0 : ℝ), singularIsoPot false (-1) x * ψ x ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_sq.const_mul _) hint_pot measurableSet_Ioi fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right (singularIsoPot_beta_neg_one_minus_ge hx).1 (sq_nonneg _)
  have hmul_le :
      (2 * Real.sqrt 2 - 1) * ∫ x in Ioi (0 : ℝ), ψ x ^ 2 ≤
        E * ∫ x in Ioi (0 : ℝ), ψ x ^ 2 := by
    linarith [hg_zero, hsplit, hderiv_nonneg, hpot_ge]
  have hE_ge : 2 * Real.sqrt 2 - 1 ≤ E := le_of_mul_le_mul_right hmul_le hnorm_pos
  have hpos := (singularIsoPot_beta_neg_one_minus_ge (x := 1) zero_lt_one).2
  exact ⟨hE_ge, by linarith⟩

/-- **Discrepancy in the $\beta = -1$ partner spectrum for $V_-$**:
(1) $V_-(x) = x^2 + 2/x^2 - 1 \ge 2\sqrt{2} - 1 > 0$ on $(0, \infty)$;
(2) neither branch of the Flügge quantization spectrum yields $\mathcal{E} = 0$;
(3) any nontrivial $C^2$ eigenfunction on $(0, \infty)$ with finite kinetic, potential, and $L^2$
norms and vanishing boundary flux satisfies $E \ge 2\sqrt{2} - 1 > 0$, ruling out
$\mathcal{E} = 0$ (the $n = 0$ level of the printed $\mathcal{E}_- = 4n$). -/
theorem erratum_singularIso_beta_neg_one_minus :
    (∀ x > 0, 2 * Real.sqrt 2 - 1 ≤ singularIsoPot false (-1) x) ∧
      0 < 2 * Real.sqrt 2 - 1 ∧
      (∀ (n : ℕ) (b : Bool), singularIsoEnergy false b (-1) n ≠ 0) ∧
      ∀ (ψ : ℝ → ℝ) (E : ℝ),
        ContDiff ℝ 2 ψ →
        (∀ x > 0, -deriv (deriv ψ) x + singularIsoPot false (-1) x * ψ x = E * ψ x) →
        (0 < ∫ x in Ioi (0 : ℝ), ψ x ^ 2) →
        IntegrableOn (fun x ↦ ψ x ^ 2) (Ioi 0) →
        IntegrableOn (fun x ↦ deriv ψ x ^ 2) (Ioi 0) →
        IntegrableOn (fun x ↦ singularIsoPot false (-1) x * ψ x ^ 2) (Ioi 0) →
        Tendsto (fun x ↦ ψ x * deriv ψ x) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun x ↦ ψ x * deriv ψ x) atTop (𝓝 0) →
        2 * Real.sqrt 2 - 1 ≤ E ∧ E ≠ 0 := by
  refine ⟨fun x hx ↦ (singularIsoPot_beta_neg_one_minus_ge hx).1,
    (singularIsoPot_beta_neg_one_minus_ge (x := 1) zero_lt_one).2,
    singularIsoEnergy_beta_neg_one_minus_ne_zero,
    fun ψ E hψ heig hpos hsq hder hpot h0 hinf ↦
      singularIso_beta_neg_one_minus_energy_ge hψ heig hpos hsq hder hpot h0 hinf⟩

end SchrodingerSpectrum

end Papers.arxiv_2101_03922
