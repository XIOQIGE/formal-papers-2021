module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, Jeffrey W. Banks, William D.
   Henshaw, Alexander V. Kildishev, Gregor Kovačič, Ludmila J. Prokopeva, Donald W. Schwendeman,
   "High-order accurate schemes for Maxwell's equations with nonlinear active media and material
   interfaces", arXiv:2108.09519, https://arxiv.org/abs/2108.09519, DOI:
   https://doi.org/10.1016/j.jcp.2022.111051. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09519.GoverningEquations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Second-Order and Fourth-Order HIME Time-Stepping Schemes

Formalization of the discrete temporal divided-difference operators, the second-order accurate
three-level scheme (Section 3.2.1, Appendix A), the fourth-order accurate hierarchical
modified equation (HIME) predictor–corrector scheme (Section 3.2.2, Appendix A, Appendix C),
and the decoupling theorems showing that all variables $(\mathbf{P}^{n+1},
\mathbf{E}^{n+1}, N^{n+1})$ update explicitly in sequence without nonlinear solves.

## Main declarations

* `Papers.arxiv_2108_09519.fwdDiffT`, `Papers.arxiv_2108_09519.bwdDiffT`,
  `Papers.arxiv_2108_09519.centDiffT`, `Papers.arxiv_2108_09519.secondDiffT`: discrete
  forward, backward, central, and second temporal divided-difference operators.
* `Papers.arxiv_2108_09519.secondDiffT_eq`: algebraic identity
  $D_{+t}D_{-t} W^n = (W^{n+1} - 2 W^n + W^{n-1}) / \Delta t^2$.
* `Papers.arxiv_2108_09519.SecondOrderTimeStepState`,
  `Papers.arxiv_2108_09519.secondOrderScheme_iff_explicitUpdate`,
  `Papers.arxiv_2108_09519.secondOrder_fictitious_Ptt`: second-order Maxwell–MLA scheme,
  sequential explicit update equivalence, and Section 3.3.1 fictitious-step `EP-decoupling`
  identity.
* `Papers.arxiv_2108_09519.FourthOrderHIMEStep`,
  `Papers.arxiv_2108_09519.fourthOrderRedCancellation`,
  `Papers.arxiv_2108_09519.fourthOrderScheme_iff_explicitUpdate`: fourth-order HIME scheme,
  cancellation of $(D_{+t}D_{-t})^2 \mathbf{P}^n$ terms, and sequential explicit update
  equivalence.

## Source correspondence

* Section 3 (`tex/scheme.tex`, Equations (3.2)–(3.3))
* Section 3.2.1 (`tex/secondOrderScheme.tex`)
* Section 3.2.2 (`tex/fourthOrderScheme.tex`)
* Appendix C (`tex/fourthOrderSupplemental.tex`)
* Appendix A (`tex/algorithm.tex`)

## Formalization notes

* The fictitious-step `EP-decoupling` formula in Section 3.3.1 (`tex/interface.tex`, lines 55–59)
  omits the $\Delta t^{-4}$ prefactor before the sum over $m = 1, \dots, \mathcal{N}_p$.
  `secondOrder_fictitious_Ptt` proves the dimensionally consistent identity with
  `(dt ^ 4)⁻¹`, and `paper_eqn_Ptt2_false` (`ExamplesAndCounterexamples.lean`) witnesses the
  discrepancy.
-/

public section

namespace Papers.arxiv_2108_09519

section TemporalDifferences

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Forward temporal divided difference $D_{+t} W^n = (W^{n+1} - W^n) / \Delta t$
(`tex/secondOrderScheme.tex`, line 10). -/
noncomputable def fwdDiffT (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  dt⁻¹ • (W (n + 1) - W n)

/-- Backward temporal divided difference $D_{-t} W^n = (W^n - W^{n-1}) / \Delta t$
(`tex/secondOrderScheme.tex`, line 11). -/
noncomputable def bwdDiffT (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  dt⁻¹ • (W n - W (n - 1))

/-- Central temporal divided difference $D_{0t} W^n = (W^{n+1} - W^{n-1}) / (2 \Delta t)$
(`tex/secondOrderScheme.tex`, line 12). -/
noncomputable def centDiffT (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  (2 * dt)⁻¹ • (W (n + 1) - W (n - 1))

/-- Second temporal divided difference $D_{+t} D_{-t} W^n$ (`tex/secondOrderScheme.tex`,
line 19). -/
noncomputable def secondDiffT (dt : ℝ) (W : ℤ → V) (n : ℤ) : V :=
  fwdDiffT dt (bwdDiffT dt W) n

/-- Expansion of the second temporal divided difference:
$D_{+t} D_{-t} W^n = \Delta t^{-2} (W^{n+1} - 2 W^n + W^{n-1})$. -/
theorem secondDiffT_eq (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    secondDiffT dt W n = (dt ^ 2)⁻¹ • (W (n + 1) - (2 : ℝ) • W n + W (n - 1)) := by
  simp only [secondDiffT, fwdDiffT, bwdDiffT, Int.add_sub_cancel]
  rw [← smul_sub, smul_smul, ← mul_inv, sq]
  congr 1
  module

/-- The central divided difference equals the arithmetic mean of the forward and backward
divided differences: $D_{0t} W^n = \frac{1}{2}(D_{+t} W^n + D_{-t} W^n)$. -/
theorem centDiffT_eq_avg (dt : ℝ) (W : ℤ → V) (n : ℤ) :
    centDiffT dt W n = (2 : ℝ)⁻¹ • (fwdDiffT dt W n + bwdDiffT dt W n) := by
  simp only [centDiffT, fwdDiffT, bwdDiffT]
  rw [← smul_add, smul_smul, mul_inv]
  congr 1
  module

/-- Fourth-order polynomial truncation accuracy of the central second difference
`\eqref{eqn:expansion2}` (`tex/scheme.tex`, line 60) for $p = 4$ ($q = 2$):
for $W(t) = a_0 + a_1 t + a_2 t^2 + a_3 t^3 + a_4 t^4$,
$\frac{W(\Delta t) - 2 W(0) + W(-\Delta t)}{\Delta t^2} =
W''(0) + \frac{\Delta t^2}{12} W^{(4)}(0)$. -/
theorem centralSecondDiff_poly4_exact (a0 a1 a2 a3 a4 dt : ℝ) (hdt : dt ≠ 0) :
    let W : ℝ → ℝ := fun t ↦ a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4
    (W dt - 2 * W 0 + W (-dt)) / dt ^ 2 = (2 * a2) + (dt ^ 2 / 12) * (24 * a4) := by
  intro W
  dsimp [W]
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  field_simp [hdt2]
  ring

/-- Fourth-order polynomial truncation accuracy of the forward first difference
`\eqref{eqn:expansion1}` (`tex/scheme.tex`, line 67) for $p = 4$:
for $W(t) = a_0 + a_1 t + a_2 t^2 + a_3 t^3 + a_4 t^4$,
$\frac{W(\Delta t) - W(0)}{\Delta t} = W'(0) + \frac{\Delta t}{2} W''(0) +
\frac{\Delta t^2}{6} W'''(0) + \frac{\Delta t^3}{24} W^{(4)}(0)$. -/
theorem fwdDiff_poly4_exact (a0 a1 a2 a3 a4 dt : ℝ) (hdt : dt ≠ 0) :
    let W : ℝ → ℝ := fun t ↦ a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4
    (W dt - W 0) / dt = a1 + (dt / 2) * (2 * a2) + (dt ^ 2 / 6) * (6 * a3) +
      (dt ^ 3 / 24) * (24 * a4) := by
  intro W
  dsimp [W]
  field_simp [hdt]
  ring

end TemporalDifferences

section SecondOrderScheme

/-- Second-order accurate Taylor approximation $\left.D_{2t} N_\ell\right|^n_{\mathbf{j}}$ to
$\partial_t N_\ell$ (`tex/secondOrderScheme.tex`, `\eqref{eqn:2-accurate-Nt}`). -/
noncomputable def d2tN {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn)
    (En : Euclid3) (d0tP : Fin Np → Euclid3) (NnVec : Fin Nn → ℝ) (ℓ : Fin Nn) : ℝ :=
  (∑ k : Fin Nn, p.alpha ℓ k * NnVec k) + ∑ m : Fin Np, p.beta ℓ m * inner ℝ En (d0tP m)

/-- Second-order accurate Taylor approximation $\left.D_{2tt} N_\ell\right|^n_{\mathbf{j}}$ to
$\partial_t^2 N_\ell$ (`tex/secondOrderScheme.tex`, `\eqref{eqn:2-accurate-Ntt}`). -/
noncomputable def d2ttN {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn)
    (En d0tE : Euclid3) (d0tP dttP : Fin Np → Euclid3) (NnVec : Fin Nn → ℝ) (ℓ : Fin Nn) : ℝ :=
  (∑ k : Fin Nn, p.alpha ℓ k * d2tN p En d0tP NnVec k) +
    (∑ m : Fin Np, p.beta ℓ m * inner ℝ d0tE (d0tP m)) +
    ∑ m : Fin Np, p.beta ℓ m * inner ℝ En (dttP m)

/-- Single-step state for the second-order accurate Maxwell–MLA discretization `\eqref{eqn:mbe2}`
(`tex/secondOrderScheme.tex`, lines 19–21) at spatial index $\mathbf{j}$ and time level $n$. -/
structure SecondOrderTimeStepState {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) (dt : ℝ)
    (lap2hEn : Euclid3)
    (Enm1 En Enp1 : Euclid3)
    (Pnm1 Pn Pnp1 : Fin Np → Euclid3)
    (NnVec Nnp1 : Fin Nn → ℝ) : Prop where
  /-- Second-order discrete Maxwell equation `\eqref{eqn:E-update-2}`. -/
  eq_E : (dt ^ 2)⁻¹ • (Enp1 - (2 : ℝ) • En + Enm1) =
    p.c ^ 2 • lap2hEn -
      p.eps0⁻¹ • ∑ m : Fin Np, (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)
  /-- Second-order discrete polarization equation `\eqref{eqn:P-update-2}`. -/
  eq_P : ∀ m : Fin Np,
    (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m) +
      p.b1 m • ((2 * dt)⁻¹ • (Pnp1 m - Pnm1 m)) + p.b0 m • Pn m =
    (∑ ℓ : Fin Nn, p.a m ℓ * NnVec ℓ) • En
  /-- Second-order discrete population update `\eqref{eqn:n-update-2}`. -/
  eq_N : ∀ ℓ : Fin Nn,
    dt⁻¹ • (Nnp1 ℓ - NnVec ℓ) =
      d2tN p En (fun m ↦ (2 * dt)⁻¹ • (Pnp1 m - Pnm1 m)) NnVec ℓ +
        (dt / 2) * d2ttN p En ((2 * dt)⁻¹ • (Enp1 - Enm1))
          (fun m ↦ (2 * dt)⁻¹ • (Pnp1 m - Pnm1 m))
          (fun m ↦ (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)) NnVec ℓ

/-- Explicit decoupled update formula for $\mathbf{P}^{n+1}_{m,\mathbf{j}}$
(`tex/secondOrderScheme.tex`, `\eqref{eqn:p-update-2}`). -/
noncomputable def explicitPUpdate2 {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) (dt : ℝ)
    (En : Euclid3) (Pnm1 Pn : Fin Np → Euclid3) (NnVec : Fin Nn → ℝ) (m : Fin Np) : Euclid3 :=
  (1 + p.b1 m * (dt / 2))⁻¹ •
    ((2 : ℝ) • Pn m - Pnm1 m + (p.b1 m * (dt / 2)) • Pnm1 m -
      (dt ^ 2 * p.b0 m) • Pn m + (dt ^ 2 * ∑ ℓ : Fin Nn, p.a m ℓ * NnVec ℓ) • En)

lemma explicitPUpdate2_def {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) (dt : ℝ)
    (En : Euclid3) (Pnm1 Pn : Fin Np → Euclid3) (NnVec : Fin Nn → ℝ) (m : Fin Np) :
    explicitPUpdate2 p dt En Pnm1 Pn NnVec m =
      (1 + p.b1 m * (dt / 2))⁻¹ •
        ((2 : ℝ) • Pn m - Pnm1 m + (p.b1 m * (dt / 2)) • Pnm1 m -
          (dt ^ 2 * p.b0 m) • Pn m + (dt ^ 2 * ∑ ℓ : Fin Nn, p.a m ℓ * NnVec ℓ) • En) := by
  rw [explicitPUpdate2]

/-- Explicit decoupled update formula for $\mathbf{E}^{n+1}_{\mathbf{j}}$
(`tex/secondOrderScheme.tex`, line 40; `tex/algorithm.tex`, line 27). -/
noncomputable def explicitEUpdate2 {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) (dt : ℝ)
    (lap2hEn Enm1 En : Euclid3) (Pnm1 Pn Pnp1 : Fin Np → Euclid3) : Euclid3 :=
  (2 : ℝ) • En - Enm1 + (dt ^ 2 * p.c ^ 2) • lap2hEn -
    p.eps0⁻¹ • ∑ m : Fin Np, (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)

/-- Explicit decoupled update formula for $N^{n+1}_{\ell,\mathbf{j}}$
(`tex/secondOrderScheme.tex`, line 45; `tex/algorithm.tex`, line 31). -/
noncomputable def explicitNUpdate2 {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) (dt : ℝ)
    (Enm1 En Enp1 : Euclid3) (Pnm1 Pn Pnp1 : Fin Np → Euclid3)
    (NnVec : Fin Nn → ℝ) (ℓ : Fin Nn) : ℝ :=
  NnVec ℓ + dt * d2tN p En (fun m ↦ (2 * dt)⁻¹ • (Pnp1 m - Pnm1 m)) NnVec ℓ +
    (dt ^ 2 / 2) * d2ttN p En ((2 * dt)⁻¹ • (Enp1 - Enm1))
      (fun m ↦ (2 * dt)⁻¹ • (Pnp1 m - Pnm1 m))
      (fun m ↦ (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)) NnVec ℓ

/-- Decoupling theorem for the second-order Maxwell–MLA scheme (`tex/secondOrderScheme.tex`,
lines 34–50): for $\Delta t \ne 0$ and $1 + b_{1,m}\frac{\Delta t}{2} \ne 0$, the implicit
step `\eqref{eqn:mbe2}` is equivalent to updating $\mathbf{P}^{n+1}$, then $\mathbf{E}^{n+1}$,
and finally $N^{n+1}$ explicitly in sequence. -/
theorem secondOrderScheme_iff_explicitUpdate {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) {dt : ℝ}
    (hdt : dt ≠ 0) (hdamp : ∀ m : Fin Np, 1 + p.b1 m * (dt / 2) ≠ 0)
    (lap2hEn Enm1 En Enp1 : Euclid3) (Pnm1 Pn Pnp1 : Fin Np → Euclid3)
    (NnVec Nnp1 : Fin Nn → ℝ) :
    SecondOrderTimeStepState p dt lap2hEn Enm1 En Enp1 Pnm1 Pn Pnp1 NnVec Nnp1 ↔
      (∀ m : Fin Np, Pnp1 m = explicitPUpdate2 p dt En Pnm1 Pn NnVec m) ∧
      Enp1 = explicitEUpdate2 p dt lap2hEn Enm1 En Pnm1 Pn Pnp1 ∧
      (∀ ℓ : Fin Nn, Nnp1 ℓ = explicitNUpdate2 p dt Enm1 En Enp1 Pnm1 Pn Pnp1 NnVec ℓ) := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  constructor
  · intro h
    refine ⟨fun m ↦ ?_, ?_, fun ℓ ↦ ?_⟩
    · have hp := congr_arg (fun v : Euclid3 ↦ dt ^ 2 • v) (h.eq_P m)
      have hscale : dt ^ 2 • ((dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m) +
          p.b1 m • ((2 * dt)⁻¹ • (Pnp1 m - Pnm1 m)) + p.b0 m • Pn m) =
          (1 + p.b1 m * (dt / 2)) • Pnp1 m -
            ((2 : ℝ) • Pn m - Pnm1 m + (p.b1 m * (dt / 2)) • Pnm1 m -
            (dt ^ 2 * p.b0 m) • Pn m) := by
        have hcoef : dt ^ 2 * (p.b1 m * (2 * dt)⁻¹) = p.b1 m * (dt / 2) := by
          field_simp [hdt, h2dt]
        simp only [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hdt2,
          mul_inv_cancel_left₀ hdt2, one_smul]
        rw [hcoef]
        module
      rw [hscale, smul_smul, sub_eq_iff_eq_add] at hp
      have hp' := congr_arg (fun v : Euclid3 ↦ (1 + p.b1 m * (dt / 2))⁻¹ • v) hp
      rw [smul_smul, inv_mul_cancel₀ (hdamp m), one_smul] at hp'
      rw [hp', explicitPUpdate2]
      congr 1
      module
    · have he := congr_arg (fun v : Euclid3 ↦ dt ^ 2 • v) h.eq_E
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hdt2, one_smul, Finset.smul_sum] at he
      rw [eq_sub_iff_add_eq.symm, sub_eq_iff_eq_add] at he
      rw [he, explicitEUpdate2]
      simp only [Finset.smul_sum]
      have hcomm : dt ^ 2 * (p.eps0⁻¹ * (dt ^ 2)⁻¹) = p.eps0⁻¹ := by
        rw [mul_left_comm, mul_inv_cancel₀ hdt2, mul_one]
      simp_rw [hcomm]
      module
    · have hn := congr_arg (fun r : ℝ ↦ dt * r) (h.eq_N ℓ)
      rw [smul_eq_mul, mul_inv_cancel_left₀ hdt, sub_eq_iff_eq_add] at hn
      rw [hn, explicitNUpdate2]
      ring
  · rintro ⟨hP, hE, hN⟩
    refine ⟨?_, fun m ↦ ?_, fun ℓ ↦ ?_⟩
    · rw [hE, explicitEUpdate2]
      have hdiff : ((2 : ℝ) • En - Enm1 + (dt ^ 2 * p.c ^ 2) • lap2hEn -
          p.eps0⁻¹ • ∑ m : Fin Np, (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)) - (2 : ℝ) • En + Enm1 =
          (dt ^ 2 * p.c ^ 2) • lap2hEn -
            p.eps0⁻¹ • ∑ m : Fin Np, (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m) := by
        module
      rw [hdiff, smul_sub, smul_smul, inv_mul_cancel_left₀ hdt2,
        smul_smul, Finset.smul_sum]
      congr 1
      have hcomm : (dt ^ 2)⁻¹ * p.eps0⁻¹ = p.eps0⁻¹ * (dt ^ 2)⁻¹ := mul_comm _ _
      simp_rw [hcomm, ← smul_smul, ← Finset.smul_sum]
    · have hp := congr_arg (fun v : Euclid3 ↦ (1 + p.b1 m * (dt / 2)) • v) (hP m)
      rw [explicitPUpdate2, smul_smul, mul_inv_cancel₀ (hdamp m), one_smul] at hp
      have hp' := congr_arg (fun v : Euclid3 ↦ (dt ^ 2)⁻¹ • v) hp
      have hcoef : (dt ^ 2)⁻¹ * (p.b1 m * (dt / 2)) = p.b1 m * (2 * dt)⁻¹ := by
        field_simp [hdt, h2dt]
      have hscale : (dt ^ 2)⁻¹ • ((1 + p.b1 m * (dt / 2)) • Pnp1 m) =
          (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m) +
            p.b1 m • ((2 * dt)⁻¹ • (Pnp1 m - Pnm1 m)) + p.b0 m • Pn m +
            (dt ^ 2)⁻¹ • ((2 : ℝ) • Pn m - Pnm1 m + (p.b1 m * (dt / 2)) • Pnm1 m -
              (dt ^ 2 * p.b0 m) • Pn m) := by
        simp only [add_smul, one_smul, smul_add, smul_sub, smul_smul, inv_mul_cancel_left₀ hdt2]
        rw [hcoef]
        module
      rw [hscale, eq_sub_iff_add_eq.symm] at hp'
      rw [hp']
      simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel_left₀ hdt2]
      module
    · rw [hN ℓ, explicitNUpdate2]
      have hsub : NnVec ℓ + dt * d2tN p En (fun m ↦ (2 * dt)⁻¹ • (Pnp1 m - Pnm1 m)) NnVec ℓ +
          (dt ^ 2 / 2) * d2ttN p En ((2 * dt)⁻¹ • (Enp1 - Enm1))
            (fun m ↦ (2 * dt)⁻¹ • (Pnp1 m - Pnm1 m))
            (fun m ↦ (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)) NnVec ℓ - NnVec ℓ =
          dt * (d2tN p En (fun m ↦ (2 * dt)⁻¹ • (Pnp1 m - Pnm1 m)) NnVec ℓ +
            (dt / 2) * d2ttN p En ((2 * dt)⁻¹ • (Enp1 - Enm1))
              (fun m ↦ (2 * dt)⁻¹ • (Pnp1 m - Pnm1 m))
              (fun m ↦ (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)) NnVec ℓ) := by
        ring
      rw [hsub, smul_eq_mul, inv_mul_cancel_left₀ hdt]

/-- Fictitious-step `EP-decoupling` identity `\eqref{eqn:Ptt2}` (`tex/interface.tex`, line 57):
when $\mathbf{P}^{n+1}_{m,\mathbf{j}}$ is defined by the second-order update
`\eqref{eqn:p-update-2}`, the total second difference $D_{+t}D_{-t} \mathbf{P}^n_{\mathbf{j}}$
depends only on known values at time levels $n$ and $n-1$ (requiring no ghost values at $n+1$),
with the exact $\Delta t^{-4}$ prefactor multiplying
$(\Delta t^{-2} + b_{1,m}(2\Delta t)^{-1})^{-1} = \Delta t^2 (1 + b_{1,m}\Delta t/2)^{-1}$. -/
theorem secondOrder_fictitious_Ptt {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) {dt : ℝ}
    (hdt : dt ≠ 0)
    (En : Euclid3) (Pnm1 Pn : Fin Np → Euclid3) (NnVec : Fin Nn → ℝ) :
    (dt ^ 2)⁻¹ • ∑ m : Fin Np,
      (explicitPUpdate2 p dt En Pnm1 Pn NnVec m - (2 : ℝ) • Pn m + Pnm1 m) =
    (dt ^ 4)⁻¹ • (∑ m : Fin Np, ((dt ^ 2)⁻¹ + p.b1 m * (2 * dt)⁻¹)⁻¹ •
      ((2 : ℝ) • Pn m - Pnm1 m + (p.b1 m * (dt / 2)) • Pnm1 m -
        (dt ^ 2 * p.b0 m) • Pn m + (dt ^ 2 * ∑ ℓ : Fin Nn, p.a m ℓ * NnVec ℓ) • En)) -
      (2 * (dt ^ 2)⁻¹) • (∑ m : Fin Np, Pn m) +
      (dt ^ 2)⁻¹ • (∑ m : Fin Np, Pnm1 m) := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  have h4 : (dt ^ 2)⁻¹ * (dt ^ 2)⁻¹ = (dt ^ 4)⁻¹ := by rw [← mul_inv, ← pow_add]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [smul_add, smul_sub]
  congr 1
  congr 1
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr (M := Euclid3) rfl fun m _ ↦ ?_
    rw [explicitPUpdate2, smul_smul, smul_smul]
    congr 1
    have hinv : ((dt ^ 2)⁻¹ + p.b1 m * (2 * dt)⁻¹)⁻¹ = dt ^ 2 * (1 + p.b1 m * (dt / 2))⁻¹ := by
      rw [← inv_inv (dt ^ 2), ← mul_inv]
      congr 1
      field_simp [hdt2, h2dt]
    rw [hinv]
    field_simp [hdt2]
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr (M := Euclid3) rfl fun m _ ↦ ?_
    rw [smul_smul, mul_comm ((dt ^ 2)⁻¹) (2 : ℝ)]

end SecondOrderScheme

section FourthOrderHIMEScheme

/-- Second-order predicted third time derivative
$\left.D_{2ttt}\mathbf{P}^*_m\right|^n_{\mathbf{j}}$ (`tex/fourthOrderSupplemental.tex`,
`\eqref{eqn:Pttt}`). -/
noncomputable def d2tttPStar {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn)
    (En d0tEStar : Euclid3)
    (d0tPStar dttPStar : Fin Np → Euclid3)
    (NnVec d2tNStar : Fin Nn → ℝ) (m : Fin Np) : Euclid3 :=
  -p.b1 m • dttPStar m - p.b0 m • d0tPStar m +
    (∑ ℓ : Fin Nn, p.a m ℓ * d2tNStar ℓ) • En +
    (∑ ℓ : Fin Nn, p.a m ℓ * NnVec ℓ) • d0tEStar

/-- Second-order predicted fourth time derivative
$\left.D_{2tttt}\mathbf{P}^*_m\right|^n_{\mathbf{j}}$ (`tex/fourthOrderSupplemental.tex`,
`\eqref{eqn:Ptttt}`). -/
noncomputable def d2ttttPStar {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn)
    (En d0tEStar dttEStar : Euclid3)
    (d0tPStar dttPStar : Fin Np → Euclid3)
    (NnVec d2tNStar d2ttNStar : Fin Nn → ℝ) (m : Fin Np) : Euclid3 :=
  -p.b1 m • d2tttPStar p En d0tEStar d0tPStar dttPStar NnVec d2tNStar m -
    p.b0 m • dttPStar m +
    (∑ ℓ : Fin Nn, p.a m ℓ * d2ttNStar ℓ) • En +
    (2 * ∑ ℓ : Fin Nn, p.a m ℓ * d2tNStar ℓ) • d0tEStar +
    (∑ ℓ : Fin Nn, p.a m ℓ * NnVec ℓ) • dttEStar

/-- Cancellation of the two red $(D_{+t}D_{-t})^2 \mathbf{P}^n_{\mathbf{j}}$ terms in the
fourth-order HIME electric-field equation `\eqref{eqn:mbe4E}` (`tex/fourthOrderScheme.tex`,
lines 23–28). -/
theorem fourthOrderRedCancellation {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) (dt : ℝ)
    (dttE lap2h2E dttLap2hP lap4hE dttP dttttP : Euclid3) :
    (dttE - (dt ^ 2 / 12) •
        (p.c ^ 4 • lap2h2E - (p.eps0⁻¹ * p.c ^ 2) • dttLap2hP - p.eps0⁻¹ • dttttP) =
      p.c ^ 2 • lap4hE - p.eps0⁻¹ • dttP + (dt ^ 2 / 12 * p.eps0⁻¹) • dttttP) ↔
    (dttE - (dt ^ 2 / 12) •
        (p.c ^ 4 • lap2h2E - (p.eps0⁻¹ * p.c ^ 2) • dttLap2hP) =
      p.c ^ 2 • lap4hE - p.eps0⁻¹ • dttP) := by
  have hcancel :
      dttE - (dt ^ 2 / 12) •
        (p.c ^ 4 • lap2h2E - (p.eps0⁻¹ * p.c ^ 2) • dttLap2hP - p.eps0⁻¹ • dttttP) =
      (dttE - (dt ^ 2 / 12) •
        (p.c ^ 4 • lap2h2E - (p.eps0⁻¹ * p.c ^ 2) • dttLap2hP)) +
        (dt ^ 2 / 12 * p.eps0⁻¹) • dttttP := by
    simp only [smul_sub, smul_smul]
    module
  rw [hcancel, add_left_inj]

/-- Single-step state for the fourth-order accurate HIME Maxwell–MLA scheme `\eqref{eqn:mbe4}`
(`tex/fourthOrderScheme.tex`, lines 23–34) after red-term cancellation. -/
structure FourthOrderHIMEStep {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) (dt : ℝ)
    (lap2h2E lap4hE dttLap2hP : Euclid3)
    (Enm1 En Enp1 : Euclid3)
    (Pnm1 Pn Pnp1 : Fin Np → Euclid3)
    (d2tttPStarVec d2ttttPStarVec : Fin Np → Euclid3)
    (NnVec Nnp1 : Fin Nn → ℝ)
    (d4tNVec d4ttNVec d2tttNVec d2ttttNVec : Fin Nn → ℝ) : Prop where
  /-- Fourth-order HIME electric-field equation `\eqref{eqn:mbe4E}`. -/
  eq_E : (dt ^ 2)⁻¹ • (Enp1 - (2 : ℝ) • En + Enm1) -
      (dt ^ 2 / 12) • (p.c ^ 4 • lap2h2E - (p.eps0⁻¹ * p.c ^ 2) • dttLap2hP) =
    p.c ^ 2 • lap4hE -
      p.eps0⁻¹ • ∑ m : Fin Np, (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)
  /-- Fourth-order HIME polarization equation (`tex/fourthOrderScheme.tex`, line 30). -/
  eq_P : ∀ m : Fin Np,
    (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m) -
      (dt ^ 2 / 12) • d2ttttPStarVec m +
      p.b1 m • ((2 * dt)⁻¹ • (Pnp1 m - Pnm1 m) - (dt ^ 2 / 6) • d2tttPStarVec m) +
      p.b0 m • Pn m =
    (∑ ℓ : Fin Nn, p.a m ℓ * NnVec ℓ) • En
  /-- Fourth-order HIME population equation `\eqref{eqn:n4}` (`tex/fourthOrderScheme.tex`,
  line 33). -/
  eq_N : ∀ ℓ : Fin Nn,
    dt⁻¹ • (Nnp1 ℓ - NnVec ℓ) =
      d4tNVec ℓ + (dt / 2) * d4ttNVec ℓ +
        (dt ^ 2 / 6) * d2tttNVec ℓ + (dt ^ 3 / 24) * d2ttttNVec ℓ

/-- Explicit fourth-order HIME update for $\mathbf{P}^{n+1}_{m,\mathbf{j}}$
(`tex/fourthOrderScheme.tex`, `\eqref{eqn:p-update-4}`). -/
noncomputable def explicitPUpdate4 {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) (dt : ℝ)
    (En : Euclid3) (Pnm1 Pn : Fin Np → Euclid3)
    (d2tttPStarVec d2ttttPStarVec : Fin Np → Euclid3)
    (NnVec : Fin Nn → ℝ) (m : Fin Np) : Euclid3 :=
  (1 + p.b1 m * (dt / 2))⁻¹ •
    ((2 : ℝ) • Pn m - Pnm1 m + (dt ^ 4 / 12) • d2ttttPStarVec m +
      (p.b1 m * (dt / 2)) • Pnm1 m + ((dt ^ 4 / 6) * p.b1 m) • d2tttPStarVec m -
      (dt ^ 2 * p.b0 m) • Pn m + (dt ^ 2 * ∑ ℓ : Fin Nn, p.a m ℓ * NnVec ℓ) • En)

/-- Explicit fourth-order HIME update for $\mathbf{E}^{n+1}_{\mathbf{j}}$
(`tex/fourthOrderScheme.tex`, `\eqref{eqn:e-update-4}`). -/
noncomputable def explicitEUpdate4 {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) (dt : ℝ)
    (lap2h2E lap4hE dttLap2hP Enm1 En : Euclid3) (Pnm1 Pn Pnp1 : Fin Np → Euclid3) : Euclid3 :=
  (2 : ℝ) • En - Enm1 +
    (dt ^ 4 / 12) • (p.c ^ 4 • lap2h2E - (p.eps0⁻¹ * p.c ^ 2) • dttLap2hP) +
    (dt ^ 2 * p.c ^ 2) • lap4hE -
    p.eps0⁻¹ • ∑ m : Fin Np, (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)

/-- Explicit fourth-order HIME update for $N^{n+1}_{\ell,\mathbf{j}}$
(`tex/fourthOrderScheme.tex`, `\eqref{eqn:e-updatn-4}`). -/
noncomputable def explicitNUpdate4 {Nn : ℕ} (dt : ℝ)
    (NnVec d4tNVec d4ttNVec d2tttNVec d2ttttNVec : Fin Nn → ℝ) (ℓ : Fin Nn) : ℝ :=
  NnVec ℓ + dt * d4tNVec ℓ + (dt ^ 2 / 2) * d4ttNVec ℓ +
    (dt ^ 3 / 6) * d2tttNVec ℓ + (dt ^ 4 / 24) * d2ttttNVec ℓ

/-- Decoupling theorem for the fourth-order HIME Maxwell–MLA scheme (`tex/fourthOrderScheme.tex`,
lines 49–78): for $\Delta t \ne 0$ and $1 + b_{1,m}\frac{\Delta t}{2} \ne 0$, the fourth-order
HIME step `\eqref{eqn:mbe4}` is equivalent to updating $\mathbf{P}^{n+1}$, then $\mathbf{E}^{n+1}$,
and finally $N^{n+1}$ explicitly in sequence. -/
theorem fourthOrderScheme_iff_explicitUpdate {Np Nn : ℕ} (p : MaxwellMLAParams Np Nn) {dt : ℝ}
    (hdt : dt ≠ 0) (hdamp : ∀ m : Fin Np, 1 + p.b1 m * (dt / 2) ≠ 0)
    (lap2h2E lap4hE dttLap2hP : Euclid3)
    (Enm1 En Enp1 : Euclid3)
    (Pnm1 Pn Pnp1 : Fin Np → Euclid3)
    (d2tttPStarVec d2ttttPStarVec : Fin Np → Euclid3)
    (NnVec Nnp1 : Fin Nn → ℝ)
    (d4tNVec d4ttNVec d2tttNVec d2ttttNVec : Fin Nn → ℝ) :
    FourthOrderHIMEStep p dt lap2h2E lap4hE dttLap2hP Enm1 En Enp1 Pnm1 Pn Pnp1
        d2tttPStarVec d2ttttPStarVec NnVec Nnp1 d4tNVec d4ttNVec d2tttNVec d2ttttNVec ↔
      (∀ m : Fin Np, Pnp1 m = explicitPUpdate4 p dt En Pnm1 Pn
        d2tttPStarVec d2ttttPStarVec NnVec m) ∧
      Enp1 = explicitEUpdate4 p dt lap2h2E lap4hE dttLap2hP Enm1 En Pnm1 Pn Pnp1 ∧
      (∀ ℓ : Fin Nn, Nnp1 ℓ = explicitNUpdate4 dt
        NnVec d4tNVec d4ttNVec d2tttNVec d2ttttNVec ℓ) := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  constructor
  · intro h
    refine ⟨fun m ↦ ?_, ?_, fun ℓ ↦ ?_⟩
    · have hp := congr_arg (fun v : Euclid3 ↦ dt ^ 2 • v) (h.eq_P m)
      have hc1 : dt ^ 2 * (dt ^ 2 / 12) = dt ^ 4 / 12 := by ring
      have hc2 : dt ^ 2 * (p.b1 m * (2 * dt)⁻¹) = p.b1 m * (dt / 2) := by
        field_simp [hdt, h2dt]
      have hc3 : dt ^ 2 * (p.b1 m * (dt ^ 2 / 6)) = (dt ^ 4 / 6) * p.b1 m := by ring
      have hscale : dt ^ 2 • ((dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m) -
          (dt ^ 2 / 12) • d2ttttPStarVec m +
          p.b1 m • ((2 * dt)⁻¹ • (Pnp1 m - Pnm1 m) - (dt ^ 2 / 6) • d2tttPStarVec m) +
          p.b0 m • Pn m) =
          (1 + p.b1 m * (dt / 2)) • Pnp1 m -
            ((2 : ℝ) • Pn m - Pnm1 m + (dt ^ 4 / 12) • d2ttttPStarVec m +
              (p.b1 m * (dt / 2)) • Pnm1 m + ((dt ^ 4 / 6) * p.b1 m) • d2tttPStarVec m -
              (dt ^ 2 * p.b0 m) • Pn m) := by
        simp only [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hdt2,
          mul_inv_cancel_left₀ hdt2, one_smul]
        rw [hc1, hc2, hc3]
        module
      rw [hscale, smul_smul, sub_eq_iff_eq_add] at hp
      have hp' := congr_arg (fun v : Euclid3 ↦ (1 + p.b1 m * (dt / 2))⁻¹ • v) hp
      rw [smul_smul, inv_mul_cancel₀ (hdamp m), one_smul] at hp'
      rw [hp', explicitPUpdate4]
      congr 1
      module
    · have he := congr_arg (fun v : Euclid3 ↦ dt ^ 2 • v) h.eq_E
      have hc1 : dt ^ 2 * (dt ^ 2 / 12 * p.c ^ 4) = (dt ^ 4 / 12) * p.c ^ 4 := by ring
      have hc2 : dt ^ 2 * (dt ^ 2 / 12 * (p.eps0⁻¹ * p.c ^ 2)) =
          (dt ^ 4 / 12) * (p.eps0⁻¹ * p.c ^ 2) := by ring
      have hcomm : (dt ^ 2 * p.eps0⁻¹) * (dt ^ 2)⁻¹ = p.eps0⁻¹ := by
        rw [mul_right_comm, mul_inv_cancel₀ hdt2, one_mul]
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hdt2, one_smul] at he
      rw [hc1, hc2, sub_eq_iff_eq_add, eq_sub_iff_add_eq.symm, sub_eq_iff_eq_add] at he
      rw [he, explicitEUpdate4]
      simp only [Finset.smul_sum, smul_smul, hcomm, smul_sub]
      module
    · have hn := congr_arg (fun r : ℝ ↦ dt * r) (h.eq_N ℓ)
      rw [smul_eq_mul, mul_inv_cancel_left₀ hdt, sub_eq_iff_eq_add] at hn
      rw [hn, explicitNUpdate4]
      ring
  · rintro ⟨hP, hE, hN⟩
    refine ⟨?_, fun m ↦ ?_, fun ℓ ↦ ?_⟩
    · rw [hE, explicitEUpdate4]
      have hc1 : (dt ^ 2)⁻¹ * (dt ^ 4 / 12) = dt ^ 2 / 12 := by
        field_simp [hdt2]
      have hdiff : ((2 : ℝ) • En - Enm1 +
          (dt ^ 4 / 12) • (p.c ^ 4 • lap2h2E - (p.eps0⁻¹ * p.c ^ 2) • dttLap2hP) +
          (dt ^ 2 * p.c ^ 2) • lap4hE -
          p.eps0⁻¹ • ∑ m : Fin Np, (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m)) - (2 : ℝ) • En + Enm1 =
          (dt ^ 4 / 12) • (p.c ^ 4 • lap2h2E - (p.eps0⁻¹ * p.c ^ 2) • dttLap2hP) +
          (dt ^ 2 * p.c ^ 2) • lap4hE -
          p.eps0⁻¹ • ∑ m : Fin Np, (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m) := by
        module
      rw [hdiff, smul_sub, smul_add, smul_smul, hc1, smul_smul, inv_mul_cancel_left₀ hdt2,
        smul_smul, Finset.smul_sum]
      have hcomm : (dt ^ 2)⁻¹ * p.eps0⁻¹ = p.eps0⁻¹ * (dt ^ 2)⁻¹ := mul_comm _ _
      simp_rw [hcomm, ← smul_smul, ← Finset.smul_sum]
      module
    · have hp := congr_arg (fun v : Euclid3 ↦ (1 + p.b1 m * (dt / 2)) • v) (hP m)
      rw [explicitPUpdate4, smul_smul, mul_inv_cancel₀ (hdamp m), one_smul] at hp
      have hp' := congr_arg (fun v : Euclid3 ↦ (dt ^ 2)⁻¹ • v) hp
      have hc1 : (dt ^ 2)⁻¹ * (dt ^ 4 / 12) = dt ^ 2 / 12 := by field_simp [hdt2]
      have hc2 : (dt ^ 2)⁻¹ * (p.b1 m * (dt / 2)) = p.b1 m * (2 * dt)⁻¹ := by
        field_simp [hdt, h2dt]
      have hc3 : (dt ^ 2)⁻¹ * ((dt ^ 4 / 6) * p.b1 m) = p.b1 m * (dt ^ 2 / 6) := by
        field_simp [hdt2]
      have hscale : (dt ^ 2)⁻¹ • ((1 + p.b1 m * (dt / 2)) • Pnp1 m) =
          (dt ^ 2)⁻¹ • (Pnp1 m - (2 : ℝ) • Pn m + Pnm1 m) -
            (dt ^ 2 / 12) • d2ttttPStarVec m +
            p.b1 m • ((2 * dt)⁻¹ • (Pnp1 m - Pnm1 m) - (dt ^ 2 / 6) • d2tttPStarVec m) +
            p.b0 m • Pn m +
            (dt ^ 2)⁻¹ • ((2 : ℝ) • Pn m - Pnm1 m + (dt ^ 4 / 12) • d2ttttPStarVec m +
              (p.b1 m * (dt / 2)) • Pnm1 m + ((dt ^ 4 / 6) * p.b1 m) • d2tttPStarVec m -
              (dt ^ 2 * p.b0 m) • Pn m) := by
        simp only [add_smul, one_smul, smul_add, smul_sub, smul_smul, inv_mul_cancel_left₀ hdt2]
        rw [hc1, hc2, hc3]
        module
      rw [hscale, eq_sub_iff_add_eq.symm] at hp'
      rw [hp']
      simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel_left₀ hdt2]
      module
    · rw [hN ℓ, explicitNUpdate4]
      have hsub : NnVec ℓ + dt * d4tNVec ℓ + (dt ^ 2 / 2) * d4ttNVec ℓ +
          (dt ^ 3 / 6) * d2tttNVec ℓ + (dt ^ 4 / 24) * d2ttttNVec ℓ - NnVec ℓ =
          dt * (d4tNVec ℓ + (dt / 2) * d4ttNVec ℓ +
            (dt ^ 2 / 6) * d2tttNVec ℓ + (dt ^ 3 / 24) * d2ttttNVec ℓ) := by
        ring
      rw [hsub, smul_eq_mul, inv_mul_cancel_left₀ hdt]

end FourthOrderHIMEScheme

end Papers.arxiv_2108_09519
