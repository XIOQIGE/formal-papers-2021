module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anshu Mukherjee, Vaibhav Kumar, Eduard
   Jorswieck, Björn Ottersten, Le-Nam Tran, "On the Optimality of the Stationary Solution of
   Secrecy Rate Maximization for MIMO Wiretap Channel", arXiv:2105.11415 (v1),
   https://arxiv.org/abs/2105.11415. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# System Model, Secrecy Capacity Problem, and KKT Conditions for the Gaussian MIMO Wiretap Channel

Formalization of the system model, channel degradation classes, sum-power constraint feasible set,
secrecy rate objective, secrecy capacity, directional derivatives, Lagrangian function, and
Karush–Kuhn–Tucker (KKT) optimality conditions for the multiple-input multiple-output (MIMO)
Gaussian wiretap channel under a sum-power constraint.

## Main declarations

* **Received signals and channel classification**:
  * `legitimateSignal`, `eavesdropperSignal`: linear Gaussian MIMO received signal maps for the
    legitimate receiver (Bob) and eavesdropper (Eve).
  * `channelDiff`: the Hermitian channel Gram difference $\mathbf{H}^\dagger \mathbf{H} -
    \mathbf{G}^\dagger \mathbf{G}$, together with `isHermitian_channelDiff`.
  * `IsDegradedChannel`, `IsReverseDegradedChannel`, `IsNonDegradedChannel`: positive semidefinite,
    negative semidefinite, and indefinite channel difference regimes, with
    `nonempty_of_not_isReverseDegradedChannel`,
    `not_isReverseDegradedChannel_of_isNonDegradedChannel`, and
    `not_isReverseDegradedChannel_of_isDegradedChannel_of_ne_zero`.
* **Sum-power constraint feasible set $\mathcal{Q}(P_T)$**:
  * `PosSemidef.trace_eq_ofReal_re`, `feasibleSet`: the set $\mathcal{Q} = \{\mathbf{Q} \succeq
    \mathbf{0} : \mathrm{Re}\,\mathrm{tr}(\mathbf{Q}) \le P_T\}$ of transmit covariance matrices.
  * `convex_feasibleSet`, `isClosed_feasibleSet`, `isCompact_feasibleSet`: convexity, closedness,
    and compactness of $\mathcal{Q}(P_T)$.
* **Secrecy rate objective $C_s(\mathbf{Q})$ and secrecy capacity $C_s$**:
  * `PosDef.coe_det_re`, `posDef_one_add_mul_conjTranspose`,
    `det_re_one_add_mul_conjTranspose_pos`, `secrecyRate`: $C_s(\mathbf{Q}) =
    \ln|\mathbf{I} + \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger| -
    \ln|\mathbf{I} + \mathbf{G}\mathbf{Q}\mathbf{G}^\dagger|$.
  * `continuousOn_secrecyRate`, `continuousOn_secrecyRate_feasibleSet`: continuity of $C_s$ on the
    positive semidefinite cone and on $\mathcal{Q}(P_T)$.
  * `secrecyCapacity`: $C_s = \sup \{C_s(\mathbf{Q}) : \mathbf{Q} \in \mathcal{Q}(P_T)\}$, with
    `exists_isMaxOn_secrecyRate` proving attainment of the maximum for $P_T \ge 0$.
* **Reverse-degraded zero-capacity regime**:
  * `det_re_mono_of_posDef_of_posSemidef`: Loewner monotonicity of the determinant on Hermitian
    positive definite matrices.
  * `secrecyRate_nonpos_of_isReverseDegradedChannel`,
    `isMaxOn_zero_of_isReverseDegradedChannel`,
    `secrecyCapacity_eq_zero_of_isReverseDegradedChannel`: when
    $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G} \preceq \mathbf{0}$,
    $C_s(\mathbf{Q}) \le 0$ for all $\mathbf{Q} \succeq \mathbf{0}$ and $C_s = 0$.
* **Gradient, directional derivative, Lagrangian, and KKT conditions**:
  * `phiMatrix`, `psiMatrix`, `secrecyGrad`: $\boldsymbol{\Phi}(\mathbf{Q}) =
    \mathbf{H}^\dagger (\mathbf{I} + \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger)^{-1}\mathbf{H}$,
    $\boldsymbol{\Psi}(\mathbf{Q}) =
    \mathbf{G}^\dagger (\mathbf{I} + \mathbf{G}\mathbf{Q}\mathbf{G}^\dagger)^{-1}\mathbf{G}$, and
    $\nabla C_s(\mathbf{Q}) = \boldsymbol{\Phi}(\mathbf{Q}) - \boldsymbol{\Psi}(\mathbf{Q})$.
  * `hasDerivAt_secrecyRate`: exact directional derivative
    $\frac{d}{dt}\big|_{t=0} C_s(\mathbf{Q} + t\boldsymbol{\Delta}) =
    \mathrm{Re}\,\mathrm{tr}(\nabla C_s(\mathbf{Q})\boldsymbol{\Delta})$ for any
    $\mathbf{Q} \succeq \mathbf{0}$ and Hermitian $\boldsymbol{\Delta}$.
  * `lagrangian`, `IsKKTPoint`, `IsStationaryPoint`: Lagrangian function, KKT system, and
    first-order variational stationarity on $\mathcal{Q}(P_T)$.
  * `isStationaryPoint_of_isLocalMaxOn`, `isStationaryPoint_of_isMaxOn`,
    `isStationaryPoint_iff_exists_isKKTPoint`, `exists_isKKTPoint_of_isLocalMaxOn`,
    `exists_isKKTPoint_of_isMaxOn`: equivalence between variational stationarity and the KKT
    conditions for $P_T > 0$, and KKT necessity for local and global maximizers.

## Source correspondence

Corresponds to `Letter_final_draft.tex`:
* Footnote 1 (line 168) and Section III opening remark (line 240): `channelDiff`,
  `IsDegradedChannel`, `IsReverseDegradedChannel`, `IsNonDegradedChannel`,
  `secrecyRate_nonpos_of_isReverseDegradedChannel`,
  `secrecyCapacity_eq_zero_of_isReverseDegradedChannel`.
* Section II, Eq. (1) (lines 207–222): `legitimateSignal`, `eavesdropperSignal`.
* Section II, Eq. (2) (``, lines 227–236): `feasibleSet`,
  `secrecyRate`, `secrecyCapacity`, `exists_isMaxOn_secrecyRate`.
* Section III, Eq. (3) (lines 247–253): `lagrangian`.
* Section III, Eq. (4) (``, lines 254–257) and Eq. (10) (lines 293–295):
  `phiMatrix`, `psiMatrix`, `secrecyGrad`, `hasDerivAt_secrecyRate`.
* Section III, Eqs. (5a)–(5c) (``, ``, ``,
  lines 258–263): `IsKKTPoint`, `IsStationaryPoint`, `isStationaryPoint_of_isMaxOn`,
  `isStationaryPoint_iff_exists_isKKTPoint`, `exists_isKKTPoint_of_isMaxOn`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2105_11415

variable {Nt Nr Ne : Type*}

/-! ### 1. Section II System Model and Channel Classification -/

section SignalsAndChannels

/-- Received signal vector $\mathbf{y}_b = \mathbf{H}\mathbf{q} + \mathbf{z}_b$ at the legitimate
receiver (Bob), where $\mathbf{H} \in \mathbb{C}^{N_r \times N_t}$ is the legitimate channel
matrix, $\mathbf{q} \in \mathbb{C}^{N_t}$ is the transmitted signal vector, and
$\mathbf{z}_b \in \mathbb{C}^{N_r}$ is the receiver noise vector. -/
def legitimateSignal [Fintype Nt] (H : Matrix Nr Nt ℂ) (q : Nt → ℂ) (z_b : Nr → ℂ) : Nr → ℂ :=
  H *ᵥ q + z_b

/-- Definitional equation for `legitimateSignal`. -/
theorem legitimateSignal_def [Fintype Nt] (H : Matrix Nr Nt ℂ) (q : Nt → ℂ) (z_b : Nr → ℂ) :
    legitimateSignal H q z_b = H *ᵥ q + z_b := rfl

/-- Componentwise evaluation of `legitimateSignal`. -/
@[simp, grind =]
theorem legitimateSignal_apply [Fintype Nt] (H : Matrix Nr Nt ℂ) (q : Nt → ℂ) (z_b : Nr → ℂ)
    (i : Nr) : legitimateSignal H q z_b i = (H *ᵥ q) i + z_b i := rfl

/-- When the receiver noise vanishes, `legitimateSignal H q 0 = H *ᵥ q`. -/
@[simp]
theorem legitimateSignal_zero_noise [Fintype Nt] (H : Matrix Nr Nt ℂ) (q : Nt → ℂ) :
    legitimateSignal H q 0 = H *ᵥ q := add_zero _

/-- When the transmitted signal vanishes, `legitimateSignal H 0 z_b = z_b`. -/
@[simp]
theorem legitimateSignal_zero_signal [Fintype Nt] (H : Matrix Nr Nt ℂ) (z_b : Nr → ℂ) :
    legitimateSignal H 0 z_b = z_b := by
  simp [legitimateSignal]

/-- Received signal vector $\mathbf{y}_e = \mathbf{G}\mathbf{q} + \mathbf{z}_e$ at the
eavesdropper (Eve), where $\mathbf{G} \in \mathbb{C}^{N_e \times N_t}$ is the eavesdropper channel
matrix, $\mathbf{q} \in \mathbb{C}^{N_t}$ is the transmitted signal vector, and
$\mathbf{z}_e \in \mathbb{C}^{N_e}$ is the eavesdropper noise vector. -/
def eavesdropperSignal [Fintype Nt] (G : Matrix Ne Nt ℂ) (q : Nt → ℂ) (z_e : Ne → ℂ) : Ne → ℂ :=
  G *ᵥ q + z_e

/-- Definitional equation for `eavesdropperSignal`. -/
theorem eavesdropperSignal_def [Fintype Nt] (G : Matrix Ne Nt ℂ) (q : Nt → ℂ) (z_e : Ne → ℂ) :
    eavesdropperSignal G q z_e = G *ᵥ q + z_e := rfl

/-- Componentwise evaluation of `eavesdropperSignal`. -/
@[simp, grind =]
theorem eavesdropperSignal_apply [Fintype Nt] (G : Matrix Ne Nt ℂ) (q : Nt → ℂ) (z_e : Ne → ℂ)
    (i : Ne) : eavesdropperSignal G q z_e i = (G *ᵥ q) i + z_e i := rfl

/-- When the eavesdropper noise vanishes, `eavesdropperSignal G q 0 = G *ᵥ q`. -/
@[simp]
theorem eavesdropperSignal_zero_noise [Fintype Nt] (G : Matrix Ne Nt ℂ) (q : Nt → ℂ) :
    eavesdropperSignal G q 0 = G *ᵥ q := add_zero _

/-- When the transmitted signal vanishes, `eavesdropperSignal G 0 z_e = z_e`. -/
@[simp]
theorem eavesdropperSignal_zero_signal [Fintype Nt] (G : Matrix Ne Nt ℂ) (z_e : Ne → ℂ) :
    eavesdropperSignal G 0 z_e = z_e := by
  simp [eavesdropperSignal]

variable [Fintype Nr] [Fintype Ne]

/-- The channel Gram difference $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}
\in \mathbb{C}^{N_t \times N_t}$ between Bob's channel and Eve's channel. -/
def channelDiff (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) : Matrix Nt Nt ℂ :=
  Hᴴ * H - Gᴴ * G

/-- Definitional equation for `channelDiff`. -/
theorem channelDiff_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    channelDiff H G = Hᴴ * H - Gᴴ * G := rfl

/-- Negating `channelDiff H G` swaps the roles of `H` and `G`. -/
@[simp, grind =]
theorem neg_channelDiff (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    -channelDiff H G = Gᴴ * G - Hᴴ * H :=
  neg_sub _ _

/-- The channel Gram difference $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is
Hermitian. -/
theorem isHermitian_channelDiff (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    (channelDiff H G).IsHermitian :=
  (Matrix.isHermitian_conjTranspose_mul_self H).sub (Matrix.isHermitian_conjTranspose_mul_self G)

/-- Conjugate transpose of `channelDiff H G` equals `channelDiff H G`. -/
@[simp, grind =]
theorem conjTranspose_channelDiff (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    (channelDiff H G)ᴴ = channelDiff H G :=
  isHermitian_channelDiff H G

/-- A MIMO wiretap channel $(\mathbf{H}, \mathbf{G})$ is degraded when the channel Gram difference
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is positive semidefinite. -/
def IsDegradedChannel (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) : Prop :=
  (channelDiff H G).PosSemidef

/-- Definitional equation for `IsDegradedChannel`. -/
theorem isDegradedChannel_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    IsDegradedChannel H G = (channelDiff H G).PosSemidef := rfl

/-- Characterization of `IsDegradedChannel` via positive semidefiniteness of `channelDiff H G`. -/
@[simp, grind =]
theorem isDegradedChannel_iff {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} :
    IsDegradedChannel H G ↔ (channelDiff H G).PosSemidef := .rfl

/-- A MIMO wiretap channel $(\mathbf{H}, \mathbf{G})$ is reverse-degraded (meaning
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is negative semidefinite) when
$\mathbf{G}^\dagger \mathbf{G} - \mathbf{H}^\dagger \mathbf{H} \succeq \mathbf{0}$. -/
def IsReverseDegradedChannel (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) : Prop :=
  (Gᴴ * G - Hᴴ * H).PosSemidef

/-- Definitional equation for `IsReverseDegradedChannel`. -/
theorem isReverseDegradedChannel_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    IsReverseDegradedChannel H G = (Gᴴ * G - Hᴴ * H).PosSemidef := rfl

/-- Characterization of `IsReverseDegradedChannel`. -/
@[simp, grind =]
theorem isReverseDegradedChannel_iff {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} :
    IsReverseDegradedChannel H G ↔ (Gᴴ * G - Hᴴ * H).PosSemidef := .rfl

/-- `IsReverseDegradedChannel H G` holds if and only if `-channelDiff H G` is positive
semidefinite. -/
theorem isReverseDegradedChannel_iff_neg_channelDiff {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} :
    IsReverseDegradedChannel H G ↔ (-channelDiff H G).PosSemidef := by
  rw [neg_channelDiff]; rfl

/-- `IsReverseDegradedChannel H G` is equivalent to `IsDegradedChannel G H`. -/
theorem isReverseDegradedChannel_iff_isDegradedChannel_swap {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} : IsReverseDegradedChannel H G ↔ IsDegradedChannel G H := .rfl

/-- A MIMO wiretap channel $(\mathbf{H}, \mathbf{G})$ is non-degraded when
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is indefinite, i.e., neither
positive semidefinite nor negative semidefinite. -/
def IsNonDegradedChannel (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) : Prop :=
  ¬ IsDegradedChannel H G ∧ ¬ IsReverseDegradedChannel H G

/-- Definitional equation for `IsNonDegradedChannel`. -/
theorem isNonDegradedChannel_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    IsNonDegradedChannel H G = (¬ IsDegradedChannel H G ∧ ¬ IsReverseDegradedChannel H G) := rfl

/-- Characterization of `IsNonDegradedChannel`. -/
@[simp, grind =]
theorem isNonDegradedChannel_iff {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} :
    IsNonDegradedChannel H G ↔ ¬ IsDegradedChannel H G ∧ ¬ IsReverseDegradedChannel H G := .rfl

/-- If $(\mathbf{H}, \mathbf{G})$ is not reverse-degraded ($\mathbf{H}^\dagger \mathbf{H} -
\mathbf{G}^\dagger \mathbf{G}$ is not negative semidefinite), then the transmit antenna index type
`Nt` is nonempty. -/
theorem nonempty_of_not_isReverseDegradedChannel {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    (h : ¬ IsReverseDegradedChannel H G) : Nonempty Nt := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  apply h
  rw [isReverseDegradedChannel_iff]
  have hzero : Gᴴ * G - Hᴴ * H = 0 := Subsingleton.elim _ _
  rw [hzero]
  exact Matrix.PosSemidef.zero

/-- Any non-degraded channel $(\mathbf{H}, \mathbf{G})$ satisfies
`¬ IsReverseDegradedChannel H G`. -/
theorem not_isReverseDegradedChannel_of_isNonDegradedChannel {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} (h : IsNonDegradedChannel H G) : ¬ IsReverseDegradedChannel H G :=
  h.2

/-- If a channel is simultaneously degraded and reverse-degraded, then
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G} = \mathbf{0}$. -/
theorem channelDiff_eq_zero_of_isDegraded_of_isReverseDegraded {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} (hD : IsDegradedChannel H G) (hR : IsReverseDegradedChannel H G) :
    channelDiff H G = 0 := by
  have h1 : (0 : Matrix Nt Nt ℂ) ≤ channelDiff H G := hD.nonneg
  have h2 : channelDiff H G ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, neg_channelDiff]
    exact hR
  exact le_antisymm h2 h1

/-- Any nontrivial degraded channel ($\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}
\succeq \mathbf{0}$ and $\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G} \ne
\mathbf{0}$) satisfies `¬ IsReverseDegradedChannel H G`. -/
theorem not_isReverseDegradedChannel_of_isDegradedChannel_of_ne_zero {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} (hD : IsDegradedChannel H G) (hne : channelDiff H G ≠ 0) :
    ¬ IsReverseDegradedChannel H G :=
  fun hR ↦ hne (channelDiff_eq_zero_of_isDegraded_of_isReverseDegraded hD hR)

end SignalsAndChannels

/-! ### 2. Positive Semidefinite Trace/Determinant Helpers and Feasible Set $\mathcal{Q}(P_T)$ -/

section FeasibleSet

/-- For a positive semidefinite complex matrix $\mathbf{Q}$, every diagonal entry has nonnegative
real part. -/
theorem PosSemidef.diag_re_nonneg {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) (i : Nt) :
    0 ≤ (Q i i).re :=
  (RCLike.nonneg_iff.mp hQ.diag_nonneg).1

/-- For a positive semidefinite complex matrix $\mathbf{Q}$, every diagonal entry has zero
imaginary part. -/
theorem PosSemidef.diag_im_eq_zero {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) (i : Nt) :
    (Q i i).im = 0 :=
  (RCLike.nonneg_iff.mp hQ.diag_nonneg).2

/-- Scaling a positive semidefinite complex matrix by a nonnegative real scalar $c \ge 0$
preserves positive semidefiniteness. -/
theorem PosSemidef.real_smul {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • Q).PosSemidef := by
  have hcC : (0 : ℂ) ≤ (c : ℂ) := by
    rw [RCLike.nonneg_iff]; exact ⟨by simpa using hc, by simp⟩
  have hsmul : c • Q = (c : ℂ) • Q := by ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact hQ.smul hcC

/-- Scaling a positive semidefinite complex matrix by `(c : ℂ)` with $c \ge 0$ preserves positive
semidefiniteness. -/
theorem PosSemidef.ofReal_smul {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • Q).PosSemidef := by
  have hsmul : (c : ℂ) • Q = c • Q := by ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact PosSemidef.real_smul hQ hc

variable [Fintype Nt]

/-- For a positive semidefinite complex matrix $\mathbf{Q}$, $\mathrm{Re}\,\mathrm{tr}(\mathbf{Q})
\ge 0$. -/
theorem PosSemidef.trace_re_nonneg {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    0 ≤ (Q.trace).re :=
  (RCLike.nonneg_iff.mp hQ.trace_nonneg).1

/-- For a positive semidefinite complex matrix $\mathbf{Q}$, $\mathrm{Im}\,\mathrm{tr}(\mathbf{Q})
= 0$. -/
theorem PosSemidef.trace_im_eq_zero {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    (Q.trace).im = 0 :=
  (RCLike.nonneg_iff.mp hQ.trace_nonneg).2

/-- For a positive semidefinite complex matrix $\mathbf{Q}$, $\mathrm{tr}(\mathbf{Q})$ equals its
real part coerced to $\mathbb{C}$. -/
theorem PosSemidef.trace_eq_ofReal_re {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    Q.trace = ((Q.trace).re : ℂ) :=
  Complex.ext rfl (by simp [PosSemidef.trace_im_eq_zero hQ])

/-- For a positive semidefinite complex matrix $\mathbf{Q}$, $\mathrm{Re}\,\mathrm{tr}(\mathbf{Q})
= 0$ if and only if $\mathbf{Q} = \mathbf{0}$. -/
theorem PosSemidef.trace_re_eq_zero_iff {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    (Q.trace).re = 0 ↔ Q = 0 := by
  rw [← hQ.trace_eq_zero_iff]
  refine ⟨fun h ↦ Complex.ext h (PosSemidef.trace_im_eq_zero hQ), fun h ↦ by simp [h]⟩

/-- The sum-power constraint feasible set
$\mathcal{Q}(P_T) = \{\mathbf{Q} \in \mathbb{C}^{N_t \times N_t} :
\mathbf{Q} \succeq \mathbf{0} \text{ and } \mathrm{Re}\,\mathrm{tr}(\mathbf{Q}) \le P_T\}$. -/
def feasibleSet (P_T : ℝ) : Set (Matrix Nt Nt ℂ) :=
  {Q : Matrix Nt Nt ℂ | Q.PosSemidef ∧ (Q.trace).re ≤ P_T}

/-- Definitional equation for `feasibleSet`. -/
theorem feasibleSet_def (P_T : ℝ) :
    feasibleSet (Nt := Nt) P_T = {Q : Matrix Nt Nt ℂ | Q.PosSemidef ∧ (Q.trace).re ≤ P_T} := rfl

/-- Membership characterization for `feasibleSet P_T`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {P_T : ℝ} {Q : Matrix Nt Nt ℂ} :
    Q ∈ feasibleSet P_T ↔ Q.PosSemidef ∧ (Q.trace).re ≤ P_T := .rfl

/-- For $P_T \ge 0$, the zero covariance matrix $\mathbf{0}$ belongs to `feasibleSet P_T`. -/
theorem zero_mem_feasibleSet {P_T : ℝ} (hP : 0 ≤ P_T) :
    (0 : Matrix Nt Nt ℂ) ∈ feasibleSet (Nt := Nt) P_T :=
  ⟨Matrix.PosSemidef.zero, by simpa using hP⟩

/-- For $P_T \ge 0$, `feasibleSet P_T` is nonempty. -/
theorem nonempty_feasibleSet {P_T : ℝ} (hP : 0 ≤ P_T) :
    (feasibleSet (Nt := Nt) P_T).Nonempty :=
  ⟨0, zero_mem_feasibleSet hP⟩

/-- For $P_T < 0$, `feasibleSet P_T` is empty. -/
theorem feasibleSet_eq_empty_of_lt_zero {P_T : ℝ} (hP : P_T < 0) :
    feasibleSet (Nt := Nt) P_T = ∅ := by
  ext Q
  simp only [mem_feasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hQ
  exact not_le_of_gt (lt_of_lt_of_le hP (PosSemidef.trace_re_nonneg hQ))

/-- The feasible set $\mathcal{Q}(P_T)$ is convex. -/
theorem convex_feasibleSet (P_T : ℝ) : Convex ℝ (feasibleSet (Nt := Nt) P_T) := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  refine ⟨(PosSemidef.real_smul hQ₁.1 ha).add (PosSemidef.real_smul hQ₂.1 hb), ?_⟩
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : a * (Q₁.trace).re ≤ a * P_T := mul_le_mul_of_nonneg_left hQ₁.2 ha
  have h2 : b * (Q₂.trace).re ≤ b * P_T := mul_le_mul_of_nonneg_left hQ₂.2 hb
  have h3 : a * P_T + b * P_T = P_T := by rw [← add_mul, hab, one_mul]
  linarith

/-- The feasible set $\mathcal{Q}(P_T)$ is closed. -/
theorem isClosed_feasibleSet (P_T : ℝ) : IsClosed (feasibleSet (Nt := Nt) P_T) := by
  have hcont : Continuous (fun Q : Matrix Nt Nt ℂ ↦ (Q.trace).re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact isClosed_setOfPred_posSemidef.inter (isClosed_le hcont continuous_const)

open scoped Matrix.Norms.Frobenius in
/-- Under the Frobenius norm, every positive semidefinite matrix $\mathbf{Q}$ satisfies
$\|\mathbf{Q}\|_F \le \mathrm{Re}\,\mathrm{tr}(\mathbf{Q})$. -/
theorem PosSemidef.frobenius_norm_le_trace_re {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    ‖Q‖ ≤ (Q.trace).re := by
  classical
  let R : Matrix Nt Nt ℂ := CFC.sqrt Q
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hR_norm_sq : ‖R‖ ^ 2 = (Q.trace).re := by
    have h1 : ((‖R‖ ^ 2 : ℝ) : ℂ) = (Rᴴ * R).trace := by
      rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    have h2 : Rᴴ * R = Q := by rw [hR_psd.isHermitian.eq, hRR]
    rw [h2] at h1
    exact congrArg Complex.re h1
  calc ‖Q‖ = ‖R * R‖ := by rw [← hRR]
    _ ≤ ‖R‖ * ‖R‖ := norm_mul_le R R
    _ = ‖R‖ ^ 2 := (sq ‖R‖).symm
    _ = (Q.trace).re := hR_norm_sq

/-- Every entry of a positive semidefinite complex matrix $\mathbf{Q}$ is bounded in norm by
$\mathrm{Re}\,\mathrm{tr}(\mathbf{Q})$. -/
theorem PosSemidef.norm_apply_le_trace_re {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) (i j : Nt) :
    ‖Q i j‖ ≤ (Q.trace).re := by
  open scoped Matrix.Norms.Frobenius in
  exact (Matrix.norm_apply_le_frobenius_norm Q i j).trans (PosSemidef.frobenius_norm_le_trace_re hQ)

/-- The feasible set $\mathcal{Q}(P_T)$ is compact. -/
theorem isCompact_feasibleSet (P_T : ℝ) : IsCompact (feasibleSet (Nt := Nt) P_T) := by
  open scoped Matrix.Norms.Elementwise in
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_feasibleSet P_T) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix Nt Nt ℂ)]
  refine ⟨max P_T 0, fun Q hQ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (le_max_right P_T 0)]
  intro i j
  exact (PosSemidef.norm_apply_le_trace_re hQ.1 i j).trans
    (hQ.2.trans (le_max_left P_T 0))

end FeasibleSet

/-! ### 3. Secrecy Rate Objective $C_s(\mathbf{Q})$ and Secrecy Capacity $C_s$ -/

section SecrecyRateAndCapacity

/-- Every positive definite complex matrix $\mathbf{A}$ has positive real determinant
$\mathrm{Re}\,\det(\mathbf{A}) > 0$. -/
theorem PosDef.det_re_pos {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosDef) : 0 < (A.det).re := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

/-- Every positive definite complex matrix $\mathbf{A}$ has $\mathrm{Im}\,\det(\mathbf{A}) = 0$. -/
theorem PosDef.det_im_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosDef) : (A.det).im = 0 := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
  rfl

/-- For a positive definite complex matrix $\mathbf{A}$, $\det(\mathbf{A})$ equals its real part
coerced to $\mathbb{C}$. -/
theorem PosDef.coe_det_re {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosDef) : ((A.det).re : ℂ) = A.det :=
  Complex.ext rfl (by simp [PosDef.det_im_eq_zero hA])

/-- For any positive semidefinite covariance matrix $\mathbf{Q}$ and channel matrix $\mathbf{H}$,
$\mathbf{I} + \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger$ is positive definite. -/
theorem posDef_one_add_mul_conjTranspose [Fintype Nt] [Finite Nr] [DecidableEq Nr]
    (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    (1 + H * Q * Hᴴ).PosDef :=
  Matrix.PosDef.one.add_mul_posSemidef_mul_conjTranspose hQ H

variable [Fintype Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

/-- For any positive semidefinite covariance matrix $\mathbf{Q}$ and channel matrix $\mathbf{H}$,
$\mathbf{I} + \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger$ is invertible. -/
theorem isUnit_one_add_mul_conjTranspose (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) : IsUnit (1 + H * Q * Hᴴ) :=
  (posDef_one_add_mul_conjTranspose H hQ).isUnit

/-- For any positive semidefinite covariance matrix $\mathbf{Q}$ and channel matrix $\mathbf{H}$,
$\mathrm{Re}\,\det(\mathbf{I} + \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger) > 0$. -/
theorem det_re_one_add_mul_conjTranspose_pos (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) : 0 < ((1 + H * Q * Hᴴ).det).re :=
  PosDef.det_re_pos (posDef_one_add_mul_conjTranspose H hQ)

/-- The MIMO wiretap secrecy rate objective
$C_s(\mathbf{Q}) = \ln \mathrm{Re}\,\det(\mathbf{I} + \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger) -
\ln \mathrm{Re}\,\det(\mathbf{I} + \mathbf{G}\mathbf{Q}\mathbf{G}^\dagger)$. -/
noncomputable def secrecyRate (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (Q : Matrix Nt Nt ℂ) : ℝ :=
  Real.log ((1 + H * Q * Hᴴ).det).re - Real.log ((1 + G * Q * Gᴴ).det).re

/-- Definitional equation for `secrecyRate`. -/
theorem secrecyRate_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (Q : Matrix Nt Nt ℂ) :
    secrecyRate H G Q =
      Real.log ((1 + H * Q * Hᴴ).det).re - Real.log ((1 + G * Q * Gᴴ).det).re := rfl

/-- At the zero covariance matrix $\mathbf{Q} = \mathbf{0}$, $C_s(\mathbf{0}) = 0$. -/
@[simp, grind =]
theorem secrecyRate_zero (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    secrecyRate H G 0 = 0 := by
  simp [secrecyRate]

private theorem continuous_det_re_one_add_mul_conjTranspose (H : Matrix Nr Nt ℂ) :
    Continuous (fun Q : Matrix Nt Nt ℂ ↦ ((1 + H * Q * Hᴴ).det).re) := by
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  exact continuous_const.add
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)

/-- The secrecy rate $C_s(\mathbf{Q})$ is continuous on the positive semidefinite cone
$\{\mathbf{Q} : \mathbf{Q} \succeq \mathbf{0}\}$. -/
theorem continuousOn_secrecyRate (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    ContinuousOn (secrecyRate H G) {Q : Matrix Nt Nt ℂ | Q.PosSemidef} := by
  refine ContinuousOn.sub ?_ ?_
  · exact (continuous_det_re_one_add_mul_conjTranspose H).continuousOn.log
      fun Q hQ ↦ (det_re_one_add_mul_conjTranspose_pos H hQ).ne'
  · exact (continuous_det_re_one_add_mul_conjTranspose G).continuousOn.log
      fun Q hQ ↦ (det_re_one_add_mul_conjTranspose_pos G hQ).ne'

/-- The secrecy rate $C_s(\mathbf{Q})$ is continuous on the feasible set $\mathcal{Q}(P_T)$. -/
theorem continuousOn_secrecyRate_feasibleSet (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    (P_T : ℝ) : ContinuousOn (secrecyRate H G) (feasibleSet P_T) :=
  (continuousOn_secrecyRate H G).mono fun _ hQ ↦ hQ.1

/-- The secrecy capacity under sum-power constraint $P_T$:
$C_s(P_T) = \sup \{C_s(\mathbf{Q}) : \mathbf{Q} \in \mathcal{Q}(P_T)\}$. -/
noncomputable def secrecyCapacity (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ) : ℝ :=
  sSup (secrecyRate H G '' feasibleSet P_T)

/-- Definitional equation for `secrecyCapacity`. -/
theorem secrecyCapacity_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ) :
    secrecyCapacity H G P_T = sSup (secrecyRate H G '' feasibleSet P_T) := rfl

/-- The image of $\mathcal{Q}(P_T)$ under `secrecyRate H G` is bounded above. -/
theorem bddAbove_image_secrecyRate (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ) :
    BddAbove (secrecyRate H G '' feasibleSet P_T) :=
  ((isCompact_feasibleSet P_T).image_of_continuousOn
    (continuousOn_secrecyRate_feasibleSet H G P_T)).bddAbove

/-- For every feasible covariance matrix $\mathbf{Q} \in \mathcal{Q}(P_T)$,
$C_s(\mathbf{Q}) \le C_s(P_T)$. -/
theorem le_secrecyCapacity_of_mem_feasibleSet (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T : ℝ} {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T) :
    secrecyRate H G Q ≤ secrecyCapacity H G P_T :=
  le_csSup (bddAbove_image_secrecyRate H G P_T) (Set.mem_image_of_mem _ hQ)

/-- For $P_T \ge 0$, the secrecy capacity is nonnegative ($C_s(P_T) \ge 0$). -/
theorem secrecyCapacity_nonneg (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T : ℝ}
    (hP : 0 ≤ P_T) : 0 ≤ secrecyCapacity H G P_T := by
  simpa only [secrecyRate_zero] using
    le_secrecyCapacity_of_mem_feasibleSet H G (zero_mem_feasibleSet hP)

/-- For $P_T \ge 0$, the secrecy rate maximization problem attains its global maximum on
$\mathcal{Q}(P_T)$ at some $\mathbf{Q}^\star \in \mathcal{Q}(P_T)$ with
$C_s(\mathbf{Q}^\star) = C_s(P_T)$. -/
theorem exists_isMaxOn_secrecyRate (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T : ℝ}
    (hP : 0 ≤ P_T) :
    ∃ Q ∈ feasibleSet P_T,
      IsMaxOn (secrecyRate H G) (feasibleSet P_T) Q ∧
        secrecyRate H G Q = secrecyCapacity H G P_T := by
  obtain ⟨Q, hQ, hmax⟩ := (isCompact_feasibleSet P_T).exists_isMaxOn (nonempty_feasibleSet hP)
    (continuousOn_secrecyRate_feasibleSet H G P_T)
  refine ⟨Q, hQ, hmax, le_antisymm (le_secrecyCapacity_of_mem_feasibleSet H G hQ) ?_⟩
  refine csSup_le ((nonempty_feasibleSet hP).image _) ?_
  rintro _ ⟨Q', hQ', rfl⟩
  exact hmax hQ'

end SecrecyRateAndCapacity

/-! ### 4. Spectral Determinant Factorization, Loewner Monotonicity, and Reverse-Degraded Case -/

section ReverseDegradedAndDeterminant

/-- For any Hermitian matrix $\mathbf{C} \in \mathbb{C}^{n \times n}$ and real scalar $t \in
\mathbb{R}$, $\det(\mathbf{I} + t\mathbf{C}) = \prod_i (1 + t \lambda_i(\mathbf{C}))$. -/
theorem IsHermitian.det_one_add_smul_eq_prod_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℂ} (hC : C.IsHermitian) (t : ℝ) :
    ((1 : Matrix n n ℂ) + (t : ℂ) • C).det =
      ((∏ i : n, (1 + t * hC.eigenvalues i) : ℝ) : ℂ) := by
  let U : Matrix n n ℂ := hC.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hC_spec : C = U * Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) * star U :=
    hC.spectral_theorem
  let D : Matrix n n ℂ :=
    Matrix.diagonal (fun i : n ↦ ((1 + t * hC.eigenvalues i : ℝ) : ℂ))
  have hD_eq : (1 : Matrix n n ℂ) + (t : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) =
      D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Matrix.one_apply_ne]
  have hfac : (1 : Matrix n n ℂ) + (t : ℂ) • C = U * D * star U := by
    calc (1 : Matrix n n ℂ) + (t : ℂ) • C
        = U * 1 * star U +
            (t : ℂ) • (U * Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) * star U) := by
          rw [Matrix.mul_one, hU_mul, ← hC_spec]
      _ = U * (1 + (t : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues)) * star U := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
      _ = U * D * star U := by rw [hD_eq]
  have hdetU : (U * star U).det = 1 := by rw [hU_mul, Matrix.det_one]
  rw [Matrix.det_mul] at hdetU
  calc ((1 : Matrix n n ℂ) + (t : ℂ) • C).det
      = (U * D * star U).det := by rw [hfac]
    _ = D.det * (U.det * (star U).det) := by simp only [Matrix.det_mul]; ring
    _ = D.det := by rw [hdetU, mul_one]
    _ = ((∏ i : n, (1 + t * hC.eigenvalues i) : ℝ) : ℂ) := by
        simp [D, Matrix.det_diagonal]

/-- Real part of $\det(\mathbf{I} + t\mathbf{C})$ for a Hermitian matrix $\mathbf{C}$ and
$t \in \mathbb{R}$. -/
theorem IsHermitian.det_re_one_add_smul_eq_prod_eigenvalues {n : Type*} [Fintype n]
    [DecidableEq n] {C : Matrix n n ℂ} (hC : C.IsHermitian) (t : ℝ) :
    (((1 : Matrix n n ℂ) + (t : ℂ) • C).det).re = ∏ i : n, (1 + t * hC.eigenvalues i) := by
  rw [IsHermitian.det_one_add_smul_eq_prod_eigenvalues hC t, Complex.ofReal_re]

/-- For a positive semidefinite matrix $\mathbf{C} \in \mathbb{C}^{n \times n}$,
$\mathrm{Re}\,\det(\mathbf{I} + \mathbf{C}) \ge 1$. -/
theorem PosSemidef.one_le_det_re_one_add {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℂ} (hC : C.PosSemidef) : 1 ≤ (((1 : Matrix n n ℂ) + C).det).re := by
  have h1 : (1 : Matrix n n ℂ) + C = 1 + ((1 : ℝ) : ℂ) • C := by simp
  rw [h1, IsHermitian.det_re_one_add_smul_eq_prod_eigenvalues hC.isHermitian 1]
  suffices ∀ s : Finset n, 1 ≤ ∏ i ∈ s, (1 + 1 * hC.isHermitian.eigenvalues i) from
    this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.prod_cons]
    nlinarith [hC.eigenvalues_nonneg i]

/-- **Whitening determinant factorization**: for a positive definite matrix $\mathbf{A} \in
\mathbb{C}^{n \times n}$ and $\mathbf{S} = (\mathbf{A}^{-1})^{1/2}$, $\mathbf{S}$ is Hermitian,
$\mathbf{S}^2 = \mathbf{A}^{-1}$, $\mathbf{S}\mathbf{A}\mathbf{S} = \mathbf{I}$, and every matrix
$\mathbf{X} \in \mathbb{C}^{n \times n}$ satisfies
$\mathrm{Re}\,\det(\mathbf{X}) =
\mathrm{Re}\,\det(\mathbf{S}\mathbf{X}\mathbf{S}) \cdot \mathrm{Re}\,\det(\mathbf{A})$. -/
theorem PosDef.whitening_sqrt_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosDef) :
    let S : Matrix n n ℂ := CFC.sqrt A⁻¹
    S.PosSemidef ∧ S.IsHermitian ∧ S * S = A⁻¹ ∧ S * A * S = 1 ∧
      ∀ X : Matrix n n ℂ, (X.det).re = ((S * X * S).det).re * (A.det).re := by
  let S : Matrix n n ℂ := CFC.sqrt A⁻¹
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hSAS : S * A * S = 1 := by
    calc S * A * S = S * A * S * (A⁻¹ * A) := by
          rw [Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one]
      _ = S * (A * (S * S)) * S * A := by
          rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = S * (A * A⁻¹) * S * A := by rw [hSS]
      _ = (S * S) * A := by rw [Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]
      _ = 1 := by rw [hSS, Matrix.nonsing_inv_mul A hAdet]
  refine ⟨hS_psd, hS_herm, hSS, hSAS, fun X ↦ ?_⟩
  have hdetX : X.det = (S * X * S).det * A.det := by
    calc X.det = X.det * (1 : Matrix n n ℂ).det := by rw [Matrix.det_one, mul_one]
      _ = X.det * (S * A * S).det := by rw [hSAS]
      _ = (S * X * S).det * A.det := by simp only [Matrix.det_mul]; ring
  rw [hdetX, ← PosDef.coe_det_re hA, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

/-- **Loewner monotonicity of the determinant**: if $\mathbf{A}$ is positive definite and
$\mathbf{B} - \mathbf{A}$ is positive semidefinite, then
$0 < \mathrm{Re}\,\det(\mathbf{A}) \le \mathrm{Re}\,\det(\mathbf{B})$. -/
theorem det_re_mono_of_posDef_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    0 < (A.det).re ∧ (A.det).re ≤ (B.det).re := by
  obtain ⟨_, hS_herm, _, hSAS, hdet⟩ := PosDef.whitening_sqrt_inv hA
  let S : Matrix n n ℂ := CFC.sqrt A⁻¹
  have hC : (S * (B - A) * S).PosSemidef := by
    have hC' : (Sᴴ * (B - A) * S).PosSemidef := hBA.conjTranspose_mul_mul_same S
    rwa [hS_herm.eq] at hC'
  have hSBS : S * B * S = 1 + S * (B - A) * S := by
    calc S * B * S = S * (A + (B - A)) * S := by rw [add_sub_cancel]
      _ = S * A * S + S * (B - A) * S := by simp only [Matrix.mul_add, Matrix.add_mul]
      _ = 1 + S * (B - A) * S := by rw [hSAS]
  have hA_pos : 0 < (A.det).re := PosDef.det_re_pos hA
  refine ⟨hA_pos, ?_⟩
  rw [hdet B, hSBS]
  exact le_mul_of_one_le_left hA_pos.le (PosSemidef.one_le_det_re_one_add hC)

variable [Fintype Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

/-- **Sylvester's determinant identity for MIMO covariance capacity**: for any positive
semidefinite $\mathbf{Q} \in \mathbb{C}^{N_t \times N_t}$ with $\mathbf{R} = \mathbf{Q}^{1/2}$,
$\det(\mathbf{I}_{N_r} + \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger) =
\det(\mathbf{I}_{N_t} + \mathbf{R}\mathbf{H}^\dagger \mathbf{H}\mathbf{R})$. -/
theorem PosSemidef.det_one_add_mul_conjTranspose_eq_det_sqrt [DecidableEq Nt]
    {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) (H : Matrix Nr Nt ℂ) :
    ((1 : Matrix Nr Nr ℂ) + H * Q * Hᴴ).det =
      ((1 : Matrix Nt Nt ℂ) + CFC.sqrt Q * (Hᴴ * H) * CFC.sqrt Q).det := by
  have hRR : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have h1 : H * Q * Hᴴ = (H * CFC.sqrt Q) * (1 : Matrix Nt Nt ℂ) * (CFC.sqrt Q * Hᴴ) := by
    simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt Q) (CFC.sqrt Q) Hᴴ, hRR]
  have h2 : (CFC.sqrt Q * Hᴴ) * (1 : Matrix Nr Nr ℂ)⁻¹ * (H * CFC.sqrt Q) =
      CFC.sqrt Q * (Hᴴ * H) * CFC.sqrt Q := by
    simp only [inv_one, Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, Matrix.det_add_mul_mul_eq_mul_det (H * CFC.sqrt Q) (CFC.sqrt Q * Hᴴ)
    isUnit_one isUnit_one, h2]
  simp only [Matrix.det_one, one_mul, inv_one]

/-- If the channel $(\mathbf{H}, \mathbf{G})$ is reverse-degraded
($\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G} \preceq \mathbf{0}$), then
$C_s(\mathbf{Q}) \le 0$ for every positive semidefinite covariance matrix
$\mathbf{Q} \succeq \mathbf{0}$. -/
theorem secrecyRate_nonpos_of_isReverseDegradedChannel {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    (hRev : IsReverseDegradedChannel H G) {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    secrecyRate H G Q ≤ 0 := by
  classical
  let R : Matrix Nt Nt ℂ := CFC.sqrt Q
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  let A : Matrix Nt Nt ℂ := 1 + R * (Hᴴ * H) * R
  let B : Matrix Nt Nt ℂ := 1 + R * (Gᴴ * G) * R
  have hA_posDef : A.PosDef := by
    have hpsd' : (Rᴴ * (Hᴴ * H) * R).PosSemidef :=
      (Matrix.posSemidef_conjTranspose_mul_self H).conjTranspose_mul_mul_same R
    rw [hR_herm.eq] at hpsd'
    exact Matrix.PosDef.one.add_posSemidef hpsd'
  have hBA_psd : (B - A).PosSemidef := by
    have hsub : B - A = Rᴴ * (Gᴴ * G - Hᴴ * H) * R := by
      rw [hR_herm.eq]; simp only [A, B, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsub]
    exact hRev.conjTranspose_mul_mul_same R
  obtain ⟨hA_det_pos, hAB_det_le⟩ := det_re_mono_of_posDef_of_posSemidef hA_posDef hBA_psd
  rw [secrecyRate_def, sub_nonpos,
    PosSemidef.det_one_add_mul_conjTranspose_eq_det_sqrt hQ H,
    PosSemidef.det_one_add_mul_conjTranspose_eq_det_sqrt hQ G]
  exact Real.log_le_log hA_det_pos hAB_det_le

/-- If the channel $(\mathbf{H}, \mathbf{G})$ is reverse-degraded, then
$\mathbf{Q} = \mathbf{0}$ is a global maximizer of `secrecyRate H G` on $\mathcal{Q}(P_T)$. -/
theorem isMaxOn_zero_of_isReverseDegradedChannel {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ}
    (hRev : IsReverseDegradedChannel H G) (P_T : ℝ) :
    IsMaxOn (secrecyRate H G) (feasibleSet P_T) 0 := by
  intro Q hQ
  rw [secrecyRate_zero]
  exact secrecyRate_nonpos_of_isReverseDegradedChannel hRev hQ.1

/-- **Reverse-degraded zero-capacity theorem**: if
$\mathbf{H}^\dagger \mathbf{H} - \mathbf{G}^\dagger \mathbf{G}$ is negative semidefinite and
$P_T \ge 0$, then the secrecy capacity $C_s(P_T)$ is zero. -/
theorem secrecyCapacity_eq_zero_of_isReverseDegradedChannel {H : Matrix Nr Nt ℂ}
    {G : Matrix Ne Nt ℂ} (hRev : IsReverseDegradedChannel H G) {P_T : ℝ} (hP : 0 ≤ P_T) :
    secrecyCapacity H G P_T = 0 := by
  refine le_antisymm ?_ (secrecyCapacity_nonneg H G hP)
  refine csSup_le ((nonempty_feasibleSet hP).image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact secrecyRate_nonpos_of_isReverseDegradedChannel hRev hQ.1

end ReverseDegradedAndDeterminant

/-! ### 5. Gradient $\nabla C_s(\mathbf{Q})$, Directional Derivative, Lagrangian, and KKT System -/

section GradientAndKKT

variable [Fintype Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

/-- Legitimate receiver information matrix
$\boldsymbol{\Phi}(\mathbf{Q}) =
\mathbf{H}^\dagger (\mathbf{I} + \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger)^{-1}\mathbf{H}$. -/
noncomputable def phiMatrix (H : Matrix Nr Nt ℂ) (Q : Matrix Nt Nt ℂ) : Matrix Nt Nt ℂ :=
  Hᴴ * (1 + H * Q * Hᴴ)⁻¹ * H

/-- Definitional equation for `phiMatrix`. -/
theorem phiMatrix_def (H : Matrix Nr Nt ℂ) (Q : Matrix Nt Nt ℂ) :
    phiMatrix H Q = Hᴴ * (1 + H * Q * Hᴴ)⁻¹ * H := rfl

/-- Eavesdropper information matrix
$\boldsymbol{\Psi}(\mathbf{Q}) =
\mathbf{G}^\dagger (\mathbf{I} + \mathbf{G}\mathbf{Q}\mathbf{G}^\dagger)^{-1}\mathbf{G}$. -/
noncomputable def psiMatrix (G : Matrix Ne Nt ℂ) (Q : Matrix Nt Nt ℂ) : Matrix Nt Nt ℂ :=
  Gᴴ * (1 + G * Q * Gᴴ)⁻¹ * G

/-- Definitional equation for `psiMatrix`. -/
theorem psiMatrix_def (G : Matrix Ne Nt ℂ) (Q : Matrix Nt Nt ℂ) :
    psiMatrix G Q = Gᴴ * (1 + G * Q * Gᴴ)⁻¹ * G := rfl

/-- Gradient of the secrecy rate objective
$\nabla C_s(\mathbf{Q}) = \boldsymbol{\Phi}(\mathbf{Q}) - \boldsymbol{\Psi}(\mathbf{Q}) =
\mathbf{H}^\dagger (\mathbf{I} + \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger)^{-1}\mathbf{H} -
\mathbf{G}^\dagger (\mathbf{I} + \mathbf{G}\mathbf{Q}\mathbf{G}^\dagger)^{-1}\mathbf{G}$. -/
noncomputable def secrecyGrad (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (Q : Matrix Nt Nt ℂ) :
    Matrix Nt Nt ℂ :=
  phiMatrix H Q - psiMatrix G Q

/-- Definitional equation for `secrecyGrad`. -/
theorem secrecyGrad_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (Q : Matrix Nt Nt ℂ) :
    secrecyGrad H G Q = phiMatrix H Q - psiMatrix G Q := rfl

/-- At $\mathbf{Q} = \mathbf{0}$,
$\boldsymbol{\Phi}(\mathbf{0}) = \mathbf{H}^\dagger \mathbf{H}$. -/
@[simp, grind =]
theorem phiMatrix_zero (H : Matrix Nr Nt ℂ) : phiMatrix H 0 = Hᴴ * H := by
  simp [phiMatrix]

/-- At $\mathbf{Q} = \mathbf{0}$,
$\boldsymbol{\Psi}(\mathbf{0}) = \mathbf{G}^\dagger \mathbf{G}$. -/
@[simp, grind =]
theorem psiMatrix_zero (G : Matrix Ne Nt ℂ) : psiMatrix G 0 = Gᴴ * G := by
  simp [psiMatrix]

/-- At $\mathbf{Q} = \mathbf{0}$, $\nabla C_s(\mathbf{0}) = \mathbf{H}^\dagger \mathbf{H} -
\mathbf{G}^\dagger \mathbf{G}$. -/
@[simp, grind =]
theorem secrecyGrad_zero (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    secrecyGrad H G 0 = channelDiff H G := by
  simp [secrecyGrad, channelDiff]

/-- For $\mathbf{Q} \succeq \mathbf{0}$, $\boldsymbol{\Phi}(\mathbf{Q})$ is positive
semidefinite. -/
theorem posSemidef_phiMatrix (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    (phiMatrix H Q).PosSemidef :=
  (posDef_one_add_mul_conjTranspose H hQ).inv.posSemidef.conjTranspose_mul_mul_same H

/-- For $\mathbf{Q} \succeq \mathbf{0}$, $\boldsymbol{\Psi}(\mathbf{Q})$ is positive
semidefinite. -/
theorem posSemidef_psiMatrix (G : Matrix Ne Nt ℂ) {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    (psiMatrix G Q).PosSemidef :=
  (posDef_one_add_mul_conjTranspose G hQ).inv.posSemidef.conjTranspose_mul_mul_same G

/-- For $\mathbf{Q} \succeq \mathbf{0}$, $\boldsymbol{\Phi}(\mathbf{Q})$ is Hermitian. -/
theorem isHermitian_phiMatrix (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    (phiMatrix H Q).IsHermitian :=
  (posSemidef_phiMatrix H hQ).isHermitian

/-- For $\mathbf{Q} \succeq \mathbf{0}$, $\boldsymbol{\Psi}(\mathbf{Q})$ is Hermitian. -/
theorem isHermitian_psiMatrix (G : Matrix Ne Nt ℂ) {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    (psiMatrix G Q).IsHermitian :=
  (posSemidef_psiMatrix G hQ).isHermitian

/-- For $\mathbf{Q} \succeq \mathbf{0}$, $\nabla C_s(\mathbf{Q})$ is Hermitian. -/
theorem isHermitian_secrecyGrad (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) : (secrecyGrad H G Q).IsHermitian :=
  (isHermitian_phiMatrix H hQ).sub (isHermitian_psiMatrix G hQ)

/-- Directional derivative of the single-user log-determinant rate
$t \mapsto \ln \mathrm{Re}\,\det(\mathbf{I} + \mathbf{H}(\mathbf{Q} + t\boldsymbol{\Delta})
\mathbf{H}^\dagger)$ at $t = 0$ along any Hermitian perturbation $\boldsymbol{\Delta}$. -/
theorem hasDerivAt_log_det_one_add_mul_conjTranspose (H : Matrix Nr Nt ℂ) {Q Δ : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) (hΔ : Δ.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ Real.log ((1 + H * (Q + (t : ℂ) • Δ) * Hᴴ).det).re)
      (((phiMatrix H Q * Δ).trace).re) 0 := by
  let M : Matrix Nr Nr ℂ := 1 + H * Q * Hᴴ
  have hM : M.PosDef := posDef_one_add_mul_conjTranspose H hQ
  let B : Matrix Nr Nr ℂ := H * Δ * Hᴴ
  have hB : B.IsHermitian := by
    have hB' := Matrix.isHermitian_conjTranspose_mul_mul Hᴴ hΔ
    rwa [Matrix.conjTranspose_conjTranspose] at hB'
  let S : Matrix Nr Nr ℂ := CFC.sqrt M⁻¹
  obtain ⟨_, hS_herm, hSS, hSMS, hdetM⟩ := PosDef.whitening_sqrt_inv hM
  change S.IsHermitian at hS_herm
  change S * S = M⁻¹ at hSS
  change S * M * S = 1 at hSMS
  let C : Matrix Nr Nr ℂ := S * B * S
  have hC : C.IsHermitian := by
    have hC' := Matrix.isHermitian_conjTranspose_mul_mul S hB
    rwa [hS_herm.eq] at hC'
  have hdet_eq (t : ℝ) :
      ((1 + H * (Q + (t : ℂ) • Δ) * Hᴴ).det).re =
        (∏ i : Nr, (1 + t * hC.eigenvalues i)) * (M.det).re := by
    have hlin : (1 : Matrix Nr Nr ℂ) + H * (Q + (t : ℂ) • Δ) * Hᴴ = M + (t : ℂ) • B := by
      simp only [M, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, add_assoc]
    have hconj : S * (M + (t : ℂ) • B) * S = 1 + (t : ℂ) • C := by
      calc S * (M + (t : ℂ) • B) * S
          = S * M * S + (t : ℂ) • (S * B * S) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = 1 + (t : ℂ) • C := by rw [hSMS]
    rw [hlin, hdetM (M + (t : ℂ) • B), hconj,
      IsHermitian.det_re_one_add_smul_eq_prod_eigenvalues hC t]
  have hprod_deriv :
      HasDerivAt (fun t : ℝ ↦ ∏ i : Nr, (1 + t * hC.eigenvalues i))
        (∑ i : Nr, hC.eigenvalues i) 0 := by
    have hfac (i : Nr) (_ : i ∈ (Finset.univ : Finset Nr)) :
        HasDerivAt (fun t : ℝ ↦ 1 + t * hC.eigenvalues i) (hC.eigenvalues i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (hC.eigenvalues i)).const_add 1
    convert HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset Nr)) hfac using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod_one : (∏ j ∈ Finset.univ.erase i, (1 + (0 : ℝ) * hC.eigenvalues j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by ring
    rw [hprod_one, one_smul]
  have htrace_eq : (∑ i : Nr, hC.eigenvalues i) = ((phiMatrix H Q * Δ).trace).re := by
    have h1 : C.trace = ∑ i : Nr, (hC.eigenvalues i : ℂ) := hC.trace_eq_sum_eigenvalues
    have h2 : (C.trace).re = ∑ i : Nr, hC.eigenvalues i := by
      rw [h1, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
    have h3 : C.trace = (phiMatrix H Q * Δ).trace := by
      calc C.trace = (S * B * S).trace := rfl
        _ = ((S * S) * B).trace := by
            rw [← Matrix.trace_mul_cycle B S S, Matrix.mul_assoc, Matrix.trace_mul_comm B (S * S)]
        _ = (M⁻¹ * (H * Δ) * Hᴴ).trace := by rw [hSS]; simp only [B, Matrix.mul_assoc]
        _ = (Hᴴ * M⁻¹ * (H * Δ)).trace := by rw [Matrix.trace_mul_cycle M⁻¹ (H * Δ) Hᴴ]
        _ = (phiMatrix H Q * Δ).trace := by simp only [phiMatrix, M, Matrix.mul_assoc]
    rw [← h2, h3]
  rw [← htrace_eq]
  have hM_pos : 0 < (M.det).re := PosDef.det_re_pos hM
  have hinner : HasDerivAt (fun t : ℝ ↦ (∏ i : Nr, (1 + t * hC.eigenvalues i)) * (M.det).re)
      ((∑ i : Nr, hC.eigenvalues i) * (M.det).re) 0 :=
    hprod_deriv.mul_const (M.det).re
  have hval0 : (∏ i : Nr, (1 + (0 : ℝ) * hC.eigenvalues i)) * (M.det).re = (M.det).re := by
    simp
  have hlog := hinner.log (by rw [hval0]; exact hM_pos.ne')
  rw [hval0, mul_div_cancel_right₀ _ hM_pos.ne'] at hlog
  have hfn :
      (fun t : ℝ ↦ Real.log ((1 + H * (Q + (t : ℂ) • Δ) * Hᴴ).det).re) =
        fun t : ℝ ↦ Real.log ((∏ i : Nr, (1 + t * hC.eigenvalues i)) * (M.det).re) :=
    funext fun t ↦ congrArg Real.log (hdet_eq t)
  rw [hfn]
  exact hlog

/-- **Exact directional derivative of the secrecy rate objective**: for any positive semidefinite
covariance matrix $\mathbf{Q} \succeq \mathbf{0}$ and Hermitian direction $\boldsymbol{\Delta}$,
$\frac{d}{dt}\big|_{t=0} C_s(\mathbf{Q} + t\boldsymbol{\Delta}) =
\mathrm{Re}\,\mathrm{tr}(\nabla C_s(\mathbf{Q})\boldsymbol{\Delta})$. -/
theorem hasDerivAt_secrecyRate (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {Q Δ : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) (hΔ : Δ.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ secrecyRate H G (Q + (t : ℂ) • Δ))
      (((secrecyGrad H G Q * Δ).trace).re) 0 := by
  have hsub : (((secrecyGrad H G Q * Δ).trace).re) =
      (((phiMatrix H Q * Δ).trace).re) - (((psiMatrix G Q * Δ).trace).re) := by
    simp [secrecyGrad, Matrix.sub_mul]
  rw [hsub]
  exact (hasDerivAt_log_det_one_add_mul_conjTranspose H hQ hΔ).sub
    (hasDerivAt_log_det_one_add_mul_conjTranspose G hQ hΔ)

/-- Lagrangian function of the secrecy rate maximization problem:
$\mathcal{L}(\mathbf{Q}, \mathbf{Z}, \lambda) =
C_s(\mathbf{Q}) - \lambda(\mathrm{Re}\,\mathrm{tr}(\mathbf{Q}) - P_T) +
\mathrm{Re}\,\mathrm{tr}(\mathbf{Q}\mathbf{Z})$. -/
noncomputable def lagrangian (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ)
    (Q Z : Matrix Nt Nt ℂ) (lam : ℝ) : ℝ :=
  secrecyRate H G Q - lam * ((Q.trace).re - P_T) + ((Q * Z).trace).re

/-- Definitional equation for `lagrangian`. -/
theorem lagrangian_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ)
    (Q Z : Matrix Nt Nt ℂ) (lam : ℝ) :
    lagrangian H G P_T Q Z lam =
      secrecyRate H G Q - lam * ((Q.trace).re - P_T) + ((Q * Z).trace).re := rfl

/-- First-order variational stationarity of $\mathbf{Q} \in \mathcal{Q}(P_T)$ for the secrecy
rate maximization problem: $\mathbf{Q} \in \mathcal{Q}(P_T)$ and
$\mathrm{Re}\,\mathrm{tr}(\nabla C_s(\mathbf{Q})(\mathbf{Q}' - \mathbf{Q})) \le 0$ for all
$\mathbf{Q}' \in \mathcal{Q}(P_T)$. -/
def IsStationaryPoint (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ)
    (Q : Matrix Nt Nt ℂ) : Prop :=
  Q ∈ feasibleSet P_T ∧
    ∀ Q' ∈ feasibleSet P_T, ((secrecyGrad H G Q * (Q' - Q)).trace).re ≤ 0

/-- Definitional equation for `IsStationaryPoint`. -/
theorem isStationaryPoint_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ)
    (Q : Matrix Nt Nt ℂ) :
    IsStationaryPoint H G P_T Q =
      (Q ∈ feasibleSet P_T ∧
        ∀ Q' ∈ feasibleSet P_T, ((secrecyGrad H G Q * (Q' - Q)).trace).re ≤ 0) := rfl

/-- Characterization of `IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q : Matrix Nt Nt ℂ} :
    IsStationaryPoint H G P_T Q ↔
      Q ∈ feasibleSet P_T ∧
        ∀ Q' ∈ feasibleSet P_T, ((secrecyGrad H G Q * (Q' - Q)).trace).re ≤ 0 := .rfl

/-- Every local maximizer $\mathbf{Q} \in \mathcal{Q}(P_T)$ of `secrecyRate H G` on
$\mathcal{Q}(P_T)$ is a first-order stationary point. -/
theorem isStationaryPoint_of_isLocalMaxOn {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T)
    (hmax : IsLocalMaxOn (secrecyRate H G) (feasibleSet P_T) Q) :
    IsStationaryPoint H G P_T Q := by
  refine ⟨hQ, fun Q' hQ' ↦ ?_⟩
  let Δ : Matrix Nt Nt ℂ := Q' - Q
  have hΔ : Δ.IsHermitian := hQ'.1.isHermitian.sub hQ.1.isHermitian
  have hderiv := hasDerivAt_secrecyRate H G hQ.1 hΔ
  have hlim := hderiv.tendsto_slope_zero_right
  let γ : ℝ → Matrix Nt Nt ℂ := fun t ↦ Q + (t : ℂ) • Δ
  have hγ_cont : Continuous γ :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
  have hγ_mem : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), γ t ∈ feasibleSet P_T := by
    refine Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have hcomb : γ t = (1 - t) • Q + t • Q' := by
      ext i j
      simp only [γ, Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul]
      push_cast
      ring
    rw [hcomb]
    exact convex_feasibleSet P_T hQ hQ' (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  have hγ_tendsto :
      Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin Q (feasibleSet P_T)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ hγ_mem
    have h0 : Filter.Tendsto γ (nhds 0) (nhds Q) := by
      simpa [γ] using hγ_cont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), secrecyRate H G (γ t) ≤ secrecyRate H G Q :=
    hγ_tendsto.eventually hmax
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      t⁻¹ • (secrecyRate H G (Q + ((0 + t : ℝ) : ℂ) • Δ) -
        secrecyRate H G (Q + ((0 : ℝ) : ℂ) • Δ)) ≤ 0 := by
    filter_upwards [hle_ev, Ioc_mem_nhdsGT zero_lt_one] with t hle ht
    have hle' : secrecyRate H G (Q + ((0 + t : ℝ) : ℂ) • Δ) ≤
        secrecyRate H G (Q + ((0 : ℝ) : ℂ) • Δ) := by
      simpa [γ] using hle
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr hle')
  exact le_of_tendsto hlim hev

/-- Every global maximizer $\mathbf{Q} \in \mathcal{Q}(P_T)$ of `secrecyRate H G` on
$\mathcal{Q}(P_T)$ is a first-order stationary point. -/
theorem isStationaryPoint_of_isMaxOn {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T)
    (hmax : IsMaxOn (secrecyRate H G) (feasibleSet P_T) Q) :
    IsStationaryPoint H G P_T Q :=
  isStationaryPoint_of_isLocalMaxOn hQ hmax.isLocalMaxOn

private theorem mul_vecMulVec_eq (Z : Matrix Nt Nt ℂ) (v w : Nt → ℂ) :
    Z * Matrix.vecMulVec v w = Matrix.vecMulVec (Z *ᵥ v) w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, ← mul_assoc,
    ← Finset.sum_mul]

variable [DecidableEq Nt]

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for the secrecy rate maximization problem on
$\mathcal{Q}(P_T)$ with primal covariance matrix $\mathbf{Q} \in \mathbb{C}^{N_t \times N_t}$,
positive semidefinite multiplier $\mathbf{Z} \in \mathbb{C}^{N_t \times N_t}$, and sum-power
multiplier $\lambda \in \mathbb{R}$. -/
structure IsKKTPoint (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) (P_T : ℝ)
    (Q Z : Matrix Nt Nt ℂ) (lam : ℝ) : Prop where
  /-- First-order Lagrangian stationarity:
  $\nabla C_s(\mathbf{Q}) - \lambda \mathbf{I} + \mathbf{Z} = \mathbf{0}$. -/
  stationary : secrecyGrad H G Q - (lam : ℂ) • (1 : Matrix Nt Nt ℂ) + Z = 0
  /-- Sum-power constraint feasibility: $\mathrm{Re}\,\mathrm{tr}(\mathbf{Q}) \le P_T$. -/
  trace_le : (Q.trace).re ≤ P_T
  /-- Dual nonnegativity of the power multiplier: $\lambda \ge 0$. -/
  lam_nonneg : 0 ≤ lam
  /-- Scalar complementary slackness: $\lambda(\mathrm{Re}\,\mathrm{tr}(\mathbf{Q}) - P_T) = 0$. -/
  comp_slack_trace : lam * ((Q.trace).re - P_T) = 0
  /-- Dual positive semidefiniteness: $\mathbf{Z} \succeq \mathbf{0}$. -/
  z_posSemidef : Z.PosSemidef
  /-- Primal positive semidefiniteness: $\mathbf{Q} \succeq \mathbf{0}$. -/
  q_posSemidef : Q.PosSemidef
  /-- Matrix complementary slackness: $\mathbf{Q}\mathbf{Z} = \mathbf{0}$. -/
  comp_slack_matrix : Q * Z = 0

/-- Logical equivalence unfolding `IsKKTPoint`. -/
theorem isKKTPoint_iff {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} :
    IsKKTPoint H G P_T Q Z lam ↔
      secrecyGrad H G Q - (lam : ℂ) • (1 : Matrix Nt Nt ℂ) + Z = 0 ∧
        (Q.trace).re ≤ P_T ∧ 0 ≤ lam ∧ lam * ((Q.trace).re - P_T) = 0 ∧
        Z.PosSemidef ∧ Q.PosSemidef ∧ Q * Z = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Every KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$ has primal feasible covariance
$\mathbf{Q} \in \mathcal{Q}(P_T)$. -/
theorem IsKKTPoint.mem_feasibleSet {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    Q ∈ feasibleSet P_T :=
  ⟨h.q_posSemidef, h.trace_le⟩

/-- At any KKT point, $\nabla C_s(\mathbf{Q}) + \mathbf{Z} = \lambda \mathbf{I}$. -/
theorem IsKKTPoint.secrecyGrad_add_z_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    secrecyGrad H G Q + Z = (lam : ℂ) • (1 : Matrix Nt Nt ℂ) := by
  have hstat := h.stationary
  calc secrecyGrad H G Q + Z
      = (secrecyGrad H G Q - (lam : ℂ) • (1 : Matrix Nt Nt ℂ) + Z) +
          (lam : ℂ) • (1 : Matrix Nt Nt ℂ) := by abel
    _ = (lam : ℂ) • (1 : Matrix Nt Nt ℂ) := by rw [hstat, zero_add]

/-- At any KKT point, $\nabla C_s(\mathbf{Q}) = \lambda \mathbf{I} - \mathbf{Z}$. -/
theorem IsKKTPoint.secrecyGrad_eq {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    secrecyGrad H G Q = (lam : ℂ) • (1 : Matrix Nt Nt ℂ) - Z :=
  eq_sub_of_add_eq h.secrecyGrad_add_z_eq

/-- At any KKT point, $\mathbf{Z}\mathbf{Q} = \mathbf{0}$ (by Hermitian conjugate transpose of
$\mathbf{Q}\mathbf{Z} = \mathbf{0}$). -/
theorem IsKKTPoint.z_mul_q_eq_zero {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    Z * Q = 0 := by
  calc Z * Q = Zᴴ * Qᴴ := by rw [h.z_posSemidef.isHermitian.eq, h.q_posSemidef.isHermitian.eq]
    _ = (Q * Z)ᴴ := (Matrix.conjTranspose_mul Q Z).symm
    _ = 0 := by rw [h.comp_slack_matrix, Matrix.conjTranspose_zero]

/-- At any KKT point, the Lagrangian value equals the secrecy rate $C_s(\mathbf{Q})$. -/
theorem IsKKTPoint.lagrangian_eq_secrecyRate {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    lagrangian H G P_T Q Z lam = secrecyRate H G Q := by
  simp [lagrangian, h.comp_slack_trace, h.comp_slack_matrix]

/-- Every KKT point $(\mathbf{Q}, \mathbf{Z}, \lambda)$ satisfies first-order variational
stationarity on $\mathcal{Q}(P_T)$. -/
theorem IsKKTPoint.isStationaryPoint {H : Matrix Nr Nt ℂ} {G : Matrix Ne Nt ℂ} {P_T : ℝ}
    {Q Z : Matrix Nt Nt ℂ} {lam : ℝ} (h : IsKKTPoint H G P_T Q Z lam) :
    IsStationaryPoint H G P_T Q := by
  refine ⟨h.mem_feasibleSet, fun Q' hQ' ↦ ?_⟩
  have hZQ : (Z * Q).trace = 0 := by rw [h.z_mul_q_eq_zero, Matrix.trace_zero]
  have hZQ' : 0 ≤ ((Z * Q').trace).re := h.z_posSemidef.hermTraceInner_nonneg hQ'.1
  have htr : ((secrecyGrad H G Q * (Q' - Q)).trace).re =
      lam * ((Q'.trace).re - P_T) - ((Z * Q').trace).re := by
    rw [h.secrecyGrad_eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, hZQ, sub_zero, Complex.sub_re, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    linarith [h.comp_slack_trace]
  rw [htr]
  have hlam_le : lam * ((Q'.trace).re - P_T) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h.lam_nonneg (sub_nonpos.mpr hQ'.2)
  linarith

private theorem trace_vecMulVec_eigenvectorBasis {A : Matrix Nt Nt ℂ} (hA : A.IsHermitian)
    (i : Nt) :
    (Matrix.vecMulVec ⇑(hA.eigenvectorBasis i) (star ⇑(hA.eigenvectorBasis i))).trace = 1 := by
  let u := hA.eigenvectorBasis i
  have hnorm : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hinner : inner ℂ u u = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  rw [PiLp.inner_apply] at hinner
  rw [← hinner, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [u, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.inner_apply,
    Complex.star_def]

/-- **Equivalence between first-order variational stationarity and the KKT conditions**: for
$P_T > 0$, a covariance matrix $\mathbf{Q}$ is a first-order stationary point on
$\mathcal{Q}(P_T)$ if and only if there exist dual multipliers $\mathbf{Z}$ and $\lambda$ such
that $(\mathbf{Q}, \mathbf{Z}, \lambda)$ is a KKT point. -/
theorem isStationaryPoint_iff_exists_isKKTPoint (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T : ℝ} (hP : 0 < P_T) (Q : Matrix Nt Nt ℂ) :
    IsStationaryPoint H G P_T Q ↔ ∃ Z lam, IsKKTPoint H G P_T Q Z lam := by
  refine ⟨fun hStat ↦ ?_, fun ⟨Z, lam, hKKT⟩ ↦ hKKT.isStationaryPoint⟩
  have hQ : Q.PosSemidef := hStat.1.1
  have hQtr : (Q.trace).re ≤ P_T := hStat.1.2
  let Gstar : Matrix Nt Nt ℂ := secrecyGrad H G Q
  have hG : Gstar.IsHermitian := isHermitian_secrecyGrad H G hQ
  let lamNN : NNReal := (Finset.univ : Finset Nt).sup (fun i ↦ Real.toNNReal (hG.eigenvalues i))
  let lam : ℝ := (lamNN : ℝ)
  let Z : Matrix Nt Nt ℂ := (lam : ℂ) • (1 : Matrix Nt Nt ℂ) - Gstar
  have hlam_nonneg : 0 ≤ lam := lamNN.coe_nonneg
  have hle_lam (i : Nt) : hG.eigenvalues i ≤ lam := by
    have hsup : Real.toNNReal (hG.eigenvalues i) ≤ lamNN :=
      Finset.le_sup (f := fun j ↦ Real.toNNReal (hG.eigenvalues j)) (Finset.mem_univ i)
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hsup)
  have hZ_psd : Z.PosSemidef := by
    let U : Matrix Nt Nt ℂ := hG.eigenvectorUnitary
    have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
    have hG_spec : Gstar = U * Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) * star U :=
      hG.spectral_theorem
    let D : Matrix Nt Nt ℂ :=
      Matrix.diagonal (fun i : Nt ↦ ((lam - hG.eigenvalues i : ℝ) : ℂ))
    have hD_psd : D.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [RCLike.nonneg_iff]
      exact ⟨sub_nonneg.mpr (hle_lam i), by simp⟩
    have hZ_eq : Z = U * D * Uᴴ := by
      have hD_sub : (lam : ℂ) • (1 : Matrix Nt Nt ℂ) -
          Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) = D := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [D]
        · simp [D, hij, Matrix.one_apply_ne]
      calc Z = (lam : ℂ) • (U * 1 * star U) -
            U * Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) * star U := by
            simp only [Z, Matrix.mul_one, hU_mul, ← hG_spec]
        _ = U * ((lam : ℂ) • 1 - Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)) * star U := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = U * D * Uᴴ := by rw [hD_sub, Matrix.star_eq_conjTranspose]
    rw [hZ_eq]
    exact hD_psd.mul_mul_conjTranspose_same U
  have hZQ_nonneg : 0 ≤ ((Z * Q).trace).re := hZ_psd.hermTraceInner_nonneg hQ
  have hkey : lam * (P_T - (Q.trace).re) + ((Z * Q).trace).re ≤ 0 := by
    by_cases hlam0 : lam = 0
    · have h0 := hStat.2 0 (zero_mem_feasibleSet hP.le)
      change ((Gstar * (0 - Q)).trace).re ≤ 0 at h0
      have hG0 : Gstar = -Z := by simp [Z, hlam0]
      rw [hG0] at h0
      simpa [hlam0] using h0
    · have huniv_ne : (Finset.univ : Finset Nt).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : lamNN = 0 := by simp [lamNN, hempty]
        exact hlam0 (congrArg NNReal.toReal h0)
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup (Finset.univ : Finset Nt) huniv_ne
          (fun i ↦ Real.toNNReal (hG.eigenvalues i))
      have heig_i₀ : hG.eigenvalues i₀ = lam := by
        have h1 : (Real.toNNReal (hG.eigenvalues i₀) : ℝ) = lam :=
          congrArg NNReal.toReal hi₀.symm
        have hpos : 0 < hG.eigenvalues i₀ := by
          by_contra hle
          push Not at hle
          rw [Real.toNNReal_of_nonpos hle, NNReal.coe_zero] at h1
          exact hlam0 h1.symm
        rwa [Real.coe_toNNReal _ hpos.le] at h1
      let v : Nt → ℂ := ⇑(hG.eigenvectorBasis i₀)
      let P₀ : Matrix Nt Nt ℂ := Matrix.vecMulVec v (star v)
      let Q' : Matrix Nt Nt ℂ := (P_T : ℂ) • P₀
      have hQ'_psd : Q'.PosSemidef :=
        PosSemidef.ofReal_smul (Matrix.posSemidef_vecMulVec_self_star v) hP.le
      have hP₀_trace : P₀.trace = 1 := trace_vecMulVec_eigenvectorBasis hG i₀
      have hQ'_trace : (Q'.trace).re = P_T := by
        simp [Q', hP₀_trace]
      have hQ'_mem : Q' ∈ feasibleSet P_T := ⟨hQ'_psd, hQ'_trace.le⟩
      have hZv : Z *ᵥ v = 0 := by
        have hGv : Gstar *ᵥ v = (lam : ℂ) • v := by
          rw [← heig_i₀]
          exact hG.mulVec_eigenvectorBasis i₀
        simp [Z, Matrix.sub_mulVec, Matrix.smul_mulVec, hGv]
      have hZQ' : Z * Q' = 0 := by
        have hZP₀ : Z * P₀ = 0 := by
          rw [mul_vecMulVec_eq, hZv]
          ext i j; simp [Matrix.vecMulVec_apply]
        simp [Q', hZP₀]
      have hstat_Q' := hStat.2 Q' hQ'_mem
      change ((Gstar * (Q' - Q)).trace).re ≤ 0 at hstat_Q'
      have hG_eq : Gstar = (lam : ℂ) • (1 : Matrix Nt Nt ℂ) - Z := by simp [Z]
      have htr : ((Gstar * (Q' - Q)).trace).re =
          lam * (P_T - (Q.trace).re) + ((Z * Q).trace).re := by
        rw [hG_eq]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, hZQ',
          sub_zero, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, hQ'_trace]
        ring
      rwa [htr] at hstat_Q'
  have hterm1_nonneg : 0 ≤ lam * (P_T - (Q.trace).re) :=
    mul_nonneg hlam_nonneg (sub_nonneg.mpr hQtr)
  have hcomp_trace : lam * ((Q.trace).re - P_T) = 0 := by
    linarith
  have hZQ_zero : ((Z * Q).trace).re = 0 := by
    linarith
  have hQZ_zero : Q * Z = 0 := by
    apply (hQ.hermTraceInner_eq_zero_iff_mul_eq_zero hZ_psd).mp
    rw [Matrix.hermTraceInner_comm, Matrix.hermTraceInner_def]
    exact hZQ_zero
  refine ⟨Z, lam, ?_⟩
  exact
    { stationary := by simp [Z, Gstar]
      trace_le := hQtr
      lam_nonneg := hlam_nonneg
      comp_slack_trace := hcomp_trace
      z_posSemidef := hZ_psd
      q_posSemidef := hQ
      comp_slack_matrix := hQZ_zero }

/-- **First-order KKT necessity for local maximizers**: for $P_T > 0$, every local maximizer
$\mathbf{Q} \in \mathcal{Q}(P_T)$ of `secrecyRate H G` on $\mathcal{Q}(P_T)$ admits dual
multipliers $\mathbf{Z}$ and $\lambda$ satisfying `IsKKTPoint H G P_T Q Z lam`. -/
theorem exists_isKKTPoint_of_isLocalMaxOn (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T : ℝ}
    (hP : 0 < P_T) {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T)
    (hmax : IsLocalMaxOn (secrecyRate H G) (feasibleSet P_T) Q) :
    ∃ Z lam, IsKKTPoint H G P_T Q Z lam :=
  (isStationaryPoint_iff_exists_isKKTPoint H G hP Q).mp (isStationaryPoint_of_isLocalMaxOn hQ hmax)

/-- **First-order KKT necessity for secrecy rate maximization**: for $P_T > 0$, every global
maximizer $\mathbf{Q} \in \mathcal{Q}(P_T)$ of `secrecyRate H G` on $\mathcal{Q}(P_T)$ admits dual
multipliers $\mathbf{Z}$ and $\lambda$ satisfying `IsKKTPoint H G P_T Q Z lam`. -/
theorem exists_isKKTPoint_of_isMaxOn (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T : ℝ}
    (hP : 0 < P_T) {Q : Matrix Nt Nt ℂ} (hQ : Q ∈ feasibleSet P_T)
    (hmax : IsMaxOn (secrecyRate H G) (feasibleSet P_T) Q) :
    ∃ Z lam, IsKKTPoint H G P_T Q Z lam :=
  exists_isKKTPoint_of_isLocalMaxOn H G hP hQ hmax.isLocalMaxOn

/-- **Existence of a global optimal KKT point**: for $P_T > 0$, there exists a KKT point
$(\mathbf{Q}, \mathbf{Z}, \lambda)$ such that $\mathbf{Q}$ globally maximizes `secrecyRate H G`
on $\mathcal{Q}(P_T)$ and achieves the secrecy capacity $C_s(P_T)$. -/
theorem exists_globalMax_isKKTPoint (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) {P_T : ℝ}
    (hP : 0 < P_T) :
    ∃ Q Z lam,
      IsKKTPoint H G P_T Q Z lam ∧
        IsMaxOn (secrecyRate H G) (feasibleSet P_T) Q ∧
        secrecyRate H G Q = secrecyCapacity H G P_T := by
  obtain ⟨Q, hQ, hmax, hcap⟩ := exists_isMaxOn_secrecyRate H G hP.le
  obtain ⟨Z, lam, hKKT⟩ := exists_isKKTPoint_of_isMaxOn H G hP hQ hmax
  exact ⟨Q, Z, lam, hKKT, hmax, hcap⟩

end GradientAndKKT

end Papers.arxiv_2105_11415
