module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sribalaji C. Anand, André M. H. Teixeira,
   "Stealthy Cyber-Attack Design Using Dynamic Programming", arXiv:2109.02954 (v1),
   https://arxiv.org/abs/2109.02954, DOI: https://doi.org/10.1109/CDC45484.2021.9683451.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Matrix.Order

/-!
# Problem Background, Closed-Loop System, and Block Toeplitz Formulation

Formalizes Section II (`2_Problembackground.tex`) and the definitions of Section III
(`3_Framework_impact.tex`) of Sribalaji C. Anand and André M. H. Teixeira, *Stealthy Cyber-Attack
Design Using Dynamic Programming* (`arXiv:2109.02954v1`):

1. Discrete-time LTI process ($\mathcal{P}$, `\eqref{P}`), output-feedback controller
   ($\mathcal{C}$, `\eqref{C}`), anomaly detector ($\mathcal{D}$, `\eqref{D}`), and false-data
   injection (FDI) attack channels (`Section II.A.1`), together with the composite closed-loop
   system matrices $(A_{cl}, B_{cl}, C_p, D_p, C_r, D_r)$ (`\eqref{system:CL:uncertain}`) and the
   exact equivalence between the interconnected $(\mathcal{P}, \mathcal{C}, \mathcal{D})$ equations
   and the composite closed-loop state-space representation on `Matrix.controlTrajectory`.
2. Finite-horizon $\ell_{2,[0, N_h]}$ signal energy, equilibrium initial-state condition
   (`Assumption 2.1`, ``), and the primal stealthy attack impact
   optimization problem (`\eqref{opti_oog_primal}`).
3. Finite-horizon signal stacking on `Fin (N_h + 1) × m → ℝ`, the lower-triangular block Toeplitz
   impulse-response matrices $\mathcal{T}_p$ and $\mathcal{T}_r$, the input-output identity
   $\mathbf{y}_\alpha = \mathcal{T}_\alpha \mathbf{a}$ and quadratic energy identity
   $\|y_\alpha\|_{\ell_2,[0,N_h]}^2 = \mathbf{a}^T \mathcal{T}_\alpha^T \mathcal{T}_\alpha
   \mathbf{a}$ (`\eqref{oog_toep}`), and the dual semidefinite program feasible set
   (`\eqref{opti_oog_dual}`) and boundedness predicate (`Assumption 4.1`, ``).

## Main declarations

- `Papers.arxiv_2109_02954.closedLoopA`, `Papers.arxiv_2109_02954.closedLoopB`,
  `Papers.arxiv_2109_02954.closedLoopCp`, `Papers.arxiv_2109_02954.closedLoopDp`,
  `Papers.arxiv_2109_02954.closedLoopCr`, `Papers.arxiv_2109_02954.closedLoopDr`.
- `Papers.arxiv_2109_02954.compositeState`,
  `Papers.arxiv_2109_02954.closedLoopA_mulVec_add_closedLoopB_mulVec`,
  `Papers.arxiv_2109_02954.closedLoop_perfOutput_eq`,
  `Papers.arxiv_2109_02954.closedLoop_detOutput_eq`,
  `Papers.arxiv_2109_02954.compositeState_eq_controlTrajectory`.
- `Papers.arxiv_2109_02954.linearOutput`, `Papers.arxiv_2109_02954.l2HorizonEnergy`,
  `Papers.arxiv_2109_02954.IsAtEquilibrium`.
- `Papers.arxiv_2109_02954.stackSignal`, `Papers.arxiv_2109_02954.unstackSignal`,
  `Papers.arxiv_2109_02954.blockToeplitz`,
  `Papers.arxiv_2109_02954.stackSignal_linearOutput_eq_blockToeplitz_mulVec`,
  `Papers.arxiv_2109_02954.l2HorizonEnergy_linearOutput_eq_quad`.
- `Papers.arxiv_2109_02954.oogPrimalFeasibleSet`,
  `Papers.arxiv_2109_02954.oogPrimalObjectiveSet`,
  `Papers.arxiv_2109_02954.oogPrimalValue`,
  `Papers.arxiv_2109_02954.oogDualFeasibleSet`,
  `Papers.arxiv_2109_02954.oogDualValue`,
  `Papers.arxiv_2109_02954.IsBoundedOOGDual`.

## Source correspondence

- `\eqref{P}`, `\eqref{C}`, `\eqref{D}`, `\eqref{system:CL:uncertain}`
  (`2_Problembackground.tex:2-87`): `closedLoopA`, `closedLoopB`, `closedLoopCp`, `closedLoopDp`,
  `closedLoopCr`, `closedLoopDr`, `compositeState`, `closedLoopA_mulVec_add_closedLoopB_mulVec`,
  `closedLoop_perfOutput_eq`, `closedLoop_detOutput_eq`, `compositeState_eq_controlTrajectory`.
- `` (`2_Problembackground.tex:99-101`): `IsAtEquilibrium`.
- `\eqref{opti_oog_primal}` (`2_Problembackground.tex:92-97`) and `\eqref{oog_toep}`
  (`3_Framework_impact.tex:3-8`): `l2HorizonEnergy`, `blockToeplitz`,
  `stackSignal_linearOutput_eq_blockToeplitz_mulVec`, `l2HorizonEnergy_linearOutput_eq_quad`,
  `oogPrimalFeasibleSet`, `oogPrimalObjectiveSet`, `oogPrimalValue`.
- `\eqref{opti_oog_dual}` (`3_Framework_impact.tex:13-18`) and ``
  (`4_Framework_attack.tex:33-35`): `oogDualFeasibleSet`, `oogDualValue`, `IsBoundedOOGDual`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2109_02954

/-! ### Section II: Interconnected Process, Controller, Detector, and Closed-Loop Matrices -/

section AttackChannelsAndCompositeState

variable {nx nz ns nu nm : Type*}

/-- Block-diagonal actuator/sensor attack channel matrix
$\begin{bmatrix} B_a \\ D_a \end{bmatrix} =
\begin{bmatrix} \Gamma_u & 0 \\ 0 & \Gamma_y \end{bmatrix}$
from Section II.A.1 (`2_Problembackground.tex:52-57`). -/
def attackChannelMatrix (Γu : Matrix nu nu ℝ) (Γy : Matrix nm nm ℝ) :
    Matrix (nu ⊕ nm) (nu ⊕ nm) ℝ :=
  fromBlocks Γu 0 0 Γy

theorem attackChannelMatrix_def (Γu : Matrix nu nu ℝ) (Γy : Matrix nm nm ℝ) :
    attackChannelMatrix Γu Γy = fromBlocks Γu 0 0 Γy := by rfl

/-- Actuator attack injection submatrix $B_a = \begin{bmatrix} \Gamma_u & 0 \end{bmatrix}$ on
split actuator-sensor attack channels $n_u \oplus n_m$. -/
def splitActuatorAttackMatrix (Γu : Matrix nu nu ℝ) : Matrix nu (nu ⊕ nm) ℝ :=
  of fun i j ↦ match j with | Sum.inl j' => Γu i j' | Sum.inr _ => 0

theorem splitActuatorAttackMatrix_def (Γu : Matrix nu nu ℝ) :
    splitActuatorAttackMatrix (nm := nm) Γu =
      of fun i j ↦ match j with | Sum.inl j' => Γu i j' | Sum.inr _ => 0 := by rfl

/-- Sensor attack injection submatrix $D_a = \begin{bmatrix} 0 & \Gamma_y \end{bmatrix}$ on
split actuator-sensor attack channels $n_u \oplus n_m$. -/
def splitSensorAttackMatrix (Γy : Matrix nm nm ℝ) : Matrix nm (nu ⊕ nm) ℝ :=
  of fun i j ↦ match j with | Sum.inl _ => 0 | Sum.inr j' => Γy i j'

theorem splitSensorAttackMatrix_def (Γy : Matrix nm nm ℝ) :
    splitSensorAttackMatrix (nu := nu) Γy =
      of fun i j ↦ match j with | Sum.inl _ => 0 | Sum.inr j' => Γy i j' := by rfl

/-- Composite closed-loop state vector $x[k] = [x_p[k]^T, z[k]^T, s[k]^T]^T$ on
`(nx ⊕ nz) ⊕ ns → ℝ` (`2_Problembackground.tex:59`). -/
def compositeState (xp : nx → ℝ) (z : nz → ℝ) (s : ns → ℝ) : (nx ⊕ nz) ⊕ ns → ℝ :=
  Sum.elim (Sum.elim xp z) s

theorem compositeState_def (xp : nx → ℝ) (z : nz → ℝ) (s : ns → ℝ) :
    compositeState xp z s = Sum.elim (Sum.elim xp z) s := by rfl

@[simp, grind =]
lemma compositeState_inl_inl (xp : nx → ℝ) (z : nz → ℝ) (s : ns → ℝ) (i : nx) :
    compositeState xp z s (Sum.inl (Sum.inl i)) = xp i := by rfl

@[simp, grind =]
lemma compositeState_inl_inr (xp : nx → ℝ) (z : nz → ℝ) (s : ns → ℝ) (j : nz) :
    compositeState xp z s (Sum.inl (Sum.inr j)) = z j := by rfl

@[simp, grind =]
lemma compositeState_inr (xp : nx → ℝ) (z : nz → ℝ) (s : ns → ℝ) (l : ns) :
    compositeState xp z s (Sum.inr l) = s l := by rfl

@[simp, grind =]
lemma compositeState_zero :
    compositeState (0 : nx → ℝ) (0 : nz → ℝ) (0 : ns → ℝ) = 0 := by
  ext (⟨i | j⟩ | l) <;> rfl

end AttackChannelsAndCompositeState

section ClosedLoopMatrices

variable {nx nz ns nu nm np nr na : Type*} [Fintype nu] [Fintype nm]

/-- Closed-loop state transition matrix
$$A_{cl} = \begin{bmatrix}
  A + B D_c C & B C_c & 0 \\
  B_c C & A_c & 0 \\
  (B_e D_c + K_e) C & B_e C_c & A_e
\end{bmatrix}$$
from `\eqref{system:CL:uncertain}` (`2_Problembackground.tex:71-75`). -/
def closedLoopA (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix nm nx ℝ)
    (Ac : Matrix nz nz ℝ) (Bc : Matrix nz nm ℝ) (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ)
    (Ae : Matrix ns ns ℝ) (Be : Matrix ns nu ℝ) (Ke : Matrix ns nm ℝ) :
    Matrix ((nx ⊕ nz) ⊕ ns) ((nx ⊕ nz) ⊕ ns) ℝ :=
  of fun row col ↦
    match row, col with
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => (A + B * Dc * C) i j
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => (B * Cc) i j
    | Sum.inl (Sum.inl _), Sum.inr _ => 0
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inl j) => (Bc * C) i j
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => Ac i j
    | Sum.inl (Sum.inr _), Sum.inr _ => 0
    | Sum.inr i, Sum.inl (Sum.inl j) => ((Be * Dc + Ke) * C) i j
    | Sum.inr i, Sum.inl (Sum.inr j) => (Be * Cc) i j
    | Sum.inr i, Sum.inr j => Ae i j

theorem closedLoopA_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix nm nx ℝ)
    (Ac : Matrix nz nz ℝ) (Bc : Matrix nz nm ℝ) (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ)
    (Ae : Matrix ns ns ℝ) (Be : Matrix ns nu ℝ) (Ke : Matrix ns nm ℝ) :
    closedLoopA A B C Ac Bc Cc Dc Ae Be Ke =
      of fun row col ↦
        match row, col with
        | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => (A + B * Dc * C) i j
        | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => (B * Cc) i j
        | Sum.inl (Sum.inl _), Sum.inr _ => 0
        | Sum.inl (Sum.inr i), Sum.inl (Sum.inl j) => (Bc * C) i j
        | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => Ac i j
        | Sum.inl (Sum.inr _), Sum.inr _ => 0
        | Sum.inr i, Sum.inl (Sum.inl j) => ((Be * Dc + Ke) * C) i j
        | Sum.inr i, Sum.inl (Sum.inr j) => (Be * Cc) i j
        | Sum.inr i, Sum.inr j => Ae i j := by rfl

/-- Closed-loop attack input matrix
$B_{cl} = [(B B_a + B D_c D_a)^T, (B_c D_a)^T, ((B_e D_c + K_e) D_a)^T]^T$
from `\eqref{system:CL:uncertain}` (`2_Problembackground.tex:76-78`). -/
def closedLoopB (B : Matrix nx nu ℝ) (Bc : Matrix nz nm ℝ) (Dc : Matrix nu nm ℝ)
    (Be : Matrix ns nu ℝ) (Ke : Matrix ns nm ℝ)
    (Ba : Matrix nu na ℝ) (Da : Matrix nm na ℝ) :
    Matrix ((nx ⊕ nz) ⊕ ns) na ℝ :=
  of fun idx j ↦
    match idx with
    | Sum.inl (Sum.inl i) => (B * Ba + B * Dc * Da) i j
    | Sum.inl (Sum.inr i) => (Bc * Da) i j
    | Sum.inr i => ((Be * Dc + Ke) * Da) i j

theorem closedLoopB_def (B : Matrix nx nu ℝ) (Bc : Matrix nz nm ℝ) (Dc : Matrix nu nm ℝ)
    (Be : Matrix ns nu ℝ) (Ke : Matrix ns nm ℝ)
    (Ba : Matrix nu na ℝ) (Da : Matrix nm na ℝ) :
    closedLoopB B Bc Dc Be Ke Ba Da =
      of fun idx j ↦
        match idx with
        | Sum.inl (Sum.inl i) => (B * Ba + B * Dc * Da) i j
        | Sum.inl (Sum.inr i) => (Bc * Da) i j
        | Sum.inr i => ((Be * Dc + Ke) * Da) i j := by rfl

/-- Closed-loop performance output state matrix
$C_p = \begin{bmatrix} C_J + D_J D_c C & D_J C_c & 0 \end{bmatrix}$
from `\eqref{system:CL:uncertain}` (`2_Problembackground.tex:79-81`). -/
def closedLoopCp (C : Matrix nm nx ℝ) (CJ : Matrix np nx ℝ) (DJ : Matrix np nu ℝ)
    (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ) :
    Matrix np ((nx ⊕ nz) ⊕ ns) ℝ :=
  of fun i idx ↦
    match idx with
    | Sum.inl (Sum.inl j) => (CJ + DJ * Dc * C) i j
    | Sum.inl (Sum.inr j) => (DJ * Cc) i j
    | Sum.inr _ => 0

theorem closedLoopCp_def (C : Matrix nm nx ℝ) (CJ : Matrix np nx ℝ) (DJ : Matrix np nu ℝ)
    (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ) :
    closedLoopCp (ns := ns) C CJ DJ Cc Dc =
      of fun i idx ↦
        match idx with
        | Sum.inl (Sum.inl j) => (CJ + DJ * Dc * C) i j
        | Sum.inl (Sum.inr j) => (DJ * Cc) i j
        | Sum.inr _ => 0 := by rfl

/-- Closed-loop performance output direct-feedthrough matrix
$D_p = D_J (D_c D_a + B_a)$ from `\eqref{system:CL:uncertain}` (`2_Problembackground.tex:82`). -/
def closedLoopDp (DJ : Matrix np nu ℝ) (Dc : Matrix nu nm ℝ)
    (Ba : Matrix nu na ℝ) (Da : Matrix nm na ℝ) :
    Matrix np na ℝ :=
  DJ * (Dc * Da + Ba)

theorem closedLoopDp_def (DJ : Matrix np nu ℝ) (Dc : Matrix nu nm ℝ)
    (Ba : Matrix nu na ℝ) (Da : Matrix nm na ℝ) :
    closedLoopDp DJ Dc Ba Da = DJ * (Dc * Da + Ba) := by rfl

/-- Closed-loop detector residual state matrix
$C_r = \begin{bmatrix} (D_e D_c + E_e) C & D_e C_c & C_e \end{bmatrix}$
from `\eqref{system:CL:uncertain}` (`2_Problembackground.tex:83-85`). -/
def closedLoopCr (C : Matrix nm nx ℝ) (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ)
    (Ce : Matrix nr ns ℝ) (De : Matrix nr nu ℝ) (Ee : Matrix nr nm ℝ) :
    Matrix nr ((nx ⊕ nz) ⊕ ns) ℝ :=
  of fun i idx ↦
    match idx with
    | Sum.inl (Sum.inl j) => ((De * Dc + Ee) * C) i j
    | Sum.inl (Sum.inr j) => (De * Cc) i j
    | Sum.inr j => Ce i j

theorem closedLoopCr_def (C : Matrix nm nx ℝ) (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ)
    (Ce : Matrix nr ns ℝ) (De : Matrix nr nu ℝ) (Ee : Matrix nr nm ℝ) :
    closedLoopCr C Cc Dc Ce De Ee =
      of fun i idx ↦
        match idx with
        | Sum.inl (Sum.inl j) => ((De * Dc + Ee) * C) i j
        | Sum.inl (Sum.inr j) => (De * Cc) i j
        | Sum.inr j => Ce i j := by rfl

/-- Closed-loop detector residual direct-feedthrough matrix
$D_r = (D_e D_c + E_e) D_a$ from `\eqref{system:CL:uncertain}` (`2_Problembackground.tex:86`). -/
def closedLoopDr (Dc : Matrix nu nm ℝ) (De : Matrix nr nu ℝ) (Ee : Matrix nr nm ℝ)
    (Da : Matrix nm na ℝ) :
    Matrix nr na ℝ :=
  (De * Dc + Ee) * Da

theorem closedLoopDr_def (Dc : Matrix nu nm ℝ) (De : Matrix nr nu ℝ) (Ee : Matrix nr nm ℝ)
    (Da : Matrix nm na ℝ) :
    closedLoopDr Dc De Ee Da = (De * Dc + Ee) * Da := by rfl

end ClosedLoopMatrices

section ClosedLoopDynamics

variable {nx nz ns nu nm np nr na : Type*}
  [Fintype nx] [Fintype nz] [Fintype ns] [Fintype nu] [Fintype nm] [Fintype na]

/-- Action of `closedLoopA` and `closedLoopB` on `compositeState xp z s` and attack vector `a`. -/
theorem closedLoopA_mulVec_add_closedLoopB_mulVec
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix nm nx ℝ)
    (Ac : Matrix nz nz ℝ) (Bc : Matrix nz nm ℝ) (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ)
    (Ae : Matrix ns ns ℝ) (Be : Matrix ns nu ℝ) (Ke : Matrix ns nm ℝ)
    (Ba : Matrix nu na ℝ) (Da : Matrix nm na ℝ)
    (xp : nx → ℝ) (z : nz → ℝ) (s : ns → ℝ) (a : na → ℝ) :
    let y := C *ᵥ xp
    let yTilde := y + Da *ᵥ a
    let u := Cc *ᵥ z + Dc *ᵥ yTilde
    let uTilde := u + Ba *ᵥ a
    closedLoopA A B C Ac Bc Cc Dc Ae Be Ke *ᵥ compositeState xp z s +
        closedLoopB B Bc Dc Be Ke Ba Da *ᵥ a =
      compositeState
        (A *ᵥ xp + B *ᵥ uTilde)
        (Ac *ᵥ z + Bc *ᵥ yTilde)
        (Ae *ᵥ s + Be *ᵥ u + Ke *ᵥ yTilde) := by
  intro y yTilde u uTilde
  have hxp : (A + B * Dc * C) *ᵥ xp + (B * Cc) *ᵥ z + (B * Ba + B * Dc * Da) *ᵥ a =
      A *ᵥ xp + B *ᵥ uTilde := by
    dsimp only [uTilde, u, yTilde, y]
    simp only [add_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  have hz : (Bc * C) *ᵥ xp + Ac *ᵥ z + (Bc * Da) *ᵥ a = Ac *ᵥ z + Bc *ᵥ yTilde := by
    dsimp only [yTilde, y]
    simp only [mulVec_add, ← mulVec_mulVec]
    abel
  have hs : ((Be * Dc + Ke) * C) *ᵥ xp + (Be * Cc) *ᵥ z + Ae *ᵥ s +
      ((Be * Dc + Ke) * Da) *ᵥ a = Ae *ᵥ s + Be *ᵥ u + Ke *ᵥ yTilde := by
    dsimp only [u, yTilde, y]
    simp only [add_mulVec, mulVec_add, ← mulVec_mulVec]
    abel
  ext (⟨i | i⟩ | i)
  · have hA : (closedLoopA A B C Ac Bc Cc Dc Ae Be Ke *ᵥ compositeState xp z s)
        (Sum.inl (Sum.inl i)) = ((A + B * Dc * C) *ᵥ xp + (B * Cc) *ᵥ z) i := by
      simp [closedLoopA, compositeState, mulVec, dotProduct]
    have hB : (closedLoopB B Bc Dc Be Ke Ba Da *ᵥ a) (Sum.inl (Sum.inl i)) =
        ((B * Ba + B * Dc * Da) *ᵥ a) i := rfl
    change (closedLoopA A B C Ac Bc Cc Dc Ae Be Ke *ᵥ compositeState xp z s)
        (Sum.inl (Sum.inl i)) + (closedLoopB B Bc Dc Be Ke Ba Da *ᵥ a) (Sum.inl (Sum.inl i)) =
      (A *ᵥ xp + B *ᵥ uTilde) i
    rw [hA, hB, ← Pi.add_apply, hxp]
  · have hA : (closedLoopA A B C Ac Bc Cc Dc Ae Be Ke *ᵥ compositeState xp z s)
        (Sum.inl (Sum.inr i)) = ((Bc * C) *ᵥ xp + Ac *ᵥ z) i := by
      simp [closedLoopA, compositeState, mulVec, dotProduct]
    have hB : (closedLoopB B Bc Dc Be Ke Ba Da *ᵥ a) (Sum.inl (Sum.inr i)) =
        ((Bc * Da) *ᵥ a) i := rfl
    change (closedLoopA A B C Ac Bc Cc Dc Ae Be Ke *ᵥ compositeState xp z s)
        (Sum.inl (Sum.inr i)) + (closedLoopB B Bc Dc Be Ke Ba Da *ᵥ a) (Sum.inl (Sum.inr i)) =
      (Ac *ᵥ z + Bc *ᵥ yTilde) i
    rw [hA, hB, ← Pi.add_apply, hz]
  · have hA : (closedLoopA A B C Ac Bc Cc Dc Ae Be Ke *ᵥ compositeState xp z s)
        (Sum.inr i) = (((Be * Dc + Ke) * C) *ᵥ xp + (Be * Cc) *ᵥ z + Ae *ᵥ s) i := by
      simp [closedLoopA, compositeState, mulVec, dotProduct, add_assoc]
    have hB : (closedLoopB B Bc Dc Be Ke Ba Da *ᵥ a) (Sum.inr i) =
        (((Be * Dc + Ke) * Da) *ᵥ a) i := rfl
    change (closedLoopA A B C Ac Bc Cc Dc Ae Be Ke *ᵥ compositeState xp z s)
        (Sum.inr i) + (closedLoopB B Bc Dc Be Ke Ba Da *ᵥ a) (Sum.inr i) =
      (Ae *ᵥ s + Be *ᵥ u + Ke *ᵥ yTilde) i
    rw [hA, hB, ← Pi.add_apply, hs]

/-- **Closed-loop performance output formula (`\eqref{system:CL:uncertain}`)**: the performance
output $y_p = C_J x_p + D_J \tilde{u}$ of `\eqref{P}` under controller `\eqref{C}` and attack
injection equals $C_p x + D_p a$. -/
theorem closedLoop_perfOutput_eq
    (C : Matrix nm nx ℝ) (CJ : Matrix np nx ℝ) (DJ : Matrix np nu ℝ)
    (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ)
    (Ba : Matrix nu na ℝ) (Da : Matrix nm na ℝ)
    (xp : nx → ℝ) (z : nz → ℝ) (s : ns → ℝ) (a : na → ℝ) :
    let y := C *ᵥ xp
    let yTilde := y + Da *ᵥ a
    let u := Cc *ᵥ z + Dc *ᵥ yTilde
    let uTilde := u + Ba *ᵥ a
    CJ *ᵥ xp + DJ *ᵥ uTilde =
      closedLoopCp (ns := ns) C CJ DJ Cc Dc *ᵥ compositeState xp z s +
        closedLoopDp DJ Dc Ba Da *ᵥ a := by
  intro y yTilde u uTilde
  have hcp : closedLoopCp (ns := ns) C CJ DJ Cc Dc *ᵥ compositeState xp z s =
      (CJ + DJ * Dc * C) *ᵥ xp + (DJ * Cc) *ᵥ z := by
    ext i
    simp [closedLoopCp, compositeState, mulVec, dotProduct]
  rw [hcp, closedLoopDp]
  dsimp only [uTilde, u, yTilde, y]
  simp only [add_mulVec, mulVec_add, ← mulVec_mulVec]
  abel

/-- **Closed-loop detector residual formula (`\eqref{system:CL:uncertain}`)**: the residual
output $y_r = C_e s + D_e u + E_e \tilde{y}$ of `\eqref{D}` under controller `\eqref{C}` and
attack injection equals $C_r x + D_r a$. -/
theorem closedLoop_detOutput_eq
    (C : Matrix nm nx ℝ) (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ)
    (Ce : Matrix nr ns ℝ) (De : Matrix nr nu ℝ) (Ee : Matrix nr nm ℝ)
    (Da : Matrix nm na ℝ)
    (xp : nx → ℝ) (z : nz → ℝ) (s : ns → ℝ) (a : na → ℝ) :
    let y := C *ᵥ xp
    let yTilde := y + Da *ᵥ a
    let u := Cc *ᵥ z + Dc *ᵥ yTilde
    Ce *ᵥ s + De *ᵥ u + Ee *ᵥ yTilde =
      closedLoopCr C Cc Dc Ce De Ee *ᵥ compositeState xp z s +
        closedLoopDr Dc De Ee Da *ᵥ a := by
  intro y yTilde u
  have hcr : closedLoopCr C Cc Dc Ce De Ee *ᵥ compositeState xp z s =
      ((De * Dc + Ee) * C) *ᵥ xp + (De * Cc) *ᵥ z + Ce *ᵥ s := by
    ext i
    simp [closedLoopCr, compositeState, mulVec, dotProduct, add_assoc]
  rw [hcr, closedLoopDr]
  dsimp only [u, yTilde, y]
  simp only [add_mulVec, mulVec_add, ← mulVec_mulVec]
  abel

/-- **Closed-loop state trajectory equivalence (`\eqref{system:CL:uncertain}`)**: if the process
$x_p$, controller $z$, and detector $s$ evolve according to `\eqref{P}`, `\eqref{C}`, `\eqref{D}`
under attack sequence $a$, then `compositeState (xp k) (z k) (s k)` coincides with the canonical
`Matrix.controlTrajectory` of $(A_{cl}, B_{cl})$. -/
theorem compositeState_eq_controlTrajectory
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix nm nx ℝ)
    (Ac : Matrix nz nz ℝ) (Bc : Matrix nz nm ℝ) (Cc : Matrix nu nz ℝ) (Dc : Matrix nu nm ℝ)
    (Ae : Matrix ns ns ℝ) (Be : Matrix ns nu ℝ) (Ke : Matrix ns nm ℝ)
    (Ba : Matrix nu na ℝ) (Da : Matrix nm na ℝ)
    (xp : ℕ → nx → ℝ) (z : ℕ → nz → ℝ) (s : ℕ → ns → ℝ) (a : ℕ → na → ℝ)
    (hstep : ∀ k,
      let y := C *ᵥ xp k
      let yTilde := y + Da *ᵥ a k
      let u := Cc *ᵥ z k + Dc *ᵥ yTilde
      let uTilde := u + Ba *ᵥ a k
      xp (k + 1) = A *ᵥ xp k + B *ᵥ uTilde ∧
      z (k + 1) = Ac *ᵥ z k + Bc *ᵥ yTilde ∧
      s (k + 1) = Ae *ᵥ s k + Be *ᵥ u + Ke *ᵥ yTilde)
    (k : ℕ) :
    compositeState (xp k) (z k) (s k) =
      controlTrajectory
        (closedLoopA A B C Ac Bc Cc Dc Ae Be Ke)
        (closedLoopB B Bc Dc Be Ke Ba Da)
        (compositeState (xp 0) (z 0) (s 0))
        a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hxp, hz, hs⟩ := hstep k
    rw [controlTrajectory_succ, ← ih, closedLoopA_mulVec_add_closedLoopB_mulVec, hxp, hz, hs]

end ClosedLoopDynamics

/-! ### Finite-Horizon $\ell_2$ Energy, Outputs, and Equilibrium Assumption -/

section LinearOutput

variable {nx na ny : Type*} [Fintype nx] [Fintype na]

/-- Linear state-space output trajectory $y[k] = C x[k] + D a[k]$ associated to system matrices
$(A_{cl}, B_{cl}, C, D)$, initial state $x_0$, and input sequence $a$. -/
def linearOutput (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (x₀ : nx → ℝ) (a : ℕ → na → ℝ) (k : ℕ) : ny → ℝ :=
  C *ᵥ controlTrajectory Acl Bcl x₀ a k + D *ᵥ a k

theorem linearOutput_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (x₀ : nx → ℝ) (a : ℕ → na → ℝ) :
    linearOutput Acl Bcl C D x₀ a =
      fun k ↦ C *ᵥ controlTrajectory Acl Bcl x₀ a k + D *ᵥ a k := by rfl

@[simp, grind =]
lemma linearOutput_apply (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (x₀ : nx → ℝ) (a : ℕ → na → ℝ) (k : ℕ) :
    linearOutput Acl Bcl C D x₀ a k =
      C *ᵥ controlTrajectory Acl Bcl x₀ a k + D *ᵥ a k := by rfl

lemma linearOutput_zero_init_zero_input (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (k : ℕ) :
    linearOutput Acl Bcl C D 0 0 k = 0 := by
  simp [linearOutput, controlTrajectory_zero_init_zero_control]

end LinearOutput

section HorizonEnergy

variable {ny : Type*} [Fintype ny]

/-- Finite-horizon $\ell_{2,[0, N_h]}$ squared norm (energy)
$\|y\|_{\ell_2,[0,N_h]}^2 = \sum_{k=0}^{N_h} \|y[k]\|_2^2$ (`2_Problembackground.tex:23`). -/
def l2HorizonEnergy (Nh : ℕ) (y : ℕ → ny → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Nh + 1), y k ⬝ᵥ y k

theorem l2HorizonEnergy_def (Nh : ℕ) (y : ℕ → ny → ℝ) :
    l2HorizonEnergy Nh y = ∑ k ∈ Finset.range (Nh + 1), y k ⬝ᵥ y k := by rfl

@[simp, grind =]
lemma l2HorizonEnergy_zero_signal (Nh : ℕ) :
    l2HorizonEnergy Nh (0 : ℕ → ny → ℝ) = 0 := by
  simp [l2HorizonEnergy]

theorem l2HorizonEnergy_nonneg (Nh : ℕ) (y : ℕ → ny → ℝ) :
    0 ≤ l2HorizonEnergy Nh y :=
  Finset.sum_nonneg fun k _ ↦ dotProduct_self_star_nonneg (y k)

end HorizonEnergy

section EquilibriumAndStacking

variable {nx ny : Type*}

/-- **Assumption 2.1 (``, `2_Problembackground.tex:99-101`)**:
the closed-loop system is at equilibrium $x[0] = 0$ before the attack commences. -/
def IsAtEquilibrium (x₀ : nx → ℝ) : Prop :=
  x₀ = 0

theorem isAtEquilibrium_def (x₀ : nx → ℝ) :
    IsAtEquilibrium x₀ = (x₀ = 0) := by rfl

@[simp, grind =]
lemma isAtEquilibrium_iff {x₀ : nx → ℝ} :
    IsAtEquilibrium x₀ ↔ x₀ = 0 := Iff.rfl

lemma isAtEquilibrium_zero : IsAtEquilibrium (0 : nx → ℝ) := by rfl

/-- Stacked finite-horizon vector $\mathbf{w} = [w[0]^T, \dots, w[N_h]^T]^T$ indexed by
`Fin (Nh + 1) × m` (`3_Framework_impact.tex:1`). -/
def stackSignal (Nh : ℕ) (w : ℕ → ny → ℝ) : Fin (Nh + 1) × ny → ℝ :=
  fun ki ↦ w ki.1.1 ki.2

theorem stackSignal_def (Nh : ℕ) (w : ℕ → ny → ℝ) :
    stackSignal Nh w = fun ki ↦ w ki.1.1 ki.2 := by rfl

@[simp, grind =]
lemma stackSignal_apply (Nh : ℕ) (w : ℕ → ny → ℝ) (k : Fin (Nh + 1)) (i : ny) :
    stackSignal Nh w (k, i) = w k.1 i := by rfl

@[simp, grind =]
lemma stackSignal_zero (Nh : ℕ) :
    stackSignal Nh (0 : ℕ → ny → ℝ) = 0 := by rfl

/-- Unstacking map extending a stacked vector $\mathbf{w} : \mathrm{Fin}(N_h + 1) \times m \to
\mathbb{R}$ by zero beyond horizon $N_h$. -/
def unstackSignal (Nh : ℕ) (w : Fin (Nh + 1) × ny → ℝ) (k : ℕ) (i : ny) : ℝ :=
  if h : k < Nh + 1 then w (⟨k, h⟩, i) else 0

theorem unstackSignal_def (Nh : ℕ) (w : Fin (Nh + 1) × ny → ℝ) (k : ℕ) (i : ny) :
    unstackSignal Nh w k i = if h : k < Nh + 1 then w (⟨k, h⟩, i) else 0 := by rfl

@[simp, grind =]
lemma unstackSignal_of_lt (Nh : ℕ) (w : Fin (Nh + 1) × ny → ℝ) {k : ℕ} (hk : k < Nh + 1) :
    unstackSignal Nh w k = fun i ↦ w (⟨k, hk⟩, i) := by
  ext i
  simp [unstackSignal, hk]

@[simp, grind =]
lemma stackSignal_unstackSignal (Nh : ℕ) (w : Fin (Nh + 1) × ny → ℝ) :
    stackSignal Nh (unstackSignal Nh w) = w := by
  ext ⟨⟨k, hk⟩, i⟩
  simp [unstackSignal, hk]

@[simp, grind =]
lemma unstackSignal_zero (Nh : ℕ) :
    unstackSignal Nh (0 : Fin (Nh + 1) × ny → ℝ) = 0 := by
  ext k i
  simp [unstackSignal]

end EquilibriumAndStacking

/-! ### Section III: Block Toeplitz Matrices and Primal/Dual Optimization Problems -/

section BlockToeplitz

variable {nx na ny : Type*} [Fintype nx] [DecidableEq nx]

/-- Lower-triangular block Toeplitz impulse-response matrix
$\mathcal{T} \in \mathbb{R}^{n_y (N_h + 1) \times n_a (N_h + 1)}$ of the discrete-time LTI channel
$(A_{cl}, B_{cl}, C, D)$ over horizon $[0, N_h]$ (`3_Framework_impact.tex:1`). -/
def blockToeplitz (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (Nh : ℕ) :
    Matrix (Fin (Nh + 1) × ny) (Fin (Nh + 1) × na) ℝ :=
  of fun ir jc ↦
    if jc.1.1 = ir.1.1 then
      D ir.2 jc.2
    else if jc.1.1 < ir.1.1 then
      (C * Acl ^ (ir.1.1 - 1 - jc.1.1) * Bcl) ir.2 jc.2
    else
      0

theorem blockToeplitz_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (Nh : ℕ) :
    blockToeplitz Acl Bcl C D Nh =
      of fun ir jc ↦
        if jc.1.1 = ir.1.1 then
          D ir.2 jc.2
        else if jc.1.1 < ir.1.1 then
          (C * Acl ^ (ir.1.1 - 1 - jc.1.1) * Bcl) ir.2 jc.2
        else
          0 := by rfl

@[simp, grind =]
lemma blockToeplitz_apply_diag (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (Nh : ℕ)
    (k : Fin (Nh + 1)) (r : ny) (c : na) :
    blockToeplitz Acl Bcl C D Nh (k, r) (k, c) = D r c := by
  simp [blockToeplitz]

lemma blockToeplitz_apply_lt (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (Nh : ℕ)
    {i j : Fin (Nh + 1)} (hij : j.1 < i.1) (r : ny) (c : na) :
    blockToeplitz Acl Bcl C D Nh (i, r) (j, c) =
      (C * Acl ^ (i.1 - 1 - j.1) * Bcl) r c := by
  have hne : j.1 ≠ i.1 := ne_of_lt hij
  have hij' : j < i := hij
  simp [blockToeplitz, hne, hij']

lemma blockToeplitz_apply_gt (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (Nh : ℕ)
    {i j : Fin (Nh + 1)} (hij : i.1 < j.1) (r : ny) (c : na) :
    blockToeplitz Acl Bcl C D Nh (i, r) (j, c) = 0 := by
  have hne : j.1 ≠ i.1 := ne_of_gt hij
  have hle : i ≤ j := le_of_lt hij
  simp [blockToeplitz, hne, hle]

/-- **Block Toeplitz input-output representation (`3_Framework_impact.tex:1`)**: when the
closed-loop system starts at equilibrium $x[0] = 0$, the stacked output vector $\mathbf{y}$ equals
$\mathcal{T} \mathbf{a}$. -/
theorem stackSignal_linearOutput_eq_blockToeplitz_mulVec [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (Nh : ℕ)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (a : ℕ → na → ℝ) :
    stackSignal Nh (linearOutput Acl Bcl C D x₀ a) =
      blockToeplitz Acl Bcl C D Nh *ᵥ stackSignal Nh a := by
  rw [isAtEquilibrium_iff.mp hx₀]
  ext ⟨i, r⟩
  rw [stackSignal_apply, linearOutput_apply, controlTrajectory_eq_pow_add_sum, mulVec_zero,
    zero_add, mulVec_sum]
  let term : ℕ → ℝ := fun k ↦
    if k = i.1 then (D *ᵥ a k) r
    else if k < i.1 then ((C * Acl ^ (i.1 - 1 - k) * Bcl) *ᵥ a k) r
    else 0
  have hrow :
      (blockToeplitz Acl Bcl C D Nh *ᵥ stackSignal Nh a) (i, r) =
        ∑ j : Fin (Nh + 1), term j.1 := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, term]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjeq : j.1 = i.1
    · have hjeq' : j = i := Fin.ext hjeq
      simp [blockToeplitz, hjeq']
    · by_cases hjlt : j.1 < i.1
      · have hjlt' : j < i := hjlt
        simp [blockToeplitz, hjeq, hjlt']
      · have hjlt' : ¬ j < i := hjlt
        simp [blockToeplitz, hjeq, hjlt']
  rw [hrow, Fin.sum_univ_eq_sum_range term]
  have hsub : Finset.range (i.1 + 1) ⊆ Finset.range (Nh + 1) := Finset.range_mono i.2
  have hzero : ∀ k ∈ Finset.range (Nh + 1), k ∉ Finset.range (i.1 + 1) → term k = 0 := by
    intro k _ hk
    have hgt : i.1 < k := by rw [Finset.mem_range, not_lt] at hk; omega
    have hne : k ≠ i.1 := ne_of_gt hgt
    have hnotlt : ¬ k < i.1 := not_lt_of_ge (le_of_lt hgt)
    simp [term, hne, hnotlt]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_range_succ]
  have hdiag : term i.1 = (D *ᵥ a i.1) r := by simp [term]
  have hlt :
      ∑ k ∈ Finset.range i.1, term k =
        (∑ k ∈ Finset.range i.1, C *ᵥ ((Acl ^ (i.1 - 1 - k) * Bcl) *ᵥ a k)) r := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < i.1 := Finset.mem_range.mp hk
    have hkne : k ≠ i.1 := ne_of_lt hklt
    simp [term, hkne, hklt, ← mulVec_mulVec]
  rw [hdiag, hlt, Pi.add_apply]

end BlockToeplitz

section ToeplitzEnergyAndOptimization

variable {nx na ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype na] [Fintype ny]

/-- The finite-horizon $\ell_{2,[0, N_h]}$ energy of any signal $y$ equals the Euclidean dot
product $\mathbf{y} \cdot \mathbf{y}$ of its stacked vector $\mathbf{y} = \mathrm{stackSignal}\;
N_h\; y$. -/
theorem l2HorizonEnergy_eq_dotProduct_stackSignal (Nh : ℕ) (y : ℕ → ny → ℝ) :
    l2HorizonEnergy Nh y = stackSignal Nh y ⬝ᵥ stackSignal Nh y := by
  rw [l2HorizonEnergy_def, ← Fin.sum_univ_eq_sum_range (fun k ↦ y k ⬝ᵥ y k)]
  simp only [dotProduct, Fintype.sum_prod_type, stackSignal_apply]

/-- **Quadratic form representation of output energy (`\eqref{oog_toep}`)**: under
`IsAtEquilibrium x₀`, the finite-horizon $\ell_{2,[0, N_h]}$ energy of `linearOutput` equals
$\mathbf{a}^T \mathcal{T}^T \mathcal{T} \mathbf{a}$. -/
theorem l2HorizonEnergy_linearOutput_eq_quad
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (Nh : ℕ)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (a : ℕ → na → ℝ) :
    let 𝒯 := blockToeplitz Acl Bcl C D Nh
    let aStack := stackSignal Nh a
    l2HorizonEnergy Nh (linearOutput Acl Bcl C D x₀ a) =
      aStack ⬝ᵥ (𝒯ᵀ * 𝒯) *ᵥ aStack := by
  intro 𝒯 aStack
  rw [l2HorizonEnergy_eq_dotProduct_stackSignal,
    stackSignal_linearOutput_eq_blockToeplitz_mulVec Acl Bcl C D Nh hx₀ a]
  change (𝒯 *ᵥ aStack) ⬝ᵥ (𝒯 *ᵥ aStack) = aStack ⬝ᵥ (𝒯ᵀ * 𝒯) *ᵥ aStack
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]

end ToeplitzEnergyAndOptimization

section PrimalProblems

variable {αp αr β : Type*} [Fintype αp] [Fintype αr] [Fintype β]

/-- Stacked primal feasible set $\{ \mathbf{a} \mid \mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r
\mathbf{a} \le 1 \}$ of `\eqref{oog_toep}` (`3_Framework_impact.tex:3-8`). -/
def oogPrimalFeasibleSet (𝒯r : Matrix αr β ℝ) : Set (β → ℝ) :=
  {a | a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a ≤ 1}

theorem oogPrimalFeasibleSet_def (𝒯r : Matrix αr β ℝ) :
    oogPrimalFeasibleSet 𝒯r = {a | a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a ≤ 1} := by rfl

@[simp, grind =]
lemma mem_oogPrimalFeasibleSet_iff {𝒯r : Matrix αr β ℝ} {a : β → ℝ} :
    a ∈ oogPrimalFeasibleSet 𝒯r ↔ a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a ≤ 1 := Iff.rfl

theorem zero_mem_oogPrimalFeasibleSet (𝒯r : Matrix αr β ℝ) :
    (0 : β → ℝ) ∈ oogPrimalFeasibleSet 𝒯r := by
  simp [oogPrimalFeasibleSet]

theorem oogPrimalFeasibleSet_nonempty (𝒯r : Matrix αr β ℝ) :
    (oogPrimalFeasibleSet 𝒯r).Nonempty :=
  ⟨0, zero_mem_oogPrimalFeasibleSet 𝒯r⟩

/-- Set of achievable primal performance output energies
$\{ \mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} \mid \mathbf{a}^T \mathcal{T}_r^T
\mathcal{T}_r \mathbf{a} \le 1 \}$ of `\eqref{oog_toep}` (`3_Framework_impact.tex:3-8`). -/
def oogPrimalObjectiveSet (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) : Set ℝ :=
  (fun a : β → ℝ ↦ a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) '' oogPrimalFeasibleSet 𝒯r

theorem oogPrimalObjectiveSet_def (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    oogPrimalObjectiveSet 𝒯p 𝒯r =
      (fun a : β → ℝ ↦ a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) '' oogPrimalFeasibleSet 𝒯r := by rfl

@[simp]
theorem zero_mem_oogPrimalObjectiveSet (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    (0 : ℝ) ∈ oogPrimalObjectiveSet 𝒯p 𝒯r :=
  ⟨0, zero_mem_oogPrimalFeasibleSet 𝒯r, by simp⟩

theorem oogPrimalObjectiveSet_nonempty (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    (oogPrimalObjectiveSet 𝒯p 𝒯r).Nonempty :=
  ⟨0, zero_mem_oogPrimalObjectiveSet 𝒯p 𝒯r⟩

/-- Primal optimal attack impact $\gamma^* = \sup \{ \mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p
\mathbf{a} \mid \mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r \mathbf{a} \le 1 \}$
(`\eqref{opti_oog_primal}` and `\eqref{oog_toep}`). -/
noncomputable def oogPrimalValue (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) : ℝ :=
  sSup (oogPrimalObjectiveSet 𝒯p 𝒯r)

theorem oogPrimalValue_def (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    oogPrimalValue 𝒯p 𝒯r = sSup (oogPrimalObjectiveSet 𝒯p 𝒯r) := by rfl

end PrimalProblems

section DualProblems

variable {αp αr β : Type*} [Fintype αp] [Fintype αr]

/-- Convex dual SDP feasible set
$\{ \gamma \in \mathbb{R} \mid 0 \le \gamma \wedge \mathcal{T}_p^T \mathcal{T}_p - \gamma
\mathcal{T}_r^T \mathcal{T}_r \preceq 0 \}$ of `\eqref{opti_oog_dual}`
(`3_Framework_impact.tex:13-18` and `proof.tex:102`). -/
def oogDualFeasibleSet (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) : Set ℝ :=
  {γ : ℝ | 0 ≤ γ ∧ (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef}

theorem oogDualFeasibleSet_def (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    oogDualFeasibleSet 𝒯p 𝒯r =
      {γ : ℝ | 0 ≤ γ ∧ (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef} := by rfl

@[simp, grind =]
lemma mem_oogDualFeasibleSet_iff {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ} {γ : ℝ} :
    γ ∈ oogDualFeasibleSet 𝒯p 𝒯r ↔
      0 ≤ γ ∧ (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef := Iff.rfl

theorem oogDualFeasibleSet_bddBelow (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    BddBelow (oogDualFeasibleSet 𝒯p 𝒯r) :=
  ⟨0, fun _ hγ ↦ hγ.1⟩

/-- Dual SDP optimal value $\inf \{ \gamma \ge 0 \mid \mathcal{T}_p^T \mathcal{T}_p - \gamma
\mathcal{T}_r^T \mathcal{T}_r \preceq 0 \}$ of `\eqref{opti_oog_dual}`
(`3_Framework_impact.tex:13-18`). -/
noncomputable def oogDualValue (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) : ℝ :=
  sInf (oogDualFeasibleSet 𝒯p 𝒯r)

theorem oogDualValue_def (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    oogDualValue 𝒯p 𝒯r = sInf (oogDualFeasibleSet 𝒯p 𝒯r) := by rfl

/-- **Assumption 4.1 (``, `4_Framework_attack.tex:33-35`)**:
the value of the optimization problem `\eqref{opti_oog_dual}` (and `\eqref{opti_oog_primal}`) is
bounded, i.e., `oogDualFeasibleSet 𝒯p 𝒯r` is nonempty (equivalently, `oogPrimalObjectiveSet 𝒯p 𝒯r`
is bounded above). -/
def IsBoundedOOGDual (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) : Prop :=
  (oogDualFeasibleSet 𝒯p 𝒯r).Nonempty

theorem isBoundedOOGDual_def (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    IsBoundedOOGDual 𝒯p 𝒯r = (oogDualFeasibleSet 𝒯p 𝒯r).Nonempty := by rfl

@[simp, grind =]
lemma isBoundedOOGDual_iff {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ} :
    IsBoundedOOGDual 𝒯p 𝒯r ↔ (oogDualFeasibleSet 𝒯p 𝒯r).Nonempty := Iff.rfl

end DualProblems

end Papers.arxiv_2109_02954
