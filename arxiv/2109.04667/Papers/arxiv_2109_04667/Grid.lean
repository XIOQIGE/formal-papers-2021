module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing He, Jingwei Hu, and Zhennan Zhou, "A Structure Preserving Numerical Scheme for Fokker-Planck
Equations of Structured Neural Networks with Learning Rules", arXiv:2109.04667v2,
https://arxiv.org/abs/2109.04667v2 (also SIAM J. Sci. Comput., 2022,
https://doi.org/10.1137/21m1445600). Original paper copyright (c) 2021 the authors, licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/, provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.Positivity

/-!
# Grid Geometry, Observables, Numerical Fluxes, and Finite-Volume Schemes (arXiv:2109.04667v2)

Formalization of Section 2.1 and Section 2.2 of Qing He, Jingwei Hu, and Zhennan Zhou,
*A Structure Preserving Numerical Scheme for Fokker--Planck Equations of Structured Neural Networks
with Learning Rules* (`arXiv:2109.04667v2`, `update_2022Apr21.tex`):

1. **Grid geometry and coefficients**: uniform computational mesh `Grid nv nw` on
   $[V_{\min}, V_F] \times [W_{\min}, W_{\max}]$ with time step $\Delta t$, spacings
   $\Delta v, \Delta w$, nodes $v_i, w_j, t^m$, and model coefficients `NnlifCoeffs`
   ($a, \varepsilon, I, K, \sigma$).
2. **Discrete observables**: firing rate $N_j^m$ (`firingRate`), total firing rate
   $\overline{N}^m$ (`totalFiringRate`), synaptic weight marginal $H_j^m$ (`weightDist`), and total
   mass (`totalMass`).
3. **$w$-wise Godunov flux and $v$-wise Scharfetter--Gummel flux**: the explicit nonlinear Godunov
   flux `godunovWFlux` for the $w$-advection velocity $\overline{N}^m N_j^m K(w_j) - w_j$, the
   Scharfetter--Gummel Maxwellian weights `sgWeight` (and $w_j$-weighted variant `sgWeightFull`),
   harmonic mean `harmonicMean`, Heaviside function `heaviside`, and implicit reset-flux-shifted
   $v$-flux `vFlux`.
4. **Combined and split schemes**: the finite-volume scheme `IsSchemeStep`, its equivalent
   $w$/$v$-split formulation `IsWSplitStep` and `IsVSplitStep`, and the $v$-SI / $v$-FI
   specializations `IsVSIStep` and `IsVFIStep`.

## Main declarations

- `Papers.arxiv_2109_04667.Grid`, `Papers.arxiv_2109_04667.NnlifCoeffs`
- `Papers.arxiv_2109_04667.Grid.dv`, `Papers.arxiv_2109_04667.Grid.dw`,
  `Papers.arxiv_2109_04667.Grid.vPoint`, `Papers.arxiv_2109_04667.Grid.vHalf`,
  `Papers.arxiv_2109_04667.Grid.wPoint`, `Papers.arxiv_2109_04667.Grid.tPoint`
- `Papers.arxiv_2109_04667.firingRate`, `Papers.arxiv_2109_04667.totalFiringRate`,
  `Papers.arxiv_2109_04667.weightDist`, `Papers.arxiv_2109_04667.totalMass`
- `Papers.arxiv_2109_04667.advectionCoeff`, `Papers.arxiv_2109_04667.physWFlux`,
  `Papers.arxiv_2109_04667.godunovWFlux`, `Papers.arxiv_2109_04667.schemeGodunovWFlux`
- `Papers.arxiv_2109_04667.heaviside`, `Papers.arxiv_2109_04667.harmonicMean`,
  `Papers.arxiv_2109_04667.sgWeight`, `Papers.arxiv_2109_04667.sgWeightFull`,
  `Papers.arxiv_2109_04667.sgNodeWeights`, `Papers.arxiv_2109_04667.sgNodeWeightsFull`,
  `Papers.arxiv_2109_04667.vFlux`
- `Papers.arxiv_2109_04667.IsSchemeStep`, `Papers.arxiv_2109_04667.IsWSplitStep`,
  `Papers.arxiv_2109_04667.IsVSplitStep`, `Papers.arxiv_2109_04667.IsVSIStep`,
  `Papers.arxiv_2109_04667.IsVFIStep`, `Papers.arxiv_2109_04667.isSchemeStep_iff_exists_split`

## Source correspondence

From `arXiv:2109.04667v2` (`update_2022Apr21.tex`):
- Section 2.1, eqs. (2.1)–(2.6): `Grid`, `dv`, `dw`, `vPoint`, `wPoint`, `tPoint`, `firingRate`,
  `totalFiringRate`, `weightDist`. Note that eq. (2.2) prints $t^m = m \Delta v$ (meant
  $m \Delta t$), eq. (2.5) writes $\sum_{j=0}^{n_v} N_j^m$ (meant $n_w$), and eq. (2.6) writes
  $\sum_{i=1}^{n_v} p_{i,j}^m$ instead of the active cell sum $\sum_{i=0}^{n_v-1} p_{i,j}^m$.
- Section 2.2, eqs. (2.7)–(2.13): `godunovWFlux`, `heaviside`, `harmonicMean`, `sgWeight`,
  `vFlux`, `IsSchemeStep`, `IsWSplitStep`, `IsVSplitStep`, `IsVSIStep`, `IsVFIStep`,
  `isSchemeStep_iff_exists_split`.

## Formalization notes

Minor grid-index typographical normalizations in Section 2.1 are documented above.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_04667

open Finset

/-! ### 1. Grid Geometry and Model Coefficients -/

/-- Uniform computational grid on $[V_{\min}, V_F] \times [W_{\min}, W_{\max}]$ with $n_v$ active
$v$-cells, $n_w + 1$ $w$-cells, and time step $\Delta t$. -/
@[ext]
structure Grid (nv nw : ℕ) where
  /-- Left truncated voltage boundary $V_{\min}$. -/
  vMin : ℝ
  /-- Firing threshold voltage $V_F$. -/
  vF : ℝ
  /-- Left truncated synaptic weight boundary $W_{\min}$. -/
  wMin : ℝ
  /-- Right truncated synaptic weight boundary $W_{\max}$. -/
  wMax : ℝ
  /-- Time step $\Delta t$. -/
  dt : ℝ

/-- PDE and learning-rule coefficients for the structured NNLIF Fokker--Planck model. -/
@[ext]
structure NnlifCoeffs where
  /-- Noise amplitude $a = \sigma_{\mathrm{noise}}^2 / 2$. -/
  a : ℝ
  /-- Multiscale relaxation ratio $\varepsilon$. -/
  eps : ℝ
  /-- External input current $I(w)$. -/
  I : ℝ → ℝ
  /-- Hebbian learning strength $K(w)$. -/
  K : ℝ → ℝ
  /-- Global firing-rate interaction function $\sigma(\overline{N})$. -/
  σ : ℝ → ℝ

namespace Grid

variable {nv nw : ℕ}

/-- Voltage mesh width $\Delta v = (V_F - V_{\min}) / n_v$. -/
def dv (g : Grid nv nw) : ℝ :=
  (g.vF - g.vMin) / (nv : ℝ)

/-- Definitional unfolding of `Grid.dv`. -/
theorem dv_def (g : Grid nv nw) : g.dv = (g.vF - g.vMin) / (nv : ℝ) := rfl

/-- Synaptic weight mesh width $\Delta w = (W_{\max} - W_{\min}) / n_w$. -/
def dw (g : Grid nv nw) : ℝ :=
  (g.wMax - g.wMin) / (nw : ℝ)

/-- Definitional unfolding of `Grid.dw`. -/
theorem dw_def (g : Grid nv nw) : g.dw = (g.wMax - g.wMin) / (nw : ℝ) := rfl

/-- Voltage mesh width $\Delta v$ is strictly positive when $n_v \ne 0$ and $V_{\min} < V_F$. -/
theorem dv_pos [NeZero nv] {g : Grid nv nw} (hv : g.vMin < g.vF) : 0 < g.dv :=
  div_pos (sub_pos.mpr hv) (Nat.cast_pos.mpr (NeZero.pos nv))

/-- Voltage mesh width $\Delta v$ is nonzero when $n_v \ne 0$ and $V_{\min} < V_F$. -/
theorem dv_ne_zero [NeZero nv] {g : Grid nv nw} (hv : g.vMin < g.vF) : g.dv ≠ 0 :=
  (dv_pos hv).ne'

/-- Weight mesh width $\Delta w$ is strictly positive when $n_w \ne 0$ and $W_{\min} < W_{\max}$. -/
theorem dw_pos [NeZero nw] {g : Grid nv nw} (hw : g.wMin < g.wMax) : 0 < g.dw :=
  div_pos (sub_pos.mpr hw) (Nat.cast_pos.mpr (NeZero.pos nw))

/-- Weight mesh width $\Delta w$ is nonzero when $n_w \ne 0$ and $W_{\min} < W_{\max}$. -/
theorem dw_ne_zero [NeZero nw] {g : Grid nv nw} (hw : g.wMin < g.wMax) : g.dw ≠ 0 :=
  (dw_pos hw).ne'

/-- Voltage grid point $v_i = V_{\min} + i \Delta v$ for $i \in \{0, \dots, n_v\}$. -/
def vPoint (g : Grid nv nw) (i : Fin (nv + 1)) : ℝ :=
  g.vMin + (i : ℝ) * g.dv

/-- Definitional unfolding of `Grid.vPoint`. -/
theorem vPoint_def (g : Grid nv nw) (i : Fin (nv + 1)) :
    g.vPoint i = g.vMin + (i : ℝ) * g.dv := rfl

/-- Left voltage grid endpoint $v_0 = V_{\min}$. -/
@[simp, grind =]
theorem vPoint_zero (g : Grid nv nw) : g.vPoint 0 = g.vMin := by
  simp [vPoint_def]

/-- Right voltage grid endpoint $v_{n_v} = V_F$ whenever $n_v \ne 0$. -/
@[simp, grind =]
theorem vPoint_last [NeZero nv] (g : Grid nv nw) : g.vPoint (Fin.last nv) = g.vF := by
  rw [vPoint_def, Fin.val_last, dv_def]
  have hnv : (nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nv)
  field_simp [hnv]
  ring

/-- Voltage cell interface midpoint $v_{i+1/2} = V_{\min} + (i + 1/2) \Delta v$. -/
def vHalf (g : Grid nv nw) (i : Fin nv) : ℝ :=
  g.vMin + ((i : ℝ) + 1 / 2) * g.dv

/-- Definitional unfolding of `Grid.vHalf`. -/
theorem vHalf_def (g : Grid nv nw) (i : Fin nv) :
    g.vHalf i = g.vMin + ((i : ℝ) + 1 / 2) * g.dv := rfl

/-- Synaptic weight grid point $w_j = W_{\min} + j \Delta w$ for $j \in \{0, \dots, n_w\}$. -/
def wPoint (g : Grid nv nw) (j : Fin (nw + 1)) : ℝ :=
  g.wMin + (j : ℝ) * g.dw

/-- Definitional unfolding of `Grid.wPoint`. -/
theorem wPoint_def (g : Grid nv nw) (j : Fin (nw + 1)) :
    g.wPoint j = g.wMin + (j : ℝ) * g.dw := rfl

/-- Left synaptic weight endpoint $w_0 = W_{\min}$. -/
@[simp, grind =]
theorem wPoint_zero (g : Grid nv nw) : g.wPoint 0 = g.wMin := by
  simp [wPoint_def]

/-- Right synaptic weight endpoint $w_{n_w} = W_{\max}$ whenever $n_w \ne 0$. -/
@[simp, grind =]
theorem wPoint_last [NeZero nw] (g : Grid nv nw) : g.wPoint (Fin.last nw) = g.wMax := by
  rw [wPoint_def, Fin.val_last, dw_def]
  have hnw : (nw : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nw)
  field_simp [hnw]
  ring

/-- Discrete time level $t^m = m \Delta t$. -/
def tPoint (g : Grid nv nw) (m : ℕ) : ℝ :=
  (m : ℝ) * g.dt

/-- Definitional unfolding of `Grid.tPoint`. -/
theorem tPoint_def (g : Grid nv nw) (m : ℕ) : g.tPoint m = (m : ℝ) * g.dt := rfl

end Grid

/-- Index $n_v - 1$ of the last interior $v$-cell adjacent to the firing threshold $V_F$. -/
def lastActiveIdx (nv : ℕ) [NeZero nv] : Fin nv :=
  ⟨nv - 1, Nat.sub_lt (NeZero.pos nv) Nat.one_pos⟩

/-- Definitional unfolding of `lastActiveIdx`. -/
theorem lastActiveIdx_def (nv : ℕ) [NeZero nv] :
    lastActiveIdx nv = ⟨nv - 1, Nat.sub_lt (NeZero.pos nv) Nat.one_pos⟩ := rfl

/-- Numeric value of `lastActiveIdx nv` is `nv - 1`. -/
@[simp, grind =]
theorem val_lastActiveIdx (nv : ℕ) [NeZero nv] : (lastActiveIdx nv : ℕ) = nv - 1 := rfl

/-! ### 2. Discrete Firing Rates, Marginal Distributions, and Total Mass -/

section Observables

variable {nv nw : ℕ}

/-- Discrete firing rate $N_j^m = a \, p_{n_v - 1, j}^m / \Delta v$ at synaptic weight $w_j$. -/
def firingRate [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (j : Fin (nw + 1)) : ℝ :=
  c.a * p (lastActiveIdx nv).castSucc j / g.dv

/-- Definitional unfolding of `firingRate`. -/
theorem firingRate_def [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (j : Fin (nw + 1)) :
    firingRate g c p j = c.a * p (lastActiveIdx nv).castSucc j / g.dv := rfl

/-- Finite-difference identity $N_j^m = -a (p_{n_v, j}^m - p_{n_v - 1, j}^m) / \Delta v$ under
the Dirichlet condition $p_{n_v, j}^m = 0$. -/
theorem firingRate_eq_neg_diff [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    {p : Fin (nv + 1) → Fin (nw + 1) → ℝ} {j : Fin (nw + 1)} (hbc : p (Fin.last nv) j = 0) :
    firingRate g c p j =
      -c.a * (p (Fin.last nv) j - p (lastActiveIdx nv).castSucc j) / g.dv := by
  rw [firingRate_def, hbc]
  ring

/-- Nonnegativity of `firingRate` when $a \ge 0$, $\Delta v > 0$, and $p_{n_v-1, j} \ge 0$. -/
theorem firingRate_nonneg [NeZero nv] {g : Grid nv nw} {c : NnlifCoeffs}
    (ha : 0 ≤ c.a) (hdv : 0 ≤ g.dv) {p : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    {j : Fin (nw + 1)} (hp : 0 ≤ p (lastActiveIdx nv).castSucc j) :
    0 ≤ firingRate g c p j := by
  rw [firingRate_def]
  exact div_nonneg (mul_nonneg ha hp) hdv

/-- Discrete total firing rate $\overline{N}^m = \Delta w \sum_{j=0}^{n_w} N_j^m$. -/
def totalFiringRate [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) : ℝ :=
  g.dw * ∑ j : Fin (nw + 1), firingRate g c p j

/-- Definitional unfolding of `totalFiringRate`. -/
theorem totalFiringRate_def [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    totalFiringRate g c p = g.dw * ∑ j : Fin (nw + 1), firingRate g c p j := rfl

/-- Nonnegativity of `totalFiringRate` for nonnegative densities and parameters. -/
theorem totalFiringRate_nonneg [NeZero nv] {g : Grid nv nw} {c : NnlifCoeffs}
    (ha : 0 ≤ c.a) (hdv : 0 ≤ g.dv) (hdw : 0 ≤ g.dw) {p : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p (lastActiveIdx nv).castSucc j) :
    0 ≤ totalFiringRate g c p := by
  rw [totalFiringRate_def]
  exact mul_nonneg hdw (Finset.sum_nonneg fun j _ ↦ firingRate_nonneg ha hdv (hp j))

/-- Discrete marginal synaptic weight distribution
$H_j^m = \Delta v \sum_{i=0}^{n_v - 1} p_{i, j}^m$. -/
def weightDist (g : Grid nv nw) (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (j : Fin (nw + 1)) : ℝ :=
  g.dv * ∑ i : Fin nv, p i.castSucc j

/-- Definitional unfolding of `weightDist`. -/
theorem weightDist_def (g : Grid nv nw) (p : Fin (nv + 1) → Fin (nw + 1) → ℝ)
    (j : Fin (nw + 1)) :
    weightDist g p j = g.dv * ∑ i : Fin nv, p i.castSucc j := rfl

/-- Nonnegativity of `weightDist` when $\Delta v \ge 0$ and $p \ge 0$. -/
theorem weightDist_nonneg {g : Grid nv nw} (hdv : 0 ≤ g.dv)
    {p : Fin (nv + 1) → Fin (nw + 1) → ℝ} (hp : ∀ i : Fin nv, ∀ j, 0 ≤ p i.castSucc j)
    (j : Fin (nw + 1)) : 0 ≤ weightDist g p j := by
  rw [weightDist_def]
  exact mul_nonneg hdv (Finset.sum_nonneg fun i _ ↦ hp i j)

/-- Total discrete grid sum $\sum_{i=0}^{n_v} \sum_{j=0}^{n_w} p_{i, j}$. -/
def totalMass (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) : ℝ :=
  ∑ i : Fin (nv + 1), ∑ j : Fin (nw + 1), p i j

/-- Definitional unfolding of `totalMass`. -/
theorem totalMass_def (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    totalMass p = ∑ i : Fin (nv + 1), ∑ j : Fin (nw + 1), p i j := rfl

/-- When the boundary values $p_{n_v, j}$ vanish, `totalMass p` equals the sum over active interior
cells $i \in \{0, \dots, n_v - 1\}$. -/
theorem totalMass_eq_active {p : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hbc : ∀ j : Fin (nw + 1), p (Fin.last nv) j = 0) :
    totalMass p = ∑ i : Fin nv, ∑ j : Fin (nw + 1), p i.castSucc j := by
  rw [totalMass_def, Fin.sum_univ_castSucc]
  simp [hbc]

end Observables

/-! ### 3. $w$-Wise Godunov Numerical Flux -/

section GodunovFlux

variable {nv nw : ℕ}

/-- Synaptic weight advection speed $\overline{N} N_j K(w_j) - w_j$ at node $w_j$. -/
def advectionCoeff (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ) (N : Fin (nw + 1) → ℝ)
    (j : Fin (nw + 1)) : ℝ :=
  nbar * N j * c.K (g.wPoint j) - g.wPoint j

/-- Definitional unfolding of `advectionCoeff`. -/
theorem advectionCoeff_def (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ) (N : Fin (nw + 1) → ℝ)
    (j : Fin (nw + 1)) :
    advectionCoeff g c nbar N j = nbar * N j * c.K (g.wPoint j) - g.wPoint j := rfl

/-- Physical $w$-wise flux $\Phi_{i, j} = (\overline{N} N_j K(w_j) - w_j) p_{i, j}$. -/
def physWFlux (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ) (N : Fin (nw + 1) → ℝ)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) (j : Fin (nw + 1)) : ℝ :=
  advectionCoeff g c nbar N j * p i.castSucc j

/-- Definitional unfolding of `physWFlux`. -/
theorem physWFlux_def (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ) (N : Fin (nw + 1) → ℝ)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) (j : Fin (nw + 1)) :
    physWFlux g c nbar N p i j = advectionCoeff g c nbar N j * p i.castSucc j := rfl

/-- Explicit $w$-wise Godunov interface flux $\Phi_{i, k - 1/2}$ indexed by $k \in \{0, \dots,
n_w + 1\}$: zero at the outer boundaries $k = 0$ ($j = -1/2$) and $k = n_w + 1$ ($j = n_w + 1/2$),
and $\min/\max$ Riemann selector at interior interfaces $k = j + 1$ ($j \in \{0, \dots, n_w - 1\}$).
-/
def godunovWFlux (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ) (N : Fin (nw + 1) → ℝ)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) (k : Fin (nw + 2)) : ℝ :=
  if hk0 : k.val = 0 then 0
  else if hklast : k.val = nw + 1 then 0
  else
    let j : Fin nw := ⟨k.val - 1, by omega⟩
    let ΦL := physWFlux g c nbar N p i j.castSucc
    let ΦR := physWFlux g c nbar N p i j.succ
    if p i.castSucc j.castSucc ≤ p i.castSucc j.succ then min ΦL ΦR else max ΦL ΦR

/-- Definitional unfolding of `godunovWFlux`. -/
theorem godunovWFlux_def (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ) (N : Fin (nw + 1) → ℝ)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) (k : Fin (nw + 2)) :
    godunovWFlux g c nbar N p i k =
      if hk0 : k.val = 0 then 0
      else if hklast : k.val = nw + 1 then 0
      else
        let j : Fin nw := ⟨k.val - 1, by omega⟩
        let ΦL := physWFlux g c nbar N p i j.castSucc
        let ΦR := physWFlux g c nbar N p i j.succ
        if p i.castSucc j.castSucc ≤ p i.castSucc j.succ then min ΦL ΦR else max ΦL ΦR := rfl

/-- Left zero-flux boundary value $\Phi_{i, -1/2} = 0$. -/
@[simp, grind =]
theorem godunovWFlux_zero (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ) (N : Fin (nw + 1) → ℝ)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) :
    godunovWFlux g c nbar N p i 0 = 0 := by
  simp [godunovWFlux_def]

/-- Right zero-flux boundary value $\Phi_{i, n_w + 1/2} = 0$. -/
@[simp, grind =]
theorem godunovWFlux_last (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ) (N : Fin (nw + 1) → ℝ)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) :
    godunovWFlux g c nbar N p i (Fin.last (nw + 1)) = 0 := by
  simp [godunovWFlux_def]

/-- Interior interface formula for `godunovWFlux` at $k = j + 1/2$ ($j \in \{0, \dots, n_w - 1\}$).
-/
theorem godunovWFlux_interior (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ) (N : Fin (nw + 1) → ℝ)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) (j : Fin nw) :
    godunovWFlux g c nbar N p i j.castSucc.succ =
      if p i.castSucc j.castSucc ≤ p i.castSucc j.succ then
        min (physWFlux g c nbar N p i j.castSucc) (physWFlux g c nbar N p i j.succ)
      else
        max (physWFlux g c nbar N p i j.castSucc) (physWFlux g c nbar N p i j.succ) := by
  have hk0 : (j.castSucc.succ : Fin (nw + 2)).val ≠ 0 := by simp
  have hklast : (j.castSucc.succ : Fin (nw + 2)).val ≠ nw + 1 := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  rw [godunovWFlux_def, dite_eq_right (fun h ↦ absurd h hk0),
    dite_eq_right (fun h ↦ absurd h hklast)]
  rfl

/-- Scheme $w$-wise Godunov flux evaluated at the current step's firing rates
`totalFiringRate g c p` and `firingRate g c p`. -/
def schemeGodunovWFlux [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) (k : Fin (nw + 2)) : ℝ :=
  godunovWFlux g c (totalFiringRate g c p) (firingRate g c p) p i k

/-- Definitional unfolding of `schemeGodunovWFlux`. -/
theorem schemeGodunovWFlux_def [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) (k : Fin (nw + 2)) :
    schemeGodunovWFlux g c p i k =
      godunovWFlux g c (totalFiringRate g c p) (firingRate g c p) p i k := rfl

/-- Telescoping cancellation of any boundary-vanishing interface flux across $j \in \{0, \dots,
n_w\}$. -/
theorem sum_interface_diff_eq_zero {n : ℕ} (f : Fin (n + 2) → ℝ) (h0 : f 0 = 0)
    (hlast : f (Fin.last (n + 1)) = 0) :
    ∑ j : Fin (n + 1), (f j.succ - f j.castSucc) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hcast := Fin.sum_univ_castSucc f
  have hsucc := Fin.sum_univ_succ f
  rw [hlast, add_zero] at hcast
  rw [h0, zero_add] at hsucc
  linarith

/-- Zero-sum conservation property of `godunovWFlux` over $j \in \{0, \dots, n_w\}$. -/
theorem sum_godunovWFlux_diff_eq_zero (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (N : Fin (nw + 1) → ℝ) (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) :
    ∑ j : Fin (nw + 1),
      (godunovWFlux g c nbar N p i j.succ - godunovWFlux g c nbar N p i j.castSucc) = 0 :=
  sum_interface_diff_eq_zero _ (godunovWFlux_zero g c nbar N p i)
    (godunovWFlux_last g c nbar N p i)

end GodunovFlux

/-! ### 4. Scharfetter--Gummel Weights, Heaviside Function, and $v$-Wise Flux -/

section ScharfetterGummel

variable {nv nw : ℕ}

/-- Heaviside step function $\eta(x) = 1$ for $x \ge 0$ and $0$ for $x < 0$. -/
def heaviside (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def (x : ℝ) : heaviside x = if 0 ≤ x then 1 else 0 := rfl

/-- Evaluation of `heaviside` on nonnegative arguments. -/
@[simp, grind =]
theorem heaviside_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heaviside x = 1 := by
  rw [heaviside_def, ite_eq_left hx]

/-- Evaluation of `heaviside` on negative arguments. -/
@[simp, grind =]
theorem heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by
  rw [heaviside_def, ite_eq_right (not_le.mpr hx)]

/-- Exact grid evaluation $\eta(v_{i+1/2} - v_r) = \mathbf{1}_{r \le i}$ whenever $\Delta v > 0$. -/
theorem heaviside_vHalf_sub_vPoint {g : Grid nv nw} (hdv : 0 < g.dv) (i r : Fin nv) :
    heaviside (g.vHalf i - g.vPoint r.castSucc) = if r ≤ i then 1 else 0 := by
  have hdiff : g.vHalf i - g.vPoint r.castSucc = ((i : ℝ) - (r : ℝ) + 1 / 2) * g.dv := by
    rw [Grid.vHalf_def, Grid.vPoint_def, Fin.val_castSucc]
    ring
  rw [hdiff]
  by_cases hri : r ≤ i
  · have hcast : (r : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hri)
    have hnonneg : 0 ≤ ((i : ℝ) - (r : ℝ) + 1 / 2) * g.dv :=
      mul_nonneg (by linarith) hdv.le
    rw [heaviside_of_nonneg hnonneg, ite_eq_left hri]
  · have hlt : (i : ℕ) + 1 ≤ (r : ℕ) := Nat.succ_le_of_lt (not_le.mp hri)
    have hcast : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
    have hneg : ((i : ℝ) - (r : ℝ) + 1 / 2) * g.dv < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hdv
    rw [heaviside_of_neg hneg, ite_eq_right hri]

/-- Harmonic mean $2 x y / (x + y)$ used for Scharfetter--Gummel interface weights
$M_{i+1/2, j}^{\overline{N}}$. -/
def harmonicMean (x y : ℝ) : ℝ :=
  2 * x * y / (x + y)

/-- Definitional unfolding of `harmonicMean`. -/
theorem harmonicMean_def (x y : ℝ) : harmonicMean x y = 2 * x * y / (x + y) := rfl

/-- Positivity of `harmonicMean` for strictly positive inputs. -/
theorem harmonicMean_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < harmonicMean x y := by
  rw [harmonicMean_def]
  positivity

/-- Symmetry of `harmonicMean`. -/
theorem harmonicMean_symm (x y : ℝ) : harmonicMean x y = harmonicMean y x := by
  rw [harmonicMean_def, harmonicMean_def]
  ring

/-- Nodal Scharfetter--Gummel Maxwellian weight
$\exp(-(-v_i + I(w_j) + \sigma(\overline{N}))^2 / (2a))$. -/
noncomputable def sgWeight (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (i : Fin (nv + 1)) (j : Fin (nw + 1)) : ℝ :=
  Real.exp (-((-g.vPoint i + c.I (g.wPoint j) + c.σ nbar) ^ 2 / (2 * c.a)))

/-- Definitional unfolding of `sgWeight`. -/
theorem sgWeight_def (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (i : Fin (nv + 1)) (j : Fin (nw + 1)) :
    sgWeight g c nbar i j =
      Real.exp (-((-g.vPoint i + c.I (g.wPoint j) + c.σ nbar) ^ 2 / (2 * c.a))) := rfl

/-- Strict positivity of `sgWeight`. -/
theorem sgWeight_pos (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (i : Fin (nv + 1)) (j : Fin (nw + 1)) : 0 < sgWeight g c nbar i j := by
  rw [sgWeight_def]
  exact Real.exp_pos _

/-- Weight-coupled Scharfetter--Gummel Maxwellian weight
$\exp(-(-v_i + I(w_j) + w_j \sigma(\overline{N}))^2 / (2a))$ matching the drift
$-v + I(w) + w \sigma(\overline{N})$. -/
noncomputable def sgWeightFull (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (i : Fin (nv + 1)) (j : Fin (nw + 1)) : ℝ :=
  Real.exp (-((-g.vPoint i + c.I (g.wPoint j) + g.wPoint j * c.σ nbar) ^ 2 / (2 * c.a)))

/-- Definitional unfolding of `sgWeightFull`. -/
theorem sgWeightFull_def (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (i : Fin (nv + 1)) (j : Fin (nw + 1)) :
    sgWeightFull g c nbar i j =
      Real.exp
        (-((-g.vPoint i + c.I (g.wPoint j) + g.wPoint j * c.σ nbar) ^ 2 / (2 * c.a))) := rfl

/-- Strict positivity of `sgWeightFull`. -/
theorem sgWeightFull_pos (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (i : Fin (nv + 1)) (j : Fin (nw + 1)) : 0 < sgWeightFull g c nbar i j := by
  rw [sgWeightFull_def]
  exact Real.exp_pos _

/-- Active interior node weights `M_{0..nv-1, j}` induced by `sgWeight`. -/
noncomputable def sgNodeWeights (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (j : Fin (nw + 1)) : Fin nv → ℝ :=
  fun i ↦ sgWeight g c nbar i.castSucc j

/-- Definitional unfolding of `sgNodeWeights`. -/
theorem sgNodeWeights_def (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (j : Fin (nw + 1)) (i : Fin nv) :
    sgNodeWeights g c nbar j i = sgWeight g c nbar i.castSucc j := rfl

/-- Strict positivity of `sgNodeWeights`. -/
theorem sgNodeWeights_pos (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (j : Fin (nw + 1)) (i : Fin nv) : 0 < sgNodeWeights g c nbar j i :=
  sgWeight_pos g c nbar i.castSucc j

/-- Active interior node weights `M_{0..nv-1, j}` induced by `sgWeightFull`. -/
noncomputable def sgNodeWeightsFull (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (j : Fin (nw + 1)) : Fin nv → ℝ :=
  fun i ↦ sgWeightFull g c nbar i.castSucc j

/-- Definitional unfolding of `sgNodeWeightsFull`. -/
theorem sgNodeWeightsFull_def (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (j : Fin (nw + 1)) (i : Fin nv) :
    sgNodeWeightsFull g c nbar j i = sgWeightFull g c nbar i.castSucc j := rfl

/-- Strict positivity of `sgNodeWeightsFull`. -/
theorem sgNodeWeightsFull_pos (g : Grid nv nw) (c : NnlifCoeffs) (nbar : ℝ)
    (j : Fin (nw + 1)) (i : Fin nv) : 0 < sgNodeWeightsFull g c nbar j i :=
  sgWeightFull_pos g c nbar i.castSucc j

/-- Implicit $v$-wise Scharfetter--Gummel numerical flux with flux-shift $F_{k - 1/2}$ indexed by
$k \in \{0, \dots, n_v\}$: zero at $k = 0$ ($i = -1/2$) and $k = n_v$ ($i = n_v - 1/2$), and
$a \frac{M_{i+1/2}}{\Delta v} (\frac{p_{i+1}}{M_{i+1}} - \frac{p_i}{M_i}) + N \eta(v_{i+1/2} - V_R)$
for interior interfaces $k = i + 1$ ($0 \le i \le n_v - 2$). -/
noncomputable def vFlux (M : Fin nv → ℝ) (g : Grid nv nw) (a : ℝ) (r : Fin nv)
    (NNext : ℝ) (pNextCol : Fin nv → ℝ) (k : Fin (nv + 1)) : ℝ :=
  if hk0 : k.val = 0 then 0
  else if hknv : k.val = nv then 0
  else
    let i : Fin nv := ⟨k.val - 1, by omega⟩
    let i1 : Fin nv := ⟨k.val, by omega⟩
    let Mhalf := harmonicMean (M i) (M i1)
    a * (Mhalf / g.dv) * (pNextCol i1 / M i1 - pNextCol i / M i) +
      NNext * heaviside (g.vHalf i - g.vPoint r.castSucc)

/-- Definitional unfolding of `vFlux`. -/
theorem vFlux_def (M : Fin nv → ℝ) (g : Grid nv nw) (a : ℝ) (r : Fin nv)
    (NNext : ℝ) (pNextCol : Fin nv → ℝ) (k : Fin (nv + 1)) :
    vFlux M g a r NNext pNextCol k =
      if hk0 : k.val = 0 then 0
      else if hknv : k.val = nv then 0
      else
        let i : Fin nv := ⟨k.val - 1, by omega⟩
        let i1 : Fin nv := ⟨k.val, by omega⟩
        let Mhalf := harmonicMean (M i) (M i1)
        a * (Mhalf / g.dv) * (pNextCol i1 / M i1 - pNextCol i / M i) +
          NNext * heaviside (g.vHalf i - g.vPoint r.castSucc) := rfl

/-- Left no-flux boundary condition $F_{-1/2} = 0$. -/
@[simp, grind =]
theorem vFlux_zero (M : Fin nv → ℝ) (g : Grid nv nw) (a : ℝ) (r : Fin nv)
    (NNext : ℝ) (pNextCol : Fin nv → ℝ) :
    vFlux M g a r NNext pNextCol 0 = 0 := by
  simp [vFlux_def]

/-- Right boundary flux cutoff $F_{n_v - 1/2} = 0$. -/
@[simp, grind =]
theorem vFlux_last (M : Fin nv → ℝ) (g : Grid nv nw) (a : ℝ) (r : Fin nv)
    (NNext : ℝ) (pNextCol : Fin nv → ℝ) :
    vFlux M g a r NNext pNextCol (Fin.last nv) = 0 := by
  simp [vFlux_def]

/-- Interior interface formula for `vFlux` when $i + 1 < n_v$ ($0 \le i \le n_v - 2$). -/
theorem vFlux_interior (M : Fin nv → ℝ) (g : Grid nv nw) (a : ℝ) (r : Fin nv)
    (NNext : ℝ) (pNextCol : Fin nv → ℝ) {i : ℕ} (hi : i + 1 < nv) :
    vFlux M g a r NNext pNextCol ⟨i + 1, by omega⟩ =
      a * (harmonicMean (M ⟨i, by omega⟩) (M ⟨i + 1, hi⟩) / g.dv) *
          (pNextCol ⟨i + 1, hi⟩ / M ⟨i + 1, hi⟩ - pNextCol ⟨i, by omega⟩ / M ⟨i, by omega⟩) +
        NNext * heaviside (g.vHalf ⟨i, by omega⟩ - g.vPoint r.castSucc) := by
  have hk0 : (⟨i + 1, by omega⟩ : Fin (nv + 1)).val ≠ 0 := by simp
  have hknv : (⟨i + 1, by omega⟩ : Fin (nv + 1)).val ≠ nv := by
    simp only
    omega
  rw [vFlux_def, dite_eq_right (fun h ↦ absurd h hk0),
    dite_eq_right (fun h ↦ absurd h hknv)]
  simp only [Nat.add_sub_cancel]

/-- Telescoping cancellation of `vFlux` differences over active interior $v$-cells
$i \in \{0, \dots, n_v - 1\}$. -/
theorem sum_vFlux_diff_eq_zero (M : Fin nv → ℝ) (g : Grid nv nw) (a : ℝ) (r : Fin nv)
    (NNext : ℝ) (pNextCol : Fin nv → ℝ) :
    ∑ i : Fin nv,
      (vFlux M g a r NNext pNextCol i.succ - vFlux M g a r NNext pNextCol i.castSucc) = 0 := by
  rcases Nat.eq_zero_or_pos nv with rfl | hnv
  · simp
  · rw [Finset.sum_sub_distrib]
    have hcast := Fin.sum_univ_castSucc (vFlux M g a r NNext pNextCol)
    have hsucc := Fin.sum_univ_succ (vFlux M g a r NNext pNextCol)
    rw [vFlux_last, add_zero] at hcast
    rw [vFlux_zero, zero_add] at hsucc
    linarith

end ScharfetterGummel

/-! ### 5. Finite-Volume Scheme, Splitting Equivalence, and $v$-SI / $v$-FI Variants -/

section Schemes

variable {nv nw : ℕ}

/-- Single time step of the unified finite-volume scheme with $v$-weights `M j`. Requires the
Dirichlet boundary condition $p_{n_v, j} = p_{n_v, j}^{\mathrm{next}} = 0$ and the finite-volume
balance on all active cells $i \in \{0, \dots, n_v - 1\}$, $j \in \{0, \dots, n_w\}$. -/
def IsSchemeStep [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (M : Fin (nw + 1) → Fin nv → ℝ) (p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ) : Prop :=
  (∀ j : Fin (nw + 1), p (Fin.last nv) j = 0 ∧ pNext (Fin.last nv) j = 0) ∧
    ∀ (i : Fin nv) (j : Fin (nw + 1)),
      (pNext i.castSucc j - p i.castSucc j) / g.dt +
          (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) / g.dw =
        (1 / c.eps) *
          ((vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j) i.succ -
            vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j)
              i.castSucc) / g.dv)

/-- Definitional characterization of `IsSchemeStep`. -/
theorem isSchemeStep_iff [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (M : Fin (nw + 1) → Fin nv → ℝ) (p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsSchemeStep g c r M p pNext ↔
      (∀ j : Fin (nw + 1), p (Fin.last nv) j = 0 ∧ pNext (Fin.last nv) j = 0) ∧
        ∀ (i : Fin nv) (j : Fin (nw + 1)),
          (pNext i.castSucc j - p i.castSucc j) / g.dt +
              (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) /
                g.dw =
            (1 / c.eps) *
              ((vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j)
                  i.succ -
                vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j)
                  i.castSucc) / g.dv) :=
  Iff.rfl

/-- Explicit $w$-wise advection half-step yielding intermediate density $p_{i,j}^*$. -/
def IsWSplitStep [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ) : Prop :=
  (∀ j : Fin (nw + 1), pStar (Fin.last nv) j = 0) ∧
    ∀ (i : Fin nv) (j : Fin (nw + 1)),
      (pStar i.castSucc j - p i.castSucc j) / g.dt +
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) / g.dw = 0

/-- Definitional characterization of `IsWSplitStep`. -/
theorem isWSplitStep_iff [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p pStar : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsWSplitStep g c p pStar ↔
      (∀ j : Fin (nw + 1), pStar (Fin.last nv) j = 0) ∧
        ∀ (i : Fin nv) (j : Fin (nw + 1)),
          (pStar i.castSucc j - p i.castSucc j) / g.dt +
            (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) /
              g.dw = 0 :=
  Iff.rfl

/-- Explicit closed-form formula for the $w$-wise intermediate density $p_{i,j}^*$. -/
def wSplitUpdate [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin (nv + 1)) (j : Fin (nw + 1)) : ℝ :=
  if hi : i.val < nv then
    let iActive : Fin nv := ⟨i.val, hi⟩
    p i j - (g.dt / g.dw) *
      (schemeGodunovWFlux g c p iActive j.succ - schemeGodunovWFlux g c p iActive j.castSucc)
  else 0

/-- Definitional unfolding of `wSplitUpdate`. -/
theorem wSplitUpdate_def [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin (nv + 1)) (j : Fin (nw + 1)) :
    wSplitUpdate g c p i j =
      if hi : i.val < nv then
        let iActive : Fin nv := ⟨i.val, hi⟩
        p i j - (g.dt / g.dw) *
          (schemeGodunovWFlux g c p iActive j.succ - schemeGodunovWFlux g c p iActive j.castSucc)
      else 0 := rfl

/-- Boundary vanishing of `wSplitUpdate` at $i = n_v$. -/
@[simp, grind =]
theorem wSplitUpdate_last [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (j : Fin (nw + 1)) :
    wSplitUpdate g c p (Fin.last nv) j = 0 := by
  simp [wSplitUpdate_def]

/-- Active interior evaluation of `wSplitUpdate`. -/
@[simp, grind =]
theorem wSplitUpdate_castSucc [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs)
    (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) (i : Fin nv) (j : Fin (nw + 1)) :
    wSplitUpdate g c p i.castSucc j =
      p i.castSucc j - (g.dt / g.dw) *
        (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) := by
  rw [wSplitUpdate_def, dite_eq_left (Fin.val_castSucc i ▸ i.isLt)]
  rfl

/-- `wSplitUpdate` solves `IsWSplitStep` whenever $\Delta t \ne 0$. -/
theorem isWSplitStep_wSplitUpdate [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    (c : NnlifCoeffs) (p : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsWSplitStep g c p (wSplitUpdate g c p) := by
  refine ⟨fun j ↦ wSplitUpdate_last g c p j, fun i j ↦ ?_⟩
  rw [wSplitUpdate_castSucc]
  field_simp [hdt]
  ring

/-- Implicit $v$-wise Fokker--Planck half-step from $p^*$ to $p^{\mathrm{next}}$. -/
def IsVSplitStep [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (M : Fin (nw + 1) → Fin nv → ℝ) (pStar pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ) : Prop :=
  (∀ j : Fin (nw + 1), pNext (Fin.last nv) j = 0) ∧
    ∀ (i : Fin nv) (j : Fin (nw + 1)),
      (pNext i.castSucc j - pStar i.castSucc j) / g.dt =
        (1 / c.eps) *
          ((vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j) i.succ -
            vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j)
              i.castSucc) / g.dv)

/-- Definitional characterization of `IsVSplitStep`. -/
theorem isVSplitStep_iff [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (M : Fin (nw + 1) → Fin nv → ℝ) (pStar pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsVSplitStep g c r M pStar pNext ↔
      (∀ j : Fin (nw + 1), pNext (Fin.last nv) j = 0) ∧
        ∀ (i : Fin nv) (j : Fin (nw + 1)),
          (pNext i.castSucc j - pStar i.castSucc j) / g.dt =
            (1 / c.eps) *
              ((vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j)
                  i.succ -
                vFlux (M j) g c.a r (firingRate g c pNext j) (fun i' ↦ pNext i'.castSucc j)
                  i.castSucc) / g.dv) :=
  Iff.rfl

/-- Equivalence between the unified finite-volume difference scheme `IsSchemeStep` and the
operator-splitting decomposition `IsWSplitStep ∧ IsVSplitStep`. -/
theorem isSchemeStep_iff_exists_split [NeZero nv] {g : Grid nv nw} (hdt : g.dt ≠ 0)
    (c : NnlifCoeffs) (r : Fin nv) (M : Fin (nw + 1) → Fin nv → ℝ)
    {p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ}
    (hbc : ∀ j : Fin (nw + 1), p (Fin.last nv) j = 0) :
    IsSchemeStep g c r M p pNext ↔
      ∃ pStar, IsWSplitStep g c p pStar ∧ IsVSplitStep g c r M pStar pNext := by
  constructor
  · intro hscheme
    refine ⟨wSplitUpdate g c p, isWSplitStep_wSplitUpdate hdt c p,
      fun j ↦ (hscheme.1 j).2, fun i j ↦ ?_⟩
    have h2 := hscheme.2 i j
    rw [wSplitUpdate_castSucc]
    have hsub :
        (pNext i.castSucc j -
          (p i.castSucc j - (g.dt / g.dw) *
            (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc))) / g.dt =
          (pNext i.castSucc j - p i.castSucc j) / g.dt +
            (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) / g.dw := by
      field_simp [hdt]
      ring
    rw [hsub]
    exact h2
  · rintro ⟨pStar, hw, hv⟩
    refine ⟨fun j ↦ ⟨hbc j, hv.1 j⟩, fun i j ↦ ?_⟩
    have hsum :
        (pNext i.castSucc j - p i.castSucc j) / g.dt +
            (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) / g.dw =
          (pNext i.castSucc j - pStar i.castSucc j) / g.dt +
            ((pStar i.castSucc j - p i.castSucc j) / g.dt +
              (schemeGodunovWFlux g c p i j.succ - schemeGodunovWFlux g c p i j.castSucc) /
                g.dw) := by
      ring
    rw [hsum, hw.2 i j, add_zero]
    exact hv.2 i j

/-- Single step of the $v$-wise semi-implicit ($v$-SI) scheme using $\overline{N}^\alpha =
\overline{N}^m$ (`sgNodeWeights`). -/
def IsVSIStep [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ) : Prop :=
  IsSchemeStep g c r (sgNodeWeights g c (totalFiringRate g c p)) p pNext

/-- Definitional characterization of `IsVSIStep`. -/
theorem isVSIStep_iff [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsVSIStep g c r p pNext ↔
      IsSchemeStep g c r (sgNodeWeights g c (totalFiringRate g c p)) p pNext :=
  Iff.rfl

/-- Single step of the $v$-wise fully-implicit ($v$-FI) scheme using $\overline{N}^\alpha =
\overline{N}^{m+1}$ (`sgNodeWeights`). -/
def IsVFIStep [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ) : Prop :=
  IsSchemeStep g c r (sgNodeWeights g c (totalFiringRate g c pNext)) p pNext

/-- Definitional characterization of `IsVFIStep`. -/
theorem isVFIStep_iff [NeZero nv] (g : Grid nv nw) (c : NnlifCoeffs) (r : Fin nv)
    (p pNext : Fin (nv + 1) → Fin (nw + 1) → ℝ) :
    IsVFIStep g c r p pNext ↔
      IsSchemeStep g c r (sgNodeWeights g c (totalFiringRate g c pNext)) p pNext :=
  Iff.rfl

end Schemes

end Papers.arxiv_2109_04667
