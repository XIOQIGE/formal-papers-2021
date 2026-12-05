module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kudryavtsev, "On the nonlocal
   Darboux transformation for the stationary axially symmetric Schr\"odinger and Helmholtz
   equations", arXiv:2101.10654 (arXiv:2101.10654v1), https://arxiv.org/abs/2101.10654, DOI:
   https://doi.org/10.1134/S0021364021060084. Original paper copyright (c) 2021 Andrey
   Kudryavtsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2101_10654.Foundations

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# General Nonlocal Darboux Transformation (`arXiv:2101.10654v1`, Eqs. (21)–(27))

General ($V \neq 0$) nonlocal Darboux transformation for the stationary axially symmetric
Schrödinger and Helmholtz equations from A. G. Kudryavtsev, *On the nonlocal Darboux
transformation for the stationary axially symmetric Schrödinger and Helmholtz equations*
(`arXiv:2101.10654v1`, Section 2, Eqs. (21)–(27)):

* Auxiliary coefficients `darbouxG`, `darbouxH`, `darbouxT`, `darbouxR1`, `darbouxR2` and the
  first-order matrix Darboux operator `nonlocalDarbouxOp` (Eq. (21)), together with its embedding
  into `firstOrderDarbouxOp` and the algebraic first-order cancellation identities
  `darbouxR1_darbouxR2_algebraic`.
* The coupled third-order nonlinear determining PDE system `darbouxDetEq1`, `darbouxDetEq2`, and
  `IsDarbouxDetSolOn` (Eqs. (22)–(23)), together with the structural factorizations
  `darbouxDetEq1_eq` and `darbouxDetEq2_eq` in terms of first partials of `darbouxR1` and
  `darbouxR2`.
* Exact intertwining commutator identity `nonlocalOp_nonlocalDarbouxOp_sub`, equivalence between
  the determining system Eqs. (22)–(23) and the operator intertwining relation Eq. (7)
  (`intertwining_of_isDarbouxDetSolOn`, `isDarbouxDetSolOn_of_intertwining`,
  `darbouxDetEq_iff_intertwining`), and the general nonlocal Darboux solution theorems
  `isNonlocalSolOn_nonlocalDarbouxOp` and `isSchrodingerSolOn_nonlocalDarbouxOp`.
* Wave-level formulas `nonlocalDarbouxWave` and `waveNonlocalSystem` (Eqs. (24)–(27)), equivalence
  with Eqs. (5)–(6) under $Y = P e^h$ (`waveNonlocalSystem_eq_nonlocalOp`,
  `isNonlocalSolOn_iff_waveNonlocalSystem`, `exists_waveNonlocal_of_isSchrodingerSolOn`,
  `nonlocalDarbouxWave_eq`), the wave-level Schrödinger Darboux theorem
  `isSchrodingerSolOn_nonlocalDarbouxWave`, and an explicit intended-domain witness on
  `meridionalHalfPlane`.

## Main declarations

* `Papers.arxiv_2101_10654.darbouxG`, `Papers.arxiv_2101_10654.darbouxH`,
  `Papers.arxiv_2101_10654.darbouxT`, `Papers.arxiv_2101_10654.darbouxR1`,
  `Papers.arxiv_2101_10654.darbouxR2`,
  `Papers.arxiv_2101_10654.darbouxR1_darbouxR2_algebraic`.
* `Papers.arxiv_2101_10654.nonlocalDarbouxOp`,
  `Papers.arxiv_2101_10654.nonlocalDarbouxOp_eq_firstOrderDarbouxOp`,
  `Papers.arxiv_2101_10654.nonlocalDarbouxOp_eq_zero_of_eqOn_zero`.
* `Papers.arxiv_2101_10654.darbouxDetEq1`, `Papers.arxiv_2101_10654.darbouxDetEq2`,
  `Papers.arxiv_2101_10654.IsDarbouxDetSolOn`,
  `Papers.arxiv_2101_10654.darbouxDetEq1_eq`, `Papers.arxiv_2101_10654.darbouxDetEq2_eq`.
* `Papers.arxiv_2101_10654.nonlocalOp_nonlocalDarbouxOp_sub`,
  `Papers.arxiv_2101_10654.intertwining_of_isDarbouxDetSolOn`,
  `Papers.arxiv_2101_10654.isDarbouxDetSolOn_of_intertwining`,
  `Papers.arxiv_2101_10654.darbouxDetEq_iff_intertwining`,
  `Papers.arxiv_2101_10654.isNonlocalSolOn_nonlocalDarbouxOp`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_nonlocalDarbouxOp`.
* `Papers.arxiv_2101_10654.nonlocalDarbouxWave`,
  `Papers.arxiv_2101_10654.waveNonlocalSystem`,
  `Papers.arxiv_2101_10654.waveNonlocalSystem_eq_nonlocalOp`,
  `Papers.arxiv_2101_10654.isNonlocalSolOn_iff_waveNonlocalSystem`,
  `Papers.arxiv_2101_10654.exists_waveNonlocal_of_isSchrodingerSolOn`,
  `Papers.arxiv_2101_10654.nonlocalDarbouxWave_eq`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_nonlocalDarbouxWave`,
  `Papers.arxiv_2101_10654.isDarbouxDetSolOn_radialExp_witness`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_radialExp_witness`.

## Source correspondence

* `main.tex` (`arXiv:2101.10654v1`):
  * `` and auxiliary formulas (lines 393–408): `darbouxG`, `darbouxH`, `darbouxT`,
    `darbouxR1`, `darbouxR2`, `darbouxR1_darbouxR2_algebraic`, `nonlocalDarbouxOp`,
    `nonlocalDarbouxOp_eq_firstOrderDarbouxOp`.
  * ``–`` and `` reduction (lines 390–436): `darbouxDetEq1`,
    `darbouxDetEq2`, `IsDarbouxDetSolOn`, `darbouxDetEq1_eq`, `darbouxDetEq2_eq`,
    `nonlocalOp_nonlocalDarbouxOp_sub`, `intertwining_of_isDarbouxDetSolOn`,
    `isDarbouxDetSolOn_of_intertwining`, `darbouxDetEq_iff_intertwining`,
    `isNonlocalSolOn_nonlocalDarbouxOp`, `isSchrodingerSolOn_nonlocalDarbouxOp`.
  * ``–`` (lines 437–460): `nonlocalDarbouxWave`, `waveNonlocalSystem`,
    `waveNonlocalSystem_eq_nonlocalOp`, `isNonlocalSolOn_iff_waveNonlocalSystem`,
    `exists_waveNonlocal_of_isSchrodingerSolOn`, `nonlocalDarbouxWave_eq`,
    `isSchrodingerSolOn_nonlocalDarbouxWave`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_10654

open Filter IncompressibleNavierStokes Set TauCeti.PDE Topology
open scoped ContDiff Papers.arxiv_2101_10654

private lemma diff_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h0 : g p ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ f q / g q) p := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)

/-! ### 1. Auxiliary coefficients `G, H, T, R₁, R₂` and operator `\hat{L}_D` (Eq. (21)) -/

/-- Auxiliary gradient inner product $G = s_r V_r + s_z V_z$ from Eq. (21). -/
def darbouxG (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho s p * partialRho V p + partialZ s p * partialZ V p

theorem darbouxG_def (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxG V s p = partialRho s p * partialRho V p + partialZ s p * partialZ V p := rfl

/-- Auxiliary second-derivative difference $H = V_{zz} - s_{rr}$ from Eq. (21). -/
def darbouxH (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialZ (partialZ V) p - partialRho (partialRho s) p

theorem darbouxH_def (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxH V s p = partialZ (partialZ V) p - partialRho (partialRho s) p := rfl

/-- Auxiliary mixed-derivative sum $T = V_{rz} + s_{rz}$ from Eq. (21), with $X_{rz}$ represented
by `partialRho (partialZ X)`. -/
def darbouxT (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho (partialZ V) p + partialRho (partialZ s) p

theorem darbouxT_def (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxT V s p = partialRho (partialZ V) p + partialRho (partialZ s) p := rfl

/-- Symmetry of mixed partials in `darbouxT` for $C^2$ fields `V` and `s`. -/
theorem darbouxT_eq_partialZ_partialRho {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 2 V p) (hs : ContDiffAt ℝ 2 s p) :
    darbouxT V s p = partialZ (partialRho V) p + partialZ (partialRho s) p := by
  rw [darbouxT_def, partialRho_partialZ_comm hV, partialRho_partialZ_comm hs]

/-- First auxiliary rational coefficient
$R_1 = \frac{1}{2}(V_z - 2 s_z + (V_z H + V_r T) / G)$ from Eq. (21). -/
def darbouxR1 (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (partialZ V p - 2 * partialZ s p +
    (partialZ V p * darbouxH V s p + partialRho V p * darbouxT V s p) / darbouxG V s p)

theorem darbouxR1_def (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxR1 V s p =
      (1 / 2 : ℝ) * (partialZ V p - 2 * partialZ s p +
        (partialZ V p * darbouxH V s p + partialRho V p * darbouxT V s p) / darbouxG V s p) := rfl

/-- Second auxiliary rational coefficient
$R_2 = \frac{1}{2}(s_r + (s_r H - s_z T) / G)$ from Eq. (21). -/
def darbouxR2 (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (partialRho s p +
    (partialRho s p * darbouxH V s p - partialZ s p * darbouxT V s p) / darbouxG V s p)

theorem darbouxR2_def (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxR2 V s p =
      (1 / 2 : ℝ) * (partialRho s p +
        (partialRho s p * darbouxH V s p - partialZ s p * darbouxT V s p) / darbouxG V s p) := rfl

/-- **Algebraic cancellation identity for `(R₁, R₂)`**: whenever `darbouxG V s p ≠ 0`, `darbouxR1`
and `darbouxR2` satisfy the exact linear system that eliminates all first-order derivative terms
in the intertwining commutator Eq. (7). -/
theorem darbouxR1_darbouxR2_algebraic {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hG : darbouxG V s p ≠ 0) :
    2 * partialRho s p * darbouxR1 V s p - 2 * partialZ V p * darbouxR2 V s p +
        2 * partialRho s p * partialZ s p - darbouxT V s p = 0 ∧
      2 * partialZ s p * darbouxR1 V s p + 2 * partialRho V p * darbouxR2 V s p +
        2 * partialZ s p ^ 2 - darbouxH V s p - darbouxG V s p = 0 := by
  rw [darbouxR1_def, darbouxR2_def]
  constructor
  · field_simp [hG]; rw [darbouxG_def]; ring
  · field_simp [hG]; rw [darbouxG_def]; ring

/-- Nonlocal matrix Darboux operator $\hat{L}_D$ for general $V \neq 0$ (Eq. (21)):
$\hat{L}_D (f_1, f_2)^T = e^{-s} \begin{pmatrix} R_1 + \partial_z & R_2 \\ s_r - R_2 &
s_z + R_1 + \partial_z \end{pmatrix} \begin{pmatrix} f_1 \\ f_2 \end{pmatrix}$. -/
def nonlocalDarbouxOp (V s : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (fun p ↦ Real.exp (-s p) *
      (darbouxR1 V s p * f.1 p + partialZ f.1 p + darbouxR2 V s p * f.2 p),
   fun p ↦ Real.exp (-s p) *
      ((partialRho s p - darbouxR2 V s p) * f.1 p +
        (partialZ s p + darbouxR1 V s p) * f.2 p + partialZ f.2 p))

theorem nonlocalDarbouxOp_def (V s : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    nonlocalDarbouxOp V s f =
      (fun p ↦ Real.exp (-s p) *
          (darbouxR1 V s p * f.1 p + partialZ f.1 p + darbouxR2 V s p * f.2 p),
       fun p ↦ Real.exp (-s p) *
          ((partialRho s p - darbouxR2 V s p) * f.1 p +
            (partialZ s p + darbouxR1 V s p) * f.2 p + partialZ f.2 p)) := rfl

@[simp, grind =] theorem nonlocalDarbouxOp_fst (V s : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) :
    (nonlocalDarbouxOp V s f).1 p =
      Real.exp (-s p) * (darbouxR1 V s p * f.1 p + partialZ f.1 p + darbouxR2 V s p * f.2 p) := rfl

@[simp, grind =] theorem nonlocalDarbouxOp_snd (V s : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) :
    (nonlocalDarbouxOp V s f).2 p =
      Real.exp (-s p) * ((partialRho s p - darbouxR2 V s p) * f.1 p +
        (partialZ s p + darbouxR1 V s p) * f.2 p + partialZ f.2 p) := rfl

/-- Representation of `nonlocalDarbouxOp` as a specialization of `firstOrderDarbouxOp`. -/
theorem nonlocalDarbouxOp_eq_firstOrderDarbouxOp (V s : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    nonlocalDarbouxOp V s f =
      firstOrderDarbouxOp
        (fun p ↦ Real.exp (-s p) * darbouxR1 V s p)
        (fun p ↦ Real.exp (-s p) * darbouxR2 V s p)
        (fun p ↦ Real.exp (-s p) * (partialRho s p - darbouxR2 V s p))
        (fun p ↦ Real.exp (-s p) * (partialZ s p + darbouxR1 V s p))
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun p ↦ -Real.exp (-s p)) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun p ↦ -Real.exp (-s p)) f := by
  refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
  · rw [nonlocalDarbouxOp_fst, firstOrderDarbouxOp_fst]; ring
  · rw [nonlocalDarbouxOp_snd, firstOrderDarbouxOp_snd]; ring

/-- `nonlocalDarbouxOp V s` maps pairs vanishing on an open set `Ω` to zero on `Ω`. -/
theorem nonlocalDarbouxOp_eq_zero_of_eqOn_zero (V s : ℝ × ℝ → ℝ)
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hf1 : ∀ p ∈ Ω, f.1 p = 0) (hf2 : ∀ p ∈ Ω, f.2 p = 0) :
    ∀ p ∈ Ω, (nonlocalDarbouxOp V s f).1 p = 0 ∧ (nonlocalDarbouxOp V s f).2 p = 0 := by
  rw [nonlocalDarbouxOp_eq_firstOrderDarbouxOp]
  exact firstOrderDarbouxOp_eq_zero_of_eqOn_zero _ _ _ _ _ _ _ _ _ _ _ _ hΩ hf1 hf2

/-! ### 2. Determining nonlinear PDEs (Eqs. (22)–(23)) and structural factorizations -/

/-- Left-hand side of the first determining nonlinear PDE for `s` (Eq. (22)):
`G(G + H) s_{rz} - G T s_{zz} + (-G_z H + (H_z - V_r T) G) s_r`
`+ (G_z T - (V_z T + T_z) G) s_z - (V_z H + V_r T) G_r + V_{rz} G^2`
`+ (V_{rz} H + V_z H_r + V_{rr} T + V_r T_r) G`. -/
def darbouxDetEq1 (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  darbouxG V s p * (darbouxG V s p + darbouxH V s p) * partialRho (partialZ s) p -
    darbouxG V s p * darbouxT V s p * partialZ (partialZ s) p +
    (-partialZ (darbouxG V s) p * darbouxH V s p +
      (partialZ (darbouxH V s) p - partialRho V p * darbouxT V s p) * darbouxG V s p) *
      partialRho s p +
    (partialZ (darbouxG V s) p * darbouxT V s p -
      (partialZ V p * darbouxT V s p + partialZ (darbouxT V s) p) * darbouxG V s p) *
      partialZ s p -
    (partialZ V p * darbouxH V s p + partialRho V p * darbouxT V s p) *
      partialRho (darbouxG V s) p +
    partialRho (partialZ V) p * darbouxG V s p ^ 2 +
    (partialRho (partialZ V) p * darbouxH V s p +
      partialZ V p * partialRho (darbouxH V s) p +
      partialRho (partialRho V) p * darbouxT V s p +
      partialRho V p * partialRho (darbouxT V s) p) * darbouxG V s p

theorem darbouxDetEq1_def (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxDetEq1 V s p =
      darbouxG V s p * (darbouxG V s p + darbouxH V s p) * partialRho (partialZ s) p -
        darbouxG V s p * darbouxT V s p * partialZ (partialZ s) p +
        (-partialZ (darbouxG V s) p * darbouxH V s p +
          (partialZ (darbouxH V s) p - partialRho V p * darbouxT V s p) * darbouxG V s p) *
          partialRho s p +
        (partialZ (darbouxG V s) p * darbouxT V s p -
          (partialZ V p * darbouxT V s p + partialZ (darbouxT V s) p) * darbouxG V s p) *
          partialZ s p -
        (partialZ V p * darbouxH V s p + partialRho V p * darbouxT V s p) *
          partialRho (darbouxG V s) p + partialRho (partialZ V) p * darbouxG V s p ^ 2 +
        (partialRho (partialZ V) p * darbouxH V s p + partialZ V p * partialRho (darbouxH V s) p +
          partialRho (partialRho V) p * darbouxT V s p +
          partialRho V p * partialRho (darbouxT V s) p) * darbouxG V s p := rfl

/-- Left-hand side of the second determining nonlinear PDE for `s` (Eq. (23)):
`G(G + H) s_{rr} - G T s_{rz} + (-G_r H + V_r G^2 + (H_r + V_r H) G) s_r`
`+ (G_r T + G^2 V_z + (V_z H - T_r) G) s_z + (V_z H + V_r T) G_z - V_{zz} G^2`
`- (V_{zz} H + V_z H_z + V_{rz} T + V_r T_z) G`. -/
def darbouxDetEq2 (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  darbouxG V s p * (darbouxG V s p + darbouxH V s p) * partialRho (partialRho s) p -
    darbouxG V s p * darbouxT V s p * partialRho (partialZ s) p +
    (-partialRho (darbouxG V s) p * darbouxH V s p + partialRho V p * darbouxG V s p ^ 2 +
      (partialRho (darbouxH V s) p + partialRho V p * darbouxH V s p) * darbouxG V s p) *
      partialRho s p +
    (partialRho (darbouxG V s) p * darbouxT V s p + darbouxG V s p ^ 2 * partialZ V p +
      (partialZ V p * darbouxH V s p - partialRho (darbouxT V s) p) * darbouxG V s p) *
      partialZ s p +
    (partialZ V p * darbouxH V s p + partialRho V p * darbouxT V s p) *
      partialZ (darbouxG V s) p - partialZ (partialZ V) p * darbouxG V s p ^ 2 -
    (partialZ (partialZ V) p * darbouxH V s p + partialZ V p * partialZ (darbouxH V s) p +
      partialRho (partialZ V) p * darbouxT V s p +
      partialRho V p * partialZ (darbouxT V s) p) * darbouxG V s p

theorem darbouxDetEq2_def (V s : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxDetEq2 V s p =
      darbouxG V s p * (darbouxG V s p + darbouxH V s p) * partialRho (partialRho s) p -
        darbouxG V s p * darbouxT V s p * partialRho (partialZ s) p +
        (-partialRho (darbouxG V s) p * darbouxH V s p + partialRho V p * darbouxG V s p ^ 2 +
          (partialRho (darbouxH V s) p + partialRho V p * darbouxH V s p) * darbouxG V s p) *
          partialRho s p +
        (partialRho (darbouxG V s) p * darbouxT V s p + darbouxG V s p ^ 2 * partialZ V p +
          (partialZ V p * darbouxH V s p - partialRho (darbouxT V s) p) * darbouxG V s p) *
          partialZ s p +
        (partialZ V p * darbouxH V s p + partialRho V p * darbouxT V s p) *
          partialZ (darbouxG V s) p - partialZ (partialZ V) p * darbouxG V s p ^ 2 -
        (partialZ (partialZ V) p * darbouxH V s p + partialZ V p * partialZ (darbouxH V s) p +
          partialRho (partialZ V) p * darbouxT V s p +
          partialRho V p * partialZ (darbouxT V s) p) * darbouxG V s p := rfl

/-- Solution predicate for the coupled determining PDE system (Eqs. (22)–(23)) on `Ω` with
`V = darbouxAuxV h s`. -/
def IsDarbouxDetSolOn (h s : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, darbouxDetEq1 (darbouxAuxV h s) s p = 0 ∧ darbouxDetEq2 (darbouxAuxV h s) s p = 0

theorem isDarbouxDetSolOn_def (h s : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsDarbouxDetSolOn h s Ω ↔
      ∀ p ∈ Ω, darbouxDetEq1 (darbouxAuxV h s) s p = 0 ∧
        darbouxDetEq2 (darbouxAuxV h s) s p = 0 := Iff.rfl

@[simp, grind =] theorem isDarbouxDetSolOn_iff (h s : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsDarbouxDetSolOn h s Ω ↔
      ∀ p ∈ Ω, darbouxDetEq1 (darbouxAuxV h s) s p = 0 ∧
        darbouxDetEq2 (darbouxAuxV h s) s p = 0 := Iff.rfl

/-- Monotonicity of `IsDarbouxDetSolOn` under subset inclusion. -/
theorem IsDarbouxDetSolOn.mono {h s : ℝ × ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (hsol : IsDarbouxDetSolOn h s Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsDarbouxDetSolOn h s Ω₁ :=
  fun p hp ↦ hsol p (hsub hp)

private lemma contDiffAt_darbouxG {m n : ℕ∞ω} {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ n V p) (hs : ContDiffAt ℝ n s p) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (darbouxG V s) p :=
  ((contDiffAt_partialRho hs hmn).mul (contDiffAt_partialRho hV hmn)).add
    ((contDiffAt_partialZ hs hmn).mul (contDiffAt_partialZ hV hmn))

private lemma contDiffAt_darbouxH {m n : ℕ∞ω} {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ n V p) (hs : ContDiffAt ℝ n s p) (hmn : m + 2 ≤ n) :
    ContDiffAt ℝ m (darbouxH V s) p := by
  have hm1 : (m + 1) + 1 ≤ n := by rw [add_assoc]; exact hmn
  exact (contDiffAt_partialZ (contDiffAt_partialZ hV hm1) le_rfl).sub
    (contDiffAt_partialRho (contDiffAt_partialRho hs hm1) le_rfl)

private lemma contDiffAt_darbouxT {m n : ℕ∞ω} {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ n V p) (hs : ContDiffAt ℝ n s p) (hmn : m + 2 ≤ n) :
    ContDiffAt ℝ m (darbouxT V s) p := by
  have hm1 : (m + 1) + 1 ≤ n := by rw [add_assoc]; exact hmn
  exact (contDiffAt_partialRho (contDiffAt_partialZ hV hm1) le_rfl).add
    (contDiffAt_partialRho (contDiffAt_partialZ hs hm1) le_rfl)

private lemma contDiffAt_darbouxR1 {m n : ℕ∞ω} {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ n V p) (hs : ContDiffAt ℝ n s p) (hmn : m + 2 ≤ n)
    (hG : darbouxG V s p ≠ 0) :
    ContDiffAt ℝ m (darbouxR1 V s) p := by
  have h1 : m + 1 ≤ n := (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) m).trans hmn
  have hVz := contDiffAt_partialZ hV h1
  have hVr := contDiffAt_partialRho hV h1
  have hsz := contDiffAt_partialZ hs h1
  have hG' := contDiffAt_darbouxG hV hs h1
  have hH' := contDiffAt_darbouxH hV hs hmn
  have hT' := contDiffAt_darbouxT hV hs hmn
  exact contDiffAt_const.mul ((hVz.sub (contDiffAt_const.mul hsz)).add
    (((hVz.mul hH').add (hVr.mul hT')).div hG' hG))

private lemma contDiffAt_darbouxR2 {m n : ℕ∞ω} {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ n V p) (hs : ContDiffAt ℝ n s p) (hmn : m + 2 ≤ n)
    (hG : darbouxG V s p ≠ 0) :
    ContDiffAt ℝ m (darbouxR2 V s) p := by
  have h1 : m + 1 ≤ n := (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 2) m).trans hmn
  have hsr := contDiffAt_partialRho hs h1
  have hsz := contDiffAt_partialZ hs h1
  have hG' := contDiffAt_darbouxG hV hs h1
  have hH' := contDiffAt_darbouxH hV hs hmn
  have hT' := contDiffAt_darbouxT hV hs hmn
  exact contDiffAt_const.mul (hsr.add (((hsr.mul hH').sub (hsz.mul hT')).div hG' hG))

private lemma partialRho_darbouxR1_eq {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 3 V p) (hs : ContDiffAt ℝ 3 s p) (hG : darbouxG V s p ≠ 0) :
    partialRho (darbouxR1 V s) p =
      (1 / 2 : ℝ) * (partialRho (partialZ V) p - 2 * partialRho (partialZ s) p +
        ((partialRho (partialZ V) p * darbouxH V s p +
          partialZ V p * partialRho (darbouxH V s) p +
          partialRho (partialRho V) p * darbouxT V s p +
          partialRho V p * partialRho (darbouxT V s) p) * darbouxG V s p -
          (partialZ V p * darbouxH V s p + partialRho V p * darbouxT V s p) *
            partialRho (darbouxG V s) p) / darbouxG V s p ^ 2) := by
  have hV2 : ContDiffAt ℝ 2 V p := hV.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s p := hs.of_le (by norm_num)
  have hVz := differentiableAt_partialZ hV2
  have hVr := differentiableAt_partialRho hV2
  have hsz := differentiableAt_partialZ hs2
  have hGd := (contDiffAt_darbouxG hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hHd := (contDiffAt_darbouxH hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hTd := (contDiffAt_darbouxT hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hnum := (hVz.fun_mul hHd).fun_add (hVr.fun_mul hTd)
  rw [show darbouxR1 V s = fun q ↦ (1 / 2 : ℝ) * ((partialZ V q - 2 * partialZ s q) +
      (partialZ V q * darbouxH V s q + partialRho V q * darbouxT V s q) / darbouxG V s q) from rfl,
    partialRho_const_mul,
    partialRho_fun_add (hVz.fun_sub ((differentiableAt_const 2).fun_mul hsz))
      (diff_div hnum hGd hG),
    partialRho_sub hVz ((differentiableAt_const 2).fun_mul hsz), partialRho_const_mul,
    partialRho_div hnum hGd hG,
    partialRho_fun_add (hVz.fun_mul hHd) (hVr.fun_mul hTd),
    partialRho_mul hVz hHd, partialRho_mul hVr hTd]
  ring

private lemma partialZ_darbouxR1_eq {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 3 V p) (hs : ContDiffAt ℝ 3 s p) (hG : darbouxG V s p ≠ 0) :
    partialZ (darbouxR1 V s) p =
      (1 / 2 : ℝ) * (partialZ (partialZ V) p - 2 * partialZ (partialZ s) p +
        ((partialZ (partialZ V) p * darbouxH V s p +
          partialZ V p * partialZ (darbouxH V s) p +
          partialRho (partialZ V) p * darbouxT V s p +
          partialRho V p * partialZ (darbouxT V s) p) * darbouxG V s p -
          (partialZ V p * darbouxH V s p + partialRho V p * darbouxT V s p) *
            partialZ (darbouxG V s) p) / darbouxG V s p ^ 2) := by
  have hV2 : ContDiffAt ℝ 2 V p := hV.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s p := hs.of_le (by norm_num)
  have hVz := differentiableAt_partialZ hV2
  have hVr := differentiableAt_partialRho hV2
  have hsz := differentiableAt_partialZ hs2
  have hGd := (contDiffAt_darbouxG hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hHd := (contDiffAt_darbouxH hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hTd := (contDiffAt_darbouxT hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hnum := (hVz.fun_mul hHd).fun_add (hVr.fun_mul hTd)
  rw [show darbouxR1 V s = fun q ↦ (1 / 2 : ℝ) * ((partialZ V q - 2 * partialZ s q) +
      (partialZ V q * darbouxH V s q + partialRho V q * darbouxT V s q) / darbouxG V s q) from rfl,
    partialZ_const_mul,
    partialZ_fun_add (hVz.fun_sub ((differentiableAt_const 2).fun_mul hsz))
      (diff_div hnum hGd hG),
    partialZ_sub hVz ((differentiableAt_const 2).fun_mul hsz), partialZ_const_mul,
    partialZ_div hnum hGd hG,
    partialZ_fun_add (hVz.fun_mul hHd) (hVr.fun_mul hTd),
    partialZ_mul hVz hHd, partialZ_mul hVr hTd, ← partialRho_partialZ_comm hV2]
  ring

private lemma partialRho_darbouxR2_eq {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 3 V p) (hs : ContDiffAt ℝ 3 s p) (hG : darbouxG V s p ≠ 0) :
    partialRho (darbouxR2 V s) p =
      (1 / 2 : ℝ) * (partialRho (partialRho s) p +
        ((partialRho (partialRho s) p * darbouxH V s p +
          partialRho s p * partialRho (darbouxH V s) p -
          partialRho (partialZ s) p * darbouxT V s p -
          partialZ s p * partialRho (darbouxT V s) p) * darbouxG V s p -
          (partialRho s p * darbouxH V s p - partialZ s p * darbouxT V s p) *
            partialRho (darbouxG V s) p) / darbouxG V s p ^ 2) := by
  have hs2 : ContDiffAt ℝ 2 s p := hs.of_le (by norm_num)
  have hsr := differentiableAt_partialRho hs2
  have hsz := differentiableAt_partialZ hs2
  have hGd := (contDiffAt_darbouxG hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hHd := (contDiffAt_darbouxH hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hTd := (contDiffAt_darbouxT hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hnum := (hsr.fun_mul hHd).fun_sub (hsz.fun_mul hTd)
  rw [show darbouxR2 V s = fun q ↦ (1 / 2 : ℝ) * (partialRho s q +
      (partialRho s q * darbouxH V s q - partialZ s q * darbouxT V s q) / darbouxG V s q) from rfl,
    partialRho_const_mul, partialRho_fun_add hsr (diff_div hnum hGd hG),
    partialRho_div hnum hGd hG, partialRho_sub (hsr.fun_mul hHd) (hsz.fun_mul hTd),
    partialRho_mul hsr hHd, partialRho_mul hsz hTd]
  ring

private lemma partialZ_darbouxR2_eq {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 3 V p) (hs : ContDiffAt ℝ 3 s p) (hG : darbouxG V s p ≠ 0) :
    partialZ (darbouxR2 V s) p =
      (1 / 2 : ℝ) * (partialRho (partialZ s) p +
        ((partialRho (partialZ s) p * darbouxH V s p +
          partialRho s p * partialZ (darbouxH V s) p -
          partialZ (partialZ s) p * darbouxT V s p -
          partialZ s p * partialZ (darbouxT V s) p) * darbouxG V s p -
          (partialRho s p * darbouxH V s p - partialZ s p * darbouxT V s p) *
            partialZ (darbouxG V s) p) / darbouxG V s p ^ 2) := by
  have hs2 : ContDiffAt ℝ 2 s p := hs.of_le (by norm_num)
  have hsr := differentiableAt_partialRho hs2
  have hsz := differentiableAt_partialZ hs2
  have hGd := (contDiffAt_darbouxG hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hHd := (contDiffAt_darbouxH hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hTd := (contDiffAt_darbouxT hV hs (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hnum := (hsr.fun_mul hHd).fun_sub (hsz.fun_mul hTd)
  rw [show darbouxR2 V s = fun q ↦ (1 / 2 : ℝ) * (partialRho s q +
      (partialRho s q * darbouxH V s q - partialZ s q * darbouxT V s q) / darbouxG V s q) from rfl,
    partialZ_const_mul, partialZ_fun_add hsr (diff_div hnum hGd hG),
    partialZ_div hnum hGd hG, partialZ_sub (hsr.fun_mul hHd) (hsz.fun_mul hTd),
    partialZ_mul hsr hHd, partialZ_mul hsz hTd, ← partialRho_partialZ_comm hs2]
  ring

/-- **Structural factorization of Eq. (22)**: for $C^3$ fields `V` and `s` at `p` with
`darbouxG V s p ≠ 0`, `darbouxDetEq1 V s p` equals
`2 G^2 (∂_r R₁ + ∂_z R₂ + (s_{rz} - V_{rz}) / 2)`. -/
theorem darbouxDetEq1_eq {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 3 V p) (hs : ContDiffAt ℝ 3 s p) (hG : darbouxG V s p ≠ 0) :
    darbouxDetEq1 V s p =
      2 * darbouxG V s p ^ 2 *
        (partialRho (darbouxR1 V s) p + partialZ (darbouxR2 V s) p +
          (1 / 2 : ℝ) * (partialRho (partialZ s) p - partialRho (partialZ V) p)) := by
  rw [partialRho_darbouxR1_eq hV hs hG, partialZ_darbouxR2_eq hV hs hG, darbouxDetEq1_def]
  field_simp [hG]
  have hT_eq : partialRho (partialZ V) p + partialRho (partialZ s) p = darbouxT V s p := rfl
  have hG_eq : partialRho s p * partialRho V p + partialZ s p * partialZ V p = darbouxG V s p := rfl
  linear_combination darbouxG V s p * (darbouxG V s p * hT_eq - darbouxT V s p * hG_eq)

/-- **Structural factorization of Eq. (23)**: for $C^3$ fields `V` and `s` at `p` with
`darbouxG V s p ≠ 0`, `darbouxDetEq2 V s p` equals
`2 G^2 (∂_r R₂ - ∂_z R₁ + (H + G) / 2 - s_{zz})`. -/
theorem darbouxDetEq2_eq {V s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : ContDiffAt ℝ 3 V p) (hs : ContDiffAt ℝ 3 s p) (hG : darbouxG V s p ≠ 0) :
    darbouxDetEq2 V s p =
      2 * darbouxG V s p ^ 2 *
        (partialRho (darbouxR2 V s) p - partialZ (darbouxR1 V s) p +
          (1 / 2 : ℝ) * (darbouxH V s p + darbouxG V s p) - partialZ (partialZ s) p) := by
  rw [partialRho_darbouxR2_eq hV hs hG, partialZ_darbouxR1_eq hV hs hG, darbouxDetEq2_def]
  field_simp [hG]
  have hG_eq : partialRho s p * partialRho V p + partialZ s p * partialZ V p = darbouxG V s p := rfl
  linear_combination darbouxG V s p * (darbouxG V s p + darbouxH V s p) * hG_eq

/-! ### 3. Exact Intertwining Theorem (Eq. (21) ↔ Eqs. (22)–(23)) -/

private lemma contDiffAt_darbouxAuxV {n : ℕ∞ω} {h s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ n h p) (hs : ContDiffAt ℝ n s p) :
    ContDiffAt ℝ n (darbouxAuxV h s) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  exact (hs.add (contDiffAt_const.mul hh)).add
    ((Real.contDiffAt_log.mpr hp1.ne').comp p contDiffAt_fst)

private lemma partialRho_darbouxAuxV {h s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : DifferentiableAt ℝ h p)
    (hs : DifferentiableAt ℝ s p) :
    partialRho (darbouxAuxV h s) p = partialRho s p + 2 * partialRho h p + 1 / p.1 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [show darbouxAuxV h s = fun q ↦ (s q + 2 * h q) + Real.log q.1 from rfl,
    partialRho_fun_add (hs.fun_add ((differentiableAt_const 2).fun_mul hh))
      ((differentiableAt_fst (𝕜 := ℝ)).log hp1.ne'),
    partialRho_fun_add hs ((differentiableAt_const 2).fun_mul hh),
    partialRho_const_mul, partialRho_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst]

private lemma partialZ_darbouxAuxV {h s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : DifferentiableAt ℝ h p)
    (hs : DifferentiableAt ℝ s p) :
    partialZ (darbouxAuxV h s) p = partialZ s p + 2 * partialZ h p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [show darbouxAuxV h s = fun q ↦ (s q + 2 * h q) + Real.log q.1 from rfl,
    partialZ_fun_add (hs.fun_add ((differentiableAt_const 2).fun_mul hh))
      ((differentiableAt_fst (𝕜 := ℝ)).log hp1.ne'),
    partialZ_fun_add hs ((differentiableAt_const 2).fun_mul hh),
    partialZ_const_mul, partialZ_comp_fst, add_zero]

private lemma partialZ_partialRho_darbouxAuxV {h s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 2 h p) (hs : ContDiffAt ℝ 2 s p) :
    partialZ (partialRho (darbouxAuxV h s)) p =
      partialZ (partialRho s) p + 2 * partialZ (partialRho h) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hev : partialRho (darbouxAuxV h s) =ᶠ[𝓝 p]
      fun q ↦ (partialRho s q + 2 * partialRho h q) + 1 / q.1 := by
    filter_upwards [isOpen_meridionalHalfPlane.mem_nhds hp,
      hh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hs.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with q hqM hhq hsq
    exact partialRho_darbouxAuxV hqM (hhq.differentiableAt (by norm_num))
      (hsq.differentiableAt (by norm_num))
  rw [partialZ_congr_nhds hev,
    partialZ_fun_add ((differentiableAt_partialRho hs).fun_add
        ((differentiableAt_const 2).fun_mul (differentiableAt_partialRho hh)))
      (diff_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne'),
    partialZ_fun_add (differentiableAt_partialRho hs)
      ((differentiableAt_const 2).fun_mul (differentiableAt_partialRho hh)),
    partialZ_const_mul, partialZ_comp_fst, add_zero]

private lemma partialZ_partialZ_darbouxAuxV {h s : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 2 h p) (hs : ContDiffAt ℝ 2 s p) :
    partialZ (partialZ (darbouxAuxV h s)) p =
      partialZ (partialZ s) p + 2 * partialZ (partialZ h) p := by
  have hev : partialZ (darbouxAuxV h s) =ᶠ[𝓝 p]
      fun q ↦ partialZ s q + 2 * partialZ h q := by
    filter_upwards [isOpen_meridionalHalfPlane.mem_nhds hp,
      hh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hs.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with q hqM hhq hsq
    exact partialZ_darbouxAuxV hqM (hhq.differentiableAt (by norm_num))
      (hsq.differentiableAt (by norm_num))
  rw [partialZ_congr_nhds hev,
    partialZ_fun_add (differentiableAt_partialZ hs)
      ((differentiableAt_const 2).fun_mul (differentiableAt_partialZ hh)),
    partialZ_const_mul]

/-- **Exact intertwining commutator identity (Eq. (21) ↔ Eqs. (22)–(23))**:
at any point `p ∈ meridionalHalfPlane` where `h, s` are $C^3$, `f.1, f.2` are $C^2$, and
`darbouxG (darbouxAuxV h s) s p ≠ 0`, all first- and second-order derivatives of `f` cancel
identically in `L(h + s) (L_D f) - L_D (L(h) f)`, leaving an exact zero-order matrix multiple of
the determining PDE residuals `(darbouxDetEq1, darbouxDetEq2)`. -/
theorem nonlocalOp_nonlocalDarbouxOp_sub {h s : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane)
    (hh : ContDiffAt ℝ 3 h p) (hs : ContDiffAt ℝ 3 s p)
    (hf1 : ContDiffAt ℝ 2 f.1 p) (hf2 : ContDiffAt ℝ 2 f.2 p)
    (hG : darbouxG (darbouxAuxV h s) s p ≠ 0) :
    Real.exp (s p) *
      ((nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp (darbouxAuxV h s) s f)).1 p -
        (nonlocalDarbouxOp (darbouxAuxV h s) s (nonlocalOp h f)).1 p) =
      (darbouxDetEq1 (darbouxAuxV h s) s p * f.1 p +
        darbouxDetEq2 (darbouxAuxV h s) s p * f.2 p) /
        (2 * darbouxG (darbouxAuxV h s) s p ^ 2) ∧
    Real.exp (s p) *
      ((nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp (darbouxAuxV h s) s f)).2 p -
        (nonlocalDarbouxOp (darbouxAuxV h s) s (nonlocalOp h f)).2 p) =
      (-darbouxDetEq2 (darbouxAuxV h s) s p * f.1 p +
        darbouxDetEq1 (darbouxAuxV h s) s p * f.2 p) /
        (2 * darbouxG (darbouxAuxV h s) s p ^ 2) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  let V : ℝ × ℝ → ℝ := darbouxAuxV h s
  have hV : ContDiffAt ℝ 3 V p := contDiffAt_darbouxAuxV hp hh hs
  have hh2 : ContDiffAt ℝ 2 h p := hh.of_le (by norm_num)
  have hs2 : ContDiffAt ℝ 2 s p := hs.of_le (by norm_num)
  have hV2 : ContDiffAt ℝ 2 V p := hV.of_le (by norm_num)
  have hhd := hh2.differentiableAt (by norm_num)
  have hsd := hs2.differentiableAt (by norm_num)
  have hf1d := hf1.differentiableAt (by norm_num)
  have hf2d := hf2.differentiableAt (by norm_num)
  have hhrd := differentiableAt_partialRho hh2
  have hhzd := differentiableAt_partialZ hh2
  have hsrd := differentiableAt_partialRho hs2
  have hszd := differentiableAt_partialZ hs2
  have hf1rd := differentiableAt_partialRho hf1
  have hf1zd := differentiableAt_partialZ hf1
  have hf2rd := differentiableAt_partialRho hf2
  have hf2zd := differentiableAt_partialZ hf2
  have hR1d : DifferentiableAt ℝ (darbouxR1 V s) p :=
    (contDiffAt_darbouxR1 hV hs (m := 1) (by norm_num) hG).differentiableAt one_ne_zero
  have hR2d : DifferentiableAt ℝ (darbouxR2 V s) p :=
    (contDiffAt_darbouxR2 hV hs (m := 1) (by norm_num) hG).differentiableAt one_ne_zero
  let A1 : ℝ × ℝ → ℝ := fun q ↦ darbouxR1 V s q * f.1 q + partialZ f.1 q + darbouxR2 V s q * f.2 q
  let A2 : ℝ × ℝ → ℝ := fun q ↦ (partialRho s q - darbouxR2 V s q) * f.1 q +
    (partialZ s q + darbouxR1 V s q) * f.2 q + partialZ f.2 q
  have hA1d : DifferentiableAt ℝ A1 p :=
    ((hR1d.fun_mul hf1d).fun_add hf1zd).fun_add (hR2d.fun_mul hf2d)
  have hA2d : DifferentiableAt ℝ A2 p :=
    (((hsrd.fun_sub hR2d).fun_mul hf1d).fun_add
      ((hszd.fun_add hR1d).fun_mul hf2d)).fun_add hf2zd
  have hA1r : partialRho A1 p = partialRho (darbouxR1 V s) p * f.1 p +
      darbouxR1 V s p * partialRho f.1 p + partialRho (partialZ f.1) p +
      partialRho (darbouxR2 V s) p * f.2 p + darbouxR2 V s p * partialRho f.2 p := by
    dsimp only [A1]
    rw [partialRho_fun_add ((hR1d.fun_mul hf1d).fun_add hf1zd) (hR2d.fun_mul hf2d),
      partialRho_fun_add (hR1d.fun_mul hf1d) hf1zd,
      partialRho_mul hR1d hf1d, partialRho_mul hR2d hf2d]; ring
  have hA1z : partialZ A1 p = partialZ (darbouxR1 V s) p * f.1 p +
      darbouxR1 V s p * partialZ f.1 p + partialZ (partialZ f.1) p +
      partialZ (darbouxR2 V s) p * f.2 p + darbouxR2 V s p * partialZ f.2 p := by
    dsimp only [A1]
    rw [partialZ_fun_add ((hR1d.fun_mul hf1d).fun_add hf1zd) (hR2d.fun_mul hf2d),
      partialZ_fun_add (hR1d.fun_mul hf1d) hf1zd,
      partialZ_mul hR1d hf1d, partialZ_mul hR2d hf2d]; ring
  have hA2r : partialRho A2 p = (partialRho (partialRho s) p - partialRho (darbouxR2 V s) p) *
      f.1 p + (partialRho s p - darbouxR2 V s p) * partialRho f.1 p +
      (partialRho (partialZ s) p + partialRho (darbouxR1 V s) p) * f.2 p +
      (partialZ s p + darbouxR1 V s p) * partialRho f.2 p + partialRho (partialZ f.2) p := by
    dsimp only [A2]
    rw [partialRho_fun_add (((hsrd.fun_sub hR2d).fun_mul hf1d).fun_add
        ((hszd.fun_add hR1d).fun_mul hf2d)) hf2zd,
      partialRho_fun_add ((hsrd.fun_sub hR2d).fun_mul hf1d) ((hszd.fun_add hR1d).fun_mul hf2d),
      partialRho_mul (hsrd.fun_sub hR2d) hf1d, partialRho_sub hsrd hR2d,
      partialRho_mul (hszd.fun_add hR1d) hf2d, partialRho_fun_add hszd hR1d]; ring
  have hA2z : partialZ A2 p = (partialZ (partialRho s) p - partialZ (darbouxR2 V s) p) *
      f.1 p + (partialRho s p - darbouxR2 V s p) * partialZ f.1 p +
      (partialZ (partialZ s) p + partialZ (darbouxR1 V s) p) * f.2 p +
      (partialZ s p + darbouxR1 V s p) * partialZ f.2 p + partialZ (partialZ f.2) p := by
    dsimp only [A2]
    rw [partialZ_fun_add (((hsrd.fun_sub hR2d).fun_mul hf1d).fun_add
        ((hszd.fun_add hR1d).fun_mul hf2d)) hf2zd,
      partialZ_fun_add ((hsrd.fun_sub hR2d).fun_mul hf1d) ((hszd.fun_add hR1d).fun_mul hf2d),
      partialZ_mul (hsrd.fun_sub hR2d) hf1d, partialZ_sub hsrd hR2d,
      partialZ_mul (hszd.fun_add hR1d) hf2d, partialZ_fun_add hszd hR1d]; ring
  have hLD1r : partialRho (nonlocalDarbouxOp V s f).1 p =
      Real.exp (-s p) * (-partialRho s p * A1 p + partialRho A1 p) := by
    rw [show (nonlocalDarbouxOp V s f).1 = fun q ↦ Real.exp (-s q) * A1 q from rfl,
      partialRho_mul hsd.fun_neg.exp hA1d, partialRho_exp hsd.fun_neg, partialRho_neg]; ring
  have hLD1z : partialZ (nonlocalDarbouxOp V s f).1 p =
      Real.exp (-s p) * (-partialZ s p * A1 p + partialZ A1 p) := by
    rw [show (nonlocalDarbouxOp V s f).1 = fun q ↦ Real.exp (-s q) * A1 q from rfl,
      partialZ_mul hsd.fun_neg.exp hA1d, partialZ_exp hsd.fun_neg, partialZ_neg]; ring
  have hLD2r : partialRho (nonlocalDarbouxOp V s f).2 p =
      Real.exp (-s p) * (-partialRho s p * A2 p + partialRho A2 p) := by
    rw [show (nonlocalDarbouxOp V s f).2 = fun q ↦ Real.exp (-s q) * A2 q from rfl,
      partialRho_mul hsd.fun_neg.exp hA2d, partialRho_exp hsd.fun_neg, partialRho_neg]; ring
  have hLD2z : partialZ (nonlocalDarbouxOp V s f).2 p =
      Real.exp (-s p) * (-partialZ s p * A2 p + partialZ A2 p) := by
    rw [show (nonlocalDarbouxOp V s f).2 = fun q ↦ Real.exp (-s q) * A2 q from rfl,
      partialZ_mul hsd.fun_neg.exp hA2d, partialZ_exp hsd.fun_neg, partialZ_neg]; ring
  have hB1z : partialZ (nonlocalOp h f).1 p =
      2 * (partialZ (partialRho h) p * f.1 p + partialRho h p * partialZ f.1 p) +
        partialZ f.1 p / p.1 + partialZ (partialRho f.1) p - partialZ (partialZ f.2) p := by
    have h2h : DifferentiableAt ℝ (fun q ↦ 2 * partialRho h q * f.1 q) p :=
      ((differentiableAt_const 2).fun_mul hhrd).fun_mul hf1d
    have hdiv : DifferentiableAt ℝ (fun q ↦ f.1 q / q.1) p :=
      diff_div hf1d (differentiableAt_fst (𝕜 := ℝ)) hp1.ne'
    have hdiv_z : partialZ (fun q ↦ f.1 q / q.1) p = partialZ f.1 p / p.1 := by
      rw [partialZ_div hf1d (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialZ_fst]
      field_simp [hp1.ne']; ring
    rw [show (nonlocalOp h f).1 = fun q ↦
        (2 * partialRho h q * f.1 q + f.1 q / q.1 + partialRho f.1 q) - partialZ f.2 q from rfl,
      partialZ_sub ((h2h.fun_add hdiv).fun_add hf1rd) hf2zd,
      partialZ_fun_add (h2h.fun_add hdiv) hf1rd, partialZ_fun_add h2h hdiv, hdiv_z,
      partialZ_mul ((differentiableAt_const 2).fun_mul hhrd) hf1d, partialZ_const_mul]; ring
  have hB2z : partialZ (nonlocalOp h f).2 p =
      2 * (partialZ (partialZ h) p * f.1 p + partialZ h p * partialZ f.1 p) +
        partialZ (partialZ f.1) p + partialZ (partialRho f.2) p := by
    have h2h : DifferentiableAt ℝ (fun q ↦ 2 * partialZ h q * f.1 q) p :=
      ((differentiableAt_const 2).fun_mul hhzd).fun_mul hf1d
    rw [show (nonlocalOp h f).2 = fun q ↦
        (2 * partialZ h q * f.1 q + partialZ f.1 q) + partialRho f.2 q from rfl,
      partialZ_fun_add (h2h.fun_add hf1zd) hf2rd, partialZ_fun_add h2h hf1zd,
      partialZ_mul ((differentiableAt_const 2).fun_mul hhzd) hf1d, partialZ_const_mul]; ring
  have hexp : Real.exp (s p) * Real.exp (-s p) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hVr : partialRho V p = partialRho s p + 2 * partialRho h p + 1 / p.1 :=
    partialRho_darbouxAuxV hp hhd hsd
  have hVz : partialZ V p = partialZ s p + 2 * partialZ h p :=
    partialZ_darbouxAuxV hp hhd hsd
  have hVrz : partialRho (partialZ V) p =
      partialRho (partialZ s) p + 2 * partialZ (partialRho h) p := by
    rw [partialRho_partialZ_comm hV2, partialZ_partialRho_darbouxAuxV hp hh2 hs2,
      partialRho_partialZ_comm hs2]
  have hVzz : partialZ (partialZ V) p = partialZ (partialZ s) p + 2 * partialZ (partialZ h) p :=
    partialZ_partialZ_darbouxAuxV hp hh2 hs2
  obtain ⟨hAlg1, hAlg2⟩ := darbouxR1_darbouxR2_algebraic (V := V) (s := s) (p := p) hG
  have hdet1 := darbouxDetEq1_eq hV hs hG
  have hdet2 := darbouxDetEq2_eq hV hs hG
  have hcomm_f1 := partialRho_partialZ_comm hf1
  have hcomm_f2 := partialRho_partialZ_comm hf2
  have hcomm_s := partialRho_partialZ_comm hs2
  have hT_def : darbouxT V s p = partialRho (partialZ V) p + partialRho (partialZ s) p := rfl
  have hH_def : darbouxH V s p = partialZ (partialZ V) p - partialRho (partialRho s) p := rfl
  have hG_def : darbouxG V s p =
      partialRho s p * partialRho V p + partialZ s p * partialZ V p := rfl
  have hhs_r : partialRho (fun q ↦ h q + s q) p = partialRho h p + partialRho s p :=
    partialRho_fun_add hhd hsd
  have hhs_z : partialZ (fun q ↦ h q + s q) p = partialZ h p + partialZ s p :=
    partialZ_fun_add hhd hsd
  let E1 : ℝ := partialRho (darbouxR1 V s) p + partialZ (darbouxR2 V s) p +
    (1 / 2 : ℝ) * (partialRho (partialZ s) p - partialRho (partialZ V) p)
  let E2 : ℝ := partialRho (darbouxR2 V s) p - partialZ (darbouxR1 V s) p +
    (1 / 2 : ℝ) * (darbouxH V s p + darbouxG V s p) - partialZ (partialZ s) p
  change Real.exp (s p) *
      ((nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp V s f)).1 p -
        (nonlocalDarbouxOp V s (nonlocalOp h f)).1 p) =
      (darbouxDetEq1 V s p * f.1 p + darbouxDetEq2 V s p * f.2 p) /
        (2 * darbouxG V s p ^ 2) ∧
    Real.exp (s p) *
      ((nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp V s f)).2 p -
        (nonlocalDarbouxOp V s (nonlocalOp h f)).2 p) =
      (-darbouxDetEq2 V s p * f.1 p + darbouxDetEq1 V s p * f.2 p) /
        (2 * darbouxG V s p ^ 2)
  change darbouxDetEq1 V s p = 2 * darbouxG V s p ^ 2 * E1 at hdet1
  change darbouxDetEq2 V s p = 2 * darbouxG V s p ^ 2 * E2 at hdet2
  rw [hdet1, hdet2]
  have hrhs1 : (2 * darbouxG V s p ^ 2 * E1 * f.1 p + 2 * darbouxG V s p ^ 2 * E2 * f.2 p) /
      (2 * darbouxG V s p ^ 2) = E1 * f.1 p + E2 * f.2 p := by
    field_simp [hG]; exact mul_div_cancel_left₀ _ hG
  have hrhs2 : (-(2 * darbouxG V s p ^ 2 * E2) * f.1 p + 2 * darbouxG V s p ^ 2 * E1 * f.2 p) /
      (2 * darbouxG V s p ^ 2) = -E2 * f.1 p + E1 * f.2 p := by
    field_simp [hG]; exact mul_div_cancel_left₀ _ hG
  rw [hrhs1, hrhs2]
  dsimp only [E1, E2]
  constructor
  · rw [nonlocalOp_fst, hLD1r, hLD2z, nonlocalDarbouxOp_fst, nonlocalDarbouxOp_fst,
      hB1z, nonlocalOp_fst, nonlocalOp_snd, hhs_r, hA1r, hA2z]
    dsimp only [A1, A2]
    linear_combination
      (2 * (partialRho h p + partialRho s p) *
            (darbouxR1 V s p * f.1 p + partialZ f.1 p + darbouxR2 V s p * f.2 p) +
          (darbouxR1 V s p * f.1 p + partialZ f.1 p + darbouxR2 V s p * f.2 p) / p.1 +
          (-partialRho s p *
              (darbouxR1 V s p * f.1 p + partialZ f.1 p + darbouxR2 V s p * f.2 p) +
            (partialRho (darbouxR1 V s) p * f.1 p + darbouxR1 V s p * partialRho f.1 p +
              partialRho (partialZ f.1) p + partialRho (darbouxR2 V s) p * f.2 p +
              darbouxR2 V s p * partialRho f.2 p)) -
          (-partialZ s p * ((partialRho s p - darbouxR2 V s p) * f.1 p +
              (partialZ s p + darbouxR1 V s p) * f.2 p + partialZ f.2 p) +
            ((partialZ (partialRho s) p - partialZ (darbouxR2 V s) p) * f.1 p +
              (partialRho s p - darbouxR2 V s p) * partialZ f.1 p +
              (partialZ (partialZ s) p + partialZ (darbouxR1 V s) p) * f.2 p +
              (partialZ s p + darbouxR1 V s p) * partialZ f.2 p + partialZ (partialZ f.2) p)) -
          (darbouxR1 V s p * (2 * partialRho h p * f.1 p + f.1 p / p.1 +
              partialRho f.1 p - partialZ f.2 p) +
            (2 * (partialZ (partialRho h) p * f.1 p + partialRho h p * partialZ f.1 p) +
              partialZ f.1 p / p.1 + partialZ (partialRho f.1) p - partialZ (partialZ f.2) p) +
            darbouxR2 V s p * (2 * partialZ h p * f.1 p + partialZ f.1 p + partialRho f.2 p))) *
        hexp +
      (1 / 2 : ℝ) * f.1 p * hAlg1 + (1 / 2 : ℝ) * f.2 p * hAlg2 +
      (1 / 2 : ℝ) * f.1 p * hT_def - f.2 p * darbouxR2 V s p * hVr +
      f.1 p * darbouxR2 V s p * hVz + f.1 p * hVrz + f.1 p * hcomm_s + hcomm_f1
  · rw [nonlocalOp_snd, hLD1z, hLD2r, nonlocalDarbouxOp_fst, nonlocalDarbouxOp_snd,
      hB2z, nonlocalOp_fst, nonlocalOp_snd, hhs_z, hA1z, hA2r]
    dsimp only [A1, A2]
    linear_combination
      (2 * (partialZ h p + partialZ s p) *
            (darbouxR1 V s p * f.1 p + partialZ f.1 p + darbouxR2 V s p * f.2 p) +
          (-partialZ s p *
              (darbouxR1 V s p * f.1 p + partialZ f.1 p + darbouxR2 V s p * f.2 p) +
            (partialZ (darbouxR1 V s) p * f.1 p + darbouxR1 V s p * partialZ f.1 p +
              partialZ (partialZ f.1) p + partialZ (darbouxR2 V s) p * f.2 p +
              darbouxR2 V s p * partialZ f.2 p)) +
          (-partialRho s p * ((partialRho s p - darbouxR2 V s p) * f.1 p +
              (partialZ s p + darbouxR1 V s p) * f.2 p + partialZ f.2 p) +
            ((partialRho (partialRho s) p - partialRho (darbouxR2 V s) p) * f.1 p +
              (partialRho s p - darbouxR2 V s p) * partialRho f.1 p +
              (partialRho (partialZ s) p + partialRho (darbouxR1 V s) p) * f.2 p +
              (partialZ s p + darbouxR1 V s p) * partialRho f.2 p +
              partialRho (partialZ f.2) p)) -
          ((partialRho s p - darbouxR2 V s p) *
              (2 * partialRho h p * f.1 p + f.1 p / p.1 + partialRho f.1 p - partialZ f.2 p) +
            (partialZ s p + darbouxR1 V s p) *
              (2 * partialZ h p * f.1 p + partialZ f.1 p + partialRho f.2 p) +
            (2 * (partialZ (partialZ h) p * f.1 p + partialZ h p * partialZ f.1 p) +
              partialZ (partialZ f.1) p + partialZ (partialRho f.2) p))) *
        hexp +
      (1 / 2 : ℝ) * f.1 p * hAlg2 - (1 / 2 : ℝ) * f.2 p * hAlg1 -
      (1 / 2 : ℝ) * f.2 p * hT_def + f.1 p * hH_def + f.1 p * hG_def +
      f.1 p * (partialRho s p - darbouxR2 V s p) * hVr +
      f.1 p * partialZ s p * hVz - f.2 p * darbouxR2 V s p * hVz +
      f.1 p * hVzz + hcomm_f2

/-- **Forward intertwining theorem (Eqs. (22)–(23) ⇒ Eq. (7))**: if `s` solves `IsDarbouxDetSolOn`
on an open subdomain `Ω ⊆ meridionalHalfPlane` with nonvanishing `darbouxG`, then
`nonlocalDarbouxOp (darbouxAuxV h s) s` intertwines `nonlocalOp h` and `nonlocalOp (h + s)` on
every $C^2$ pair `f`. -/
theorem intertwining_of_isDarbouxDetSolOn {h s : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hh : ContDiffOn ℝ 3 h Ω) (hs : ContDiffOn ℝ 3 s Ω)
    (hf1 : ContDiffOn ℝ 2 f.1 Ω) (hf2 : ContDiffOn ℝ 2 f.2 Ω)
    (hG : ∀ p ∈ Ω, darbouxG (darbouxAuxV h s) s p ≠ 0)
    (hdet : IsDarbouxDetSolOn h s Ω) :
    ∀ p ∈ Ω,
      (nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp (darbouxAuxV h s) s f)).1 p =
        (nonlocalDarbouxOp (darbouxAuxV h s) s (nonlocalOp h f)).1 p ∧
      (nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp (darbouxAuxV h s) s f)).2 p =
        (nonlocalDarbouxOp (darbouxAuxV h s) s (nonlocalOp h f)).2 p := by
  intro p hp
  obtain ⟨h1, h2⟩ := nonlocalOp_nonlocalDarbouxOp_sub (hΩsub hp)
    (hh.contDiffAt (hΩ.mem_nhds hp)) (hs.contDiffAt (hΩ.mem_nhds hp))
    (hf1.contDiffAt (hΩ.mem_nhds hp)) (hf2.contDiffAt (hΩ.mem_nhds hp)) (hG p hp)
  obtain ⟨hd1, hd2⟩ := hdet p hp
  rw [hd1, hd2, zero_mul, zero_mul, add_zero, zero_div] at h1
  rw [hd1, hd2, neg_zero, zero_mul, zero_mul, add_zero, zero_div] at h2
  have hexp : Real.exp (s p) ≠ 0 := (Real.exp_pos _).ne'
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hexp),
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hexp)⟩

/-- **Converse intertwining theorem (Eq. (7) ⇒ Eqs. (22)–(23))**: if `nonlocalDarbouxOp`
intertwines `nonlocalOp h` and `nonlocalOp (h + s)` on all $C^2$ pairs on an open subdomain
`Ω ⊆ meridionalHalfPlane` where `darbouxG ≠ 0`, then `s` satisfies Eqs. (22)–(23) on `Ω`. -/
theorem isDarbouxDetSolOn_of_intertwining {h s : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hh : ContDiffOn ℝ 3 h Ω) (hs : ContDiffOn ℝ 3 s Ω)
    (hG : ∀ p ∈ Ω, darbouxG (darbouxAuxV h s) s p ≠ 0)
    (hinter : ∀ f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), ContDiffOn ℝ 2 f.1 Ω → ContDiffOn ℝ 2 f.2 Ω →
      ∀ p ∈ Ω,
        (nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp (darbouxAuxV h s) s f)).1 p =
          (nonlocalDarbouxOp (darbouxAuxV h s) s (nonlocalOp h f)).1 p ∧
        (nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp (darbouxAuxV h s) s f)).2 p =
          (nonlocalDarbouxOp (darbouxAuxV h s) s (nonlocalOp h f)).2 p) :
    IsDarbouxDetSolOn h s Ω := by
  intro p hp
  let e1 : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := (fun _ ↦ 1, fun _ ↦ 0)
  have h10 := hinter e1 contDiffOn_const contDiffOn_const p hp
  obtain ⟨hc1, hc2⟩ := nonlocalOp_nonlocalDarbouxOp_sub (hΩsub hp)
    (hh.contDiffAt (hΩ.mem_nhds hp)) (hs.contDiffAt (hΩ.mem_nhds hp))
    contDiffAt_const contDiffAt_const (hG p hp) (f := e1)
  rw [h10.1, sub_self, mul_zero] at hc1
  rw [h10.2, sub_self, mul_zero] at hc2
  have h2G : 2 * darbouxG (darbouxAuxV h s) s p ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (hG p hp))
  simp only [e1, mul_one, mul_zero, add_zero] at hc1 hc2
  exact ⟨(div_eq_zero_iff.mp hc1.symm).resolve_right h2G,
    neg_eq_zero.mp ((div_eq_zero_iff.mp hc2.symm).resolve_right h2G)⟩

/-- **Exact equivalence between Eqs. (22)–(23) and the intertwining relation Eq. (7)** on an open
subdomain `Ω ⊆ meridionalHalfPlane` where `darbouxG ≠ 0`. -/
theorem darbouxDetEq_iff_intertwining {h s : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hh : ContDiffOn ℝ 3 h Ω) (hs : ContDiffOn ℝ 3 s Ω)
    (hG : ∀ p ∈ Ω, darbouxG (darbouxAuxV h s) s p ≠ 0) :
    IsDarbouxDetSolOn h s Ω ↔
      ∀ f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), ContDiffOn ℝ 2 f.1 Ω → ContDiffOn ℝ 2 f.2 Ω →
        ∀ p ∈ Ω,
          (nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp (darbouxAuxV h s) s f)).1 p =
            (nonlocalDarbouxOp (darbouxAuxV h s) s (nonlocalOp h f)).1 p ∧
          (nonlocalOp (fun q ↦ h q + s q) (nonlocalDarbouxOp (darbouxAuxV h s) s f)).2 p =
            (nonlocalDarbouxOp (darbouxAuxV h s) s (nonlocalOp h f)).2 p :=
  ⟨fun hdet _ hf1 hf2 ↦ intertwining_of_isDarbouxDetSolOn hΩ hΩsub hh hs hf1 hf2 hG hdet,
    isDarbouxDetSolOn_of_intertwining hΩ hΩsub hh hs hG⟩

/-- **General Nonlocal Darboux Theorem for the nonlocal system (Eqs. (21)–(23))**:
for $C^3$ functions `h, s` on an open subdomain `Ω ⊆ meridionalHalfPlane` with `darbouxG ≠ 0`
solving Eqs. (22)–(23), `nonlocalDarbouxOp (darbouxAuxV h s) s` maps every $C^2$ solution `f`
of `IsNonlocalSolOn h f Ω` to a solution of `IsNonlocalSolOn (h + s) (L_D f) Ω`. -/
theorem isNonlocalSolOn_nonlocalDarbouxOp {h s : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hh : ContDiffOn ℝ 3 h Ω) (hs : ContDiffOn ℝ 3 s Ω)
    (hf1 : ContDiffOn ℝ 2 f.1 Ω) (hf2 : ContDiffOn ℝ 2 f.2 Ω)
    (hG : ∀ p ∈ Ω, darbouxG (darbouxAuxV h s) s p ≠ 0)
    (hdet : IsDarbouxDetSolOn h s Ω) (hsol : IsNonlocalSolOn h f Ω) :
    IsNonlocalSolOn (fun q ↦ h q + s q) (nonlocalDarbouxOp (darbouxAuxV h s) s f) Ω := by
  rw [nonlocalDarbouxOp_eq_firstOrderDarbouxOp]
  refine isNonlocalSolOn_firstOrderDarbouxOp_of_intertwining _ _ _ _ _ _ _ _ _ _ _ _ hΩ hsol
    fun p hp ↦ ?_
  rw [← nonlocalDarbouxOp_eq_firstOrderDarbouxOp, ← nonlocalDarbouxOp_eq_firstOrderDarbouxOp]
  exact intertwining_of_isDarbouxDetSolOn hΩ hΩsub hh hs hf1 hf2 hG hdet p hp

private lemma contDiffOn_nonlocalDarbouxOp {h s : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hh : ContDiffOn ℝ 4 h Ω) (hs : ContDiffOn ℝ 4 s Ω)
    (hf1 : ContDiffOn ℝ 3 f.1 Ω) (hf2 : ContDiffOn ℝ 3 f.2 Ω)
    (hG : ∀ p ∈ Ω, darbouxG (darbouxAuxV h s) s p ≠ 0) :
    ContDiffOn ℝ 2 (nonlocalDarbouxOp (darbouxAuxV h s) s f).1 Ω ∧
      ContDiffOn ℝ 2 (nonlocalDarbouxOp (darbouxAuxV h s) s f).2 Ω := by
  have hR1 : ContDiffOn ℝ 2 (darbouxR1 (darbouxAuxV h s) s) Ω := fun p hp ↦
    (contDiffAt_darbouxR1 (contDiffAt_darbouxAuxV (hΩsub hp) (hh.contDiffAt (hΩ.mem_nhds hp))
      (hs.contDiffAt (hΩ.mem_nhds hp))) (hs.contDiffAt (hΩ.mem_nhds hp))
      (by norm_num) (hG p hp)).contDiffWithinAt
  have hR2 : ContDiffOn ℝ 2 (darbouxR2 (darbouxAuxV h s) s) Ω := fun p hp ↦
    (contDiffAt_darbouxR2 (contDiffAt_darbouxAuxV (hΩsub hp) (hh.contDiffAt (hΩ.mem_nhds hp))
      (hs.contDiffAt (hΩ.mem_nhds hp))) (hs.contDiffAt (hΩ.mem_nhds hp))
      (by norm_num) (hG p hp)).contDiffWithinAt
  have hs2 : ContDiffOn ℝ 2 s Ω := hs.of_le (by norm_num)
  have hsr2 : ContDiffOn ℝ 2 (partialRho s) Ω := partialRho_contDiffOn hΩ hs (by norm_num)
  have hsz2 : ContDiffOn ℝ 2 (partialZ s) Ω := partialZ_contDiffOn hΩ hs (by norm_num)
  have hf1_2 : ContDiffOn ℝ 2 f.1 Ω := hf1.of_le (by norm_num)
  have hf2_2 : ContDiffOn ℝ 2 f.2 Ω := hf2.of_le (by norm_num)
  have hf1z2 : ContDiffOn ℝ 2 (partialZ f.1) Ω := partialZ_contDiffOn hΩ hf1 (by norm_num)
  have hf2z2 : ContDiffOn ℝ 2 (partialZ f.2) Ω := partialZ_contDiffOn hΩ hf2 (by norm_num)
  exact ⟨hs2.neg.exp.mul (((hR1.mul hf1_2).add hf1z2).add (hR2.mul hf2_2)),
    hs2.neg.exp.mul ((((hsr2.sub hR2).mul hf1_2).add ((hsz2.add hR1).mul hf2_2)).add hf2z2)⟩

/-- **General Nonlocal Darboux Theorem for the Schrödinger equation (Eqs. (1), (21)–(24))**:
under $C^4$ regularity of `h, s` and $C^3$ regularity of `(P, Q)` (ensuring the transformed pair
`L_D(P, Q)` is $C^2$), if `s` solves Eqs. (22)–(23) with `darbouxG ≠ 0` and `f` solves Eqs. (5)–(6)
on an open subdomain `Ω ⊆ meridionalHalfPlane`, then
`tildeY = (nonlocalDarbouxOp (darbouxAuxV h s) s f).1 * exp (h + s)` solves Eq. (1) with new
potential `fokkerPlanckPotential (fun q ↦ h q + s q)` on `Ω`. -/
theorem isSchrodingerSolOn_nonlocalDarbouxOp {h s : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hh : ContDiffOn ℝ 4 h Ω) (hs : ContDiffOn ℝ 4 s Ω)
    (hf1 : ContDiffOn ℝ 3 f.1 Ω) (hf2 : ContDiffOn ℝ 3 f.2 Ω)
    (hG : ∀ p ∈ Ω, darbouxG (darbouxAuxV h s) s p ≠ 0)
    (hdet : IsDarbouxDetSolOn h s Ω) (hsol : IsNonlocalSolOn h f Ω) :
    IsSchrodingerSolOn (fokkerPlanckPotential (fun q ↦ h q + s q))
      (fun q ↦ (nonlocalDarbouxOp (darbouxAuxV h s) s f).1 q * Real.exp (h q + s q)) Ω := by
  obtain ⟨hLD1, hLD2⟩ := contDiffOn_nonlocalDarbouxOp hΩ hΩsub hh hs hf1 hf2 hG
  exact isSchrodingerSolOn_of_isNonlocalSolOn hΩ hΩsub
    ((hh.of_le (by norm_num)).add (hs.of_le (by norm_num))) hLD1 hLD2 (fun _ _ ↦ rfl)
    (isNonlocalSolOn_nonlocalDarbouxOp hΩ hΩsub (hh.of_le (by norm_num))
      (hs.of_le (by norm_num)) (hf1.of_le (by norm_num)) (hf2.of_le (by norm_num)) hG hdet hsol)

/-! ### 4. Wave-level transformed formulas and nonlocal conjugate system (Eqs. (24)–(27)) -/

/-- Transformed Schrödinger wave function $\tilde{Y} = Y_z + (R_1 - h_z) Y + e^h R_2 Q$
from Eq. (25). -/
def nonlocalDarbouxWave (h V s Y Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialZ Y p + (darbouxR1 V s p - partialZ h p) * Y p +
    Real.exp (h p) * darbouxR2 V s p * Q p

theorem nonlocalDarbouxWave_def (h V s Y Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nonlocalDarbouxWave h V s Y Q p =
      partialZ Y p + (darbouxR1 V s p - partialZ h p) * Y p +
        Real.exp (h p) * darbouxR2 V s p * Q p := rfl

/-- Wave-level nonlocal conjugate system for `(Y, Q)` (Eqs. (26)–(27)):
component 1 is $e^{-h}(Y_r + h_r Y + r^{-1} Y) - Q_z$, and
component 2 is $e^{-h}(Y_z + h_z Y) + Q_r$. -/
def waveNonlocalSystem (h Y Q : ℝ × ℝ → ℝ) : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (fun p ↦ Real.exp (-h p) * (partialRho Y p + partialRho h p * Y p + (1 / p.1) * Y p) -
      partialZ Q p,
   fun p ↦ Real.exp (-h p) * (partialZ Y p + partialZ h p * Y p) + partialRho Q p)

theorem waveNonlocalSystem_def (h Y Q : ℝ × ℝ → ℝ) :
    waveNonlocalSystem h Y Q =
      (fun p ↦ Real.exp (-h p) * (partialRho Y p + partialRho h p * Y p + (1 / p.1) * Y p) -
          partialZ Q p,
       fun p ↦ Real.exp (-h p) * (partialZ Y p + partialZ h p * Y p) + partialRho Q p) := rfl

@[simp, grind =] theorem waveNonlocalSystem_fst (h Y Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (waveNonlocalSystem h Y Q).1 p =
      Real.exp (-h p) * (partialRho Y p + partialRho h p * Y p + (1 / p.1) * Y p) -
        partialZ Q p := rfl

@[simp, grind =] theorem waveNonlocalSystem_snd (h Y Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (waveNonlocalSystem h Y Q).2 p =
      Real.exp (-h p) * (partialZ Y p + partialZ h p * Y p) + partialRho Q p := rfl

/-- **Exact equivalence of Eqs. (26)–(27) with Eqs. (5)–(6)**: under $P = Y e^{-h}$ for $C^1$
fields `h` and `Y` at `p`, `waveNonlocalSystem h Y Q` equals `nonlocalOp h (P, Q)` componentwise. -/
theorem waveNonlocalSystem_eq_nonlocalOp {h Y Q : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hh : ContDiffAt ℝ 1 h p) (hY : ContDiffAt ℝ 1 Y p) :
    (waveNonlocalSystem h Y Q).1 p =
        (nonlocalOp h (fun q ↦ Y q * Real.exp (-h q), Q)).1 p ∧
      (waveNonlocalSystem h Y Q).2 p =
        (nonlocalOp h (fun q ↦ Y q * Real.exp (-h q), Q)).2 p := by
  have hhd := hh.differentiableAt one_ne_zero
  have hYd := hY.differentiableAt one_ne_zero
  have hPr : partialRho (fun q ↦ Y q * Real.exp (-h q)) p =
      (partialRho Y p - Y p * partialRho h p) * Real.exp (-h p) := by
    rw [partialRho_mul hYd hhd.fun_neg.exp, partialRho_exp hhd.fun_neg, partialRho_neg]; ring
  have hPz : partialZ (fun q ↦ Y q * Real.exp (-h q)) p =
      (partialZ Y p - Y p * partialZ h p) * Real.exp (-h p) := by
    rw [partialZ_mul hYd hhd.fun_neg.exp, partialZ_exp hhd.fun_neg, partialZ_neg]; ring
  rw [waveNonlocalSystem_fst, waveNonlocalSystem_snd, nonlocalOp_fst, nonlocalOp_snd, hPr, hPz]
  exact ⟨by ring, by ring⟩

/-- Domain-level equivalence between Eqs. (5)–(6) for `(Y e^{-h}, Q)` and Eqs. (26)–(27) for
`(Y, Q)` on any open set `Ω`. -/
theorem isNonlocalSolOn_iff_waveNonlocalSystem {h Y Q : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hh : ContDiffOn ℝ 1 h Ω) (hY : ContDiffOn ℝ 1 Y Ω) :
    IsNonlocalSolOn h (fun q ↦ Y q * Real.exp (-h q), Q) Ω ↔
      ∀ p ∈ Ω, (waveNonlocalSystem h Y Q).1 p = 0 ∧ (waveNonlocalSystem h Y Q).2 p = 0 := by
  simp only [isNonlocalSolOn_iff]
  refine forall₂_congr fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := waveNonlocalSystem_eq_nonlocalOp (Q := Q)
    (hh.contDiffAt (hΩ.mem_nhds hp)) (hY.contDiffAt (hΩ.mem_nhds hp))
  rw [h1, h2]

/-- **Local rectangular existence for the wave-level conjugate system Eqs. (26)–(27)**: on any open
convex rectangle `I ×ˢ J ⊆ meridionalHalfPlane`, if `h, Y` are $C^2$ and `Y` solves Eq. (1) with
potential `u = fokkerPlanckPotential h`, there exists a $C^2$ conjugate `Q` solving Eqs. (26)–(27)
on `I ×ˢ J`. -/
theorem exists_waveNonlocal_of_isSchrodingerSolOn {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ meridionalHalfPlane) {u h Y : ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (I ×ˢ J)) (hY : ContDiffOn ℝ 2 Y (I ×ˢ J))
    (hu : ∀ p ∈ I ×ˢ J, u p = fokkerPlanckPotential h p)
    (hsol : IsSchrodingerSolOn u Y (I ×ˢ J)) :
    ∃ Q : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Q (I ×ˢ J) ∧
      ∀ p ∈ I ×ˢ J, (waveNonlocalSystem h Y Q).1 p = 0 ∧ (waveNonlocalSystem h Y Q).2 p = 0 := by
  have hIJ : IsOpen (I ×ˢ J) := hI.prod hJ
  let P : ℝ × ℝ → ℝ := fun q ↦ Y q * Real.exp (-h q)
  have hP : ContDiffOn ℝ 2 P (I ×ˢ J) := hY.mul hh.neg.exp
  have hY_eq : EqOn (fun q ↦ P q * Real.exp (h q)) Y (I ×ˢ J) := fun q _ ↦ by
    dsimp only [P]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hFP : IsFokkerPlanckSolOn h P (I ×ˢ J) :=
    (isSchrodingerSolOn_mul_exp_iff hIJ hsub hP hh hu).mp fun p hp ↦
      (schrodingerOp_congr_open hIJ (fun _ _ ↦ rfl) hY_eq hp).trans (hsol p hp)
  obtain ⟨Q, hQ_cd, hQ_nl⟩ := exists_nonlocal_of_isFokkerPlanckSolOn hI hIc hJ hJc hsub hh hP hFP
  exact ⟨Q, hQ_cd, (isNonlocalSolOn_iff_waveNonlocalSystem hIJ (hh.of_le (by norm_num))
    (hY.of_le (by norm_num))).mp hQ_nl⟩

/-- **Derivation of Eq. (25) from Eq. (24) and $Y = P e^h$**: for $C^1$ fields `Y` and `h` at `p`,
multiplying the transformed first component $\tilde{P}$ (Eq. (24)) by $e^{h + s}$ yields
`nonlocalDarbouxWave h V s Y Q p` (Eq. (25)). -/
theorem nonlocalDarbouxWave_eq {h V s Y Q : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hY : ContDiffAt ℝ 1 Y p) (hh : ContDiffAt ℝ 1 h p) :
    (nonlocalDarbouxOp V s (fun q ↦ Y q * Real.exp (-h q), Q)).1 p * Real.exp (h p + s p) =
      nonlocalDarbouxWave h V s Y Q p := by
  have hhd := hh.differentiableAt one_ne_zero
  have hYd := hY.differentiableAt one_ne_zero
  have hPz : partialZ (fun q ↦ Y q * Real.exp (-h q)) p =
      (partialZ Y p - Y p * partialZ h p) * Real.exp (-h p) := by
    rw [partialZ_mul hYd hhd.fun_neg.exp, partialZ_exp hhd.fun_neg, partialZ_neg]; ring
  have hexp_s : Real.exp (-s p) * Real.exp (s p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_h : Real.exp (-h p) * Real.exp (h p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [nonlocalDarbouxOp_fst, nonlocalDarbouxWave_def, hPz, Real.exp_add]
  calc Real.exp (-s p) * (darbouxR1 V s p * (Y p * Real.exp (-h p)) +
          (partialZ Y p - Y p * partialZ h p) * Real.exp (-h p) + darbouxR2 V s p * Q p) *
          (Real.exp (h p) * Real.exp (s p))
      = (Real.exp (-s p) * Real.exp (s p)) *
          ((Real.exp (-h p) * Real.exp (h p)) *
            (partialZ Y p + (darbouxR1 V s p - partialZ h p) * Y p) +
          Real.exp (h p) * darbouxR2 V s p * Q p) := by ring
    _ = partialZ Y p + (darbouxR1 V s p - partialZ h p) * Y p +
          Real.exp (h p) * darbouxR2 V s p * Q p := by rw [hexp_s, hexp_h]; ring

/-- **Schrödinger-level General Nonlocal Darboux Theorem (Eqs. (1), (22)–(27))**:
given $C^4$ functions `h, s` on an open subdomain `Ω ⊆ meridionalHalfPlane` with `darbouxG ≠ 0`
solving Eqs. (22)–(23), and $C^3$ functions `(Y, Q)` solving the wave-level conjugate system
Eqs. (26)–(27) on `Ω`, the transformed wave function
`nonlocalDarbouxWave h (darbouxAuxV h s) s Y Q` (Eq. (25)) solves the stationary axially
symmetric Schrödinger equation Eq. (1) with new potential `fokkerPlanckPotential (h + s)` on `Ω`. -/
theorem isSchrodingerSolOn_nonlocalDarbouxWave {h s Y Q : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hh : ContDiffOn ℝ 4 h Ω) (hs : ContDiffOn ℝ 4 s Ω)
    (hY : ContDiffOn ℝ 3 Y Ω) (hQ : ContDiffOn ℝ 3 Q Ω)
    (hG : ∀ p ∈ Ω, darbouxG (darbouxAuxV h s) s p ≠ 0)
    (hdet : IsDarbouxDetSolOn h s Ω)
    (hsys : ∀ p ∈ Ω, (waveNonlocalSystem h Y Q).1 p = 0 ∧ (waveNonlocalSystem h Y Q).2 p = 0) :
    IsSchrodingerSolOn (fokkerPlanckPotential (fun q ↦ h q + s q))
      (nonlocalDarbouxWave h (darbouxAuxV h s) s Y Q) Ω := by
  let P : ℝ × ℝ → ℝ := fun q ↦ Y q * Real.exp (-h q)
  have hP3 : ContDiffOn ℝ 3 P Ω := hY.mul (hh.of_le (by norm_num)).neg.exp
  have hnonlocal : IsNonlocalSolOn h (P, Q) Ω :=
    (isNonlocalSolOn_iff_waveNonlocalSystem hΩ (hh.of_le (by norm_num))
      (hY.of_le (by norm_num))).mpr hsys
  have hsch := isSchrodingerSolOn_nonlocalDarbouxOp hΩ hΩsub hh hs hP3 hQ hG hdet hnonlocal
  intro p hp
  have heq : EqOn
      (fun q ↦ (nonlocalDarbouxOp (darbouxAuxV h s) s (P, Q)).1 q * Real.exp (h q + s q))
      (nonlocalDarbouxWave h (darbouxAuxV h s) s Y Q) Ω := fun q hq ↦
    nonlocalDarbouxWave_eq ((hY.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq))
      ((hh.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq))
  rw [← schrodingerOp_congr_open hΩ (fun _ _ ↦ rfl) heq hp]
  exact hsch p hp

/-! ### 5. Intended-domain non-vacuity witness on `meridionalHalfPlane` -/

private lemma partialRho_exp_neg_fst (p : ℝ × ℝ) :
    partialRho (fun q : ℝ × ℝ ↦ Real.exp (-q.1)) p = -Real.exp (-p.1) := by
  rw [partialRho_exp (differentiableAt_fst (𝕜 := ℝ)).fun_neg, partialRho_neg, partialRho_fst]; ring

private lemma darbouxAuxV_radialExp_eqOn :
    EqOn (darbouxAuxV (fun q ↦ (1 / 2 : ℝ) * (q.1 - Real.exp (-q.1) - Real.log q.1))
        (fun q ↦ Real.exp (-q.1))) Prod.fst meridionalHalfPlane := fun q _ ↦ by
  rw [darbouxAuxV_def]; ring

/-- **Intended-domain witness for Eqs. (22)–(23) with `darbouxG ≠ 0`**:
on `meridionalHalfPlane`, the pair $h(r, z) = \frac{1}{2}(r - e^{-r} - \ln r)$ and
$s(r, z) = e^{-r}$ satisfies $V(r, z) = r$, $G(r, z) = -e^{-r} \neq 0$,
$R_2(r, z) = -e^{-r} \neq 0$, and solves both determining PDEs Eqs. (22)–(23) identically. -/
theorem isDarbouxDetSolOn_radialExp_witness :
    (∀ p ∈ meridionalHalfPlane,
      darbouxG (darbouxAuxV (fun q ↦ (1 / 2 : ℝ) * (q.1 - Real.exp (-q.1) - Real.log q.1))
        (fun q ↦ Real.exp (-q.1))) (fun q ↦ Real.exp (-q.1)) p = -Real.exp (-p.1)) ∧
    IsDarbouxDetSolOn (fun q ↦ (1 / 2 : ℝ) * (q.1 - Real.exp (-q.1) - Real.log q.1))
      (fun q ↦ Real.exp (-q.1)) meridionalHalfPlane := by
  let h : ℝ × ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * (q.1 - Real.exp (-q.1) - Real.log q.1)
  let s : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-q.1)
  let V : ℝ × ℝ → ℝ := darbouxAuxV h s
  have hVr : ∀ p ∈ meridionalHalfPlane, partialRho V p = 1 := fun p hp ↦ by
    rw [partialRho_congr_open isOpen_meridionalHalfPlane darbouxAuxV_radialExp_eqOn hp,
      partialRho_fst]
  have hVz : ∀ p ∈ meridionalHalfPlane, partialZ V p = 0 := fun p hp ↦ by
    rw [partialZ_congr_open isOpen_meridionalHalfPlane darbouxAuxV_radialExp_eqOn hp, partialZ_fst]
  have hVrr : ∀ p ∈ meridionalHalfPlane, partialRho (partialRho V) p = 0 := fun p hp ↦ by
    rw [partialRho_congr_open isOpen_meridionalHalfPlane hVr hp, partialRho_const]
  have hVrz : ∀ p ∈ meridionalHalfPlane, partialRho (partialZ V) p = 0 := fun p hp ↦ by
    rw [partialRho_congr_open isOpen_meridionalHalfPlane hVz hp, partialRho_const]
  have hVzz : ∀ p ∈ meridionalHalfPlane, partialZ (partialZ V) p = 0 := fun p hp ↦ by
    rw [partialZ_congr_open isOpen_meridionalHalfPlane hVz hp, partialZ_const]
  have hsr : partialRho s = fun q ↦ -Real.exp (-q.1) := funext partialRho_exp_neg_fst
  have hsz : partialZ s = fun _ ↦ 0 :=
    funext fun p ↦ partialZ_comp_fst (fun r ↦ Real.exp (-r)) p
  have hsrr : partialRho (partialRho s) = s := funext fun p ↦ by
    rw [hsr, partialRho_neg, partialRho_exp_neg_fst, neg_neg]
  have hsrz : partialRho (partialZ s) = fun _ ↦ 0 := funext fun _ ↦ by rw [hsz, partialRho_const]
  have hszz : partialZ (partialZ s) = fun _ ↦ 0 := funext fun _ ↦ by rw [hsz, partialZ_const]
  have hG_eq : ∀ p ∈ meridionalHalfPlane, darbouxG V s p = -Real.exp (-p.1) := fun p hp ↦ by
    rw [darbouxG_def, hsr, hsz, hVr p hp, hVz p hp]; ring
  have hH_eq : ∀ p ∈ meridionalHalfPlane, darbouxH V s p = -Real.exp (-p.1) := fun p hp ↦ by
    rw [darbouxH_def, hVzz p hp, hsrr]; dsimp only [s]; ring
  have hT_eq : ∀ p ∈ meridionalHalfPlane, darbouxT V s p = 0 := fun p hp ↦ by
    rw [darbouxT_def, hVrz p hp, hsrz]; ring
  have hGr : ∀ p ∈ meridionalHalfPlane,
      partialRho (darbouxG V s) p = Real.exp (-p.1) := fun p hp ↦ by
    rw [partialRho_congr_open isOpen_meridionalHalfPlane hG_eq hp, partialRho_neg,
      partialRho_exp_neg_fst, neg_neg]
  have hGz : ∀ p ∈ meridionalHalfPlane, partialZ (darbouxG V s) p = 0 := fun p hp ↦ by
    rw [partialZ_congr_open isOpen_meridionalHalfPlane hG_eq hp]
    exact partialZ_comp_fst (fun r ↦ -Real.exp (-r)) p
  have hHr : ∀ p ∈ meridionalHalfPlane,
      partialRho (darbouxH V s) p = Real.exp (-p.1) := fun p hp ↦ by
    rw [partialRho_congr_open isOpen_meridionalHalfPlane hH_eq hp, partialRho_neg,
      partialRho_exp_neg_fst, neg_neg]
  have hHz : ∀ p ∈ meridionalHalfPlane, partialZ (darbouxH V s) p = 0 := fun p hp ↦ by
    rw [partialZ_congr_open isOpen_meridionalHalfPlane hH_eq hp]
    exact partialZ_comp_fst (fun r ↦ -Real.exp (-r)) p
  have hTr : ∀ p ∈ meridionalHalfPlane, partialRho (darbouxT V s) p = 0 := fun p hp ↦ by
    rw [partialRho_congr_open isOpen_meridionalHalfPlane hT_eq hp, partialRho_const]
  have hTz : ∀ p ∈ meridionalHalfPlane, partialZ (darbouxT V s) p = 0 := fun p hp ↦ by
    rw [partialZ_congr_open isOpen_meridionalHalfPlane hT_eq hp, partialZ_const]
  refine ⟨hG_eq, fun p hp ↦ ?_⟩
  rw [darbouxDetEq1_def, darbouxDetEq2_def, hG_eq p hp, hH_eq p hp, hT_eq p hp,
    hGr p hp, hGz p hp, hHr p hp, hHz p hp, hTr p hp, hTz p hp,
    hVr p hp, hVz p hp, hVrr p hp, hVrz p hp, hVzz p hp, hsrr, hsrz, hszz, hsr, hsz]
  dsimp only [s]; exact ⟨by ring, by ring⟩

/-- **End-to-end non-vacuity witness for `isSchrodingerSolOn_nonlocalDarbouxWave`**:
applying `isSchrodingerSolOn_nonlocalDarbouxWave` to the radial exponential witness
$h(r, z) = \frac{1}{2}(r - e^{-r} - \ln r)$, $s(r, z) = e^{-r}$ with seed wave
$Y = \mathrm{seedWave}\ h$ and constant conjugate $Q = 1$ produces a nonvanishing Schrödinger
solution $\tilde{Y}(r, z) = -e^{h(r, z) - r}$ for the transformed potential
`fokkerPlanckPotential (h + s)` everywhere on `meridionalHalfPlane`. -/
theorem isSchrodingerSolOn_radialExp_witness :
    IsSchrodingerSolOn
      (fokkerPlanckPotential (fun q ↦
        (1 / 2 : ℝ) * (q.1 - Real.exp (-q.1) - Real.log q.1) + Real.exp (-q.1)))
      (nonlocalDarbouxWave
        (fun q ↦ (1 / 2 : ℝ) * (q.1 - Real.exp (-q.1) - Real.log q.1))
        (darbouxAuxV (fun q ↦ (1 / 2 : ℝ) * (q.1 - Real.exp (-q.1) - Real.log q.1))
          (fun q ↦ Real.exp (-q.1)))
        (fun q ↦ Real.exp (-q.1))
        (seedWave (fun q ↦ (1 / 2 : ℝ) * (q.1 - Real.exp (-q.1) - Real.log q.1)))
        (fun _ ↦ 1))
      meridionalHalfPlane := by
  let h : ℝ × ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * (q.1 - Real.exp (-q.1) - Real.log q.1)
  let s : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-q.1)
  let Y : ℝ × ℝ → ℝ := seedWave h
  have hh4 : ContDiffOn ℝ 4 h meridionalHalfPlane := fun p hp ↦ by
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    exact (contDiffAt_const.mul ((contDiffAt_fst.sub contDiffAt_fst.neg.exp).sub
      ((Real.contDiffAt_log.mpr hp1.ne').comp p contDiffAt_fst))).contDiffWithinAt
  have hs4 : ContDiffOn ℝ 4 s meridionalHalfPlane := fun _ _ ↦
    contDiffAt_fst.neg.exp.contDiffWithinAt
  have hY3 : ContDiffOn ℝ 3 Y meridionalHalfPlane := fun p hp ↦ by
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    exact ((contDiffAt_const.div contDiffAt_fst hp1.ne').mul
      ((hh4.of_le (by norm_num)).contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)).neg.exp
      ).contDiffWithinAt
  obtain ⟨hG_eq, hdet⟩ := isDarbouxDetSolOn_radialExp_witness
  have hG : ∀ p ∈ meridionalHalfPlane, darbouxG (darbouxAuxV h s) s p ≠ 0 := fun p hp ↦ by
    rw [hG_eq p hp]; exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  have hsys : ∀ p ∈ meridionalHalfPlane,
      (waveNonlocalSystem h Y (fun _ ↦ 1)).1 p = 0 ∧
        (waveNonlocalSystem h Y (fun _ ↦ 1)).2 p = 0 := by
    intro p hp
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    have hhd := (hh4.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt
      (by norm_num)
    have hinv_r : partialRho (fun q : ℝ × ℝ ↦ 1 / q.1) p = -1 / p.1 ^ 2 := by
      rw [partialRho_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne',
        partialRho_const, partialRho_fst]; ring
    have hYr : partialRho Y p = (-1 / p.1 ^ 2 - (1 / p.1) * partialRho h p) * Real.exp (-h p) := by
      rw [show Y = fun q ↦ (1 / q.1) * Real.exp (-h q) from rfl,
        partialRho_mul (diff_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne')
          hhd.fun_neg.exp, hinv_r, partialRho_exp hhd.fun_neg, partialRho_neg]; ring
    have hhz : partialZ h p = 0 :=
      partialZ_comp_fst (fun r ↦ (1 / 2 : ℝ) * (r - Real.exp (-r) - Real.log r)) p
    have hYz : partialZ Y p = 0 :=
      partialZ_comp_fst
        (fun r ↦ (1 / r) * Real.exp (-((1 / 2 : ℝ) * (r - Real.exp (-r) - Real.log r)))) p
    rw [waveNonlocalSystem_fst, waveNonlocalSystem_snd, hYr, hYz, hhz,
      partialRho_const, partialZ_const]
    dsimp only [Y]; rw [seedWave_def]
    constructor
    · field_simp [hp1.ne']; ring
    · ring
  exact isSchrodingerSolOn_nonlocalDarbouxWave isOpen_meridionalHalfPlane Subset.rfl
    hh4 hs4 hY3 contDiffOn_const hG hdet hsys

end Papers.arxiv_2101_10654
