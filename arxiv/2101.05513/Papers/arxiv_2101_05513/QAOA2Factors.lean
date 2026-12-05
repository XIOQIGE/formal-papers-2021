module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05513.QAOA2Engine

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Ring

/-!
# Local Two-Qubit Factors and Finite-Sum Reductions for QAOA$_2$ (`arXiv:2101.05513`)

This module defines the dephased local two-qubit operators appearing after crossover elimination
in Terms $B_1$ and $E$ of Appendix B (`\label{sec:proofqaoa2formula}`) of `arXiv:2101.05513`,
proves their exact trace decompositions (`gFactor_decomp`, `trace_initialState_fvFactor`,
`trace_initialState_exp_zz_sigmaY_sigmaY`), and establishes the 4-term and 16-term Boolean sum
reductions to `qaoa2Alpha` and `qaoa2Kappa`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

section LocalFactors

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sign selector for the expansion of $e^{\pm i \beta_1 \sigma_u^x}$:
`false ↦ +1`, `true ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then -1 else 1

/-- Pauli-$X$ selector corresponding to `boolSign`: `false ↦ 1`, `true ↦ sigmaX u`. -/
def xSignOp (u : V) (b : Bool) : Matrix (V → Bool) (V → Bool) ℂ :=
  if b then sigmaX u else 1

@[simp] theorem xSignOp_false (u : V) : xSignOp u false = 1 := by rfl

@[simp] theorem xSignOp_true (u : V) : xSignOp u true = sigmaX u := by rfl

/-- Left coefficient in $e^{i \beta_1 \sigma_u^x} = \cos\beta_1 \cdot I + i \sin\beta_1 \sigma_u^x$.
-/
def xExpCoeffL (β₁ : ℝ) (b : Bool) : ℂ :=
  if b then Complex.I * (Real.sin β₁ : ℂ) else (Real.cos β₁ : ℂ)

/-- Right coefficient in
$e^{-i \beta_1 \sigma_u^x} = \cos\beta_1 \cdot I - i \sin\beta_1 \sigma_u^x$. -/
def xExpCoeffR (β₁ : ℝ) (b : Bool) : ℂ :=
  if b then -(Complex.I * (Real.sin β₁ : ℂ)) else (Real.cos β₁ : ℂ)

theorem exp_I_sigmaX_eq_sum_bool (u : V) (β₁ : ℝ) :
    NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX u) =
      ∑ b : Bool, xExpCoeffL β₁ b • xSignOp u b := by
  rw [exp_I_mul_involution (sigmaX_mul_self u), Fintype.sum_bool]
  simp [xExpCoeffL, xSignOp, add_comm]

theorem exp_neg_I_sigmaX_eq_sum_bool (u : V) (β₁ : ℝ) :
    NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX u) =
      ∑ b : Bool, xExpCoeffR β₁ b • xSignOp u b := by
  rw [exp_neg_I_mul_involution (sigmaX_mul_self u), Fintype.sum_bool]
  simp [xExpCoeffR, xSignOp, sub_eq_add_neg, add_comm]

theorem trace_initialState_mul_xSignOp_left (u : V) (b : Bool)
    (M : Matrix (V → Bool) (V → Bool) ℂ) :
    (initialState V * (xSignOp u b * M)).trace = (initialState V * M).trace := by
  cases b
  · simp [xSignOp]
  · simp only [xSignOp, ↓reduceIte, trace_initialState_mul_sigmaX_left]

theorem trace_initialState_mul_xSignOp_right (u : V) (b : Bool)
    (M : Matrix (V → Bool) (V → Bool) ℂ) :
    (initialState V * (M * xSignOp u b)).trace = (initialState V * M).trace := by
  cases b
  · simp [xSignOp]
  · simp only [xSignOp, ↓reduceIte, trace_initialState_mul_sigmaX_right]

theorem zzExpProd_mul_xSignOp_of_anticommute {u : V} {F : Finset (Sym2 V)}
    (hanti : ∀ e ∈ F, zzOpSym2 e * sigmaX u = -(sigmaX u * zzOpSym2 e))
    (θ : ℝ) (b : Bool) :
    zzExpProd F θ * xSignOp u b = xSignOp u b * zzExpProd F (boolSign b * θ) := by
  cases b
  · simp [xSignOp, boolSign]
  · simp only [xSignOp, boolSign, ite_true, neg_one_mul]
    have h := (mul_zzExpProd_of_anticommute hanti (-θ)).symm
    rw [neg_neg] at h
    exact h

theorem xSignOp_mul_zzExpProd_of_anticommute {u : V} {F : Finset (Sym2 V)}
    (hanti : ∀ e ∈ F, zzOpSym2 e * sigmaX u = -(sigmaX u * zzOpSym2 e))
    (θ : ℝ) (b : Bool) :
    xSignOp u b * zzExpProd F θ = zzExpProd F (boolSign b * θ) * xSignOp u b := by
  cases b
  · simp [xSignOp, boolSign]
  · simp only [xSignOp, boolSign, ite_true, neg_one_mul]
    exact mul_zzExpProd_of_anticommute hanti θ

/-- Dephased mixing exponential on qubit `j`:
$\widetilde{E}_j = \cos(2\beta_1) I + i \sin(2\beta_1)\cos^{D-1}(\gamma_1) \sigma_j^x$. -/
def tildeXExp (j : V) (β₁ γ₁ : ℝ) (D : ℕ) : Matrix (V → Bool) (V → Bool) ℂ :=
  (Real.cos (2 * β₁) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
    (Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1)) • sigmaX j

theorem actsOn_tildeXExp (j : V) (β₁ γ₁ : ℝ) (D : ℕ) :
    ActsOn ({j} : Finset V) (tildeXExp j β₁ γ₁ D) :=
  ((actsOn_one.mono (Finset.empty_subset _)).smul _).add ((actsOn_sigmaX j).smul _)

theorem dephaseOp_iterate_exp_two_beta (j : V) (β₁ γ₁ : ℝ) (D : ℕ) :
    (dephaseOp j γ₁)^[D - 1] (NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX j)) =
      tildeXExp j β₁ γ₁ D :=
  dephaseOp_iterate_exp_I_sigmaX j γ₁ (2 * β₁) (D - 1)

theorem sigmaZ_conj_tildeXExp (j : V) (β₁ γ₁ : ℝ) (D : ℕ) :
    sigmaZ j * tildeXExp j β₁ γ₁ D * sigmaZ j =
      (Real.cos (2 * β₁) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
        (Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1)) • sigmaX j := by
  unfold tildeXExp
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_one, sigmaZ_mul_self, sigmaZ_mul_sigmaX_self, Matrix.neg_mul, Matrix.mul_assoc,
    sigmaZ_mul_self, mul_one, smul_neg, ← sub_eq_add_neg]

theorem trace_initialState_tildeXExp (j : V) (β₁ γ₁ : ℝ) (D : ℕ) :
    (initialState V * tildeXExp j β₁ γ₁ D).trace =
      (Real.cos (2 * β₁) : ℂ) +
        Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1) := by
  unfold tildeXExp
  rw [mul_add, mul_smul_comm, mul_smul_comm, trace_add, trace_smul, trace_smul,
    trace_initialState_one, trace_initialState_sigmaX]
  simp only [smul_eq_mul, mul_one]

theorem trace_initialState_sigmaZ_conj_tildeXExp (j : V) (β₁ γ₁ : ℝ) (D : ℕ) :
    (initialState V * (sigmaZ j * tildeXExp j β₁ γ₁ D * sigmaZ j)).trace =
      (Real.cos (2 * β₁) : ℂ) -
        Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1) := by
  rw [sigmaZ_conj_tildeXExp, mul_sub, mul_smul_comm, mul_smul_comm, trace_sub, trace_smul,
    trace_smul, trace_initialState_one, trace_initialState_sigmaX]
  simp only [smul_eq_mul, mul_one]

theorem trace_initialState_tildeXExp_mul_sigmaZ (j : V) (β₁ γ₁ : ℝ) (D : ℕ) :
    (initialState V * (tildeXExp j β₁ γ₁ D * sigmaZ j)).trace = 0 := by
  unfold tildeXExp
  simp only [add_mul, smul_mul_assoc, one_mul, mul_add, mul_smul_comm, trace_add, trace_smul,
    trace_initialState_sigmaZ, trace_initialState_mul_sigmaX_left, smul_zero, add_zero]

theorem trace_initialState_sigmaZ_mul_tildeXExp (j : V) (β₁ γ₁ : ℝ) (D : ℕ) :
    (initialState V * (sigmaZ j * tildeXExp j β₁ γ₁ D)).trace = 0 := by
  unfold tildeXExp
  simp only [mul_add, mul_smul_comm, mul_one, trace_add, trace_smul,
    trace_initialState_sigmaZ, trace_initialState_mul_sigmaX_right, smul_zero, add_zero]

/-- Two-qubit factor $M_w = e^{i\beta_1 \sigma_w^x} e^{-i\gamma_2 \sigma_u^z \sigma_w^z}
e^{-i\beta_1 \sigma_w^x} = \cos\gamma_2 I - i\sin\gamma_2 e^{2i\beta_1 \sigma_w^x}
\sigma_u^z \sigma_w^z$. -/
def mFactor (u w : V) (β₁ γ₂ : ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  (Real.cos γ₂ : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
    (Complex.I * (Real.sin γ₂ : ℂ)) •
      (NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX w) * (sigmaZ u * sigmaZ w))

/-- Dephased two-qubit factor
$\widetilde{M}_w = \cos\gamma_2 I - i\sin\gamma_2 \widetilde{E}_w \sigma_u^z \sigma_w^z$. -/
def mTildeFactor (u w : V) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) : Matrix (V → Bool) (V → Bool) ℂ :=
  (Real.cos γ₂ : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
    (Complex.I * (Real.sin γ₂ : ℂ)) • (tildeXExp w β₁ γ₁ D * (sigmaZ u * sigmaZ w))

theorem mTildeFactor_eq (u w : V) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    mTildeFactor u w β₁ γ₁ γ₂ D =
      (Real.cos γ₂ : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
        (Complex.I * (Real.sin γ₂ : ℂ)) • (tildeXExp w β₁ γ₁ D * (sigmaZ u * sigmaZ w)) := by rfl

theorem exp_sigmaX_conj_exp_zz {u w : V} (huw : u ≠ w) (β₁ γ₂ : ℝ) :
    NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX w) *
        NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ w)) *
        NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX w) =
      mFactor u w β₁ γ₂ := by
  unfold mFactor
  rw [exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u w)]
  have hneg : (-Complex.I * (β₁ : ℂ)) • sigmaX w = -((Complex.I * (β₁ : ℂ)) • sigmaX w) := by
    rw [← neg_smul]; congr 1; ring
  have hanti : sigmaX w * (sigmaZ u * sigmaZ w) = -((sigmaZ u * sigmaZ w) * sigmaX w) := by
    calc
      sigmaX w * (sigmaZ u * sigmaZ w) = (sigmaX w * sigmaZ u) * sigmaZ w := by
        simp only [Matrix.mul_assoc]
      _ = (sigmaZ u * sigmaX w) * sigmaZ w := by rw [sigmaX_mul_sigmaZ_of_ne huw.symm]
      _ = sigmaZ u * (sigmaX w * sigmaZ w) := by simp only [Matrix.mul_assoc]
      _ = sigmaZ u * (-(sigmaZ w * sigmaX w)) := by rw [sigmaZ_mul_sigmaX_self, neg_neg]
      _ = -((sigmaZ u * sigmaZ w) * sigmaX w) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one,
    hneg, exp_mul_exp_neg, ← hneg, exp_conj_of_anticommute (sigmaX_mul_self w) hanti β₁]

theorem dephaseOp_iterate_mFactor (u w : V) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    (dephaseOp w γ₁)^[D - 1] (mFactor u w β₁ γ₂) = mTildeFactor u w β₁ γ₁ γ₂ D := by
  unfold mFactor mTildeFactor
  rw [sub_eq_add_neg, dephaseOp_iterate_add, ← neg_smul, dephaseOp_iterate_smul,
    dephaseOp_iterate_smul, dephaseOp_iterate_of_commute (Commute.one_right _)]
  have hcommZ : Commute (sigmaZ w) (sigmaZ u * sigmaZ w) :=
    (show Commute (sigmaZ w) (sigmaZ u) from sigmaZ_comm w u).mul_right (Commute.refl _)
  rw [dephaseOp_iterate_mul_of_commute_right hcommZ, dephaseOp_iterate_exp_two_beta,
    neg_smul, ← sub_eq_add_neg]

theorem actsOn_mFactor (u w : V) (β₁ γ₂ : ℝ) :
    ActsOn ({u, w} : Finset V) (mFactor u w β₁ γ₂) := by
  unfold mFactor
  have hu : ({u} : Finset V) ⊆ {u, w} := Finset.singleton_subset_iff.mpr (by simp)
  have hw : ({w} : Finset V) ⊆ {u, w} := Finset.singleton_subset_iff.mpr (by simp)
  exact ((actsOn_one.mono (Finset.empty_subset _)).smul _).sub
    ((((actsOn_exp_I_sigmaX w (2 * β₁)).mono hw).mul
      (((actsOn_sigmaZ u).mono hu).mul ((actsOn_sigmaZ w).mono hw))).smul _)

theorem actsOn_mTildeFactor (u w : V) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    ActsOn ({u, w} : Finset V) (mTildeFactor u w β₁ γ₁ γ₂ D) := by
  unfold mTildeFactor
  have hu : ({u} : Finset V) ⊆ {u, w} := Finset.singleton_subset_iff.mpr (by simp)
  have hw : ({w} : Finset V) ⊆ {u, w} := Finset.singleton_subset_iff.mpr (by simp)
  exact ((actsOn_one.mono (Finset.empty_subset _)).smul _).sub
    ((((actsOn_tildeXExp w β₁ γ₁ D).mono hw).mul
      (((actsOn_sigmaZ u).mono hu).mul ((actsOn_sigmaZ w).mono hw))).smul _)

theorem commute_mFactor {u w₁ w₂ : V} (h₁ : u ≠ w₁) (h₂ : u ≠ w₂) (h₁₂ : w₁ ≠ w₂) (β₁ γ₂ : ℝ) :
    Commute (mFactor u w₁ β₁ γ₂) (mFactor u w₂ β₁ γ₂) := by
  unfold mFactor
  have hact1 : ActsOn ({w₁} : Finset V)
      (NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX w₁) * sigmaZ w₁) :=
    (actsOn_exp_I_sigmaX w₁ (2 * β₁)).mul (actsOn_sigmaZ w₁)
  have hact2 : ActsOn ({w₂} : Finset V)
      (NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX w₂) * sigmaZ w₂) :=
    (actsOn_exp_I_sigmaX w₂ (2 * β₁)).mul (actsOn_sigmaZ w₂)
  have hcomm12 := hact1.commute_of_disjoint (Finset.disjoint_singleton.mpr h₁₂) hact2
  have hZ1 := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₁) hact1
  have hZ2 := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₂) hact2
  have hrew1 : NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX w₁) *
      (sigmaZ u * sigmaZ w₁) =
      (NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX w₁) * sigmaZ w₁) * sigmaZ u := by
    have h := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₁)
      (actsOn_exp_I_sigmaX w₁ (2 * β₁))
    rw [← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, hZ1.eq]
  have hrew2 : NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX w₂) *
      (sigmaZ u * sigmaZ w₂) =
      (NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX w₂) * sigmaZ w₂) * sigmaZ u := by
    have h := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₂)
      (actsOn_exp_I_sigmaX w₂ (2 * β₁))
    rw [← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, hZ2.eq]
  rw [hrew1, hrew2]
  have hmain : Commute
      ((NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX w₁) * sigmaZ w₁) * sigmaZ u)
      ((NormedSpace.exp ((Complex.I * ((2 * β₁ : ℝ) : ℂ)) • sigmaX w₂) * sigmaZ w₂) * sigmaZ u) :=
    (hcomm12.mul_left hZ2).mul_right (hZ1.symm.mul_left (Commute.refl _))
  exact ((Commute.one_left _).smul_left _).sub_left ((((Commute.one_right _).smul_right _).sub_right
    (hmain.smul_right _)).smul_left _)

theorem commute_mTildeFactor {u w₁ w₂ : V} (h₁ : u ≠ w₁) (h₂ : u ≠ w₂) (h₁₂ : w₁ ≠ w₂)
    (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    Commute (mTildeFactor u w₁ β₁ γ₁ γ₂ D) (mTildeFactor u w₂ β₁ γ₁ γ₂ D) := by
  unfold mTildeFactor
  have hact1 : ActsOn ({w₁} : Finset V) (tildeXExp w₁ β₁ γ₁ D * sigmaZ w₁) :=
    (actsOn_tildeXExp w₁ β₁ γ₁ D).mul (actsOn_sigmaZ w₁)
  have hact2 : ActsOn ({w₂} : Finset V) (tildeXExp w₂ β₁ γ₁ D * sigmaZ w₂) :=
    (actsOn_tildeXExp w₂ β₁ γ₁ D).mul (actsOn_sigmaZ w₂)
  have hcomm12 := hact1.commute_of_disjoint (Finset.disjoint_singleton.mpr h₁₂) hact2
  have hZ1 := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₁) hact1
  have hZ2 := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₂) hact2
  have hrew1 : tildeXExp w₁ β₁ γ₁ D * (sigmaZ u * sigmaZ w₁) =
      (tildeXExp w₁ β₁ γ₁ D * sigmaZ w₁) * sigmaZ u := by
    have h := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₁)
      (actsOn_tildeXExp w₁ β₁ γ₁ D)
    rw [← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, hZ1.eq]
  have hrew2 : tildeXExp w₂ β₁ γ₁ D * (sigmaZ u * sigmaZ w₂) =
      (tildeXExp w₂ β₁ γ₁ D * sigmaZ w₂) * sigmaZ u := by
    have h := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₂)
      (actsOn_tildeXExp w₂ β₁ γ₁ D)
    rw [← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, hZ2.eq]
  rw [hrew1, hrew2]
  have hmain : Commute ((tildeXExp w₁ β₁ γ₁ D * sigmaZ w₁) * sigmaZ u)
      ((tildeXExp w₂ β₁ γ₁ D * sigmaZ w₂) * sigmaZ u) :=
    (hcomm12.mul_left hZ2).mul_right (hZ1.symm.mul_left (Commute.refl _))
  exact ((Commute.one_left _).smul_left _).sub_left ((((Commute.one_right _).smul_right _).sub_right
    (hmain.smul_right _)).smul_left _)

/-- Dressed two-qubit factor
$G_w(b_1, b_2) = e^{-i s_1 \frac{\gamma_1}{2}\sigma_u^z \sigma_w^z} \widetilde{M}_w
e^{-i s_2 \frac{\gamma_1}{2}\sigma_u^z \sigma_w^z}$ for `b₁ b₂ : Bool`. -/
def gFactor (u w : V) (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * ((boolSign b₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ w)) *
    mTildeFactor u w β₁ γ₁ γ₂ D *
    NormedSpace.exp ((-Complex.I * ((boolSign b₂ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ w))

theorem gFactor_eq (u w : V) (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    gFactor u w b₁ b₂ β₁ γ₁ γ₂ D =
      NormedSpace.exp ((-Complex.I * ((boolSign b₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ w)) *
        mTildeFactor u w β₁ γ₁ γ₂ D *
        NormedSpace.exp
          ((-Complex.I * ((boolSign b₂ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ w)) := by rfl

/-- Scalar weight $\mathrm{Tr}(\rho_0 A_w(b_1, b_2))$ of a single outer-neighbor factor. -/
def gWeight (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) : ℂ :=
  let m : ℂ := Real.cos γ₂
  let n : ℂ := Real.sin γ₂
  let r : ℂ := Real.cos (2 * β₁)
  let t : ℂ := Real.sin (2 * β₁)
  let y : ℂ := Real.cos γ₁
  let p : ℂ := Real.cos (γ₁ / 2)
  let q : ℂ := Real.sin (γ₁ / 2)
  let s₁ : ℂ := boolSign b₁
  let s₂ : ℂ := boolSign b₂
  m * p ^ 2 - s₂ * n * p * q * (r + Complex.I * t * y ^ (D - 1)) -
    s₁ * s₂ * m * q ^ 2 - s₁ * n * p * q * (r - Complex.I * t * y ^ (D - 1))

private lemma cos_boolSign_mul (b : Bool) (θ : ℝ) :
    Real.cos (boolSign b * θ) = Real.cos θ := by
  cases b <;> simp [boolSign]

private lemma sin_boolSign_mul (b : Bool) (θ : ℝ) :
    Real.sin (boolSign b * θ) = boolSign b * Real.sin θ := by
  cases b <;> simp [boolSign]

/-- Exact decomposition $G_w(b_1, b_2) = A_w + B_w \sigma_u^z$ with `A_w, B_w` acting on `{w}`,
$\mathrm{Tr}(\rho_0 A_w) = \mathrm{gWeight}$, and $\mathrm{Tr}(\rho_0 B_w) = 0$. -/
theorem gFactor_decomp {u w : V} (huw : u ≠ w) (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    ∃ A B : Matrix (V → Bool) (V → Bool) ℂ,
      gFactor u w b₁ b₂ β₁ γ₁ γ₂ D = A + B * sigmaZ u ∧
      ActsOn ({w} : Finset V) A ∧
      ActsOn ({w} : Finset V) B ∧
      (initialState V * A).trace = gWeight b₁ b₂ β₁ γ₁ γ₂ D ∧
      (initialState V * B).trace = 0 := by
  set p : ℂ := (Real.cos (γ₁ / 2) : ℂ)
  set q : ℂ := (Real.sin (γ₁ / 2) : ℂ)
  set m : ℂ := (Real.cos γ₂ : ℂ)
  set n : ℂ := (Real.sin γ₂ : ℂ)
  set s₁ : ℂ := (boolSign b₁ : ℂ)
  set s₂ : ℂ := (boolSign b₂ : ℂ)
  set E := tildeXExp w β₁ γ₁ D
  let A : Matrix (V → Bool) (V → Bool) ℂ :=
    (m * p ^ 2 - s₁ * s₂ * m * q ^ 2) • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
      (s₂ * n * p * q) • E - (s₁ * n * p * q) • (sigmaZ w * E * sigmaZ w)
  let B : Matrix (V → Bool) (V → Bool) ℂ :=
    (-(Complex.I * m * p * q * (s₁ + s₂))) • sigmaZ w -
      (Complex.I * n * p ^ 2) • (E * sigmaZ w) +
      (Complex.I * s₁ * s₂ * n * q ^ 2) • (sigmaZ w * E)
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · unfold gFactor mTildeFactor
    rw [exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u w),
      exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u w),
      cos_boolSign_mul, cos_boolSign_mul, sin_boolSign_mul, sin_boolSign_mul,
      Complex.ofReal_mul, Complex.ofReal_mul]
    change (p • 1 - (Complex.I * (s₁ * q)) • (sigmaZ u * sigmaZ w)) *
        (m • 1 - (Complex.I * n) • (E * (sigmaZ u * sigmaZ w))) *
        (p • 1 - (Complex.I * (s₂ * q)) • (sigmaZ u * sigmaZ w)) = A + B * sigmaZ u
    have hZuE : Commute (sigmaZ u) E :=
      (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr huw)
        (actsOn_tildeXExp w β₁ γ₁ D)
    have hZuZw : sigmaZ u * sigmaZ w = sigmaZ w * sigmaZ u := sigmaZ_comm u w
    have h1 : E * (sigmaZ u * sigmaZ w) = (E * sigmaZ w) * sigmaZ u := by
      rw [← Matrix.mul_assoc, ← hZuE.eq, Matrix.mul_assoc]
      exact (hZuE.mul_right (show Commute (sigmaZ u) (sigmaZ w) from hZuZw)).eq
    have h2 : (sigmaZ u * sigmaZ w) * (E * (sigmaZ u * sigmaZ w)) = sigmaZ w * E * sigmaZ w := by
      calc
        (sigmaZ u * sigmaZ w) * (E * (sigmaZ u * sigmaZ w))
            = (sigmaZ w * sigmaZ u) * (E * (sigmaZ u * sigmaZ w)) := by rw [← hZuZw]
        _ = sigmaZ w * (sigmaZ u * E) * sigmaZ u * sigmaZ w := by simp only [Matrix.mul_assoc]
        _ = sigmaZ w * (E * sigmaZ u) * sigmaZ u * sigmaZ w := by rw [hZuE.eq]
        _ = sigmaZ w * E * (sigmaZ u * sigmaZ u) * sigmaZ w := by simp only [Matrix.mul_assoc]
        _ = sigmaZ w * E * sigmaZ w := by rw [sigmaZ_mul_self, mul_one]
    have h3 : (E * (sigmaZ u * sigmaZ w)) * (sigmaZ u * sigmaZ w) = E := by
      rw [Matrix.mul_assoc, sigmaZ_mul_sigmaZ_mul_self, mul_one]
    have h4 : (sigmaZ w * E * sigmaZ w) * (sigmaZ u * sigmaZ w) = (sigmaZ w * E) * sigmaZ u := by
      calc
        sigmaZ w * E * sigmaZ w * (sigmaZ u * sigmaZ w)
            = sigmaZ w * E * (sigmaZ w * sigmaZ w) * sigmaZ u := by
                rw [hZuZw]; simp only [Matrix.mul_assoc]
        _ = (sigmaZ w * E) * sigmaZ u := by rw [sigmaZ_mul_self, mul_one]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hI3 : Complex.I * Complex.I * Complex.I = -Complex.I := by rw [hI2]; ring
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
      mul_one, sigmaZ_mul_sigmaZ_mul_self, h2, h3, h4]
    rw [h1, hZuZw]
    simp only [A, B, sub_mul, add_mul, smul_mul_assoc, sub_smul, neg_smul,
      Matrix.neg_mul]
    have hc1 : p * (m * p) = m * p ^ 2 := by ring
    have hc2 : Complex.I * (s₂ * q) * (m * (Complex.I * (s₁ * q))) = -(s₁ * s₂ * m * q ^ 2) := by
      calc
        Complex.I * (s₂ * q) * (m * (Complex.I * (s₁ * q)))
            = (Complex.I * Complex.I) * (s₁ * s₂ * m * q ^ 2) := by ring
        _ = -(s₁ * s₂ * m * q ^ 2) := by rw [hI2]; ring
    have hc3 : Complex.I * (s₂ * q) * (Complex.I * n * p) = -(s₂ * n * p * q) := by
      calc
        Complex.I * (s₂ * q) * (Complex.I * n * p)
            = (Complex.I * Complex.I) * (s₂ * n * p * q) := by ring
        _ = -(s₂ * n * p * q) := by rw [hI2]; ring
    have hc4 : p * (Complex.I * n * (Complex.I * (s₁ * q))) = -(s₁ * n * p * q) := by
      calc
        p * (Complex.I * n * (Complex.I * (s₁ * q)))
            = (Complex.I * Complex.I) * (s₁ * n * p * q) := by ring
        _ = -(s₁ * n * p * q) := by rw [hI2]; ring
    have hc5 : p * (m * (Complex.I * (s₁ * q))) + Complex.I * (s₂ * q) * (m * p) =
        Complex.I * m * p * q * (s₁ + s₂) := by ring
    have hc6 : p * (Complex.I * n * p) = Complex.I * n * p ^ 2 := by ring
    have hc7 : Complex.I * (s₂ * q) * (Complex.I * n * (Complex.I * (s₁ * q))) =
        -(Complex.I * s₁ * s₂ * n * q ^ 2) := by
      calc
        Complex.I * (s₂ * q) * (Complex.I * n * (Complex.I * (s₁ * q)))
            = (Complex.I * Complex.I * Complex.I) * (s₁ * s₂ * n * q ^ 2) := by ring
        _ = -(Complex.I * s₁ * s₂ * n * q ^ 2) := by rw [hI3]; ring
    rw [hc1, hc2, hc3, hc4, hc6, hc7]
    have hZw_comb : -((p * (m * (Complex.I * (s₁ * q)))) • (sigmaZ w * sigmaZ u)) -
        (Complex.I * (s₂ * q) * (m * p)) • (sigmaZ w * sigmaZ u) =
        -((Complex.I * m * p * q * (s₁ + s₂)) • (sigmaZ w * sigmaZ u)) := by
      rw [← hc5, add_smul]; abel
    have hmul_neg1 : -(s₁ * s₂ * m * q ^ 2) • (1 : Matrix (V → Bool) (V → Bool) ℂ) =
        -((s₁ * s₂ * m * q ^ 2) • (1 : Matrix (V → Bool) (V → Bool) ℂ)) := neg_smul _ _
    have hmul_neg2 : -(s₂ * n * p * q) • E = -((s₂ * n * p * q) • E) := neg_smul _ _
    have hmul_neg3 : -(s₁ * n * p * q) • (sigmaZ w * E * sigmaZ w) =
        -((s₁ * n * p * q) • (sigmaZ w * E * sigmaZ w)) := neg_smul _ _
    have hmul_neg4 : -(Complex.I * s₁ * s₂ * n * q ^ 2) • (sigmaZ w * E * sigmaZ u) =
        -((Complex.I * s₁ * s₂ * n * q ^ 2) • (sigmaZ w * E * sigmaZ u)) := neg_smul _ _
    rw [hmul_neg1, hmul_neg2, hmul_neg3, hmul_neg4]
    calc
      (m * p ^ 2) • 1 - (p * (m * (Complex.I * (s₁ * q)))) • (sigmaZ w * sigmaZ u) -
          ((Complex.I * n * p ^ 2) • (E * sigmaZ w * sigmaZ u) -
            -((s₁ * n * p * q) • (sigmaZ w * E * sigmaZ w))) -
          ((Complex.I * (s₂ * q) * (m * p)) • (sigmaZ w * sigmaZ u) -
              -((s₁ * s₂ * m * q ^ 2) • 1) -
            (-((s₂ * n * p * q) • E) -
              -((Complex.I * s₁ * s₂ * n * q ^ 2) • (sigmaZ w * E * sigmaZ u))))
          = (m * p ^ 2) • 1 - (s₁ * s₂ * m * q ^ 2) • 1 - (s₂ * n * p * q) • E -
              (s₁ * n * p * q) • (sigmaZ w * E * sigmaZ w) +
              (-((p * (m * (Complex.I * (s₁ * q)))) • (sigmaZ w * sigmaZ u)) -
                (Complex.I * (s₂ * q) * (m * p)) • (sigmaZ w * sigmaZ u)) -
              (Complex.I * n * p ^ 2) • (E * sigmaZ w * sigmaZ u) +
              (Complex.I * s₁ * s₂ * n * q ^ 2) • (sigmaZ w * E * sigmaZ u) := by abel
      _ = _ := by rw [hZw_comb]; abel
  · have hE := actsOn_tildeXExp w β₁ γ₁ D
    have hZ := actsOn_sigmaZ w
    exact (((actsOn_one.mono (Finset.empty_subset _)).smul _).sub (hE.smul _)).sub
      (((hZ.mul hE).mul hZ).smul _)
  · have hE := actsOn_tildeXExp w β₁ γ₁ D
    have hZ := actsOn_sigmaZ w
    exact ((hZ.smul _).sub ((hE.mul hZ).smul _)).add ((hZ.mul hE).smul _)
  · simp only [A, E, mul_sub, mul_smul_comm, trace_sub, trace_smul, mul_one,
      isDensityMatrix_initialState.trace_eq_one, trace_initialState_tildeXExp,
      trace_initialState_sigmaZ_conj_tildeXExp, smul_eq_mul]
    unfold gWeight
    dsimp only [p, q, m, n, s₁, s₂]
    ring
  · simp only [B, E, mul_add, mul_sub, mul_smul_comm, trace_add, trace_sub, trace_smul,
      trace_initialState_sigmaZ, trace_initialState_tildeXExp_mul_sigmaZ,
      trace_initialState_sigmaZ_mul_tildeXExp, smul_zero, sub_self, add_zero]

/-- Two-qubit factor $\widetilde{M}'_v = \cos\gamma_2 \widetilde{E}_v \sigma_v^z -
i\sin\gamma_2 \sigma_u^z$ appearing on the `(u, v)` edge in Term $B_1$. -/
def mvTildeFactor (u v : V) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) : Matrix (V → Bool) (V → Bool) ℂ :=
  (Real.cos γ₂ : ℂ) • (tildeXExp v β₁ γ₁ D * sigmaZ v) -
    (Complex.I * (Real.sin γ₂ : ℂ)) • sigmaZ u

theorem mvTildeFactor_eq (u v : V) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    mvTildeFactor u v β₁ γ₁ γ₂ D =
      (Real.cos γ₂ : ℂ) • (tildeXExp v β₁ γ₁ D * sigmaZ v) -
        (Complex.I * (Real.sin γ₂ : ℂ)) • sigmaZ u := by rfl

/-- Dressed `(u, v)` factor in Term $B_1$:
$F_v(b_1, b_2) = e^{-i s_1 \frac{\gamma_1}{2}\sigma_u^z \sigma_v^z} \widetilde{M}'_v
e^{-i s_2 \frac{\gamma_1}{2}\sigma_u^z \sigma_v^z} \sigma_u^y$. -/
def fvFactor (u v : V) (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * ((boolSign b₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
    mvTildeFactor u v β₁ γ₁ γ₂ D *
    NormedSpace.exp ((-Complex.I * ((boolSign b₂ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
    sigmaY u

theorem fvFactor_eq (u v : V) (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    fvFactor u v b₁ b₂ β₁ γ₁ γ₂ D =
      NormedSpace.exp ((-Complex.I * ((boolSign b₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
        mvTildeFactor u v β₁ γ₁ γ₂ D *
        NormedSpace.exp
          ((-Complex.I * ((boolSign b₂ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
        sigmaY u := by rfl

/-- Scalar trace $\mathrm{Tr}(\rho_0 F_v(b_1, b_2))$ of the `(u, v)` factor in Term $B_1$. -/
def fvTrace (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) : ℂ :=
  let m : ℂ := Real.cos γ₂
  let n : ℂ := Real.sin γ₂
  let r : ℂ := Real.cos (2 * β₁)
  let t : ℂ := Real.sin (2 * β₁)
  let y : ℂ := Real.cos γ₁
  let p : ℂ := Real.cos (γ₁ / 2)
  let q : ℂ := Real.sin (γ₁ / 2)
  let s₁ : ℂ := boolSign b₁
  let s₂ : ℂ := boolSign b₂
  (-m) * p * q * (s₁ * (r - Complex.I * t * y ^ (D - 1)) +
      s₂ * (r + Complex.I * t * y ^ (D - 1))) -
    n * (p ^ 2 - s₁ * s₂ * q ^ 2)

theorem actsOn_mvTildeFactor (u v : V) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    ActsOn ({u, v} : Finset V) (mvTildeFactor u v β₁ γ₁ γ₂ D) := by
  unfold mvTildeFactor
  have hu : ({u} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
  have hv : ({v} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
  exact (((actsOn_tildeXExp v β₁ γ₁ D).mono hv).mul ((actsOn_sigmaZ v).mono hv) |>.smul _).sub
    (((actsOn_sigmaZ u).mono hu).smul _)

theorem actsOn_fvFactor (u v : V) (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    ActsOn ({u, v} : Finset V) (fvFactor u v b₁ b₂ β₁ γ₁ γ₂ D) := by
  unfold fvFactor
  have hu : ({u} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
  exact (((actsOn_exp_neg_I_zzOp u v _).mul (actsOn_mvTildeFactor u v β₁ γ₁ γ₂ D)).mul
    (actsOn_exp_neg_I_zzOp u v _)).mul ((actsOn_sigmaY u).mono hu)

/-- Exact evaluation of $\mathrm{Tr}(\rho_0 F_v(b_1, b_2))$. -/
theorem trace_initialState_fvFactor {u v : V} (huv : u ≠ v) (b₁ b₂ : Bool)
    (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    (initialState V * fvFactor u v b₁ b₂ β₁ γ₁ γ₂ D).trace =
      fvTrace b₁ b₂ β₁ γ₁ γ₂ D := by
  set p : ℂ := (Real.cos (γ₁ / 2) : ℂ)
  set q : ℂ := (Real.sin (γ₁ / 2) : ℂ)
  set m : ℂ := (Real.cos γ₂ : ℂ)
  set n : ℂ := (Real.sin γ₂ : ℂ)
  set s₁ : ℂ := (boolSign b₁ : ℂ)
  set s₂ : ℂ := (boolSign b₂ : ℂ)
  set E := tildeXExp v β₁ γ₁ D
  let C : Matrix (V → Bool) (V → Bool) ℂ :=
    (m * p ^ 2) • (E * sigmaZ v) - (s₁ * s₂ * m * q ^ 2) • (sigmaZ v * E) -
      (n * p * q * (s₁ + s₂)) • sigmaZ v
  let Dmat : Matrix (V → Bool) (V → Bool) ℂ :=
    (-(Complex.I * s₂ * m * p * q)) • E -
      (Complex.I * s₁ * m * p * q) • (sigmaZ v * E * sigmaZ v) +
      (Complex.I * s₁ * s₂ * n * q ^ 2 - Complex.I * n * p ^ 2) •
        (1 : Matrix (V → Bool) (V → Bool) ℂ)
  have hinner :
      NormedSpace.exp ((-Complex.I * ((boolSign b₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ v)) *
          mvTildeFactor u v β₁ γ₁ γ₂ D *
          NormedSpace.exp ((-Complex.I * ((boolSign b₂ * (γ₁ / 2) : ℝ) : ℂ)) •
            (sigmaZ u * sigmaZ v)) =
        C + Dmat * sigmaZ u := by
    unfold mvTildeFactor
    rw [exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u v),
      exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u v),
      cos_boolSign_mul, cos_boolSign_mul, sin_boolSign_mul, sin_boolSign_mul,
      Complex.ofReal_mul, Complex.ofReal_mul]
    change (p • 1 - (Complex.I * (s₁ * q)) • (sigmaZ u * sigmaZ v)) *
        (m • (E * sigmaZ v) - (Complex.I * n) • sigmaZ u) *
        (p • 1 - (Complex.I * (s₂ * q)) • (sigmaZ u * sigmaZ v)) = C + Dmat * sigmaZ u
    have hZuE : Commute (sigmaZ u) E :=
      (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr huv)
        (actsOn_tildeXExp v β₁ γ₁ D)
    have hZuZv : sigmaZ u * sigmaZ v = sigmaZ v * sigmaZ u := sigmaZ_comm u v
    have h1 : (E * sigmaZ v) * (sigmaZ u * sigmaZ v) = E * sigmaZ u := by
      calc
        E * sigmaZ v * (sigmaZ u * sigmaZ v)
            = E * (sigmaZ v * sigmaZ v) * sigmaZ u := by rw [hZuZv]; simp only [Matrix.mul_assoc]
        _ = E * sigmaZ u := by rw [sigmaZ_mul_self, mul_one]
    have h2 : (sigmaZ u * sigmaZ v) * (E * sigmaZ v) = (sigmaZ v * E * sigmaZ v) * sigmaZ u := by
      calc
        sigmaZ u * sigmaZ v * (E * sigmaZ v)
            = sigmaZ v * (sigmaZ u * E) * sigmaZ v := by rw [hZuZv]; simp only [Matrix.mul_assoc]
        _ = sigmaZ v * E * (sigmaZ u * sigmaZ v) := by rw [hZuE.eq]; simp only [Matrix.mul_assoc]
        _ = (sigmaZ v * E * sigmaZ v) * sigmaZ u := by rw [hZuZv]; simp only [Matrix.mul_assoc]
    have h3 : (sigmaZ v * E * sigmaZ v) * sigmaZ u * (sigmaZ u * sigmaZ v) = sigmaZ v * E := by
      calc
        sigmaZ v * E * sigmaZ v * sigmaZ u * (sigmaZ u * sigmaZ v)
            = sigmaZ v * E * sigmaZ v * (sigmaZ u * sigmaZ u) * sigmaZ v := by
                simp only [Matrix.mul_assoc]
        _ = sigmaZ v * E * (sigmaZ v * sigmaZ v) := by
              rw [sigmaZ_mul_self, mul_one]; simp only [Matrix.mul_assoc]
        _ = sigmaZ v * E := by rw [sigmaZ_mul_self, mul_one]
    have h4 : (sigmaZ u * sigmaZ v) * sigmaZ u = sigmaZ v := by
      rw [hZuZv, Matrix.mul_assoc, sigmaZ_mul_self, mul_one]
    have h5 : sigmaZ u * (sigmaZ u * sigmaZ v) = sigmaZ v := by
      rw [← Matrix.mul_assoc, sigmaZ_mul_self, one_mul]
    have h6 : sigmaZ v * (sigmaZ u * sigmaZ v) = sigmaZ u := by
      rw [hZuZv, ← Matrix.mul_assoc, sigmaZ_mul_self, one_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hI3 : Complex.I * Complex.I * Complex.I = -Complex.I := by rw [hI2]; ring
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
      mul_one, h1, h2, h3, h4, h5, h6]
    simp only [C, Dmat, sub_mul, add_mul, smul_mul_assoc, sub_smul, neg_smul, Matrix.neg_mul,
      one_mul]
    have hc1 : p * (m * p) = m * p ^ 2 := by ring
    have hc2 : Complex.I * (s₂ * q) * (m * (Complex.I * (s₁ * q))) = -(s₁ * s₂ * m * q ^ 2) := by
      calc
        Complex.I * (s₂ * q) * (m * (Complex.I * (s₁ * q)))
            = (Complex.I * Complex.I) * (s₁ * s₂ * m * q ^ 2) := by ring
        _ = -(s₁ * s₂ * m * q ^ 2) := by rw [hI2]; ring
    have hc3 : p * (Complex.I * n * (Complex.I * (s₁ * q))) +
        Complex.I * (s₂ * q) * (Complex.I * n * p) = -(n * p * q * (s₁ + s₂)) := by
      calc
        p * (Complex.I * n * (Complex.I * (s₁ * q))) +
            Complex.I * (s₂ * q) * (Complex.I * n * p)
            = (Complex.I * Complex.I) * (n * p * q * (s₁ + s₂)) := by ring
        _ = -(n * p * q * (s₁ + s₂)) := by rw [hI2]; ring
    have hc4 : Complex.I * (s₂ * q) * (m * p) = Complex.I * s₂ * m * p * q := by ring
    have hc5 : p * (m * (Complex.I * (s₁ * q))) = Complex.I * s₁ * m * p * q := by ring
    have hc6 : p * (Complex.I * n * p) = Complex.I * n * p ^ 2 := by ring
    have hc7 : Complex.I * (s₂ * q) * (Complex.I * n * (Complex.I * (s₁ * q))) =
        -(Complex.I * s₁ * s₂ * n * q ^ 2) := by
      calc
        Complex.I * (s₂ * q) * (Complex.I * n * (Complex.I * (s₁ * q)))
            = (Complex.I * Complex.I * Complex.I) * (s₁ * s₂ * n * q ^ 2) := by ring
        _ = -(Complex.I * s₁ * s₂ * n * q ^ 2) := by rw [hI3]; ring
    rw [hc1, hc2, hc4, hc5, hc6, hc7]
    have hZv_comb : (p * (Complex.I * n * (Complex.I * (s₁ * q)))) • sigmaZ v +
        (Complex.I * (s₂ * q) * (Complex.I * n * p)) • sigmaZ v =
        -((n * p * q * (s₁ + s₂)) • sigmaZ v) := by
      rw [← add_smul, hc3, neg_smul]
    have hn1 : -(s₁ * s₂ * m * q ^ 2) • (sigmaZ v * E) =
        -((s₁ * s₂ * m * q ^ 2) • (sigmaZ v * E)) := neg_smul _ _
    have hn2 : -(Complex.I * s₁ * s₂ * n * q ^ 2) • sigmaZ u =
        -((Complex.I * s₁ * s₂ * n * q ^ 2) • sigmaZ u) := neg_smul _ _
    rw [hn1, hn2]
    calc
      (m * p ^ 2) • (E * sigmaZ v) -
          (Complex.I * s₁ * m * p * q) • (sigmaZ v * E * sigmaZ v * sigmaZ u) -
          ((Complex.I * n * p ^ 2) • sigmaZ u -
            (p * (Complex.I * n * (Complex.I * (s₁ * q)))) • sigmaZ v) -
          ((Complex.I * s₂ * m * p * q) • (E * sigmaZ u) -
              -((s₁ * s₂ * m * q ^ 2) • (sigmaZ v * E)) -
            ((Complex.I * (s₂ * q) * (Complex.I * n * p)) • sigmaZ v -
              -((Complex.I * s₁ * s₂ * n * q ^ 2) • sigmaZ u)))
          = (m * p ^ 2) • (E * sigmaZ v) - (s₁ * s₂ * m * q ^ 2) • (sigmaZ v * E) +
              ((p * (Complex.I * n * (Complex.I * (s₁ * q)))) • sigmaZ v +
                (Complex.I * (s₂ * q) * (Complex.I * n * p)) • sigmaZ v) -
              (Complex.I * s₂ * m * p * q) • (E * sigmaZ u) -
              (Complex.I * s₁ * m * p * q) • (sigmaZ v * E * sigmaZ v * sigmaZ u) +
              (Complex.I * s₁ * s₂ * n * q ^ 2) • sigmaZ u -
              (Complex.I * n * p ^ 2) • sigmaZ u := by abel
      _ = _ := by rw [hZv_comb]; abel
  rw [fvFactor, hinner, add_mul, Matrix.mul_assoc Dmat, sigmaZ_mul_sigmaY_self, mul_smul_comm,
    mul_add, mul_smul_comm, trace_add, trace_smul]
  have hC_act : ActsOn ({v} : Finset V) C := by
    have hE := actsOn_tildeXExp v β₁ γ₁ D
    have hZ := actsOn_sigmaZ v
    exact (((hE.mul hZ).smul _).sub ((hZ.mul hE).smul _)).sub (hZ.smul _)
  have hD_act : ActsOn ({v} : Finset V) Dmat := by
    have hE := actsOn_tildeXExp v β₁ γ₁ D
    have hZ := actsOn_sigmaZ v
    exact ((hE.smul _).sub (((hZ.mul hE).mul hZ).smul _)).add
      ((actsOn_one.mono (Finset.empty_subset _)).smul _)
  rw [hC_act.trace_initialState_mul_of_disjoint (Finset.disjoint_singleton.mpr huv.symm)
        (actsOn_sigmaY u),
      hD_act.trace_initialState_mul_of_disjoint (Finset.disjoint_singleton.mpr huv.symm)
        (actsOn_sigmaX u),
      trace_initialState_sigmaY, trace_initialState_sigmaX, mul_zero, zero_add, mul_one]
  simp only [Dmat, E, mul_add, mul_sub, mul_smul_comm, trace_add, trace_sub, trace_smul, mul_one,
    isDensityMatrix_initialState.trace_eq_one, trace_initialState_tildeXExp,
    trace_initialState_sigmaZ_conj_tildeXExp, smul_eq_mul]
  unfold fvTrace
  dsimp only [p, q, m, n, s₁, s₂]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

private lemma half_angle_identities (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 ∧
    (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 = (Real.cos θ : ℂ) ∧
    2 * (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = (Real.sin θ : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  · have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact_mod_cast h.symm
  · have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have h' : 2 * Real.cos (θ / 2) * Real.sin (θ / 2) = Real.sin θ := by linarith
    exact_mod_cast h'

private lemma double_angle_identities (β : ℝ) :
    (Real.cos β : ℂ) ^ 2 = (1 + (Real.cos (2 * β) : ℂ)) / 2 ∧
    (Real.sin β : ℂ) ^ 2 = (1 - (Real.cos (2 * β) : ℂ)) / 2 ∧
    2 * (Real.cos β : ℂ) * (Real.sin β : ℂ) = (Real.sin (2 * β) : ℂ) := by
  have hc := Real.cos_two_mul' β
  have hsc := Real.cos_sq_add_sin_sq β
  have hs := Real.sin_two_mul β
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.cos β ^ 2 = (1 + Real.cos (2 * β)) / 2 := by linarith
    exact_mod_cast h1
  · have h2 : Real.sin β ^ 2 = (1 - Real.cos (2 * β)) / 2 := by linarith
    exact_mod_cast h2
  · have h3 : 2 * Real.cos β * Real.sin β = Real.sin (2 * β) := by linarith
    exact_mod_cast h3

theorem gWeight_ff (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    gWeight false false β₁ γ₁ γ₂ D =
      (Real.cos γ₂ : ℂ) * (Real.cos γ₁ : ℂ) -
        (Real.sin γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
  unfold gWeight
  obtain ⟨_, hsub, hsin⟩ := half_angle_identities γ₁
  simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one]
  linear_combination (Real.cos γ₂ : ℂ) * hsub -
    (Real.sin γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * hsin

theorem gWeight_ft (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    gWeight false true β₁ γ₁ γ₂ D =
      (Real.cos γ₂ : ℂ) +
        Complex.I * (Real.sin γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
          (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ) := by
  unfold gWeight
  obtain ⟨hadd, _, hsin⟩ := half_angle_identities γ₁
  simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg]
  linear_combination (Real.cos γ₂ : ℂ) * hadd +
    Complex.I * (Real.sin γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
      (Real.cos γ₁ : ℂ) ^ (D - 1) * hsin

theorem gWeight_tf (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    gWeight true false β₁ γ₁ γ₂ D =
      (Real.cos γ₂ : ℂ) -
        Complex.I * (Real.sin γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
          (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ) := by
  unfold gWeight
  obtain ⟨hadd, _, hsin⟩ := half_angle_identities γ₁
  simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg]
  linear_combination (Real.cos γ₂ : ℂ) * hadd -
    Complex.I * (Real.sin γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
      (Real.cos γ₁ : ℂ) ^ (D - 1) * hsin

theorem gWeight_tt (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    gWeight true true β₁ γ₁ γ₂ D =
      (Real.cos γ₂ : ℂ) * (Real.cos γ₁ : ℂ) +
        (Real.sin γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
  unfold gWeight
  obtain ⟨_, hsub, hsin⟩ := half_angle_identities γ₁
  simp only [boolSign, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
  linear_combination (Real.cos γ₂ : ℂ) * hsub +
    (Real.sin γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * hsin

/-- Exact 4-term Boolean sum identity yielding `(1 / 2) * qaoa2Alpha`. -/
theorem sum_bool_b1_eq_half_qaoa2Alpha (D : ℕ) (γ₁ β₁ γ₂ : ℝ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool,
      xExpCoeffL β₁ b₁ * xExpCoeffR β₁ b₂ *
        fvTrace b₁ b₂ β₁ γ₁ γ₂ D * gWeight b₁ b₂ β₁ γ₁ γ₂ D ^ (D - 1) =
      (1 / 2 : ℂ) * qaoa2Alpha D γ₁ β₁ γ₂ := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  rw [gWeight_ff, gWeight_ft, gWeight_tf, gWeight_tt, qaoa2Alpha_eq]
  obtain ⟨hadd, hsub, hsin⟩ := half_angle_identities γ₁
  obtain ⟨hcos2, hsin2, hsin2b⟩ := double_angle_identities β₁
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hff : xExpCoeffL β₁ false * xExpCoeffR β₁ false * fvTrace false false β₁ γ₁ γ₂ D =
      ((1 + (Real.cos (2 * β₁) : ℂ)) / 2) *
        (-(Real.cos γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) -
          (Real.sin γ₂ : ℂ) * (Real.cos γ₁ : ℂ)) := by
    simp only [xExpCoeffL, xExpCoeffR, fvTrace, boolSign, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_one]
    have hfv : (-(Real.cos γ₂ : ℂ)) * (Real.cos (γ₁ / 2) : ℂ) * (Real.sin (γ₁ / 2) : ℂ) *
          (1 * ((Real.cos (2 * β₁) : ℂ) -
              Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1)) +
            1 * ((Real.cos (2 * β₁) : ℂ) +
              Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1))) -
          (Real.sin γ₂ : ℂ) * ((Real.cos (γ₁ / 2) : ℂ) ^ 2 - 1 * 1 * (Real.sin (γ₁ / 2) : ℂ) ^ 2) =
        -(Real.cos γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) -
          (Real.sin γ₂ : ℂ) * (Real.cos γ₁ : ℂ) := by
      linear_combination -(Real.cos γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * hsin -
        (Real.sin γ₂ : ℂ) * hsub
    rw [hfv, ← sq, hcos2]
  have htt : xExpCoeffL β₁ true * xExpCoeffR β₁ true * fvTrace true true β₁ γ₁ γ₂ D =
      ((1 - (Real.cos (2 * β₁) : ℂ)) / 2) *
        ((Real.cos γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) -
          (Real.sin γ₂ : ℂ) * (Real.cos γ₁ : ℂ)) := by
    simp only [xExpCoeffL, xExpCoeffR, fvTrace, boolSign, ↓reduceIte, Complex.ofReal_neg,
      Complex.ofReal_one]
    have hfv : (-(Real.cos γ₂ : ℂ)) * (Real.cos (γ₁ / 2) : ℂ) * (Real.sin (γ₁ / 2) : ℂ) *
          (-1 * ((Real.cos (2 * β₁) : ℂ) -
              Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1)) +
            -1 * ((Real.cos (2 * β₁) : ℂ) +
              Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1))) -
          (Real.sin γ₂ : ℂ) *
            ((Real.cos (γ₁ / 2) : ℂ) ^ 2 - -1 * -1 * (Real.sin (γ₁ / 2) : ℂ) ^ 2) =
        (Real.cos γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) -
          (Real.sin γ₂ : ℂ) * (Real.cos γ₁ : ℂ) := by
      linear_combination (Real.cos γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * hsin -
        (Real.sin γ₂ : ℂ) * hsub
    have hprod : Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) =
        (1 - (Real.cos (2 * β₁) : ℂ)) / 2 := by
      rw [← hsin2]
      calc
        Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ))
            = -(Complex.I * Complex.I) * (Real.sin β₁ : ℂ) ^ 2 := by ring
        _ = (Real.sin β₁ : ℂ) ^ 2 := by rw [hI2]; ring
    rw [hfv, hprod]
  have hft : xExpCoeffL β₁ false * xExpCoeffR β₁ true * fvTrace false true β₁ γ₁ γ₂ D =
      ((Real.sin (2 * β₁) : ℂ) / 2) *
        ((Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
            (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ) +
          Complex.I * (Real.sin γ₂ : ℂ)) := by
    simp only [xExpCoeffL, xExpCoeffR, fvTrace, boolSign, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_one, Complex.ofReal_neg]
    have hfv : (-(Real.cos γ₂ : ℂ)) * (Real.cos (γ₁ / 2) : ℂ) * (Real.sin (γ₁ / 2) : ℂ) *
          (1 * ((Real.cos (2 * β₁) : ℂ) -
              Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1)) +
            -1 * ((Real.cos (2 * β₁) : ℂ) +
              Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1))) -
          (Real.sin γ₂ : ℂ) *
            ((Real.cos (γ₁ / 2) : ℂ) ^ 2 - 1 * -1 * (Real.sin (γ₁ / 2) : ℂ) ^ 2) =
        Complex.I * (Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
            (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ) -
          (Real.sin γ₂ : ℂ) := by
      linear_combination Complex.I * (Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
        (Real.cos γ₁ : ℂ) ^ (D - 1) * hsin - (Real.sin γ₂ : ℂ) * hadd
    have hprod : (Real.cos β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) =
        -Complex.I * ((Real.sin (2 * β₁) : ℂ) / 2) := by
      linear_combination -(Complex.I / 2) * hsin2b
    rw [hfv, hprod]
    calc
      -Complex.I * ((Real.sin (2 * β₁) : ℂ) / 2) *
          (Complex.I * (Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
              (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ) -
            (Real.sin γ₂ : ℂ))
          = ((Real.sin (2 * β₁) : ℂ) / 2) *
              (-(Complex.I * Complex.I) * ((Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
                  (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ)) +
                Complex.I * (Real.sin γ₂ : ℂ)) := by ring
      _ = _ := by rw [hI2]; ring
  have htf : xExpCoeffL β₁ true * xExpCoeffR β₁ false * fvTrace true false β₁ γ₁ γ₂ D =
      ((Real.sin (2 * β₁) : ℂ) / 2) *
        ((Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
            (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ) -
          Complex.I * (Real.sin γ₂ : ℂ)) := by
    simp only [xExpCoeffL, xExpCoeffR, fvTrace, boolSign, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_one, Complex.ofReal_neg]
    have hfv : (-(Real.cos γ₂ : ℂ)) * (Real.cos (γ₁ / 2) : ℂ) * (Real.sin (γ₁ / 2) : ℂ) *
          (-1 * ((Real.cos (2 * β₁) : ℂ) -
              Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1)) +
            1 * ((Real.cos (2 * β₁) : ℂ) +
              Complex.I * (Real.sin (2 * β₁) : ℂ) * (Real.cos γ₁ : ℂ) ^ (D - 1))) -
          (Real.sin γ₂ : ℂ) *
            ((Real.cos (γ₁ / 2) : ℂ) ^ 2 - -1 * 1 * (Real.sin (γ₁ / 2) : ℂ) ^ 2) =
        -(Complex.I * (Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
            (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ)) -
          (Real.sin γ₂ : ℂ) := by
      linear_combination -(Complex.I * (Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
        (Real.cos γ₁ : ℂ) ^ (D - 1)) * hsin - (Real.sin γ₂ : ℂ) * hadd
    have hprod : Complex.I * (Real.sin β₁ : ℂ) * (Real.cos β₁ : ℂ) =
        Complex.I * ((Real.sin (2 * β₁) : ℂ) / 2) := by
      linear_combination (Complex.I / 2) * hsin2b
    rw [hfv, hprod]
    calc
      Complex.I * ((Real.sin (2 * β₁) : ℂ) / 2) *
          (-(Complex.I * (Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
              (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ)) -
            (Real.sin γ₂ : ℂ))
          = ((Real.sin (2 * β₁) : ℂ) / 2) *
              (-(Complex.I * Complex.I) * ((Real.cos γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
                  (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ)) -
                Complex.I * (Real.sin γ₂ : ℂ)) := by ring
      _ = _ := by rw [hI2]; ring
  rw [hff, hft, htf, htt]
  dsimp only
  ring

/-- Trace of the residual `{u, v}` operator in Term $E$:
$\mathrm{Tr}[\rho_0 e^{-i \theta \sigma_u^z \sigma_v^z} \sigma_u^y \sigma_v^y] =
i \sin(\theta)$. -/
theorem trace_initialState_exp_zz_sigmaY_sigmaY {u v : V} (huv : u ≠ v) (θ : ℝ) :
    (initialState V *
        (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (sigmaZ u * sigmaZ v)) *
          (sigmaY u * sigmaY v))).trace =
      Complex.I * (Real.sin θ : ℂ) := by
  rw [exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u v), sub_mul, smul_mul_assoc,
    smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_smul_comm, trace_sub, trace_smul,
    trace_smul]
  have h1 : (initialState V * (sigmaY u * sigmaY v)).trace = 0 := by
    rw [(actsOn_sigmaY u).trace_initialState_mul_of_disjoint
      (Finset.disjoint_singleton.mpr huv) (actsOn_sigmaY v),
      trace_initialState_sigmaY, zero_mul]
  have hprod : (sigmaZ u * sigmaZ v) * (sigmaY u * sigmaY v) = -(sigmaX u * sigmaX v) := by
    calc
      sigmaZ u * sigmaZ v * (sigmaY u * sigmaY v)
          = sigmaZ u * (sigmaZ v * sigmaY u) * sigmaY v := by simp only [Matrix.mul_assoc]
      _ = sigmaZ u * (sigmaY u * sigmaZ v) * sigmaY v := by
            rw [sigmaZ_mul_sigmaY_of_ne huv.symm]
      _ = (sigmaZ u * sigmaY u) * (sigmaZ v * sigmaY v) := by simp only [Matrix.mul_assoc]
      _ = ((-Complex.I) • sigmaX u) * ((-Complex.I) • sigmaX v) := by
            rw [sigmaZ_mul_sigmaY_self, sigmaZ_mul_sigmaY_self]
      _ = ((-Complex.I) * (-Complex.I)) • (sigmaX u * sigmaX v) := smul_mul_smul_comm _ _ _ _
      _ = -(sigmaX u * sigmaX v) := by
            rw [neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  rw [h1, hprod, Matrix.mul_neg, trace_neg, trace_initialState_mul_sigmaX_left,
    trace_initialState_sigmaX]
  simp only [smul_eq_mul, mul_zero, zero_sub, mul_neg, mul_one, neg_neg]

/-- Exact 16-term Boolean sum identity yielding `(sin(2β₁) * sin(γ₁) / 2) * qaoa2Kappa`. -/
theorem sum_bool_e_eq_qaoa2Kappa (D : ℕ) (γ₁ β₁ γ₂ : ℝ) :
    ∑ bu₁ : Bool, ∑ bu₂ : Bool, ∑ bv₁ : Bool, ∑ bv₂ : Bool,
      xExpCoeffL β₁ bu₁ * xExpCoeffR β₁ bu₂ *
        xExpCoeffL β₁ bv₁ * xExpCoeffR β₁ bv₂ *
        (Complex.I * (Real.sin ((boolSign bu₁ * boolSign bv₁ -
            boolSign bu₂ * boolSign bv₂) * (γ₁ / 2)) : ℂ)) *
        gWeight bu₁ bu₂ β₁ γ₁ γ₂ D ^ (D - 1) *
        gWeight bv₁ bv₂ β₁ γ₁ γ₂ D ^ (D - 1) =
      ((Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) / 2) * qaoa2Kappa D γ₁ β₁ γ₂ := by
  simp only [Fintype.sum_bool]
  rw [gWeight_ff, gWeight_ft, gWeight_tf, gWeight_tt, qaoa2Kappa_eq]
  obtain ⟨hcos2, hsin2, hsin2b⟩ := double_angle_identities β₁
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hsin0 : (Real.sin ((1 * 1 - 1 * 1) * (γ₁ / 2)) : ℂ) = 0 := by simp
  have hsin0' : (Real.sin ((-1 * -1 - -1 * -1) * (γ₁ / 2)) : ℂ) = 0 := by simp
  have hsin0'' : (Real.sin ((1 * -1 - 1 * -1) * (γ₁ / 2)) : ℂ) = 0 := by simp
  have hsin0''' : (Real.sin ((-1 * 1 - -1 * 1) * (γ₁ / 2)) : ℂ) = 0 := by simp
  have hsin0a : (Real.sin ((1 * 1 - -1 * -1) * (γ₁ / 2)) : ℂ) = 0 := by
    rw [show (1 * 1 - -1 * -1 : ℝ) * (γ₁ / 2) = 0 by ring, Real.sin_zero, Complex.ofReal_zero]
  have hsin0b : (Real.sin ((-1 * -1 - 1 * 1) * (γ₁ / 2)) : ℂ) = 0 := by
    rw [show (-1 * -1 - 1 * 1 : ℝ) * (γ₁ / 2) = 0 by ring, Real.sin_zero, Complex.ofReal_zero]
  have hsin0c : (Real.sin ((1 * -1 - -1 * 1) * (γ₁ / 2)) : ℂ) = 0 := by
    rw [show (1 * -1 - -1 * 1 : ℝ) * (γ₁ / 2) = 0 by ring, Real.sin_zero, Complex.ofReal_zero]
  have hsin0d : (Real.sin ((-1 * 1 - 1 * -1) * (γ₁ / 2)) : ℂ) = 0 := by
    rw [show (-1 * 1 - 1 * -1 : ℝ) * (γ₁ / 2) = 0 by ring, Real.sin_zero, Complex.ofReal_zero]
  have hsinP1 : (Real.sin ((1 * 1 - 1 * -1) * (γ₁ / 2)) : ℂ) = (Real.sin γ₁ : ℂ) := by
    rw [show (1 * 1 - 1 * -1 : ℝ) * (γ₁ / 2) = γ₁ by ring]
  have hsinP2 : (Real.sin ((1 * 1 - -1 * 1) * (γ₁ / 2)) : ℂ) = (Real.sin γ₁ : ℂ) := by
    rw [show (1 * 1 - -1 * 1 : ℝ) * (γ₁ / 2) = γ₁ by ring]
  have hsinP3 : (Real.sin ((-1 * -1 - 1 * -1) * (γ₁ / 2)) : ℂ) = (Real.sin γ₁ : ℂ) := by
    rw [show (-1 * -1 - 1 * -1 : ℝ) * (γ₁ / 2) = γ₁ by ring]
  have hsinP4 : (Real.sin ((-1 * -1 - -1 * 1) * (γ₁ / 2)) : ℂ) = (Real.sin γ₁ : ℂ) := by
    rw [show (-1 * -1 - -1 * 1 : ℝ) * (γ₁ / 2) = γ₁ by ring]
  have hsinN1 : (Real.sin ((1 * -1 - 1 * 1) * (γ₁ / 2)) : ℂ) = -(Real.sin γ₁ : ℂ) := by
    rw [show (1 * -1 - 1 * 1 : ℝ) * (γ₁ / 2) = -γ₁ by ring, Real.sin_neg, Complex.ofReal_neg]
  have hsinN2 : (Real.sin ((-1 * 1 - 1 * 1) * (γ₁ / 2)) : ℂ) = -(Real.sin γ₁ : ℂ) := by
    rw [show (-1 * 1 - 1 * 1 : ℝ) * (γ₁ / 2) = -γ₁ by ring, Real.sin_neg, Complex.ofReal_neg]
  have hsinN3 : (Real.sin ((1 * -1 - -1 * -1) * (γ₁ / 2)) : ℂ) = -(Real.sin γ₁ : ℂ) := by
    rw [show (1 * -1 - -1 * -1 : ℝ) * (γ₁ / 2) = -γ₁ by ring, Real.sin_neg, Complex.ofReal_neg]
  have hsinN4 : (Real.sin ((-1 * 1 - -1 * -1) * (γ₁ / 2)) : ℂ) = -(Real.sin γ₁ : ℂ) := by
    rw [show (-1 * 1 - -1 * -1 : ℝ) * (γ₁ / 2) = -γ₁ by ring, Real.sin_neg, Complex.ofReal_neg]
  simp only [xExpCoeffL, xExpCoeffR, boolSign, Bool.false_eq_true, ↓reduceIte,
    hsin0, hsin0', hsin0'', hsin0''', hsin0a, hsin0b, hsin0c, hsin0d,
    hsinP1, hsinP2, hsinP3, hsinP4, hsinN1, hsinN2, hsinN3, hsinN4,
    mul_zero, zero_mul, add_zero, zero_add]
  set Gff : ℂ := ((Real.cos γ₂ : ℂ) * (Real.cos γ₁ : ℂ) -
    (Real.sin γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ)) ^ (D - 1)
  set Gtt : ℂ := ((Real.cos γ₂ : ℂ) * (Real.cos γ₁ : ℂ) +
    (Real.sin γ₂ : ℂ) * (Real.cos (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ)) ^ (D - 1)
  set Gft : ℂ := ((Real.cos γ₂ : ℂ) +
    Complex.I * (Real.sin γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
      (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ)) ^ (D - 1)
  set Gtf : ℂ := ((Real.cos γ₂ : ℂ) -
    Complex.I * (Real.sin γ₂ : ℂ) * (Real.sin (2 * β₁) : ℂ) *
      (Real.cos γ₁ : ℂ) ^ (D - 1) * (Real.sin γ₁ : ℂ)) ^ (D - 1)
  have hff_c : (Real.cos β₁ : ℂ) * (Real.cos β₁ : ℂ) = (1 + (Real.cos (2 * β₁) : ℂ)) / 2 := by
    rw [← sq, hcos2]
  have htt_c : Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) =
      (1 - (Real.cos (2 * β₁) : ℂ)) / 2 := by
    rw [← hsin2]
    calc
      Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ))
          = -(Complex.I * Complex.I) * (Real.sin β₁ : ℂ) ^ 2 := by ring
      _ = (Real.sin β₁ : ℂ) ^ 2 := by rw [hI2]; ring
  have hft_c : (Real.cos β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) =
      -Complex.I * ((Real.sin (2 * β₁) : ℂ) / 2) := by
    linear_combination -(Complex.I / 2) * hsin2b
  have htf_c : Complex.I * (Real.sin β₁ : ℂ) * (Real.cos β₁ : ℂ) =
      Complex.I * ((Real.sin (2 * β₁) : ℂ) / 2) := by
    linear_combination (Complex.I / 2) * hsin2b
  have ha1 : Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) *
        (Complex.I * (Real.sin β₁ : ℂ)) * (Real.cos β₁ : ℂ) *
        (Complex.I * (Real.sin γ₁ : ℂ)) =
      -((1 - (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
    calc
      Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) *
          (Complex.I * (Real.sin β₁ : ℂ)) * (Real.cos β₁ : ℂ) *
          (Complex.I * (Real.sin γ₁ : ℂ))
          = (Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ))) *
              (Complex.I * (Real.sin β₁ : ℂ) * (Real.cos β₁ : ℂ)) *
              (Complex.I * (Real.sin γ₁ : ℂ)) := by ring
      _ = ((1 - (Real.cos (2 * β₁) : ℂ)) / 2) *
            (Complex.I * ((Real.sin (2 * β₁) : ℂ) / 2)) * (Complex.I * (Real.sin γ₁ : ℂ)) := by
            rw [htt_c, htf_c]
      _ = (Complex.I * Complex.I) *
            (((1 - (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) *
              (Real.sin γ₁ : ℂ)) := by ring
      _ = _ := by rw [hI2]; ring
  have ha2 : Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) *
        (Real.cos β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) *
        (Complex.I * -(Real.sin γ₁ : ℂ)) =
      -((1 - (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
    calc
      Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) *
          (Real.cos β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) *
          (Complex.I * -(Real.sin γ₁ : ℂ))
          = (Complex.I * (Real.sin β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ))) *
              ((Real.cos β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ))) *
              (Complex.I * -(Real.sin γ₁ : ℂ)) := by ring
      _ = ((1 - (Real.cos (2 * β₁) : ℂ)) / 2) *
            (-Complex.I * ((Real.sin (2 * β₁) : ℂ) / 2)) *
            (Complex.I * -(Real.sin γ₁ : ℂ)) := by rw [htt_c, hft_c]
      _ = (Complex.I * Complex.I) *
            (((1 - (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) *
              (Real.sin γ₁ : ℂ)) := by ring
      _ = _ := by rw [hI2]; ring
  have ha3 : Complex.I * (Real.sin β₁ : ℂ) * (Real.cos β₁ : ℂ) *
        (Complex.I * (Real.sin β₁ : ℂ)) * -(Complex.I * (Real.sin β₁ : ℂ)) *
        (Complex.I * (Real.sin γ₁ : ℂ)) =
      -((1 - (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
    rw [← ha1]; ring
  have ha4 : Complex.I * (Real.sin β₁ : ℂ) * (Real.cos β₁ : ℂ) *
        (Real.cos β₁ : ℂ) * (Real.cos β₁ : ℂ) *
        (Complex.I * -(Real.sin γ₁ : ℂ)) =
      ((1 + (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
    calc
      Complex.I * (Real.sin β₁ : ℂ) * (Real.cos β₁ : ℂ) *
          (Real.cos β₁ : ℂ) * (Real.cos β₁ : ℂ) * (Complex.I * -(Real.sin γ₁ : ℂ))
          = (Complex.I * (Real.sin β₁ : ℂ) * (Real.cos β₁ : ℂ)) *
              ((Real.cos β₁ : ℂ) * (Real.cos β₁ : ℂ)) * (Complex.I * -(Real.sin γ₁ : ℂ)) := by
              ring
      _ = (Complex.I * ((Real.sin (2 * β₁) : ℂ) / 2)) *
            ((1 + (Real.cos (2 * β₁) : ℂ)) / 2) * (Complex.I * -(Real.sin γ₁ : ℂ)) := by
            rw [htf_c, hff_c]
      _ = -(Complex.I * Complex.I) *
            (((1 + (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) *
              (Real.sin γ₁ : ℂ)) := by ring
      _ = _ := by rw [hI2]; ring
  have ha5 : (Real.cos β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) *
        (Complex.I * (Real.sin β₁ : ℂ)) * -(Complex.I * (Real.sin β₁ : ℂ)) *
        (Complex.I * -(Real.sin γ₁ : ℂ)) =
      -((1 - (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
    rw [← ha2]; ring
  have ha6 : (Real.cos β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) *
        (Real.cos β₁ : ℂ) * (Real.cos β₁ : ℂ) * (Complex.I * (Real.sin γ₁ : ℂ)) =
      ((1 + (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
    rw [← ha4]; ring
  have ha7 : (Real.cos β₁ : ℂ) * (Real.cos β₁ : ℂ) *
        (Complex.I * (Real.sin β₁ : ℂ)) * (Real.cos β₁ : ℂ) *
        (Complex.I * -(Real.sin γ₁ : ℂ)) =
      ((1 + (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
    rw [← ha4]; ring
  have ha8 : (Real.cos β₁ : ℂ) * (Real.cos β₁ : ℂ) *
        (Real.cos β₁ : ℂ) * -(Complex.I * (Real.sin β₁ : ℂ)) *
        (Complex.I * (Real.sin γ₁ : ℂ)) =
      ((1 + (Real.cos (2 * β₁) : ℂ)) / 4) * (Real.sin (2 * β₁) : ℂ) * (Real.sin γ₁ : ℂ) := by
    rw [← ha4]; ring
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]
  ring

/-- Star conjugation identity:
`xExpProd W β₁ * zzExpProd (W.image (s(u, ·))) γ₂ * xExpProd W (-β₁) = W.noncommProd (mFactor u ·)`.
-/
theorem xExpProd_conj_zzExpProd_star {u : V} {W : Finset V} (hu : u ∉ W) (β₁ γ₂ : ℝ)
    (hcommM : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (mFactor u w₁ β₁ γ₂) (mFactor u w₂ β₁ γ₂))) :
    xExpProd W β₁ * zzExpProd (W.image (fun w ↦ s(u, w))) γ₂ * xExpProd W (-β₁) =
      W.noncommProd (fun w ↦ mFactor u w β₁ γ₂) hcommM := by
  have huw : ∀ w ∈ W, u ≠ w := by rintro w hw rfl; exact hu hw
  have hcommZ : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ w₁)))
        (NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ w₂)))) := by
    intro w₁ _ w₂ _ _
    rw [← zzOpSym2_mk, ← zzOpSym2_mk, ← zzExpProd_singleton, ← zzExpProd_singleton]
    exact zzExpProd_comm _ _ _ _
  rw [zzExpProd_star_eq_noncommProd hu γ₂ hcommZ]
  have hcommC : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute
        (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX w₁) *
          NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ w₁)) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX w₁))
        (NormedSpace.exp ((Complex.I * (β₁ : ℂ)) • sigmaX w₂) *
          NormedSpace.exp ((-Complex.I * (γ₂ : ℂ)) • (sigmaZ u * sigmaZ w₂)) *
          NormedSpace.exp ((-Complex.I * (β₁ : ℂ)) • sigmaX w₂))) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [exp_sigmaX_conj_exp_zz (huw w₁ hw₁), exp_sigmaX_conj_exp_zz (huw w₂ hw₂)]
    exact hcommM hw₁ hw₂ hne
  rw [xExpProd_conj_noncommProd β₁ hcommZ (fun w₁ hw₁ w₂ _ hne ↦
    (actsOn_sigmaX w₁).commute_of_disjoint
      (by rw [Finset.disjoint_singleton_left]; simp [(huw w₁ hw₁).symm, hne])
      (actsOn_exp_neg_I_zzOp u w₂ γ₂)) hcommC]
  exact Finset.noncommProd_congr rfl (fun w hw ↦
    exp_sigmaX_conj_exp_zz (huw w hw) β₁ γ₂) hcommC

/-- Pairwise commutativity of dressed factors `gFactor u w₁` and `gFactor u w₂`. -/
theorem commute_gFactor {u w₁ w₂ : V} (h₁ : u ≠ w₁) (h₂ : u ≠ w₂) (h₁₂ : w₁ ≠ w₂)
    (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    Commute (gFactor u w₁ b₁ b₂ β₁ γ₁ γ₂ D) (gFactor u w₂ b₁ b₂ β₁ γ₁ γ₂ D) := by
  obtain ⟨A₁, B₁, hG₁, hA₁, hB₁, _, _⟩ := gFactor_decomp h₁ b₁ b₂ β₁ γ₁ γ₂ D
  obtain ⟨A₂, B₂, hG₂, hA₂, hB₂, _, _⟩ := gFactor_decomp h₂ b₁ b₂ β₁ γ₁ γ₂ D
  rw [hG₁, hG₂]
  have hdisj : Disjoint ({w₁} : Finset V) {w₂} := Finset.disjoint_singleton.mpr h₁₂
  have hAA := hA₁.commute_of_disjoint hdisj hA₂
  have hAB := hA₁.commute_of_disjoint hdisj hB₂
  have hBA := hB₁.commute_of_disjoint hdisj hA₂
  have hBB := hB₁.commute_of_disjoint hdisj hB₂
  have hZA₁ := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₁) hA₁
  have hZB₁ := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₁) hB₁
  have hZA₂ := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₂) hA₂
  have hZB₂ := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₂) hB₂
  have h1 : Commute A₁ (B₂ * sigmaZ u) := hAB.mul_right hZA₁.symm
  have h2 : Commute (B₁ * sigmaZ u) A₂ := hBA.mul_left hZA₂
  have h3 : Commute (B₁ * sigmaZ u) (B₂ * sigmaZ u) :=
    (hBB.mul_left hZB₂).mul_right (hZB₁.symm.mul_left (Commute.refl _))
  exact (hAA.add_right h1).add_left (h2.add_right h3)

/-- Support locality of `gFactor u w`. -/
theorem actsOn_gFactor (u w : V) (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    ActsOn ({u, w} : Finset V) (gFactor u w b₁ b₂ β₁ γ₁ γ₂ D) := by
  rw [gFactor_eq]
  exact ((actsOn_exp_neg_I_zzOp u w _).mul (actsOn_mTildeFactor u w β₁ γ₁ γ₂ D)).mul
    (actsOn_exp_neg_I_zzOp u w _)

/-- Commutation of `exp(-i θ Z_u Z_{w₁})` with `mTildeFactor u w₂` for `w₁ ≠ w₂`. -/
theorem commute_exp_zz_mTildeFactor {u w₁ w₂ : V} (h₁ : u ≠ w₁) (h₂ : u ≠ w₂)
    (h₁₂ : w₁ ≠ w₂) (θ β₁ γ₁ γ₂ : ℝ) (D : ℕ) :
    Commute (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (sigmaZ u * sigmaZ w₁)))
      (mTildeFactor u w₂ β₁ γ₁ γ₂ D) := by
  rw [exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u w₁)]
  have hZ1_m2 : Commute (sigmaZ u * sigmaZ w₁) (mTildeFactor u w₂ β₁ γ₁ γ₂ D) := by
    have hZw1 : Commute (sigmaZ w₁) (mTildeFactor u w₂ β₁ γ₁ γ₂ D) :=
      (actsOn_sigmaZ w₁).commute_of_disjoint (by simp [h₁.symm, h₁₂])
        (actsOn_mTildeFactor u w₂ β₁ γ₁ γ₂ D)
    have hZu : Commute (sigmaZ u) (mTildeFactor u w₂ β₁ γ₁ γ₂ D) := by
      rw [mTildeFactor_eq]
      have hZuE := (actsOn_sigmaZ u).commute_of_disjoint (Finset.disjoint_singleton.mpr h₂)
        (actsOn_tildeXExp w₂ β₁ γ₁ D)
      have hZuZ : Commute (sigmaZ u) (sigmaZ u * sigmaZ w₂) :=
        (Commute.refl _).mul_right (sigmaZ_comm u w₂)
      exact ((Commute.one_right _).smul_right _).sub_right ((hZuE.mul_right hZuZ).smul_right _)
    exact hZu.mul_left hZw1
  exact ((Commute.one_left _).smul_left _).sub_left (hZ1_m2.smul_left _)

/-- Sandwiching `W.noncommProd (mTildeFactor u ·)` by left and right star $ZZ$-exponentials
yields `W.noncommProd (gFactor u · b₁ b₂)`. -/
theorem zzExpProd_star_sandwich_mTilde {u : V} {W : Finset V} (hu : u ∉ W)
    (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ)
    (hcommM : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (mTildeFactor u w₁ β₁ γ₁ γ₂ D) (mTildeFactor u w₂ β₁ γ₁ γ₂ D)))
    (hcommG : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (gFactor u w₁ b₁ b₂ β₁ γ₁ γ₂ D) (gFactor u w₂ b₁ b₂ β₁ γ₁ γ₂ D))) :
    zzExpProd (W.image (fun w ↦ s(u, w))) (boolSign b₁ * (γ₁ / 2)) *
        W.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommM *
        zzExpProd (W.image (fun w ↦ s(u, w))) (boolSign b₂ * (γ₁ / 2)) =
      W.noncommProd (fun w ↦ gFactor u w b₁ b₂ β₁ γ₁ γ₂ D) hcommG := by
  induction W using Finset.induction with
  | empty =>
    rw [Finset.image_empty, zzExpProd_empty, zzExpProd_empty, Finset.noncommProd_empty,
      Finset.noncommProd_empty, one_mul, mul_one]
  | insert a t hat ih =>
    have hua : u ≠ a := fun h ↦ hu (h ▸ Finset.mem_insert_self a t)
    have hu_t : u ∉ t := fun h ↦ hu (Finset.mem_insert_of_mem h)
    have ha_not : s(u, a) ∉ t.image (fun w ↦ s(u, w)) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro w hw heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, haw⟩ | ⟨hua', _⟩
      · exact hat (haw ▸ hw)
      · exact hua hua'
    have hcommM_t := hcommM.mono (Finset.subset_insert a t)
    have hcommG_t := hcommG.mono (Finset.subset_insert a t)
    rw [Finset.image_insert, zzExpProd_insert ha_not, zzExpProd_insert ha_not, zzOpSym2_mk,
      Finset.noncommProd_insert_of_notMem t a _ hcommM hat,
      Finset.noncommProd_insert_of_notMem t a _ hcommG hat]
    set Ea₁ := NormedSpace.exp
      ((-Complex.I * ((boolSign b₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ a))
    set Ea₂ := NormedSpace.exp
      ((-Complex.I * ((boolSign b₂ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ a))
    set Et₁ := zzExpProd (t.image (fun w ↦ s(u, w))) (boolSign b₁ * (γ₁ / 2))
    set Et₂ := zzExpProd (t.image (fun w ↦ s(u, w))) (boolSign b₂ * (γ₁ / 2))
    have hcomm_Et1_Ma : Commute Et₁ (mTildeFactor u a β₁ γ₁ γ₂ D) := by
      have hstar : Et₁ = t.noncommProd
          (fun w ↦ NormedSpace.exp
            ((-Complex.I * ((boolSign b₁ * (γ₁ / 2) : ℝ) : ℂ)) • (sigmaZ u * sigmaZ w)))
          (fun _ _ _ _ _ ↦ by
            dsimp only [Function.onFun]
            rw [← zzOpSym2_mk, ← zzOpSym2_mk, ← zzExpProd_singleton, ← zzExpProd_singleton]
            exact zzExpProd_comm _ _ _ _) :=
        zzExpProd_star_eq_noncommProd hu_t _ _
      rw [hstar]
      refine Finset.noncommProd_induction (p := fun M ↦ Commute M (mTildeFactor u a β₁ γ₁ γ₂ D))
        _ _ _ (fun _ _ h₁ h₂ ↦ h₁.mul_left h₂) (Commute.one_left _) fun w hw ↦ ?_
      have huw : u ≠ w := by rintro rfl; exact hu_t hw
      have hwa : w ≠ a := by rintro rfl; exact hat hw
      exact commute_exp_zz_mTildeFactor huw hua hwa _ β₁ γ₁ γ₂ D
    have hcomm_Ea2_Mt : Commute Ea₂
        (t.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommM_t) := by
      refine Finset.noncommProd_induction (p := fun M ↦ Commute Ea₂ M) _ _ _
        (fun _ _ h₁ h₂ ↦ h₁.mul_right h₂) (Commute.one_right _) fun w hw ↦ ?_
      have huw : u ≠ w := by rintro rfl; exact hu_t hw
      have haw : a ≠ w := by rintro rfl; exact hat hw
      exact commute_exp_zz_mTildeFactor hua huw haw _ β₁ γ₁ γ₂ D
    have hcomm_Ea2_Et1 : Commute Ea₂ Et₁ := by
      dsimp only [Ea₂, Et₁]
      rw [← zzOpSym2_mk, ← zzExpProd_singleton]
      exact zzExpProd_comm _ _ _ _
    calc
      Ea₁ * Et₁ * (mTildeFactor u a β₁ γ₁ γ₂ D *
            t.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommM_t) * (Ea₂ * Et₂)
          = Ea₁ * (Et₁ * mTildeFactor u a β₁ γ₁ γ₂ D) *
              (t.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommM_t * Ea₂) * Et₂ := by
              simp only [Matrix.mul_assoc]
      _ = Ea₁ * (mTildeFactor u a β₁ γ₁ γ₂ D * Et₁) *
            (Ea₂ * t.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommM_t) * Et₂ := by
            rw [hcomm_Et1_Ma.eq, ← hcomm_Ea2_Mt.eq]
      _ = Ea₁ * mTildeFactor u a β₁ γ₁ γ₂ D * (Et₁ * Ea₂) *
            t.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommM_t * Et₂ := by
            simp only [Matrix.mul_assoc]
      _ = (Ea₁ * mTildeFactor u a β₁ γ₁ γ₂ D * Ea₂) *
            (Et₁ * t.noncommProd (fun w ↦ mTildeFactor u w β₁ γ₁ γ₂ D) hcommM_t * Et₂) := by
            rw [← hcomm_Ea2_Et1.eq]; simp only [Matrix.mul_assoc]
      _ = gFactor u a b₁ b₂ β₁ γ₁ γ₂ D *
            t.noncommProd (fun w ↦ gFactor u w b₁ b₂ β₁ γ₁ γ₂ D) hcommG_t := by
            rw [ih hu_t hcommM_t hcommG_t, gFactor_eq]

/-- Master Factorization applied to `W.noncommProd (gFactor u · b₁ b₂) * Q`. -/
theorem trace_noncommProd_gFactor_mul {S₀ W : Finset V} {u : V}
    (huS : u ∈ S₀) (hdisj : Disjoint S₀ W)
    {Q : Matrix (V → Bool) (V → Bool) ℂ} (hQ : ActsOn S₀ Q)
    (b₁ b₂ : Bool) (β₁ γ₁ γ₂ : ℝ) (D : ℕ)
    (hcommG : (W : Set V).Pairwise (fun w₁ w₂ ↦
      Commute (gFactor u w₁ b₁ b₂ β₁ γ₁ γ₂ D) (gFactor u w₂ b₁ b₂ β₁ γ₁ γ₂ D))) :
    (initialState V *
        (W.noncommProd (fun w ↦ gFactor u w b₁ b₂ β₁ γ₁ γ₂ D) hcommG * Q)).trace =
      gWeight b₁ b₂ β₁ γ₁ γ₂ D ^ W.card * (initialState V * Q).trace := by
  classical
  let A : V → Matrix (V → Bool) (V → Bool) ℂ := fun w ↦
    if h : u ≠ w then Classical.choose (gFactor_decomp h b₁ b₂ β₁ γ₁ γ₂ D) else 0
  let B : V → Matrix (V → Bool) (V → Bool) ℂ := fun w ↦
    if h : u ≠ w then
      Classical.choose (Classical.choose_spec (gFactor_decomp h b₁ b₂ β₁ γ₁ γ₂ D))
    else 0
  have hspec : ∀ w ∈ W,
      gFactor u w b₁ b₂ β₁ γ₁ γ₂ D = A w + B w * sigmaZ u ∧
      ActsOn ({w} : Finset V) (A w) ∧
      ActsOn ({w} : Finset V) (B w) ∧
      (initialState V * A w).trace = gWeight b₁ b₂ β₁ γ₁ γ₂ D ∧
      (initialState V * B w).trace = 0 := by
    intro w hw
    have huw : u ≠ w := by rintro rfl; exact Finset.disjoint_left.mp hdisj huS hw
    have hsp := Classical.choose_spec (Classical.choose_spec (gFactor_decomp huw b₁ b₂ β₁ γ₁ γ₂ D))
    dsimp only [A, B]
    split_ifs
    exact hsp
  have hcommAB : (W : Set V).Pairwise
      (fun w₁ w₂ ↦ Commute (A w₁ + B w₁ * sigmaZ u) (A w₂ + B w₂ * sigmaZ u)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [← (hspec w₁ hw₁).1, ← (hspec w₂ hw₂).1]
    exact hcommG hw₁ hw₂ hne
  have hprod_eq : W.noncommProd (fun w ↦ gFactor u w b₁ b₂ β₁ γ₁ γ₂ D) hcommG =
      W.noncommProd (fun w ↦ A w + B w * sigmaZ u) hcommAB :=
    Finset.noncommProd_congr rfl (fun w hw ↦ (hspec w hw).1) hcommG
  rw [hprod_eq, trace_initialState_noncommProd_add_zero hdisj
    ((actsOn_sigmaZ u).mono (Finset.singleton_subset_iff.mpr huS)) hQ
    (fun w hw ↦ (hspec w hw).2.1) (fun w hw ↦ (hspec w hw).2.2.1)
    (fun w hw ↦ (hspec w hw).2.2.2.2) hcommAB]
  have htr : ∏ w ∈ W, (initialState V * A w).trace = gWeight b₁ b₂ β₁ γ₁ γ₂ D ^ W.card := by
    rw [Finset.prod_congr rfl (fun w hw ↦ (hspec w hw).2.2.2.1), Finset.prod_const]
  rw [htr]

end LocalFactors

end Papers.arxiv_2101_05513
