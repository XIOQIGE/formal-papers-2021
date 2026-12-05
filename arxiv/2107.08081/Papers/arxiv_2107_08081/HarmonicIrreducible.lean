module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08081.RudinReal

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# $SO(n)$-Irreducibility of Real Harmonic Polynomials $H(d, n)$

This file proves that for every dimension $n \in \mathbb{N}$ and degree $d \in \mathbb{N}$, the
space `harmonicInHomogeneous n d` ($H(d, n)$) of real harmonic homogeneous polynomials has no
proper nonzero $SO(n)$-invariant submodule (`harmonicInHomogeneous_isIrreducible_so`). This
irreducibility theorem underpins §1.5 Remark (b) and §1.9 (Domokos's $SO(n)$-equivariant embedding
$H(n, n) \hookrightarrow V$) of Mustapha Raïs, *Discriminants et sommes de carrés*
(`arXiv:2107.08081v1`). All proofs use only standard Lean axioms.

## Main declarations

* `harmonicSOAction`, `eval_harmonicSOAction`: the linear $SO(n)$-action on
  `harmonicInHomogeneous n d` given by `(g • p)(x) = p(g *ᵥ x)`.
* `harmonicInHomogeneous_isIrreducible_so`: every $SO(n)$-invariant submodule
  `W ≤ harmonicInHomogeneous n d` satisfies `W = ⊥ ∨ W = ⊤`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open MeasureTheory Metric Module Set BigOperators
open scoped InnerProductSpace Matrix RealInnerProductSpace

theorem soMulTransposeEqOne {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp g.2.1
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu

theorem continuous_eval_realSphere {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p) := by
  have h1 : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (x : EuclideanSpace ℝ (Fin n)).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp (p + q)) =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p +
          MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp q := by ext x; simp
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp (p * MvPolynomial.X i)) =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p *
          (x : EuclideanSpace ℝ (Fin n)).ofLp i := by ext x; simp
    rw [this]; exact hp.mul ((continuous_apply i).comp h1)

theorem integrable_eval_mul_realSphere {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p *
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp q)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  ((continuous_eval_realSphere p).mul
    (continuous_eval_realSphere q)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- `SO(n)` action on `harmonicInHomogeneous n d`: `(g • p)(x) = p(g *ᵥ x)`. -/
noncomputable def harmonicSOAction {n d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    harmonicInHomogeneous n d →ₗ[ℝ] harmonicInHomogeneous n d where
  toFun p :=
    ⟨⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) p.1.1, p.1.2.linearSubst _⟩,
      mem_harmonicInHomogeneous_iff.mpr
        (MvPolynomial.linearSubst_mem_harmonicSubmodule (soMulTransposeEqOne g)
          (mem_harmonicInHomogeneous_iff.mp p.2))⟩
  map_add' p q := Subtype.ext <| Subtype.ext <| map_add _ p.1.1 q.1.1
  map_smul' r p := Subtype.ext <| Subtype.ext <| by
    change MvPolynomial.linearSubst _ (r • p.1.1) = r • MvPolynomial.linearSubst _ p.1.1
    exact map_smul _ r p.1.1

@[simp]
theorem coe_harmonicSOAction {n d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (p : harmonicInHomogeneous n d) :
    ((harmonicSOAction g p).1 : MvPolynomial.homogeneousSubmodule (Fin n) ℝ d) =
      ⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) p.1.1,
        p.1.2.linearSubst _⟩ := by rfl

theorem eval_harmonicSOAction {n d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (p : harmonicInHomogeneous n d) (x : Fin n → ℝ) :
    MvPolynomial.eval x (harmonicSOAction g p).1.1 =
      MvPolynomial.eval ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) p.1.1 := by
  dsimp only [harmonicSOAction, LinearMap.coe_mk, AddHom.coe_mk]
  rw [MvPolynomial.eval_linearSubst]

theorem realSphereL2Inner_harmonicSOAction {n d : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (p q : harmonicInHomogeneous n d) :
    realSphereL2Inner (harmonicSOAction g p).1 (harmonicSOAction g q).1 =
      realSphereL2Inner p.1 q.1 :=
  realSphereL2Inner_linearSubst_so g p.1 q.1

/-! ### Case $n = 2$: Explicit Real Binary Harmonic Basis $(u_d, v_d)$ -/

private noncomputable def binHarmPair : ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let pq := binHarmPair k
    (MvPolynomial.X 0 * pq.1 - MvPolynomial.X 1 * pq.2,
     MvPolynomial.X 0 * pq.2 + MvPolynomial.X 1 * pq.1)

private lemma binHarmPair_isHomogeneous (d : ℕ) :
    (binHarmPair d).1.IsHomogeneous d ∧ (binHarmPair d).2.IsHomogeneous d := by
  induction d with
  | zero =>
    exact ⟨MvPolynomial.isHomogeneous_one _ _, MvPolynomial.isHomogeneous_zero _ _ 0⟩
  | succ k ih =>
    dsimp only [binHarmPair]
    have hX0 := MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)
    have hX1 := MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)
    exact ⟨by simpa [add_comm] using (hX0.mul ih.1).sub (hX1.mul ih.2),
      by simpa [add_comm] using (hX0.mul ih.2).add (hX1.mul ih.1)⟩

private lemma binHarmPair_pderiv (k : ℕ) :
    MvPolynomial.pderiv 0 (binHarmPair (k + 1)).1 =
      MvPolynomial.C ((k : ℝ) + 1) * (binHarmPair k).1 ∧
    MvPolynomial.pderiv 1 (binHarmPair (k + 1)).1 =
      -(MvPolynomial.C ((k : ℝ) + 1) * (binHarmPair k).2) ∧
    MvPolynomial.pderiv 0 (binHarmPair (k + 1)).2 =
      MvPolynomial.C ((k : ℝ) + 1) * (binHarmPair k).2 ∧
    MvPolynomial.pderiv 1 (binHarmPair (k + 1)).2 =
      MvPolynomial.C ((k : ℝ) + 1) * (binHarmPair k).1 := by
  induction k with
  | zero =>
    dsimp [binHarmPair]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  | succ m ih =>
    rcases ih with ⟨ih0c, ih1c, ih0s, ih1s⟩
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    have h10 : (0 : Fin 2) ≠ 1 := by decide
    have hd0X0 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) = 1 :=
      MvPolynomial.pderiv_X_self _
    have hd0X1 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = 0 :=
      MvPolynomial.pderiv_X_of_ne h01
    have hd1X0 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) = 0 :=
      MvPolynomial.pderiv_X_of_ne h10
    have hd1X1 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = 1 :=
      MvPolynomial.pderiv_X_self _
    have hc_def : (binHarmPair (m + 2)).1 =
        MvPolynomial.X 0 * (binHarmPair (m + 1)).1 -
          MvPolynomial.X 1 * (binHarmPair (m + 1)).2 := rfl
    have hs_def : (binHarmPair (m + 2)).2 =
        MvPolynomial.X 0 * (binHarmPair (m + 1)).2 +
          MvPolynomial.X 1 * (binHarmPair (m + 1)).1 := rfl
    have hc_prev : (binHarmPair (m + 1)).1 =
        MvPolynomial.X 0 * (binHarmPair m).1 - MvPolynomial.X 1 * (binHarmPair m).2 := rfl
    have hs_prev : (binHarmPair (m + 1)).2 =
        MvPolynomial.X 0 * (binHarmPair m).2 + MvPolynomial.X 1 * (binHarmPair m).1 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc_def, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hd0X0, hd0X1,
        ih0c, ih0s, hc_prev]; push_cast; simp only [map_add, map_one]; ring
    · rw [hc_def, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hd1X0, hd1X1,
        ih1c, ih1s, hs_prev]; push_cast; simp only [map_add, map_one]; ring
    · rw [hs_def, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hd0X0, hd0X1,
        ih0s, ih0c, hs_prev]; push_cast; simp only [map_add, map_one]; ring
    · rw [hs_def, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hd1X0, hd1X1,
        ih1s, ih1c, hc_prev]; push_cast; simp only [map_add, map_one]; ring

private lemma binHarmPair_mem_harmonic (d : ℕ) :
    (⟨(binHarmPair d).1, (binHarmPair_isHomogeneous d).1⟩ :
      MvPolynomial.homogeneousSubmodule (Fin 2) ℝ d) ∈ harmonicInHomogeneous 2 d ∧
    (⟨(binHarmPair d).2, (binHarmPair_isHomogeneous d).2⟩ :
      MvPolynomial.homogeneousSubmodule (Fin 2) ℝ d) ∈ harmonicInHomogeneous 2 d := by
  rw [mem_harmonicInHomogeneous_iff, mem_harmonicInHomogeneous_iff,
    MvPolynomial.mem_harmonicSubmodule_iff, MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨⟨(binHarmPair_isHomogeneous d).1, ?_⟩, ⟨(binHarmPair_isHomogeneous d).2, ?_⟩⟩
  · match d with
    | 0 => exact (binHarmPair_isHomogeneous 0).1.laplacian_eq_zero_of_le_one (by omega)
    | 1 => exact (binHarmPair_isHomogeneous 1).1.laplacian_eq_zero_of_le_one (by omega)
    | m + 2 =>
      rw [MvPolynomial.laplacian_apply, Fin.sum_univ_two]
      rcases binHarmPair_pderiv (m + 1) with ⟨h0c, h1c, _, _⟩
      rcases binHarmPair_pderiv m with ⟨h0c', _, _, h1s'⟩
      rw [h0c, h1c, map_neg, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul, h0c', h1s']
      ring
  · match d with
    | 0 => exact (binHarmPair_isHomogeneous 0).2.laplacian_eq_zero_of_le_one (by omega)
    | 1 => exact (binHarmPair_isHomogeneous 1).2.laplacian_eq_zero_of_le_one (by omega)
    | m + 2 =>
      rw [MvPolynomial.laplacian_apply, Fin.sum_univ_two]
      rcases binHarmPair_pderiv (m + 1) with ⟨_, _, h0s, h1s⟩
      rcases binHarmPair_pderiv m with ⟨_, h1c', h0s', _⟩
      rw [h0s, h1s, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul, h0s', h1c']
      ring

private def rotSO2 (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ],
    Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> dsimp [Matrix.one_apply] <;>
        linarith [Real.cos_sq_add_sin_sq θ]),
    show (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
      by rw [Matrix.det_fin_two]; simp; linarith [Real.cos_sq_add_sin_sq θ]⟩

private lemma binHarmPair_linearSubst_rotSO2 (d : ℕ) (θ : ℝ) :
    MvPolynomial.linearSubst (rotSO2 θ : Matrix (Fin 2) (Fin 2) ℝ) (binHarmPair d).1 =
      MvPolynomial.C (Real.cos (d * θ)) * (binHarmPair d).1 -
        MvPolynomial.C (Real.sin (d * θ)) * (binHarmPair d).2 ∧
    MvPolynomial.linearSubst (rotSO2 θ : Matrix (Fin 2) (Fin 2) ℝ) (binHarmPair d).2 =
      MvPolynomial.C (Real.sin (d * θ)) * (binHarmPair d).1 +
        MvPolynomial.C (Real.cos (d * θ)) * (binHarmPair d).2 := by
  induction d with
  | zero =>
    simp [binHarmPair]
  | succ k ih =>
    have hX0 : MvPolynomial.linearSubst (rotSO2 θ : Matrix (Fin 2) (Fin 2) ℝ)
        (MvPolynomial.X 0) =
        MvPolynomial.C (Real.cos θ) * MvPolynomial.X 0 -
          MvPolynomial.C (Real.sin θ) * MvPolynomial.X 1 := by
      rw [MvPolynomial.linearSubst_X, Fin.sum_univ_two]
      dsimp [rotSO2]; simp [sub_eq_add_neg]
    have hX1 : MvPolynomial.linearSubst (rotSO2 θ : Matrix (Fin 2) (Fin 2) ℝ)
        (MvPolynomial.X 1) =
        MvPolynomial.C (Real.sin θ) * MvPolynomial.X 0 +
          MvPolynomial.C (Real.cos θ) * MvPolynomial.X 1 := by
      rw [MvPolynomial.linearSubst_X, Fin.sum_univ_two]
      dsimp [rotSO2]
    have hcos : MvPolynomial.C (Real.cos (((k : ℕ) + 1 : ℕ) * θ) : ℝ) =
        (MvPolynomial.C (Real.cos (k * θ)) * MvPolynomial.C (Real.cos θ) -
          MvPolynomial.C (Real.sin (k * θ)) * MvPolynomial.C (Real.sin θ) :
          MvPolynomial (Fin 2) ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add, map_sub, map_mul, map_mul]
    have hsin : MvPolynomial.C (Real.sin (((k : ℕ) + 1 : ℕ) * θ) : ℝ) =
        (MvPolynomial.C (Real.sin (k * θ)) * MvPolynomial.C (Real.cos θ) +
          MvPolynomial.C (Real.cos (k * θ)) * MvPolynomial.C (Real.sin θ) :
          MvPolynomial (Fin 2) ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add, map_add, map_mul, map_mul]
    have hc_def : (binHarmPair (k + 1)).1 =
        MvPolynomial.X 0 * (binHarmPair k).1 - MvPolynomial.X 1 * (binHarmPair k).2 := rfl
    have hs_def : (binHarmPair (k + 1)).2 =
        MvPolynomial.X 0 * (binHarmPair k).2 + MvPolynomial.X 1 * (binHarmPair k).1 := rfl
    refine ⟨?_, ?_⟩
    · rw [hc_def, map_sub, map_mul, map_mul, hX0, hX1, ih.1, ih.2, hcos, hsin, hs_def]; ring
    · rw [hs_def, map_add, map_mul, map_mul, hX0, hX1, ih.1, ih.2, hcos, hsin, hc_def]; ring

private lemma harmonicInHomogeneous_two_irreducible {d : ℕ} (hd : 1 ≤ d)
    (W : Submodule ℝ (harmonicInHomogeneous 2 d))
    (hW_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (w : W),
      harmonicSOAction g w.1 ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have hdim : Module.finrank ℝ (harmonicInHomogeneous 2 d) = 2 := by
    rw [finrank_harmonicInHomogeneous]
    by_cases hd1 : d ≤ 1
    · have hd_eq : d = 1 := by omega
      subst hd_eq
      rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin]
      simp [Nat.multichoose_eq]
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin, Nat.multichoose_eq,
        Nat.multichoose_eq]
      have h1 : (2 + (e + 2) - 1).choose (e + 2) = e + 3 := by
        rw [show 2 + (e + 2) - 1 = (e + 2) + 1 by omega, Nat.choose_succ_self_right]
      have h2 : (2 + e - 1).choose e = e + 1 := by
        rw [show 2 + e - 1 = e + 1 by omega, Nat.choose_succ_self_right]
      rw [h1, h2]; omega
  let u : harmonicInHomogeneous 2 d :=
    ⟨⟨(binHarmPair d).1, (binHarmPair_isHomogeneous d).1⟩, (binHarmPair_mem_harmonic d).1⟩
  let v : harmonicInHomogeneous 2 d :=
    ⟨⟨(binHarmPair d).2, (binHarmPair_isHomogeneous d).2⟩, (binHarmPair_mem_harmonic d).2⟩
  let θ : ℝ := Real.pi / (2 * (d : ℝ))
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hdθ : (d : ℝ) * θ = Real.pi / 2 := by dsimp [θ]; field_simp [hd_ne]
  let J := harmonicSOAction (d := d) (rotSO2 θ)
  have hJu : J u = -v := by
    apply Subtype.ext; apply Subtype.ext
    change MvPolynomial.linearSubst (rotSO2 θ : Matrix (Fin 2) (Fin 2) ℝ) (binHarmPair d).1 =
      -(binHarmPair d).2
    rw [(binHarmPair_linearSubst_rotSO2 d θ).1, hdθ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hJv : J v = u := by
    apply Subtype.ext; apply Subtype.ext
    change MvPolynomial.linearSubst (rotSO2 θ : Matrix (Fin 2) (Fin 2) ℝ) (binHarmPair d).2 =
      (binHarmPair d).1
    rw [(binHarmPair_linearSubst_rotSO2 d θ).2, hdθ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hev10 : ∀ k : ℕ,
      MvPolynomial.eval ![1, 0] (binHarmPair k).1 = 1 ∧
      MvPolynomial.eval ![1, 0] (binHarmPair k).2 = 0 := fun k ↦ by
    induction k with
    | zero => simp [binHarmPair]
    | succ m ih => simp [binHarmPair, ih.1, ih.2]
  have hli_uv : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    have hev1 := congrArg (fun p : harmonicInHomogeneous 2 d ↦ MvPolynomial.eval ![1, 0] p.1.1) hc
    have hev2 := congrArg (fun p : harmonicInHomogeneous 2 d ↦
      MvPolynomial.eval ![1, 0] (J p).1.1) hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, map_zero,
      hJu, hJv] at hev1 hev2
    simp only [Submodule.coe_add, SetLike.val_smul, Submodule.coe_neg, ZeroMemClass.coe_zero,
      MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_neg, map_zero, MvPolynomial.eval_C,
      (hev10 d).1, (hev10 d).2, u, v] at hev1 hev2
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have hspan_top : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli_uv).trans (by simp [hdim]))
  have hJ2 : ∀ p : harmonicInHomogeneous 2 d, J (J p) = -p := fun p ↦ by
    have hp : p ∈ Submodule.span ℝ (Set.range ![u, v]) := by rw [hspan_top]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hp
    obtain ⟨c, rfl⟩ := hp
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, hJu, hJv,
      map_neg, smul_neg, neg_add]
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  · right
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hW0
    have hJwW : J w ∈ W := hW_inv (rotSO2 θ) ⟨w, hwW⟩
    have hli_w : LinearIndependent ℝ ![w, J w] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      rw [Fin.sum_univ_two] at ha
      have haJ := congrArg J ha
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, hJ2 w, map_zero,
        smul_neg] at ha haJ
      have hsq0 : (a 0 ^ 2 + a 1 ^ 2) • w = 0 := by
        have h1 : a 0 • (a 0 • w + a 1 • J w) - a 1 • (a 0 • J w + -(a 1 • w)) = 0 := by
          rw [ha, haJ, smul_zero, smul_zero, sub_zero]
        calc (a 0 ^ 2 + a 1 ^ 2) • w
            = a 0 • (a 0 • w + a 1 • J w) - a 1 • (a 0 • J w + -(a 1 • w)) := by module
          _ = 0 := h1
      have hnum : a 0 ^ 2 + a 1 ^ 2 = 0 := (smul_eq_zero.mp hsq0).resolve_right hw0
      intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith
    have hle : Submodule.span ℝ (Set.range ![w, J w]) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact hwW; exact hJwW]
    have h2_le : 2 ≤ Module.finrank ℝ W := by
      have hc : Module.finrank ℝ (Submodule.span ℝ (Set.range ![w, J w])) = 2 :=
        (finrank_span_eq_card hli_w).trans (by simp)
      linarith [Submodule.finrank_mono hle]
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) (by omega))

/-! ### Case $n \ge 3$: Zonal Harmonics and $SO(n-1)$-Invariants -/

/-- Embed `g' ∈ SO(m)` into `SO(m + 1)` fixing coordinate `0 : Fin (m + 1)`. -/
private def stabSO {m : ℕ} (g' : Matrix.specialOrthogonalGroup (Fin m) ℝ) :
    Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ :=
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr (Nat.one_add m))
  let B : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 0 (g' : Matrix (Fin m) (Fin m) ℝ)
  ⟨Matrix.reindex e e B,
    Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hBBt : B * Bᵀ = 1 := by
        dsimp only [B]
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
        simp [soMulTransposeEqOne g']
      ext i j
      have h := congrFun (congrFun hBBt (e.symm i)) (e.symm j)
      rw [Matrix.mul_apply, ← e.symm.sum_comp] at h
      simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h),
    show (Matrix.reindex e e B).det = 1 by
      rw [Matrix.det_reindex_self]
      dsimp only [B]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]; exact g'.2.2⟩

private lemma stabSO_mulVec_cons {m : ℕ} (g' : Matrix.specialOrthogonalGroup (Fin m) ℝ)
    (t : ℝ) (y : Fin m → ℝ) :
    (stabSO g' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ Fin.cons t y =
      Fin.cons t ((g' : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr (Nat.one_add m))
  let B : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 0 (g' : Matrix (Fin m) (Fin m) ℝ)
  have he0 : e.symm 0 = Sum.inl 0 := by apply e.injective; rfl
  have he_succ (i : Fin m) : e.symm i.succ = Sum.inr i := by
    apply e.injective; dsimp [e]; ext; simp
  ext r; refine Fin.cases ?_ (fun i ↦ ?_) r
  · rw [Fin.cons_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    change B (e.symm 0) (e.symm 0) * t + ∑ x : Fin m, B (e.symm 0) (e.symm x.succ) * y x = t
    rw [he0]
    have hsum0 : ∑ x : Fin m, B (Sum.inl 0) (e.symm x.succ) * y x = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [he_succ x]; simp [B]
    rw [hsum0]; simp [B]
  · rw [Fin.cons_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    change B (e.symm i.succ) (e.symm 0) * t +
      ∑ x : Fin m, B (e.symm i.succ) (e.symm x.succ) * y x =
        ((g' : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) i
    rw [he_succ i, he0]
    simp only [B, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, zero_add, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [he_succ x]; simp

/-- For `2 ≤ m`, any `SO(m)`-invariant homogeneous polynomial `q` of degree `e` in `m` variables is
`0` when `e` is odd, and `C c * normSq ^ (e / 2)` when `e` is even. -/
private lemma so_invariant_homogeneous_eq_normSq_pow {m e : ℕ} (hm : 2 ≤ m)
    (q : MvPolynomial (Fin m) ℝ) (hq_hom : q.IsHomogeneous e)
    (hq_so : ∀ (g' : Matrix.specialOrthogonalGroup (Fin m) ℝ) (y : Fin m → ℝ),
      MvPolynomial.eval ((g' : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) q = MvPolynomial.eval y q) :
    (Odd e → q = 0) ∧
    (Even e → ∃ c : ℝ, q = MvPolynomial.C c * MvPolynomial.normSq (Fin m) ℝ ^ (e / 2)) := by
  have hm1 : 1 ≤ m := by omega
  constructor
  · rintro ⟨j, rfl⟩
    let S : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.diagonal fun i : Fin m ↦ if (i : ℕ) < 2 then -1 else 1
    have hS_orth : S ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose,
        Matrix.diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b
      · subst hab; simp; split_ifs <;> norm_num
      · simp [hab]
    have hS_det : S.det = 1 := by
      rw [Matrix.det_diagonal]
      let s₂ : Finset (Fin m) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hdisj : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; cases h
      rw [← Finset.prod_subset (Finset.subset_univ s₂)]
      · rw [Finset.prod_pair hdisj]; norm_num
      · intro i _ his
        have hge : ¬ (i : ℕ) < 2 := by
          intro hlt
          have : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
          rcases this with h0 | h1
          · exact his (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
          · exact his (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h1))))
        simp [hge]
    let gS : Matrix.specialOrthogonalGroup (Fin m) ℝ := ⟨S, hS_orth, hS_det⟩
    let e₀ : Fin m → ℝ := Pi.single ⟨0, hm1⟩ 1
    have hSe₀ : S *ᵥ e₀ = (-1 : ℝ) • e₀ := by
      ext i
      dsimp only [S, e₀]
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = ⟨0, hm1⟩
      · subst hi; simp
      · simp [hi]
    have he₀_zero : MvPolynomial.eval e₀ q = 0 := by
      have h1 := hq_so gS e₀
      change MvPolynomial.eval (S *ᵥ e₀) q = MvPolynomial.eval e₀ q at h1
      rw [hSe₀, hq_hom.eval_smul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at h1
      linarith
    obtain ⟨c, hc⟩ := exists_const_mul_sum_sq_pow_of_so_invariant hm1 (k := 2 * j + 1)
      (F := fun y ↦ (MvPolynomial.eval y q) ^ 2)
      (fun g' y ↦ by rw [hq_so g' y])
      (fun t y ↦ by rw [hq_hom.eval_smul]; ring)
    have hc0 : c = 0 := by
      have h := hc e₀
      have hsum1 : ∑ i : Fin m, e₀ i ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨0, hm1⟩]
        · simp [e₀]
        · intro i _ hi; simp [e₀, hi]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [he₀_zero, zero_pow (by norm_num), hsum1, one_pow, mul_one] at h
      exact h.symm
    refine hq_hom.eq_zero_of_forall_eval_eq_zero fun y ↦ ?_
    have hy := hc y; rw [hc0, zero_mul] at hy; exact sq_eq_zero_iff.mp hy
  · rintro ⟨j, rfl⟩
    rw [show (j + j) / 2 = j by omega]
    rw [← two_mul] at hq_hom
    obtain ⟨c, hc⟩ := exists_const_mul_sum_sq_pow_of_so_invariant hm1 (k := j)
      (F := fun y ↦ MvPolynomial.eval y q) hq_so
      (fun t y ↦ by rw [hq_hom.eval_smul])
    refine ⟨c, MvPolynomial.funext fun y ↦ ?_⟩
    rw [hc y, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_normSq]

/-- Any `SO(m)`-stabilizer-invariant polynomial in `harmonicInHomogeneous (m + 1) d` (`2 ≤ m`) that
vanishes at `e₀ = Pi.single 0 1` is `0`. -/
private lemma zonal_harmonic_unique_of_eval_zero {m d : ℕ} (hm : 2 ≤ m)
    (p : harmonicInHomogeneous (m + 1) d)
    (hp_stab : ∀ g' : Matrix.specialOrthogonalGroup (Fin m) ℝ,
      harmonicSOAction (stabSO g') p = p)
    (hp_zero : MvPolynomial.eval (Pi.single 0 1) p.1.1 = 0) :
    p = 0 := by
  let e := MvPolynomial.finSuccEquiv ℝ m
  let q : ℕ → MvPolynomial (Fin m) ℝ := fun k ↦ (e p.1.1).coeff k
  have hp_hom : p.1.1.IsHomogeneous d := p.1.2
  have hq_hom_and_deg : (∀ k ≤ d, (q k).IsHomogeneous (d - k)) ∧ (∀ k, d < k → q k = 0) := by
    have hwt (t : Fin m →₀ ℕ) (k : ℕ) : ((t.cons k).weight fun _ ↦ 1) =
        k + (t.weight fun _ ↦ 1) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ,
        Finsupp.cons_zero, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.cons_succ, smul_eq_mul, mul_one]
    refine ⟨fun k hk t ht ↦ ?_, fun k hk ↦ MvPolynomial.ext (q k) 0 fun t ↦ ?_⟩
    · dsimp only [q] at ht
      rw [MvPolynomial.finSuccEquiv_coeff_coeff] at ht
      have hd : ((t.cons k).weight fun _ ↦ 1) = d := hp_hom ht
      change (t.weight fun _ ↦ 1) = d - k
      rw [hwt] at hd; omega
    · dsimp only [q]
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      change p.1.1.coeff (t.cons k) = 0
      by_contra hne
      have hd : ((t.cons k).weight fun _ ↦ 1) = d := hp_hom hne
      rw [hwt] at hd; omega
  have hq_so (k : ℕ) (g' : Matrix.specialOrthogonalGroup (Fin m) ℝ) (y : Fin m → ℝ) :
      MvPolynomial.eval ((g' : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) (q k) =
        MvPolynomial.eval y (q k) := by
    let Py : Polynomial ℝ := (e p.1.1).map (MvPolynomial.eval y)
    let Pg : Polynomial ℝ :=
      (e p.1.1).map (MvPolynomial.eval ((g' : Matrix (Fin m) (Fin m) ℝ) *ᵥ y))
    have hpoly_eq : Pg = Py := by
      refine Polynomial.funext fun t ↦ ?_
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' y t p.1.1
      have h2 := MvPolynomial.eval_eq_eval_mv_eval'
        ((g' : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) t p.1.1
      dsimp only [Py, Pg]
      change Polynomial.eval t (Polynomial.map (MvPolynomial.eval _) (e p.1.1)) =
        Polynomial.eval t (Polynomial.map (MvPolynomial.eval y) (e p.1.1))
      rw [← h2, ← h1, ← stabSO_mulVec_cons g' t y, ← eval_harmonicSOAction (stabSO g') p,
        hp_stab g']
    have hc := congrArg (fun P : Polynomial ℝ ↦ P.coeff k) hpoly_eq
    simpa [Py, Pg, q] using hc
  let Rm : MvPolynomial (Fin (m + 1)) ℝ := ∑ i : Fin m, MvPolynomial.X i.succ ^ 2
  have hexp : ∃ c : ℕ → ℝ, p.1.1 =
      ∑ j ∈ Finset.range (d / 2 + 1),
        MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (d - 2 * j) * Rm ^ j := by
    have hq_even : ∀ j ≤ d / 2, ∃ cj : ℝ,
        q (d - 2 * j) = MvPolynomial.C cj * MvPolynomial.normSq (Fin m) ℝ ^ j := fun j hj ↦ by
      have hle : d - 2 * j ≤ d := Nat.sub_le _ _
      have hsub : d - (d - 2 * j) = 2 * j := by omega
      have hhom_k : (q (d - 2 * j)).IsHomogeneous (2 * j) := by
        have hh := hq_hom_and_deg.1 (d - 2 * j) hle
        rwa [hsub] at hh
      obtain ⟨cj, hcj⟩ := (so_invariant_homogeneous_eq_normSq_pow hm (q (d - 2 * j)) hhom_k
        (hq_so _)).2 ⟨j, two_mul j⟩
      exact ⟨cj, by simpa using hcj⟩
    have hq_even' : ∀ j : ℕ, ∃ cj : ℝ, j ≤ d / 2 →
        q (d - 2 * j) = MvPolynomial.C cj * MvPolynomial.normSq (Fin m) ℝ ^ j := fun j ↦
      if hj : j ≤ d / 2 then
        let ⟨cj, hcj⟩ := hq_even j hj
        ⟨cj, fun _ ↦ hcj⟩
      else ⟨0, fun h ↦ absurd h hj⟩
    choose c hc_spec using hq_even'
    refine ⟨c, ?_⟩
    apply e.injective
    have heC (r : ℝ) : e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      dsimp only [e]
      rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]; rfl
    have heX0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have heRm : e Rm = Polynomial.C (MvPolynomial.normSq (Fin m) ℝ) := by
      dsimp only [Rm]
      rw [map_sum, MvPolynomial.normSq_def, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_pow, MvPolynomial.finSuccEquiv_X_succ, Polynomial.C_pow]
    have he_term (j : ℕ) :
        e (MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (d - 2 * j) * Rm ^ j) =
          Polynomial.C (MvPolynomial.C (c j) * MvPolynomial.normSq (Fin m) ℝ ^ j) *
            Polynomial.X ^ (d - 2 * j) := by
      rw [map_mul, map_mul, map_pow, map_pow, heX0, heRm, heC, ← Polynomial.C_pow,
        mul_right_comm, ← Polynomial.C_mul]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [map_sum, ← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hkd : k ≤ d
    · by_cases hev : Even (d - k)
      · obtain ⟨j, hj_eq⟩ := hev
        have h2j : d - k = 2 * j := by omega
        have hk_eq : k = d - 2 * j := by omega
        have hj_le : j ≤ d / 2 := by omega
        rw [Finset.sum_eq_single j]
        · rw [he_term, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left hk_eq,
            mul_one]
          change q k = _
          rw [hk_eq]
          exact hc_spec j hj_le
        · intro j' hj'_mem hj'ne
          have hj'_le : j' ≤ d / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'_mem)
          have hne_exp : k ≠ d - 2 * j' := by omega
          rw [he_term, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne_exp,
            mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hodd : Odd (d - k) := Nat.not_even_iff_odd.mp hev
        have hqk0 : q k = 0 :=
          (so_invariant_homogeneous_eq_normSq_pow hm (q k) (hq_hom_and_deg.1 k hkd) (hq_so k)).1
            hodd
        change q k = _
        rw [hqk0]
        symm; refine Finset.sum_eq_zero fun j hj_mem ↦ ?_
        have hj_le : j ≤ d / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
        have hne_exp : k ≠ d - 2 * j := fun heq ↦ hev ⟨j, by omega⟩
        rw [he_term, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne_exp, mul_zero]
    · change q k = _
      rw [hq_hom_and_deg.2 k (by omega)]
      symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne_exp : k ≠ d - 2 * j := by omega
      rw [he_term, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne_exp, mul_zero]
  obtain ⟨c, hc_poly⟩ := hexp
  have hc0 : c 0 = 0 := by
    have hev := hp_zero
    rw [hc_poly, map_sum, Finset.sum_eq_single 0] at hev
    · simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.single_eq_same, one_pow] at hev
      exact hev
    · intro j _ hj0
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.single_eq_same,
        one_pow, mul_one, Rm, map_sum]
      have hRm0 : ∑ i : Fin m, ((Pi.single 0 1 : Fin (m + 1) → ℝ) i.succ) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp
      rw [hRm0, zero_pow hj0, mul_zero]
    · simp
  have hΔ : MvPolynomial.laplacian p.1.1 = 0 :=
    (MvPolynomial.mem_harmonicSubmodule_iff.mp (mem_harmonicInHomogeneous_iff.mp p.2)).2
  have hlap_term (a j : ℕ) :
      MvPolynomial.laplacian (MvPolynomial.X 0 ^ a * Rm ^ j) =
        (if 2 ≤ a then MvPolynomial.C ((a : ℝ) * ((a : ℝ) - 1)) * MvPolynomial.X 0 ^ (a - 2) *
          Rm ^ j else 0) +
        (if 1 ≤ j then MvPolynomial.C ((2 * j * (m + 2 * (j - 1)) : ℕ) : ℝ) *
          MvPolynomial.X 0 ^ a * Rm ^ (j - 1) else 0) := by
    rw [MvPolynomial.laplacian_apply, Fin.sum_univ_succ]
    have hp0_Rm : MvPolynomial.pderiv 0 (Rm ^ j) = 0 := by
      have hp0_R : MvPolynomial.pderiv 0 Rm = 0 := by
        dsimp only [Rm]; rw [map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i)]; simp
      cases j with
      | zero => simp
      | succ k => rw [MvPolynomial.pderiv_pow, hp0_R, mul_zero]
    have hterm0 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ a * Rm ^ j)) =
        if 2 ≤ a then MvPolynomial.C ((a : ℝ) * ((a : ℝ) - 1)) * MvPolynomial.X 0 ^ (a - 2) *
          Rm ^ j else 0 := by
      match a with
      | 0 => simp [hp0_Rm]
      | 1 =>
        simp only [pow_one, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, hp0_Rm,
          mul_zero, add_zero]; simp
      | b + 2 =>
        have hle : 2 ≤ b + 2 := by omega
        rw [ite_eq_left hle, show b + 2 - 2 = b by omega,
          MvPolynomial.pderiv_mul, hp0_Rm, mul_zero, add_zero, MvPolynomial.pderiv_pow,
          MvPolynomial.pderiv_X_self, mul_one, show b + 2 - 1 = b + 1 by omega]
        have hcast1 : ((b + 2 : ℕ) : MvPolynomial (Fin (m + 1)) ℝ) =
            MvPolynomial.C ((b + 2 : ℕ) : ℝ) := (map_natCast MvPolynomial.C (b + 2)).symm
        rw [mul_assoc, hcast1, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, hp0_Rm,
          mul_zero, add_zero, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
          show b + 1 - 1 = b by omega]
        have hcast2 : ((b + 1 : ℕ) : MvPolynomial (Fin (m + 1)) ℝ) =
            MvPolynomial.C ((b + 1 : ℕ) : ℝ) := (map_natCast MvPolynomial.C (b + 1)).symm
        have hc_eq : MvPolynomial.C ((b + 2 : ℕ) : ℝ) * MvPolynomial.C ((b + 1 : ℕ) : ℝ) =
            (MvPolynomial.C (((b + 2 : ℕ) : ℝ) * (((b + 2 : ℕ) : ℝ) - 1)) :
              MvPolynomial (Fin (m + 1)) ℝ) := by
          rw [← map_mul]; congr 1; push_cast; ring
        rw [hcast2, ← hc_eq]; ring
    have hsucc_X0 (i : Fin m) : MvPolynomial.pderiv i.succ
        (MvPolynomial.X 0 ^ a : MvPolynomial (Fin (m + 1)) ℝ) = 0 := by
      cases a with
      | zero => simp
      | succ k =>
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i).symm]; simp
    have hRm_rename : Rm = MvPolynomial.rename Fin.succ (MvPolynomial.normSq (Fin m) ℝ) := by
      dsimp only [Rm]; rw [MvPolynomial.normSq_def, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hterm_succ : (∑ i : Fin m,
        MvPolynomial.pderiv i.succ (MvPolynomial.pderiv i.succ (MvPolynomial.X 0 ^ a * Rm ^ j))) =
        if 1 ≤ j then MvPolynomial.C ((2 * j * (m + 2 * (j - 1)) : ℕ) : ℝ) *
          MvPolynomial.X 0 ^ a * Rm ^ (j - 1) else 0 := by
      have hfactor : (∑ i : Fin m, MvPolynomial.pderiv i.succ
          (MvPolynomial.pderiv i.succ (MvPolynomial.X 0 ^ a * Rm ^ j))) =
          MvPolynomial.X 0 ^ a *
            MvPolynomial.rename Fin.succ
              (MvPolynomial.laplacian (MvPolynomial.normSq (Fin m) ℝ ^ j)) := by
        rw [MvPolynomial.laplacian_apply, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MvPolynomial.pderiv_mul, hsucc_X0 i, zero_mul, zero_add, MvPolynomial.pderiv_mul,
          hsucc_X0 i, zero_mul, zero_add, hRm_rename, ← map_pow,
          MvPolynomial.pderiv_rename (Fin.succ_injective m),
          MvPolynomial.pderiv_rename (Fin.succ_injective m)]
      rw [hfactor]
      cases j with
      | zero => simp [MvPolynomial.laplacian_apply]
      | succ k =>
        rw [ite_eq_left (by omega), Nat.add_sub_cancel]
        have hlap_m := MvPolynomial.laplacian_normSq_pow_mul (σ := Fin m) (R := ℝ)
          (MvPolynomial.isHomogeneous_one (Fin m) ℝ) (by simp [MvPolynomial.laplacian_apply]) k
        simp only [mul_one, Fintype.card_fin, Nat.mul_zero, zero_add] at hlap_m
        rw [hlap_m, nsmul_eq_mul, map_mul, map_natCast, map_pow, ← hRm_rename]
        have hc_nat : (((2 * (k + 1) * (m + 2 * k) : ℕ) : MvPolynomial (Fin (m + 1)) ℝ)) =
            MvPolynomial.C ((2 * (k + 1) * (m + 2 * k) : ℕ) : ℝ) :=
          (map_natCast MvPolynomial.C _).symm
        rw [hc_nat]; ring
    rw [hterm0, hterm_succ]
  have hc_all : ∀ j ≤ d / 2, c j = 0 := by
    intro j
    induction j with
    | zero => intro _; exact hc0
    | succ k ih =>
      intro hk_le
      have hk0 : c k = 0 := ih (by omega)
      let i₀ : Fin m := ⟨0, by omega⟩
      let φT : MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] Polynomial ℝ :=
        MvPolynomial.aeval (Fin.cons 1 (Pi.single i₀ Polynomial.X))
      have hφ_X0 : φT (MvPolynomial.X 0) = 1 := by simp [φT]
      have hφ_Rm : φT Rm = Polynomial.X ^ 2 := by
        dsimp only [Rm, φT]; rw [map_sum, Finset.sum_eq_single i₀]
        · rw [map_pow, MvPolynomial.aeval_X, Fin.cons_succ, Pi.single_eq_same]
        · intro i _ hi
          rw [map_pow, MvPolynomial.aeval_X, Fin.cons_succ, Pi.single_eq_of_ne hi, zero_pow
            (by norm_num)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      have hφ_term (r : ℝ) (a b : ℕ) :
          φT (MvPolynomial.C r * MvPolynomial.X 0 ^ a * Rm ^ b) =
            Polynomial.C r * Polynomial.X ^ (2 * b) := by
        rw [map_mul, map_mul, map_pow, map_pow, hφ_X0, hφ_Rm, one_pow, mul_one,
          MvPolynomial.aeval_C, Polynomial.algebraMap_eq, ← pow_mul]
      have h0_poly := congrArg (fun Q ↦ (φT Q).coeff (2 * k)) hΔ
      rw [map_zero, Polynomial.coeff_zero, hc_poly, map_sum, map_sum,
        ← Polynomial.lcoeff_apply, map_sum] at h0_poly
      simp only [Polynomial.lcoeff_apply] at h0_poly
      have hsum_coeff : (∑ j' ∈ Finset.range (d / 2 + 1),
          (φT (MvPolynomial.laplacian
            (MvPolynomial.C (c j') * MvPolynomial.X 0 ^ (d - 2 * j') * Rm ^ j'))).coeff (2 * k)) =
          ((2 * (k + 1) * (m + 2 * k) : ℕ) : ℝ) * c (k + 1) := by
        rw [Finset.sum_eq_single (k + 1)]
        · have hlin2 : MvPolynomial.C (c (k + 1)) * MvPolynomial.X 0 ^ (d - 2 * (k + 1)) *
              Rm ^ (k + 1) =
              c (k + 1) • (MvPolynomial.X 0 ^ (d - 2 * (k + 1)) * Rm ^ (k + 1)) := by
            rw [MvPolynomial.smul_eq_C_mul, mul_assoc]
          rw [hlin2, map_smul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            hlap_term, map_add, Polynomial.coeff_add]
          have hfirst0 : (φT (if 2 ≤ d - 2 * (k + 1) then
              MvPolynomial.C (((d - 2 * (k + 1) : ℕ) : ℝ) * (((d - 2 * (k + 1) : ℕ) : ℝ) - 1)) *
                MvPolynomial.X 0 ^ (d - 2 * (k + 1) - 2) * Rm ^ (k + 1) else 0)).coeff (2 * k) =
              0 := by
            split_ifs
            · rw [hφ_term, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                ite_eq_right (by omega), mul_zero]
            · simp
          rw [hfirst0, zero_add, ite_eq_left (by omega), Nat.add_sub_cancel, hφ_term,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one, mul_comm]
        · intro j' _ hne2
          have hlin : MvPolynomial.C (c j') * MvPolynomial.X 0 ^ (d - 2 * j') * Rm ^ j' =
              c j' • (MvPolynomial.X 0 ^ (d - 2 * j') * Rm ^ j') := by
            rw [MvPolynomial.smul_eq_C_mul, mul_assoc]
          by_cases hjk : j' = k
          · subst hjk; rw [hlin, hk0, zero_smul, map_zero, map_zero, Polynomial.coeff_zero]
          · rw [hlin, map_smul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
              hlap_term, map_add, Polynomial.coeff_add]
            have ha0 : (φT (if 2 ≤ d - 2 * j' then
                MvPolynomial.C (((d - 2 * j' : ℕ) : ℝ) * (((d - 2 * j' : ℕ) : ℝ) - 1)) *
                  MvPolynomial.X 0 ^ (d - 2 * j' - 2) * Rm ^ j' else 0)).coeff (2 * k) = 0 := by
              split_ifs
              · rw [hφ_term, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  ite_eq_right (by omega), mul_zero]
              · simp
            have hb0 : (φT (if 1 ≤ j' then
                MvPolynomial.C ((2 * j' * (m + 2 * (j' - 1)) : ℕ) : ℝ) *
                  MvPolynomial.X 0 ^ (d - 2 * j') * Rm ^ (j' - 1) else 0)).coeff (2 * k) = 0 := by
              split_ifs with hj'1
              · rw [hφ_term, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  ite_eq_right (by omega), mul_zero]
              · simp
            rw [ha0, hb0, add_zero, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hsum_coeff] at h0_poly
      have hpos_coeff : (0 : ℝ) < ((2 * (k + 1) * (m + 2 * k) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 * (k + 1) * (m + 2 * k) by positivity)
      exact (mul_eq_zero.mp h0_poly).resolve_left hpos_coeff.ne'
  apply Subtype.ext; apply Subtype.ext
  change p.1.1 = 0
  rw [hc_poly]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [hc_all j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), map_zero, zero_mul, zero_mul]

/-- **Irreducibility of $H(d, n)$ under $SO(n)$**: for every `(n, d)`, the space
`harmonicInHomogeneous n d` of real harmonic homogeneous polynomials has no proper nonzero
`SO(n)`-invariant submodule. -/
theorem harmonicInHomogeneous_isIrreducible_so (n d : ℕ)
    (W : Submodule ℝ (harmonicInHomogeneous n d))
    (hW_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (w : W),
      harmonicSOAction g w.1 ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases htrivial : n ≤ 1 ∨ d = 0
  · have hdim_le : Module.finrank ℝ (harmonicInHomogeneous n d) ≤ 1 := by
      rw [finrank_harmonicInHomogeneous]
      rcases htrivial with hn1 | rfl
      · interval_cases n
        · by_cases hd1 : d ≤ 1
          · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one hd1, Fintype.card_fin]
            interval_cases d <;> simp [Nat.multichoose_eq]
          · have hsub : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 0) ℝ d) ≤
                Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin 0) ℝ d) :=
              Submodule.finrank_mono (MvPolynomial.harmonicSubmodule_le_homogeneousSubmodule d)
            refine hsub.trans ?_
            rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
            obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
            simp
        · by_cases hd1 : d ≤ 1
          · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one hd1, Fintype.card_fin]
            interval_cases d <;> simp [Nat.multichoose_eq]
          · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
            rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
            simp [Nat.multichoose_eq]
      · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega : 0 ≤ 1)]
        simp
    have hW_le := (Submodule.finrank_le W).trans hdim_le
    by_cases hW0 : Module.finrank ℝ W = 0
    · exact Or.inl (Submodule.finrank_eq_zero.mp hW0)
    · right
      exact Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le W) (by omega))
  push Not at htrivial
  rcases htrivial with ⟨hn2, hd_ne⟩
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd_ne
  by_cases hn_eq2 : n = 2
  · subst hn_eq2; exact harmonicInHomogeneous_two_irreducible hd1 W hW_inv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hn1 : 1 ≤ m + 1 := by omega
  let H := harmonicInHomogeneous (m + 1) d
  let core : InnerProductSpace.Core ℝ H :=
    { inner := fun p q ↦ realSphereL2Inner p.1 q.1
      conj_inner_symm := fun p q ↦ by
        simp only [starRingEnd_apply, star_trivial, realSphereL2Inner_def, mul_comm]
      re_inner_nonneg := fun p ↦ by
        simp only [RCLike.re_to_real, realSphereL2Inner_def]
        exact integral_nonneg fun _ ↦ mul_self_nonneg _
      definite := fun p hp ↦ Subtype.ext ((realSphereL2Inner_self_eq_zero_iff hn1 p.1).mp hp)
      add_left := fun p q r ↦ by
        simp only [realSphereL2Inner_def, Submodule.coe_add, map_add, add_mul]
        exact integral_add (integrable_eval_mul_realSphere p.1.1 r.1.1)
          (integrable_eval_mul_realSphere q.1.1 r.1.1)
      smul_left := fun p q c ↦ by
        simp only [realSphereL2Inner_def, SetLike.val_smul, MvPolynomial.smul_eq_C_mul,
          map_mul, MvPolynomial.eval_C, starRingEnd_apply, star_trivial, mul_assoc]
        exact integral_const_mul c _ }
  let _ : NormedAddCommGroup H := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ H := InnerProductSpace.ofCore core.toCore
  by_cases hW_bot : W = ⊥
  · exact Or.inl hW_bot
  right
  by_contra hW_top
  have hWorth_ne : Wᗮ ≠ ⊥ := by
    intro h0
    have h1 := Submodule.finrank_add_finrank_orthogonal W
    rw [h0, finrank_bot, add_zero] at h1
    exact hW_top (Submodule.eq_top_of_finrank_eq h1)
  have hWorth_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) (u : Wᗮ),
      harmonicSOAction g u.1 ∈ Wᗮ := by
    intro g u
    rw [Submodule.mem_orthogonal]
    intro w hw
    let ginv : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ := g⁻¹
    have hginv_g : (ginv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel g)
    have hw_pre : harmonicSOAction g (harmonicSOAction ginv w) = w := by
      apply Subtype.ext
      rw [coe_harmonicSOAction, coe_harmonicSOAction]
      apply Subtype.ext
      dsimp only
      rw [← MvPolynomial.linearSubst_mul_apply, hginv_g, MvPolynomial.linearSubst_one]; rfl
    rw [← hw_pre]
    change realSphereL2Inner (harmonicSOAction g (harmonicSOAction ginv w)).1
      (harmonicSOAction g u.1).1 = 0
    rw [realSphereL2Inner_harmonicSOAction g]
    exact Submodule.inner_right_of_mem_orthogonal (hW_inv ginv ⟨w, hw⟩) u.2
  let e₀ : Fin (m + 1) → ℝ := Pi.single 0 1
  have hzonal : ∀ (U : Submodule ℝ H), U ≠ ⊥ →
      (∀ (g : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) (u : U),
        harmonicSOAction g u.1 ∈ U) →
      ∃ z ∈ U, 0 < MvPolynomial.eval e₀ z.1.1 ∧
        ∀ g' : Matrix.specialOrthogonalGroup (Fin m) ℝ, harmonicSOAction (stabSO g') z = z := by
    intro U hU_ne hU_inv
    let q := Module.finrank ℝ U
    let φ : OrthonormalBasis (Fin q) ℝ U := stdOrthonormalBasis ℝ U
    let Uhom : Submodule ℝ (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ d) :=
      U.map H.subtype
    have hUhom_ne : Uhom ≠ ⊥ := by
      intro hb; apply hU_ne; rw [eq_bot_iff]; intro x hx
      have : H.subtype x ∈ Uhom := ⟨x, hx, rfl⟩
      rw [hb, Submodule.mem_bot] at this
      exact Subtype.ext this
    have hUhom_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) (p : Uhom),
        (⟨MvPolynomial.linearSubst (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) p.1.1,
          p.1.2.linearSubst _⟩ :
          MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ d) ∈ Uhom := by
      rintro g ⟨_, ⟨u, hu, rfl⟩⟩
      exact ⟨harmonicSOAction g u, hU_inv g ⟨u, hu⟩, coe_harmonicSOAction g u⟩
    let eU : U ≃ₗ[ℝ] Uhom :=
      LinearEquiv.ofBijective
        ((H.subtype.comp U.subtype).codRestrict Uhom fun u ↦ ⟨u.1, u.2, rfl⟩)
        ⟨fun u₁ u₂ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Uhom → _) h)),
          fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩⟩
    let coreU : InnerProductSpace.Core ℝ Uhom :=
      { inner := fun a b ↦ realSphereL2Inner a.1 b.1
        conj_inner_symm := fun a b ↦ by
          simp only [starRingEnd_apply, star_trivial, realSphereL2Inner_def, mul_comm]
        re_inner_nonneg := fun a ↦ by
          simp only [RCLike.re_to_real, realSphereL2Inner_def]
          exact integral_nonneg fun _ ↦ mul_self_nonneg _
        definite := fun a ha ↦ Subtype.ext ((realSphereL2Inner_self_eq_zero_iff hn1 a.1).mp ha)
        add_left := fun a b r ↦ by
          simp only [realSphereL2Inner_def, Submodule.coe_add, map_add, add_mul]
          exact integral_add (integrable_eval_mul_realSphere a.1.1 r.1.1)
            (integrable_eval_mul_realSphere b.1.1 r.1.1)
        smul_left := fun a b c ↦ by
          simp only [realSphereL2Inner_def, SetLike.val_smul, MvPolynomial.smul_eq_C_mul,
            map_mul, MvPolynomial.eval_C, starRingEnd_apply, star_trivial, mul_assoc]
          exact integral_const_mul c _ }
    have hφU_orth : ∀ i j : Fin q,
        coreU.inner (φ.toBasis.map eU i) (φ.toBasis.map eU j) = if i = j then 1 else 0 := by
      intro i j
      rw [Basis.map_apply, Basis.map_apply]
      change ⟪φ i, φ j⟫_ℝ = if i = j then 1 else 0
      exact orthonormal_iff_ite.mp φ.orthonormal i j
    have hrem := remark_b_reproducingKernel_and_realRudinClass hn1 Uhom hUhom_ne hUhom_inv coreU
      (fun g a b ↦ realSphereL2Inner_linearSubst_so g a.1 b.1) (φ.toBasis.map eU) hφU_orth
    obtain ⟨cU, hcU_pos, hcU_diag⟩ := hrem.2.1
    let z : H := ∑ i : Fin q, MvPolynomial.eval e₀ (φ i).1.1.1 • (φ i).1
    have hz_mem : z ∈ U := Submodule.sum_mem U fun i _ ↦ Submodule.smul_mem U _ (φ i).2
    have hz_eval (x : Fin (m + 1) → ℝ) :
        MvPolynomial.eval x z.1.1 =
          reproducingKernel (fun i ↦ ((φ.toBasis.map eU) i).1) e₀ x := by
      dsimp only [z]
      rw [reproducingKernel_apply]
      have hpol : (∑ i : Fin q, MvPolynomial.eval e₀ (φ i).1.1.1 • (φ i).1).1.1 =
          ∑ i : Fin q, MvPolynomial.C (MvPolynomial.eval e₀ (φ i).1.1.1) * (φ i).1.1.1 := by
        simp [SetLike.val_smul, MvPolynomial.smul_eq_C_mul]
      rw [hpol, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Basis.map_apply]
      change MvPolynomial.eval x (MvPolynomial.C (MvPolynomial.eval e₀ (φ i).1.1.1) * (φ i).1.1.1) =
        MvPolynomial.eval e₀ (φ i).1.1.1 * MvPolynomial.eval x (φ i).1.1.1
      rw [map_mul, MvPolynomial.eval_C]
    have hz_e0 : 0 < MvPolynomial.eval e₀ z.1.1 := by
      rw [hz_eval e₀, hcU_diag e₀]
      have hsum1 : ∑ i : Fin (m + 1), e₀ i ^ 2 = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [e₀]
        · intro i _ hi; simp [e₀, hi]
        · simp
      rw [hsum1, one_pow, mul_one]; exact hcU_pos
    refine ⟨z, hz_mem, hz_e0, fun g' ↦ ?_⟩
    apply Subtype.ext; apply Subtype.ext
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_harmonicSOAction, hz_eval, hz_eval]
    have hfix : (stabSO g' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ e₀ = e₀ := by
      have he0_cons : e₀ = Fin.cons 1 0 := by
        ext r; refine Fin.cases (by simp [e₀]) (fun i ↦ by simp [e₀]) r
      rw [he0_cons, stabSO_mulVec_cons, Matrix.mulVec_zero]
    conv_lhs => rw [← hfix]
    exact hrem.1 (stabSO g') e₀ x
  obtain ⟨z₁, hz₁_mem, hz₁_pos, hz₁_stab⟩ := hzonal W hW_bot hW_inv
  obtain ⟨z₂, hz₂_mem, hz₂_pos, hz₂_stab⟩ := hzonal Wᗮ hWorth_ne hWorth_inv
  let a₁ := MvPolynomial.eval e₀ z₁.1.1
  let a₂ := MvPolynomial.eval e₀ z₂.1.1
  let diff : H := a₂ • z₁ - a₁ • z₂
  have hdiff_zero : diff = 0 := by
    refine zonal_harmonic_unique_of_eval_zero hm2 diff (fun g' ↦ ?_) ?_
    · dsimp only [diff]; rw [map_sub, map_smul, map_smul, hz₁_stab g', hz₂_stab g']
    · dsimp only [diff]
      change MvPolynomial.eval e₀ (a₂ • z₁.1.1 - a₁ • z₂.1.1) = 0
      rw [map_sub, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_C]
      dsimp only [a₁, a₂]; ring
  have hinner0 : ⟪diff, z₁⟫_ℝ = 0 := by rw [hdiff_zero, inner_zero_left]
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm z₁ z₂, Submodule.inner_right_of_mem_orthogonal hz₁_mem hz₂_mem,
    mul_zero, sub_zero] at hinner0
  have hz₁_zero : z₁ = 0 :=
    inner_self_eq_zero.mp ((mul_eq_zero.mp hinner0).resolve_left hz₂_pos.ne')
  have : a₁ = 0 := by dsimp [a₁]; rw [hz₁_zero]; simp
  linarith

end Papers.arxiv_2107_08081

end
