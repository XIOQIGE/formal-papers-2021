module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Gavorová, "Topologically-driven
   impossibility of superposing unknown states", arXiv:2111.02391v1,
   https://arxiv.org/abs/2111.02391v1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02391.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Topological No-Superposing Theorem (`arXiv:2111.02391v1`, §1.1 & §2.1)

Formalizes Proposition 1 (`prop_cont`), Lemma 1 (`lem_2homog`), Theorem 1 (`thm_superpos`), and
Result 1 (`result_sup`) of Zuzana Gavorová, *Topologically-driven impossibility of superposing
unknown states* (`arXiv:2111.02391v1`, `main.tex`), together with the sharp factor-of-2
trace-norm impossibility bound `2|α||β| / (|α|² + |β|²)` and matching controlled-SWAP tightness
protocol.

## Main definitions

* `Papers.arxiv_2111_02391.IsHomogeneousOnSphere`: `m`-homogeneity `g(λ x) = λ^m g(x)` on a
  complex unit sphere `S^{2k-1} → S¹`.
* `Papers.arxiv_2111_02391.pauliYOrth`: the continuous orthogonalization map
  `|x⊥⟩` on `ℂ²` from Figure 2(c) (`main.tex:327`).

## Main results

* `Papers.arxiv_2111_02391.not_exists_continuous_homogeneous_sphere`: no continuous
  `m`-homogeneous map `S^{2k+1} → S¹` for `k ≥ 1`, `m ≠ 0`.
* `Papers.arxiv_2111_02391.not_exists_continuous_twoHomogeneous`: Lemma 1 (`lem_2homog`),
  no continuous `2`-homogeneous map `S³ → S¹`.
* `Papers.arxiv_2111_02391.PostselectionCircuit.continuous_output`: Proposition 1 (`prop_cont`),
  every postselection circuit yields a continuous map `D_pure(H) × D_pure(H) → D_+(H)`.
* `Papers.arxiv_2111_02391.two_mul_norm_inner_le_traceNorm_of_isHermitian`:
  `2 |⟨w | X | u⟩| ≤ ‖X‖_tr` for Hermitian `X` and orthonormal `w, u`.
* `Papers.arxiv_2111_02391.not_exists_continuous_approx_superposition_tight` and
  `Papers.arxiv_2111_02391.not_exists_continuous_approx_superposition`: sharp
  `2|α||β| / (|α|² + |β|²)` bound and Theorem 1 (`thm_superpos`, `< |α||β| / (|α|² + |β|²)`).
* `Papers.arxiv_2111_02391.not_exists_postselection_approx_superposition_tight`,
  `Papers.arxiv_2111_02391.not_exists_postselection_approx_superposition`, and
  `Papers.arxiv_2111_02391.exists_postselection_tight_superposition`: Result 1 (`result_sup`),
  its sharp `2|α||β| / (|α|² + |β|²)` bound, and the `1`-copy controlled-SWAP tightness circuit.
-/

public section

namespace Papers.arxiv_2111_02391

open Matrix Metric
open scoped Kronecker MatrixOrder ComplexOrder

universe u

/-! ### Lemma 1 (`lem_2homog`): Nonexistence of continuous `2`-homogeneous maps `S³ → S¹` -/

section Homogeneity

open scoped unitInterval

/-- Scalar action of the unit circle `S¹` on the complex unit sphere `S(ℂ^k)`. -/
noncomputable def circleSmulSphere {k : ℕ} (c : Circle)
    (x : sphere (0 : EuclideanSpace ℂ (Fin k)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin k)) 1 :=
  ⟨(c : ℂ) • x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul,
      mem_sphere_zero_iff_norm.mp x.2]⟩

@[simp]
theorem circleSmulSphere_val {k : ℕ} (c : Circle)
    (x : sphere (0 : EuclideanSpace ℂ (Fin k)) 1) :
    (circleSmulSphere c x).1 = (c : ℂ) • x.1 := by
  unfold circleSmulSphere
  rfl

/-- A function `g : S(ℂ^k) → S¹` is `m`-homogeneous (`main.tex:182`) if `g(λ x) = λ^m g(x)` for
every unit complex scalar `λ ∈ S¹` and `x ∈ S(ℂ^k)`. -/
@[expose] def IsHomogeneousOnSphere {k : ℕ} (m : ℤ)
    (g : sphere (0 : EuclideanSpace ℂ (Fin k)) 1 → Circle) : Prop :=
  ∀ (c : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin k)) 1),
    g (circleSmulSphere c x) = c ^ m * g x

/-- **No continuous nonzero-degree homogeneous map `S^{2k+1} → S¹`** for `k ≥ 1`, `m ≠ 0`. -/
theorem not_exists_continuous_homogeneous_sphere {k : ℕ} (hk : 1 ≤ k) {m : ℤ} (hm : m ≠ 0) :
    ¬ ∃ g : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 → Circle,
      Continuous g ∧ IsHomogeneousOnSphere m g := by
  rintro ⟨g, hg_cont, hg_hom⟩
  have hsc : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace_complex hk
  let x₀ : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℂ), by simp⟩
  let f' : Path x₀ x₀ :=
    { toFun := fun t ↦ circleSmulSphere (Circle.exp (2 * Real.pi * (t : ℝ))) x₀
      continuous_toFun := by
        have hc : Continuous (fun t : I ↦
            ((Circle.exp (2 * Real.pi * (t : ℝ)) : Circle) : ℂ) • x₀.1) :=
          (continuous_subtype_val.comp
            (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))).smul
            continuous_const
        exact hc.subtype_mk _
      source' := by
        apply Subtype.ext
        simp [circleSmulSphere]
      target' := by
        apply Subtype.ext
        simp [circleSmulSphere] }
  have hhom : f'.Homotopic (Path.refl x₀) :=
    (simply_connected_iff_loops_nullhomotopic.mp hsc).2 x₀ f'
  have hhom_g : (f'.map hg_cont).Homotopic ((Path.refl x₀).map hg_cont) :=
    hhom.map ⟨g, hg_cont⟩
  have hdeg_eq : Circle.degree (f'.map hg_cont) = Circle.degree ((Path.refl x₀).map hg_cont) := by
    have hq : Path.Homotopic.Quotient.mk (f'.map hg_cont) =
        Path.Homotopic.Quotient.mk ((Path.refl x₀).map hg_cont) := Quotient.sound hhom_g
    have hfg := congrArg (Circle.fundamentalGroupMulEquiv (g x₀) ∘ FundamentalGroup.fromPath) hq
    simp only [Function.comp_apply, Circle.fundamentalGroupMulEquiv_fromPath,
      EmbeddingLike.apply_eq_iff_eq] at hfg
    exact hfg
  let θ₀ : ℝ := Complex.arg (g x₀ : ℂ)
  have hθ₀ : Circle.exp θ₀ = g x₀ := Circle.exp_arg (g x₀)
  have hdeg_f' : Circle.degree (f'.map hg_cont) = m := by
    refine Circle.degree_eq_of_sub_eq (f'.map hg_cont) (θ := fun t : I ↦
      (m : ℝ) * (2 * Real.pi * (t : ℝ)) + θ₀) (by fun_prop) ?_ (by simp)
    intro t
    change Circle.exp ((m : ℝ) * (2 * Real.pi * (t : ℝ)) + θ₀) =
      g (circleSmulSphere (Circle.exp (2 * Real.pi * (t : ℝ))) x₀)
    rw [hg_hom, Circle.exp_add, hθ₀]
    congr 1
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hdeg_refl : Circle.degree ((Path.refl x₀).map hg_cont) = 0 := by
    refine Circle.degree_eq_of_sub_eq ((Path.refl x₀).map hg_cont) (θ := fun _ : I ↦ θ₀)
      continuous_const (fun _ ↦ hθ₀) (by simp)
  exact hm (hdeg_f'.symm.trans (hdeg_eq.trans hdeg_refl))

/-- **Lemma 1 (`lem_2homog`, `main.tex:209-210`)**: There is no continuous `2`-homogeneous function
`S³ → S¹`. -/
theorem not_exists_continuous_twoHomogeneous :
    ¬ ∃ g : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → Circle,
      Continuous g ∧ IsHomogeneousOnSphere 2 g :=
  not_exists_continuous_homogeneous_sphere (k := 1) le_rfl (by decide)

end Homogeneity

/-! ### Proposition 1 (`prop_cont`): Continuity of postselection circuit outputs -/

section Continuity

/-- Partial trace over the second register is continuous. -/
@[fun_prop]
theorem continuous_partialTraceRight {ι κ : Type*} [Fintype κ] :
    Continuous (Cslib.Quantum.partialTraceRight (ι := ι) (κ := κ) (R := ℂ)) := by
  have heq : Cslib.Quantum.partialTraceRight (ι := ι) (κ := κ) (R := ℂ) =
      fun ρ i i' ↦ ∑ k : κ, ρ (i, k) (i', k) :=
    funext fun ρ ↦ by ext i i'; exact Cslib.Quantum.partialTraceRight_apply ρ i i'
  rw [heq]
  have h : Continuous (fun ρ : Matrix (ι × κ) (ι × κ) ℂ ↦
      fun i i' : ι ↦ ∑ k : κ, ρ (i, k) (i', k)) := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro i'
    fun_prop
  exact h

/-- Kronecker product of two matrices is jointly continuous. -/
@[fun_prop]
theorem continuous_kronecker {ι₁ ι₂ : Type*} :
    Continuous (fun p : Matrix ι₁ ι₁ ℂ × Matrix ι₂ ι₂ ℂ ↦ p.1 ⊗ₖ p.2) := by
  have h : Continuous (fun p : Matrix ι₁ ι₁ ℂ × Matrix ι₂ ι₂ ℂ ↦
      fun a b : ι₁ × ι₂ ↦ p.1 a.1 b.1 * p.2 a.2 b.2) := by
    rw [continuous_pi_iff]
    intro a
    rw [continuous_pi_iff]
    intro b
    have h1 : Continuous (fun p : Matrix ι₁ ι₁ ℂ × Matrix ι₂ ι₂ ℂ ↦ p.1 a.1 b.1) := by fun_prop
    have h2 : Continuous (fun p : Matrix ι₁ ι₁ ℂ × Matrix ι₂ ι₂ ℂ ↦ p.2 a.2 b.2) := by fun_prop
    exact h1.mul h2
  exact h

/-- Left multiplication by a fixed rectangular matrix is continuous. -/
@[fun_prop]
theorem continuous_matrix_mul_left {α β γ : Type*} [Fintype β] (A : Matrix α β ℂ) :
    Continuous (fun B : Matrix β γ ℂ ↦ A * B) := by
  have h : Continuous (fun B : Matrix β γ ℂ ↦ fun i j ↦ ∑ k : β, A i k * B k j) := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    fun_prop
  exact h

/-- Right multiplication by a fixed rectangular matrix is continuous. -/
@[fun_prop]
theorem continuous_matrix_mul_right {α β γ : Type*} [Fintype β] (B : Matrix β γ ℂ) :
    Continuous (fun A : Matrix α β ℂ ↦ A * B) := by
  have h : Continuous (fun A : Matrix α β ℂ ↦ fun i j ↦ ∑ k : β, A i k * B k j) := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    fun_prop
  exact h

/-- **Proposition 1 (`prop_cont`, `main.tex:192-193`)**: The raw output `eq:prop_superpos` of any
postselection circuit is a continuous function of the input matrices `(ρ, σ)`. -/
@[fun_prop]
theorem continuous_postselectionRawOutput {ι : Type u} [Fintype ι] {N M : ℕ}
    {Anc Trash : Type u} [Fintype Anc] [Fintype Trash]
    (ancState : EuclideanSpace ℂ Anc)
    (V : Matrix (ι × Trash) (((Fin N → ι) × (Fin M → ι)) × Anc) ℂ)
    (P : Matrix (ι × Trash) (ι × Trash) ℂ) :
    Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      postselectionRawOutput ancState V P p.1 p.2) := by
  have heq : (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ postselectionRawOutput ancState V P p.1 p.2) =
      fun p ↦ Cslib.Quantum.partialTraceRight
        (P * (V * ((kronPow N p.1 ⊗ₖ kronPow M p.2) ⊗ₖ
          Cslib.Quantum.pureState ancState) * Vᴴ) * P) :=
    funext fun p ↦ postselectionRawOutput_eq ancState V P p.1 p.2
  rw [heq]
  have h1 : Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      kronPow N p.1 ⊗ₖ kronPow M p.2) :=
    continuous_kronecker.comp
      ((continuous_kronPow N).comp continuous_fst |>.prodMk
        ((continuous_kronPow M).comp continuous_snd))
  have h2 : Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      (kronPow N p.1 ⊗ₖ kronPow M p.2) ⊗ₖ Cslib.Quantum.pureState ancState) :=
    continuous_kronecker.comp (h1.prodMk continuous_const)
  have h3 : Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      V * ((kronPow N p.1 ⊗ₖ kronPow M p.2) ⊗ₖ Cslib.Quantum.pureState ancState) * Vᴴ) :=
    (continuous_matrix_mul_right Vᴴ).comp ((continuous_matrix_mul_left V).comp h2)
  have h4 : Continuous (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦
      P * (V * ((kronPow N p.1 ⊗ₖ kronPow M p.2) ⊗ₖ Cslib.Quantum.pureState ancState) * Vᴴ) * P) :=
    (continuous_matrix_mul_right P).comp ((continuous_matrix_mul_left P).comp h3)
  exact continuous_partialTraceRight.comp h4

/-- **Proposition 1 (`prop_cont`, `main.tex:192-193`)**: Every postselection circuit induces a
continuous map `D_pure(H) × D_pure(H) → D_+(H)`. -/
@[fun_prop]
theorem PostselectionCircuit.continuous_output {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : PostselectionCircuit ι) : Continuous C.output := by
  let := C.fintypeAnc
  let := C.fintypeTrash
  have hfun : (fun p : pureStates ι × pureStates ι ↦ (C.output p).1) =
      fun p ↦ postselectionRawOutput C.ancState C.unitary C.projSucc p.1.1 p.2.1 :=
    funext fun p ↦ by rw [C.output_val, C.outputMatrix_eq]
  have hval : Continuous (fun p : pureStates ι × pureStates ι ↦ (C.output p).1) := by
    rw [hfun]
    exact (continuous_postselectionRawOutput C.ancState C.unitary C.projSucc).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  exact hval.subtype_mk _

end Continuity

/-! ### Theorem 1 (`thm_superpos`) and Result 1 (`result_sup`) -/

section SuperpositionTheorem

/-- Continuous orthogonalization `|x⊥⟩` on `ℂ²` from Figure 2(c) (`main.tex:327`), whose bra is
`⟨x⊥| = (⟨00| + ⟨11|)(|x⟩ ⊗ σ_Y)` with `⟨x⊥ | w⟩ = i x₁ w₀ - i x₀ w₁`. -/
noncomputable def pauliYOrth (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun k : Fin 2 ↦
    match k with
    | ⟨0, _⟩ => -(Complex.I * star (x.ofLp 1))
    | ⟨1, _⟩ => Complex.I * star (x.ofLp 0)

theorem pauliYOrth_norm (x : EuclideanSpace ℂ (Fin 2)) : ‖pauliYOrth x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, pauliYOrth, WithLp.ofLp_toLp, norm_neg, norm_mul, Complex.norm_I,
    one_mul, norm_star]
  ring

theorem inner_pauliYOrth_self (x : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (pauliYOrth x) x = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [pauliYOrth, WithLp.ofLp_toLp, Pi.star_apply, star_neg, star_mul,
    Complex.star_def, Complex.conj_I, Complex.conj_conj]
  ring

theorem pauliYOrth_smul (c : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    pauliYOrth (c • x) = star c • pauliYOrth x := by
  ext k
  fin_cases k <;>
    · simp only [pauliYOrth, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        star_mul]
      ring

@[fun_prop]
theorem continuous_pauliYOrth : Continuous pauliYOrth := by
  have h0 : Continuous (fun x : EuclideanSpace ℂ (Fin 2) ↦ -(Complex.I * star (x.ofLp 1))) :=
    (continuous_const.mul (continuous_star.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1))).neg
  have h1 : Continuous (fun x : EuclideanSpace ℂ (Fin 2) ↦ Complex.I * star (x.ofLp 0)) :=
    continuous_const.mul (continuous_star.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0))
  have hpi : Continuous (fun x : EuclideanSpace ℂ (Fin 2) ↦
      fun k : Fin 2 ↦ match k with
        | ⟨0, _⟩ => -(Complex.I * star (x.ofLp 1))
        | ⟨1, _⟩ => Complex.I * star (x.ofLp 0)) := by
    rw [continuous_pi_iff]
    intro k
    fin_cases k
    · exact h0
    · exact h1
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp hpi

/-- Zero-padding isometric embedding `ℂ² ↪ ℂ^ι` along an injection `e : Fin 2 ↪ ι`
(`main.tex:327`). -/
noncomputable def padEmbed {ι : Type*} [DecidableEq ι] (e : Fin 2 ↪ ι)
    (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ ι :=
  x.ofLp 0 • EuclideanSpace.single (e 0) (1 : ℂ) + x.ofLp 1 • EuclideanSpace.single (e 1) (1 : ℂ)

theorem padEmbed_smul {ι : Type*} [DecidableEq ι] (e : Fin 2 ↪ ι)
    (c : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    padEmbed e (c • x) = c • padEmbed e x := by
  simp only [padEmbed, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

theorem inner_padEmbed {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin 2 ↪ ι)
    (x y : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (padEmbed e x) (padEmbed e y) = inner ℂ x y := by
  have hne : e 0 ≠ e 1 := fun h ↦ by have := e.injective h; omega
  have h01 : inner ℂ (EuclideanSpace.single (e 0) (1 : ℂ))
      (EuclideanSpace.single (e 1) (1 : ℂ)) = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, hne]
  have h10 : inner ℂ (EuclideanSpace.single (e 1) (1 : ℂ))
      (EuclideanSpace.single (e 0) (1 : ℂ)) = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, hne.symm]
  have h00 : inner ℂ (EuclideanSpace.single (e 0) (1 : ℂ))
      (EuclideanSpace.single (e 0) (1 : ℂ)) = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  have h11 : inner ℂ (EuclideanSpace.single (e 1) (1 : ℂ))
      (EuclideanSpace.single (e 1) (1 : ℂ)) = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  simp only [padEmbed, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    h01, h10, h00, h11, mul_zero, add_zero, zero_add, mul_one]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, Complex.star_def]

theorem padEmbed_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin 2 ↪ ι)
    (x : EuclideanSpace ℂ (Fin 2)) : ‖padEmbed e x‖ = ‖x‖ := by
  have hsq : ‖padEmbed e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_padEmbed, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[fun_prop]
theorem continuous_padEmbed {ι : Type*} [Finite ι] [DecidableEq ι] (e : Fin 2 ↪ ι) :
    Continuous (padEmbed e) := by
  have : Fintype ι := Fintype.ofFinite ι
  unfold padEmbed
  have h0 : Continuous (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0
  have h1 : Continuous (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1
  exact (h0.smul continuous_const).add (h1.smul continuous_const)

/-- For a positive semidefinite matrix `M` and orthonormal vectors `v, w`,
`Re ⟨v | M | v⟩ + Re ⟨w | M | w⟩ ≤ Re tr(M)`. -/
private theorem re_inner_add_le_trace_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {v w : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (horth : inner ℂ v w = 0) :
    (inner ℂ v (M.toEuclideanLin v)).re + (inner ℂ w (M.toEuclideanLin w)).re ≤ M.trace.re := by
  let Pv := Cslib.Quantum.pureState v
  let Pw := Cslib.Quantum.pureState w
  let P := Pv + Pw
  have hvw : Pv * Pw = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ k : ι, Pv i k * Pw k j) = v.ofLp i * star (w.ofLp j) * inner ℂ v w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pv, Pw, Cslib.Quantum.pureState_apply, Pi.star_apply]
      ring
    rw [hsum, horth, mul_zero]
  have hwv : Pw * Pv = 0 := by
    have horth' : inner ℂ w v = 0 := by rw [← inner_conj_symm, horth, map_zero]
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ k : ι, Pw i k * Pv k j) = w.ofLp i * star (v.ofLp j) * inner ℂ w v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pv, Pw, Cslib.Quantum.pureState_apply, Pi.star_apply]
      ring
    rw [hsum, horth', mul_zero]
  have h1P : (1 - P).PosSemidef := by
    have hPvh : Pvᴴ = Pv := (Cslib.Quantum.posSemidef_pureState v).isHermitian.eq
    have hPwh : Pwᴴ = Pw := (Cslib.Quantum.posSemidef_pureState w).isHermitian.eq
    have hPh : Pᴴ = P := by simp only [P, conjTranspose_add, hPvh, hPwh]
    have hPv2 : Pv * Pv = Pv := Cslib.Quantum.pureState_mul_self_of_norm_eq_one v hv
    have hPw2 : Pw * Pw = Pw := Cslib.Quantum.pureState_mul_self_of_norm_eq_one w hw
    have hP2 : P * P = P := by
      dsimp only [P]
      rw [add_mul, mul_add, mul_add, hPv2, hPw2, hvw, hwv, add_zero, zero_add]
    have heq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hPh, sub_mul, mul_sub, mul_sub,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
      abel
    rw [← heq]
    exact posSemidef_conjTranspose_mul_self (1 - P)
  have htr_nonneg : 0 ≤ ((1 - P) * M).trace.re :=
    (Complex.nonneg_iff.mp (h1P.trace_mul_nonneg hM)).1
  have htrace_pure : ∀ (u : EuclideanSpace ℂ ι),
      (Cslib.Quantum.pureState u * M).trace = inner ℂ u (M.toEuclideanLin u) := by
    intro u
    have hu_eq : Cslib.Quantum.pureState u = Matrix.vecMulVec u.ofLp (star u.ofLp) := by
      ext i j; exact Cslib.Quantum.pureState_apply u i j
    rw [trace_mul_comm, hu_eq, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
      EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  have hPM : (P * M).trace = inner ℂ v (M.toEuclideanLin v) + inner ℂ w (M.toEuclideanLin w) := by
    dsimp only [P]
    rw [add_mul, trace_add, htrace_pure v, htrace_pure w]
  rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hPM, Complex.add_re] at htr_nonneg
  linarith

/-- Sum of conjugate off-diagonal matrix-element moduli bounded by trace norm: for any
orthonormal pair `w, u`, `|⟨w | X | u⟩| + |⟨u | X | w⟩| ≤ ‖X‖_tr`. -/
theorem sum_norm_inner_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    {w u : EuclideanSpace ℂ ι} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (horth : inner ℂ w u = 0) :
    ‖inner ℂ w (X.toEuclideanLin u)‖ + ‖inner ℂ u (X.toEuclideanLin w)‖ ≤ X.traceNorm := by
  obtain ⟨U, hU, hUX⟩ := X.exists_unitary_polar
  let H := CFC.sqrt (Xᴴ * X)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let Q := CFC.sqrt H
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hQ_herm : Qᴴ = Q := hQ_psd.isHermitian.eq
  have hQ2 : Q * Q = H := CFC.sqrt_mul_sqrt_self H hH_psd.nonneg
  have hXeq : X = (U * Q) * Q := by rw [Matrix.mul_assoc, hQ2]; exact hUX.symm
  have hinner_eq : ∀ a b : EuclideanSpace ℂ ι,
      inner ℂ a (X.toEuclideanLin b) =
        inner ℂ ((U * Q)ᴴ.toEuclideanLin a) (Q.toEuclideanLin b) := by
    intro a b
    rw [hXeq]
    change inner ℂ a ((Matrix.toLpLin 2 2 ((U * Q) * Q)) b) = _
    rw [Matrix.toLpLin_mul_same]
    change inner ℂ a ((U * Q).toEuclideanLin (Q.toEuclideanLin b)) = _
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hQ_norm_sq : ∀ b : EuclideanSpace ℂ ι,
      ‖Q.toEuclideanLin b‖ ^ 2 = (inner ℂ b (H.toEuclideanLin b)).re := by
    intro b
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h1 : inner ℂ (Q.toEuclideanLin b) (Q.toEuclideanLin b) =
        inner ℂ b (H.toEuclideanLin b) := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hQ_herm]
      change inner ℂ b (((Matrix.toLpLin 2 2 Q).comp (Matrix.toLpLin 2 2 Q)) b) = _
      rw [← Matrix.toLpLin_mul_same, hQ2]
    rw [h1]
    rfl
  have hUQ_norm_sq : ∀ a : EuclideanSpace ℂ ι,
      ‖(U * Q)ᴴ.toEuclideanLin a‖ ^ 2 =
        (inner ℂ a ((U * H * Uᴴ).toEuclideanLin a)).re := by
    intro a
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h1 : inner ℂ ((U * Q)ᴴ.toEuclideanLin a) ((U * Q)ᴴ.toEuclideanLin a) =
        inner ℂ a ((U * H * Uᴴ).toEuclideanLin a) := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        conjTranspose_conjTranspose]
      change inner ℂ a (((Matrix.toLpLin 2 2 (U * Q)).comp (Matrix.toLpLin 2 2 (U * Q)ᴴ)) a) = _
      rw [← Matrix.toLpLin_mul_same, conjTranspose_mul, hQ_herm, Matrix.mul_assoc U Q,
        ← Matrix.mul_assoc Q Q Uᴴ, hQ2, ← Matrix.mul_assoc]
    rw [h1]
    rfl
  have hQ_sum : ‖Q.toEuclideanLin w‖ ^ 2 + ‖Q.toEuclideanLin u‖ ^ 2 ≤ X.traceNorm := by
    rw [hQ_norm_sq w, hQ_norm_sq u]
    exact re_inner_add_le_trace_of_posSemidef hH_psd hw hu horth
  have hUHU_psd : (U * H * Uᴴ).PosSemidef := hH_psd.mul_mul_conjTranspose_same U
  have hUHU_tr : (U * H * Uᴴ).trace = H.trace := by
    have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
    rw [trace_mul_cycle, hUU, Matrix.one_mul]
  have hUQ_sum :
      ‖(U * Q)ᴴ.toEuclideanLin w‖ ^ 2 + ‖(U * Q)ᴴ.toEuclideanLin u‖ ^ 2 ≤ X.traceNorm := by
    rw [hUQ_norm_sq w, hUQ_norm_sq u]
    have hle := re_inner_add_le_trace_of_posSemidef hUHU_psd hw hu horth
    change (inner ℂ w ((U * H * Uᴴ).toEuclideanLin w)).re +
      (inner ℂ u ((U * H * Uᴴ).toEuclideanLin u)).re ≤ X.traceNorm
    rw [hUHU_tr] at hle
    exact hle
  have hwu_le : 2 * ‖inner ℂ w (X.toEuclideanLin u)‖ ≤
      ‖(U * Q)ᴴ.toEuclideanLin w‖ ^ 2 + ‖Q.toEuclideanLin u‖ ^ 2 := by
    rw [hinner_eq w u]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ((U * Q)ᴴ.toEuclideanLin w) (Q.toEuclideanLin u)
    have hsq := two_mul_le_add_sq ‖(U * Q)ᴴ.toEuclideanLin w‖ ‖Q.toEuclideanLin u‖
    linarith
  have huw_le : 2 * ‖inner ℂ u (X.toEuclideanLin w)‖ ≤
      ‖(U * Q)ᴴ.toEuclideanLin u‖ ^ 2 + ‖Q.toEuclideanLin w‖ ^ 2 := by
    rw [hinner_eq u w]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ((U * Q)ᴴ.toEuclideanLin u) (Q.toEuclideanLin w)
    have hsq := two_mul_le_add_sq ‖(U * Q)ᴴ.toEuclideanLin u‖ ‖Q.toEuclideanLin w‖
    linarith
  linarith

/-- Sharp Hermitian off-diagonal trace-norm bound (`2 |⟨w | X | u⟩| ≤ ‖X‖_tr`) for Hermitian `X`
and orthonormal vectors `w, u`. -/
theorem two_mul_norm_inner_le_traceNorm_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) {w u : EuclideanSpace ℂ ι}
    (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (horth : inner ℂ w u = 0) :
    2 * ‖inner ℂ w (X.toEuclideanLin u)‖ ≤ X.traceNorm := by
  have hsymm : ‖inner ℂ u (X.toEuclideanLin w)‖ = ‖inner ℂ w (X.toEuclideanLin u)‖ := by
    have h1 : inner ℂ u (X.toEuclideanLin w) = inner ℂ (X.toEuclideanLin u) w := by
      have h := LinearMap.adjoint_inner_right X.toEuclideanLin u w
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hX.eq] at h
      exact h
    rw [h1, norm_inner_symm]
  have hsum := sum_norm_inner_le_traceNorm X hw hu horth
  linarith

/-- **Sharp Theorem 1 (`thm_superpos`, tight factor-of-2 bound)**: Let `α, β ∈ ℂ \ {0}` and
`dim H ≥ 2`. There is no continuous function `A : D_pure(H) × D_pure(H) → D_+(H)` approximating
a superposition `α e^{iφ(|u⟩,|v⟩)} |u⟩ + β |v⟩` within trace norm strictly less than
`2 |α||β| / (|α|² + |β|²)` on all orthogonal pure-state pairs. -/
theorem not_exists_continuous_approx_superposition_tight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ ∃ (A : pureStates ι × pureStates ι → nonzeroPosSemidef ι)
        (φ : sphere (0 : EuclideanSpace ℂ ι) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ),
      Continuous A ∧
      ∀ (u v : sphere (0 : EuclideanSpace ℂ ι) 1), inner ℂ u.1 v.1 = 0 →
        (Cslib.Quantum.normalizeDensity (A (pureStateOfSphere u, pureStateOfSphere v)).1 -
          superposState α β (φ u v) u.1 v.1).traceNorm <
          2 * (‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2)) := by
  rintro ⟨A, φ, hA_cont, happrox⟩
  have he_nonempty : Nonempty (Fin 2 ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  obtain ⟨e⟩ := he_nonempty
  -- Construct padded unit vectors `u(x)` and `u⊥(x)` on `S(ℂ^ι)` from `x ∈ S³`.
  let uOf : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 :=
    fun x ↦ ⟨padEmbed e x.1, by
      rw [mem_sphere_zero_iff_norm, padEmbed_norm, mem_sphere_zero_iff_norm.mp x.2]⟩
  let uPerpOf : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 :=
    fun x ↦ ⟨padEmbed e (pauliYOrth x.1), by
      rw [mem_sphere_zero_iff_norm, padEmbed_norm, pauliYOrth_norm,
        mem_sphere_zero_iff_norm.mp x.2]⟩
  have huOf_cont : Continuous uOf :=
    (continuous_padEmbed e |>.comp continuous_subtype_val).subtype_mk _
  have huPerpOf_cont : Continuous uPerpOf :=
    (continuous_padEmbed e |>.comp (continuous_pauliYOrth.comp continuous_subtype_val)).subtype_mk _
  have horth_uu : ∀ x, inner ℂ (uOf x).1 (uPerpOf x).1 = 0 := by
    intro x
    change inner ℂ (padEmbed e x.1) (padEmbed e (pauliYOrth x.1)) = 0
    rw [inner_padEmbed, ← inner_conj_symm, inner_pauliYOrth_self, map_zero]
  have horth_pu : ∀ x, inner ℂ (uPerpOf x).1 (uOf x).1 = 0 := by
    intro x
    change inner ℂ (padEmbed e (pauliYOrth x.1)) (padEmbed e x.1) = 0
    rw [inner_padEmbed, inner_pauliYOrth_self]
  -- Define `g(x) = ⟨u⊥ | (A(|u⟩⟨u|, |u⊥⟩⟨u⊥|) / tr A) | u⟩` (`eq_g`, `main.tex:336`).
  let M : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → Matrix ι ι ℂ :=
    fun x ↦ Cslib.Quantum.normalizeDensity
      (A (pureStateOfSphere (uOf x), pureStateOfSphere (uPerpOf x))).1
  have hM_cont : Continuous M :=
    continuous_normalizeDensityOn.comp
      (hA_cont.comp ((continuous_pureStateOfSphere.comp huOf_cont).prodMk
        (continuous_pureStateOfSphere.comp huPerpOf_cont)))
  let g : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → ℂ :=
    fun x ↦ inner ℂ (uPerpOf x).1 ((M x).toEuclideanLin (uOf x).1)
  have hg_cont : Continuous g := by
    have hmat_apply : Continuous (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        (M x).toEuclideanLin (uOf x).1) := by
      have hcoord : Continuous (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
          fun i : ι ↦ ∑ j : ι, M x i j * (uOf x).1.ofLp j) := by
        rw [continuous_pi_iff]
        intro i
        have hterm : ∀ j : ι, Continuous (fun x ↦ M x i j * (uOf x).1.ofLp j) := fun j ↦ by
          have hMij : Continuous (fun x ↦ M x i j) := by fun_prop
          have huj : Continuous (fun x ↦ (uOf x).1.ofLp j) :=
            (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) j).comp
              (continuous_subtype_val.comp huOf_cont)
          exact hMij.mul huj
        fun_prop
      exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ)).comp hcoord
    exact Continuous.inner (continuous_subtype_val.comp huPerpOf_cont) hmat_apply
  -- Step 1: `g` is `2`-homogeneous under `S¹`.
  have hg_hom : ∀ (c : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      g (circleSmulSphere c x) = (c : ℂ) ^ 2 * g x := by
    intro c x
    have hu_smul : (uOf (circleSmulSphere c x)).1 = (c : ℂ) • (uOf x).1 := by
      change padEmbed e ((c : ℂ) • x.1) = (c : ℂ) • padEmbed e x.1
      exact padEmbed_smul e c.1 x.1
    have hp_smul : (uPerpOf (circleSmulSphere c x)).1 = star (c : ℂ) • (uPerpOf x).1 := by
      change padEmbed e (pauliYOrth ((c : ℂ) • x.1)) = star (c : ℂ) • padEmbed e (pauliYOrth x.1)
      rw [pauliYOrth_smul, padEmbed_smul]
    have hpu_eq : pureStateOfSphere (uOf (circleSmulSphere c x)) = pureStateOfSphere (uOf x) := by
      apply Subtype.ext
      simp only [pureStateOfSphere_val, hu_smul]
      exact Cslib.Quantum.pureState_smul_of_norm_eq_one c.1 (Circle.norm_coe c) _
    have hpp_eq : pureStateOfSphere (uPerpOf (circleSmulSphere c x)) =
        pureStateOfSphere (uPerpOf x) := by
      apply Subtype.ext
      simp only [pureStateOfSphere_val, hp_smul]
      exact Cslib.Quantum.pureState_smul_of_norm_eq_one (star c.1)
        (by rw [norm_star, Circle.norm_coe]) _
    have hM_eq : M (circleSmulSphere c x) = M x := by
      dsimp only [M]
      rw [hpu_eq, hpp_eq]
    dsimp only [g]
    rw [hM_eq, hu_smul, hp_smul, map_smul, inner_smul_left, inner_smul_right]
    simp only [Complex.star_def, Complex.conj_conj]
    ring
  -- Step 2: `g(x) ≠ 0` everywhere via the Hermitian factor-of-2 trace-norm bound.
  have hg_ne_zero : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, g x ≠ 0 := by
    intro x
    have hu_norm : ‖(uOf x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (uOf x).2
    have hp_norm : ‖(uPerpOf x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (uPerpOf x).2
    have hS_entry : inner ℂ (uPerpOf x).1
        ((superposState α β (φ (uOf x) (uPerpOf x)) (uOf x).1 (uPerpOf x).1).toEuclideanLin
          (uOf x).1) =
        ((star α * β) / ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (φ (uOf x) (uPerpOf x) : ℂ))) := by
      let ψ := superposVec α β (φ (uOf x) (uPerpOf x)) (uOf x).1 (uPerpOf x).1
      have hψ_u : inner ℂ ψ (uOf x).1 =
          star (α * Complex.exp (Complex.I * (φ (uOf x) (uPerpOf x) : ℂ))) :=
        inner_superposVec_left_of_orth α β _ hu_norm (horth_pu x)
      have hp_ψ : inner ℂ (uPerpOf x).1 ψ = β :=
        inner_right_superposVec_of_orth α β _ hp_norm (horth_pu x)
      have hlin : (Cslib.Quantum.pureState ψ).toEuclideanLin (uOf x).1 =
          (inner ℂ ψ (uOf x).1) • ψ := by
        ext i
        change (Cslib.Quantum.pureState ψ *ᵥ (uOf x).1.ofLp) i = (inner ℂ ψ (uOf x).1) * ψ.ofLp i
        rw [mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Cslib.Quantum.pureState_apply, Pi.star_apply]
        ring
      have hnormS : superposState α β (φ (uOf x) (uPerpOf x)) (uOf x).1 (uPerpOf x).1 =
          ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ)⁻¹ : ℂ) • Cslib.Quantum.pureState ψ :=
        superposState_eq_smul_pureState_of_orth α β _ hu_norm hp_norm (horth_uu x)
      rw [hnormS, map_smul, LinearMap.smul_apply, hlin, inner_smul_right, inner_smul_right,
        hp_ψ, hψ_u, star_mul]
      have hconj_exp : star (Complex.exp (Complex.I * (φ (uOf x) (uPerpOf x) : ℂ))) =
          Complex.exp (-(Complex.I * (φ (uOf x) (uPerpOf x) : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          neg_mul]
      rw [hconj_exp]
      ring
    have hdiff_inner : inner ℂ (uPerpOf x).1
        ((M x - superposState α β (φ (uOf x) (uPerpOf x)) (uOf x).1 (uPerpOf x).1).toEuclideanLin
          (uOf x).1) =
        g x - ((star α * β) / ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (φ (uOf x) (uPerpOf x) : ℂ))) := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, hS_entry]
    have hA_psd :
        (A (pureStateOfSphere (uOf x), pureStateOfSphere (uPerpOf x))).1.PosSemidef :=
      (mem_nonzeroPosSemidef_iff_ne_zero.mp
        (A (pureStateOfSphere (uOf x), pureStateOfSphere (uPerpOf x))).2).1
    have hM_herm : (M x).IsHermitian := by
      dsimp only [M]
      rw [normalizeDensity_eq_inv_trace_smul hA_psd]
      have htr : (A (pureStateOfSphere (uOf x), pureStateOfSphere (uPerpOf x))).1.trace =
          ((A (pureStateOfSphere (uOf x), pureStateOfSphere (uPerpOf x))).1.trace.re : ℂ) :=
        Complex.ext rfl (Complex.nonneg_iff.mp hA_psd.trace_nonneg).2.symm
      rw [htr, ← Complex.ofReal_inv]
      exact (hA_psd.smul
        (inv_nonneg.mpr (Complex.nonneg_iff.mp hA_psd.trace_nonneg).1)).isHermitian
    have hS_herm :
        (superposState α β (φ (uOf x) (uPerpOf x)) (uOf x).1 (uPerpOf x).1).IsHermitian := by
      rw [superposState_eq_smul_pureState_of_orth α β _ hu_norm hp_norm (horth_uu x)]
      exact ((Cslib.Quantum.posSemidef_pureState _).smul (by positivity)).isHermitian
    have hbound := two_mul_norm_inner_le_traceNorm_of_isHermitian
      (hM_herm.sub hS_herm) hp_norm hu_norm (horth_pu x)
    rw [hdiff_inner] at hbound
    have hstrict := happrox (uOf x) (uPerpOf x) (horth_uu x)
    have hlt : 2 * ‖g x - ((star α * β) / ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (φ (uOf x) (uPerpOf x) : ℂ)))‖ <
        2 * (‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2)) := hbound.trans_lt hstrict
    intro hgx0
    rw [hgx0, zero_sub, norm_neg, norm_mul, norm_div, norm_mul, norm_star, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ‖α‖ ^ 2 + ‖β‖ ^ 2)] at hlt
    have hexp_norm : ‖Complex.exp (-(Complex.I * (φ (uOf x) (uPerpOf x) : ℂ)))‖ = 1 := by
      have : -(Complex.I * (φ (uOf x) (uPerpOf x) : ℂ)) =
          ((-φ (uOf x) (uPerpOf x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp_norm, mul_one] at hlt
    exact lt_irrefl _ hlt
  -- Step 3: Renormalize `g` into `S¹` (`eq_renorm`, `main.tex:353`), contradicting Lemma 1.
  let gHat : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → Circle :=
    fun x ↦ ⟨g x / (‖g x‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr (hg_ne_zero x)),
        div_self (norm_ne_zero_iff.mpr (hg_ne_zero x))])⟩
  have hgHat_cont : Continuous gHat := by
    have hdiv : Continuous (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        g x / (‖g x‖ : ℂ)) :=
      hg_cont.div (Complex.continuous_ofReal.comp hg_cont.norm) fun x ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hg_ne_zero x))
    exact hdiv.subtype_mk _
  have hgHat_hom : IsHomogeneousOnSphere 2 gHat := by
    intro c x
    apply Subtype.ext
    change g (circleSmulSphere c x) / (‖g (circleSmulSphere c x)‖ : ℂ) =
      (c : ℂ) ^ (2 : ℤ) * (g x / (‖g x‖ : ℂ))
    rw [hg_hom c x, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, zpow_two]
    ring
  exact not_exists_continuous_twoHomogeneous ⟨gHat, hgHat_cont, hgHat_hom⟩

/-- **Theorem 1 (`thm_superpos`, `main.tex:197-204`)**: Let `α, β ∈ ℂ \ {0}` and `dim H ≥ 2`.
There is no continuous function `A : D_pure(H) × D_pure(H) → D_+(H)` approximating a superposition
`α e^{iφ(|u⟩,|v⟩)} |u⟩ + β |v⟩` within trace norm strictly less than `|α||β| / (|α|² + |β|²)`
on all orthogonal pure-state pairs. -/
theorem not_exists_continuous_approx_superposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ ∃ (A : pureStates ι × pureStates ι → nonzeroPosSemidef ι)
        (φ : sphere (0 : EuclideanSpace ℂ ι) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ),
      Continuous A ∧
      ∀ (u v : sphere (0 : EuclideanSpace ℂ ι) 1), inner ℂ u.1 v.1 = 0 →
        (Cslib.Quantum.normalizeDensity (A (pureStateOfSphere u, pureStateOfSphere v)).1 -
          superposState α β (φ u v) u.1 v.1).traceNorm <
          ‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
  rintro ⟨A, φ, hA_cont, happrox⟩
  refine not_exists_continuous_approx_superposition_tight hcard hα hβ
    ⟨A, φ, hA_cont, fun u v h ↦ ?_⟩
  have hpos : 0 < ‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
    have := norm_pos_iff.mpr hα
    have := norm_pos_iff.mpr hβ
    positivity
  linarith [happrox u v h]

/-- **Result 1 (`result_sup`, `main.tex:130-132`)**: No postselection circuit on any number of
copies of `|u⟩` and `|v⟩` approximates their superposition within trace norm strictly less than
`|α||β| / (|α|² + |β|²)` on all orthogonal pure-state pairs. -/
theorem not_exists_postselection_approx_superposition {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ ∃ (C : PostselectionCircuit ι)
        (φ : sphere (0 : EuclideanSpace ℂ ι) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ),
      ∀ (u v : sphere (0 : EuclideanSpace ℂ ι) 1), inner ℂ u.1 v.1 = 0 →
        (Cslib.Quantum.normalizeDensity (C.output (pureStateOfSphere u, pureStateOfSphere v)).1 -
          superposState α β (φ u v) u.1 v.1).traceNorm <
          ‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
  rintro ⟨C, φ, happrox⟩
  exact not_exists_continuous_approx_superposition hcard hα hβ
    ⟨C.output, φ, C.continuous_output, happrox⟩

/-- Corollary of Result 1 (`result_sup`, `main.tex:130-132`): no postselection circuit approximates
superpositions for all pairs of pure states `|u⟩, |v⟩ ∈ H` (without the orthogonality promise). -/
theorem not_exists_postselection_approx_superposition_all {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ ∃ (C : PostselectionCircuit ι)
        (φ : sphere (0 : EuclideanSpace ℂ ι) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ),
      ∀ (u v : sphere (0 : EuclideanSpace ℂ ι) 1),
        (Cslib.Quantum.normalizeDensity (C.output (pureStateOfSphere u, pureStateOfSphere v)).1 -
          superposState α β (φ u v) u.1 v.1).traceNorm <
          ‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
  rintro ⟨C, φ, happrox⟩
  exact not_exists_postselection_approx_superposition hcard hα hβ
    ⟨C, φ, fun u v _ ↦ happrox u v⟩

/-- **Sharp Result 1 (tight factor-of-2 bound)**: No postselection circuit on any number of
copies of `|u⟩` and `|v⟩` approximates their superposition within trace norm strictly less than
`2 |α||β| / (|α|² + |β|²)` on all orthogonal pure-state pairs. -/
theorem not_exists_postselection_approx_superposition_tight {ι : Type u} [Fintype ι]
    [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ ∃ (C : PostselectionCircuit ι)
        (φ : sphere (0 : EuclideanSpace ℂ ι) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ),
      ∀ (u v : sphere (0 : EuclideanSpace ℂ ι) 1), inner ℂ u.1 v.1 = 0 →
        (Cslib.Quantum.normalizeDensity (C.output (pureStateOfSphere u, pureStateOfSphere v)).1 -
          superposState α β (φ u v) u.1 v.1).traceNorm <
          2 * (‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2)) := by
  rintro ⟨C, φ, happrox⟩
  exact not_exists_continuous_approx_superposition_tight hcard hα hβ
    ⟨C.output, φ, C.continuous_output, happrox⟩

/-- Corollary of Sharp Result 1: no postselection circuit approximates superpositions within trace
norm strictly less than `2 |α||β| / (|α|² + |β|²)` for all pairs of pure states. -/
theorem not_exists_postselection_approx_superposition_all_tight {ι : Type u} [Fintype ι]
    [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ ∃ (C : PostselectionCircuit ι)
        (φ : sphere (0 : EuclideanSpace ℂ ι) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ),
      ∀ (u v : sphere (0 : EuclideanSpace ℂ ι) 1),
        (Cslib.Quantum.normalizeDensity (C.output (pureStateOfSphere u, pureStateOfSphere v)).1 -
          superposState α β (φ u v) u.1 v.1).traceNorm <
          2 * (‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2)) := by
  rintro ⟨C, φ, happrox⟩
  exact not_exists_postselection_approx_superposition_tight hcard hα hβ
    ⟨C, φ, fun u v _ ↦ happrox u v⟩

/-- **Tightness of `2 |α||β| / (|α|² + |β|²)` (controlled-SWAP / p-swap protocol)**:
A `1`-copy deterministic (`Π_succ = 1`) postselection circuit using a biased ancilla
`(|α| |0⟩ + |β| |1⟩) / √(|α|² + |β|²)` followed by a controlled-SWAP outputs the incoherent mixture
`(|α|² |u⟩⟨u| + |β|² |v⟩⟨v|) / (|α|² + |β|²)`, which achieves trace-norm distance exactly
`2 |α||β| / (|α|² + |β|²)` to `superposState α β φ u v` on every orthogonal pure-state pair. -/
theorem exists_postselection_tight_superposition {ι : Type u} [Fintype ι] [DecidableEq ι]
    (_hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ C : PostselectionCircuit ι,
      C.copiesU = 1 ∧ C.copiesV = 1 ∧
      ∀ (u v : sphere (0 : EuclideanSpace ℂ ι) 1), inner ℂ u.1 v.1 = 0 →
        ∀ φ : ℝ,
          (Cslib.Quantum.normalizeDensity
              (C.output (pureStateOfSphere u, pureStateOfSphere v)).1 -
            superposState α β φ u.1 v.1).traceNorm =
            2 * (‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2)) := by
  let Anc := ULift.{u} (Fin 2)
  let Trash := ι × ULift.{u} (Fin 2)
  let r : ℝ := Real.sqrt (‖α‖ ^ 2 + ‖β‖ ^ 2)
  have hden_pos : 0 < ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
    have := norm_pos_iff.mpr hα
    have := norm_pos_iff.mpr hβ
    positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hden_pos
  let anc0 : EuclideanSpace ℂ Anc :=
    WithLp.toLp 2 fun b : Anc ↦
      if b.down = 0 then ((‖α‖ / r : ℝ) : ℂ) else ((‖β‖ / r : ℝ) : ℂ)
  have hanc0_norm : ‖anc0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ b : Anc, ‖anc0.ofLp b‖ ^ 2) = 1 := by
      rw [← (Equiv.ulift (α := Fin 2)).symm.sum_comp]
      simp only [Fin.sum_univ_two, Equiv.ulift_symm_apply, anc0, Fin.isValue, ↓reduceIte,
        one_ne_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ‖α‖ / r),
        abs_of_nonneg (by positivity : 0 ≤ ‖β‖ / r)]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hden_pos.le, div_self hden_pos.ne']
    rw [hsum, Real.sqrt_one]
  let e : ι × Trash ≃ ((Fin 1 → ι) × (Fin 1 → ι)) × Anc :=
    { toFun := fun ⟨i, j, b⟩ ↦ ((fun _ ↦ i, fun _ ↦ j), b)
      invFun := fun ⟨⟨f, g⟩, b⟩ ↦ (f 0, (g 0, b))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨f, g⟩, b⟩ ↦ by
        ext k
        · simp [Fin.fin_one_eq_zero k]
        · simp [Fin.fin_one_eq_zero k]
        · rfl }
  let cswap : ι × Trash → ι × Trash := fun ⟨i, j, b⟩ ↦
    if b.down = 0 then (i, j, b) else (j, i, b)
  have hcswap_inv : ∀ x, cswap (cswap x) = x := by
    rintro ⟨i, j, ⟨b⟩⟩
    fin_cases b <;> rfl
  let fBij : ι × Trash ≃ ((Fin 1 → ι) × (Fin 1 → ι)) × Anc :=
    { toFun := fun x ↦ e (cswap x)
      invFun := fun y ↦ cswap (e.symm y)
      left_inv := fun x ↦ by simp [hcswap_inv]
      right_inv := fun y ↦ by simp [hcswap_inv] }
  let V : Matrix (ι × Trash) (((Fin 1 → ι) × (Fin 1 → ι)) × Anc) ℂ :=
    Matrix.of fun row col ↦ if fBij row = col then 1 else 0
  have hV_apply : ∀ row col, V row col = if fBij row = col then 1 else 0 := fun _ _ ↦ rfl
  have hVl : Vᴴ * V = 1 := by
    ext c₁ c₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (fBij.symm c₁)]
    · rw [conjTranspose_apply, hV_apply, hV_apply]
      by_cases h : c₁ = c₂
      · subst h; simp
      · simp [h]
    · intro row _ hrow
      rw [conjTranspose_apply, hV_apply,
        ite_eq_right (fun h ↦ hrow (fBij.eq_symm_apply.mpr h)), star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hVr : V * Vᴴ = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (fBij r₁)]
    · rw [conjTranspose_apply, hV_apply, hV_apply]
      by_cases h : r₁ = r₂
      · subst h; simp
      · have hf : fBij r₂ ≠ fBij r₁ := fun h' ↦ h (fBij.injective h').symm
        simp [h, hf]
    · intro col _ hcol
      rw [hV_apply, ite_eq_right (Ne.symm hcol), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let a2 : ℝ := ‖α‖ ^ 2 / (‖α‖ ^ 2 + ‖β‖ ^ 2)
  let b2 : ℝ := ‖β‖ ^ 2 / (‖α‖ ^ 2 + ‖β‖ ^ 2)
  have ha2_eq : (‖α‖ / r) ^ 2 = a2 := by
    rw [div_pow, Real.sq_sqrt hden_pos.le]
  have hb2_eq : (‖β‖ / r) ^ 2 = b2 := by
    rw [div_pow, Real.sq_sqrt hden_pos.le]
  have hraw_formula : ∀ (ρ σ : Matrix ι ι ℂ),
      postselectionRawOutput anc0 V 1 ρ σ =
        ((a2 : ℂ) * σ.trace) • ρ + ((b2 : ℂ) * ρ.trace) • σ := by
    intro ρ σ
    rw [postselectionRawOutput_eq, Matrix.one_mul, Matrix.mul_one]
    ext i i'
    simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.trace, Matrix.diag_apply]
    have hent : ∀ (j : ι) (b : Anc),
        (V * ((kronPow 1 ρ ⊗ₖ kronPow 1 σ) ⊗ₖ Cslib.Quantum.pureState anc0) * Vᴴ)
            (i, (j, b)) (i', (j, b)) =
          if b.down = 0 then (a2 : ℂ) * σ j j * ρ i i'
          else (b2 : ℂ) * ρ j j * σ i i' := by
      intro j b
      rw [Matrix.mul_apply, Finset.sum_eq_single (fBij (i', (j, b)))]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (fBij (i, (j, b)))]
        · rw [conjTranspose_apply, hV_apply, hV_apply, ite_eq_left rfl, ite_eq_left rfl,
            star_one, one_mul, mul_one]
          rcases b with ⟨b⟩
          fin_cases b
          · have hb0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
            dsimp only [fBij, Equiv.coe_fn_mk, cswap, e, anc0]
            simp only [hb0, ↓reduceIte, Matrix.kroneckerMap_apply, kronPow_apply,
              Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
              Cslib.Quantum.pureState_apply]
            have hanc_sq : ((‖α‖ / r : ℝ) : ℂ) * star ((‖α‖ / r : ℝ) : ℂ) = (a2 : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, ha2_eq]
            rw [mul_assoc, hanc_sq]
            ring
          · have hb1 : (⟨1, Nat.one_lt_two⟩ : Fin 2) ≠ 0 := by decide
            dsimp only [fBij, Equiv.coe_fn_mk, cswap, e, anc0]
            simp only [hb1, ↓reduceIte, Matrix.kroneckerMap_apply, kronPow_apply,
              Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
              Cslib.Quantum.pureState_apply]
            have hanc_sq : ((‖β‖ / r : ℝ) : ℂ) * star ((‖β‖ / r : ℝ) : ℂ) = (b2 : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hb2_eq]
            rw [mul_assoc, hanc_sq]
            ring
        · intro c₁ _ hc₁
          rw [hV_apply, ite_eq_right (Ne.symm hc₁), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c₂ _ hc₂
        rw [conjTranspose_apply, hV_apply, ite_eq_right (Ne.symm hc₂), star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Fintype.sum_prod_type]
    have hsplit : (∑ j : ι, ∑ b : Anc,
        (V * ((kronPow 1 ρ ⊗ₖ kronPow 1 σ) ⊗ₖ Cslib.Quantum.pureState anc0) * Vᴴ)
          (i, (j, b)) (i', (j, b))) =
        ∑ j : ι, ((a2 : ℂ) * σ j j * ρ i i' + (b2 : ℂ) * ρ j j * σ i i') := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← (Equiv.ulift (α := Fin 2)).symm.sum_comp]
      simp [hent]
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
  let C : PostselectionCircuit ι :=
    { copiesU := 1
      copiesV := 1
      Anc := Anc
      fintypeAnc := inferInstance
      decEqAnc := inferInstance
      ancState := anc0
      norm_ancState := hanc0_norm
      Trash := Trash
      fintypeTrash := inferInstance
      decEqTrash := inferInstance
      unitary := V
      unitary_left := hVl
      unitary_right := hVr
      projSucc := 1
      projSucc_herm := Matrix.isHermitian_one
      projSucc_idem := Matrix.one_mul 1
      pos_trace := fun ρ σ ↦ by
        rw [hraw_formula ρ.1 σ.1]
        have hρ_dm := isDensityMatrix_of_mem_pureStates ρ.2
        have hσ_dm := isDensityMatrix_of_mem_pureStates σ.2
        rw [hρ_dm.trace_eq_one, hσ_dm.trace_eq_one, mul_one, mul_one,
          Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
          hρ_dm.trace_eq_one, hσ_dm.trace_eq_one, smul_eq_mul, smul_eq_mul,
          mul_one, mul_one, ← Complex.ofReal_add, Complex.ofReal_re]
        dsimp only [a2, b2]
        rw [← add_div, div_self hden_pos.ne']
        norm_num }
  refine ⟨C, rfl, rfl, fun u v horth φ ↦ ?_⟩
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hu_tr : (Cslib.Quantum.pureState u.1).trace = 1 := by
    rw [← pureStateOfSphere_val u]
    exact (isDensityMatrix_of_mem_pureStates (pureStateOfSphere u).2).trace_eq_one
  have hv_tr : (Cslib.Quantum.pureState v.1).trace = 1 := by
    rw [← pureStateOfSphere_val v]
    exact (isDensityMatrix_of_mem_pureStates (pureStateOfSphere v).2).trace_eq_one
  have hC_out : (C.output (pureStateOfSphere u, pureStateOfSphere v)).1 =
      (a2 : ℂ) • Cslib.Quantum.pureState u.1 + (b2 : ℂ) • Cslib.Quantum.pureState v.1 := by
    rw [PostselectionCircuit.output_val, PostselectionCircuit.outputMatrix_eq]
    change postselectionRawOutput anc0 V 1 (pureStateOfSphere u).1 (pureStateOfSphere v).1 = _
    rw [hraw_formula, pureStateOfSphere_val, pureStateOfSphere_val, hu_tr, hv_tr, mul_one, mul_one]
  have hC_tr : (C.output (pureStateOfSphere u, pureStateOfSphere v)).1.trace = 1 := by
    rw [hC_out, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      hu_tr, hv_tr, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add]
    dsimp only [a2, b2]
    rw [← add_div, div_self hden_pos.ne']
    simp
  have hC_norm : Cslib.Quantum.normalizeDensity
      (C.output (pureStateOfSphere u, pureStateOfSphere v)).1 =
      (a2 : ℂ) • Cslib.Quantum.pureState u.1 + (b2 : ℂ) • Cslib.Quantum.pureState v.1 := by
    have hC_psd := (mem_nonzeroPosSemidef_iff_ne_zero.mp
      (C.output (pureStateOfSphere u, pureStateOfSphere v)).2).1
    rw [normalizeDensity_eq_inv_trace_smul hC_psd, hC_tr, inv_one, one_smul, hC_out]
  let α' : ℂ := α * Complex.exp (Complex.I * (φ : ℂ))
  have hα'_norm : ‖α'‖ = ‖α‖ := by
    simp only [α', norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  let z : ℂ := (α' * star β) / ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ)
  let Uv := Matrix.vecMulVec u.1.ofLp (star v.1.ofLp)
  let Vu := Matrix.vecMulVec v.1.ofLp (star u.1.ofLp)
  let X : Matrix ι ι ℂ := z • Uv + star z • Vu
  have hS_exp : superposState α β φ u.1 v.1 =
      (a2 : ℂ) • Cslib.Quantum.pureState u.1 + (b2 : ℂ) • Cslib.Quantum.pureState v.1 + X := by
    rw [superposState_eq_smul_pureState_of_orth α β φ hu_norm hv_norm horth]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, X, Uv, Vu,
      Cslib.Quantum.pureState_apply, superposVec_eq, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, Pi.star_apply, Matrix.vecMulVec_apply, star_add, star_mul]
    have ha_mul : α' * star α' = ((‖α‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα'_norm]
      push_cast; rfl
    have hb_mul : β * star β = ((‖β‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have hstar_z : star z = (star α' * β) / ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [z]
      rw [star_div₀, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
      ring
    have hden_c : ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    rw [hstar_z]
    dsimp only [a2, b2, z]
    have hstar_α' : star (Complex.exp (Complex.I * (φ : ℂ))) * star α = star α' := by
      simp only [α', star_mul]
    rw [hstar_α', show α * Complex.exp (Complex.I * (φ : ℂ)) = α' from rfl]
    push_cast at hden_c ⊢
    field_simp [hden_c]
    linear_combination (u.1.ofLp i * star (u.1.ofLp j)) * ha_mul +
      (v.1.ofLp i * star (v.1.ofLp j)) * hb_mul
  have hdiff_eq : Cslib.Quantum.normalizeDensity
        (C.output (pureStateOfSphere u, pureStateOfSphere v)).1 -
      superposState α β φ u.1 v.1 = -X := by
    rw [hC_norm, hS_exp]
    abel
  rw [hdiff_eq, Matrix.traceNorm_neg]
  let Pu := Cslib.Quantum.pureState u.1
  let Pv := Cslib.Quantum.pureState v.1
  let P := Pu + Pv
  have huv : inner ℂ v.1 u.1 = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hUv_herm : Uvᴴ = Vu := by
    ext i j; simp [Uv, Vu, conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hVu_herm : Vuᴴ = Uv := by
    ext i j; simp [Uv, Vu, conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hUv_sq : Uv * Uv = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ k : ι, Uv i k * Uv k j) = u.1.ofLp i * star (v.1.ofLp j) * inner ℂ v.1 u.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Uv, Matrix.vecMulVec_apply, Pi.star_apply]
      ring
    rw [hsum, huv, mul_zero]
  have hVu_sq : Vu * Vu = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ k : ι, Vu i k * Vu k j) = v.1.ofLp i * star (u.1.ofLp j) * inner ℂ u.1 v.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Vu, Matrix.vecMulVec_apply, Pi.star_apply]
      ring
    rw [hsum, horth, mul_zero]
  have hUv_Vu : Uv * Vu = Pu := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : (∑ k : ι, Uv i k * Vu k j) =
        u.1.ofLp i * star (u.1.ofLp j) * inner ℂ v.1 v.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Uv, Vu, Matrix.vecMulVec_apply, Pi.star_apply]
      ring
    rw [hsum, inner_self_eq_norm_sq_to_K, hv_norm]
    simp [Pu, Cslib.Quantum.pureState_apply]
  have hVu_Uv : Vu * Uv = Pv := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : (∑ k : ι, Vu i k * Uv k j) =
        v.1.ofLp i * star (v.1.ofLp j) * inner ℂ u.1 u.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Uv, Vu, Matrix.vecMulVec_apply, Pi.star_apply]
      ring
    rw [hsum, inner_self_eq_norm_sq_to_K, hu_norm]
    simp [Pv, Cslib.Quantum.pureState_apply]
  have hXX : Xᴴ * X = ((‖z‖ ^ 2 : ℝ) : ℂ) • P := by
    have hXh : Xᴴ = X := by
      simp only [X, conjTranspose_add, conjTranspose_smul, hUv_herm, hVu_herm, star_star]
      abel
    rw [hXh]
    dsimp only [X, P]
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, hUv_sq, hVu_sq, hUv_Vu, hVu_Uv]
    simp only [smul_zero, zero_add, add_zero]
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hzz' : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, hzz]
    rw [hzz, hzz', ← smul_add]
  have hPuPv : Pu * Pv = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ k : ι, Pu i k * Pv k j) =
        u.1.ofLp i * star (v.1.ofLp j) * inner ℂ u.1 v.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pu, Pv, Cslib.Quantum.pureState_apply, Pi.star_apply]
      ring
    rw [hsum, horth, mul_zero]
  have hPvPu : Pv * Pu = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsum : (∑ k : ι, Pv i k * Pu k j) =
        v.1.ofLp i * star (u.1.ofLp j) * inner ℂ v.1 u.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pu, Pv, Cslib.Quantum.pureState_apply, Pi.star_apply]
      ring
    rw [hsum, huv, mul_zero]
  have hP2 : P * P = P := by
    dsimp only [P]
    rw [add_mul, mul_add, mul_add, Cslib.Quantum.pureState_mul_self_of_norm_eq_one u.1 hu_norm,
      Cslib.Quantum.pureState_mul_self_of_norm_eq_one v.1 hv_norm, hPuPv, hPvPu, add_zero, zero_add]
  have hP_psd : P.PosSemidef :=
    (Cslib.Quantum.posSemidef_pureState u.1).add (Cslib.Quantum.posSemidef_pureState v.1)
  have hsqrt : CFC.sqrt (Xᴴ * X) = ‖z‖ • P := by
    apply CFC.sqrt_unique _ (hP_psd.smul (norm_nonneg z)).nonneg
    change (‖z‖ • P) * (‖z‖ • P) = Xᴴ * X
    rw [hXX, smul_mul_smul_comm, hP2]
    ext i j
    simp [Complex.real_smul, sq]
  change (CFC.sqrt (Xᴴ * X)).trace.re = 2 * (‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2))
  rw [hsqrt, Matrix.trace_smul, Matrix.trace_add]
  have htrace_re : (‖z‖ • (Pu.trace + Pv.trace)).re = 2 * ‖z‖ := by
    rw [show Pu.trace = 1 from hu_tr, show Pv.trace = 1 from hv_tr, one_add_one_eq_two,
      Complex.real_smul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  have hz_norm : ‖z‖ = ‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
    dsimp only [z]
    rw [norm_div, norm_mul, norm_star, hα'_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hden_pos]
  rw [htrace_re, hz_norm]

/-! ### Non-vacuity witnesses on a non-degenerate `2`-dimensional Hilbert space -/

/-- Non-vacuity witness: `PostselectionCircuit (Fin 2)` is genuinely inhabited by a `1`-copy
identity postselection circuit outputting `|u⟩⟨u|`. -/
theorem nonempty_postselectionCircuit_fin_two : Nonempty (PostselectionCircuit (Fin 2)) := by
  let e : Fin 2 × PUnit ≃ ((Fin 1 → Fin 2) × (Fin 0 → Fin 2)) × PUnit :=
    { toFun := fun ⟨i, _⟩ ↦ ((fun _ ↦ i, Fin.elim0), PUnit.unit)
      invFun := fun ⟨⟨f, _⟩, _⟩ ↦ (f 0, PUnit.unit)
      left_inv := fun ⟨_, ⟨⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨f, g⟩, ⟨⟩⟩ ↦ by
        ext k
        · simp [Fin.fin_one_eq_zero k]
        · exact Fin.elim0 k }
  let V : Matrix (Fin 2 × PUnit) (((Fin 1 → Fin 2) × (Fin 0 → Fin 2)) × PUnit) ℂ :=
    Matrix.of fun r c ↦ if e r = c then 1 else 0
  have hV_apply : ∀ r c, V r c = if e r = c then 1 else 0 := fun _ _ ↦ rfl
  have hVl : Vᴴ * V = 1 := by
    ext c₁ c₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e.symm c₁)]
    · rw [conjTranspose_apply, hV_apply, hV_apply]
      by_cases h : c₁ = c₂
      · subst h; simp
      · simp [h]
    · intro r _ hr
      rw [conjTranspose_apply, hV_apply, ite_eq_right (fun h ↦ hr (e.eq_symm_apply.mpr h)),
        star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hVr : V * Vᴴ = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e r₁)]
    · rw [conjTranspose_apply, hV_apply, hV_apply]
      by_cases h : r₁ = r₂
      · subst h; simp
      · have he : e r₂ ≠ e r₁ := fun h' ↦ h (e.injective h').symm
        simp [h, he]
    · intro c _ hc
      rw [hV_apply, ite_eq_right (Ne.symm hc), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let anc0 : EuclideanSpace ℂ PUnit := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have hanc0 : ‖anc0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [anc0]
  refine ⟨{
    copiesU := 1
    copiesV := 0
    Anc := PUnit
    fintypeAnc := inferInstance
    decEqAnc := inferInstance
    ancState := anc0
    norm_ancState := hanc0
    Trash := PUnit
    fintypeTrash := inferInstance
    decEqTrash := inferInstance
    unitary := V
    unitary_left := hVl
    unitary_right := hVr
    projSucc := 1
    projSucc_herm := Matrix.isHermitian_one
    projSucc_idem := Matrix.one_mul 1
    pos_trace := fun ρ σ ↦ ?_
  }⟩
  have hraw : postselectionRawOutput anc0 V 1 ρ.1 σ.1 = ρ.1 := by
    rw [postselectionRawOutput_eq, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Cslib.Quantum.partialTraceRight_apply, Fintype.sum_unique]
    change (V * ((kronPow 1 ρ.1 ⊗ₖ kronPow 0 σ.1) ⊗ₖ Cslib.Quantum.pureState anc0) * Vᴴ)
        (i, PUnit.unit) (j, PUnit.unit) = ρ.1 i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e (j, PUnit.unit))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (e (i, PUnit.unit))]
      · rw [conjTranspose_apply, hV_apply, hV_apply, ite_eq_left rfl, ite_eq_left rfl, star_one,
          one_mul, mul_one]
        simp [e, Matrix.kroneckerMap_apply, kronPow_apply, Cslib.Quantum.pureState_apply, anc0]
      · intro c₁ _ hc₁
        rw [hV_apply, ite_eq_right (Ne.symm hc₁), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c₂ _ hc₂
      rw [conjTranspose_apply, hV_apply, ite_eq_right (Ne.symm hc₂), star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hraw, (isDensityMatrix_of_mem_pureStates ρ.2).trace_eq_one, Complex.one_re]
  norm_num

end SuperpositionTheorem

end Papers.arxiv_2111_02391
