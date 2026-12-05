module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Gavorová, "Topologically driven
   no-superposing theorem with a tight error bound", arXiv:2111.02391,
   https://arxiv.org/abs/2111.02391, DOI: https://doi.org/10.22331/q-2025-11-20-1916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02391.Defs
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Topological No-Superposing Theorem (`arXiv:2111.02391`, §1.1 & §2.1)

Formalizes Proposition 1 (`prop_cont`), Lemma 1 (`lem_2homog`), Theorem 1 (`thm_superpos`), and
Result 1 (`result_sup`) of Zuzana Gavorová, *Topologically driven no-superposing theorem with a
tight error bound* (`arXiv:2111.02391`, `main.tex`).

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
* `Papers.arxiv_2111_02391.not_exists_continuous_approx_superposition`: Theorem 1
  (`thm_superpos`), no continuous map `D_pure(H) × D_pure(H) → D_+(H)` approximates a
  superposition on orthogonal inputs within trace norm `< |α||β| / (|α|² + |β|²)`.
* `Papers.arxiv_2111_02391.not_exists_postselection_approx_superposition`: Result 1
  (`result_sup`), no postselection circuit approximates superpositions on orthogonal inputs.
-/

public section

namespace Papers.arxiv_2111_02391

open Matrix Metric
open scoped Kronecker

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
  -- Step 2: `g(x) ≠ 0` everywhere by the strict trace-norm bound (`main.tex:342-351`).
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
    have hbound := norm_inner_le_traceNorm
      (M x - superposState α β (φ (uOf x) (uPerpOf x)) (uOf x).1 (uPerpOf x).1)
      (uPerpOf x).1 (uOf x).1
    rw [hp_norm, hu_norm, one_mul, one_mul, hdiff_inner] at hbound
    have hstrict := happrox (uOf x) (uPerpOf x) (horth_uu x)
    have hlt : ‖g x - ((star α * β) / ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (φ (uOf x) (uPerpOf x) : ℂ)))‖ <
        ‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2) := hbound.trans_lt hstrict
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
