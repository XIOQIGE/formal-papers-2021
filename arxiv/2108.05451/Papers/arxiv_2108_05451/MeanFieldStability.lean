module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond J. Higham, Henry-Louis de
   Kergorlay, "Mean Field Analysis of Hypergraph Contagion Models", arXiv:2108.05451,
   https://arxiv.org/abs/2108.05451. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05451.BernoulliIdentities
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.Contraction

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Mean Field Jacobian, Local and Global Stability, and Threshold Comparison

Formalization of Sections 5 and 6 (`\label{thm: local stability}`,
`\label{thm: global stability concave}`, `\label{thm: global stability collective}`, and the
concave slope threshold comparison) of Higham and de Kergorlay (`arXiv:2108.05451`) for the
first-order mean field hypergraph SIS system `dp/dt = mfField H β δ f p` on `EuclideanSpace ℝ V`
and `ODE.boxCube V 0 1`:

- **Exact Jacobian (`mfJacobian`, `hasFDerivAt_mfField`, `mfJacobian_zero_eq`)**: full Fréchet
  derivative of `mfField H β δ f` everywhere on `EuclideanSpace ℝ V` via `Matrix.toEuclideanCLM`
  and `Matrix.toLpCLM 2`, and exact evaluation `(β * f 1) • W - δ • 1` at `0`.
- **Theorem 5.1 (`\label{thm: local stability}`, `thm_local_stability`)**: Hurwitz stability of
  `mfJacobian H β δ f 0` and Poincaré--Lyapunov local exponential stability of `0` under
  `β * f 1 * λ_max(W) < δ`.
- **Theorem 5.2 (`\label{thm: global stability concave}`, `thm_global_stability_concave_boxCube`,
  `thm_global_stability_concave_contraction`)**: global forward well-posedness on `[0, ∞)` in
  `ODE.boxCube V 0 1`, quadratic Lyapunov exponential decay, and Hartman symmetric-Jacobian
  contraction (`Matrix.lpLogNorm 2`) on `ODE.boxCube V 0 1` for concave `f` on `[0, ∞)` with
  `f 0 = 0` and `∀ m : ℕ, 0 ≤ f m`.
- **Theorem 5.3 (`\label{thm: global stability collective}`,
  `thm_global_stability_collective_boxCube`)**: global forward well-posedness and exponential decay
  on `ODE.boxCube V 0 1` for `collectiveRate c₁ c₂` via Markov's inequality
  `sum_psi_filter_ge_le` and quadratic Lyapunov comparison.
- **Section 6 threshold comparison (`sec_compare_threshold_le_deriv`)**: proof that `f 1 ≤ f'(0)`
  for concave `f` on `[0, ∞)` with `f 0 = 0`, making `β * f 1 * λ_max(W) < δ` less restrictive
  than the alternative mean field threshold `β * f'(0) * λ_max(W) < δ`.

All proofs use standard Lean axioms only, and all declarations live strictly in
`namespace Papers.arxiv_2108_05451`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set Topology
open scoped BigOperators Hypergraph Matrix NNReal InnerProductSpace

namespace Papers.arxiv_2108_05451

section Jacobian

variable {V : Type*}

/-- Exact Jacobian matrix `∇ g(p)` of `mfField H β δ f` at `p : EuclideanSpace ℝ V`
(Equations (5.2)--(5.3) of `arXiv:2108.05451`). -/
def mfJacobian [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℕ → ℝ)
    (p : EuclideanSpace ℝ V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    β * (∑ h ∈ activeEdges H,
      incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l j p.ofLp) *
      (1 - p.ofLp i) -
    if i = j then
      β * (∑ h ∈ activeEdges H,
        incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp) + δ
    else 0

theorem mfJacobian_def [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℕ → ℝ)
    (p : EuclideanSpace ℝ V) :
    mfJacobian H β δ f p = Matrix.of fun i j ↦
      β * (∑ h ∈ activeEdges H,
        incidenceEntry i h *
          ∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l j p.ofLp) *
        (1 - p.ofLp i) -
      if i = j then
        β * (∑ h ∈ activeEdges H,
          incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp) + δ
      else 0 := by rfl

@[simp]
theorem mfJacobian_apply [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℕ → ℝ)
    (p : EuclideanSpace ℝ V) (i j : V) :
    mfJacobian H β δ f p i j =
      β * (∑ h ∈ activeEdges H,
        incidenceEntry i h *
          ∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l j p.ofLp) *
        (1 - p.ofLp i) -
      if i = j then
        β * (∑ h ∈ activeEdges H,
          incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp) + δ
      else 0 := by rfl

theorem mfJacobian_apply_of_ne [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) (p : EuclideanSpace ℝ V) {i j : V} (hij : i ≠ j) :
    mfJacobian H β δ f p i j =
      β * (∑ h ∈ activeEdges H,
        incidenceEntry i h *
          ∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l j p.ofLp) *
        (1 - p.ofLp i) := by
  rw [mfJacobian_apply, ite_eq_right_iff.mpr fun h ↦ (hij h).elim, sub_zero]

theorem mfJacobian_apply_self [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) (p : EuclideanSpace ℝ V) (i : V) :
    mfJacobian H β δ f p i i =
      β * (∑ h ∈ activeEdges H,
        incidenceEntry i h *
          ∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l i p.ofLp) *
        (1 - p.ofLp i) -
      β * (∑ h ∈ activeEdges H,
        incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp) - δ := by
  rw [mfJacobian_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  ring

private lemma sum_range_psiPartialDeriv_eq_Icc [DecidableEq V] (h : Finset V) (j : V)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : V → ℝ) :
    ∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l j p =
      ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p := by
  rw [Finset.sum_range_succ', hf0, zero_mul, add_zero]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le m), hm⟩
  · intro a _ b _ hab; omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

theorem mfJacobian_apply_of_zero [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : EuclideanSpace ℝ V) (i j : V) :
    mfJacobian H β δ f p i j =
      β * (∑ h ∈ activeEdges H,
        incidenceEntry i h *
          ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp) *
        (1 - p.ofLp i) -
      if i = j then
        β * (∑ h ∈ activeEdges H,
          incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp) + δ
      else 0 := by
  have hsum_eq :
      (∑ h ∈ activeEdges H, incidenceEntry i h *
        ∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l j p.ofLp) =
      ∑ h ∈ activeEdges H, incidenceEntry i h *
        ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp :=
    Finset.sum_congr rfl fun h _ ↦ by rw [sum_range_psiPartialDeriv_eq_Icc h j hf0 p.ofLp]
  rw [mfJacobian_apply, hsum_eq]

/-- At the disease-free equilibrium `p = 0`, when `f 0 = 0`, the mean field Jacobian equals
`(β * f 1) • coMembershipMatrix H - δ • 1`. -/
theorem mfJacobian_zero_eq [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    mfJacobian H β δ f 0 = (β * f 1) • coMembershipMatrix H - δ • (1 : Matrix V V ℝ) := by
  ext i j
  rw [mfJacobian_apply_of_zero H β δ hf0 0 i j, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, coMembershipMatrix_apply]
  have hzero : (0 : EuclideanSpace ℝ V).ofLp = fun _ ↦ 0 := rfl
  rw [hzero]
  have h1p : (1 - (0 : ℝ)) = 1 := sub_zero 1
  rw [h1p, mul_one]
  have hpart : ∑ h ∈ activeEdges H,
      incidenceEntry i h * ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j (fun _ ↦ 0) =
      f 1 * ∑ h ∈ activeEdges H, incidenceEntry i h * incidenceEntry j h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hcard : 2 ≤ h.card := (mem_activeEdges_iff.mp hh).2
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 h.card := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hinner : ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j (fun _ ↦ 0) =
        f 1 * incidenceEntry j h := by
      rw [← Finset.add_sum_erase (Finset.Icc 1 h.card)
        (fun l ↦ f l * psiPartialDeriv h l j (fun _ ↦ 0)) h1mem]
      have htail : ∑ l ∈ (Finset.Icc 1 h.card).erase 1,
          f l * psiPartialDeriv h l j (fun _ ↦ 0) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl_mem := Finset.mem_erase.mp hl
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl_mem.2).1
        rw [psiPartialDeriv_zero_vec h hl1 j, ite_eq_right_iff.mpr fun h1 ↦ (hl_mem.1 h1).elim,
          mul_zero, mul_zero]
      rw [htail, add_zero, psiPartialDeriv_zero_vec h le_rfl j,
        ite_eq_left_iff.mpr fun h1 ↦ (h1 rfl).elim, mul_one]
    rw [hinner]
    ring
  have hpsi0 : ∑ h ∈ activeEdges H,
      incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (fun _ ↦ 0) = 0 := by
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    have hinner : ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (fun _ ↦ 0) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        by_cases hl : l = 0
        · subst hl; simp [hf0]
        · simp [psi_zero_vec, hl]
    rw [hinner, mul_zero]
  rw [hpart, hpsi0, mul_zero, zero_add]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]; ring

theorem toLpCLM_two_eq_toEuclideanCLM [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    Matrix.toLpCLM 2 A = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
  ext x i
  simp [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct]

private lemma differentiableAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {g : ι → E → ℝ} {p : E}
    (hg : ∀ j ∈ s, DifferentiableAt ℝ (g j) p) :
    DifferentiableAt ℝ (fun q ↦ ∏ j ∈ s, g j q) p := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const (1 : ℝ)
  | insert j s hjs ih =>
    have h1 : DifferentiableAt ℝ (g j) p := hg j (Finset.mem_insert_self j s)
    have h2 : DifferentiableAt ℝ (fun q ↦ ∏ k ∈ s, g k q) p :=
      ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    simp only [Finset.prod_insert hjs]
    exact h1.fun_mul h2

private lemma differentiableAt_psi [Finite V] [DecidableEq V] (h : Finset V) (l : ℕ)
    (p : EuclideanSpace ℝ V) :
    DifferentiableAt ℝ (fun q : EuclideanSpace ℝ V ↦ psi h l q.ofLp) p := by
  have := Fintype.ofFinite V
  have hproj : ∀ j : V, DifferentiableAt ℝ (fun q : EuclideanSpace ℝ V ↦ q.ofLp j) p := fun j ↦ by
    change DifferentiableAt ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j) p
    convert! (EuclideanSpace.proj (𝕜 := ℝ) (ι := V) j).differentiableAt
  simp_rw [psi_def]
  convert! DifferentiableAt.fun_sum fun J _ ↦ DifferentiableAt.fun_mul
    (differentiableAt_finset_prod J fun j _ ↦ by convert! hproj j)
    (differentiableAt_finset_prod (h \ J) fun j _ ↦ by
      convert! (hproj j).const_sub (1 : ℝ))

/-- `mfField H β δ f` is Fréchet differentiable everywhere on `EuclideanSpace ℝ V`. -/
theorem differentiableAt_mfField [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) (p : EuclideanSpace ℝ V) :
    DifferentiableAt ℝ (mfField H β δ f) p := by
  have hsum_vec : mfField H β δ f =
      fun q ↦ ∑ i : V, (mfField H β δ f q i) • EuclideanSpace.single i (1 : ℝ) := by
    funext q; ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum_vec]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.smul_const ?_ _
  have hpsi_sum : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ V ↦
      ∑ h ∈ activeEdges H, incidenceEntry i h *
        ∑ l ∈ Finset.range (h.card + 1), f l * psi h l q.ofLp) p := by
    refine DifferentiableAt.fun_sum fun h _ ↦ DifferentiableAt.const_mul ?_ _
    exact DifferentiableAt.fun_sum fun l _ ↦ (differentiableAt_psi h l p).const_mul (f l)
  have hcoord : (fun q : EuclideanSpace ℝ V ↦ mfField H β δ f q i) =
      fun q ↦ β * (∑ h ∈ activeEdges H, incidenceEntry i h *
        ∑ l ∈ Finset.range (h.card + 1), f l * psi h l q.ofLp) *
        (1 - q.ofLp i) - δ * q.ofLp i := by
    funext q; exact mfField_apply H β δ f q i
  rw [hcoord]
  exact ((hpsi_sum.const_mul β).mul
    ((differentiableAt_const (1 : ℝ)).sub (EuclideanSpace.proj i).differentiableAt)).sub
    ((EuclideanSpace.proj i).differentiableAt.const_mul δ)

private lemma hasDerivAt_mfField_coord [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) (p : EuclideanSpace ℝ V) (i j : V) :
    HasDerivAt
      (fun t : ℝ ↦ mfField H β δ f (p + (t - p.ofLp j) • EuclideanSpace.single j (1 : ℝ)) i)
      (mfJacobian H β δ f p i j) (p.ofLp j) := by
  have hupd : ∀ t : ℝ,
      (p + (t - p.ofLp j) • EuclideanSpace.single j (1 : ℝ)).ofLp =
        Function.update p.ofLp j t := fun t ↦ by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.ofLp_single]
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have hfun : (fun t : ℝ ↦
        mfField H β δ f (p + (t - p.ofLp j) • EuclideanSpace.single j (1 : ℝ)) i) =
      fun t : ℝ ↦
        β * (∑ h ∈ activeEdges H, incidenceEntry i h *
          ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (Function.update p.ofLp j t)) *
          (1 - Function.update p.ofLp j t i) - δ * Function.update p.ofLp j t i := by
    funext t; rw [mfField_apply, hupd t]
  rw [hfun]
  have hS : HasDerivAt
      (fun t : ℝ ↦ β * ∑ h ∈ activeEdges H, incidenceEntry i h *
        ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (Function.update p.ofLp j t))
      (β * ∑ h ∈ activeEdges H, incidenceEntry i h *
        ∑ l ∈ Finset.range (h.card + 1), f l * psiPartialDeriv h l j p.ofLp) (p.ofLp j) := by
    refine (HasDerivAt.fun_sum fun h _ ↦ ?_).const_mul β
    refine (HasDerivAt.fun_sum fun l _ ↦ ?_).const_mul (incidenceEntry i h)
    exact (hasDerivAt_psi_coord h l j p.ofLp).const_mul (f l)
  have hu : HasDerivAt (fun t : ℝ ↦ Function.update p.ofLp j t i)
      (if i = j then (1 : ℝ) else 0) (p.ofLp j) := by
    by_cases hij : i = j
    · subst hij
      have hfu : (fun t : ℝ ↦ Function.update p.ofLp i t i) = id := by
        funext t; exact Function.update_self i t p.ofLp
      rw [hfu, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact hasDerivAt_id (p.ofLp i)
    · have hfu : (fun t : ℝ ↦ Function.update p.ofLp j t i) = fun _ ↦ p.ofLp i := by
        funext t; exact Function.update_of_ne hij t p.ofLp
      rw [hfu, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
      exact hasDerivAt_const (p.ofLp j) (p.ofLp i)
  have h1u : HasDerivAt (fun t : ℝ ↦ 1 - Function.update p.ofLp j t i)
      (-(if i = j then (1 : ℝ) else 0)) (p.ofLp j) :=
    hu.const_sub (1 : ℝ)
  have hprod := hS.mul h1u
  have hsub := hprod.sub (hu.const_mul δ)
  refine hsub.congr_deriv ?_
  rw [Function.update_eq_self, mfJacobian_apply]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

/-- Exact Fréchet derivative of `mfField H β δ f` at any point `p : EuclideanSpace ℝ V`. -/
theorem fderiv_mfField [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℕ → ℝ)
    (p : EuclideanSpace ℝ V) :
    fderiv ℝ (mfField H β δ f) p = Matrix.toEuclideanCLM (𝕜 := ℝ) (mfJacobian H β δ f p) := by
  have hentry : ∀ i j : V,
      ((fderiv ℝ (mfField H β δ f) p) (EuclideanSpace.single j (1 : ℝ))) i =
        mfJacobian H β δ f p i j := fun i j ↦ by
    let γ : ℝ → EuclideanSpace ℝ V :=
      fun t ↦ p + (t - p.ofLp j) • EuclideanSpace.single j (1 : ℝ)
    have hγ0 : γ (p.ofLp j) = p := by simp [γ]
    have hγd : HasDerivAt γ (EuclideanSpace.single j (1 : ℝ)) (p.ofLp j) := by
      have hd := ((hasDerivAt_id (p.ofLp j)).sub_const (p.ofLp j)).smul_const
        (EuclideanSpace.single j (1 : ℝ))
      simpa only [γ, one_smul] using! hd.const_add p
    have hcomp : HasDerivAt (fun t ↦ mfField H β δ f (γ t) i)
        (((fderiv ℝ (mfField H β δ f) p) (EuclideanSpace.single j (1 : ℝ))) i) (p.ofLp j) := by
      have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := V) i).hasFDerivAt.comp p
        (differentiableAt_mfField H β δ f p).hasFDerivAt)
      rw [← hγ0] at hfd
      have hcomp0 := hfd.comp_hasDerivAt (p.ofLp j) hγd
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        EuclideanSpace.coe_proj, hγ0] using! hcomp0
    exact hcomp.unique (hasDerivAt_mfField_coord H β δ f p i j)
  ext v i
  have hv : v = ∑ j : V, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [ContinuousLinearMap.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hentry i]
  rw [Matrix.toEuclideanCLM_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Exact `HasFDerivAt` statement for `mfField H β δ f` at every `p : EuclideanSpace ℝ V`,
expressed via `Matrix.toEuclideanCLM (𝕜 := ℝ) (mfJacobian H β δ f p)`. -/
theorem hasFDerivAt_mfField [Fintype V] [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℕ → ℝ) (p : EuclideanSpace ℝ V) :
    HasFDerivAt (mfField H β δ f) (Matrix.toEuclideanCLM (𝕜 := ℝ) (mfJacobian H β δ f p)) p := by
  rw [← fderiv_mfField H β δ f p]
  exact (differentiableAt_mfField H β δ f p).hasFDerivAt

end Jacobian

section LocalStability

variable {V : Type*}

/-- Under `δ > 0`, `f 0 = 0`, and `β * f 1 * λ_max(W) < δ`, the Jacobian at the disease-free
equilibrium `mfJacobian H β δ f 0` is Hurwitz stable (without restricting the sign of `β * f 1`).
-/
theorem mfJacobian_zero_isHurwitzStable [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ : ℝ} (hδ : 0 < δ) {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hspec : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ) :
    (mfJacobian H β δ f 0).IsHurwitzStable := by
  rw [mfJacobian_zero_eq H β δ hf0, Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let M : Matrix V V ℝ := (β * f 1) • coMembershipMatrix H - δ • (1 : Matrix V V ℝ)
  let u : V → ℝ := fun i ↦ (v i).re
  let w : V → ℝ := fun i ↦ (v i).im
  have hMu : M *ᵥ u = z.re • u - z.im • w := by
    ext i
    simpa [M, u, w, Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hmv i)
  have hMw : M *ᵥ w = z.im • u + z.re • w := by
    ext i
    simpa [M, u, w, Matrix.mulVec, dotProduct, add_comm] using congrArg Complex.im (congrFun hmv i)
  have huw_pos : 0 < u ⬝ᵥ u + w ⬝ᵥ w := by
    have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    by_contra hle
    push Not at hle
    have h0 : u ⬝ᵥ u + w ⬝ᵥ w = 0 := le_antisymm hle (add_nonneg hu_nn hw_nn)
    have hu0 : u ⬝ᵥ u = 0 := le_antisymm (by linarith) hu_nn
    have hw0 : w ⬝ᵥ w = 0 := le_antisymm (by linarith) hw_nn
    have hu_i : ∀ i, u i = 0 := fun i ↦ mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (u j)).mp hu0 i
        (Finset.mem_univ i)
    have hw_i : ∀ i, w i = 0 := fun i ↦ mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (w j)).mp hw0 i
        (Finset.mem_univ i)
    exact hv (funext fun i ↦ Complex.ext (hu_i i) (hw_i i))
  let γ : ℝ := max (β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) (-δ)
  have hγ_neg : γ < 0 := max_lt (by linarith) (by linarith)
  have hquad : ∀ x : V → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ γ * (x ⬝ᵥ x) := fun x ↦ by
    have hsplit : x ⬝ᵥ (M *ᵥ x) =
        (β * f 1) * (x ⬝ᵥ (coMembershipMatrix H *ᵥ x)) - δ * (x ⬝ᵥ x) := by
      simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    rw [hsplit]
    rcases le_or_gt 0 (β * f 1) with hbf | hbf
    · have hray := (coMembershipMatrix_isHermitian H).dotProduct_le_maxEigenvalue_mul x
      have hmul := mul_le_mul_of_nonneg_left hray hbf
      have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      have hle_g : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ ≤ γ :=
        le_max_left _ _
      calc (β * f 1) * (x ⬝ᵥ (coMembershipMatrix H *ᵥ x)) - δ * (x ⬝ᵥ x)
          ≤ (β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * (x ⬝ᵥ x) := by
            linarith
        _ ≤ γ * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hle_g hx_nn
    · have hpsd : 0 ≤ x ⬝ᵥ (coMembershipMatrix H *ᵥ x) := by
        simpa only [star_trivial] using (coMembershipMatrix_posSemidef H).dotProduct_mulVec_nonneg x
      have hnp : (β * f 1) * (x ⬝ᵥ (coMembershipMatrix H *ᵥ x)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hbf.le hpsd
      have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      have hle_g : -δ ≤ γ := le_max_right _ _
      calc (β * f 1) * (x ⬝ᵥ (coMembershipMatrix H *ᵥ x)) - δ * (x ⬝ᵥ x)
          ≤ -δ * (x ⬝ᵥ x) := by linarith
        _ ≤ γ * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hle_g hx_nn
  have hsum_eq : u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) = z.re * (u ⬝ᵥ u + w ⬝ᵥ w) := by
    rw [hMu, hMw, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm w u]
    ring
  have hsum_le : z.re * (u ⬝ᵥ u + w ⬝ᵥ w) ≤ γ * (u ⬝ᵥ u + w ⬝ᵥ w) := by
    rw [← hsum_eq]
    linarith [hquad u, hquad w]
  exact (le_of_mul_le_mul_right hsum_le huw_pos).trans_lt hγ_neg

/-- **Theorem 5.1 (Local asymptotic stability of the disease-free equilibrium)**: if `δ > 0`,
`f 0 = 0`, and `β * f 1 * λ_max(W) < δ`, then `0` is locally exponentially (hence Lyapunov and
asymptotically) stable for `dp/dt = mfField H β δ f p`. -/
theorem thm_local_stability [Fintype V] [Nonempty V] [DecidableEq V]
    (H : Hypergraph V) {β δ : ℝ} (hδ : 0 < δ) {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hspec : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ_rad ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ p : ℝ → EuclideanSpace ℝ V, ContinuousOn p (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (mfField H β δ f (p t)) (Set.Ici 0) t) →
        ‖p 0‖ < δ_rad →
        (∀ t ≥ (0 : ℝ), ‖p t‖ < r ∧ ‖p t‖ ≤ K * Real.exp (-α * t) * ‖p 0‖) ∧
          Tendsto p atTop (𝓝 0) := by
  have hHurwitz : (Matrix.toEuclideanCLM (𝕜 := ℝ) (mfJacobian H β δ f 0)).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff (mfJacobian H β δ f 0)).mpr
      (mfJacobian_zero_isHurwitzStable H hδ hf0 hspec)
  obtain ⟨δ_rad, hδ_rad, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr (mfField_zero H β δ hf0)
      (hasFDerivAt_mfField H β δ f 0) hHurwitz
  refine ⟨δ_rad, hδ_rad, K, hK, α, hα, fun p hp_cont hp_deriv hp0 ↦ ?_⟩
  have hdec' : ∀ t ≥ (0 : ℝ), ‖p t‖ < r ∧ ‖p t‖ ≤ K * Real.exp (-α * t) * ‖p 0‖ := fun t ht ↦ by
    simpa only [sub_zero] using hdec p hp_cont hp_deriv (by simpa only [sub_zero] using hp0) t ht
  refine ⟨hdec', ?_⟩
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id)
  have htend_rhs : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖p 0‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hexp0).mul_const ‖p 0‖
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hdec' t ht).2))

end LocalStability

section GlobalStabilityAndContraction

variable {V : Type*}

private lemma sum_incidenceEntry_mul_eq_sum_mem [Fintype V] [DecidableEq V]
    (h : Finset V) (x : V → ℝ) :
    ∑ j : V, incidenceEntry j h * x j = ∑ j ∈ h, x j := by
  have hsub : h = Finset.univ.filter (fun j ↦ j ∈ h) := by ext j; simp
  conv_rhs => rw [hsub]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ h <;> simp [hj]

private lemma euclideanSpace_norm_sq_eq_dotProduct [Fintype V] (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq]

/-- Shared global well-posedness and quadratic Lyapunov exponential decay on `ODE.boxCube V 0 1`
under any linear Bernoulli expectation bound
`∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp ≤ c * ∑ j ∈ h, p.ofLp j`. -/
theorem mfField_global_exp_decay_of_linear_psi_bound [Fintype V] [Nonempty V] [DecidableEq V]
    (H : Hypergraph V) {β δ c : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hc : 0 ≤ c)
    {f : ℕ → ℝ} (hf_nn : ∀ m, 0 ≤ f m)
    (hf_bd : ∀ h ∈ activeEdges H, ∀ p ∈ ODE.boxCube V 0 1,
      ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp ≤ c * ∑ j ∈ h, p.ofLp j)
    (hspec : β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ) :
    (∀ p₀ ∈ ODE.boxCube V 0 1,
      ∃ p : ℝ → EuclideanSpace ℝ V,
        ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
        (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) ∧
        (∀ t ≥ 0, HasDerivWithinAt p (mfField H β δ f (p t)) (Set.Ici 0) t) ∧
        (∀ q : ℝ → EuclideanSpace ℝ V, ContinuousOn q (Set.Ici 0) → q 0 = p₀ →
          (∀ t ≥ 0, q t ∈ ODE.boxCube V 0 1) →
          (∀ t ≥ 0, HasDerivWithinAt q (mfField H β δ f (q t)) (Set.Ici 0) t) →
          Set.EqOn q p (Set.Ici 0))) ∧
    (∀ p : ℝ → EuclideanSpace ℝ V,
      ContinuousOn p (Set.Ici 0) →
      (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) →
      (∀ t ≥ 0, HasDerivWithinAt p (mfField H β δ f (p t)) (Set.Ici 0) t) →
      (∀ t ≥ 0, ‖p t‖ ≤ ‖p 0‖ *
        Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) ∧
        Tendsto p atTop (𝓝 0)) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_mfField H β δ f
  refine ⟨fun p₀ hp₀ ↦ ODE.existsUnique_boxCube_globalForward zero_le_one hL
    (fun y hy i hi ↦ (mfField_inward_boxCube H hβ hδ.le hf_nn y hy).1 i hi)
    (fun y hy i hi ↦ (mfField_inward_boxCube H hβ hδ.le hf_nn y hy).2 i hi) hp₀, ?_⟩
  intro p hp_cont hp_box hp_deriv
  let lam : ℝ := 2 * (δ - β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue)
  have hinner_le : ∀ s ≥ (0 : ℝ),
      2 * ⟪p s, mfField H β δ f (p s)⟫_ℝ ≤ -lam * (‖p s‖ ^ 2) := fun s hs ↦ by
    have hps := hp_box s hs
    have hcoord_le : ∀ i : V,
        mfField H β δ f (p s) i ≤
          β * c * (coMembershipMatrix H *ᵥ (p s).ofLp) i - δ * (p s).ofLp i := fun i ↦ by
      rw [mfField_apply]
      have hsum_nn : 0 ≤ ∑ h ∈ activeEdges H, incidenceEntry i h *
          ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (p s).ofLp :=
        Finset.sum_nonneg fun h _ ↦ mul_nonneg (incidenceEntry_nonneg i h)
          (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hf_nn l) (psi_nonneg l fun j _ ↦ hps j))
      have hmul_one :
          β * (∑ h ∈ activeEdges H, incidenceEntry i h *
            ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (p s).ofLp) * (1 - (p s).ofLp i) ≤
          β * ∑ h ∈ activeEdges H, incidenceEntry i h *
            ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (p s).ofLp :=
        mul_le_of_le_one_right (mul_nonneg hβ hsum_nn) (sub_le_self _ (hps i).1)
      have hsum_bd :
          β * (∑ h ∈ activeEdges H, incidenceEntry i h *
            ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (p s).ofLp) ≤
          β * c * (coMembershipMatrix H *ᵥ (p s).ofLp) i := by
        calc β * (∑ h ∈ activeEdges H, incidenceEntry i h *
              ∑ l ∈ Finset.range (h.card + 1), f l * psi h l (p s).ofLp)
            ≤ β * ∑ h ∈ activeEdges H, incidenceEntry i h * (c * ∑ j ∈ h, (p s).ofLp j) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh ↦ ?_) hβ
              exact mul_le_mul_of_nonneg_left (hf_bd h hh (p s) hps) (incidenceEntry_nonneg i h)
          _ = β * c * ∑ h ∈ activeEdges H,
                ∑ j : V, (incidenceEntry i h * incidenceEntry j h) * (p s).ofLp j := by
              have hinner (h : Finset V) :
                  incidenceEntry i h * (c * ∑ j ∈ h, (p s).ofLp j) =
                    c * ∑ j : V, (incidenceEntry i h * incidenceEntry j h) * (p s).ofLp j := by
                rw [← sum_incidenceEntry_mul_eq_sum_mem h (p s).ofLp, Finset.mul_sum,
                  Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              calc β * ∑ h ∈ activeEdges H, incidenceEntry i h * (c * ∑ j ∈ h, (p s).ofLp j)
                  = β * ∑ h ∈ activeEdges H,
                      c * ∑ j : V, (incidenceEntry i h * incidenceEntry j h) * (p s).ofLp j := by
                    congr 1; exact Finset.sum_congr rfl fun h _ ↦ hinner h
                _ = β * c * ∑ h ∈ activeEdges H,
                      ∑ j : V, (incidenceEntry i h * incidenceEntry j h) * (p s).ofLp j := by
                    rw [← Finset.mul_sum, mul_assoc]
          _ = β * c * (coMembershipMatrix H *ᵥ (p s).ofLp) i := by
              congr 1
              rw [Finset.sum_comm, Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [coMembershipMatrix_apply, Finset.sum_mul]
      linarith
    have hquad : ⟪p s, mfField H β δ f (p s)⟫_ℝ ≤
        (β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * ‖p s‖ ^ 2 := by
      have h1 :
          ⟪p s, mfField H β δ f (p s)⟫_ℝ = ∑ i : V, (p s).ofLp i * mfField H β δ f (p s) i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      have h2 : ∑ i : V, (p s).ofLp i * mfField H β δ f (p s) i ≤
          ∑ i : V, (p s).ofLp i *
            (β * c * (coMembershipMatrix H *ᵥ (p s).ofLp) i - δ * (p s).ofLp i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord_le i) (hps i).1
      have h3 :
          ∑ i : V, (p s).ofLp i *
            (β * c * (coMembershipMatrix H *ᵥ (p s).ofLp) i - δ * (p s).ofLp i) =
          β * c * ((p s).ofLp ⬝ᵥ (coMembershipMatrix H *ᵥ (p s).ofLp)) -
            δ * ((p s).ofLp ⬝ᵥ (p s).ofLp) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hray := (coMembershipMatrix_isHermitian H).dotProduct_le_maxEigenvalue_mul (p s).ofLp
      have hbc_nn : 0 ≤ β * c := mul_nonneg hβ hc
      rw [h1, euclideanSpace_norm_sq_eq_dotProduct]
      calc ∑ i : V, (p s).ofLp i * mfField H β δ f (p s) i
          ≤ β * c * ((p s).ofLp ⬝ᵥ (coMembershipMatrix H *ᵥ (p s).ofLp)) -
              δ * ((p s).ofLp ⬝ᵥ (p s).ofLp) := h2.trans_eq h3
        _ ≤ β * c *
              ((coMembershipMatrix_isHermitian H).maxEigenvalue * ((p s).ofLp ⬝ᵥ (p s).ofLp)) -
              δ * ((p s).ofLp ⬝ᵥ (p s).ofLp) := by
            gcongr
        _ = (β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) *
              ((p s).ofLp ⬝ᵥ (p s).ofLp) := by ring
    dsimp only [lam]
    linarith
  have hsq_exp : ∀ t ≥ (0 : ℝ),
      ‖p t‖ ^ 2 ≤ ‖p 0‖ ^ 2 * Real.exp (-lam * t) := fun t ht ↦ by
    have hder := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ ‖p s‖ ^ 2) (V' := fun s ↦ 2 * ⟪p s, mfField H β δ f (p s)⟫_ℝ)
      (a := 0) (lam := lam) (hp_cont.norm.pow 2)
      (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq ((hp_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs)))
      hinner_le ht
    simpa only [sub_zero] using hder
  have hbd : ∀ t ≥ (0 : ℝ), ‖p t‖ ≤ ‖p 0‖ *
      Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t) := by
    intro t ht
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq := hsq_exp t ht
    have hexp_eq : Real.exp (-lam * t) =
        (Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [lam]
      push_cast
      ring
    rw [hexp_eq] at hsq
    calc ‖p t‖ ^ 2 ≤ ‖p 0‖ ^ 2 *
          Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t) ^ 2 := hsq
      _ = (‖p 0‖ *
          Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) ^ 2 := by
          ring
  refine ⟨hbd, ?_⟩
  have hrate : β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ < 0 := by linarith
  have hexp0 : Tendsto (fun t : ℝ ↦
      Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop hrate tendsto_id)
  have htend_rhs : Tendsto (fun t : ℝ ↦ ‖p 0‖ *
      Real.exp ((β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop (0 : ℝ)).mono hbd))

/-- **Theorem 5.2 (`\label{thm: global stability concave}`, Part A: Global asymptotic stability on
`[0, 1]^V` for concave `f`)**: for any concave `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`,
`∀ m : ℕ, 0 ≤ f m`, `0 ≤ β`, `0 < δ`, and `β * f 1 * λ_max(W) < δ`,
`dp/dt = mfField H β δ (fun m ↦ f m) p` has unique global forward solutions in `ODE.boxCube V 0 1`,
and every solution in `ODE.boxCube V 0 1` decays exponentially to `0`. -/
theorem thm_global_stability_concave_boxCube [Fintype V] [Nonempty V] [DecidableEq V]
    (H : Hypergraph V) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0) (hf_nn : ∀ m : ℕ, 0 ≤ f m)
    (hspec : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ) :
    (∀ p₀ ∈ ODE.boxCube V 0 1,
      ∃ p : ℝ → EuclideanSpace ℝ V,
        ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
        (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) ∧
        (∀ t ≥ 0, HasDerivWithinAt p (mfField H β δ (fun m ↦ f m) (p t)) (Set.Ici 0) t) ∧
        (∀ q : ℝ → EuclideanSpace ℝ V, ContinuousOn q (Set.Ici 0) → q 0 = p₀ →
          (∀ t ≥ 0, q t ∈ ODE.boxCube V 0 1) →
          (∀ t ≥ 0, HasDerivWithinAt q (mfField H β δ (fun m ↦ f m) (q t)) (Set.Ici 0) t) →
          Set.EqOn q p (Set.Ici 0))) ∧
    (∀ p : ℝ → EuclideanSpace ℝ V,
      ContinuousOn p (Set.Ici 0) →
      (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) →
      (∀ t ≥ 0, HasDerivWithinAt p (mfField H β δ (fun m ↦ f m) (p t)) (Set.Ici 0) t) →
      (∀ t ≥ 0, ‖p t‖ ≤ ‖p 0‖ *
        Real.exp ((β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) ∧
        Tendsto p atTop (𝓝 0)) := by
  have hf1_nn : 0 ≤ f 1 := by simpa using hf_nn 1
  exact mfField_global_exp_decay_of_linear_psi_bound H hβ hδ hf1_nn hf_nn
    (fun h _ p hp ↦ sum_f_mul_psi_le_one_mul_sum hf_conc hf0 fun j _ ↦ hp j) hspec

/-- Any concave function `f : ℝ → ℝ` on `[0, ∞)` that is nonnegative on `ℕ` is automatically
nondecreasing on `ℕ`. -/
theorem concaveOn_mono_nat_of_nonneg {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_nn : ∀ m : ℕ, 0 ≤ f m) (m : ℕ) : f (m : ℝ) ≤ f ((m + 1 : ℕ) : ℝ) := by
  let d : ℝ := f ((m + 1 : ℕ) : ℝ) - f (m : ℝ)
  have hstep : ∀ n : ℕ, f ((m + n + 1 : ℕ) : ℝ) - f ((m + n : ℕ) : ℝ) ≤ d := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have ha := concaveOn_diff_antitone hf (m + n)
      have heq1 : ((m + (n + 1) + 1 : ℕ) : ℝ) = (((m + n) + 2 : ℕ) : ℝ) := by push_cast; ring
      have heq2 : ((m + (n + 1) : ℕ) : ℝ) = (((m + n) + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq1, heq2]
      exact ha.trans ih
  have haccum : ∀ N : ℕ, f ((m + N : ℕ) : ℝ) ≤ f (m : ℝ) + (N : ℝ) * d := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hs := hstep N
      have heq1 : ((m + (N + 1) : ℕ) : ℝ) = ((m + N + 1 : ℕ) : ℝ) := by push_cast; ring
      have heq2 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [heq1, heq2]
      linarith
  by_contra hlt
  push Not at hlt
  have hd_neg : 0 < -d := by dsimp only [d]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (f (m : ℝ) / (-d))
  have hmul : f (m : ℝ) < (N : ℝ) * (-d) := (div_lt_iff₀ hd_neg).mp hN
  have hneg : f ((m + N : ℕ) : ℝ) < 0 := by linarith [haccum N]
  exact (hf_nn (m + N)).not_gt hneg

/-- Logarithmic norm bound on the Jacobian of `mfField`: for `0 ≤ β`, `f 0 = 0`, `∀ m, 0 ≤ f m`,
`∀ m, f m ≤ f (m + 1)`, and `∀ h ∈ activeEdges H, ∀ j, ∑ l, f l * ∂Ψ(h,l)/∂p_j ≤ c * I_{j,h}`
on `ODE.boxCube V 0 1`, `Matrix.lpLogNorm 2 (mfJacobian H β δ f p) ≤ β * c * λ_max(W) - δ`. -/
theorem mfJacobian_lpLogNorm_le [Fintype V] [Nonempty V] [DecidableEq V]
    (H : Hypergraph V) {β δ c : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c) {f : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ m, 0 ≤ f m) (hf_mono : ∀ m, f m ≤ f (m + 1))
    (hpart : ∀ h ∈ activeEdges H, ∀ j : V, ∀ p ∈ ODE.boxCube V 0 1,
      ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp ≤
        incidenceEntry j h * c)
    {p : EuclideanSpace ℝ V} (hp : p ∈ ODE.boxCube V 0 1) :
    Matrix.lpLogNorm 2 (mfJacobian H β δ f p) ≤
      β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ := by
  let B : Matrix V V ℝ := Matrix.of fun i j ↦
    β * (∑ h ∈ activeEdges H,
      incidenceEntry i h * ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp) *
      (1 - p.ofLp i)
  let d : V → ℝ := fun i ↦
    β * (∑ h ∈ activeEdges H,
      incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp) + δ
  let J := mfJacobian H β δ f p
  have hJ_eq : J = B - Matrix.diagonal d := by
    ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_apply]
    simpa only [J, B, d, Matrix.of_apply] using mfJacobian_apply_of_zero H β δ hf0 p i j
  have hd_ge : ∀ i : V, δ ≤ d i := fun i ↦ by
    have hnn : 0 ≤ β * ∑ h ∈ activeEdges H,
        incidenceEntry i h * ∑ l ∈ Finset.range (h.card + 1), f l * psi h l p.ofLp :=
      mul_nonneg hβ (Finset.sum_nonneg fun h _ ↦ mul_nonneg (incidenceEntry_nonneg i h)
        (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hf_nn l) (psi_nonneg l fun k _ ↦ hp k)))
    dsimp only [d]; linarith
  have hB_nn : ∀ i j : V, 0 ≤ B i j := fun i j ↦ by
    dsimp only [B, Matrix.of_apply]
    refine mul_nonneg (mul_nonneg hβ (Finset.sum_nonneg fun h _ ↦
      mul_nonneg (incidenceEntry_nonneg i h)
        (sum_f_mul_psiPartialDeriv_nonneg j hf0 hf_mono fun k _ ↦ hp k)))
      (sub_nonneg.mpr (hp i).2)
  have hB_le : ∀ i j : V, B i j ≤ β * c * coMembershipMatrix H i j := fun i j ↦ by
    dsimp only [B, Matrix.of_apply]
    have hsum_nn : 0 ≤ ∑ h ∈ activeEdges H,
        incidenceEntry i h * ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp :=
      Finset.sum_nonneg fun h _ ↦ mul_nonneg (incidenceEntry_nonneg i h)
        (sum_f_mul_psiPartialDeriv_nonneg j hf0 hf_mono fun k _ ↦ hp k)
    have h1 : β * (∑ h ∈ activeEdges H, incidenceEntry i h *
        ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp) * (1 - p.ofLp i) ≤
        β * ∑ h ∈ activeEdges H, incidenceEntry i h *
          ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp :=
      mul_le_of_le_one_right (mul_nonneg hβ hsum_nn) (sub_le_self _ (hp i).1)
    have h2 : ∑ h ∈ activeEdges H, incidenceEntry i h *
        ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp ≤
        c * coMembershipMatrix H i j := by
      calc ∑ h ∈ activeEdges H, incidenceEntry i h *
            ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp
          ≤ ∑ h ∈ activeEdges H, incidenceEntry i h * (incidenceEntry j h * c) :=
            Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left
              (hpart h hh j p hp) (incidenceEntry_nonneg i h)
        _ = c * coMembershipMatrix H i j := by
            rw [coMembershipMatrix_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun h _ ↦ by ring
    calc B i j ≤ β * ∑ h ∈ activeEdges H, incidenceEntry i h *
            ∑ l ∈ Finset.Icc 1 h.card, f l * psiPartialDeriv h l j p.ofLp := h1
      _ ≤ β * (c * coMembershipMatrix H i j) := mul_le_mul_of_nonneg_left h2 hβ
      _ = β * c * coMembershipMatrix H i j := by ring
  let W2 : Matrix V V ℝ := (2 * (β * c)) • coMembershipMatrix H
  have hBBt_symm : (B + Bᵀ).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_add_transpose B)
  have hW2_symm : W2.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, (coMembershipMatrix_isSymm H).eq]
  have hW2_herm : W2.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hW2_symm
  have h_abs : ∀ i j : V, |(B + Bᵀ) i j| ≤ W2 i j := fun i j ↦ by
    have hnn : 0 ≤ B i j + B j i := add_nonneg (hB_nn i j) (hB_nn j i)
    rw [Matrix.add_apply, Matrix.transpose_apply, abs_of_nonneg hnn]
    have hij := hB_le i j
    have hji := hB_le j i
    rw [(coMembershipMatrix_isSymm H).apply i j] at hji
    calc B i j + B j i ≤ β * c * coMembershipMatrix H i j + β * c * coMembershipMatrix H i j :=
          add_le_add hij hji
      _ = W2 i j := by simp [W2, Matrix.smul_apply, smul_eq_mul]; ring
  have hBBt_le_W2 := Matrix.IsSymm.maxEigenvalue_le_of_abs_le hBBt_symm hW2_symm h_abs
  have hW2_eig : hW2_herm.maxEigenvalue ≤
      2 * (β * c) * (coMembershipMatrix_isHermitian H).maxEigenvalue := by
    obtain ⟨u, hu⟩ := hW2_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : V → ℝ := (hW2_herm.eigenvectorBasis u).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hn := hW2_herm.eigenvectorBasis.norm_eq_one u
      have hsq : ‖hW2_herm.eigenvectorBasis u‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [v, dotProduct, ← sq] using hsq
    have hv_eig : W2 *ᵥ v = hW2_herm.eigenvalues u • v := by
      have hm := hW2_herm.mulVec_eigenvectorBasis u
      simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hm
    have hmaxW2 : hW2_herm.maxEigenvalue = v ⬝ᵥ (W2 *ᵥ v) := by
      rw [← hu, hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hray := (coMembershipMatrix_isHermitian H).dotProduct_le_maxEigenvalue_mul v
    rw [hv_norm, mul_one] at hray
    rw [hmaxW2]
    have hmul_eq : v ⬝ᵥ (W2 *ᵥ v) = (2 * (β * c)) * (v ⬝ᵥ (coMembershipMatrix H *ᵥ v)) := by
      simp [W2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_left hray (mul_nonneg zero_le_two (mul_nonneg hβ hc))
  let hJJt := Matrix.isHermitian_add_transpose J
  have hJJt_eq : J + Jᵀ = (B + Bᵀ) - Matrix.diagonal (fun i ↦ 2 * d i) := by
    ext i j
    rw [hJ_eq]
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]
  have hJJt_eig : hJJt.maxEigenvalue ≤
      2 * (β * c * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) := by
    obtain ⟨u, hu⟩ := hJJt.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : V → ℝ := (hJJt.eigenvectorBasis u).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hn := hJJt.eigenvectorBasis.norm_eq_one u
      have hsq : ‖hJJt.eigenvectorBasis u‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [v, dotProduct, ← sq] using hsq
    have hv_eig : (J + Jᵀ) *ᵥ v = hJJt.eigenvalues u • v := by
      have hm := hJJt.mulVec_eigenvectorBasis u
      simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hm
    have hmaxJJt : hJJt.maxEigenvalue = v ⬝ᵥ ((J + Jᵀ) *ᵥ v) := by
      rw [← hu, hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hrayB := (Matrix.isHermitian_iff_isSymm.mpr hBBt_symm).dotProduct_le_maxEigenvalue_mul v
    rw [hv_norm, mul_one] at hrayB
    have hdiag_ge : 2 * δ ≤ v ⬝ᵥ (Matrix.diagonal (fun i ↦ 2 * d i) *ᵥ v) := by
      have hsum_eq : 2 * δ = ∑ i : V, v i * (2 * δ * v i) := by
        calc 2 * δ = (2 * δ) * (v ⬝ᵥ v) := by rw [hv_norm, mul_one]
          _ = ∑ i : V, v i * (2 * δ * v i) := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq, dotProduct]
      simp only [Matrix.mulVec_diagonal]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
      nlinarith [hd_ge i]
    have hsplit : v ⬝ᵥ ((J + Jᵀ) *ᵥ v) =
        v ⬝ᵥ ((B + Bᵀ) *ᵥ v) - v ⬝ᵥ (Matrix.diagonal (fun i ↦ 2 * d i) *ᵥ v) := by
      rw [hJJt_eq, Matrix.sub_mulVec, dotProduct_sub]
    rw [hmaxJJt, hsplit]
    linarith [hrayB, hBBt_le_W2, hW2_eig, hdiag_ge]
  rw [Matrix.lpLogNorm_two_eq_half_maxEigenvalue J]
  linarith

/-- **Theorem 5.2 (`\label{thm: global stability concave}`, Part B: Hartman logarithmic-norm
contraction on `ODE.boxCube V 0 1`)**: for any concave `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`,
`∀ m : ℕ, 0 ≤ f m`, `0 ≤ β`, and `β * f 1 * λ_max(W) < δ` (which automatically yields `0 < δ`),
`mfField H β δ (fun m ↦ f m)` is strongly infinitesimally contracting on `ODE.boxCube V 0 1` with
rate `δ - β * f 1 * λ_max(W)`, yielding incremental exponential contraction between arbitrary
trajectories in `ODE.boxCube V 0 1` and uniqueness of the disease-free equilibrium `0` inside
`ODE.boxCube V 0 1`. -/
theorem thm_global_stability_concave_contraction [Fintype V] [Nonempty V] [DecidableEq V]
    (H : Hypergraph V) {β δ : ℝ} (hβ : 0 ≤ β) {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0) (hf_nn : ∀ m : ℕ, 0 ≤ f m)
    (hspec : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ) :
    let c := δ - β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue
    ODE.IsStronglyContractingAutonomousOn (ODE.boxCube V 0 1) c
        (mfField H β δ (fun m ↦ f m)) ∧
      (∀ p q : ℝ → EuclideanSpace ℝ V,
        ContinuousOn p (Set.Ici 0) → ContinuousOn q (Set.Ici 0) →
        (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) → (∀ t ≥ 0, q t ∈ ODE.boxCube V 0 1) →
        (∀ t ≥ 0, HasDerivWithinAt p (mfField H β δ (fun m ↦ f m) (p t)) (Set.Ici 0) t) →
        (∀ t ≥ 0, HasDerivWithinAt q (mfField H β δ (fun m ↦ f m) (q t)) (Set.Ici 0) t) →
        ∀ t ≥ 0, ‖p t - q t‖ ≤
          Real.exp ((β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t) *
            ‖p 0 - q 0‖) ∧
      (∀ p ∈ ODE.boxCube V 0 1, mfField H β δ (fun m ↦ f m) p = 0 → p = 0) := by
  intro c
  have hc_pos : 0 < c := sub_pos.mpr hspec
  have hf1_nn : 0 ≤ f 1 := by simpa using hf_nn 1
  have hf0' : (fun m : ℕ ↦ f m) 0 = 0 := by simpa using hf0
  have hf_mono : ∀ m : ℕ, f (m : ℝ) ≤ f ((m + 1 : ℕ) : ℝ) :=
    concaveOn_mono_nat_of_nonneg hf_conc hf_nn
  have hlog : ∀ z ∈ ODE.boxCube V 0 1,
      (fderiv ℝ (mfField H β δ (fun m ↦ f m)) z).logNorm ≤ -c := fun z hz ↦ by
    rw [fderiv_mfField, ← toLpCLM_two_eq_toEuclideanCLM, ← Matrix.lpLogNorm_def]
    have hbd := mfJacobian_lpLogNorm_le H (δ := δ) hβ hf1_nn hf0' hf_nn hf_mono
      (fun h _ j p hp ↦ sum_f_mul_psiPartialDeriv_le j hf_conc hf0 fun k _ ↦ hp k) hz
    simpa only [c, neg_sub] using hbd
  have hStrong : ODE.IsStronglyContractingAutonomousOn (ODE.boxCube V 0 1) c
      (mfField H β δ (fun m ↦ f m)) :=
    ODE.isStronglyContractingAutonomousOn_iff.mpr ⟨hc_pos, hlog⟩
  refine ⟨hStrong, fun p q hp_cont hq_cont hp_box hq_box hp_deriv hq_deriv t ht ↦ ?_, ?_⟩
  · have hcon := ODE.norm_sub_le_exp_mul_of_isStronglyContractingOn
      (ODE.convex_boxCube V 0 1) hStrong.isStronglyContractingOn le_rfl
      (fun _ _ z _ ↦ differentiableAt_mfField H β δ (fun m ↦ f m) z)
      hp_cont hq_cont hp_box hq_box
      (fun s hs ↦ (hp_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs))
      (fun s hs ↦ (hq_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs)) ht
    simpa only [c, sub_zero, neg_sub] using hcon
  · intro p hp hpeq
    have htan := ODE.normTangentPos_sub_le_of_fderiv_logNorm_le (ODE.convex_boxCube V 0 1)
      (fun z _ ↦ differentiableAt_mfField H β δ (fun m ↦ f m) z) hlog hp
      (y := (0 : EuclideanSpace ℝ V))
      (fun i ↦ by rw [PiLp.zero_apply]; exact ⟨le_rfl, zero_le_one⟩)
    rw [hpeq, mfField_zero H β δ hf0', sub_zero, sub_zero,
      NormedSpace.normTangentPos_zero_right] at htan
    exact norm_le_zero_iff.mp (by nlinarith)

/-- **Theorem 5.3 (`\label{thm: global stability collective}`, global asymptotic stability on
`[0, 1]^V` for collective contagion)**: for `f := collectiveRate c₁ c₂` with `1 ≤ c₁`, `0 ≤ c₂`,
`0 ≤ β`, `0 < δ`, and `β * (c₂ / c₁) * λ_max(W) < δ`,
`dp/dt = mfField H β δ (collectiveRate c₁ c₂) p` admits unique global forward solutions in
`ODE.boxCube V 0 1`, and every solution in `ODE.boxCube V 0 1` decays exponentially to `0`. -/
theorem thm_global_stability_collective_boxCube [Fintype V] [Nonempty V] [DecidableEq V]
    (H : Hypergraph V) {c₁ : ℕ} (hc₁ : 1 ≤ c₁) {c₂ β δ : ℝ} (hc₂ : 0 ≤ c₂)
    (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hspec : β * (c₂ / (c₁ : ℝ)) * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ) :
    (∀ p₀ ∈ ODE.boxCube V 0 1,
      ∃ p : ℝ → EuclideanSpace ℝ V,
        ContinuousOn p (Set.Ici 0) ∧ p 0 = p₀ ∧
        (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) ∧
        (∀ t ≥ 0, HasDerivWithinAt p (mfField H β δ (collectiveRate c₁ c₂) (p t)) (Set.Ici 0) t) ∧
        (∀ q : ℝ → EuclideanSpace ℝ V, ContinuousOn q (Set.Ici 0) → q 0 = p₀ →
          (∀ t ≥ 0, q t ∈ ODE.boxCube V 0 1) →
          (∀ t ≥ 0, HasDerivWithinAt q (mfField H β δ (collectiveRate c₁ c₂) (q t)) (Set.Ici 0) t) →
          Set.EqOn q p (Set.Ici 0))) ∧
    (∀ p : ℝ → EuclideanSpace ℝ V,
      ContinuousOn p (Set.Ici 0) →
      (∀ t ≥ 0, p t ∈ ODE.boxCube V 0 1) →
      (∀ t ≥ 0, HasDerivWithinAt p (mfField H β δ (collectiveRate c₁ c₂) (p t)) (Set.Ici 0) t) →
      (∀ t ≥ 0, ‖p t‖ ≤ ‖p 0‖ *
        Real.exp ((β * (c₂ / (c₁ : ℝ)) *
          (coMembershipMatrix_isHermitian H).maxEigenvalue - δ) * t)) ∧
        Tendsto p atTop (𝓝 0)) := by
  have hf_nn : ∀ m : ℕ, 0 ≤ collectiveRate c₁ c₂ m := fun m ↦ by
    rw [collectiveRate_def]
    split_ifs <;> linarith
  have hf_bd : ∀ h ∈ activeEdges H, ∀ p ∈ ODE.boxCube V 0 1,
      ∑ l ∈ Finset.range (h.card + 1), collectiveRate c₁ c₂ l * psi h l p.ofLp ≤
        (c₂ / (c₁ : ℝ)) * ∑ j ∈ h, p.ofLp j := fun h _ p hp ↦ by
    have hfilt :
        ∑ l ∈ Finset.range (h.card + 1), collectiveRate c₁ c₂ l * psi h l p.ofLp =
          c₂ * ∑ l ∈ (Finset.range (h.card + 1)).filter (c₁ ≤ ·), psi h l p.ofLp := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [collectiveRate_def]
      split_ifs <;> simp
    rw [hfilt]
    have hmarkov := sum_psi_filter_ge_le hc₁ (h := h) fun j _ ↦ hp j
    calc c₂ * ∑ l ∈ (Finset.range (h.card + 1)).filter (c₁ ≤ ·), psi h l p.ofLp
        ≤ c₂ * ((1 / (c₁ : ℝ)) * ∑ j ∈ h, p.ofLp j) := mul_le_mul_of_nonneg_left hmarkov hc₂
      _ = (c₂ / (c₁ : ℝ)) * ∑ j ∈ h, p.ofLp j := by ring
  exact mfField_global_exp_decay_of_linear_psi_bound H hβ hδ (div_nonneg hc₂ (Nat.cast_nonneg c₁))
    hf_nn hf_bd hspec

end GlobalStabilityAndContraction

section ThresholdComparison

variable {V : Type*}

/-- For any concave function `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0` admitting right-hand
derivative `f0'` at `0`, the unit step value satisfies `f 1 ≤ f0'`. -/
theorem concaveOn_one_le_hasDerivWithinAt_zero {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0) {f0' : ℝ}
    (hderiv : HasDerivWithinAt f f0' (Set.Ici 0) 0) :
    f 1 ≤ f0' := by
  have hslope_le : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f 1 ≤ slope f 0 x := fun x hx ↦ by
    have hsec := hf.neg.secant_mono (a := (0 : ℝ)) (x := x) (y := (1 : ℝ))
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.1.le) (Set.mem_Ici.mpr zero_le_one)
      hx.1.ne' one_ne_zero hx.2.le
    simp only [Pi.neg_apply, hf0, sub_zero, div_one, neg_zero] at hsec
    rw [slope_def_field, hf0, sub_zero, sub_zero]
    rw [neg_div] at hsec
    linarith
  have htend : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 f0') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩)
  exact ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope_le)

/-- **Section 6 threshold comparison (`arXiv:2108.05451`, Section 6)**: for concave `f` on
`[0, ∞)` with `f 0 = 0` and right derivative `f0'` at `0`, `f 1 ≤ f0'`, so the threshold
`β * f 1 * λ_max(W) < δ` for `mfField` is less restrictive than `β * f0' * λ_max(W) < δ`
for `altField`. -/
theorem sec_compare_threshold_le_deriv [Fintype V] [Nonempty V] [DecidableEq V]
    (H : Hypergraph V) {β δ : ℝ} (hβ : 0 ≤ β) {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0) {f0' : ℝ}
    (hderiv : HasDerivWithinAt f f0' (Set.Ici 0) 0) :
    f 1 ≤ f0' ∧
      (β * f0' * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ →
        β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue < δ) := by
  have hle : f 1 ≤ f0' := concaveOn_one_le_hasDerivWithinAt_zero hf_conc hf0 hderiv
  have hlam : 0 ≤ (coMembershipMatrix_isHermitian H).maxEigenvalue :=
    maxEigenvalue_coMembershipMatrix_nonneg H
  refine ⟨hle, fun hlt ↦ ?_⟩
  have hmul : β * f 1 * (coMembershipMatrix_isHermitian H).maxEigenvalue ≤
      β * f0' * (coMembershipMatrix_isHermitian H).maxEigenvalue :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hβ) hlam
  exact hmul.trans_lt hlt

end ThresholdComparison

end Papers.arxiv_2108_05451

end
