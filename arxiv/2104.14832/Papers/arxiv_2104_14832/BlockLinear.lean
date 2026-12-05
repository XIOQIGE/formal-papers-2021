module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Touraj Nikazad and Mahdi Mirzapour,
"A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation", arXiv:2104.14832 (v1), https://arxiv.org/abs/2104.14832 (J. Nonlinear Convex
Anal. 22(4), 801-817, 2021). Original paper copyright (c) 2021 Touraj Nikazad and Mahdi
Mirzapour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_14832.BlockLinearCore
public import Papers.arxiv_2104_14832.StringConvergence

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Block-Iterative Linear System Solvers, String Averaging, and Cimmino Weighting

Formalizes sequential block sweeps (Algorithm 2 ``), string-averaging
nonexpansiveness and demiclosedness closure, the full string-averaging Section 4.1 displacement
counterexample (`Published_jnca.tex`, lines 596–600), weak and norm convergence of both the
extrapolated string-averaged block-iterative solver and Algorithm 2, and Section 5's Cimmino
symmetric positive definite block-weighting matrix with a concrete 2D witness from Touraj Nikazad
and Mahdi Mirzapour, *A string averaging method based on strictly quasi-nonexpansive operators
with generalized relaxation* (`arXiv:2104.14832v1`), inside `namespace Papers.arxiv_2104_14832`.
-/

@[expose] public section

namespace Papers.arxiv_2104_14832

open Filter Matrix Topology
open MonotoneOperator
open scoped InnerProductSpace NNReal

/-! ### Sequential Block Sweeps (``) -/

section SequentialBlockIteration

variable {τ n : Type*} {κ : τ → Type*} [∀ t, Fintype (κ t)] [Fintype n]
  (A : ∀ t, Matrix (κ t) n ℝ) (M : ∀ t, Matrix (κ t) (κ t) ℝ) (b : ∀ t, κ t → ℝ) (lam : τ → ℝ)

/-- One inner sweep of sequential block iteration along $s : \mathrm{List}\ \tau$. -/
def seqBlockLinearSweep (s : List τ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  stringCompOp (fun t ↦ blockLinearOp (A t) (M t) (b t) (lam t)) s x

/-- Definitional equality identifying `seqBlockLinearSweep` with `stringCompOp`. -/
theorem seqBlockLinearSweep_def (s : List τ) :
    seqBlockLinearSweep A M b lam s =
      stringCompOp (fun t ↦ blockLinearOp (A t) (M t) (b t) (lam t)) s := rfl

@[simp, grind =] theorem seqBlockLinearSweep_nil (x : EuclideanSpace ℝ n) :
    seqBlockLinearSweep A M b lam [] x = x := rfl

@[simp, grind =] theorem seqBlockLinearSweep_cons (t : τ) (s : List τ) (x : EuclideanSpace ℝ n) :
    seqBlockLinearSweep A M b lam (t :: s) x =
      seqBlockLinearSweep A M b lam s (blockLinearOp (A t) (M t) (b t) (lam t) x) := rfl

/-- Appending block $t$ at the end of sweep $s$ applies $T_t$ to the result of sweep $s$. -/
theorem seqBlockLinearSweep_concat (s : List τ) (t : τ) (x : EuclideanSpace ℝ n) :
    seqBlockLinearSweep A M b lam (s ++ [t]) x =
      blockLinearOp (A t) (M t) (b t) (lam t) (seqBlockLinearSweep A M b lam s x) :=
  stringCompOp_concat (fun t ↦ blockLinearOp (A t) (M t) (b t) (lam t)) s t x

/-- Outer sequential block iteration $x^{k+1} = x^{k, p}$ repeating `seqBlockLinearSweep`. -/
def seqBlockLinearIter (s : List τ) (x₀ : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | k + 1 => seqBlockLinearSweep A M b lam s (seqBlockLinearIter s x₀ k)

/-- Stepwise definitional equation for `seqBlockLinearIter`. -/
theorem seqBlockLinearIter_def (s : List τ) (x₀ : EuclideanSpace ℝ n) :
    ∀ k : ℕ, seqBlockLinearIter A M b lam s x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => seqBlockLinearSweep A M b lam s (seqBlockLinearIter A M b lam s x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =] theorem seqBlockLinearIter_zero (s : List τ) (x₀ : EuclideanSpace ℝ n) :
    seqBlockLinearIter A M b lam s x₀ 0 = x₀ := rfl

@[simp, grind =] theorem seqBlockLinearIter_succ (s : List τ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    seqBlockLinearIter A M b lam s x₀ (k + 1) =
      seqBlockLinearSweep A M b lam s (seqBlockLinearIter A M b lam s x₀ k) := rfl

/-- `seqBlockLinearIter` coincides with `genRelaxIter` at $\sigma \equiv 1$ and
$\lambda_k \equiv 1$. -/
theorem seqBlockLinearIter_eq_genRelaxIter (s : List τ) (x₀ : EuclideanSpace ℝ n) :
    seqBlockLinearIter A M b lam s x₀ =
      genRelaxIter (fun _ ↦ 1) (fun _ ↦ 1) (seqBlockLinearSweep A M b lam s) x₀ := by
  ext k j; induction k generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [seqBlockLinearIter_succ, genRelaxIter_succ, genRelax_apply, one_mul, one_smul,
      add_sub_cancel, PiLp.ext ih]

end SequentialBlockIteration

/-! ### String-Averaging Closure, Demiclosedness, and Section 4.1 Displacement Counterexample -/

section ClosureAndDemiclosedness

variable {ι τ n : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [Fintype τ] [Fintype n]
  {A : ∀ i, Matrix (κ i) n ℝ} {M : ∀ i, Matrix (κ i) (κ i) ℝ} (b : ∀ i, κ i → ℝ) {lam : ι → ℝ}

/-- String compositions of `blockLinearOp` operators with $\lambda_i \ge 0$ and
$\lambda_i \rho(A_i^T M_i A_i) \le 2$ are $1$-Lipschitz. -/
theorem lipschitzWith_one_stringCompOp_blockLinearOp {s : List ι}
    (hM : ∀ i ∈ s, (M i).PosSemidef) (hlam0 : ∀ i ∈ s, 0 ≤ lam i)
    (hlam_hi : ∀ i ∈ s, lam i * (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal ≤ 2) :
    LipschitzWith 1 (stringCompOp (fun i ↦ blockLinearOp (A i) (M i) (b i) (lam i)) s) :=
  lipschitzWith_one_stringCompOp fun i hi ↦
    lipschitzWith_one_blockLinearOp_of_posSemidef (hM i hi) (b i) (hlam0 i hi) (hlam_hi i hi)

/-- Convex `stringAvgOp` operators built from `blockLinearOp` operators with $\lambda_i \ge 0$ and
$\lambda_i \rho(A_i^T M_i A_i) \le 2$ are $1$-Lipschitz. -/
theorem lipschitzWith_one_stringAvgOp_blockLinearOp (strings : τ → List ι) {ω : τ → ℝ}
    (hω0 : ∀ t, 0 ≤ ω t) (hω_sum : ∑ t, ω t = 1) (hM : ∀ i, (M i).PosSemidef)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam_hi : ∀ i, lam i * (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal ≤ 2) :
    LipschitzWith 1 (stringAvgOp (fun i ↦ blockLinearOp (A i) (M i) (b i) (lam i)) strings ω) := by
  rw [stringAvgOp_def]
  exact lipschitzWith_one_weightedAvgOp hω0 hω_sum fun _ ↦
    lipschitzWith_one_stringCompOp_blockLinearOp b (fun i _ ↦ hM i) (fun i _ ↦ hlam0 i)
      (fun i _ ↦ hlam_hi i)

/-- Demiclosedness at $0$ of $U_t - \mathrm{Id}$ for string compositions of `blockLinearOp`. -/
theorem isDemiclosedAtZero_stringCompOp_blockLinearOp_sub_id {s : List ι}
    (hM : ∀ i ∈ s, (M i).PosSemidef) (hlam0 : ∀ i ∈ s, 0 ≤ lam i)
    (hlam_hi : ∀ i ∈ s, lam i * (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal ≤ 2) :
    IsDemiclosedAtZero
      (fun x ↦ stringCompOp (fun i ↦ blockLinearOp (A i) (M i) (b i) (lam i)) s x - x) :=
  lipschitzWith_one_isDemiclosedAtZero_sub_id
    (lipschitzWith_one_stringCompOp_blockLinearOp b hM hlam0 hlam_hi)

/-- Demiclosedness at $0$ of $T - \mathrm{Id}$ for `stringAvgOp` of `blockLinearOp`. -/
theorem isDemiclosedAtZero_stringAvgOp_blockLinearOp_sub_id (strings : τ → List ι) {ω : τ → ℝ}
    (hω0 : ∀ t, 0 ≤ ω t) (hω_sum : ∑ t, ω t = 1) (hM : ∀ i, (M i).PosSemidef)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam_hi : ∀ i, lam i * (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal ≤ 2) :
    IsDemiclosedAtZero
      (fun x ↦ stringAvgOp (fun i ↦ blockLinearOp (A i) (M i) (b i) (lam i)) strings ω x - x) :=
  lipschitzWith_one_isDemiclosedAtZero_sub_id
    (lipschitzWith_one_stringAvgOp_blockLinearOp b strings hω0 hω_sum hM hlam0 hlam_hi)

end ClosureAndDemiclosedness

private lemma not_lipschitzWith_one_blockLinearOp_one_sub_id :
    ¬ LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      blockLinearOp (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (3 / 2) x - x) := by
  intro hsub_lip
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hdist := hsub_lip.dist_le_mul e 0
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hdist; simp only [sub_zero] at hdist
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_unique,
    Fintype.sum_unique] at hsq
  have he0 : ((blockLinearOp (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (3 / 2) e - e) -
      blockLinearOp (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (3 / 2) 0).ofLp default = -(3 / 2 : ℝ) := by
    simp [blockLinearOp_apply, e]
  change (((blockLinearOp (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (3 / 2) e - e) -
    blockLinearOp (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (3 / 2) 0).ofLp default) ^ 2 ≤
    (e.ofLp default) ^ 2 at hsq
  rw [he0] at hsq; change (-(3 / 2 : ℝ)) ^ 2 ≤ (1 : ℝ) ^ 2 at hsq; norm_num at hsq

/-- Full string-averaging Section 4.1 displacement counterexample on `Fin 1` ($E = 1$,
$\mathrm{strings}(0) = [0]$, $\omega(0) = 1$, $A_0 = M_0 = 1$, $b_0 = 0$, $\varepsilon = 1/2$,
$\lambda_0 = 3/2$): every Section 4.1 hypothesis holds, $T$ and $U_0$ are `LipschitzWith 1` and
strictly quasi-nonexpansive, and $T - \mathrm{Id}$ and $U_0 - \mathrm{Id}$ are demiclosed at $0$,
yet neither $T - \mathrm{Id}$ nor $U_0 - \mathrm{Id}$ is `LipschitzWith 1`. -/
theorem exists_stringAvgOp_blockLinearOp_sub_id_not_lipschitzWith_one :
    ∃ (A M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → Fin 1 → ℝ)
      (strings : Fin 1 → List (Fin 1)) (ω : Fin 1 → ℝ) (ε : ℝ) (lam : Fin 1 → ℝ),
      (∀ i : Fin 1, ∃ t : Fin 1, i ∈ strings t) ∧
      (∀ t, 0 < ω t) ∧ ∑ t, ω t = 1 ∧
      (∀ i, (M i).PosDef) ∧ (∀ i, A i ≠ 0) ∧
      (∃ z : EuclideanSpace ℝ (Fin 1), ∀ i, A i *ᵥ z.ofLp = b i) ∧
      0 < ε ∧ ε < 2 ∧ (∀ i, ε ≤ lam i) ∧
      (∀ i, lam i ≤ (2 - ε) / (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal) ∧
      let T_blk := fun i ↦ blockLinearOp (A i) (M i) (b i) (lam i)
      let U := fun t ↦ stringCompOp T_blk (strings t)
      let T := stringAvgOp T_blk strings ω
      LipschitzWith 1 T ∧ (∀ t, LipschitzWith 1 (U t)) ∧
      IsStrictlyQuasiNonexpansive T ∧ (∀ t, IsStrictlyQuasiNonexpansive (U t)) ∧
      IsDemiclosedAtZero (fun x ↦ T x - x) ∧
      (∀ t, IsDemiclosedAtZero (fun x ↦ U t x - x)) ∧
      ¬ LipschitzWith 1 (fun x ↦ T x - x) ∧ ¬ LipschitzWith 1 (fun x ↦ U 0 x - x) := by
  let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let M : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let b : Fin 1 → Fin 1 → ℝ := fun _ ↦ 0
  let strings : Fin 1 → List (Fin 1) := fun _ ↦ [0]
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  let lam : Fin 1 → ℝ := fun _ ↦ 3 / 2
  have hlam_hi : ∀ i : Fin 1,
      lam i ≤ (2 - (1 / 2 : ℝ)) / (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal := fun i ↦ by
    have hρ : (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal = 1 := by simp [A, M]
    rw [hρ]; norm_num [lam]
  have hmul_hi : ∀ i : Fin 1, lam i * (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal ≤ 2 :=
    fun i ↦ by have hρ : (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal = 1 := by simp [A, M]
               rw [hρ]; norm_num [lam]
  let T_blk := fun i ↦ blockLinearOp (A i) (M i) (b i) (lam i)
  have hT_eq : stringAvgOp T_blk strings ω =
      blockLinearOp (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 (3 / 2) := by
    ext x j; simp [stringAvgOp_apply, T_blk, strings, ω, A, M, b, lam]
  have hsqne_blk : ∀ i, IsStrictlyQuasiNonexpansive (T_blk i) := fun i ↦
    isStrictlyQuasiNonexpansive_blockLinearOp_of_ne_zero Matrix.PosDef.one one_ne_zero
      ⟨0, by simp [b]⟩ (ε := 1 / 2) (by norm_num) (by norm_num [lam]) (hlam_hi i)
  have hfix_ne : (⋂ i, Function.fixedPoints (T_blk i)).Nonempty :=
    ⟨0, Set.mem_iInter.mpr fun _ ↦ isFixedPt_blockLinearOp_of_mulVec_eq (by simp [A, b])⟩
  refine ⟨A, M, b, strings, ω, 1 / 2, lam,
    fun i ↦ ⟨0, by fin_cases i; simp [strings]⟩, fun _ ↦ zero_lt_one, by simp [ω],
    fun _ ↦ Matrix.PosDef.one, fun _ ↦ one_ne_zero, ⟨0, fun _ ↦ by simp [A, b]⟩,
    by norm_num, by norm_num, fun _ ↦ by norm_num [lam], hlam_hi,
    lipschitzWith_one_stringAvgOp_blockLinearOp b strings (fun _ ↦ zero_le_one) (by simp [ω])
      (fun _ ↦ Matrix.PosDef.one.posSemidef) (fun _ ↦ by norm_num [lam]) hmul_hi,
    fun _ ↦ lipschitzWith_one_stringCompOp_blockLinearOp b (fun _ _ ↦ Matrix.PosDef.one.posSemidef)
      (fun _ _ ↦ by norm_num [lam]) (fun i _ ↦ hmul_hi i),
    isStrictlyQuasiNonexpansive_stringAvgOp strings (fun _ ↦ zero_lt_one) (by simp [ω])
      hsqne_blk hfix_ne,
    isStrictlyQuasiNonexpansive_stringCompOp_of_common strings hsqne_blk hfix_ne,
    isDemiclosedAtZero_stringAvgOp_blockLinearOp_sub_id b strings (fun _ ↦ zero_le_one)
      (by simp [ω]) (fun _ ↦ Matrix.PosDef.one.posSemidef) (fun _ ↦ by norm_num [lam]) hmul_hi,
    fun _ ↦ isDemiclosedAtZero_stringCompOp_blockLinearOp_sub_id b
      (fun _ _ ↦ Matrix.PosDef.one.posSemidef) (fun _ _ ↦ by norm_num [lam]) (fun i _ ↦ hmul_hi i),
    by rw [hT_eq]; exact not_lipschitzWith_one_blockLinearOp_one_sub_id,
    not_lipschitzWith_one_blockLinearOp_one_sub_id⟩

/-! ### Weak and Norm Convergence of String-Averaged and Sequential Block Solvers -/

section BlockLinearStringIter

variable {ι τ n : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [Fintype τ] [Fintype n]
  (A : ∀ i, Matrix (κ i) n ℝ) (M : ∀ i, Matrix (κ i) (κ i) ℝ) (b : ∀ i, κ i → ℝ)
  (lam_blk : ι → ℝ) (strings : τ → List ι) (ω : τ → ℝ) (lam_iter : ℕ → ℝ)

/-- Extrapolated string-averaging iteration (`genRelaxIter` with `maxStepSize`) applied to an
indexed family of `blockLinearOp` operators along `strings` with weights `ω` and `lam_iter`. -/
noncomputable def blockLinearStringIter (x₀ : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n :=
  genRelaxIter (maxStepSize ω (fun t ↦ seqBlockLinearSweep A M b lam_blk (strings t))) lam_iter
    (stringAvgOp (fun i ↦ blockLinearOp (A i) (M i) (b i) (lam_blk i)) strings ω) x₀

/-- Definitional equality for `blockLinearStringIter`. -/
theorem blockLinearStringIter_def (x₀ : EuclideanSpace ℝ n) :
    blockLinearStringIter A M b lam_blk strings ω lam_iter x₀ =
      genRelaxIter (maxStepSize ω (fun t ↦ seqBlockLinearSweep A M b lam_blk (strings t))) lam_iter
        (stringAvgOp (fun i ↦ blockLinearOp (A i) (M i) (b i) (lam_blk i)) strings ω) x₀ := rfl

@[simp, grind =] theorem blockLinearStringIter_zero (x₀ : EuclideanSpace ℝ n) :
    blockLinearStringIter A M b lam_blk strings ω lam_iter x₀ 0 = x₀ := rfl

@[simp, grind =] theorem blockLinearStringIter_succ (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    blockLinearStringIter A M b lam_blk strings ω lam_iter x₀ (k + 1) =
      genRelax (maxStepSize ω (fun t ↦ seqBlockLinearSweep A M b lam_blk (strings t))) (lam_iter k)
        (stringAvgOp (fun i ↦ blockLinearOp (A i) (M i) (b i) (lam_blk i)) strings ω)
        (blockLinearStringIter A M b lam_blk strings ω lam_iter x₀ k) := rfl

end BlockLinearStringIter

/-- End-to-end norm and weak convergence of `blockLinearStringIter` for an indexed family of
SPD-weighted `blockLinearOp` operators under
$\lambda_i \rho(A_i^T M_i A_i) \le 2 - \varepsilon_{\mathrm{blk}}$. -/
theorem existsUnique_tendsto_stringAvgOp_blockLinearOp
    {ι τ n : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [Fintype τ] [Fintype n]
    {A : ∀ i, Matrix (κ i) n ℝ} {M : ∀ i, Matrix (κ i) (κ i) ℝ} {b : ∀ i, κ i → ℝ}
    {lam_blk : ι → ℝ} {strings : τ → List ι} {ω : τ → ℝ} {ε_blk ε_rel : ℝ} {lam_iter : ℕ → ℝ}
    (hcover : ∀ i : ι, ∃ t : τ, i ∈ strings t)
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hM : ∀ i, (M i).PosDef)
    (hcons : ∃ z : EuclideanSpace ℝ n, ∀ i, A i *ᵥ z.ofLp = b i)
    (hε_blk0 : 0 < ε_blk) (hε_blk2 : ε_blk < 2) (hlam_blk_lo : ∀ i, ε_blk ≤ lam_blk i)
    (hlam_blk_hi : ∀ i, lam_blk i * (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal ≤ 2 - ε_blk)
    (hε_rel : ε_rel ∈ Set.Ioo 0 (1 / 2)) (hlam_iter : ∀ k, lam_iter k ∈ Set.Icc ε_rel (1 - ε_rel))
    (x₀ : EuclideanSpace ℝ n) :
    ∃! xStar : EuclideanSpace ℝ n, (∀ i, A i *ᵥ xStar.ofLp = b i) ∧
      Tendsto (blockLinearStringIter A M b lam_blk strings ω lam_iter x₀) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ n)
        (blockLinearStringIter A M b lam_blk strings ω lam_iter x₀ k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ n) xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hcons
  obtain ⟨xStar, ⟨_, hinter, hweak⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_stringAvgOp_of_lipschitzWith_one hcover hω_pos hω_sum
      (fun i ↦ isStrictlyQuasiNonexpansive_blockLinearOp (hM i) ⟨z₀, hz₀ i⟩ hε_blk0 hε_blk2
        (hlam_blk_lo i) (hlam_blk_hi i))
      (fun i ↦ lipschitzWith_one_blockLinearOp_of_posSemidef (hM i).posSemidef (b i)
        (hε_blk0.le.trans (hlam_blk_lo i)) ((hlam_blk_hi i).trans (by linarith)))
      ⟨z₀, Set.mem_iInter.mpr fun i ↦ isFixedPt_blockLinearOp_of_mulVec_eq (hz₀ i)⟩
      hε_rel hlam_iter x₀
  have hsol := fun i ↦ (isFixedPt_blockLinearOp_iff (hM i) (hε_blk0.trans_le (hlam_blk_lo i)).ne'
    ⟨z₀, hz₀ i⟩).mp (Set.mem_iInter.mp hinter i)
  have hnorm := tendsto_toWeakSpace_euclideanSpace_iff.mp hweak
  exact ⟨xStar, ⟨hsol, hnorm, hweak⟩, fun y ⟨_, hy_norm, _⟩ ↦ tendsto_nhds_unique hy_norm hnorm⟩

/-- End-to-end norm and weak convergence of `blockLinearStringIter` under the quotient bound
$0 < \varepsilon_{\mathrm{blk}} \le \lambda_i \le
\frac{2 - \varepsilon_{\mathrm{blk}}}{\rho(A_i^T M_i A_i)}$ with $A_i \ne 0$
($\varepsilon_{\mathrm{blk}} < 2$ follows automatically). -/
theorem existsUnique_tendsto_stringAvgOp_blockLinearOp_of_ne_zero
    {ι τ n : Type*} {κ : ι → Type*} [Nonempty ι] [∀ i, Fintype (κ i)] [Fintype τ] [Fintype n]
    {A : ∀ i, Matrix (κ i) n ℝ} {M : ∀ i, Matrix (κ i) (κ i) ℝ} {b : ∀ i, κ i → ℝ}
    {lam_blk : ι → ℝ} {strings : τ → List ι} {ω : τ → ℝ} {ε_blk ε_rel : ℝ} {lam_iter : ℕ → ℝ}
    (hcover : ∀ i : ι, ∃ t : τ, i ∈ strings t)
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hM : ∀ i, (M i).PosDef)
    (hA : ∀ i, A i ≠ 0) (hcons : ∃ z : EuclideanSpace ℝ n, ∀ i, A i *ᵥ z.ofLp = b i)
    (hε_blk0 : 0 < ε_blk) (hlam_blk_lo : ∀ i, ε_blk ≤ lam_blk i)
    (hlam_blk_hi : ∀ i,
      lam_blk i ≤ (2 - ε_blk) / (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal)
    (hε_rel : ε_rel ∈ Set.Ioo 0 (1 / 2)) (hlam_iter : ∀ k, lam_iter k ∈ Set.Icc ε_rel (1 - ε_rel))
    (x₀ : EuclideanSpace ℝ n) :
    ∃! xStar : EuclideanSpace ℝ n, (∀ i, A i *ᵥ xStar.ofLp = b i) ∧
      Tendsto (blockLinearStringIter A M b lam_blk strings ω lam_iter x₀) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ n)
        (blockLinearStringIter A M b lam_blk strings ω lam_iter x₀ k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ n) xStar)) := by
  have i₀ : ι := Classical.arbitrary ι
  have hρ_pos₀ :=
    (spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff (hM i₀) (A i₀)).mpr (hA i₀)
  have hmul_pos₀ := mul_pos (hε_blk0.trans_le (hlam_blk_lo i₀)) hρ_pos₀
  have hmul_hi₀ := (le_div_iff₀ hρ_pos₀).mp (hlam_blk_hi i₀)
  have hε_blk2 : ε_blk < 2 := by linarith
  exact existsUnique_tendsto_stringAvgOp_blockLinearOp hcover hω_pos hω_sum hM hcons hε_blk0
    hε_blk2 hlam_blk_lo
    (fun i ↦ (le_div_iff₀ ((spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff (hM i)
      (A i)).mpr (hA i))).mp (hlam_blk_hi i))
    hε_rel hlam_iter x₀

/-- End-to-end norm and weak convergence for a row-partitioned consistent linear system $A x = b$
under $\lambda_i \rho(A_{B_i}^T M_i A_{B_i}) \le 2 - \varepsilon_{\mathrm{blk}}$. -/
theorem existsUnique_tendsto_rowBlock_stringAvg
    {m n ι τ : Type*} [Fintype τ] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {B : ι → Finset m}
    {M : ∀ i, Matrix (B i) (B i) ℝ} {lam_blk : ι → ℝ} {strings : τ → List ι} {ω : τ → ℝ}
    {ε_blk ε_rel : ℝ} {lam_iter : ℕ → ℝ}
    (hcover_row : ∀ r : m, ∃ i : ι, r ∈ B i) (hcover_str : ∀ i : ι, ∃ t : τ, i ∈ strings t)
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1) (hM : ∀ i, (M i).PosDef)
    (hcons : ∃ z : EuclideanSpace ℝ n, A *ᵥ z.ofLp = b)
    (hε_blk0 : 0 < ε_blk) (hε_blk2 : ε_blk < 2) (hlam_blk_lo : ∀ i, ε_blk ≤ lam_blk i)
    (hlam_blk_hi : ∀ i, lam_blk i *
      (spectralRadius ℝ ((rowBlockMatrix A (B i))ᵀ * M i * rowBlockMatrix A (B i))).toReal ≤
        2 - ε_blk)
    (hε_rel : ε_rel ∈ Set.Ioo 0 (1 / 2)) (hlam_iter : ∀ k, lam_iter k ∈ Set.Icc ε_rel (1 - ε_rel))
    (x₀ : EuclideanSpace ℝ n) :
    ∃! xStar : EuclideanSpace ℝ n, A *ᵥ xStar.ofLp = b ∧
      Tendsto (blockLinearStringIter (fun i ↦ rowBlockMatrix A (B i)) M
          (fun i ↦ rowBlockVec b (B i)) lam_blk strings ω lam_iter x₀) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ n)
        (blockLinearStringIter (fun i ↦ rowBlockMatrix A (B i)) M
          (fun i ↦ rowBlockVec b (B i)) lam_blk strings ω lam_iter x₀ k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ n) xStar)) := by
  have hpart := setOf_mulVec_eq_iInter_rowBlock A b hcover_row
  obtain ⟨z, hz⟩ := hcons; have hz_mem : z ∈ {x : EuclideanSpace ℝ n | A *ᵥ x.ofLp = b} := hz
  rw [hpart] at hz_mem
  obtain ⟨xStar, ⟨hsol_blk, hnorm, hweak⟩, _⟩ :=
    existsUnique_tendsto_stringAvgOp_blockLinearOp hcover_str hω_pos hω_sum hM
      ⟨z, Set.mem_iInter.mp hz_mem⟩ hε_blk0 hε_blk2 hlam_blk_lo hlam_blk_hi hε_rel hlam_iter x₀
  have hsol : A *ᵥ xStar.ofLp = b := by
    change xStar ∈ {x : EuclideanSpace ℝ n | A *ᵥ x.ofLp = b}
    rw [hpart]; exact Set.mem_iInter.mpr hsol_blk
  exact ⟨xStar, ⟨hsol, hnorm, hweak⟩, fun y ⟨_, hy_norm, _⟩ ↦ tendsto_nhds_unique hy_norm hnorm⟩

/-- End-to-end norm and weak convergence for a row-partitioned consistent linear system $A x = b$
under the quotient bound $0 < \varepsilon_{\mathrm{blk}} \le \lambda_i \le
\frac{2 - \varepsilon_{\mathrm{blk}}}{\rho(A_{B_i}^T M_i A_{B_i})}$ with nonzero row blocks
($\varepsilon_{\mathrm{blk}} < 2$ follows automatically). -/
theorem existsUnique_tendsto_rowBlock_stringAvg_of_ne_zero
    {m n ι τ : Type*} [Nonempty ι] [Fintype τ] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {B : ι → Finset m} {M : ∀ i, Matrix (B i) (B i) ℝ} {lam_blk : ι → ℝ}
    {strings : τ → List ι} {ω : τ → ℝ} {ε_blk ε_rel : ℝ} {lam_iter : ℕ → ℝ}
    (hcover_row : ∀ r : m, ∃ i : ι, r ∈ B i) (hcover_str : ∀ i : ι, ∃ t : τ, i ∈ strings t)
    (hω_pos : ∀ t, 0 < ω t) (hω_sum : ∑ t, ω t = 1)
    (hM : ∀ i, (M i).PosDef) (hA : ∀ i, rowBlockMatrix A (B i) ≠ 0)
    (hcons : ∃ z : EuclideanSpace ℝ n, A *ᵥ z.ofLp = b)
    (hε_blk0 : 0 < ε_blk) (hlam_blk_lo : ∀ i, ε_blk ≤ lam_blk i)
    (hlam_blk_hi : ∀ i, lam_blk i ≤ (2 - ε_blk) /
      (spectralRadius ℝ ((rowBlockMatrix A (B i))ᵀ * M i * rowBlockMatrix A (B i))).toReal)
    (hε_rel : ε_rel ∈ Set.Ioo 0 (1 / 2)) (hlam_iter : ∀ k, lam_iter k ∈ Set.Icc ε_rel (1 - ε_rel))
    (x₀ : EuclideanSpace ℝ n) :
    ∃! xStar : EuclideanSpace ℝ n, A *ᵥ xStar.ofLp = b ∧
      Tendsto (blockLinearStringIter (fun i ↦ rowBlockMatrix A (B i)) M
          (fun i ↦ rowBlockVec b (B i)) lam_blk strings ω lam_iter x₀) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ n)
        (blockLinearStringIter (fun i ↦ rowBlockMatrix A (B i)) M
          (fun i ↦ rowBlockVec b (B i)) lam_blk strings ω lam_iter x₀ k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ n) xStar)) := by
  have i₀ : ι := Classical.arbitrary ι
  have hρ_pos₀ := (spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff (hM i₀)
    (rowBlockMatrix A (B i₀))).mpr (hA i₀)
  have hmul_pos₀ := mul_pos (hε_blk0.trans_le (hlam_blk_lo i₀)) hρ_pos₀
  have hmul_hi₀ := (le_div_iff₀ hρ_pos₀).mp (hlam_blk_hi i₀)
  have hε_blk2 : ε_blk < 2 := by linarith
  exact existsUnique_tendsto_rowBlock_stringAvg hcover_row hcover_str hω_pos hω_sum hM hcons
    hε_blk0 hε_blk2 hlam_blk_lo
    (fun i ↦ (le_div_iff₀ ((spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff (hM i)
      (rowBlockMatrix A (B i))).mpr (hA i))).mp (hlam_blk_hi i))
    hε_rel hlam_iter x₀

private lemma foldr_comp_apply {α : Type*} (l : List (α → α)) (g : α → α) (x : α) :
    l.foldr Function.comp g x = l.foldr Function.comp id (g x) := by
  induction l with | nil => rfl | cons f l ih => simp [ih]

private lemma stringCompOp_eq_foldr_comp {H ι : Type*} (T : ι → H → H) (s : List ι) :
    stringCompOp T s = (s.reverse.map T).foldr Function.comp id := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    ext x
    rw [stringCompOp_cons, ih, List.reverse_cons, List.map_append, List.map_singleton,
      List.foldr_append, List.foldr_cons, List.foldr_nil, Function.comp_id]
    exact (foldr_comp_apply (s.reverse.map T) (T i) x).symm

/-- Weak and norm convergence of Algorithm 2 (`seqBlockLinearIter`) along any covering sweep
list $s$ under $0 < \varepsilon \le \lambda_i \le \frac{2 - \varepsilon}{\rho(A_i^T M_i A_i)}$
with $A_i \ne 0$ ($\varepsilon < 2$ follows automatically), proved directly via finite composition
of strongly quasi-nonexpansive operators (`exists_pos_isStronglyQuasiNonexpansive_foldr_comp`) and
Krasnosel'skii–Mann iteration
(`existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive`) at
$\gamma_k \equiv 1$. -/
theorem existsUnique_tendsto_seqBlockLinearIter_of_ne_zero
    {ι n : Type*} {κ : ι → Type*} [Nonempty ι] [∀ i, Fintype (κ i)] [Fintype n]
    {A : ∀ i, Matrix (κ i) n ℝ} {M : ∀ i, Matrix (κ i) (κ i) ℝ} {b : ∀ i, κ i → ℝ}
    {lam : ι → ℝ} {s : List ι} {ε : ℝ}
    (hcover : ∀ i : ι, i ∈ s) (hM : ∀ i, (M i).PosDef) (hA : ∀ i, A i ≠ 0)
    (hcons : ∃ z : EuclideanSpace ℝ n, ∀ i, A i *ᵥ z.ofLp = b i)
    (hε0 : 0 < ε) (hlam_lo : ∀ i, ε ≤ lam i)
    (hlam_hi : ∀ i, lam i ≤ (2 - ε) / (spectralRadius ℝ ((A i)ᵀ * M i * A i)).toReal)
    (x₀ : EuclideanSpace ℝ n) :
    ∃! xStar : EuclideanSpace ℝ n, (∀ i, A i *ᵥ xStar.ofLp = b i) ∧
      Tendsto (seqBlockLinearIter A M b lam s x₀) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ n)
        (seqBlockLinearIter A M b lam s x₀ k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ n) xStar)) := by
  have i₀ : ι := Classical.arbitrary ι
  have hρ_pos₀ :=
    (spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff (hM i₀) (A i₀)).mpr (hA i₀)
  have hmul_pos₀ := mul_pos (hε0.trans_le (hlam_lo i₀)) hρ_pos₀
  have hmul_hi₀ := (le_div_iff₀ hρ_pos₀).mp (hlam_hi i₀)
  have hε2 : ε < 2 := by linarith
  have hs : s ≠ [] := fun h ↦ nomatch h ▸ hcover i₀
  let T_blk := fun i ↦ blockLinearOp (A i) (M i) (b i) (lam i)
  obtain ⟨z₀, hz₀⟩ := hcons
  have hfix_z : (⋂ i ∈ s, Function.fixedPoints (T_blk i)).Nonempty :=
    ⟨z₀, Set.mem_iInter₂.mpr fun i _ ↦ isFixedPt_blockLinearOp_of_mulVec_eq (hz₀ i)⟩
  obtain ⟨ρ, hρ_pos, hρ_fold⟩ := exists_pos_isStronglyQuasiNonexpansive_foldr_comp
    (L := s.reverse.map T_blk) (by simp [hs])
    (fun F hF ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
      exact ⟨ε / (2 - ε), div_pos hε0 (sub_pos.mpr hε2),
        isStronglyQuasiNonexpansive_blockLinearOp_of_ne_zero (hM i) (hA i) ⟨z₀, hz₀ i⟩
          hε0 (hlam_lo i) (hlam_hi i)⟩)
    ⟨z₀, Set.mem_iInter₂.mpr fun F hF ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
      exact isFixedPt_blockLinearOp_of_mulVec_eq (hz₀ i)⟩
  have hρ_sweep : IsStronglyQuasiNonexpansive ρ (seqBlockLinearSweep A M b lam s) := by
    rw [seqBlockLinearSweep_def, stringCompOp_eq_foldr_comp]; exact hρ_fold
  have hlip_sweep : LipschitzWith 1 (seqBlockLinearSweep A M b lam s) :=
    lipschitzWith_one_stringCompOp_blockLinearOp b (fun i _ ↦ (hM i).posSemidef)
      (fun i _ ↦ hε0.le.trans (hlam_lo i)) fun i _ ↦ by
        have hmul := (le_div_iff₀ ((spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff (hM i)
          (A i)).mpr (hA i))).mp (hlam_hi i)
        linarith
  have hfix_eq : Function.fixedPoints (seqBlockLinearSweep A M b lam s) =
      ⋂ i ∈ s, Function.fixedPoints (T_blk i) :=
    fixedPoints_stringCompOp (fun i _ ↦ isStrictlyQuasiNonexpansive_blockLinearOp_of_ne_zero
      (hM i) (hA i) ⟨z₀, hz₀ i⟩ hε0 (hlam_lo i) (hlam_hi i)) hfix_z
  obtain ⟨xStar, ⟨hx_fix, hweak_km⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
      hρ_sweep (hfix_eq.symm ▸ hfix_z) hlip_sweep.isWeaklyDemiclosedAtZero (γ := fun _ ↦ 1)
      (fun _ ↦ ⟨zero_le_one, by linarith⟩) ⟨ρ, hρ_pos, fun _ ↦ by ring_nf; exact le_rfl⟩ x₀
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ n)
      (seqBlockLinearIter A M b lam s x₀ k))
      atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ n) xStar)) := by
    simpa only [seqBlockLinearIter_eq_genRelaxIter, genRelaxIter_const_one_eq_krasnoselskiiMann]
      using hweak_km
  rw [hfix_eq] at hx_fix
  have hsol : ∀ i, A i *ᵥ xStar.ofLp = b i := fun i ↦
    (isFixedPt_blockLinearOp_iff (hM i) (hε0.trans_le (hlam_lo i)).ne' ⟨z₀, hz₀ i⟩).mp
      (Set.mem_iInter₂.mp hx_fix i (hcover i))
  have hnorm := tendsto_toWeakSpace_euclideanSpace_iff.mp hweak
  exact ⟨xStar, ⟨hsol, hnorm, hweak⟩, fun y ⟨_, hy_norm, _⟩ ↦ tendsto_nhds_unique hy_norm hnorm⟩

/-- Weak and norm convergence of Algorithm 2 (`seqBlockLinearIter`) for a row-partitioned
consistent linear system $A x = b$ along any covering sweep list $s$ under
$0 < \varepsilon \le \lambda_t \le \frac{2 - \varepsilon}{\rho(A_{B_t}^T M_t A_{B_t})}$ with
nonzero row blocks ($\varepsilon < 2$ follows automatically). -/
theorem existsUnique_tendsto_rowBlock_seqBlockLinearIter_of_ne_zero
    {m n ι : Type*} [Nonempty ι] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {B : ι → Finset m}
    {M : ∀ t, Matrix (B t) (B t) ℝ} {lam : ι → ℝ} {s : List ι} {ε : ℝ}
    (hcover_row : ∀ r : m, ∃ t : ι, r ∈ B t) (hcover_str : ∀ t : ι, t ∈ s)
    (hM : ∀ t, (M t).PosDef) (hA : ∀ t, rowBlockMatrix A (B t) ≠ 0)
    (hcons : ∃ z : EuclideanSpace ℝ n, A *ᵥ z.ofLp = b)
    (hε0 : 0 < ε) (hlam_lo : ∀ t, ε ≤ lam t)
    (hlam_hi : ∀ t, lam t ≤ (2 - ε) /
      (spectralRadius ℝ ((rowBlockMatrix A (B t))ᵀ * M t * rowBlockMatrix A (B t))).toReal)
    (x₀ : EuclideanSpace ℝ n) :
    ∃! xStar : EuclideanSpace ℝ n, A *ᵥ xStar.ofLp = b ∧
      Tendsto (seqBlockLinearIter (fun t ↦ rowBlockMatrix A (B t)) M
          (fun t ↦ rowBlockVec b (B t)) lam s x₀) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ n)
        (seqBlockLinearIter (fun t ↦ rowBlockMatrix A (B t)) M
          (fun t ↦ rowBlockVec b (B t)) lam s x₀ k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ n) xStar)) := by
  have hpart := setOf_mulVec_eq_iInter_rowBlock A b hcover_row
  obtain ⟨z, hz⟩ := hcons; have hz_mem : z ∈ {x : EuclideanSpace ℝ n | A *ᵥ x.ofLp = b} := hz
  rw [hpart] at hz_mem
  obtain ⟨xStar, ⟨hsol_blk, hnorm, hweak⟩, _⟩ :=
    existsUnique_tendsto_seqBlockLinearIter_of_ne_zero hcover_str hM hA
      ⟨z, Set.mem_iInter.mp hz_mem⟩ hε0 hlam_lo hlam_hi x₀
  have hsol : A *ᵥ xStar.ofLp = b := by
    change xStar ∈ {x : EuclideanSpace ℝ n | A *ᵥ x.ofLp = b}
    rw [hpart]; exact Set.mem_iInter.mpr hsol_blk
  exact ⟨xStar, ⟨hsol, hnorm, hweak⟩, fun y ⟨_, hy_norm, _⟩ ↦ tendsto_nhds_unique hy_norm hnorm⟩

/-! ### Cimmino Weight Matrix and Concrete Two-String Euclidean Witness -/

section CimminoWeightMatrix

/-- Cimmino's diagonal block weight matrix $M = \mathrm{diag}(w_i / \sum_j A_{i,j}^2)$. -/
noncomputable def cimminoWeightMatrix {κ n : Type*} [DecidableEq κ] [Fintype n]
    (A : Matrix κ n ℝ) (w : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal fun i ↦ w i / ∑ j, (A i j) ^ 2

/-- Definitional equality for `cimminoWeightMatrix`. -/
theorem cimminoWeightMatrix_def {κ n : Type*} [DecidableEq κ] [Fintype n] (A : Matrix κ n ℝ)
    (w : κ → ℝ) : cimminoWeightMatrix A w = Matrix.diagonal fun i ↦ w i / ∑ j, (A i j) ^ 2 := rfl

@[simp, grind =] theorem cimminoWeightMatrix_apply_same {κ n : Type*} [DecidableEq κ] [Fintype n]
    (A : Matrix κ n ℝ) (w : κ → ℝ) (i : κ) :
    cimminoWeightMatrix A w i i = w i / ∑ j, (A i j) ^ 2 := Matrix.diagonal_apply_eq _ i

/-- Off-diagonal entries of `cimminoWeightMatrix` vanish. -/
theorem cimminoWeightMatrix_apply_of_ne {κ n : Type*} [DecidableEq κ] [Fintype n] (A : Matrix κ n ℝ)
    (w : κ → ℝ) {i i' : κ} (h : i ≠ i') : cimminoWeightMatrix A w i i' = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Every nonzero row $A_i \ne 0$ has strictly positive squared Euclidean row norm. -/
theorem sum_row_sq_pos_of_ne_zero {κ n : Type*} [Fintype n] {A : Matrix κ n ℝ} {i : κ}
    (hi : A i ≠ 0) : 0 < ∑ j, (A i j) ^ 2 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hi
  exact (sq_pos_of_ne_zero hj₀).trans_le
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (A i j)) (Finset.mem_univ j₀))

/-- For nonnegative row weights $w_i \ge 0$, `cimminoWeightMatrix A w` is positive semidefinite. -/
theorem posSemidef_cimminoWeightMatrix {κ n : Type*} [DecidableEq κ] [Fintype n]
    {A : Matrix κ n ℝ} {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) : (cimminoWeightMatrix A w).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦
    div_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))

/-- For positive row weights $w_i > 0$ and nonzero rows $A_i \ne 0$, `cimminoWeightMatrix A w` is
symmetric positive definite. -/
theorem posDef_cimminoWeightMatrix {κ n : Type*} [DecidableEq κ] [Fintype n] {A : Matrix κ n ℝ}
    {w : κ → ℝ} (hw : ∀ i, 0 < w i) (hA : ∀ i, A i ≠ 0) : (cimminoWeightMatrix A w).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ div_pos (hw i) (sum_row_sq_pos_of_ne_zero (hA i))

private lemma sum_mul_sq_le_sum_sq_mul_sum_sq {n : Type*} [Fintype n] (a v : n → ℝ) :
    (∑ j, a j * v j) ^ 2 ≤ (∑ j, (a j) ^ 2) * (∑ j, (v j) ^ 2) := by
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 a; let y : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hsq : ⟪x, y⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  have hin : ⟪x, y⟫_ℝ = ∑ j, a j * v j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rwa [hin, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq

/-- Universal Cimmino spectral-radius bound: for any $A \in \mathbb{R}^{\kappa \times n}$ and
nonnegative weights $w$ summing to $1$,
`(spectralRadius ℝ (Aᵀ * cimminoWeightMatrix A w * A)).toReal ≤ 1`. -/
theorem spectralRadius_toReal_cimminoWeightMatrix_le_one {κ n : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] (A : Matrix κ n ℝ) {w : κ → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    (spectralRadius ℝ (Aᵀ * cimminoWeightMatrix A w * A)).toReal ≤ 1 := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · have hsub : Aᵀ * cimminoWeightMatrix A w * A = 0 := Subsingleton.elim _ _
    rw [hsub, spectrum.spectralRadius_zero, ENNReal.toReal_zero]; exact zero_le_one
  · have hQ : (Aᵀ * cimminoWeightMatrix A w * A).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_cimminoWeightMatrix (A := A) hw0).conjTranspose_mul_mul_same A
    obtain ⟨i₀, hi₀⟩ := exists_eigenvalues_eq_spectralRadius_toReal hQ
    rw [← hi₀, hQ.isHermitian.eigenvalues_eq i₀]
    set v : EuclideanSpace ℝ n := hQ.isHermitian.eigenvectorBasis i₀
    have hv_norm : ∑ j, (v.ofLp j) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hQ.isHermitian.eigenvectorBasis.norm_eq_one i₀, one_pow]
    have hquad : RCLike.re (star v.ofLp ⬝ᵥ ((Aᵀ * cimminoWeightMatrix A w * A) *ᵥ v.ofLp)) =
        ∑ i, (w i / ∑ j, (A i j) ^ 2) * (∑ j, A i j * v.ofLp j) ^ 2 := by
      rw [RCLike.re_to_real, star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose, cimminoWeightMatrix_def]
      simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVec_diagonal]; simp only [mulVec, dotProduct]; ring
    rw [hquad, ← hw_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hrow : ∑ j, (A i j) ^ 2 = 0
    · rw [hrow, div_zero, zero_mul]; exact hw0 i
    · have hrow_pos : 0 < ∑ j, (A i j) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hrow)
      have hcs := sum_mul_sq_le_sum_sq_mul_sum_sq (A i) v.ofLp; rw [hv_norm, mul_one] at hcs
      exact (mul_le_mul_of_nonneg_left hcs (div_nonneg (hw0 i) hrow_pos.le)).trans_eq
        (div_mul_cancel₀ (w i) hrow_pos.ne')

/-- Explicit coordinate formula for `blockLinearOp` on a row-block $B$ equipped with Cimmino's
diagonal weight matrix. -/
theorem blockLinearOp_rowBlock_cimminoWeightMatrix_apply {m n : Type*} [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset m) (w : B → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ n) (j : n) :
    (blockLinearOp (rowBlockMatrix A B) (cimminoWeightMatrix (rowBlockMatrix A B) w)
        (rowBlockVec b B) lam x).ofLp j =
      x.ofLp j + lam * ∑ i : B, (w i / ∑ l, (A i.1 l) ^ 2) * (b i.1 - (A *ᵥ x.ofLp) i.1) *
        A i.1 j := by
  rw [blockLinearOp_apply]
  change x.ofLp j + lam * ((rowBlockMatrix A B)ᵀ *ᵥ (cimminoWeightMatrix (rowBlockMatrix A B) w *ᵥ
    (rowBlockVec b B - rowBlockMatrix A B *ᵥ x.ofLp))) j = _
  congr 2; rw [mulVec, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose_apply, cimminoWeightMatrix_def, mulVec_diagonal]
  simp only [rowBlockMatrix_apply, Pi.sub_apply, rowBlockVec_apply, rowBlockMatrix_mulVec]; ring

end CimminoWeightMatrix

section ConcreteCimminoWitness

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Overdetermined $3 \times 2$ linear system matrix with rows $(1, 0)$, $(0, 1)$, and $(1, 1)$. -/
def cimminoWitnessMatrix : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]

/-- Inhomogeneous right-hand side $b = (1, 1, 2)^T$ solved uniquely by $x^* = (1, 1)^T$. -/
def cimminoWitnessRhs : Fin 3 → ℝ := ![1, 1, 2]

/-- Two-block row partition of `Fin 3` into $B_0 = \{0, 2\}$ and $B_1 = \{1\}$. -/
def cimminoWitnessBlocks : Fin 2 → Finset (Fin 3) | 0 => {0, 2} | 1 => {1}

/-- Uniform positive Cimmino row weights on each block of `cimminoWitnessBlocks`. -/
noncomputable def cimminoWitnessRowWeights : ∀ i : Fin 2, cimminoWitnessBlocks i → ℝ
  | 0 => fun _ ↦ 1 / 2 | 1 => fun _ ↦ 1

/-- Two-string parallel schedule $I^0 = [0]$, $I^1 = [1]$ on `Fin 2`. -/
def cimminoWitnessSchedule : Fin 2 → List (Fin 2) | 0 => [0] | 1 => [1]

/-- Uniform positive string weights $\omega = (1/2, 1/2)$ on `Fin 2`. -/
noncomputable def cimminoWitnessStringWeights : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Initial vector $x_0 = (3, 3)^T \in \mathbb{R}^2$ outside the solution set $\{(1, 1)^T\}$. -/
def cimminoWitnessInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]

/-- Unit-relaxation Cimmino operator on `EuclideanSpace ℝ (Fin 2)` for block $i \in \{0, 1\}$. -/
noncomputable def cimminoWitnessBlockOp (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  blockLinearOp (rowBlockMatrix cimminoWitnessMatrix (cimminoWitnessBlocks i))
    (cimminoWeightMatrix (rowBlockMatrix cimminoWitnessMatrix (cimminoWitnessBlocks i))
      (cimminoWitnessRowWeights i))
    (rowBlockVec cimminoWitnessRhs (cimminoWitnessBlocks i)) 1 x

private lemma cimminoWitnessBlockOp_init :
    cimminoWitnessBlockOp 0 cimminoWitnessInit = WithLp.toLp 2 ![1, 2] ∧
      cimminoWitnessBlockOp 1 cimminoWitnessInit = WithLp.toLp 2 ![3, 1] := by
  refine ⟨?_, ?_⟩
  · ext j; change (cimminoWitnessBlockOp 0 cimminoWitnessInit).ofLp j = (![1, 2] : Fin 2 → ℝ) j
    rw [cimminoWitnessBlockOp, blockLinearOp_rowBlock_cimminoWeightMatrix_apply]
    let g : Fin 3 → ℝ := fun r ↦ ((1 / 2 : ℝ) / ∑ l, (cimminoWitnessMatrix r l) ^ 2) *
      (cimminoWitnessRhs r - (cimminoWitnessMatrix *ᵥ cimminoWitnessInit.ofLp) r) *
        cimminoWitnessMatrix r j
    rw [show (∑ i : cimminoWitnessBlocks 0,
        (cimminoWitnessRowWeights 0 i / ∑ l, (cimminoWitnessMatrix i.1 l) ^ 2) *
          (cimminoWitnessRhs i.1 - (cimminoWitnessMatrix *ᵥ cimminoWitnessInit.ofLp) i.1) *
          cimminoWitnessMatrix i.1 j) = ∑ r ∈ cimminoWitnessBlocks 0, g r from
      Finset.sum_coe_sort _ g]
    change cimminoWitnessInit.ofLp j + 1 * ∑ r ∈ ({0, 2} : Finset (Fin 3)), g r = (![1, 2] : _) j
    rw [Finset.sum_pair (by decide)]
    fin_cases j <;> simp [g, cimminoWitnessInit, cimminoWitnessMatrix, cimminoWitnessRhs, mulVec,
      dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext j; change (cimminoWitnessBlockOp 1 cimminoWitnessInit).ofLp j = (![3, 1] : Fin 2 → ℝ) j
    rw [cimminoWitnessBlockOp, blockLinearOp_rowBlock_cimminoWeightMatrix_apply]
    let g : Fin 3 → ℝ := fun r ↦ ((1 : ℝ) / ∑ l, (cimminoWitnessMatrix r l) ^ 2) *
      (cimminoWitnessRhs r - (cimminoWitnessMatrix *ᵥ cimminoWitnessInit.ofLp) r) *
        cimminoWitnessMatrix r j
    rw [show (∑ i : cimminoWitnessBlocks 1,
        (cimminoWitnessRowWeights 1 i / ∑ l, (cimminoWitnessMatrix i.1 l) ^ 2) *
          (cimminoWitnessRhs i.1 - (cimminoWitnessMatrix *ᵥ cimminoWitnessInit.ofLp) i.1) *
          cimminoWitnessMatrix i.1 j) = ∑ r ∈ cimminoWitnessBlocks 1, g r from
      Finset.sum_coe_sort _ g]
    change cimminoWitnessInit.ofLp j + 1 * ∑ r ∈ ({1} : Finset (Fin 3)), g r = (![3, 1] : _) j
    rw [Finset.sum_singleton]
    fin_cases j <;> simp [g, cimminoWitnessInit, cimminoWitnessMatrix, cimminoWitnessRhs, mulVec,
      dotProduct, Fin.sum_univ_two]

/-- At $x_0 = (3, 3)^T \in \mathbb{R}^2$, the Cimmino two-block, two-string linear system satisfies
$\sigma_{\max}(x_0) = 18 / 13 > 1$, witnessing strict extrapolation. -/
theorem one_lt_maxStepSize_cimminoWitness :
    maxStepSize cimminoWitnessStringWeights
        (fun t ↦ stringCompOp cimminoWitnessBlockOp (cimminoWitnessSchedule t))
        cimminoWitnessInit = 18 / 13 ∧
      1 < maxStepSize cimminoWitnessStringWeights
        (fun t ↦ stringCompOp cimminoWitnessBlockOp (cimminoWitnessSchedule t))
        cimminoWitnessInit := by
  let U := fun t ↦ stringCompOp cimminoWitnessBlockOp (cimminoWitnessSchedule t)
  have hU0 : U 0 cimminoWitnessInit = WithLp.toLp 2 ![1, 2] := cimminoWitnessBlockOp_init.1
  have hU1 : U 1 cimminoWitnessInit = WithLp.toLp 2 ![3, 1] := cimminoWitnessBlockOp_init.2
  have havg : weightedAvgOp cimminoWitnessStringWeights U cimminoWitnessInit =
      WithLp.toLp 2 ![2, 3 / 2] := by
    ext j; fin_cases j <;>
      simp [weightedAvgOp_apply, Fin.sum_univ_two, hU0, hU1, cimminoWitnessStringWeights] <;>
      norm_num
  have hnot_fix :
      cimminoWitnessInit ∉ Function.fixedPoints (weightedAvgOp cimminoWitnessStringWeights U) := by
    intro hmem
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0)
      (Function.mem_fixedPoints_iff.mp hmem)
    rw [havg] at heq; change (2 : ℝ) = 3 at heq; norm_num at heq
  have hnorm0 : ‖U 0 cimminoWitnessInit - cimminoWitnessInit‖ ^ 2 = 5 := by
    rw [norm_sq_fin2, hU0]; change ((1 : ℝ) - 3) ^ 2 + ((2 : ℝ) - 3) ^ 2 = 5; norm_num
  have hnorm1 : ‖U 1 cimminoWitnessInit - cimminoWitnessInit‖ ^ 2 = 4 := by
    rw [norm_sq_fin2, hU1]; change ((3 : ℝ) - 3) ^ 2 + ((1 : ℝ) - 3) ^ 2 = 4; norm_num
  have hnorm_avg : ‖weightedAvgOp cimminoWitnessStringWeights U cimminoWitnessInit -
      cimminoWitnessInit‖ ^ 2 = 13 / 4 := by
    rw [norm_sq_fin2, havg]; change ((2 : ℝ) - 3) ^ 2 + ((3 / 2 : ℝ) - 3) ^ 2 = 13 / 4; norm_num
  have hval : maxStepSize cimminoWitnessStringWeights U cimminoWitnessInit = 18 / 13 := by
    rw [maxStepSize_of_notMem_fixedPoints hnot_fix, Fin.sum_univ_two, hnorm0, hnorm1, hnorm_avg]
    norm_num [cimminoWitnessStringWeights]
  exact ⟨hval, by linarith⟩

/-- Joint non-vacuity and convergence theorem: the two-block, two-string inhomogeneous Cimmino
system on `EuclideanSpace ℝ (Fin 2)` satisfies every hypothesis of
`existsUnique_tendsto_rowBlock_stringAvg_of_ne_zero` and converges in norm and weakly to
$x^* = (1, 1)^T$. -/
theorem existsUnique_tendsto_cimminoWitness :
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      cimminoWitnessMatrix *ᵥ xStar.ofLp = cimminoWitnessRhs ∧
      xStar = WithLp.toLp 2 ![1, 1] ∧
      Tendsto (blockLinearStringIter
          (fun i ↦ rowBlockMatrix cimminoWitnessMatrix (cimminoWitnessBlocks i))
          (fun i ↦ cimminoWeightMatrix
            (rowBlockMatrix cimminoWitnessMatrix (cimminoWitnessBlocks i))
            (cimminoWitnessRowWeights i))
          (fun i ↦ rowBlockVec cimminoWitnessRhs (cimminoWitnessBlocks i))
          (fun _ ↦ 1) cimminoWitnessSchedule cimminoWitnessStringWeights
          (fun _ ↦ (1 / 2 : ℝ)) cimminoWitnessInit) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))
        (blockLinearStringIter
          (fun i ↦ rowBlockMatrix cimminoWitnessMatrix (cimminoWitnessBlocks i))
          (fun i ↦ cimminoWeightMatrix
            (rowBlockMatrix cimminoWitnessMatrix (cimminoWitnessBlocks i))
            (cimminoWitnessRowWeights i))
          (fun i ↦ rowBlockVec cimminoWitnessRhs (cimminoWitnessBlocks i))
          (fun _ ↦ 1) cimminoWitnessSchedule cimminoWitnessStringWeights
          (fun _ ↦ (1 / 2 : ℝ)) cimminoWitnessInit k))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) xStar)) := by
  let B := cimminoWitnessBlocks; let w := cimminoWitnessRowWeights
  have hrows_ne : ∀ (i : Fin 2) (r : B i), rowBlockMatrix cimminoWitnessMatrix (B i) r ≠ 0 := by
    intro i ⟨r, _⟩ hzero
    fin_cases r <;> [have h := congrFun hzero 0; have h := congrFun hzero 1;
      have h := congrFun hzero 0] <;> simp [rowBlockMatrix_apply, cimminoWitnessMatrix] at h
  have hM : ∀ i : Fin 2, (cimminoWeightMatrix (rowBlockMatrix cimminoWitnessMatrix (B i))
      (w i)).PosDef := fun i ↦
    posDef_cimminoWeightMatrix (fun _ ↦ by fin_cases i <;> norm_num [w, cimminoWitnessRowWeights])
      (hrows_ne i)
  have hA_ne : ∀ i : Fin 2, rowBlockMatrix cimminoWitnessMatrix (B i) ≠ 0 := fun i hzero ↦ by
    fin_cases i
    · exact hrows_ne 0 ⟨0, by decide⟩ (congrFun hzero ⟨0, by decide⟩)
    · exact hrows_ne 1 ⟨1, by decide⟩ (congrFun hzero ⟨1, by decide⟩)
  have hlam_hi : ∀ i : Fin 2, (1 : ℝ) ≤ (2 - (1 / 2 : ℝ)) /
      (spectralRadius ℝ ((rowBlockMatrix cimminoWitnessMatrix (B i))ᵀ *
        cimminoWeightMatrix (rowBlockMatrix cimminoWitnessMatrix (B i)) (w i) *
        rowBlockMatrix cimminoWitnessMatrix (B i))).toReal := fun i ↦ by
    have hρ_pos := (spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff (hM i)
      (rowBlockMatrix cimminoWitnessMatrix (B i))).mpr (hA_ne i)
    have hw_sum : ∑ r : B i, w i r = 1 := by
      fin_cases i <;> norm_num [B, w, cimminoWitnessRowWeights, cimminoWitnessBlocks]
    have hρ_le := spectralRadius_toReal_cimminoWeightMatrix_le_one
      (rowBlockMatrix cimminoWitnessMatrix (B i))
      (fun _ ↦ by fin_cases i <;> norm_num [w, cimminoWitnessRowWeights]) hw_sum
    rw [le_div_iff₀ hρ_pos]; linarith
  have hsol_one : cimminoWitnessMatrix *ᵥ (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)).ofLp =
      cimminoWitnessRhs := by
    ext r; fin_cases r <;>
      simp [cimminoWitnessMatrix, cimminoWitnessRhs, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  obtain ⟨xStar, ⟨hx_sol, hx_norm, hx_weak⟩, _⟩ :=
    existsUnique_tendsto_rowBlock_stringAvg_of_ne_zero (strings := cimminoWitnessSchedule)
      (ω := cimminoWitnessStringWeights) (lam_blk := fun _ ↦ 1) (lam_iter := fun _ ↦ (1 / 2 : ℝ))
      (fun r ↦ by fin_cases r <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨0,
        by decide⟩])
      (fun i ↦ ⟨i, by fin_cases i <;> simp [cimminoWitnessSchedule]⟩)
      (fun _ ↦ by norm_num [cimminoWitnessStringWeights])
      (by rw [Fin.sum_univ_two]; norm_num [cimminoWitnessStringWeights])
      hM hA_ne ⟨WithLp.toLp 2 ![1, 1], hsol_one⟩ (ε_blk := 1 / 2) (by norm_num)
      (fun _ ↦ by norm_num) hlam_hi (ε_rel := 1 / 4) ⟨by norm_num, by norm_num⟩
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) cimminoWitnessInit
  have hx_eq : xStar = WithLp.toLp 2 ![1, 1] := by
    have h0 := congrFun hx_sol 0; have h1 := congrFun hx_sol 1
    simp only [cimminoWitnessMatrix, cimminoWitnessRhs, mulVec, dotProduct, Fin.sum_univ_two,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext j; fin_cases j <;> [change xStar.ofLp 0 = 1; change xStar.ofLp 1 = 1] <;> linarith
  exact ⟨xStar, ⟨hx_sol, hx_eq, hx_norm, hx_weak⟩, fun y ⟨_, hy_eq, _, _⟩ ↦ hy_eq.trans hx_eq.symm⟩

end ConcreteCimminoWitness

end Papers.arxiv_2104_14832
