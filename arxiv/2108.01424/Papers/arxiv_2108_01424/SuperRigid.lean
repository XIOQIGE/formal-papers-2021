module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otmane Benchiheb, Fatimaezzahra Sadek,
   Mohamed Amouch, "On super-rigid and uniformly super-rigid operators", arXiv:2108.01424,
   https://arxiv.org/abs/2108.01424. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GeneralizedFrame.Shift
public import PaperLib.Dynamics.LinearDynamics.Cyclicity
public import PaperLib.Dynamics.LinearDynamics.Rigidity.Defs
public import PaperLib.Dynamics.LinearDynamics.Rigidity.Basic
public import PaperLib.Dynamics.LinearDynamics.Rigidity.Diagonal
public import TauCeti.Analysis.Normed.Module.Complexification

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Super-Rigid Operators (`arXiv:2108.01424v1`, Section 2a)

Formalization of the first half of Section 2 of *On super-rigid and uniformly super-rigid
operators* by Otmane Benchiheb, Fatimaezzahra Sadek, and Mohamed Amouch (`arXiv:2108.01424v1`,
submitted 2021-08-03; `main.tex` lines 275–397), built on
`PaperLib.Dynamics.LinearDynamics.Rigidity.{Defs,Basic,Diagonal}`,
`PaperLib.Dynamics.LinearDynamics.Cyclicity`, and
`PaperLib.Analysis.GeneralizedFrame.Shift`.

## Main declarations

- **Definition & basic API (`main.tex:278–282, 305–306`)**:
  `Papers.arxiv_2108_01424.IsSuperRigid`,
  `Papers.arxiv_2108_01424.isSuperRigid_def`,
  `Papers.arxiv_2108_01424.isSuperRigid_iff`,
  `Papers.arxiv_2108_01424.IsSuperRigid.exists_strictMono_pos`,
  `Papers.arxiv_2108_01424.IsSuperRigid.isSuperRecurrentVector`,
  `Papers.arxiv_2108_01424.IsSuperRigid.isSuperRecurrent`,
  `Papers.arxiv_2108_01424.IsSuperRigid.complexify`.
- **Permanence properties (`main.tex:336–397`)**:
  `Papers.arxiv_2108_01424.superRigid_iff_of_similar`,
  `Papers.arxiv_2108_01424.isSuperRigid_of_pow`,
  `Papers.arxiv_2108_01424.IsSuperRigid.pow_of_bdd`,
  `Papers.arxiv_2108_01424.IsSuperRigid.pow`,
  `Papers.arxiv_2108_01424.superRigid_pow_iff`,
  `Papers.arxiv_2108_01424.superRigid_iff_forall_pow`,
  `Papers.arxiv_2108_01424.superRigid_iff_smul`.
- **Diagonal operators on $\ell^p(\mathbb{N}, \mathbb{C})$ (`main.tex:285–295`)**:
  `Papers.arxiv_2108_01424.isSuperRigid_diagonalCLM_of_norm_eq`,
  `Papers.arxiv_2108_01424.lpDiagOp`,
  `Papers.arxiv_2108_01424.lpDiagOp_def`,
  `Papers.arxiv_2108_01424.lpDiagOp_apply`,
  `Papers.arxiv_2108_01424.isSuperRigid_lpDiagOp`,
  `Papers.arxiv_2108_01424.isRecurrentCLM_lpDiagOp_iff`,
  `Papers.arxiv_2108_01424.isRigidCLM_lpDiagOp_iff`.
- **Hierarchy & counterexamples (`main.tex:297–332`)**:
  `Papers.arxiv_2108_01424.isRigidCLM_implies_isSuperRigid`,
  `Papers.arxiv_2108_01424.exists_isSuperRigid_not_isRigidCLM`,
  `Papers.arxiv_2108_01424.isSuperRigid_not_isRigidCLM_complex`,
  `Papers.arxiv_2108_01424.lpDiagOp_negOne_isRecurrent_and_not_const_one`,
  `Papers.arxiv_2108_01424.isSuperRecurrent_of_isSuperRigid`,
  `Papers.arxiv_2108_01424.sectionTwoDiagramSeparations`.
- **Weighted backward shifts on $\ell^2(\mathbb{N}, \mathbb{K})$ (`main.tex:309–315`)**:
  `Papers.arxiv_2108_01424.weightedBackwardShift`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_def`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_apply`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_single_zero`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_single_succ`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_single_one_ne_zero`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_sq_single_one`,
  `Papers.arxiv_2108_01424.isSupercyclic_weightedBackwardShift`,
  `Papers.arxiv_2108_01424.isSuperRecurrent_weightedBackwardShift`,
  `Papers.arxiv_2108_01424.not_isSuperRigid_weightedBackwardShift`,
  `Papers.arxiv_2108_01424.isSuperRecurrent_weightedBackwardShift_ofReal`.

## Source correspondence

Corresponds to the first half of Section 2 of `main.tex`
(`arXiv:2108.01424v1`, lines 275–397):

- Definition (`main.tex:278–282`): `Papers.arxiv_2108_01424.IsSuperRigid`,
  `Papers.arxiv_2108_01424.isSuperRigid_def`,
  `Papers.arxiv_2108_01424.isSuperRigid_iff`,
  `Papers.arxiv_2108_01424.IsSuperRigid.exists_strictMono_pos`.
- Example `` (`main.tex:285–295`):
  `Papers.arxiv_2108_01424.isSuperRigid_diagonalCLM_of_norm_eq`,
  `Papers.arxiv_2108_01424.lpDiagOp`,
  `Papers.arxiv_2108_01424.lpDiagOp_apply`,
  `Papers.arxiv_2108_01424.isSuperRigid_lpDiagOp`,
  `Papers.arxiv_2108_01424.isRecurrentCLM_lpDiagOp_iff`,
  `Papers.arxiv_2108_01424.isRigidCLM_lpDiagOp_iff`.
- Remark `` (`main.tex:297–303`):
  `Papers.arxiv_2108_01424.isRigidCLM_implies_isSuperRigid`,
  `Papers.arxiv_2108_01424.exists_isSuperRigid_not_isRigidCLM`,
  `Papers.arxiv_2108_01424.isSuperRigid_not_isRigidCLM_complex`,
  `Papers.arxiv_2108_01424.lpDiagOp_negOne_isRecurrent_and_not_const_one`.
- Implication (`main.tex:305–306`): `Papers.arxiv_2108_01424.isSuperRecurrent_of_isSuperRigid`,
  `Papers.arxiv_2108_01424.IsSuperRigid.isSuperRecurrent`.
- Example `` (`main.tex:309–315`):
  `Papers.arxiv_2108_01424.weightedBackwardShift`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_apply`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_single_zero`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_single_succ`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_single_one_ne_zero`,
  `Papers.arxiv_2108_01424.weightedBackwardShift_sq_single_one`,
  `Papers.arxiv_2108_01424.isSupercyclic_weightedBackwardShift`,
  `Papers.arxiv_2108_01424.isSuperRecurrent_weightedBackwardShift`,
  `Papers.arxiv_2108_01424.not_isSuperRigid_weightedBackwardShift`,
  `Papers.arxiv_2108_01424.isSuperRecurrent_weightedBackwardShift_ofReal`.
- Section 2 diagram (`main.tex:317–332`): `Papers.arxiv_2108_01424.sectionTwoDiagramSeparations`.
- Similarity proposition (`main.tex:336–340`):
  `Papers.arxiv_2108_01424.superRigid_iff_of_similar`.
- Powers theorem (`main.tex:354–361`): `Papers.arxiv_2108_01424.IsSuperRigid.pow`,
  `Papers.arxiv_2108_01424.isSuperRigid_of_pow`,
  `Papers.arxiv_2108_01424.superRigid_pow_iff`,
  `Papers.arxiv_2108_01424.superRigid_iff_forall_pow`.
- Lemma `` (`main.tex:384–387`): `Papers.arxiv_2108_01424.superRigid_iff_smul`.

## Formalization notes

1. Statement discrepancy at `main.tex:298` (`arXiv:2108.01424v1`, Remark ``): the
   source text asserts that "super-rigidity implies rigidity, but the converse does not hold in
   general." The implication is reversed: rigidity implies super-rigidity
   (`isRigidCLM_implies_isSuperRigid`), while `2 • id` (and `lpDiagOp` at radius `2`) is
   super-rigid without being rigid (`exists_isSuperRigid_not_isRigidCLM`,
   `isSuperRigid_not_isRigidCLM_complex`).
2. Statement discrepancy at `main.tex:301` (`arXiv:2108.01424v1`, Remark ``): the
   source text asserts that the diagonal operator of Example `` is recurrent if and only
   if $\lambda_k = 1$ for all $k$. In fact, any unimodular diagonal operator ($\|\lambda_k\| = 1$
   for all $k$) is rigid and hence recurrent, as witnessed by $\lambda_k = -1$
   (`lpDiagOp_negOne_isRecurrent_and_not_const_one`).
3. Indexing discrepancy at `main.tex:314` (`arXiv:2108.01424v1`, Example ``): the
   source text writes "$B_{\mathbf{w}}(e_1) = 0$" after defining $B_{\mathbf{w}}(e_0) = 0$ and
   $B_{\mathbf{w}}(e_n) = \omega_n e_{n-1}$ for $n \ge 1$. Under this definition
   $B_{\mathbf{w}}(e_0) = 0$, $B_{\mathbf{w}}(e_1) = w_1 e_0 \ne 0$ when $w_1 \ne 0$, and
   $B_{\mathbf{w}}^2(e_1) = 0$ (`weightedBackwardShift_single_zero`,
   `weightedBackwardShift_single_one_ne_zero`, `weightedBackwardShift_sq_single_one`), both
   of which preclude super-rigidity (`not_isSuperRigid_weightedBackwardShift`).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2108_01424

open Dynamics

section SuperRigidDefinition

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- Section 2 Definition (`main.tex:278–282`): a continuous linear operator
$T : X \to_L[\mathbb{K}] X$ on a topological $\mathbb{K}$-module is super-rigid if there exist a
strictly increasing sequence $n : \mathbb{N} \to \mathbb{N}$ and scalars
$c : \mathbb{N} \to \mathbb{K}$ such that $c_k \cdot (T^{n_k})(x) \to x$ for every $x \in X$. -/
def IsSuperRigid (T : X →L[𝕜] X) : Prop :=
  ∃ (n : ℕ → ℕ) (c : ℕ → 𝕜),
    StrictMono n ∧ ∀ x : X, Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x)

/-- Definitional equality for `Papers.arxiv_2108_01424.IsSuperRigid`. -/
lemma isSuperRigid_def (T : X →L[𝕜] X) :
    IsSuperRigid T =
      (∃ (n : ℕ → ℕ) (c : ℕ → 𝕜),
        StrictMono n ∧ ∀ x : X, Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x)) :=
  rfl

/-- Equivalence characterizing `Papers.arxiv_2108_01424.IsSuperRigid`. -/
@[simp, grind =]
lemma isSuperRigid_iff {T : X →L[𝕜] X} :
    IsSuperRigid T ↔
      ∃ (n : ℕ → ℕ) (c : ℕ → 𝕜),
        StrictMono n ∧ ∀ x : X, Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x) :=
  Iff.rfl

private lemma strictMono_shift_one {n : ℕ → ℕ} (hn : StrictMono n) :
    StrictMono (fun k ↦ n (k + 1)) ∧ ∀ k : ℕ, 1 ≤ n (k + 1) :=
  ⟨hn.comp (fun _ _ h ↦ Nat.add_lt_add_right h 1),
    fun k ↦ Nat.succ_le_of_lt ((Nat.zero_le (n 0)).trans_lt (hn (Nat.succ_pos k)))⟩

/-- Any super-rigid continuous linear operator admits witnessing sequences with strictly positive
exponents $n_k \ge 1$. -/
theorem IsSuperRigid.exists_strictMono_pos {T : X →L[𝕜] X} (hT : IsSuperRigid T) :
    ∃ (n : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
      ∀ x : X, Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x) := by
  obtain ⟨n, c, hn, hlim⟩ := isSuperRigid_iff.mp hT
  obtain ⟨hm, hpos⟩ := strictMono_shift_one hn
  exact ⟨fun k ↦ n (k + 1), fun k ↦ c (k + 1), hm, hpos,
    fun x ↦ (hlim x).comp (Filter.tendsto_add_atTop_nat 1)⟩

/-- Every vector $x \in X$ is super-recurrent for $T$ whenever $T$ is super-rigid. -/
theorem IsSuperRigid.isSuperRecurrentVector {T : X →L[𝕜] X} (hT : IsSuperRigid T) (x : X) :
    IsSuperRecurrentVector T x := by
  obtain ⟨n, c, hn, hlim⟩ := isSuperRigid_iff.mp hT
  exact isSuperRecurrentVector_iff.mpr ⟨n, c, hn, hlim x⟩

/-- Every super-rigid continuous linear operator is super-recurrent (`main.tex:305–306`). -/
theorem IsSuperRigid.isSuperRecurrent {T : X →L[𝕜] X} (hT : IsSuperRigid T) :
    IsSuperRecurrent T := by
  obtain ⟨n, c, _, hpos, hlim⟩ := hT.exists_strictMono_pos
  rw [isSuperRecurrent_iff_exists]
  intro U hU ⟨x, hxU⟩
  obtain ⟨k, hk⟩ := ((hlim x).eventually (hU.mem_nhds hxU)).exists
  exact ⟨c k, n k, hpos k, x, hxU, hk⟩

end SuperRigidDefinition

section Permanence

section ConjugacyAndScaling

private lemma conjugate_symm_local {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (y : Y) :
    T (e.symm y) = e.symm (S y) := by
  apply e.injective
  rw [← hconj, e.apply_symm_apply, e.apply_symm_apply]

private lemma conjugate_pow_apply_local {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (n : ℕ) (x : X) :
    (S ^ n) (e x) = e ((T ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih, hconj]

private lemma conjugate_symm_pow_apply_local {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (n : ℕ) (y : Y) :
    (S ^ n) y = e ((T ^ n) (e.symm y)) := by
  simpa only [e.apply_symm_apply] using conjugate_pow_apply_local hconj n (e.symm y)

private lemma isSuperRigid_of_conjugate {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (hT : IsSuperRigid T) :
    IsSuperRigid S := by
  obtain ⟨n, c, hn, hlim⟩ := isSuperRigid_iff.mp hT
  refine isSuperRigid_iff.mpr ⟨n, c, hn, fun y ↦ ?_⟩
  have hcont : Filter.Tendsto (fun k ↦ e (c k • (T ^ n k) (e.symm y))) Filter.atTop
      (nhds (e (e.symm y))) :=
    e.continuous.continuousAt.tendsto.comp (hlim (e.symm y))
  rw [e.apply_symm_apply] at hcont
  refine hcont.congr fun k ↦ ?_
  rw [e.map_smul, ← conjugate_symm_pow_apply_local hconj]

/-- Similarity (topological linear conjugacy) preserves super-rigidity (`main.tex:336–340`). -/
theorem superRigid_iff_of_similar {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : S ∘L (e : X →L[𝕜] Y) = (e : X →L[𝕜] Y) ∘L T) :
    IsSuperRigid T ↔ IsSuperRigid S := by
  have hpt : ∀ x : X, S (e x) = e (T x) := clm_conjugate_comp_iff.mp hconj
  exact ⟨isSuperRigid_of_conjugate hpt, isSuperRigid_of_conjugate (conjugate_symm_local hpt)⟩

private lemma smul_clm_pow_apply_local {𝕜 X : Type*} [Field 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousConstSMul 𝕜 X]
    (c : 𝕜) (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    ((c • T) ^ n) x = c ^ n • (T ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    conv_rhs => rw [pow_succ', pow_succ', mul_apply_eq_comp]
    rw [ih, smul_apply, map_smul, smul_smul]

private lemma inv_smul_cancel_clm_local {𝕜 X : Type*} [Field 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousConstSMul 𝕜 X]
    {c : 𝕜} (hc : c ≠ 0) (T : X →L[𝕜] X) :
    c⁻¹ • (c • T) = T := by
  ext x
  simp [inv_smul_smul₀ hc]

private lemma isSuperRigid_of_smul {𝕜 X : Type*} [Field 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousConstSMul 𝕜 X]
    {T : X →L[𝕜] X} {c : 𝕜} (hc : c ≠ 0) (hT : IsSuperRigid T) :
    IsSuperRigid (c • T) := by
  obtain ⟨n, a, hn, hlim⟩ := isSuperRigid_iff.mp hT
  refine isSuperRigid_iff.mpr ⟨n, fun k ↦ a k * (c ^ n k)⁻¹, hn, fun x ↦ ?_⟩
  refine (hlim x).congr fun k ↦ ?_
  rw [smul_clm_pow_apply_local, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero (n k) hc),
    mul_one]

/-- Lemma `` (`main.tex:384–387`): nonzero scalar scaling preserves super-rigidity:
for $c \ne 0$, $T$ is super-rigid if and only if $c \cdot T$ is super-rigid. -/
theorem superRigid_iff_smul {𝕜 X : Type*} [Field 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousConstSMul 𝕜 X] {T : X →L[𝕜] X} {c : 𝕜} (hc : c ≠ 0) :
    IsSuperRigid T ↔ IsSuperRigid (c • T) :=
  ⟨isSuperRigid_of_smul hc,
    fun h ↦ inv_smul_cancel_clm_local hc T ▸ isSuperRigid_of_smul (inv_ne_zero hc) h⟩

end ConjugacyAndScaling

section PowersAndComplexify

/-- Super-rigidity transfers from a real seminormed operator $T$ to its complexification
`T.complexify`. -/
theorem IsSuperRigid.complexify {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X →L[ℝ] X} (hT : IsSuperRigid T) :
    IsSuperRigid T.complexify := by
  obtain ⟨n, c, hn, hlim⟩ := isSuperRigid_iff.mp hT
  refine isSuperRigid_iff.mpr ⟨n, fun k ↦ (c k : ℂ), hn, fun z ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hre : Filter.Tendsto (fun k ↦ ‖c k • (T ^ n k) z.re - z.re‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hlim z.re)
  have him : Filter.Tendsto (fun k ↦ ‖c k • (T ^ n k) z.im - z.im‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hlim z.im)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hre.add him)
  refine (TauCeti.Complexification.norm_le_norm_re_add_norm_im _).trans_eq ?_
  simp [← ContinuousLinearMap.complexify_pow]

/-- If $T^p$ is super-rigid for some $p \ge 1$, then $T$ is super-rigid. -/
theorem isSuperRigid_of_pow {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} {p : ℕ} (hp : 1 ≤ p) (hTp : IsSuperRigid (T ^ p)) :
    IsSuperRigid T := by
  obtain ⟨m, c, hm, hlim⟩ := isSuperRigid_iff.mp hTp
  have hmul : StrictMono (fun k ↦ p * m k) := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (hm h) hp
  refine isSuperRigid_iff.mpr ⟨fun k ↦ p * m k, c, hmul, fun x ↦ ?_⟩
  simpa only [← pow_mul] using hlim x

private lemma clm_pow_sub_one_apply_sr {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (A : X →L[𝕜] X) (p : ℕ) (x : X) :
    (A ^ p) x - x = ∑ i ∈ Finset.range p, (A ^ i) (A x - x) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [pow_succ, mul_apply_eq_comp, map_sub]
    abel

private lemma opNorm_pow_le_of_le_sr {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {A : X →L[𝕜] X} {M : ℝ} (hM : 1 ≤ M)
    (hA : ‖A‖ ≤ M) (i : ℕ) : ‖A ^ i‖ ≤ M ^ i := by
  induction i with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ i ih =>
    rw [pow_succ, pow_succ]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ih hA (norm_nonneg _) (pow_nonneg (zero_le_one.trans hM) i)

/-- If $T$ has super-rigid sequences $(n_k, c_k)$ such that `c k • T ^ n k` is uniformly bounded
in operator norm, then $T^p$ is super-rigid for every $p \in \mathbb{N}$ (without requiring
completeness of $X$). -/
theorem IsSuperRigid.pow_of_bdd {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {n : ℕ → ℕ} {c : ℕ → 𝕜}
    (hn : StrictMono n)
    (hlim : ∀ x : X, Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x))
    (hbdd : ∃ C : ℝ, ∀ k : ℕ, ‖c k • T ^ n k‖ ≤ C) (p : ℕ) :
    IsSuperRigid (T ^ p) := by
  refine isSuperRigid_iff.mpr ⟨n, fun k ↦ (c k) ^ p, hn, fun x ↦ ?_⟩
  let A : ℕ → X →L[𝕜] X := fun k ↦ c k • T ^ n k
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hMA : ∀ k : ℕ, ‖A k‖ ≤ M := fun k ↦ (hC k).trans (le_max_left C 1)
  have hp_lim : Filter.Tendsto (fun k ↦ ((A k) ^ p) x) Filter.atTop (nhds x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hx : Filter.Tendsto (fun k ↦ ‖A k x - x‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hlim x)
    have hbound : Filter.Tendsto (fun k ↦ ((p : ℝ) * M ^ p) * ‖A k x - x‖)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hx.const_mul ((p : ℝ) * M ^ p)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
    rw [clm_pow_sub_one_apply_sr]
    calc
      ‖∑ i ∈ Finset.range p, ((A k) ^ i) (A k x - x)‖
        ≤ ∑ i ∈ Finset.range p, ‖((A k) ^ i) (A k x - x)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range p, M ^ p * ‖A k x - x‖ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < p := Finset.mem_range.mp hi
          refine ((A k ^ i).le_opNorm _).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (opNorm_pow_le_of_le_sr hM1 (hMA k) i).trans (pow_le_pow_right₀ hM1 hi_lt.le)
      _ = ((p : ℝ) * M ^ p) * ‖A k x - x‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  refine hp_lim.congr fun k ↦ ?_
  dsimp only [A]
  rw [smul_pow, ← pow_mul, mul_comm (n k) p, pow_mul]
  rfl

private lemma exists_opNorm_le_of_tendsto_sr {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {A : ℕ → X →L[𝕜] X}
    (hlim : ∀ x : X, Filter.Tendsto (fun k ↦ A k x) Filter.atTop (nhds x)) :
    ∃ C : ℝ, ∀ k : ℕ, ‖A k‖ ≤ C := by
  refine banach_steinhaus fun x ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hlim x).norm) 1 zero_lt_one
  refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k ↦ max ‖A k x‖ (‖x‖ + 1)), fun k ↦ ?_⟩
  rcases le_or_gt N k with hk | hk
  · have hle : ‖A k x‖ ≤ ‖x‖ + 1 := by
      have hdist := (hN k hk).le
      rw [Real.dist_eq] at hdist
      linarith [(abs_le.mp hdist).2]
    exact hle.trans ((le_max_right _ _).trans (Finset.le_sup' (fun j ↦ max ‖A j x‖ (‖x‖ + 1))
      (Finset.mem_range.mpr (Nat.succ_pos N))))
  · exact (le_max_left _ _).trans (Finset.le_sup' (fun j ↦ max ‖A j x‖ (‖x‖ + 1))
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))

/-- On a Banach space $X$, every power $T^p$ ($p \in \mathbb{N}$) of a super-rigid continuous
linear operator $T$ is super-rigid (via Banach–Steinhaus uniform boundedness, `main.tex:362–377`).
-/
theorem IsSuperRigid.pow {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : IsSuperRigid T) (p : ℕ) :
    IsSuperRigid (T ^ p) := by
  obtain ⟨n, c, hn, hlim⟩ := isSuperRigid_iff.mp hT
  exact IsSuperRigid.pow_of_bdd hn hlim
    (exists_opNorm_le_of_tendsto_sr (A := fun k ↦ c k • T ^ n k) hlim) p

/-- On a Banach space $X$, for any fixed integer $p \ge 1$, an operator $T$ is super-rigid if
and only if $T^p$ is super-rigid (`main.tex:359–377`). -/
theorem superRigid_pow_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {p : ℕ} (hp : 1 ≤ p) (T : X →L[𝕜] X) :
    IsSuperRigid T ↔ IsSuperRigid (T ^ p) :=
  ⟨fun hT ↦ hT.pow p, isSuperRigid_of_pow hp⟩

/-- On a Banach space $X$, an operator $T$ is super-rigid if and only if $T^p$ is super-rigid
for all $p \ge 2$ (`main.tex:359–361`). -/
theorem superRigid_iff_forall_pow {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (T : X →L[𝕜] X) :
    IsSuperRigid T ↔ ∀ p : ℕ, 2 ≤ p → IsSuperRigid (T ^ p) :=
  ⟨fun hT p _ ↦ hT.pow p,
    fun h ↦ isSuperRigid_of_pow (by decide : 1 ≤ 2) (h 2 le_rfl)⟩

end PowersAndComplexify

end Permanence

section ZeroEigenvalueObstruction

private lemma clm_pow_apply_of_hasEigenvector_local {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {μ : 𝕜} {v : X}
    (hv : Module.End.HasEigenvector T.toLinearMap μ v) (m : ℕ) : (T ^ m) v = μ ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, show T v = μ • v from hv.apply_eq_smul,
      smul_smul, ← pow_succ]

/-- If $(n_k, c_k)$ witnesses super-rigidity of $T$ and $\mu$ is an eigenvalue of $T$, then
$\|c_k\| \cdot \|\mu\|^{n_k} \to 1$. -/
theorem IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    {n : ℕ → ℕ} {c : ℕ → 𝕜}
    (hlim : ∀ x : X, Filter.Tendsto (fun k ↦ c k • (T ^ n k) x) Filter.atTop (nhds x))
    {μ : 𝕜} (hμ : Module.End.HasEigenvalue T.toLinearMap μ) :
    Filter.Tendsto (fun k ↦ ‖c k‖ * ‖μ‖ ^ n k) Filter.atTop (nhds 1) := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_lim : Filter.Tendsto (fun k ↦ (c k * μ ^ n k) • v) Filter.atTop (nhds v) :=
    (hlim v).congr fun k ↦ by rw [clm_pow_apply_of_hasEigenvector_local hv (n k), smul_smul]
  have hnorm : Filter.Tendsto (fun k ↦ (‖c k‖ * ‖μ‖ ^ n k) * ‖v‖) Filter.atTop (nhds ‖v‖) :=
    hv_lim.norm.congr fun k ↦ by rw [norm_smul, norm_mul, norm_pow]
  have hdiv := hnorm.div_const ‖v‖
  simpa only [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hv.2),
    div_self (norm_ne_zero_iff.mpr hv.2)] using hdiv

/-- A super-rigid continuous linear operator cannot have $0$ as an eigenvalue. -/
theorem IsSuperRigid.not_hasEigenvalue_zero {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} (hT : IsSuperRigid T) :
    ¬ Module.End.HasEigenvalue T.toLinearMap 0 := by
  intro h0
  obtain ⟨n, c, _, hpos, hlim⟩ := hT.exists_strictMono_pos
  have h1 := IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue hlim h0
  have hzero : Filter.Tendsto (fun k ↦ ‖c k‖ * ‖(0 : 𝕜)‖ ^ n k) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr fun k ↦ by
      have hnk : n k ≠ 0 := (Nat.zero_lt_one.trans_le (hpos k)).ne'
      simp [zero_pow hnk]
  exact zero_ne_one (tendsto_nhds_unique hzero h1)

end ZeroEigenvalueObstruction

section DiagonalExample

/-- Every rigid operator is super-rigid (taking constant scalar sequence $1$). -/
theorem isRigidCLM_implies_isSuperRigid {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} (hT : IsRigidCLM T) :
    IsSuperRigid T := by
  obtain ⟨n, hn, hlim⟩ := isRigidCLM_iff.mp hT
  exact isSuperRigid_iff.mpr ⟨n, fun _ ↦ 1, hn, fun x ↦ by simpa only [one_smul] using hlim x⟩

/-- Every super-rigid continuous linear operator is super-recurrent (`main.tex:305–306`). -/
theorem isSuperRecurrent_of_isSuperRigid {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} (hT : IsSuperRigid T) :
    IsSuperRecurrent T :=
  hT.isSuperRecurrent

/-- For a countable index type $\iota$ and $1 \le p < \infty$, every constant-modulus diagonal
operator `lp.diagonalCLM d` (`∀ i, ‖d i‖ = R` with $R > 0$) on $\ell^p(\iota, \mathbb{C})$ is
super-rigid. -/
theorem isSuperRigid_diagonalCLM_of_norm_eq {ι : Type*} [Countable ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {d : ℓ^∞(ι, ℂ)} {R : ℝ} (hR : 0 < R)
    (hd : ∀ i : ι, ‖d i‖ = R) :
    IsSuperRigid (lp.diagonalCLM (p := p) d) := by
  have hR_ne : (R⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
  have hd₁ : ∀ i : ι, ‖((R⁻¹ : ℂ) • d) i‖ = 1 := fun i ↦ by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hR.le, hd i, inv_mul_cancel₀ hR.ne']
  have hrig : IsRigidCLM (lp.diagonalCLM (p := p) ((R⁻¹ : ℂ) • d)) :=
    lp.isRigidCLM_diagonalCLM_of_norm_eq_one hp hd₁
  rw [lp.diagonalCLM_smul] at hrig
  exact (superRigid_iff_smul hR_ne).mpr (isRigidCLM_implies_isSuperRigid hrig)

/-- Constant-modulus diagonal multiplication operator on $\ell^p(\mathbb{N}, \mathbb{C})$ for
$1 \le p \le \infty$ (in particular $1 < p < \infty$), sending $x$ to
$(\lambda_k x_k)_{k \in \mathbb{N}}$ where $\|\lambda_k\| = R$ for all $k \in \mathbb{N}$. -/
noncomputable def lpDiagOp {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ} (lam : ℕ → ℂ)
    (hlam : ∀ k, ‖lam k‖ = R) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  lp.diagonalCLM (p := p) ⟨lam, memℓp_infty ⟨R, fun _ ⟨k, hk⟩ ↦ hk ▸ (hlam k).le⟩⟩

/-- Definitional equality for `Papers.arxiv_2108_01424.lpDiagOp`. -/
lemma lpDiagOp_def {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ} (lam : ℕ → ℂ) (hlam : ∀ k, ‖lam k‖ = R) :
    lpDiagOp (p := p) lam hlam =
      lp.diagonalCLM (p := p)
        ⟨lam, memℓp_infty ⟨R, fun _ ⟨k, hk⟩ ↦ hk ▸ (hlam k).le⟩⟩ :=
  rfl

/-- Coordinate action of `Papers.arxiv_2108_01424.lpDiagOp`. -/
@[simp, grind =]
theorem lpDiagOp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ} (lam : ℕ → ℂ)
    (hlam : ∀ k, ‖lam k‖ = R) (x : lp (fun _ : ℕ ↦ ℂ) p) (k : ℕ) :
    lpDiagOp (p := p) lam hlam x k = lam k * x k := by
  rw [lpDiagOp_def, lp.diagonalCLM_apply]

/-- Example `` (`main.tex:285–295`): every constant-modulus diagonal operator on
$\ell^p(\mathbb{N}, \mathbb{C})$ ($1 \le p < \infty$, $\|\lambda_k\| = R > 0$) is super-rigid. -/
theorem isSuperRigid_lpDiagOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {R : ℝ} (hR : 0 < R)
    (lam : ℕ → ℂ) (hlam : ∀ k, ‖lam k‖ = R) :
    IsSuperRigid (lpDiagOp (p := p) lam hlam) :=
  isSuperRigid_diagonalCLM_of_norm_eq hp_top hR hlam

/-- A constant-modulus diagonal operator on $\ell^p(\mathbb{N}, \mathbb{C})$ ($1 \le p < \infty$,
$\|\lambda_k\| = R > 0$) is recurrent if and only if $R = 1$. -/
theorem isRecurrentCLM_lpDiagOp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {R : ℝ}
    (hR : 0 < R) (lam : ℕ → ℂ) (hlam : ∀ k, ‖lam k‖ = R) :
    IsRecurrentCLM (lpDiagOp (p := p) lam hlam) ↔ R = 1 :=
  lp.isRecurrentCLM_diagonalCLM_iff_norm_eq_one hp_top hR hlam

/-- A constant-modulus diagonal operator on $\ell^p(\mathbb{N}, \mathbb{C})$ ($1 \le p < \infty$,
$\|\lambda_k\| = R > 0$) is rigid if and only if $R = 1$. -/
theorem isRigidCLM_lpDiagOp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {R : ℝ} (hR : 0 < R)
    (lam : ℕ → ℂ) (hlam : ∀ k, ‖lam k‖ = R) :
    IsRigidCLM (lpDiagOp (p := p) lam hlam) ↔ R = 1 :=
  lp.isRigidCLM_diagonalCLM_iff_norm_eq_one hp_top hR hlam

/-- On $\ell^p(\mathbb{N}, \mathbb{C})$ ($1 \le p < \infty$), the diagonal operator with constant
entries $2$ is super-rigid yet not rigid (`main.tex:298`). -/
theorem exists_isSuperRigid_not_isRigidCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p,
      IsSuperRigid T ∧ ¬ IsRigidCLM T := by
  have hnorm : ∀ _ : ℕ, ‖(2 : ℂ)‖ = (2 : ℝ) := fun _ ↦ by norm_num
  let T := lpDiagOp (p := p) (fun _ ↦ (2 : ℂ)) hnorm
  refine ⟨T, isSuperRigid_lpDiagOp hp_top two_pos _ hnorm, fun hrig ↦ ?_⟩
  have h21 : (2 : ℝ) = 1 :=
    (isRigidCLM_lpDiagOp_iff hp_top two_pos (fun _ ↦ (2 : ℂ)) hnorm).mp hrig
  norm_num at h21

/-- On $\mathbb{C}$, the dilation $2 \cdot \mathrm{id}_{\mathbb{C}}$ is super-rigid yet not
rigid (`main.tex:298`). -/
theorem isSuperRigid_not_isRigidCLM_complex :
    IsSuperRigid ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      ¬ IsRigidCLM ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
  let T : ℂ →L[ℂ] ℂ := (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hpow : ∀ k : ℕ, T ^ k = ((2 : ℂ) ^ k) • ContinuousLinearMap.id ℂ ℂ := fun k ↦ by
    change ((2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) ^ k = ((2 : ℂ) ^ k) • (1 : ℂ →L[ℂ] ℂ)
    rw [smul_pow, one_pow]
  refine ⟨?_, fun hrig ↦ ?_⟩
  · rw [isSuperRigid_iff]
    refine ⟨fun k : ℕ ↦ k, fun k ↦ (2⁻¹ : ℂ) ^ k, strictMono_id, fun x ↦ ?_⟩
    refine tendsto_const_nhds.congr fun k ↦ Eq.symm ?_
    change (2⁻¹ : ℂ) ^ k • (T ^ k) x = x
    rw [hpow, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
  · obtain ⟨n, _, hpos, hlim⟩ := hrig.exists_strictMono_pos
    have heig : Module.End.HasEigenvalue T.toLinearMap (2 : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, one_ne_zero⟩
      rw [Module.End.mem_eigenspace_iff]
      simp [T]
    have h1 := IsSuperRigid.tendsto_norm_mul_pow_one_of_hasEigenvalue
      (c := fun _ ↦ (1 : ℂ)) (fun x ↦ by simpa only [one_smul] using hlim x) heig
    have hge : ∀ k : ℕ, (2 : ℝ) ≤ ‖(1 : ℂ)‖ * ‖(2 : ℂ)‖ ^ n k := fun k ↦ by
      simpa [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hpos k)
    have hle : (2 : ℝ) ≤ 1 := ge_of_tendsto h1 (Filter.Eventually.of_forall hge)
    norm_num at hle

/-- On $\ell^p(\mathbb{N}, \mathbb{C})$ ($1 \le p < \infty$), the diagonal operator with constant
entries $-1$ is both rigid and recurrent even though $\lambda_0 = -1 \ne 1$ (`main.tex:301`). -/
theorem lpDiagOp_negOne_isRecurrent_and_not_const_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    let lam : ℕ → ℂ := fun _ ↦ (-1 : ℂ)
    have hlam : ∀ k, ‖lam k‖ = (1 : ℝ) := fun _ ↦ by norm_num
    let T := lpDiagOp (p := p) lam hlam
    IsRecurrentCLM T ∧ IsRigidCLM T ∧ lam 0 ≠ 1 := by
  intro lam hlam T
  refine ⟨(isRecurrentCLM_lpDiagOp_iff hp_top one_pos lam hlam).mpr rfl,
    (isRigidCLM_lpDiagOp_iff hp_top one_pos lam hlam).mpr rfl, ?_⟩
  norm_num [lam]

end DiagonalExample

section WeightedBackwardShift

/-- Weighted backward shift $B_{\mathbf{w}}$ on $\ell^2(\mathbb{N}, \mathbb{K})$ for a bounded
weight sequence $\mathbf{w} : \mathbb{N} \to \mathbb{K}$, sending $e_0 \mapsto 0$ and
$e_{n+1} \mapsto w_{n+1} e_n$. -/
noncomputable def weightedBackwardShift {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  (InnerProductSpace.lpLeftShift 𝕜 𝕜).comp (lp.diagonalCLM (p := 2)
    ⟨w, memℓp_infty ⟨hbdd.choose, fun _ ⟨n, hn⟩ ↦ hn ▸ hbdd.choose_spec n⟩⟩)

/-- Definitional equality for `Papers.arxiv_2108_01424.weightedBackwardShift`. -/
lemma weightedBackwardShift_def {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) :
    weightedBackwardShift w hbdd =
      (InnerProductSpace.lpLeftShift 𝕜 𝕜).comp (lp.diagonalCLM (p := 2)
        ⟨w, memℓp_infty ⟨hbdd.choose, fun _ ⟨n, hn⟩ ↦ hn ▸ hbdd.choose_spec n⟩⟩) :=
  rfl

/-- Coordinate formula for `Papers.arxiv_2108_01424.weightedBackwardShift`. -/
@[simp, grind =]
theorem weightedBackwardShift_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (k : ℕ) :
    weightedBackwardShift w hbdd x k = w (k + 1) * x (k + 1) := by
  rw [weightedBackwardShift_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.lpLeftShift_apply, lp.diagonalCLM_apply]

/-- The weighted backward shift annihilates the zeroth basis vector $e_0$. -/
@[simp]
theorem weightedBackwardShift_single_zero {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) (a : 𝕜) :
    weightedBackwardShift w hbdd (lp.single 2 0 a) = 0 := by
  ext k
  simp [lp.single_apply]

/-- On $e_{n+1}$, the weighted backward shift produces $w_{n+1} e_n$. -/
@[simp]
theorem weightedBackwardShift_single_succ {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) (n : ℕ) (a : 𝕜) :
    weightedBackwardShift w hbdd (lp.single 2 (n + 1) a) = lp.single 2 n (w (n + 1) * a) := by
  rw [weightedBackwardShift_def, ContinuousLinearMap.comp_apply, lp.diagonalCLM_single,
    InnerProductSpace.lpLeftShift_single_succ]

/-- On $e_1$, the weighted backward shift maps $e_1 \mapsto w_1 e_0$, which is nonzero whenever
$w_1 \ne 0$. -/
theorem weightedBackwardShift_single_one_ne_zero {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) (hw1 : w 1 ≠ 0) :
    weightedBackwardShift w hbdd (lp.single 2 1 (1 : 𝕜)) ≠ 0 := by
  intro h0
  have h00 := congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ x 0) h0
  simp only [weightedBackwardShift_single_succ, mul_one, lp.single_apply, Pi.single_apply,
    ↓reduceIte, lp.coeFn_zero, Pi.zero_apply] at h00
  exact hw1 h00

/-- Applying the square of the weighted backward shift annihilates $e_1$. -/
@[simp]
theorem weightedBackwardShift_sq_single_one {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) (a : 𝕜) :
    (weightedBackwardShift w hbdd ^ 2) (lp.single 2 1 a) = 0 := by
  rw [sq, mul_apply_eq_comp, weightedBackwardShift_single_succ, weightedBackwardShift_single_zero]

private lemma weightedBackwardShift_pow_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) (m : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (k : ℕ) :
    (weightedBackwardShift w hbdd ^ m) x k =
      (∏ j ∈ Finset.range m, w (k + 1 + j)) * x (k + m) := by
  induction m generalizing x k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, weightedBackwardShift_apply, ih, Finset.prod_range_succ']
    have hx_idx : k + 1 + m = k + (m + 1) := by omega
    have hprod : ∏ j ∈ Finset.range m, w (k + 1 + 1 + j) =
        ∏ j ∈ Finset.range m, w (k + 1 + (j + 1)) :=
      Finset.prod_congr rfl fun j _ ↦ by congr 1; omega
    rw [hx_idx, hprod, Nat.add_zero]
    ring

private lemma dense_finiteSupport_lpTwo (𝕜 : Type*) [RCLike 𝕜] :
    Dense {x : lp (fun _ : ℕ ↦ 𝕜) 2 | ∃ N : ℕ, ∀ j ≥ N, x j = 0} := by
  classical
  intro z
  rw [mem_closure_iff]
  intro U hU hzU
  have hlim : Filter.Tendsto
      (fun s : Finset ℕ ↦ ∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i (z i))
      Filter.atTop (nhds z) :=
    lp.hasSum_single ENNReal.ofNat_ne_top z
  obtain ⟨s, hs⟩ := (hlim.eventually (hU.mem_nhds hzU)).exists
  refine ⟨∑ i ∈ s, lp.single 2 i (z i), hs, s.sup id + 1, fun j hj ↦ ?_⟩
  have hjs : j ∉ s := fun hmem ↦ by
    have hle : j ≤ s.sup id := Finset.le_sup (f := id) hmem
    omega
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hij : j ≠ i := fun h ↦ hjs (h ▸ hi)
  exact lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 2 i (z i) hij

private lemma span_singleton_ne_top_lpTwo (𝕜 : Type*) [RCLike 𝕜] (v : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Submodule.span 𝕜 {v} ≠ ⊤ := by
  intro htop
  have h0 : lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 1 ∈ Submodule.span 𝕜 {v} :=
    htop ▸ Submodule.mem_top
  have h1 : lp.single (E := fun _ : ℕ ↦ 𝕜) 2 1 1 ∈ Submodule.span 𝕜 {v} :=
    htop ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h1
  have ha0 := congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ x 0) ha
  have ha1 := congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ x 1) ha
  have hb1 := congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ x 1) hb
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
    ↓reduceIte, one_ne_zero] at ha0 ha1 hb1
  have hv1 : v 1 ≠ 0 := fun hv ↦ by rw [hv, mul_zero] at hb1; exact zero_ne_one hb1
  have ha_eq : a = 0 := (mul_eq_zero.mp ha1).resolve_right hv1
  rw [ha_eq, zero_mul] at ha0
  exact zero_ne_one ha0

section SupercyclicSuperRecurrent

private lemma isSupercyclicVector_iff_isOpen {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {x : X} :
    IsSupercyclicVector T x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ (c : 𝕜) (n : ℕ), c • (T ^ n) x ∈ U := by
  rw [isSupercyclicVector_iff, dense_iff_inter_open]
  refine ⟨fun h U hU hUne ↦ ?_, fun h U hU hUne ↦ ?_⟩
  · obtain ⟨_, hyU, c, n, rfl⟩ := h U hU hUne
    exact ⟨c, n, hyU⟩
  · obtain ⟨c, n, hmem⟩ := h U hU hUne
    exact ⟨c • (T ^ n) x, hmem, c, n, rfl⟩

private lemma interior_submodule_eq_empty_of_ne_top {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    {S : Submodule 𝕜 X} (hS : S ≠ ⊤) :
    interior (S : Set X) = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hzS : z ∈ S := interior_subset hz
  apply hS
  rw [eq_top_iff]
  intro v _
  have hf_cont : Continuous (fun c : 𝕜 ↦ z + c • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre : (fun c : 𝕜 ↦ z + c • v) ⁻¹' interior (S : Set X) ∈ nhds (0 : 𝕜) :=
    hf_cont.continuousAt.preimage_mem_nhds
      (by simpa only [zero_smul, add_zero] using isOpen_interior.mem_nhds hz)
  obtain ⟨r, hr0, hr1⟩ := NormedField.exists_norm_lt_one 𝕜
  have hlim : Filter.Tendsto (fun m : ℕ ↦ r ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr1
  obtain ⟨m, hm⟩ := (hlim.eventually hpre).exists
  have hmem : z + (r ^ m) • v ∈ S := interior_subset hm
  have hrsmul : (r ^ m) • v ∈ S := by
    simpa only [add_sub_cancel_left] using S.sub_mem hmem hzS
  have hrpow_ne : r ^ m ≠ 0 := pow_ne_zero m (norm_pos_iff.mp hr0)
  have hv_mem : (r ^ m)⁻¹ • ((r ^ m) • v) ∈ S := S.smul_mem _ hrsmul
  simpa only [smul_smul, inv_mul_cancel₀ hrpow_ne, one_smul] using hv_mem

private lemma nonempty_sdiff_biUnion_of_isClosed_interior_empty {X ι : Type*}
    [TopologicalSpace X] (s : Finset ι) {A : ι → Set X}
    (hAcl : ∀ i ∈ s, IsClosed (A i)) (hAint : ∀ i ∈ s, interior (A i) = ∅)
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) :
    (U \ ⋃ i ∈ s, A i).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.sdiff_empty] using hUne
  | insert a s has ih =>
    have hcl_s : IsClosed (⋃ i ∈ s, A i) :=
      isClosed_biUnion_finset fun i hi ↦ hAcl i (Finset.mem_insert_of_mem hi)
    have hV_open : IsOpen (U \ ⋃ i ∈ s, A i) := hU.sdiff hcl_s
    obtain ⟨v, hv⟩ := ih (fun i hi ↦ hAcl i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hAint i (Finset.mem_insert_of_mem hi))
    have hdiff_ne : ((U \ ⋃ i ∈ s, A i) \ A a).Nonempty := by
      by_contra hsub
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hsub
      have hv_int : v ∈ interior (A a) := interior_maximal hsub hV_open hv
      rw [hAint a (Finset.mem_insert_self a s)] at hv_int
      exact hv_int
    obtain ⟨z, ⟨hzU, hzs⟩, hza⟩ := hdiff_ne
    refine ⟨z, hzU, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, not_exists, not_and]
    rintro i (rfl | his) hzi
    · exact hza hzi
    · exact hzs (Set.mem_iUnion₂.mpr ⟨i, his, hzi⟩)

private lemma superRecurrent_of_span_top {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} (hT0 : T ≠ 0) {u : X}
    (htop : Submodule.span 𝕜 {u} = ⊤) :
    ∃ c : 𝕜, c • (T ^ 1) u = u := by
  have hTu : T u ∈ Submodule.span 𝕜 {u} := htop ▸ Submodule.mem_top
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hTu
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    apply hT0
    ext z
    have hz : z ∈ Submodule.span 𝕜 {u} := htop ▸ Submodule.mem_top
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    simp only [zero_apply, map_smul, ← hμ, zero_smul, smul_zero]
  refine ⟨μ⁻¹, ?_⟩
  rw [pow_one, ← hμ, smul_smul, inv_mul_cancel₀ hμ0, one_smul]

private lemma isSuperRecurrent_of_isSupercyclicVector {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} {x : X}
    (hx : IsSupercyclicVector T x) (hT0 : T ≠ 0) :
    IsSuperRecurrent T := by
  rw [isSupercyclicVector_iff_isOpen] at hx
  rw [isSuperRecurrent_iff_exists]
  intro U hU hUne
  by_cases h0U : (0 : X) ∈ U
  · exact ⟨0, 1, le_rfl, 0, h0U, by simpa only [zero_smul] using h0U⟩
  · obtain ⟨c₁, n₁, hc₁U⟩ := hx U hU hUne
    have hu₁_ne : c₁ • (T ^ n₁) x ≠ 0 := fun heq ↦ h0U (heq ▸ hc₁U)
    have hc₁_ne : c₁ ≠ 0 := fun hc0 ↦ hu₁_ne (by rw [hc0, zero_smul])
    by_cases htop : ∃ k ∈ Finset.range (n₁ + 1), Submodule.span 𝕜 {(T ^ k) x} = ⊤
    · obtain ⟨k, _, hktop⟩ := htop
      have hmem : c₁ • (T ^ n₁) x ∈ Submodule.span 𝕜 {(T ^ k) x} := hktop ▸ Submodule.mem_top
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
      have ha0 : a ≠ 0 := fun ha0' ↦ hu₁_ne (by rw [← ha, ha0', zero_smul])
      have hutop : Submodule.span 𝕜 {c₁ • (T ^ n₁) x} = ⊤ := by
        rw [eq_top_iff, ← hktop]
        intro z hz
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
        refine Submodule.mem_span_singleton.mpr ⟨b * a⁻¹, ?_⟩
        rw [← ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
      obtain ⟨c, hc⟩ := superRecurrent_of_span_top hT0 hutop
      exact ⟨c, 1, le_rfl, c₁ • (T ^ n₁) x, hc₁U, hc.symm ▸ hc₁U⟩
    · push Not at htop
      let s := Finset.range (n₁ + 1)
      let A : ℕ → Set X := fun k ↦ (Submodule.span 𝕜 {(T ^ k) x} : Set X)
      have hAcl : ∀ k ∈ s, IsClosed (A k) := fun k _ ↦
        (Submodule.span 𝕜 {(T ^ k) x}).isClosed_of_finiteDimensional
      have hAint : ∀ k ∈ s, interior (A k) = ∅ := fun k hk ↦
        interior_submodule_eq_empty_of_ne_top (htop k hk)
      have hVopen : IsOpen (U \ ⋃ k ∈ s, A k) := hU.sdiff (isClosed_biUnion_finset hAcl)
      have hVne : (U \ ⋃ k ∈ s, A k).Nonempty :=
        nonempty_sdiff_biUnion_of_isClosed_interior_empty s hAcl hAint hU hUne
      obtain ⟨c₂, n₂, hc₂V⟩ := hx (U \ ⋃ k ∈ s, A k) hVopen hVne
      have hlt : n₁ < n₂ := by
        by_contra hle
        apply hc₂V.2
        refine Set.mem_iUnion₂.mpr
          ⟨n₂, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hle)), ?_⟩
        exact Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩
      refine ⟨c₂ * c₁⁻¹, n₂ - n₁, Nat.sub_pos_of_lt hlt, c₁ • (T ^ n₁) x, hc₁U, ?_⟩
      have hpow : (T ^ (n₂ - n₁)) ((T ^ n₁) x) = (T ^ n₂) x := by
        rw [clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hlt.le, ← clm_pow_apply_eq_iterate]
      rw [map_smul, hpow, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one]
      exact hc₂V.1

private lemma ne_zero_of_isSupercyclic_of_span_ne_top {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsSupercyclic T) (hspan : ∀ v : X, Submodule.span 𝕜 {v} ≠ ⊤) :
    T ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := isSupercyclic_iff.mp hT
  have hsub : {y : X | ∃ (c : 𝕜) (n : ℕ), y = c • (T ^ n) x} ⊆
      (Submodule.span 𝕜 {x} : Set X) := by
    rintro _ ⟨c, n, rfl⟩
    rcases n with _ | k
    · exact Submodule.mem_span_singleton.mpr ⟨c, by simp⟩
    · rw [h0, zero_pow (Nat.succ_ne_zero k), zero_apply, smul_zero]
      exact Submodule.zero_mem _
  have hcl : IsClosed (Submodule.span 𝕜 {x} : Set X) :=
    (Submodule.span 𝕜 {x}).isClosed_of_finiteDimensional
  have huniv : (Submodule.span 𝕜 {x} : Set X) = Set.univ :=
    Set.univ_subset_iff.mp
      ((isSupercyclicVector_iff.mp hx).closure_eq ▸ closure_minimal hsub hcl)
  exact hspan x (SetLike.coe_injective huniv)

private lemma isSuperRecurrent_of_isSupercyclic_of_span_ne_top {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [T1Space X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    {T : X →L[𝕜] X} (hT : IsSupercyclic T) (hspan : ∀ v : X, Submodule.span 𝕜 {v} ≠ ⊤) :
    IsSuperRecurrent T := by
  obtain ⟨x, hx⟩ := isSupercyclic_iff.mp hT
  exact isSuperRecurrent_of_isSupercyclicVector hx
    (ne_zero_of_isSupercyclic_of_span_ne_top hT hspan)

end SupercyclicSuperRecurrent

private lemma isSupercyclic_of_open_hit {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousConstSMul 𝕜 X]
    [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X}
    (hhit : ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ (c : 𝕜) (n : ℕ) (x : X), x ∈ U ∧ c • (T ^ n) x ∈ V) :
    IsSupercyclic T := by
  let B := {V : Set X | V ∈ TopologicalSpace.countableBasis X ∧ V.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  let G : B → Set X := fun b ↦ ⋃ (c : 𝕜) (n : ℕ), (fun x : X ↦ c • (T ^ n) x) ⁻¹' b.1
  have hopen : ∀ b : B, IsOpen (G b) := fun b ↦ isOpen_iUnion fun c ↦ isOpen_iUnion fun n ↦
    ((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1).preimage
      ((T ^ n).continuous.const_smul c)
  have hdense : ∀ b : B, Dense (G b) := fun b ↦
    (TopologicalSpace.isBasis_countableBasis X).dense_iff.mpr fun U hU hUne ↦ by
      obtain ⟨c, n, x, hxU, hxV⟩ := hhit U b.1
        ((TopologicalSpace.isBasis_countableBasis X).isOpen hU)
        hUne ((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1) b.2.2
      exact ⟨x, hxU, Set.mem_iUnion₂.mpr ⟨c, n, hxV⟩⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  refine isSupercyclic_iff.mpr ⟨x, isSupercyclicVector_iff_isOpen.mpr fun W hW hWne ↦ ?_⟩
  obtain ⟨b, hb_mem, hb_ne, hb_sub⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).exists_nonempty_subset hWne hW
  obtain ⟨c, n, hcn⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx ⟨b, hb_mem, hb_ne⟩)
  exact ⟨c, n, hb_sub hcn⟩

/-- Example `` (`main.tex:309–315`): when every weight $w_n$ is nonzero, the weighted
backward shift $B_{\mathbf{w}}$ on $\ell^2(\mathbb{N}, \mathbb{K})$ is supercyclic. -/
theorem isSupercyclic_weightedBackwardShift {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) (hw : ∀ n : ℕ, w n ≠ 0) :
    IsSupercyclic (weightedBackwardShift w hbdd) := by
  classical
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  refine isSupercyclic_of_open_hit fun U V hU hUne hV hVne ↦ ?_
  have hD := dense_finiteSupport_lpTwo 𝕜
  obtain ⟨u, huU, n, hun⟩ := hD.inter_open_nonempty U hU hUne
  obtain ⟨v, hvV, M, hvM⟩ := hD.inter_open_nonempty V hV hVne
  let S : ℕ → 𝕜 := fun m ↦
    if n ≤ m then (∏ j ∈ Finset.range n, w (m - n + 1 + j))⁻¹ * v (m - n) else 0
  let y : lp (fun _ : ℕ ↦ 𝕜) 2 := ∑ m ∈ Finset.range (n + M), lp.single 2 m (S m)
  have hy_coord : ∀ m : ℕ, y m = S m := fun m ↦ by
    rw [lp.coeFn_sum, Finset.sum_apply]
    have hsum : (∑ x ∈ Finset.range (n + M), lp.single (E := fun _ : ℕ ↦ 𝕜) 2 x (S x) m) =
        ∑ x ∈ Finset.range (n + M), if m = x then S x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hmx : m = x
      · subst hmx; simp [lp.single_apply]
      · simp [lp.single_apply, hmx]
    rw [hsum, Finset.sum_ite_eq]
    by_cases hm : m < n + M
    · simp [hm]
    · have hge : M ≤ m - n := by omega
      have hS0 : S m = 0 := by
        by_cases hnm : n ≤ m
        · simp [S, hnm, hvM (m - n) hge]
        · simp [S, hnm]
      simp [hm, hS0]
  have hB_u : (weightedBackwardShift w hbdd ^ n) u = 0 := by
    ext k
    rw [weightedBackwardShift_pow_apply, hun (k + n) (Nat.le_add_left n k), mul_zero,
      lp.coeFn_zero, Pi.zero_apply]
  have hB_y : (weightedBackwardShift w hbdd ^ n) y = v := by
    ext k
    rw [weightedBackwardShift_pow_apply, hy_coord (k + n)]
    have hprod_ne : (∏ j ∈ Finset.range n, w (k + 1 + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hw (k + 1 + j)
    simp only [S, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    rw [← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU u huU
  let r : ℝ := (‖y‖ + 1) / δ
  have hr_pos : 0 < r := div_pos (by positivity) hδ_pos
  let c : 𝕜 := (r : 𝕜)
  have hc_ne : c ≠ 0 := RCLike.ofReal_ne_zero.mpr hr_pos.ne'
  refine ⟨c, n, u + c⁻¹ • y, ?_, ?_⟩
  · refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hr_pos, inv_div]
    calc
      δ / (‖y‖ + 1) * ‖y‖ = δ * (‖y‖ / (‖y‖ + 1)) := by ring
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _)) hδ_pos
      _ = δ := mul_one δ
  · rw [map_add, map_smul, hB_u, zero_add, hB_y, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    exact hvV

/-- When every weight $w_n$ is nonzero, the weighted backward shift $B_{\mathbf{w}}$ on
$\ell^2(\mathbb{N}, \mathbb{K})$ is super-recurrent. -/
theorem isSuperRecurrent_weightedBackwardShift {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) (hw : ∀ n : ℕ, w n ≠ 0) :
    IsSuperRecurrent (weightedBackwardShift w hbdd) :=
  isSuperRecurrent_of_isSupercyclic_of_span_ne_top (isSupercyclic_weightedBackwardShift w hbdd hw)
    (span_singleton_ne_top_lpTwo 𝕜)

/-- Real-weight specialization: a bounded positive real weight sequence induces a super-recurrent
weighted backward shift on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem isSuperRecurrent_weightedBackwardShift_ofReal (w : ℕ → ℝ)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, w n ≤ M) (hw : ∀ n : ℕ, 0 < w n) :
    IsSuperRecurrent (weightedBackwardShift (fun n ↦ (w n : ℂ))
      ⟨hbdd.choose, fun n ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hw n).le]
        exact hbdd.choose_spec n⟩) :=
  isSuperRecurrent_weightedBackwardShift _ _ fun n ↦ Complex.ofReal_ne_zero.mpr (hw n).ne'

/-- No weighted backward shift on $\ell^2(\mathbb{N}, \mathbb{K})$ is super-rigid, since it
annihilates $e_0$ (and its square annihilates $e_1$). -/
theorem not_isSuperRigid_weightedBackwardShift {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖w n‖ ≤ M) :
    ¬ IsSuperRigid (weightedBackwardShift w hbdd) := by
  intro hsr
  have he0_ne : lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜) ≠ 0 := by
    intro h0
    have hz := congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ x 0) h0
    simp at hz
  have h0_eig : Module.End.HasEigenvalue (weightedBackwardShift w hbdd).toLinearMap (0 : 𝕜) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, he0_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    simp
  exact hsr.not_hasEigenvalue_zero h0_eig

end WeightedBackwardShift

section SectionTwoDiagram

/-- Witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$ for all four non-implications in the Section 2
rigidity-recurrence diagram (`main.tex:317–332`):
1. super-rigid does not imply rigid ($2 \cdot \mathrm{id}$);
2. super-recurrent does not imply super-rigid ($B_{\mathbf{1}}$);
3. recurrent does not imply rigid ($2 B$, hypercyclic and hence recurrent, yet annihilating $e_0$);
4. super-recurrent does not imply recurrent ($2 \cdot \mathrm{id}$). -/
theorem sectionTwoDiagramSeparations :
    ∃ T₁ T₂ T₃ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (IsSuperRigid T₁ ∧ ¬ IsRigidCLM T₁) ∧
      (IsSuperRecurrent T₂ ∧ ¬ IsSuperRigid T₂) ∧
      (IsRecurrentCLM T₃ ∧ ¬ IsRigidCLM T₃) ∧
      (IsSuperRecurrent T₁ ∧ ¬ IsRecurrentCLM T₁) := by
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have h2_norm : ∀ _ : ℕ, ‖(2 : ℂ)‖ = (2 : ℝ) := fun _ ↦ by norm_num
  let T₁ := lpDiagOp (p := (2 : ℝ≥0∞)) (fun _ ↦ (2 : ℂ)) h2_norm
  let T₂ := weightedBackwardShift (𝕜 := ℂ) (fun _ ↦ (1 : ℂ)) ⟨1, fun _ ↦ by norm_num⟩
  let T₃ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (2 : ℂ) • InnerProductSpace.lpLeftShift ℂ ℂ
  have hT₁_sr : IsSuperRigid T₁ := isSuperRigid_lpDiagOp hp_top two_pos _ h2_norm
  have hT₁_not_rec : ¬ IsRecurrentCLM T₁ := fun hrec ↦ by
    have h21 := (isRecurrentCLM_lpDiagOp_iff hp_top two_pos _ h2_norm).mp hrec
    norm_num at h21
  have hT₂_srec : IsSuperRecurrent T₂ :=
    isSuperRecurrent_weightedBackwardShift (fun _ ↦ (1 : ℂ)) ⟨1, fun _ ↦ by norm_num⟩
      (fun _ ↦ one_ne_zero)
  have hT₂_not_sr : ¬ IsSuperRigid T₂ :=
    not_isSuperRigid_weightedBackwardShift (fun _ ↦ (1 : ℂ)) ⟨1, fun _ ↦ by norm_num⟩
  have hT₃_pow : ∀ k : ℕ, T₃ ^ k = ((2 : ℂ) ^ k) • (InnerProductSpace.lpLeftShift ℂ ℂ ^ k) :=
    fun k ↦ by
      simp only [T₃, smul_pow]
  have hT₃_hc : IsHypercyclic T₃ := by
    have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
      lp.separableSpace ENNReal.ofNat_ne_top
    let D := {x : lp (fun _ : ℕ ↦ ℂ) 2 | ∃ N : ℕ, ∀ j ≥ N, x j = 0}
    have hD : Dense D := dense_finiteSupport_lpTwo ℂ
    let S : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 :=
      fun k y ↦ (2⁻¹ : ℂ) ^ k • (InnerProductSpace.lpRightShift ℂ ℂ ^ k) y
    refine isHypercyclic_of_dense_tendsto_zero (n := id) (S := S) hD hD ?_ ?_ ?_
    · rintro x ⟨N, hxN⟩
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ Eq.symm ?_⟩)
      ext j
      dsimp only [id]
      rw [hT₃_pow, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.lpLeftShift_pow_apply, hxN (j + k) (by omega),
        mul_zero, lp.coeFn_zero, Pi.zero_apply]
    · intro y _
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ k : ℕ, ‖S k y‖ = (2⁻¹ : ℝ) ^ k * ‖y‖ := fun k ↦ by
        simp [S, norm_smul, InnerProductSpace.norm_lpRightShift_pow_apply]
      simp_rw [hnorm]
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(2⁻¹ : ℝ)‖ < 1)).mul_const ‖y‖
    · intro y _
      refine tendsto_const_nhds.congr fun k ↦ Eq.symm ?_
      dsimp only [id]
      rw [hT₃_pow, smul_apply, map_smul, ← ContinuousLinearMap.comp_apply,
        InnerProductSpace.lpLeftShift_pow_comp_lpRightShift_pow, ContinuousLinearMap.id_apply,
        smul_smul, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_smul]
  have hT₃_not_rig : ¬ IsRigidCLM T₃ := fun hrig ↦ by
    obtain ⟨n, _, hpos, hlim⟩ := hrig.exists_strictMono_pos
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have hpow0 : ∀ k : ℕ, (T₃ ^ n k) e₀ = 0 := fun k ↦ by
      have hnk : 1 ≤ n k := hpos k
      have h1 : T₃ e₀ = 0 := by simp [T₃, e₀]
      rw [show n k = (n k - 1) + 1 by omega, pow_add, pow_one, mul_apply_eq_comp, h1, map_zero]
    have h0_eq := tendsto_nhds_unique (hlim e₀) (tendsto_const_nhds.congr fun k ↦ (hpow0 k).symm)
    have hz := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h0_eq
    simp [e₀] at hz
  exact ⟨T₁, T₂, T₃, ⟨hT₁_sr, fun hrig ↦ hT₁_not_rec hrig.isRecurrentCLM⟩,
    ⟨hT₂_srec, hT₂_not_sr⟩, ⟨hT₃_hc.isRecurrentCLM, hT₃_not_rig⟩,
    ⟨hT₁_sr.isSuperRecurrent, hT₁_not_rec⟩⟩

end SectionTwoDiagram

end Papers.arxiv_2108_01424
