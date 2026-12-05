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

public import Papers.arxiv_2108_01424.SuperRigidSpectrum

import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Uniformly Super-Rigid Operators (`arXiv:2108.01424v1`, Section 3)

Formalization of Section 3 of *On super-rigid and uniformly super-rigid operators* by Otmane
Benchiheb, Fatimaezzahra Sadek, and Mohamed Amouch (`arXiv:2108.01424v1`, submitted 2021-08-03;
`main.tex` lines 496–662), built on
`Papers.arxiv_2108_01424.SuperRigidSpectrum` and
`PaperLib.Dynamics.LinearDynamics.Rigidity.{Defs,Basic,Diagonal}`.

## Main declarations

- **Definition & basic API (`main.tex:499–502, 525, 543`)**:
  `Papers.arxiv_2108_01424.IsUniformlySuperRigid`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_def`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_iff`,
  `Papers.arxiv_2108_01424.IsUniformlySuperRigid.exists_strictMono_pos`,
  `Papers.arxiv_2108_01424.IsUniformlySuperRigid.isSuperRigid`,
  `Papers.arxiv_2108_01424.IsUniformlySuperRigid.complexify`,
  `Papers.arxiv_2108_01424.isUniformlyRigidCLM_implies_isUniformlySuperRigid`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_implies_isSuperRigid`.
- **Finite-dimensional diagonal/scalar examples & unnormalized-supremum counterexample
  (`main.tex:501, 511–531`)**:
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_toEuclideanLin_of_entry_tendsto`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_toEuclideanLin_diagonal_of_fintype`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_toEuclideanLin_diagonal`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_scalar_euclidean`,
  `Papers.arxiv_2108_01424.unnormalized_sup_unbounded_of_isUniformlySuperRigid`,
  `Papers.arxiv_2108_01424.isUniformlyRigidCLM_scalar_euclidean_iff`,
  `Papers.arxiv_2108_01424.exists_isUniformlySuperRigid_not_isUniformlyRigidCLM`.
- **Scalar scaling & separation from super-rigidity (`main.tex:533–555`)**:
  `Papers.arxiv_2108_01424.uniformlySuperRigid_smul_of_uniformlySuperRigid`,
  `Papers.arxiv_2108_01424.uniformlySuperRigid_iff_smul`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_diagonalCLM_iff`,
  `Papers.arxiv_2108_01424.circleDiagSeq`,
  `Papers.arxiv_2108_01424.circleDiagSeq_apply`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_circleDiag_iff`,
  `Papers.arxiv_2108_01424.isSuperRigid_circleDiag`,
  `Papers.arxiv_2108_01424.not_isUniformlySuperRigid_circleDiag_of_pos_liminf`,
  `Papers.arxiv_2108_01424.exists_isSuperRigid_not_isUniformlySuperRigid`.
- **Permanence properties (`main.tex:559–601`)**:
  `Papers.arxiv_2108_01424.uniformlySuperRigid_iff_of_similar`,
  `Papers.arxiv_2108_01424.IsUniformlySuperRigid.pow`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_of_pow`,
  `Papers.arxiv_2108_01424.uniformlySuperRigid_pow_iff`,
  `Papers.arxiv_2108_01424.uniformlySuperRigid_iff_forall_pow`.
- **Full spectrum & invertibility (`main.tex:610–662`)**:
  `Papers.arxiv_2108_01424.IsUniformlySuperRigid.tendsto_sub_one_of_mem_spectrum`,
  `Papers.arxiv_2108_01424.IsUniformlySuperRigid.zero_notMem_spectrum`,
  `Papers.arxiv_2108_01424.IsUniformlySuperRigid.norm_eq_of_mem_spectrum`,
  `Papers.arxiv_2108_01424.spectrum_subset_circle_of_isUniformlySuperRigid`,
  `Papers.arxiv_2108_01424.spectrum_complexify_subset_circle_of_isUniformlySuperRigid`,
  `Papers.arxiv_2108_01424.strict_ssubset_spectrum_scalar`,
  `Papers.arxiv_2108_01424.isUnit_of_isUniformlySuperRigid`,
  `Papers.arxiv_2108_01424.exists_continuousLinearEquiv_of_isUniformlySuperRigid`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2108.01424v1`,
lines 496–662):

- Definition (`main.tex:499–502`): `Papers.arxiv_2108_01424.IsUniformlySuperRigid` (and
  `Papers.arxiv_2108_01424.unnormalized_sup_unbounded_of_isUniformlySuperRigid`).
- Example `` (`main.tex:511–522`):
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_scalar_euclidean`.
- Remark (`main.tex:524–531`):
  `Papers.arxiv_2108_01424.isUniformlyRigidCLM_implies_isUniformlySuperRigid`,
  `Papers.arxiv_2108_01424.isUniformlyRigidCLM_scalar_euclidean_iff`,
  `Papers.arxiv_2108_01424.exists_isUniformlySuperRigid_not_isUniformlyRigidCLM`.
- Lemma `` (`main.tex:533–536`):
  `Papers.arxiv_2108_01424.uniformlySuperRigid_smul_of_uniformlySuperRigid`,
  `Papers.arxiv_2108_01424.uniformlySuperRigid_iff_smul`.
- Remark (`main.tex:543–555`):
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_implies_isSuperRigid`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_diagonalCLM_iff`,
  `Papers.arxiv_2108_01424.circleDiagSeq`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_circleDiag_iff`,
  `Papers.arxiv_2108_01424.isSuperRigid_circleDiag`,
  `Papers.arxiv_2108_01424.not_isUniformlySuperRigid_circleDiag_of_pos_liminf`,
  `Papers.arxiv_2108_01424.exists_isSuperRigid_not_isUniformlySuperRigid`.
- Similarity proposition (`main.tex:559–563`):
  `Papers.arxiv_2108_01424.uniformlySuperRigid_iff_of_similar`.
- Theorem `` (`main.tex:585–588`):
  `Papers.arxiv_2108_01424.IsUniformlySuperRigid.pow`,
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_of_pow`,
  `Papers.arxiv_2108_01424.uniformlySuperRigid_pow_iff`,
  `Papers.arxiv_2108_01424.uniformlySuperRigid_iff_forall_pow`.
- Theorem `` (`main.tex:610–614`):
  `Papers.arxiv_2108_01424.spectrum_subset_circle_of_isUniformlySuperRigid`,
  `Papers.arxiv_2108_01424.spectrum_complexify_subset_circle_of_isUniformlySuperRigid`.
- Remark (`main.tex:644–650`): `Papers.arxiv_2108_01424.strict_ssubset_spectrum_scalar`.
- Invertibility proposition (`main.tex:652–655`):
  `Papers.arxiv_2108_01424.isUnit_of_isUniformlySuperRigid`,
  `Papers.arxiv_2108_01424.exists_continuousLinearEquiv_of_isUniformlySuperRigid`.

## Formalization notes

1. Notation discrepancy at `main.tex:501` (`arXiv:2108.01424v1`): the display defining uniform
   super-rigidity writes $\|\lambda_k T^{n_k} - I\| = \sup_{x \ne 0} \|\lambda_k T^{n_k} x - x\|$
   (and repeats that unnormalized display at `main.tex:570, 575–578`), omitting the denominator
   $\|x\|$ or unit-ball restriction $\|x\| \le 1$. Elsewhere (`main.tex:242, 593–599, 619, 640`)
   the paper works with the standard operator norm, matching
   `Papers.arxiv_2108_01424.IsUniformlySuperRigid`; the literal unnormalized supremum
   $\sup_{x \ne 0} \|\lambda_k T^{n_k} x - x\|$ is infinite whenever $\lambda_k T^{n_k} \ne I$
   (`unnormalized_sup_unbounded_of_isUniformlySuperRigid`).
2. Typo at `main.tex:520` (`arXiv:2108.01424v1`, Example ``): writes
   $R^{m_k} T^{m_k}$ instead of $R^{-m_k} T^{m_k}$ in the concluding limit.
3. Statement discrepancy at `main.tex:525` (`arXiv:2108.01424v1`, Remark following Example
   ``): the source text states that "uniform super-rigidity implies uniform rigidity,
   however, the converse does not hold in general." The implication is reversed: uniform rigidity
   implies uniform super-rigidity (`isUniformlyRigidCLM_implies_isUniformlySuperRigid`), whereas
   $2 \cdot \mathrm{id}$ on $\mathbb{C}^n$ ($n \ge 1$) is uniformly super-rigid yet not uniformly
   rigid (`exists_isUniformlySuperRigid_not_isUniformlyRigidCLM`,
   `isUniformlyRigidCLM_scalar_euclidean_iff`).
4. Typo at `main.tex:549` (`arXiv:2108.01424v1`, Remark following Lemma ``): defines
   $\lambda_k = R e^{2\pi i n \theta_k}$ with an extraneous $n$ instead of
   $\lambda_k = R e^{2\pi i \theta_k}$. Also in `main.tex:548`,
   $\liminf_{n\to+\infty} (\sup_k |e^{2\pi i n \theta_k} - 1|) \nrightarrow 0$ stands for failing
   to converge to $0$ (positive liminf; `not_isUniformlySuperRigid_circleDiag_of_pos_liminf`). An
   explicit counterexample is $\theta_k = 1/(k+1)$
   (`exists_isSuperRigid_not_isUniformlySuperRigid`).
-/

@[expose] public section

open scoped ENNReal lp

namespace Papers.arxiv_2108_01424

open Dynamics

section UniformlySuperRigidDefinition

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Section 3 Definition (`main.tex:499–502`): a continuous linear operator
$T : X \to_L[\mathbb{K}] X$ on a seminormed vector space over a nontrivially normed field is
uniformly super-rigid if there exist a strictly increasing sequence $n : \mathbb{N} \to \mathbb{N}$
and scalars $c : \mathbb{N} \to \mathbb{K}$ such that
$\|c_k \cdot T^{n_k} - \mathrm{id}_X\| \to 0$. -/
def IsUniformlySuperRigid (T : X →L[𝕜] X) : Prop :=
  ∃ (n : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono n ∧
    Filter.Tendsto (fun k ↦ ‖c k • T ^ n k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0)

/-- Definitional equality for `Papers.arxiv_2108_01424.IsUniformlySuperRigid`. -/
lemma isUniformlySuperRigid_def (T : X →L[𝕜] X) :
    IsUniformlySuperRigid T =
      (∃ (n : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono n ∧
        Filter.Tendsto (fun k ↦ ‖c k • T ^ n k - ContinuousLinearMap.id 𝕜 X‖)
          Filter.atTop (nhds 0)) :=
  rfl

/-- Equivalence characterizing `Papers.arxiv_2108_01424.IsUniformlySuperRigid`. -/
@[simp, grind =]
lemma isUniformlySuperRigid_iff {T : X →L[𝕜] X} :
    IsUniformlySuperRigid T ↔
      ∃ (n : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono n ∧
        Filter.Tendsto (fun k ↦ ‖c k • T ^ n k - ContinuousLinearMap.id 𝕜 X‖)
          Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Any uniformly super-rigid continuous linear operator admits witnessing sequences with strictly
positive exponents $n_k \ge 1$. -/
theorem IsUniformlySuperRigid.exists_strictMono_pos {T : X →L[𝕜] X}
    (hT : IsUniformlySuperRigid T) :
    ∃ (n : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
      Filter.Tendsto (fun k ↦ ‖c k • T ^ n k - ContinuousLinearMap.id 𝕜 X‖)
        Filter.atTop (nhds 0) := by
  obtain ⟨n, c, hn, hlim⟩ := isUniformlySuperRigid_iff.mp hT
  have hm : StrictMono (fun k ↦ n (k + 1)) := hn.comp (fun _ _ h ↦ Nat.add_lt_add_right h 1)
  have hpos : ∀ k : ℕ, 1 ≤ n (k + 1) := fun k ↦
    Nat.succ_le_of_lt ((Nat.zero_le (n 0)).trans_lt (hn (Nat.succ_pos k)))
  exact ⟨fun k ↦ n (k + 1), fun k ↦ c (k + 1), hm, hpos,
    hlim.comp (Filter.tendsto_add_atTop_nat 1)⟩

/-- Every uniformly rigid continuous linear operator is uniformly super-rigid (`main.tex:525`). -/
theorem isUniformlyRigidCLM_implies_isUniformlySuperRigid {T : X →L[𝕜] X}
    (hT : IsUniformlyRigidCLM T) : IsUniformlySuperRigid T := by
  obtain ⟨n, hn, hlim⟩ := isUniformlyRigidCLM_iff.mp hT
  exact isUniformlySuperRigid_iff.mpr ⟨n, fun _ ↦ 1, hn, by simpa only [one_smul] using hlim⟩

/-- Every uniformly super-rigid continuous linear operator is super-rigid (`main.tex:543`). -/
theorem IsUniformlySuperRigid.isSuperRigid {T : X →L[𝕜] X} (hT : IsUniformlySuperRigid T) :
    IsSuperRigid T := by
  obtain ⟨n, c, hn, hlim⟩ := isUniformlySuperRigid_iff.mp hT
  refine isSuperRigid_iff.mpr ⟨n, c, hn, fun x ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Filter.Tendsto
      (fun k ↦ ‖c k • T ^ n k - ContinuousLinearMap.id 𝕜 X‖ * ‖x‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hlim.mul_const ‖x‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
  simpa only [sub_apply, smul_apply, ContinuousLinearMap.id_apply] using
    (c k • T ^ n k - ContinuousLinearMap.id 𝕜 X).le_opNorm x

/-- Every uniformly super-rigid continuous linear operator is super-rigid (`main.tex:543`). -/
theorem isUniformlySuperRigid_implies_isSuperRigid {T : X →L[𝕜] X}
    (hT : IsUniformlySuperRigid T) :
    IsSuperRigid T :=
  hT.isSuperRigid

end UniformlySuperRigidDefinition

section EuclideanDiagonalAndScalarExample

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    nlinarith [ih hfs, mul_nonneg hfa hsum_nonneg]

private lemma opNorm_toEuclideanLin_le_sum_norm {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ := by
  let C : ℝ := ∑ i : ι, ∑ j : ι, ‖A i j‖
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun x ↦ ?_
  have hrow : ∀ i : ι, ‖(A.toEuclideanLin x).ofLp i‖ ≤ (∑ j : ι, ‖A i j‖) * ‖x‖ := fun i ↦ by
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    calc
      ‖∑ j : ι, A i j * x.ofLp j‖
        ≤ ∑ j : ι, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, ‖A i j‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
      _ = (∑ j : ι, ‖A i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : ι, ‖(A.toEuclideanLin x).ofLp i‖ ^ 2
        ≤ ∑ i : ι, ((∑ j : ι, ‖A i j‖) * ‖x‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
      _ = (∑ i : ι, (∑ j : ι, ‖A i j‖) ^ 2) * ‖x‖ ^ 2 := by
          simp_rw [mul_pow]
          rw [← Finset.sum_mul]
      _ ≤ C ^ 2 * ‖x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖x‖)
          exact sum_sq_le_sq_sum_of_nonneg Finset.univ
            (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = (C * ‖x‖) ^ 2 := (mul_pow C ‖x‖ 2).symm
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg x))
    two_ne_zero).mp hsq

private lemma tendsto_finset_sum_zero {α κ : Type*} (s : Finset κ) {f : κ → α → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (tendsto_const_nhds (x := (0 : ℝ)))
  | insert x s hxs ih =>
    have hsum : (fun a ↦ ∑ i ∈ insert x s, f i a) = fun a ↦ f x a + ∑ i ∈ s, f i a := by
      funext a
      exact Finset.sum_insert hxs
    rw [hsum]
    simpa only [add_zero] using
      (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma toEuclideanLin_clm_pow {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (n : ℕ) :
    (A.toEuclideanLin.toContinuousLinearMap) ^ n =
      (A ^ n).toEuclideanLin.toContinuousLinearMap := by
  induction n with
  | zero =>
    ext x i
    simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    ext x i
    simp [mul_apply_eq_comp]

private lemma toEuclideanLin_clm_smul_sub_id {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (c : 𝕜) (A : Matrix ι ι 𝕜) :
    c • A.toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 ι) =
      (c • A - 1).toEuclideanLin.toContinuousLinearMap := by
  ext x i
  simp

/-- Entrywise convergence to the identity matrix implies uniform super-rigidity of the induced
operator on `EuclideanSpace 𝕜 ι`. -/
lemma isUniformlySuperRigid_toEuclideanLin_of_entry_tendsto {ι 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} {n : ℕ → ℕ} {c : ℕ → 𝕜} (hn : StrictMono n)
    (hentry : ∀ i j : ι,
      Filter.Tendsto (fun k ↦ ‖(c k • A ^ n k - 1) i j‖) Filter.atTop (nhds 0)) :
    IsUniformlySuperRigid A.toEuclideanLin.toContinuousLinearMap := by
  refine isUniformlySuperRigid_iff.mpr ⟨n, c, hn, ?_⟩
  have hsum : Filter.Tendsto (fun k ↦ ∑ i : ι, ∑ j : ι, ‖(c k • A ^ n k - 1) i j‖)
      Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦
      tendsto_finset_sum_zero Finset.univ fun j _ ↦ hentry i j
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [toEuclideanLin_clm_pow, toEuclideanLin_clm_smul_sub_id]
  exact opNorm_toEuclideanLin_le_sum_norm _

/-- For any finite index type $\iota$ and eigenvalues $d : \iota \to \mathbb{C}$ of common strictly
positive modulus $R > 0$, the complex diagonal operator
`(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap` on `EuclideanSpace ℂ ι` is uniformly
super-rigid (`main.tex:696–698`). -/
theorem isUniformlySuperRigid_toEuclideanLin_diagonal_of_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d_eig : ι → ℂ} {R : ℝ} (hR : 0 < R) (hd : ∀ i : ι, ‖d_eig i‖ = R) :
    IsUniformlySuperRigid (Matrix.diagonal d_eig).toEuclideanLin.toContinuousLinearMap := by
  let u : ι → Circle := fun i ↦
    ⟨(R : ℂ)⁻¹ * d_eig i, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, hd i,
        inv_mul_cancel₀ hR.ne']⟩
  obtain ⟨n, hn, _, hlim⟩ := exists_strictMono_circle_pow_tendsto_one u
  refine isUniformlySuperRigid_toEuclideanLin_of_entry_tendsto
    (c := fun k ↦ ((R : ℂ)⁻¹) ^ n k) hn fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hdiag : ∀ k : ℕ,
        (((R : ℂ)⁻¹) ^ n k • (Matrix.diagonal d_eig) ^ n k - 1) i i =
          (u i : ℂ) ^ n k - 1 := fun k ↦ by simp [Matrix.diagonal_pow, u, mul_pow]
    simp_rw [hdiag]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hlim i)
  · have hoff : ∀ k : ℕ,
        (((R : ℂ)⁻¹) ^ n k • (Matrix.diagonal d_eig) ^ n k - 1) i j = 0 := fun k ↦ by
      simp [Matrix.diagonal_pow, Matrix.one_apply_ne hij, hij]
    simp_rw [hoff, norm_zero]
    exact tendsto_const_nhds

/-- For any $m \in \mathbb{N}$ and $d : \mathrm{Fin}\, m \to \mathbb{C}$ satisfying
$\|d_i\| = R > 0$ for all $i$, `(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap` on
`EuclideanSpace ℂ (Fin m)` is uniformly super-rigid (`main.tex:696–698`). -/
theorem isUniformlySuperRigid_toEuclideanLin_diagonal {m : ℕ} {d_eig : Fin m → ℂ} {R : ℝ}
    (hR : 0 < R) (hd : ∀ i : Fin m, ‖d_eig i‖ = R) :
    IsUniformlySuperRigid (Matrix.diagonal d_eig).toEuclideanLin.toContinuousLinearMap :=
  isUniformlySuperRigid_toEuclideanLin_diagonal_of_fintype hR hd

/-- Example `` (`main.tex:511–522`): on the finite-dimensional complex Euclidean space
$\mathbb{C}^n$, the positive scalar multiple $R \cdot \mathrm{id}$ ($R > 0$) is uniformly
super-rigid. -/
theorem isUniformlySuperRigid_scalar_euclidean (n : ℕ) {R : ℝ} (hR : 0 < R) :
    IsUniformlySuperRigid ((R : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) := by
  have heq : (R : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) =
      (Matrix.diagonal fun _ : Fin n ↦ (R : ℂ)).toEuclideanLin.toContinuousLinearMap := by
    ext x i
    simp
  rw [heq]
  exact isUniformlySuperRigid_toEuclideanLin_diagonal hR fun _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hR.le]

private def rot34PowCoeffs : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
      let p := rot34PowCoeffs n
      (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

private lemma rot34PowCoeffs_eq (n : ℕ) :
    ((3 : ℂ) + 4 * Complex.I) ^ n =
      ((rot34PowCoeffs n).1 : ℂ) + ((rot34PowCoeffs n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [rot34PowCoeffs]
  | succ n ih =>
    rw [pow_succ, ih, rot34PowCoeffs]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma rot34PowCoeffs_mod_five (n : ℕ) :
    ((rot34PowCoeffs n).1 + 2 * (rot34PowCoeffs n).2) % 5 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (3 * (rot34PowCoeffs n).1 - 4 * (rot34PowCoeffs n).2 +
      2 * (4 * (rot34PowCoeffs n).1 + 3 * (rot34PowCoeffs n).2)) % 5 = 1
    omega

/-- Counterexample for the unnormalized norm expression in `main.tex:501` (`arXiv:2108.01424v1`):
on $\mathbb{C}^2$, the diagonal operator $\mathrm{diag}(5, 3 + 4i)$ is uniformly super-rigid (all
entries have modulus $5$), yet for every scalar $c \in \mathbb{C}$ and every $n \ge 1$, the
unnormalized set $\{\|c \cdot T^n x - x\| \mid x \ne 0\}$ is unbounded above. -/
theorem unnormalized_sup_unbounded_of_isUniformlySuperRigid :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsUniformlySuperRigid T ∧
      ∀ (c : ℂ) (n : ℕ), 1 ≤ n → ∀ M : ℝ,
        ∃ x : EuclideanSpace ℂ (Fin 2), x ≠ 0 ∧ M < ‖c • (T ^ n) x - x‖ := by
  let d : Fin 2 → ℂ := ![(5 : ℂ), (3 : ℂ) + 4 * Complex.I]
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap
  have hd1 : ‖d 1‖ = (5 : ℝ) := by
    have hsq : ‖d 1‖ ^ 2 = (5 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [d, Complex.normSq_apply]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hd : ∀ i : Fin 2, ‖d i‖ = (5 : ℝ) := fun i ↦ by
    fin_cases i
    · norm_num [d]
    · exact hd1
  refine ⟨T, isUniformlySuperRigid_toEuclideanLin_diagonal (R := 5) (by norm_num) hd, ?_⟩
  intro c n hn M
  have hne_id : c • (T ^ n) - ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h0
    have hpow : ∀ k : ℕ,
        T ^ k = (Matrix.diagonal (fun i ↦ d i ^ k)).toEuclideanLin.toContinuousLinearMap :=
      fun k ↦ by
        induction k with
        | zero =>
          ext x i
          simp [T]
        | succ k ih =>
          rw [pow_succ, ContinuousLinearMap.mul_def, ih]
          ext x i
          simp [T, pow_succ, mul_comm]
    have h0_eval := fun i : Fin 2 ↦
      congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i)
        (DFunLike.congr_fun h0 (EuclideanSpace.single i (1 : ℂ)))
    have hc0 : c * (5 : ℂ) ^ n = 1 :=
      sub_eq_zero.mp (by simpa [hpow n, d, EuclideanSpace.single] using h0_eval 0)
    have hc1 : c * ((3 : ℂ) + 4 * Complex.I) ^ n = 1 :=
      sub_eq_zero.mp (by simpa [hpow n, d, EuclideanSpace.single] using h0_eval 1)
    have hc_ne : c ≠ 0 := left_ne_zero_of_mul_eq_one hc0
    have heq_pow : ((3 : ℂ) + 4 * Complex.I) ^ n = (5 : ℂ) ^ n :=
      mul_left_cancel₀ hc_ne (hc1.trans hc0.symm)
    rw [rot34PowCoeffs_eq] at heq_pow
    have hre : ((rot34PowCoeffs n).1 : ℝ) = (5 : ℝ) ^ n := by
      have h := congrArg Complex.re heq_pow
      simpa [← Complex.ofReal_ofNat, ← Complex.ofReal_pow] using h
    have him : ((rot34PowCoeffs n).2 : ℝ) = 0 := by
      have h := congrArg Complex.im heq_pow
      simpa [← Complex.ofReal_ofNat, ← Complex.ofReal_pow] using h
    have h1 : (rot34PowCoeffs n).1 = (5 : ℤ) ^ n := by exact_mod_cast hre
    have h2 : (rot34PowCoeffs n).2 = 0 := by exact_mod_cast him
    have hmod := rot34PowCoeffs_mod_five n
    rw [h1, h2, mul_zero, add_zero] at hmod
    have hdvd : (5 : ℤ) ∣ (5 : ℤ) ^ n := dvd_pow_self 5 (by omega)
    omega
  have hex : ∃ v : EuclideanSpace ℂ (Fin 2),
      (c • (T ^ n) - ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_id (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  let D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    c • (T ^ n) - ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  have hDv_pos : 0 < ‖D v‖ := norm_pos_iff.mpr hv
  let r : ℝ := (|M| + 1) / ‖D v‖
  have hr_pos : 0 < r := div_pos (by positivity) hDv_pos
  have hv_ne : v ≠ 0 := fun hv0 ↦ hv (by simp [hv0])
  refine ⟨(r : ℂ) • v, smul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') hv_ne, ?_⟩
  have hsub : c • (T ^ n) ((r : ℂ) • v) - (r : ℂ) • v = (r : ℂ) • D v := by
    simp only [D, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_sub]
    rw [smul_comm]
  rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  dsimp only [r]
  rw [div_mul_cancel₀ _ hDv_pos.ne']
  linarith [le_abs_self M]

/-- On $\mathbb{C}^n$ with $n \ge 1$, the positive scalar operator $R \cdot \mathrm{id}$
($R > 0$) is uniformly rigid if and only if $R = 1$ (`main.tex:524–531`). -/
theorem isUniformlyRigidCLM_scalar_euclidean_iff {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    IsUniformlyRigidCLM ((R : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) ↔
      R = 1 := by
  let T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (R : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))
  constructor
  · intro hT
    obtain ⟨m, hm, _, hlim⟩ := hT.exists_strictMono_pos
    let e₀ : EuclideanSpace ℂ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, hn⟩ then (1 : ℂ) else 0)
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
      have hz := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h0
      simp [e₀] at hz
    have hpow : ∀ k : ℕ, T ^ m k =
        ((R : ℂ) ^ m k) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := fun k ↦ by
      change ((R : ℂ) • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) ^ m k =
        ((R : ℂ) ^ m k) • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
      rw [smul_pow, one_pow]
    have hv_lim : Filter.Tendsto (fun k ↦ ‖((R : ℂ) ^ m k - 1) • e₀‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hlim.mul_const ‖e₀‖)
      have hsub : ((R : ℂ) ^ m k - 1) • e₀ =
          (T ^ m k - ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) e₀ := by
        rw [sub_apply, hpow, smul_apply, sub_smul, one_smul]
        rfl
      rw [hsub]
      exact (T ^ m k - ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))).le_opNorm e₀
    have hnorm_lim : Filter.Tendsto (fun k ↦ ‖(R : ℂ) ^ m k - 1‖) Filter.atTop (nhds 0) := by
      simpa only [norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr he₀_ne), zero_div] using
        hv_lim.div_const ‖e₀‖
    have hR_lim : Filter.Tendsto (fun k ↦ R ^ m k) Filter.atTop (nhds 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine hnorm_lim.congr fun k ↦ ?_
      have hcast : ((R : ℂ) ^ m k - 1) = ((R ^ m k - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real]
    rcases lt_trichotomy R 1 with hlt | rfl | hgt
    · have hzero : Filter.Tendsto (fun k ↦ R ^ m k) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hR.le hlt).comp hm.tendsto_atTop
      exact False.elim (zero_ne_one (tendsto_nhds_unique hzero hR_lim))
    · rfl
    · have hinv : Filter.Tendsto (fun k ↦ (R⁻¹) ^ m k) Filter.atTop (nhds 1) := by
        simpa only [inv_one] using (hR_lim.inv₀ one_ne_zero).congr fun k ↦ (inv_pow R (m k)).symm
      have hzero : Filter.Tendsto (fun k ↦ (R⁻¹) ^ m k) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hR.le)
          (inv_lt_one_of_one_lt₀ hgt)).comp hm.tendsto_atTop
      exact False.elim (zero_ne_one (tendsto_nhds_unique hzero hinv))
  · rintro rfl
    rw [isUniformlyRigidCLM_iff]
    refine ⟨fun k : ℕ ↦ k, strictMono_id, tendsto_const_nhds.congr fun k ↦ Eq.symm ?_⟩
    have h1 : (((1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) ^ k =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
      rw [Complex.ofReal_one, one_smul]
      exact one_pow k
    simp only [h1, sub_self, norm_zero]

/-- On $\mathbb{C}^n$ with $n \ge 1$, the dilation $2 \cdot \mathrm{id}$ is uniformly super-rigid
yet not uniformly rigid (`main.tex:524–531`). -/
theorem exists_isUniformlySuperRigid_not_isUniformlyRigidCLM {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
      IsUniformlySuperRigid T ∧ ¬ IsUniformlyRigidCLM T := by
  let T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    ((2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))
  refine ⟨T, isUniformlySuperRigid_scalar_euclidean n two_pos, fun hur ↦ ?_⟩
  have h21 : (2 : ℝ) = 1 := (isUniformlyRigidCLM_scalar_euclidean_iff hn two_pos).mp hur
  norm_num at h21

end EuclideanDiagonalAndScalarExample

section ScalingAndCircleSeparation

private lemma smul_clm_pow_apply_usr {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (c : 𝕜) (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    ((c • T) ^ n) x = c ^ n • (T ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    conv_rhs => rw [pow_succ', pow_succ', mul_apply_eq_comp]
    rw [ih, smul_apply, map_smul, smul_smul]

/-- Lemma `` (`main.tex:533–536`): scaling a uniformly super-rigid operator by any
nonzero scalar preserves uniform super-rigidity. -/
theorem uniformlySuperRigid_smul_of_uniformlySuperRigid {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {c : 𝕜} (hc : c ≠ 0)
    (hT : IsUniformlySuperRigid T) :
    IsUniformlySuperRigid (c • T) := by
  obtain ⟨n, a, hn, hlim⟩ := isUniformlySuperRigid_iff.mp hT
  refine isUniformlySuperRigid_iff.mpr ⟨n, fun k ↦ a k * (c ^ n k)⁻¹, hn, ?_⟩
  refine hlim.congr fun k ↦ ?_
  have heq : a k • T ^ n k = (a k * (c ^ n k)⁻¹) • (c • T) ^ n k := by
    ext x
    simp only [smul_apply, smul_clm_pow_apply_usr, smul_smul, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero (n k) hc), mul_one]
  rw [heq]

/-- Nonzero scalar scaling preserves uniform super-rigidity: for $c \ne 0$, $T$ is uniformly
super-rigid if and only if $c \cdot T$ is uniformly super-rigid (`main.tex:533–541`). -/
theorem uniformlySuperRigid_iff_smul {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {c : 𝕜} (hc : c ≠ 0) :
    IsUniformlySuperRigid T ↔ IsUniformlySuperRigid (c • T) := by
  refine ⟨uniformlySuperRigid_smul_of_uniformlySuperRigid hc, fun h ↦ ?_⟩
  have hinv : c⁻¹ • (c • T) = T := by
    ext x
    simp [inv_smul_smul₀ hc]
  exact hinv ▸ uniformlySuperRigid_smul_of_uniformlySuperRigid (inv_ne_zero hc) h

private lemma exists_strictMono_uniform_pow_of_circle_mul {ι : Type*}
    {u : ι → ℂ} (hu : ∀ i : ι, ‖u i‖ = 1) {n : ℕ → ℕ} (hn : StrictMono n)
    {ζ : ℕ → Circle} {δ : ℕ → ℝ} (hδ_nonneg : ∀ k : ℕ, 0 ≤ δ k)
    (hδ_lim : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hζ_coord : ∀ᶠ k in Filter.atTop, ∀ i : ι, ‖(ζ k : ℂ) * (u i) ^ n k - 1‖ ≤ δ k) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ k : ℕ, 1 ≤ m k) ∧
      ∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ i : ι, ‖(u i) ^ m k - 1‖ ≤ ε := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hζ_coord
  obtain ⟨z, _, φ, hφ, hζ_lim⟩ := isSeqCompact_univ (x := ζ) (fun _ ↦ Set.mem_univ _)
  have hβ_lim : Filter.Tendsto (fun j ↦ (ζ (φ j) : ℂ)) Filter.atTop (nhds (z : ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hζ_lim
  have hδφ_lim : Filter.Tendsto (fun j ↦ δ (φ j)) Filter.atTop (nhds 0) :=
    hδ_lim.comp hφ.tendsto_atTop
  have hstep : ∀ (k M : ℕ), ∃ d : ℕ,
      M < d ∧ ∀ i : ι, ‖(u i) ^ d - 1‖ ≤ 1 / ((k : ℝ) + 1) := fun k M ↦ by
    let η : ℝ := 1 / (4 * ((k : ℝ) + 1))
    have hη : 0 < η := by positivity
    obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hβ_lim η hη).and (Metric.tendsto_nhds.mp hδφ_lim η hη))
    let j₁ : ℕ := max J₁ K₀
    have hj₁_K₀ : K₀ ≤ φ j₁ := (le_max_right J₁ K₀).trans (hφ.id_le j₁)
    have hj₁_J₁ : J₁ ≤ j₁ := le_max_left J₁ K₀
    obtain ⟨J₂, hJ₂⟩ := Filter.eventually_atTop.mp
      ((hn.comp hφ).tendsto_atTop (Filter.eventually_gt_atTop (n (φ j₁) + M)))
    let j₂ : ℕ := max (j₁ + 1) J₂
    have hj₂_K₀ : K₀ ≤ φ j₂ :=
      hj₁_K₀.trans (hφ.monotone ((Nat.le_succ j₁).trans (le_max_left _ _)))
    have hj₂_J₁ : J₁ ≤ j₂ := hj₁_J₁.trans ((Nat.le_succ j₁).trans (le_max_left _ _))
    have hn_le : n (φ j₁) ≤ n (φ j₂) :=
      (hn.comp hφ).monotone ((Nat.le_succ j₁).trans (le_max_left _ _))
    have hn_gt : n (φ j₁) + M < n (φ j₂) := hJ₂ j₂ (le_max_right _ _)
    refine ⟨n (φ j₂) - n (φ j₁), by omega, fun i ↦ ?_⟩
    let β₁ : ℂ := (ζ (φ j₁) : ℂ)
    let β₂ : ℂ := (ζ (φ j₂) : ℂ)
    have hprod_eq : ((u i) ^ (n (φ j₂) - n (φ j₁)) - 1) * (β₁ * (u i) ^ n (φ j₁)) =
        (β₁ - β₂) * (u i) ^ n (φ j₂) + (β₂ * (u i) ^ n (φ j₂) - 1) -
          (β₁ * (u i) ^ n (φ j₁) - 1) := by
      have hpow_add : (u i) ^ (n (φ j₂) - n (φ j₁)) * (u i) ^ n (φ j₁) = (u i) ^ n (φ j₂) := by
        rw [← pow_add, Nat.sub_add_cancel hn_le]
      linear_combination β₁ * hpow_add
    have hnorm_lhs : ‖(u i) ^ (n (φ j₂) - n (φ j₁)) - 1‖ =
        ‖((u i) ^ (n (φ j₂) - n (φ j₁)) - 1) * (β₁ * (u i) ^ n (φ j₁))‖ := by
      rw [norm_mul, norm_mul, Circle.norm_coe, norm_pow, hu i, one_pow, mul_one, mul_one]
    have hb₁_z : ‖β₁ - (z : ℂ)‖ < η := by simpa only [dist_eq_norm] using (hJ₁ j₁ hj₁_J₁).1
    have hb₂_z : ‖β₂ - (z : ℂ)‖ < η := by simpa only [dist_eq_norm] using (hJ₁ j₂ hj₂_J₁).1
    have hδ₁ : δ (φ j₁) < η := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nonneg _)] using (hJ₁ j₁ hj₁_J₁).2
    have hδ₂ : δ (φ j₂) < η := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nonneg _)] using (hJ₁ j₂ hj₂_J₁).2
    have hb_diff : ‖β₁ - β₂‖ ≤ 2 * η := by
      have htri : ‖β₁ - β₂‖ ≤ ‖β₁ - (z : ℂ)‖ + ‖β₂ - (z : ℂ)‖ := by
        simpa only [sub_sub_sub_cancel_right] using norm_sub_le (β₁ - (z : ℂ)) (β₂ - (z : ℂ))
      linarith
    have h4η : 4 * η = 1 / ((k : ℝ) + 1) := by
      dsimp only [η]
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk0]
    have htri1 := norm_sub_le ((β₁ - β₂) * (u i) ^ n (φ j₂) + (β₂ * (u i) ^ n (φ j₂) - 1))
      (β₁ * (u i) ^ n (φ j₁) - 1)
    have htri2 := norm_add_le ((β₁ - β₂) * (u i) ^ n (φ j₂)) (β₂ * (u i) ^ n (φ j₂) - 1)
    have hmul_u : ‖(β₁ - β₂) * (u i) ^ n (φ j₂)‖ = ‖β₁ - β₂‖ := by
      rw [norm_mul, norm_pow, hu i, one_pow, mul_one]
    have hc1 : ‖β₁ * (u i) ^ n (φ j₁) - 1‖ ≤ δ (φ j₁) := hK₀ (φ j₁) hj₁_K₀ i
    have hc2 : ‖β₂ * (u i) ^ n (φ j₂) - 1‖ ≤ δ (φ j₂) := hK₀ (φ j₂) hj₂_K₀ i
    rw [hnorm_lhs, hprod_eq]
    linarith
  choose step hstep_lt hstep_le using hstep
  let m : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev ↦ step (k + 1) prev)
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ hstep_lt (k + 1) (m k)
  have hm_pos : ∀ k : ℕ, 1 ≤ m k := fun k ↦
    (Nat.succ_le_of_lt (hstep_lt 0 0)).trans (hm_strict.monotone (Nat.zero_le k))
  have hm_bound : ∀ (k : ℕ) (i : ι), ‖(u i) ^ m k - 1‖ ≤ 1 / ((k : ℝ) + 1) := fun k i ↦ by
    cases k with
    | zero => exact hstep_le 0 0 i
    | succ k => simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hstep_le (k + 1) (m k) i
  refine ⟨m, hm_strict, hm_pos, fun ε hε ↦ ?_⟩
  have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [Metric.tendsto_nhds.mp hinv ε hε] with k hk i
  have hk_le : 1 / ((k : ℝ) + 1) ≤ ε := by
    have hpos_k : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hpos_k] using hk.le
  exact (hm_bound k i).trans hk_le

/-- For a nonempty index type $\iota$, $1 \le p \le \infty$, and a constant-modulus family
$d \in \ell^\infty(\iota, \mathbb{C})$ with $\|d_i\| = R > 0$ for all $i \in \iota$, the diagonal
operator `lp.diagonalCLM d` is uniformly super-rigid if and only if its unimodular rescaling
`lp.diagonalCLM ((R⁻¹ : ℂ) • d)` is uniformly rigid (`main.tex:546–555`). -/
theorem isUniformlySuperRigid_diagonalCLM_iff {ι : Type*} [Nonempty ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℓ^∞(ι, ℂ)} {R : ℝ} (hR : 0 < R)
    (hd : ∀ i : ι, ‖d i‖ = R) :
    IsUniformlySuperRigid (lp.diagonalCLM (p := p) d) ↔
      IsUniformlyRigidCLM (lp.diagonalCLM (p := p) ((R⁻¹ : ℂ) • d)) := by
  have hR_ne : (R⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
  refine ⟨fun husr ↦ ?_, fun hur ↦ ?_⟩
  · let u : ℓ^∞(ι, ℂ) := (R⁻¹ : ℂ) • d
    have hu_norm : ∀ i : ι, ‖u i‖ = 1 := fun i ↦ by
      simp only [u, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hR.le, hd i, inv_mul_cancel₀ hR.ne']
    have hd_eq : ∀ i : ι, d i = (R : ℂ) * u i := fun i ↦ by
      simp only [u, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_mul]
    obtain ⟨n, c, hn, _, hlim⟩ := husr.exists_strictMono_pos
    let e : ℕ → ℝ := fun k ↦
      ‖c k • (lp.diagonalCLM (p := p) d) ^ n k - ContinuousLinearMap.id ℂ ℓ^p(ι, ℂ)‖
    have he_coord : ∀ (k : ℕ) (i : ι), ‖(c k * (R : ℂ) ^ n k) * (u i) ^ n k - 1‖ ≤ e k :=
      fun k i ↦ by
        have h1 : e k = ‖c k • d ^ n k - 1‖ := by
          simp only [e, lp.diagonalCLM_pow, ← lp.diagonalCLM_smul, ← lp.diagonalCLM_one,
            ← lp.diagonalCLM_sub, lp.norm_diagonalCLM]
        rw [h1]
        refine (le_of_eq ?_).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero _ i)
        simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.infty_coeFn_pow, Pi.pow_apply, lp.infty_coeFn_one, Pi.one_apply, hd_eq i, mul_pow,
          mul_assoc]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let α : ℕ → ℂ := fun k ↦ c k * (R : ℂ) ^ n k
    have hα_norm_sub : ∀ k : ℕ, |‖α k‖ - 1| ≤ e k := fun k ↦ by
      have h1 : ‖α k * (u i₀) ^ n k‖ = ‖α k‖ := by
        rw [norm_mul, norm_pow, hu_norm i₀, one_pow, mul_one]
      simpa only [h1, norm_one] using
        (abs_norm_sub_norm_le (α k * (u i₀) ^ n k) 1).trans (he_coord k i₀)
    have hα_norm_lim : Filter.Tendsto (fun k ↦ ‖α k‖) Filter.atTop (nhds 1) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ abs_nonneg _) hα_norm_sub hlim)
    have hα_ne : ∀ᶠ k in Filter.atTop, α k ≠ 0 :=
      (hα_norm_lim.eventually_ne one_ne_zero).mono fun k hk h0 ↦ hk (by simp [h0])
    let ζ : ℕ → Circle := fun k ↦
      if h : α k = 0 then 1
      else ⟨α k / (‖α k‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
        have hpos : 0 < ‖α k‖ := norm_pos_iff.mpr h
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']⟩
    have hζ_sub : ∀ᶠ k in Filter.atTop, ‖(ζ k : ℂ) - α k‖ ≤ |‖α k‖ - 1| := by
      filter_upwards [hα_ne] with k hk
      have hpos : 0 < ‖α k‖ := norm_pos_iff.mpr hk
      have hζk : (ζ k : ℂ) = α k / (‖α k‖ : ℂ) := by simp [ζ, hk]
      have hcalc : α k / (‖α k‖ : ℂ) - α k = ((1 - ‖α k‖ : ℝ) : ℂ) * (α k / (‖α k‖ : ℂ)) := by
        have hne_c : (‖α k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        push_cast
        field_simp [hne_c]
      rw [hζk, hcalc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
    let δ : ℕ → ℝ := fun k ↦ |‖α k‖ - 1| + e k
    have hδ_lim : Filter.Tendsto δ Filter.atTop (nhds 0) := by
      have hα_abs : Filter.Tendsto (fun k ↦ |‖α k‖ - 1|) Filter.atTop (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hα_norm_lim
      simpa only [add_zero] using hα_abs.add hlim
    have hζ_coord : ∀ᶠ k in Filter.atTop, ∀ i : ι, ‖(ζ k : ℂ) * (u i) ^ n k - 1‖ ≤ δ k := by
      filter_upwards [hζ_sub] with k hk i
      have hdecomp : (ζ k : ℂ) * (u i) ^ n k - 1 =
          ((ζ k : ℂ) - α k) * (u i) ^ n k + (α k * (u i) ^ n k - 1) := by ring
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, hu_norm i, one_pow, mul_one]
      exact add_le_add hk (he_coord k i)
    exact (lp.isUniformlyRigidCLM_diagonalCLM_iff u).mpr
      (exists_strictMono_uniform_pow_of_circle_mul hu_norm hn
        (fun k ↦ add_nonneg (abs_nonneg _) (norm_nonneg _)) hδ_lim hζ_coord)
  · have hsmul : IsUniformlySuperRigid ((R⁻¹ : ℂ) • lp.diagonalCLM (p := p) d) := by
      rw [← lp.diagonalCLM_smul]
      exact isUniformlyRigidCLM_implies_isUniformlySuperRigid hur
    exact (uniformlySuperRigid_iff_smul hR_ne).mpr hsmul

/-- Bounded diagonal coefficient sequence $k \mapsto R e^{2 \pi i \theta_k}$ in
$\ell^\infty(\mathbb{N}, \mathbb{C})$. -/
noncomputable def circleDiagSeq (R : ℝ) (θ : ℕ → ℝ) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun k ↦ (R : ℂ) * (Circle.exp (2 * Real.pi * θ k) : ℂ),
    memℓp_infty ⟨|R|, fun _ ⟨k, hk⟩ ↦ hk ▸ (show ‖(R : ℂ) *
      (Circle.exp (2 * Real.pi * θ k) : ℂ)‖ = |R| by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]).le⟩⟩

/-- Coordinate formula for `Papers.arxiv_2108_01424.circleDiagSeq`. -/
@[simp, grind =]
theorem circleDiagSeq_apply (R : ℝ) (θ : ℕ → ℝ) (k : ℕ) :
    circleDiagSeq R θ k = (R : ℂ) * (Circle.exp (2 * Real.pi * θ k) : ℂ) :=
  rfl

/-- For $1 \le p \le \infty$ and $R > 0$, the diagonal multiplier on
$\ell^p(\mathbb{N}, \mathbb{C})$ with entries $R e^{2\pi i \theta_k}$ is uniformly super-rigid if
and only if its unimodular rescaling $R^{-1} T$ is uniformly rigid (`main.tex:546–555`). -/
theorem isUniformlySuperRigid_circleDiag_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ} (hR : 0 < R)
    (θ : ℕ → ℝ) :
    IsUniformlySuperRigid (lp.diagonalCLM (p := p) (circleDiagSeq R θ)) ↔
      IsUniformlyRigidCLM ((R⁻¹ : ℂ) • lp.diagonalCLM (p := p) (circleDiagSeq R θ)) := by
  have hd : ∀ k : ℕ, ‖circleDiagSeq R θ k‖ = R := fun k ↦ by
    rw [circleDiagSeq_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Circle.norm_coe, mul_one]
  rw [← lp.diagonalCLM_smul]
  exact isUniformlySuperRigid_diagonalCLM_iff hR hd

/-- For $1 \le p < \infty$ and $R > 0$, the diagonal multiplier on
$\ell^p(\mathbb{N}, \mathbb{C})$ with entries $R e^{2\pi i \theta_k}$ is always super-rigid. -/
theorem isSuperRigid_circleDiag {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {R : ℝ} (hR : 0 < R)
    (θ : ℕ → ℝ) :
    IsSuperRigid (lp.diagonalCLM (p := p) (circleDiagSeq R θ)) := by
  have hd : ∀ k : ℕ, ‖circleDiagSeq R θ k‖ = R := fun k ↦ by
    rw [circleDiagSeq_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Circle.norm_coe, mul_one]
  exact isSuperRigid_diagonalCLM_of_norm_eq hp_top hR hd

/-- General `liminf` criterion from `main.tex:548`: if
$\liminf_{n \to \infty} \sup_{k \in \mathbb{N}} \|e^{2\pi i n \theta_k} - 1\| > 0$, then the
diagonal multiplier on $\ell^p(\mathbb{N}, \mathbb{C})$ with entries $R e^{2\pi i \theta_k}$
($R > 0$) is not uniformly super-rigid. -/
theorem not_isUniformlySuperRigid_circleDiag_of_pos_liminf {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ} (hR : 0 < R) {θ : ℕ → ℝ}
    (hlim : 0 < Filter.liminf
      (fun n : ℕ ↦ ⨆ k : ℕ, ‖(Circle.exp (2 * Real.pi * θ k) : ℂ) ^ n - 1‖) Filter.atTop) :
    ¬ IsUniformlySuperRigid (lp.diagonalCLM (p := p) (circleDiagSeq R θ)) := by
  intro husr
  have hur := (isUniformlySuperRigid_circleDiag_iff hR θ).mp husr
  rw [← lp.diagonalCLM_smul, lp.isUniformlyRigidCLM_diagonalCLM_iff] at hur
  obtain ⟨n, hm, _, hbound⟩ := hur
  let u : ℕ → ℝ := fun m ↦ ⨆ k : ℕ, ‖(Circle.exp (2 * Real.pi * θ k) : ℂ) ^ m - 1‖
  have hu_nonneg : ∀ m : ℕ, 0 ≤ u m := fun m ↦ Real.iSup_nonneg fun k ↦ norm_nonneg _
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_nonneg)⟩
  let b : ℝ := Filter.liminf u Filter.atTop
  have hev_gt : ∀ᶠ m in Filter.atTop, b / 2 < u m :=
    Filter.eventually_lt_of_lt_liminf (half_lt_self hlim) hbdd_below
  have hev_le : ∀ᶠ k in Filter.atTop, ∀ i : ℕ,
      ‖(((R⁻¹ : ℂ) • circleDiagSeq R θ) i) ^ n k - 1‖ ≤ b / 4 :=
    hbound (b / 4) (by linarith)
  have hev_m : ∀ᶠ k in Filter.atTop, b / 2 < u (n k) := hm.tendsto_atTop.eventually hev_gt
  obtain ⟨k, hgt, hle⟩ := (hev_m.and hev_le).exists
  have hsup_le : u (n k) ≤ b / 4 := by
    dsimp only [u]
    refine ciSup_le fun i ↦ ?_
    have hdk : ((R⁻¹ : ℂ) • circleDiagSeq R θ) i = (Circle.exp (2 * Real.pi * θ i) : ℂ) := by
      simp [circleDiagSeq_apply, ← mul_assoc, inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr hR.ne')]
    rw [← hdk]
    exact hle i
  linarith

/-- On $\ell^p(\mathbb{N}, \mathbb{C})$ ($1 \le p < \infty$), the diagonal operator with entries
$\lambda_k = R e^{2\pi i / (k + 1)}$ ($R > 0$) is super-rigid yet not uniformly super-rigid
(`main.tex:543–555`). -/
theorem exists_isSuperRigid_not_isUniformlySuperRigid {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {R : ℝ} (hR : 0 < R) :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p,
      IsSuperRigid T ∧ ¬ IsUniformlySuperRigid T := by
  let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let d : ℓ^∞(ℕ, ℂ) := circleDiagSeq R θ
  let T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := lp.diagonalCLM (p := p) d
  have hd : ∀ k : ℕ, ‖d k‖ = R := fun k ↦ by
    rw [circleDiagSeq_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Circle.norm_coe, mul_one]
  refine ⟨T, isSuperRigid_diagonalCLM_of_norm_eq hp_top hR hd, fun husr ↦ ?_⟩
  have hur : IsUniformlyRigidCLM ((R⁻¹ : ℂ) • T) :=
    (isUniformlySuperRigid_circleDiag_iff hR θ).mp husr
  rw [← lp.diagonalCLM_smul, lp.isUniformlyRigidCLM_diagonalCLM_iff] at hur
  obtain ⟨n, _, hpos, hbound⟩ := hur
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hbound 1 zero_lt_one)
  let m : ℕ := n N
  have hm_pos : 1 ≤ m := hpos N
  let k : ℕ := 2 * m - 1
  have hk_succ : (k : ℝ) + 1 = 2 * (m : ℝ) := by
    have hnat : k + 1 = 2 * m := by dsimp only [k]; omega
    exact_mod_cast hnat
  have hexp : (Circle.exp (2 * Real.pi * θ k)) ^ m = Circle.exp Real.pi := by
    rw [← Circle.exp_natCast_mul]
    congr 1
    dsimp only [θ]
    rw [hk_succ]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_ne]
  have hcoe : (Circle.exp (2 * Real.pi * θ k) : ℂ) ^ m = (-1 : ℂ) := by
    have h1 := congrArg (fun z : Circle ↦ (z : ℂ)) hexp
    simpa [Complex.exp_pi_mul_I] using h1
  have hu_k : (((R⁻¹ : ℂ) • d) k) ^ m = (-1 : ℂ) := by
    have hdk : ((R⁻¹ : ℂ) • d) k = (Circle.exp (2 * Real.pi * θ k) : ℂ) := by
      simp [d, circleDiagSeq_apply, ← mul_assoc, inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr hR.ne')]
    rw [hdk, hcoe]
  have hle := hN N le_rfl k
  change ‖(((R⁻¹ : ℂ) • d) k) ^ m - 1‖ ≤ 1 at hle
  rw [hu_k] at hle
  norm_num at hle

end ScalingAndCircleSeparation

section Permanence

private lemma conjugate_pow_apply_usr {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (n : ℕ) (y : Y) :
    (S ^ n) y = e ((T ^ n) (e.symm y)) := by
  have hpow : ∀ (m : ℕ) (x : X), (S ^ m) (e x) = e ((T ^ m) x) := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih, hconj]
  simpa only [e.apply_symm_apply] using hpow n (e.symm y)

private lemma isUniformlySuperRigid_of_conjugate {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, S (e x) = e (T x)) (hT : IsUniformlySuperRigid T) :
    IsUniformlySuperRigid S := by
  obtain ⟨n, c, hn, hlim⟩ := isUniformlySuperRigid_iff.mp hT
  refine isUniformlySuperRigid_iff.mpr ⟨n, c, hn, ?_⟩
  let A : ℕ → X →L[𝕜] X := fun k ↦ c k • T ^ n k
  let B : ℕ → Y →L[𝕜] Y := fun k ↦ c k • S ^ n k
  have hzero : Filter.Tendsto (fun k ↦
      ‖(e : X →L[𝕜] Y)‖ * ‖A k - ContinuousLinearMap.id 𝕜 X‖ * ‖(e.symm : Y →L[𝕜] X)‖)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul] using
      ((hlim.const_mul ‖(e : X →L[𝕜] Y)‖).mul_const ‖(e.symm : Y →L[𝕜] X)‖)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hzero
  have heq : B k - ContinuousLinearMap.id 𝕜 Y =
      (e : X →L[𝕜] Y) ∘L (A k - ContinuousLinearMap.id 𝕜 X) ∘L (e.symm : Y →L[𝕜] X) := by
    ext y
    simp only [A, B, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      conjugate_pow_apply_usr hconj (n k) y, ← e.map_smul, e.apply_symm_apply, map_sub]
  rw [heq]
  calc
    ‖(e : X →L[𝕜] Y) ∘L (A k - ContinuousLinearMap.id 𝕜 X) ∘L (e.symm : Y →L[𝕜] X)‖
      ≤ ‖(e : X →L[𝕜] Y)‖ *
          ‖(A k - ContinuousLinearMap.id 𝕜 X) ∘L (e.symm : Y →L[𝕜] X)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(e : X →L[𝕜] Y)‖ *
          (‖A k - ContinuousLinearMap.id 𝕜 X‖ * ‖(e.symm : Y →L[𝕜] X)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖(e : X →L[𝕜] Y)‖ * ‖A k - ContinuousLinearMap.id 𝕜 X‖ * ‖(e.symm : Y →L[𝕜] X)‖ :=
        (mul_assoc _ _ _).symm

/-- Similarity proposition (`main.tex:559–563`): topological linear conjugacy preserves uniform
super-rigidity. -/
theorem uniformlySuperRigid_iff_of_similar {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : S ∘L (e : X →L[𝕜] Y) = (e : X →L[𝕜] Y) ∘L T) :
    IsUniformlySuperRigid T ↔ IsUniformlySuperRigid S := by
  have hpt : ∀ x : X, S (e x) = e (T x) := clm_conjugate_comp_iff.mp hconj
  have hsymm : ∀ y : Y, T (e.symm y) = e.symm (S y) := fun y ↦ by
    apply e.injective
    rw [← hpt, e.apply_symm_apply, e.apply_symm_apply]
  exact ⟨isUniformlySuperRigid_of_conjugate hpt, isUniformlySuperRigid_of_conjugate hsymm⟩

private lemma opNorm_pow_le_of_le_usr {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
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

private lemma clm_pow_sub_one_usr {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (A : X →L[𝕜] X) (p : ℕ) :
    A ^ p - ContinuousLinearMap.id 𝕜 X =
      (∑ i ∈ Finset.range p, A ^ i) * (A - ContinuousLinearMap.id 𝕜 X) := by
  ext x
  simp only [sub_apply, ContinuousLinearMap.id_apply, mul_apply_eq_comp, FunLike.coe_sum,
    Finset.sum_apply]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [pow_succ, mul_apply_eq_comp, map_sub]
    abel

/-- Every power $T^p$ ($p \in \mathbb{N}$) of a uniformly super-rigid operator $T$ is uniformly
super-rigid (`main.tex:590–601`). -/
theorem IsUniformlySuperRigid.pow {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} (hT : IsUniformlySuperRigid T)
    (p : ℕ) : IsUniformlySuperRigid (T ^ p) := by
  obtain ⟨n, c, hn, hlim⟩ := isUniformlySuperRigid_iff.mp hT
  refine isUniformlySuperRigid_iff.mpr ⟨n, fun k ↦ (c k) ^ p, hn, ?_⟩
  let A : ℕ → X →L[𝕜] X := fun k ↦ c k • T ^ n k
  have hsub_bdd : ∃ C : ℝ, ∀ k : ℕ, ‖A k - ContinuousLinearMap.id 𝕜 X‖ ≤ C := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun k ↦ max ‖A k - ContinuousLinearMap.id 𝕜 X‖ 1), fun k ↦ ?_⟩
    rcases le_or_gt N k with hk | hk
    · have hk1 : ‖A k - ContinuousLinearMap.id 𝕜 X‖ ≤ 1 := by
        have hdist := (hN k hk).le
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hdist
      exact hk1.trans ((le_max_right _ 1).trans (Finset.le_sup' (fun j ↦
        max ‖A j - ContinuousLinearMap.id 𝕜 X‖ 1) (Finset.mem_range.mpr (Nat.succ_pos N))))
    · exact (le_max_left _ 1).trans (Finset.le_sup' (fun j ↦
        max ‖A j - ContinuousLinearMap.id 𝕜 X‖ 1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))
  obtain ⟨C, hC⟩ := hsub_bdd
  let M : ℝ := max (C + ‖ContinuousLinearMap.id 𝕜 X‖) 1
  have hM1 : 1 ≤ M := le_max_right _ 1
  have hMA : ∀ k : ℕ, ‖A k‖ ≤ M := fun k ↦ by
    have htri : ‖A k‖ ≤ ‖A k - ContinuousLinearMap.id 𝕜 X‖ + ‖ContinuousLinearMap.id 𝕜 X‖ :=
      (norm_le_norm_sub_add (A k) (ContinuousLinearMap.id 𝕜 X))
    exact htri.trans ((add_le_add_left (hC k) _).trans (le_max_left _ 1))
  have hbound : Filter.Tendsto
      (fun k ↦ ((p : ℝ) * M ^ p) * ‖A k - ContinuousLinearMap.id 𝕜 X‖) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hlim.const_mul ((p : ℝ) * M ^ p)
  have hp_lim : Filter.Tendsto (fun k ↦ ‖A k ^ p - ContinuousLinearMap.id 𝕜 X‖)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
    rw [clm_pow_sub_one_usr]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      ‖∑ i ∈ Finset.range p, A k ^ i‖ ≤ ∑ i ∈ Finset.range p, ‖A k ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range p, M ^ p := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact (opNorm_pow_le_of_le_usr hM1 (hMA k) i).trans
            (pow_le_pow_right₀ hM1 (Finset.mem_range.mp hi).le)
      _ = (p : ℝ) * M ^ p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine hp_lim.congr fun k ↦ ?_
  dsimp only [A]
  rw [smul_pow, ← pow_mul, mul_comm (n k) p, pow_mul]

/-- If $T^p$ is uniformly super-rigid for some $p \ge 1$, then $T$ is uniformly super-rigid. -/
theorem isUniformlySuperRigid_of_pow {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {p : ℕ} (hp : 1 ≤ p)
    (hTp : IsUniformlySuperRigid (T ^ p)) : IsUniformlySuperRigid T := by
  obtain ⟨m, c, hm, hlim⟩ := isUniformlySuperRigid_iff.mp hTp
  have hmul : StrictMono (fun k ↦ p * m k) := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (hm h) hp
  refine isUniformlySuperRigid_iff.mpr ⟨fun k ↦ p * m k, c, hmul, ?_⟩
  exact hlim.congr fun k ↦ by rw [← pow_mul]

/-- Theorem `` (`main.tex:585–601`): for any fixed integer $p \ge 1$, an operator $T$
is uniformly super-rigid if and only if $T^p$ is uniformly super-rigid. -/
theorem uniformlySuperRigid_pow_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℕ} (hp : 1 ≤ p) (T : X →L[𝕜] X) :
    IsUniformlySuperRigid T ↔ IsUniformlySuperRigid (T ^ p) :=
  ⟨fun hT ↦ hT.pow p, isUniformlySuperRigid_of_pow hp⟩

/-- Theorem `` (`main.tex:585–588`): an operator $T$ is uniformly super-rigid if and
only if $T^p$ is uniformly super-rigid for all $p \ge 2$. -/
theorem uniformlySuperRigid_iff_forall_pow {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (T : X →L[𝕜] X) :
    IsUniformlySuperRigid T ↔ ∀ p : ℕ, 2 ≤ p → IsUniformlySuperRigid (T ^ p) :=
  ⟨fun hT p _ ↦ hT.pow p,
    fun h ↦ isUniformlySuperRigid_of_pow (by decide : 1 ≤ 2) (h 2 le_rfl)⟩

/-- Uniform super-rigidity transfers from a real seminormed operator $T$ to its complexification
`T.complexify`. -/
theorem IsUniformlySuperRigid.complexify {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X →L[ℝ] X} (hT : IsUniformlySuperRigid T) :
    IsUniformlySuperRigid T.complexify := by
  obtain ⟨n, c, hn, hlim⟩ := isUniformlySuperRigid_iff.mp hT
  refine isUniformlySuperRigid_iff.mpr ⟨n, fun k ↦ (c k : ℂ), hn, hlim.congr fun k ↦ ?_⟩
  have hsub : (c k • T ^ n k - ContinuousLinearMap.id ℝ X).complexify =
      (c k : ℂ) • T.complexify ^ n k -
        ContinuousLinearMap.id ℂ (TauCeti.Complexification X) := by
    ext z <;> simp [← ContinuousLinearMap.complexify_pow]
  rw [← ContinuousLinearMap.norm_complexify (c k • T ^ n k - ContinuousLinearMap.id ℝ X), hsub]

end Permanence

section FullSpectrumAndInvertibility

/-- If $(n_k, c_k)$ witnesses uniform super-rigidity of $T$ on a Banach space $X$ and
$\mu \in \sigma(T)$, then $c_k \mu^{n_k} - 1 \to 0$. -/
theorem IsUniformlySuperRigid.tendsto_sub_one_of_mem_spectrum {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {T : X →L[𝕜] X} {n : ℕ → ℕ} {c : ℕ → 𝕜}
    (hlim : Filter.Tendsto (fun k ↦ ‖c k • T ^ n k - ContinuousLinearMap.id 𝕜 X‖)
      Filter.atTop (nhds 0))
    {μ : 𝕜} (hμ : μ ∈ spectrum 𝕜 T) :
    Filter.Tendsto (fun k ↦ c k * μ ^ n k - 1) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hzero : Filter.Tendsto
      (fun k ↦ ‖c k • T ^ n k - ContinuousLinearMap.id 𝕜 X‖ * ‖(1 : X →L[𝕜] X)‖)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hlim.mul_const ‖(1 : X →L[𝕜] X)‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hzero
  let p : Polynomial 𝕜 := Polynomial.C (c k) * Polynomial.X ^ n k - (1 : Polynomial 𝕜)
  have hmem : Polynomial.eval μ p ∈ spectrum 𝕜 (Polynomial.aeval T p) :=
    spectrum.subset_polynomial_aeval T p ⟨μ, hμ, rfl⟩
  have heval : Polynomial.eval μ p = c k * μ ^ n k - 1 := by simp [p]
  have haeval : Polynomial.aeval T p = c k • T ^ n k - ContinuousLinearMap.id 𝕜 X := by
    simp only [p, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_one,
      Algebra.smul_def]
    rfl
  rw [heval, haeval] at hmem
  exact spectrum.norm_le_norm_mul_of_mem hmem

/-- Zero never belongs to the spectrum of a uniformly super-rigid operator on a Banach space. -/
theorem IsUniformlySuperRigid.zero_notMem_spectrum {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : IsUniformlySuperRigid T) : (0 : 𝕜) ∉ spectrum 𝕜 T := by
  intro h0
  obtain ⟨n, c, _, hpos, hlim⟩ := hT.exists_strictMono_pos
  have hsub := IsUniformlySuperRigid.tendsto_sub_one_of_mem_spectrum hlim h0
  have hneg : Filter.Tendsto (fun k ↦ c k * (0 : 𝕜) ^ n k - 1) Filter.atTop (nhds (-1 : 𝕜)) :=
    tendsto_const_nhds.congr fun k ↦ by
      have hnk : n k ≠ 0 := (Nat.zero_lt_one.trans_le (hpos k)).ne'
      simp [zero_pow hnk]
  have heq : (0 : 𝕜) = -1 := tendsto_nhds_unique hsub hneg
  have h01 : (0 : 𝕜) = 1 := by simpa only [neg_zero, neg_neg] using congrArg Neg.neg heq
  exact zero_ne_one h01

/-- Any two elements of the spectrum of a uniformly super-rigid operator on a Banach space have
equal norm (`main.tex:610–642`). -/
theorem IsUniformlySuperRigid.norm_eq_of_mem_spectrum {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : IsUniformlySuperRigid T) {μ₁ μ₂ : 𝕜} (h₁ : μ₁ ∈ spectrum 𝕜 T)
    (h₂ : μ₂ ∈ spectrum 𝕜 T) : ‖μ₁‖ = ‖μ₂‖ := by
  obtain ⟨n, c, hn, hpos, hlim⟩ := hT.exists_strictMono_pos
  have hsub₁ := IsUniformlySuperRigid.tendsto_sub_one_of_mem_spectrum hlim h₁
  have hsub₂ := IsUniformlySuperRigid.tendsto_sub_one_of_mem_spectrum hlim h₂
  have hnorm₁ : Filter.Tendsto (fun k ↦ ‖c k‖ * ‖μ₁‖ ^ n k) Filter.atTop (nhds 1) := by
    simpa only [sub_add_cancel, zero_add, norm_mul, norm_pow, norm_one] using
      (hsub₁.add_const 1).norm
  have hnorm₂ : Filter.Tendsto (fun k ↦ ‖c k‖ * ‖μ₂‖ ^ n k) Filter.atTop (nhds 1) := by
    simpa only [sub_add_cancel, zero_add, norm_mul, norm_pow, norm_one] using
      (hsub₂.add_const 1).norm
  exact eq_of_tendsto_mul_pow_one hn hpos (norm_nonneg _) (norm_nonneg _) hnorm₁ hnorm₂

/-- Theorem `` (`main.tex:610–614`): if $T$ is uniformly super-rigid on a Banach space
over $\mathbb{K}$, then its spectrum is contained in a circle
$\{\mu \in \mathbb{K} \mid \|\mu\| = R\}$ of radius $R > 0$. -/
theorem spectrum_subset_circle_of_isUniformlySuperRigid {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {T : X →L[𝕜] X} (hT : IsUniformlySuperRigid T) :
    ∃ R : ℝ, 0 < R ∧ ∀ μ ∈ spectrum 𝕜 T, ‖μ‖ = R :=
  exists_pos_radius_of_const_norm (fun μ : 𝕜 ↦ μ ∈ spectrum 𝕜 T) (fun μ ↦ ‖μ‖)
    (fun _ hμ ↦ norm_pos_iff.mpr fun h0 ↦ hT.zero_notMem_spectrum (h0 ▸ hμ))
    (fun _ _ h₁ h₂ ↦ hT.norm_eq_of_mem_spectrum h₁ h₂)

/-- If $T$ is uniformly super-rigid on a real Banach space, then the complex spectrum of its
complexification `T.complexify` is contained in a circle $\{z \in \mathbb{C} \mid \|z\| = R\}$
of radius $R > 0$. -/
theorem spectrum_complexify_subset_circle_of_isUniformlySuperRigid {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {T : X →L[ℝ] X}
    (hT : IsUniformlySuperRigid T) :
    ∃ R : ℝ, 0 < R ∧ ∀ μ ∈ spectrum ℂ T.complexify, ‖μ‖ = R :=
  spectrum_subset_circle_of_isUniformlySuperRigid hT.complexify

/-- Remark (`main.tex:644–650`): on any nontrivial complex normed space, for $\lambda \in
\mathbb{C}$ with $\|\lambda\| = R > 0$, the scalar operator $\lambda \cdot \mathrm{id}$ is
uniformly super-rigid and has spectrum $\{\lambda\} \subsetneq \{z \in \mathbb{C} \mid \|z\| = R\}$,
strictly excluding $-\lambda$. -/
theorem strict_ssubset_spectrum_scalar {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {lam : ℂ} {R : ℝ} (hR : 0 < R) (hlam : ‖lam‖ = R) :
    IsUniformlySuperRigid (lam • ContinuousLinearMap.id ℂ X) ∧
      spectrum ℂ (lam • ContinuousLinearMap.id ℂ X) = {lam} ∧
      spectrum ℂ (lam • ContinuousLinearMap.id ℂ X) ⊂ {z : ℂ | ‖z‖ = R} ∧
      (-lam ∈ {z : ℂ | ‖z‖ = R} ∧ -lam ∉ spectrum ℂ (lam • ContinuousLinearMap.id ℂ X)) := by
  let T : X →L[ℂ] X := lam • ContinuousLinearMap.id ℂ X
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp (hlam ▸ hR)
  have hT_usr : IsUniformlySuperRigid T := by
    rw [isUniformlySuperRigid_iff]
    refine ⟨fun k : ℕ ↦ k, fun k ↦ (lam⁻¹) ^ k, strictMono_id,
      tendsto_const_nhds.congr fun k ↦ Eq.symm ?_⟩
    have hpow : T ^ k = (lam ^ k) • ContinuousLinearMap.id ℂ X := by
      change (lam • (1 : X →L[ℂ] X)) ^ k = (lam ^ k) • (1 : X →L[ℂ] X)
      rw [smul_pow, one_pow]
    have hmul : (lam⁻¹) ^ k • T ^ k = ContinuousLinearMap.id ℂ X := by
      rw [hpow, smul_smul, ← mul_pow, inv_mul_cancel₀ hlam_ne, one_pow, one_smul]
    rw [hmul, sub_self, norm_zero]
  have hid_ne : (1 : X →L[ℂ] X) ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    intro h0
    have h1 := DFunLike.congr_fun h0 x
    simp only [one_apply_eq_self, zero_apply] at h1
    exact hx h1
  have hspec : spectrum ℂ T = {lam} := by
    ext μ
    rw [spectrum.mem_iff, Set.mem_singleton_iff]
    have halg : algebraMap ℂ (X →L[ℂ] X) μ - T = (μ - lam) • (1 : X →L[ℂ] X) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_smul]
      rfl
    rw [halg]
    constructor
    · intro hnot
      by_contra hne
      apply hnot
      have hsub_ne : μ - lam ≠ 0 := sub_ne_zero.mpr hne
      refine ⟨⟨(μ - lam) • (1 : X →L[ℂ] X), (μ - lam)⁻¹ • (1 : X →L[ℂ] X), ?_, ?_⟩, rfl⟩
      · rw [smul_mul_smul_comm, mul_inv_cancel₀ hsub_ne, one_smul, mul_one]
      · rw [smul_mul_smul_comm, inv_mul_cancel₀ hsub_ne, one_smul, mul_one]
    · rintro rfl ⟨u, hu⟩
      have hu0 : (u : X →L[ℂ] X) = 0 := hu.trans (by simp)
      have h1 := u.val_inv
      rw [hu0, zero_mul] at h1
      exact hid_ne h1.symm
  have hneg_mem : -lam ∈ {z : ℂ | ‖z‖ = R} := by simp [hlam]
  have hneg_not : -lam ∉ spectrum ℂ T := by
    rw [hspec, Set.mem_singleton_iff]
    intro heq
    have h2 : (2 : ℂ) * lam = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp h2 with h20 | h0
    · norm_num at h20
    · exact hlam_ne h0
  have hssub : spectrum ℂ T ⊂ {z : ℂ | ‖z‖ = R} := by
    rw [Set.ssubset_iff_of_subset (by rw [hspec]; rintro z rfl; exact hlam)]
    exact ⟨-lam, hneg_mem, hneg_not⟩
  exact ⟨hT_usr, hspec, hssub, hneg_mem, hneg_not⟩

/-- Proposition (`main.tex:652–655`): every uniformly super-rigid operator on a Banach space is
invertible in `X →L[𝕜] X`. -/
theorem isUnit_of_isUniformlySuperRigid {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : IsUniformlySuperRigid T) : IsUnit T :=
  (spectrum.zero_notMem_iff 𝕜).mp hT.zero_notMem_spectrum

/-- Every uniformly super-rigid operator on a Banach space is induced by a continuous linear
equivalence `e : X ≃L[𝕜] X` (`main.tex:652–655`). -/
theorem exists_continuousLinearEquiv_of_isUniformlySuperRigid {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {T : X →L[𝕜] X} (hT : IsUniformlySuperRigid T) :
    ∃ e : X ≃L[𝕜] X, (e : X →L[𝕜] X) = T := by
  obtain ⟨u, rfl⟩ := isUnit_of_isUniformlySuperRigid hT
  exact ⟨ContinuousLinearEquiv.ofUnit u, ContinuousLinearMap.ext fun _ ↦ rfl⟩

end FullSpectrumAndInvertibility

end Papers.arxiv_2108_01424
