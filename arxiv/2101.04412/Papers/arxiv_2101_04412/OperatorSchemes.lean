module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_04412.Defs

/-!
# Direct Integral and Algebraic Direct Sum Operator Schemes

This module formalizes Section 2 (`Constant-fiber direct integral scheme`,
`Quantum_confinement.tex:326-364`) and Section 3 (`The compactification of M_α`,
`Quantum_confinement.tex:366-399`) of Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin
planes* (`arXiv:2101.04412v1`).

## Main definitions

* `Papers.«arxiv-2101.04412».grushinCylinderFiberPotential` and
  `Papers.«arxiv-2101.04412».grushinCylinderFiberDiffExpr`: the discrete Fourier mode $k \in
  \mathbb{Z}$ fiber Sturm–Liouville potential and differential expression $\widetilde{A_\alpha(k)}$
  on the compactified cylinder $\widetilde{M}_\alpha = \mathbb{R}^+ \times S^1$
  (`Quantum_confinement.tex:374, 382`).
* `Papers.«arxiv-2101.04412».algDirectSumOp`: the algebraic direct sum operator
  $\widetilde{C_\alpha} = \bigoplus_{k} T_k$ on $\ell^2(\iota; G_k) = \mathrm{lp}\;G\;2$ whose
  domain consists of finitely-supported sequences with each component $w_k \in \mathcal{D}(T_k)$
  (`Quantum_confinement.tex:392`).

## Main results

* `Papers.«arxiv-2101.04412».isClosable_and_closure_le_of_closed_symmetric_extension`: if $A$ is
  densely defined and $B$ is a closed symmetric extension of $A$, then $A$ is closable and
  $\overline{A} \le B$ (`Quantum_confinement.tex:361`).
* `Papers.«arxiv-2101.04412».closure_eq_and_isSelfAdjoint_of_isEssentiallySelfAdjoint` and
  `Papers.«arxiv-2101.04412».not_isEssentiallySelfAdjoint_of_not_isSelfAdjoint_extension`: by
  maximal symmetry of self-adjoint operators, if $B$ is a closed symmetric extension of an
  essentially self-adjoint operator $A$, then $\overline{A} = B$ and $B$ is self-adjoint
  (`Quantum_confinement.tex:361-362`).
* `Papers.«arxiv-2101.04412».closure_eq_and_isEssentiallySelfAdjoint_of_isSelfAdjoint_extension`:
  if $B$ is a self-adjoint extension of a densely defined operator $A$ satisfying $A^* \le B$,
  then taking adjoints yields $B = B^* \le A^{**} = \overline{A}$, hence $\overline{A} = B$ and
  $A$ is essentially self-adjoint (`Quantum_confinement.tex:363`).
* `Papers.«arxiv-2101.04412».isEssentiallySelfAdjoint_iff_isSelfAdjoint_extension`: equivalence
  between essential self-adjointness of $A$ and self-adjointness of its closed symmetric extension
  $B$ under the adjoint-inclusion property `IsSelfAdjoint B → A† ≤ B`
  (`Quantum_confinement.tex:360-364`).
* `Papers.«arxiv-2101.04412».mem_deficiencySubspace_iff_coord_mem_deficiencySubspace`,
  `Papers.«arxiv-2101.04412».deficiencyPlus_eq_bot_iff_forall`,
  `Papers.«arxiv-2101.04412».deficiencyMinus_eq_bot_iff_forall`,
  `Papers.«arxiv-2101.04412».deficiencyIndexPlus_eq_zero_iff_forall`, and
  `Papers.«arxiv-2101.04412».deficiencyIndexMinus_eq_zero_iff_forall`: componentwise deficiency
  subspace decomposition and Lemma 1 (`Quantum_confinement.tex:393-395`) on
  $\ell^2(\iota; G_k)$.
* `Papers.«arxiv-2101.04412».ae_eq_zero_of_finite_support_real`: Remark 1
  (`Quantum_confinement.tex:397-399`), showing that any function on $\mathbb{R}$ vanishing outside
  a finite set is zero Lebesgue-almost everywhere.
-/

public section

open Complex MeasureTheory Set
open scoped InnerProductSpace LinearPMap ComplexConjugate

namespace Papers.arxiv_2101_04412

/-! ### Section 2: Closed Symmetric Extensions and Essential Self-Adjointness -/

section DirectIntegralScheme

variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- First intermediate step in the proof of Theorem 2
(`Quantum_confinement.tex:361`, "Moreover, one always has that $\overline{A_\alpha} \subset
B_\alpha$"): if $A$ is densely defined and $B$ is a closed symmetric extension of $A$, then $A$ is
closable and $\overline{A} \le B$. -/
theorem isClosable_and_closure_le_of_closed_symmetric_extension
    {A B : H →ₗ.[ℂ] H} (hAd : Dense (A.domain : Set H)) (hAB : A ≤ B)
    (hBcl : B.IsClosed) (hBsym : B.IsFormalAdjoint B) :
    A.IsClosable ∧ A.closure ≤ B :=
  ⟨(hBsym.mono hAB hAB).isClosable hAd, hBcl.closure_eq ▸ hBcl.isClosable.closure_mono hAB⟩

/-- Maximal-symmetry step in the proof of Theorem 2
(`Quantum_confinement.tex:361-362`, "because self-adjoint operators are maximally symmetric"):
if $B$ is a closed symmetric extension of an essentially self-adjoint operator $A$, then
$\overline{A} = B$ and $B$ is self-adjoint. -/
theorem closure_eq_and_isSelfAdjoint_of_isEssentiallySelfAdjoint
    {A B : H →ₗ.[ℂ] H} (hAB : A ≤ B) (hBcl : B.IsClosed)
    (hBsym : B.IsFormalAdjoint B) (hA : A.IsEssentiallySelfAdjoint) :
    A.closure = B ∧ IsSelfAdjoint B := by
  have hAcl_le_B : A.closure ≤ B := hBcl.closure_eq ▸ hBcl.isClosable.closure_mono hAB
  have hEq : A.closure = B :=
    hA.isSelfAdjoint_closure.eq_of_le_of_isFormalAdjoint hBsym hAcl_le_B
  exact ⟨hEq, hEq ▸ hA.isSelfAdjoint_closure⟩

/-- Contrapositive of maximal symmetry in the proof of Theorem 2
(`Quantum_confinement.tex:361-362`, "Therefore, $A_\alpha$ is not essentially self-adjoint"):
if $B$ is a closed symmetric extension of $A$ and $B$ is not self-adjoint, then $A$ is not
essentially self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_of_not_isSelfAdjoint_extension
    {A B : H →ₗ.[ℂ] H} (hAB : A ≤ B) (hBcl : B.IsClosed)
    (hBsym : B.IsFormalAdjoint B) (hB : ¬ IsSelfAdjoint B) :
    ¬ A.IsEssentiallySelfAdjoint := fun hA ↦
  hB (closure_eq_and_isSelfAdjoint_of_isEssentiallySelfAdjoint hAB hBcl hBsym hA).2

/-- Converse double-adjoint step in the proof of Theorem 2
(`Quantum_confinement.tex:363`, "By taking the adjoint, we obtain $\overline{A_\alpha} =
A_\alpha^{**} \supset B_\alpha^* = B_\alpha$, which, together with $\overline{A_\alpha} \subset
B_\alpha$, implies $\overline{A_\alpha} = B_\alpha$"):
if $A$ is densely defined, $B$ is a closed self-adjoint extension of $A$, and $A^* \le B$, then
$B \le \overline{A}$, $\overline{A} = B$, and $A$ is essentially self-adjoint. -/
theorem closure_eq_and_isEssentiallySelfAdjoint_of_isSelfAdjoint_extension
    {A B : H →ₗ.[ℂ] H} (hAd : Dense (A.domain : Set H)) (hAB : A ≤ B)
    (hBcl : B.IsClosed) (hBsa : IsSelfAdjoint B) (hAdjB : A† ≤ B) :
    B ≤ A.closure ∧ A.closure = B ∧ A.IsEssentiallySelfAdjoint := by
  have hClosLe :=
    isClosable_and_closure_le_of_closed_symmetric_extension hAd hAB hBcl hBsa.isFormalAdjoint
  have hA_clos : A.IsClosable := hClosLe.1
  have hAcl_le_B : A.closure ≤ B := hClosLe.2
  have hB_le_Acl : B ≤ A.closure := by
    have h_anti : B† ≤ A†† :=
      LinearPMap.adjoint_antitone (hA_clos.dense_adjoint_domain hAd) hAdjB
    rwa [LinearPMap.isSelfAdjoint_def.mp hBsa, hA_clos.adjoint_adjoint hAd] at h_anti
  have hEq : A.closure = B := le_antisymm hAcl_le_B hB_le_Acl
  exact ⟨hB_le_Acl, hEq, ⟨hAd, hA_clos, hEq.symm ▸ hBsa⟩⟩

/-- Equivalence between essential self-adjointness of $A$ and self-adjointness of its closed
symmetric extension $B$ under the adjoint-inclusion property `IsSelfAdjoint B → A† ≤ B`
(`Quantum_confinement.tex:360-364`). -/
theorem isEssentiallySelfAdjoint_iff_isSelfAdjoint_extension
    {A B : H →ₗ.[ℂ] H} (hAd : Dense (A.domain : Set H)) (hAB : A ≤ B)
    (hBcl : B.IsClosed) (hBsym : B.IsFormalAdjoint B) (hAdj : IsSelfAdjoint B → A† ≤ B) :
    A.IsEssentiallySelfAdjoint ↔ IsSelfAdjoint B :=
  ⟨fun hA ↦ (closure_eq_and_isSelfAdjoint_of_isEssentiallySelfAdjoint hAB hBcl hBsym hA).2,
   fun hBsa ↦
     (closure_eq_and_isEssentiallySelfAdjoint_of_isSelfAdjoint_extension
       hAd hAB hBcl hBsa (hAdj hBsa)).2.2⟩

end DirectIntegralScheme

/-! ### Section 3: Compactification of $M_\alpha$, Algebraic Direct Sum, and Lemma 1 -/

/-- The discrete Fourier mode $k \in \mathbb{Z}$ Sturm–Liouville fiber potential
$\widetilde{V}_{\alpha,k}(x) = -k^2 x^{2\alpha} - \frac{\alpha(2 + \alpha)}{4 x^2}$ on the
compactified cylinder $\widetilde{M}_\alpha = \mathbb{R}^+ \times S^1$
(`Quantum_confinement.tex:374, 382`). -/
noncomputable def grushinCylinderFiberPotential (α : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  grushinFiberPotential α (k : ℝ) x

theorem grushinCylinderFiberPotential_def (α : ℝ) (k : ℤ) (x : ℝ) :
    grushinCylinderFiberPotential α k x = grushinFiberPotential α (k : ℝ) x := by rfl

@[simp]
theorem grushinCylinderFiberPotential_apply (α : ℝ) (k : ℤ) (x : ℝ) :
    grushinCylinderFiberPotential α k x =
      -(k : ℝ) ^ 2 * x ^ (2 * α) - α * (2 + α) / (4 * x ^ 2) := by
  simp [grushinCylinderFiberPotential_def, grushinFiberPotential_def]

/-- The discrete Fourier mode $k \in \mathbb{Z}$ Sturm–Liouville fiber differential expression
$\widetilde{A_\alpha(k)}\phi(x) = \phi''(x) - k^2 x^{2\alpha}\phi(x) -
\frac{\alpha(2 + \alpha)}{4 x^2}\phi(x)$ on $\widetilde{M}_\alpha = \mathbb{R}^+ \times S^1$
(`Quantum_confinement.tex:382`). -/
noncomputable def grushinCylinderFiberDiffExpr (α : ℝ) (k : ℤ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  grushinFiberDiffExpr α (k : ℝ) φ x

theorem grushinCylinderFiberDiffExpr_def (α : ℝ) (k : ℤ) (φ : ℝ → ℝ) (x : ℝ) :
    grushinCylinderFiberDiffExpr α k φ x = grushinFiberDiffExpr α (k : ℝ) φ x := by rfl

section AlgebraicDirectSum

variable {ι : Type*}
variable {G : ι → Type*} [∀ k, NormedAddCommGroup (G k)]

/-- Any finitely supported sequence `f : ∀ k : ι, G k` (vanishing outside a finite set of indices)
belongs to $\ell^2(\iota; G_k)$ (`Memℓp f 2`) (`Quantum_confinement.tex:392`). -/
theorem memℓp_two_of_finite_support {f : ∀ k : ι, G k} (hf : {k : ι | f k ≠ 0}.Finite) :
    Memℓp f 2 :=
  (memℓp_zero hf).of_exponent_ge zero_le

variable [∀ k, InnerProductSpace ℂ (G k)]

/-- For any family of operators `T : ∀ k : ι, G k →ₗ.[ℂ] G k`, any index `k : ι`, and any element
`x : (T k).domain`, both `lp.single 2 k (x : G k)` and `lp.single 2 k (T k x)` belong to
`lp G 2` (i.e. their underlying sequences satisfy `Memℓp · 2`) (`Quantum_confinement.tex:392`). -/
theorem single_mem_lp_of_mem_domain [DecidableEq ι]
    (T : ∀ k : ι, G k →ₗ.[ℂ] G k) (k : ι) (x : (T k).domain) :
    Memℓp (lp.single 2 k (x : G k) : ∀ i, G i) 2 ∧
      Memℓp (lp.single 2 k (T k x) : ∀ i, G i) 2 :=
  ⟨(lp.single 2 k (x : G k)).2, (lp.single 2 k (T k x)).2⟩

/-- The domain of the finitely-supported algebraic direct sum operator
$\widetilde{C_\alpha} = \bigoplus_{k} T_k$ on `lp G 2` (`Quantum_confinement.tex:392`), consisting
of all sequences `w : lp G 2` with `{k : ι | w k ≠ 0}.Finite` and `∀ k : ι, w k ∈ (T k).domain`. -/
def algDirectSumDomain (T : ∀ k : ι, G k →ₗ.[ℂ] G k) : Submodule ℂ (lp G 2) where
  carrier := {w : lp G 2 | {k : ι | w k ≠ 0}.Finite ∧ ∀ k : ι, w k ∈ (T k).domain}
  zero_mem' := ⟨by simp, fun k ↦ by simp⟩
  add_mem' := fun {u v} ⟨huf, hud⟩ ⟨hvf, hvd⟩ ↦ by
    refine ⟨(huf.union hvf).subset fun k hk ↦ ?_, fun k ↦ ?_⟩
    · simp only [mem_ofPred_eq, lp.coeFn_add, Pi.add_apply] at hk
      simp only [mem_union, mem_ofPred_eq]
      by_contra h
      push Not at h
      exact hk (by rw [h.1, h.2, add_zero])
    · simpa only [lp.coeFn_add, Pi.add_apply] using (T k).domain.add_mem (hud k) (hvd k)
  smul_mem' := fun c {u} ⟨huf, hud⟩ ↦ by
    refine ⟨huf.subset fun k hk ↦ ?_, fun k ↦ ?_⟩
    · simp only [mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply] at hk ⊢
      exact fun hu0 ↦ hk (by rw [hu0, smul_zero])
    · simpa only [lp.coeFn_smul, Pi.smul_apply] using (T k).domain.smul_mem c (hud k)

theorem mem_algDirectSumDomain_iff (T : ∀ k : ι, G k →ₗ.[ℂ] G k) (w : lp G 2) :
    w ∈ algDirectSumDomain T ↔ {k : ι | w k ≠ 0}.Finite ∧ ∀ k : ι, w k ∈ (T k).domain := by rfl

private lemma memℓp_algDirectSum_apply (T : ∀ k : ι, G k →ₗ.[ℂ] G k)
    (w : algDirectSumDomain T) :
    Memℓp (fun k : ι ↦ T k ⟨(w : lp G 2) k, w.2.2 k⟩) 2 := by
  refine memℓp_two_of_finite_support (w.2.1.subset fun k hk ↦ ?_)
  simp only [mem_ofPred_eq] at hk ⊢
  intro hwk
  apply hk
  have hzero : (⟨(w : lp G 2) k, w.2.2 k⟩ : (T k).domain) = 0 := Subtype.ext hwk
  rw [hzero, LinearPMap.map_zero]

/-- The finitely-supported algebraic direct sum operator
$\widetilde{C_\alpha} := \bigoplus_{k} T_k$ on $\ell^2(\iota; G_k) = \mathrm{lp}\;G\;2$
(`Quantum_confinement.tex:392`). -/
def algDirectSumOp (T : ∀ k : ι, G k →ₗ.[ℂ] G k) : lp G 2 →ₗ.[ℂ] lp G 2 where
  domain := algDirectSumDomain T
  toFun :=
    { toFun := fun w ↦
        ⟨fun k : ι ↦ T k ⟨(w : lp G 2) k, w.2.2 k⟩, memℓp_algDirectSum_apply T w⟩
      map_add' := fun u v ↦ lp.ext <| funext fun k ↦
        (T k).map_add ⟨(u : lp G 2) k, u.2.2 k⟩ ⟨(v : lp G 2) k, v.2.2 k⟩
      map_smul' := fun c u ↦ lp.ext <| funext fun k ↦
        (T k).map_smul c ⟨(u : lp G 2) k, u.2.2 k⟩ }

@[simp]
theorem algDirectSumOp_domain (T : ∀ k : ι, G k →ₗ.[ℂ] G k) :
    (algDirectSumOp T).domain = algDirectSumDomain T := by rfl

theorem mem_algDirectSumOp_domain_iff (T : ∀ k : ι, G k →ₗ.[ℂ] G k) (w : lp G 2) :
    w ∈ (algDirectSumOp T).domain ↔
      {k : ι | w k ≠ 0}.Finite ∧ ∀ k : ι, w k ∈ (T k).domain := by rfl

@[simp]
theorem algDirectSumOp_apply_coord (T : ∀ k : ι, G k →ₗ.[ℂ] G k)
    (w : (algDirectSumOp T).domain) (k : ι) :
    (algDirectSumOp T w) k =
      T k ⟨(w : lp G 2) k, ((mem_algDirectSumOp_domain_iff T (w : lp G 2)).mp w.2).2 k⟩ := by rfl

/-- If every fiber operator `T k` is symmetric (`(T k).IsFormalAdjoint (T k)`), then
`algDirectSumOp T` is symmetric. -/
theorem isFormalAdjoint_algDirectSumOp {T : ∀ k : ι, G k →ₗ.[ℂ] G k}
    (hsym : ∀ k : ι, (T k).IsFormalAdjoint (T k)) :
    (algDirectSumOp T).IsFormalAdjoint (algDirectSumOp T) := by
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  exact hsym k
    ⟨(u : lp G 2) k, ((mem_algDirectSumOp_domain_iff T (u : lp G 2)).mp u.2).2 k⟩
    ⟨(v : lp G 2) k, ((mem_algDirectSumOp_domain_iff T (v : lp G 2)).mp v.2).2 k⟩

/-- For every index `k : ι` and `x : (T k).domain`, the single-fiber vector
`lp.single 2 k (x : G k)` belongs to `(algDirectSumOp T).domain`. -/
theorem single_mem_algDirectSumOp_domain [DecidableEq ι] (T : ∀ k : ι, G k →ₗ.[ℂ] G k)
    (k : ι) (x : (T k).domain) :
    lp.single 2 k (x : G k) ∈ (algDirectSumOp T).domain := by
  rw [mem_algDirectSumOp_domain_iff]
  refine ⟨(finite_singleton k).subset fun j hj ↦ ?_, fun j ↦ ?_⟩
  · simp only [mem_ofPred_eq, lp.coeFn_single] at hj
    simp only [mem_singleton_iff]
    by_contra hjk
    exact hj (Pi.single_eq_of_ne hjk (x : G k))
  · simp only [lp.coeFn_single]
    by_cases hjk : j = k
    · subst hjk
      simpa only [Pi.single_eq_same] using x.2
    · rw [Pi.single_eq_of_ne hjk]
      exact (T j).domain.zero_mem

/-- `algDirectSumOp T` extends each fiber operator `T k` via `lp.single 2 k`. -/
theorem algDirectSumOp_single [DecidableEq ι] (T : ∀ k : ι, G k →ₗ.[ℂ] G k)
    (k : ι) (x : (T k).domain) :
    algDirectSumOp T ⟨lp.single 2 k (x : G k), single_mem_algDirectSumOp_domain T k x⟩ =
      lp.single 2 k (T k x) := by
  apply lp.ext
  funext j
  rw [algDirectSumOp_apply_coord]
  by_cases hjk : j = k
  · subst hjk
    have hlhs :
        (⟨(lp.single 2 j (x : G j) : lp G 2) j,
          ((mem_algDirectSumOp_domain_iff T (lp.single 2 j (x : G j))).mp
            (single_mem_algDirectSumOp_domain T j x)).2 j⟩ : (T j).domain) = x :=
      Subtype.ext (Pi.single_eq_same j (x : G j))
    have hrhs : (lp.single 2 j (T j x) : lp G 2) j = T j x :=
      Pi.single_eq_same j (T j x)
    rw [hlhs, hrhs]
  · have hlhs :
        (⟨(lp.single 2 k (x : G k) : lp G 2) j,
          ((mem_algDirectSumOp_domain_iff T (lp.single 2 k (x : G k))).mp
            (single_mem_algDirectSumOp_domain T k x)).2 j⟩ : (T j).domain) = 0 :=
      Subtype.ext (Pi.single_eq_of_ne hjk (x : G k))
    have hrhs : (lp.single 2 k (T k x) : lp G 2) j = 0 :=
      Pi.single_eq_of_ne hjk (T k x)
    rw [hlhs, LinearPMap.map_zero, hrhs]

/-- Existential fiber-extension witness for `algDirectSumOp T`. -/
theorem exists_algDirectSumOp_single [DecidableEq ι] (T : ∀ k : ι, G k →ₗ.[ℂ] G k)
    (k : ι) (x : (T k).domain) :
    ∃ hx : lp.single 2 k (x : G k) ∈ (algDirectSumOp T).domain,
      algDirectSumOp T ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x) :=
  ⟨single_mem_algDirectSumOp_domain T k x, algDirectSumOp_single T k x⟩

variable [∀ k, CompleteSpace (G k)]

/-- Any operator `C : lp G 2 →ₗ.[ℂ] lp G 2` whose domain contains `lp.single 2 k (x : G k)` for all
`k : ι` and `x : (T k).domain` is densely defined whenever every fiber operator `T k` is densely
defined. -/
theorem dense_domain_of_single_mem [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain), lp.single 2 k (x : G k) ∈ C.domain) :
    Dense (C.domain : Set (lp G 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  apply lp.ext
  funext k
  have hyk : y k ∈ ((T k).domain)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx
    rw [← lp.inner_single_right k x y]
    exact (Submodule.mem_orthogonal' C.domain y).mp hy
      (lp.single 2 k x) (h_single k ⟨x, hx⟩)
  have hbot : ((T k).domain)ᗮ = ⊥ := by
    rw [← Submodule.topologicalClosure_eq_top_iff,
      ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact hdT k
  rw [hbot, Submodule.mem_bot] at hyk
  exact hyk

/-- If every fiber operator `T k` is densely defined, then `algDirectSumOp T` is densely defined on
`lp G 2`. -/
theorem dense_algDirectSumOp_domain {T : ∀ k : ι, G k →ₗ.[ℂ] G k}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k))) :
    Dense ((algDirectSumOp T).domain : Set (lp G 2)) := by
  classical
  exact dense_domain_of_single_mem hdT (single_mem_algDirectSumOp_domain T)

/-- **Forward componentwise deficiency inclusion** (`Quantum_confinement.tex:392-395`):
for any operator `C : lp G 2 →ₗ.[ℂ] lp G 2` extending each densely defined fiber operator `T k` via
`lp.single 2 k`, if `u ∈ C.deficiencySubspace z`, then for every `k : ι`,
`u k ∈ (T k).deficiencySubspace z`. -/
theorem coord_mem_deficiencySubspace_of_mem_deficiencySubspace [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (z : ℂ) {u : lp G 2} (hu : u ∈ C.deficiencySubspace z) (k : ι) :
    u k ∈ (T k).deficiencySubspace z := by
  have hdC : Dense (C.domain : Set (lp G 2)) :=
    dense_domain_of_single_mem hdT fun j x ↦ (h_single j x).1
  rw [LinearPMap.deficiencySubspace_eq_range_orthogonal hdC z, Submodule.mem_orthogonal'] at hu
  rw [LinearPMap.deficiencySubspace_eq_range_orthogonal (hdT k) z, Submodule.mem_orthogonal']
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  obtain ⟨hx, hCx⟩ := h_single k x
  let w : C.domain := ⟨lp.single 2 k (x : G k), hx⟩
  have hsingle_sub :
      lp.single 2 k ((T k).smulSub (conj z) x) = C.smulSub (conj z) w := by
    rw [LinearPMap.smulSub_apply, LinearPMap.smulSub_apply]
    change lp.single 2 k (conj z • (x : G k) - T k x) =
      conj z • lp.single 2 k (x : G k) - C w
    rw [hCx, ← lp.lsingle_apply (𝕜 := ℂ), ← lp.lsingle_apply (𝕜 := ℂ),
      ← lp.lsingle_apply (𝕜 := ℂ), map_sub, map_smul]
  rw [← lp.inner_single_right k ((T k).smulSub (conj z) x) u, hsingle_sub]
  exact hu (C.smulSub (conj z) w) (LinearMap.mem_range.mpr ⟨w, rfl⟩)

/-- **Converse componentwise deficiency inclusion** (`Quantum_confinement.tex:392-395`):
if `C : lp G 2 →ₗ.[ℂ] lp G 2` is densely defined and acts componentwise via `T k` on its domain,
and `u : lp G 2` satisfies `∀ k : ι, u k ∈ (T k).deficiencySubspace z`, then
`u ∈ C.deficiencySubspace z`. -/
theorem mem_deficiencySubspace_of_coord_mem_deficiencySubspace
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (hdC : Dense (C.domain : Set (lp G 2)))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩)
    (z : ℂ) {u : lp G 2} (hu : ∀ k : ι, u k ∈ (T k).deficiencySubspace z) :
    u ∈ C.deficiencySubspace z := by
  rw [LinearPMap.deficiencySubspace_eq_range_orthogonal hdC z, Submodule.mem_orthogonal']
  intro y hy
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hy
  rw [lp.inner_eq_tsum]
  convert tsum_zero with k
  obtain ⟨hk, hCwk⟩ := h_comp w k
  have hcoord :
      (C.smulSub (conj z) w) k = (T k).smulSub (conj z) ⟨(w : lp G 2) k, hk⟩ := by
    rw [LinearPMap.smulSub_apply, LinearPMap.smulSub_apply]
    change conj z • (w : lp G 2) k - (C w) k = conj z • (w : lp G 2) k - T k ⟨(w : lp G 2) k, hk⟩
    rw [hCwk]
  rw [hcoord]
  have huk := hu k
  rw [LinearPMap.deficiencySubspace_eq_range_orthogonal (hdT k) z,
    Submodule.mem_orthogonal'] at huk
  exact huk _ (LinearMap.mem_range.mpr ⟨⟨(w : lp G 2) k, hk⟩, rfl⟩)

/-- **Componentwise deficiency subspace characterization** (`Quantum_confinement.tex:392-395`):
if `C : lp G 2 →ₗ.[ℂ] lp G 2` extends each densely defined fiber operator `T k` via `lp.single 2 k`
and acts componentwise via `T k` on its domain, then for any `z : ℂ` and `u : lp G 2`,
`u ∈ C.deficiencySubspace z ↔ ∀ k : ι, u k ∈ (T k).deficiencySubspace z`. -/
theorem mem_deficiencySubspace_iff_coord_mem_deficiencySubspace [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩)
    (z : ℂ) (u : lp G 2) :
    u ∈ C.deficiencySubspace z ↔ ∀ k : ι, u k ∈ (T k).deficiencySubspace z :=
  ⟨coord_mem_deficiencySubspace_of_mem_deficiencySubspace hdT h_single z,
   mem_deficiencySubspace_of_coord_mem_deficiencySubspace hdT
     (dense_domain_of_single_mem hdT fun k x ↦ (h_single k x).1) h_comp z⟩

/-- Componentwise characterization of trivial deficiency subspace at `z : ℂ`:
`C.deficiencySubspace z = ⊥ ↔ ∀ k : ι, (T k).deficiencySubspace z = ⊥`. -/
theorem deficiencySubspace_eq_bot_iff_forall [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩)
    (z : ℂ) :
    C.deficiencySubspace z = ⊥ ↔ ∀ k : ι, (T k).deficiencySubspace z = ⊥ := by
  constructor
  · intro hC k
    rw [Submodule.eq_bot_iff]
    intro v hv
    let u : lp G 2 := lp.single 2 k v
    have hu : u ∈ C.deficiencySubspace z := by
      rw [mem_deficiencySubspace_iff_coord_mem_deficiencySubspace hdT h_single h_comp z]
      intro j
      simp only [u, lp.coeFn_single]
      by_cases hjk : j = k
      · subst hjk
        simpa only [Pi.single_eq_same] using hv
      · rw [Pi.single_eq_of_ne hjk]
        exact ((T j).deficiencySubspace z).zero_mem
    rw [hC, Submodule.mem_bot] at hu
    have huk : u k = 0 := by rw [hu]; rfl
    simpa only [u, lp.coeFn_single, Pi.single_eq_same] using huk
  · intro hT
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [mem_deficiencySubspace_iff_coord_mem_deficiencySubspace hdT h_single h_comp z] at hu
    apply lp.ext
    funext k
    have huk := hu k
    rw [hT k, Submodule.mem_bot] at huk
    exact huk

/-- Positive deficiency subspace (`z = I`) componentwise membership equivalence. -/
theorem mem_deficiencyPlus_iff_coord_mem_deficiencyPlus [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩)
    (u : lp G 2) :
    u ∈ C.deficiencyPlus ↔ ∀ k : ι, u k ∈ (T k).deficiencyPlus := by
  simp only [LinearPMap.deficiencyPlus_def]
  exact mem_deficiencySubspace_iff_coord_mem_deficiencySubspace hdT h_single h_comp I u

/-- Negative deficiency subspace (`z = -I`) componentwise membership equivalence. -/
theorem mem_deficiencyMinus_iff_coord_mem_deficiencyMinus [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩)
    (u : lp G 2) :
    u ∈ C.deficiencyMinus ↔ ∀ k : ι, u k ∈ (T k).deficiencyMinus := by
  simp only [LinearPMap.deficiencyMinus_def]
  exact mem_deficiencySubspace_iff_coord_mem_deficiencySubspace hdT h_single h_comp (-I) u

/-- Triviality of the positive deficiency subspace of `C` is equivalent to triviality of all fiber
positive deficiency subspaces (`Quantum_confinement.tex:393-395`). -/
theorem deficiencyPlus_eq_bot_iff_forall [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩) :
    C.deficiencyPlus = ⊥ ↔ ∀ k : ι, (T k).deficiencyPlus = ⊥ := by
  simp only [LinearPMap.deficiencyPlus_def]
  exact deficiencySubspace_eq_bot_iff_forall hdT h_single h_comp I

/-- Triviality of the negative deficiency subspace of `C` is equivalent to triviality of all fiber
negative deficiency subspaces (`Quantum_confinement.tex:393-395`). -/
theorem deficiencyMinus_eq_bot_iff_forall [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩) :
    C.deficiencyMinus = ⊥ ↔ ∀ k : ι, (T k).deficiencyMinus = ⊥ := by
  simp only [LinearPMap.deficiencyMinus_def]
  exact deficiencySubspace_eq_bot_iff_forall hdT h_single h_comp (-I)

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`, positive deficiency index
vanishing): $n_+(C) = 0 \leftrightarrow \forall k,\; n_+(T_k) = 0$. -/
theorem deficiencyIndexPlus_eq_zero_iff_forall [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩) :
    C.deficiencyIndexPlus = 0 ↔ ∀ k : ι, (T k).deficiencyIndexPlus = 0 := by
  simp only [LinearPMap.deficiencyIndexPlus_eq_zero_iff]
  exact deficiencyPlus_eq_bot_iff_forall hdT h_single h_comp

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`, negative deficiency index
vanishing): $n_-(C) = 0 \leftrightarrow \forall k,\; n_-(T_k) = 0$. -/
theorem deficiencyIndexMinus_eq_zero_iff_forall [DecidableEq ι]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} {C : lp G 2 →ₗ.[ℂ] lp G 2}
    (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (h_single : ∀ (k : ι) (x : (T k).domain),
      ∃ hx : lp.single 2 k (x : G k) ∈ C.domain,
        C ⟨lp.single 2 k (x : G k), hx⟩ = lp.single 2 k (T k x))
    (h_comp : ∀ (w : C.domain) (k : ι),
      ∃ hk : (w : lp G 2) k ∈ (T k).domain, (C w) k = T k ⟨(w : lp G 2) k, hk⟩) :
    C.deficiencyIndexMinus = 0 ↔ ∀ k : ι, (T k).deficiencyIndexMinus = 0 := by
  simp only [LinearPMap.deficiencyIndexMinus_eq_zero_iff]
  exact deficiencyMinus_eq_bot_iff_forall hdT h_single h_comp

/-- Specialization of the componentwise deficiency subspace characterization to the explicit
finitely-supported algebraic direct sum operator `algDirectSumOp T`
(`Quantum_confinement.tex:392-395`). -/
theorem mem_deficiencySubspace_algDirectSumOp_iff
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k)))
    (z : ℂ) (u : lp G 2) :
    u ∈ (algDirectSumOp T).deficiencySubspace z ↔
      ∀ k : ι, u k ∈ (T k).deficiencySubspace z := by
  classical
  exact mem_deficiencySubspace_iff_coord_mem_deficiencySubspace hdT
    (exists_algDirectSumOp_single T)
    (fun w k ↦
      ⟨((mem_algDirectSumOp_domain_iff T (w : lp G 2)).mp w.2).2 k,
       algDirectSumOp_apply_coord T w k⟩) z u

/-- Specialization of `deficiencyPlus_eq_bot_iff_forall` to `algDirectSumOp T`. -/
theorem deficiencyPlus_algDirectSumOp_eq_bot_iff
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k))) :
    (algDirectSumOp T).deficiencyPlus = ⊥ ↔ ∀ k : ι, (T k).deficiencyPlus = ⊥ := by
  classical
  exact deficiencyPlus_eq_bot_iff_forall hdT
    (exists_algDirectSumOp_single T)
    (fun w k ↦
      ⟨((mem_algDirectSumOp_domain_iff T (w : lp G 2)).mp w.2).2 k,
       algDirectSumOp_apply_coord T w k⟩)

/-- Specialization of `deficiencyMinus_eq_bot_iff_forall` to `algDirectSumOp T`. -/
theorem deficiencyMinus_algDirectSumOp_eq_bot_iff
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k))) :
    (algDirectSumOp T).deficiencyMinus = ⊥ ↔ ∀ k : ι, (T k).deficiencyMinus = ⊥ := by
  classical
  exact deficiencyMinus_eq_bot_iff_forall hdT
    (exists_algDirectSumOp_single T)
    (fun w k ↦
      ⟨((mem_algDirectSumOp_domain_iff T (w : lp G 2)).mp w.2).2 k,
       algDirectSumOp_apply_coord T w k⟩)

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`) for the finitely-supported
algebraic direct sum $\widetilde{C_\alpha} = \bigoplus_k T_k$:
$n_+(\widetilde{C_\alpha}) = 0 \leftrightarrow \forall k,\; n_+(T_k) = 0$. -/
theorem deficiencyIndexPlus_algDirectSumOp_eq_zero_iff
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k))) :
    (algDirectSumOp T).deficiencyIndexPlus = 0 ↔ ∀ k : ι, (T k).deficiencyIndexPlus = 0 := by
  classical
  exact deficiencyIndexPlus_eq_zero_iff_forall hdT
    (exists_algDirectSumOp_single T)
    (fun w k ↦
      ⟨((mem_algDirectSumOp_domain_iff T (w : lp G 2)).mp w.2).2 k,
       algDirectSumOp_apply_coord T w k⟩)

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`) for the finitely-supported
algebraic direct sum $\widetilde{C_\alpha} = \bigoplus_k T_k$:
$n_-(\widetilde{C_\alpha}) = 0 \leftrightarrow \forall k,\; n_-(T_k) = 0$. -/
theorem deficiencyIndexMinus_algDirectSumOp_eq_zero_iff
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} (hdT : ∀ k : ι, Dense ((T k).domain : Set (G k))) :
    (algDirectSumOp T).deficiencyIndexMinus = 0 ↔ ∀ k : ι, (T k).deficiencyIndexMinus = 0 := by
  classical
  exact deficiencyIndexMinus_eq_zero_iff_forall hdT
    (exists_algDirectSumOp_single T)
    (fun w k ↦
      ⟨((mem_algDirectSumOp_domain_iff T (w : lp G 2)).mp w.2).2 k,
       algDirectSumOp_apply_coord T w k⟩)

end AlgebraicDirectSum

/-! ### Remark 1: Collapse of Finitely-Supported Functions on $(\mathbb{R}, \mathrm{d}\xi)$ -/

/-- **Remark 1** (`Quantum_confinement.tex:397-399`):
any function $f : \mathbb{R} \to E$ (into a type $E$ with zero) that is nonzero on at most a
finite set of frequencies $\xi \in \mathbb{R}$ is equal to $0$ Lebesgue-almost everywhere, so the
finitely-supported sequence construction on $(\mathbb{R}, \mathrm{d}\xi)$ contains only the zero
equivalence class in $L^2(\mathbb{R}, \mathrm{d}\xi; H)$. -/
theorem ae_eq_zero_of_finite_support_real {E : Type*} [Zero E] {f : ℝ → E}
    (hf : {ξ : ℝ | f ξ ≠ 0}.Finite) :
    f =ᵐ[volume] 0 :=
  ae_iff.mpr (hf.measure_zero volume)

end Papers.arxiv_2101_04412
