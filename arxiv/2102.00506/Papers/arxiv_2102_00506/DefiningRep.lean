module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessia Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci, "Kraus operators and
symmetric groups", arXiv:2102.00506, https://arxiv.org/abs/2102.00506 (DOI:
10.1142/S0219887821501425). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RepresentationTheory.Irreducible

/-!
# Defining Representation of $\Sigma_n$ and Conjugacy Partitions

Formalizes the representation-theoretic and combinatorial results of Section 2 of Alessia
Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci, *Kraus operators and symmetric
groups* (`arXiv:2102.00506`, `Time_orbit_def.tex`):

1. Permutation matrices $R_\sigma = \chi(\sigma)$ (`Matrix.permMatrixHom`) with $(R_\sigma)_{ij} =
   \delta_{i, \sigma(j)}$, unitarity $R_\sigma \in U(n)$, conjugation of diagonal matrices
   $R_\sigma \mathrm{diag}(\lambda) R_\sigma^{-1} = \mathrm{diag}(\lambda \circ \sigma^{-1})$
   (`Papers.arxiv_2102_00506.permMatrixHom_conj_diagonal`), and a counterexample showing the
   discrepancy with $\mathrm{diag}(\lambda \circ \sigma)$ written in Section 2
   (`Papers.arxiv_2102_00506.exists_perm_conj_diagonal_ne_comp`).
2. The defining unitary representation `Papers.arxiv_2102_00506.definingRep` on $\mathbb{C}^n$,
   its complete reducibility $\mathbb{C}^n = W \oplus W^\perp$ into the $1$-dimensional trivial line
   $W$ (`Papers.arxiv_2102_00506.constSubrep`) and the $(n-1)$-dimensional irreducible standard
   representation $W^\perp$ (`Papers.arxiv_2102_00506.orthConstSubrep`,
   `Papers.arxiv_2102_00506.isIrreducible_orthConstSubrep`), and the group-algebra homomorphism
   $\mathbb{C}[\Sigma_n] \to M_n(\mathbb{C})$
   (`Papers.arxiv_2102_00506.definingRepAlgebraHom`).
3. The conjugacy-class / partition correspondence in $\Sigma_n$
   (`Papers.arxiv_2102_00506.exists_partition_eq`,
   `Papers.arxiv_2102_00506.conjClassesPartitionEquiv`, alongside Mathlib's
   `Equiv.Perm.partition_eq_of_isConj`).

## Main declarations

- `Papers.arxiv_2102_00506.permMatrixHom_apply_complex`,
  `Papers.arxiv_2102_00506.conjTranspose_permMatrixHom`,
  `Papers.arxiv_2102_00506.permMatrixHom_mem_unitaryGroup`,
  `Papers.arxiv_2102_00506.inv_permMatrixHom`,
  `Papers.arxiv_2102_00506.permMatrixHom_conj_diagonal`,
  `Papers.arxiv_2102_00506.trace_permMatrixHom_conj`,
  `Papers.arxiv_2102_00506.exists_perm_conj_diagonal_ne_comp`: permutation matrices, unitarity,
  and diagonal conjugation.
- `Papers.arxiv_2102_00506.definingRep`,
  `Papers.arxiv_2102_00506.definingRep_eq_permMatrixHom_mulVec`,
  `Papers.arxiv_2102_00506.inner_definingRep`,
  `Papers.arxiv_2102_00506.constSubmodule`,
  `Papers.arxiv_2102_00506.constSubrep`,
  `Papers.arxiv_2102_00506.orthConstSubrep`,
  `Papers.arxiv_2102_00506.isCompl_constSubrep_orthConstSubrep`,
  `Papers.arxiv_2102_00506.finrank_orthConstSubrep`,
  `Papers.arxiv_2102_00506.isIrreducible_orthConstSubrep`,
  `Papers.arxiv_2102_00506.definingRepAlgebraHom`: defining representation, invariant splitting
  $W \oplus W^\perp$, irreducibility of $W^\perp$, and group-algebra action.
- `Papers.arxiv_2102_00506.exists_partition_eq`,
  `Papers.arxiv_2102_00506.conjClassesPartitionEquiv`: conjugacy-class and partition bijection on
  $\Sigma_n$.

## Source correspondence

- `Time_orbit_def.tex`, Section 2:
  - Defining representation and unitarity, eq. ``:
    `Papers.arxiv_2102_00506.permMatrixHom_apply_complex`,
    `Papers.arxiv_2102_00506.permMatrixHom_mem_unitaryGroup`,
    `Papers.arxiv_2102_00506.definingRep`,
    `Papers.arxiv_2102_00506.inner_definingRep`.
  - Invariant decomposition $\mathbb{C}^n = W \oplus W^\perp$:
    `Papers.arxiv_2102_00506.constSubrep`,
    `Papers.arxiv_2102_00506.isTrivial_constSubrep`,
    `Papers.arxiv_2102_00506.orthConstSubrep`,
    `Papers.arxiv_2102_00506.isCompl_constSubrep_orthConstSubrep`,
    `Papers.arxiv_2102_00506.isIrreducible_orthConstSubrep`.
  - Diagonal action and trace invariance:
    `Papers.arxiv_2102_00506.permMatrixHom_conj_diagonal`,
    `Papers.arxiv_2102_00506.trace_permMatrixHom_conj`,
    `Papers.arxiv_2102_00506.exists_perm_conj_diagonal_ne_comp`.
  - Group algebra action, eq. ``:
    `Papers.arxiv_2102_00506.definingRepAlgebraHom`,
    `Papers.arxiv_2102_00506.definingRepAlgebraHom_mulVec`.
  - Conjugacy classes vs. partitions of $n$, facts a)–b): `Equiv.Perm.partition_eq_of_isConj`
    (Mathlib), `Papers.arxiv_2102_00506.exists_partition_eq`,
    `Papers.arxiv_2102_00506.conjClassesPartitionEquiv`.

## Formalization notes

See `Papers/arxiv_2102_00506/README.md` (`## Formalization Notes`,
`Papers.arxiv_2102_00506.exists_perm_conj_diagonal_ne_comp` for the inverse permutation index in
Section 2's diagonal conjugation formula).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MonoidAlgebra

namespace Papers.arxiv_2102_00506

section PermMatrixProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise characterization of the defining permutation matrix $R_\sigma = \chi(\sigma)$:
$(R_\sigma)_{ij} = 1$ if $\sigma(j) = i$ and $0$ otherwise. -/
@[simp, grind =]
theorem permMatrixHom_apply_complex (σ : Equiv.Perm ι) (i j : ι) :
    (Matrix.permMatrixHom (R := ℂ) σ) i j = if σ j = i then 1 else 0 := by
  simp only [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (by rw [← h₁]; exact σ.apply_symm_apply i) h₂
  · exact absurd (by simp [← h₂]) h₁
  · rfl

/-- The conjugate transpose of $R_\sigma$ is $R_{\sigma^{-1}}$. -/
theorem conjTranspose_permMatrixHom (σ : Equiv.Perm ι) :
    (Matrix.permMatrixHom (R := ℂ) σ)ᴴ = Matrix.permMatrixHom (R := ℂ) σ⁻¹ := by
  simp [Matrix.permMatrixHom_apply]

/-- Every permutation matrix $R_\sigma$ is unitary: $R_\sigma \in U(n)$. -/
theorem permMatrixHom_mem_unitaryGroup (σ : Equiv.Perm ι) :
    Matrix.permMatrixHom (R := ℂ) σ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_permMatrixHom,
    ← map_mul, inv_mul_cancel, map_one]

private lemma conjTranspose_permMatrixHom_mul_self (σ : Equiv.Perm ι) :
    (Matrix.permMatrixHom (R := ℂ) σ)ᴴ * Matrix.permMatrixHom (R := ℂ) σ = 1 := by
  rw [conjTranspose_permMatrixHom, ← map_mul, inv_mul_cancel, map_one]

private lemma permMatrixHom_mul_conjTranspose_self (σ : Equiv.Perm ι) :
    Matrix.permMatrixHom (R := ℂ) σ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ = 1 := by
  rw [conjTranspose_permMatrixHom, ← map_mul, mul_inv_cancel, map_one]

/-- The inverse of a permutation matrix $R_\sigma$ equals $R_{\sigma^{-1}} = R_\sigma^\dagger$. -/
theorem inv_permMatrixHom (σ : Equiv.Perm ι) :
    (Matrix.permMatrixHom (R := ℂ) σ)⁻¹ = (Matrix.permMatrixHom (R := ℂ) σ)ᴴ :=
  Matrix.inv_eq_right_inv (permMatrixHom_mul_conjTranspose_self σ)

/-- Conjugation of a diagonal matrix by $R_\sigma$ permutes diagonal entries via the left action
$R_\sigma\,\mathrm{diag}(\lambda)\,R_\sigma^\dagger = \mathrm{diag}(\lambda \circ \sigma^{-1})$. -/
theorem permMatrixHom_conj_diagonal (σ : Equiv.Perm ι) (lam : ι → ℂ) :
    Matrix.permMatrixHom (R := ℂ) σ * Matrix.diagonal lam *
      (Matrix.permMatrixHom (R := ℂ) σ)ᴴ = Matrix.diagonal (lam ∘ ⇑σ⁻¹) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_permMatrixHom,
    permMatrixHom_apply_complex, Function.comp_apply]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · rw [Finset.sum_eq_single (σ⁻¹ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ⁻¹ j ≠ σ⁻¹ i := fun h ↦ hij (σ⁻¹.injective h.symm)
        simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : σ⁻¹ i ≠ k := hk.symm
      have hne' : k ≠ Equiv.symm σ i := hk
      have hne2 : σ k ≠ i := fun h ↦ hk (by simp [← h])
      simp [hne', hne2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hne : σ k ≠ i := fun h ↦ hk (by simp [← h])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conjugation by a permutation matrix preserves trace. -/
theorem trace_permMatrixHom_conj (σ : Equiv.Perm ι) (A : Matrix ι ι ℂ) :
    (Matrix.permMatrixHom (R := ℂ) σ * A * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ).trace =
      A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_permMatrixHom_mul_self,
    Matrix.one_mul]

/-- Counterexample showing that for a $3$-cycle $\sigma \in \Sigma_3$,
$R_\sigma\,\mathrm{diag}(\lambda)\,R_\sigma^{-1} = \mathrm{diag}(\lambda \circ \sigma^{-1})$
differs from $\mathrm{diag}(\lambda \circ \sigma)$. -/
theorem exists_perm_conj_diagonal_ne_comp :
    ∃ (σ : Equiv.Perm (Fin 3)) (lam : Fin 3 → ℂ),
      (Matrix.diagonal lam).PosSemidef ∧ (Matrix.diagonal lam).trace = 1 ∧
      Matrix.permMatrixHom (R := ℂ) σ * Matrix.diagonal lam *
        (Matrix.permMatrixHom (R := ℂ) σ)⁻¹ ≠ Matrix.diagonal (lam ∘ ⇑σ) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let lam : Fin 3 → ℂ := ![(1 / 6 : ℂ), 1 / 3, 1 / 2]
  refine ⟨σ, lam, ?_, ?_, ?_⟩
  · refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> (rw [Complex.le_def]; dsimp [lam]; norm_num)
  · simp [lam, Fin.sum_univ_three]
    norm_num
  · rw [inv_permMatrixHom, permMatrixHom_conj_diagonal]
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply, lam] at h0
    have h1 : σ⁻¹ 0 = 2 := by decide
    have h2 : σ 0 = 1 := by decide
    rw [h1, h2] at h0
    norm_num at h0

end PermMatrixProperties

section DefiningRepresentation

/-- The $n$-dimensional defining unitary representation of $\Sigma_n = \mathrm{Perm}(\iota)$ on
$\mathbb{C}^\iota = \mathrm{EuclideanSpace}\,\mathbb{C}\,\iota$, sending $\sigma$ to the
permutation operator $(R_\sigma v)_i = v_{\sigma^{-1}(i)}$. -/
def definingRep (ι : Type*) :
    Representation ℂ (Equiv.Perm ι) (EuclideanSpace ℂ ι) where
  toFun σ :=
    { toFun := fun v ↦ WithLp.toLp 2 (v.ofLp ∘ ⇑σ⁻¹)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
  map_one' := by ext v i; rfl
  map_mul' σ τ := by
    ext v i
    change v.ofLp ((σ * τ)⁻¹ i) = v.ofLp (τ⁻¹ (σ⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Entrywise evaluation of `Papers.arxiv_2102_00506.definingRep`. -/
@[simp, grind =]
theorem definingRep_apply {ι : Type*}
    (σ : Equiv.Perm ι) (v : EuclideanSpace ℂ ι) (i : ι) :
    (definingRep ι σ v).ofLp i = v.ofLp (σ⁻¹ i) := by rfl

/-- The action of `definingRep` agrees with left multiplication by the permutation matrix
$R_\sigma = \mathrm{permMatrixHom}\,\sigma$. -/
theorem definingRep_eq_permMatrixHom_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (v : EuclideanSpace ℂ ι) :
    (definingRep ι σ v).ofLp = Matrix.permMatrixHom (R := ℂ) σ *ᵥ v.ofLp := by
  rw [Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec]
  rfl

/-- The defining representation of $\Sigma_n$ is unitary: it preserves the standard Hermitian
inner product on $\mathbb{C}^\iota$. -/
theorem inner_definingRep {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (u v : EuclideanSpace ℂ ι) :
    ⟪definingRep ι σ u, definingRep ι σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    definingRep_apply]
  exact Equiv.sum_comp σ⁻¹ (fun i ↦ v.ofLp i * star (u.ofLp i))

/-- The $1$-dimensional subspace $W = \mathbb{C}\cdot(e_1 + \dots + e_n) \subset \mathbb{C}^\iota$
of constant vectors. -/
def constSubmodule (ι : Type*) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  Submodule.span ℂ {WithLp.toLp 2 (fun _ : ι ↦ (1 : ℂ))}

/-- Definitional expansion of `Papers.arxiv_2102_00506.constSubmodule`. -/
theorem constSubmodule_def (ι : Type*) :
    constSubmodule ι = Submodule.span ℂ {WithLp.toLp 2 (fun _ : ι ↦ (1 : ℂ))} := by rfl

/-- Membership characterization of `Papers.arxiv_2102_00506.constSubmodule`. -/
@[simp, grind =]
theorem mem_constSubmodule_iff {ι : Type*} {v : EuclideanSpace ℂ ι} :
    v ∈ constSubmodule ι ↔ ∃ c : ℂ, ∀ i : ι, v.ofLp i = c := by
  rw [constSubmodule_def, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun i ↦ by simp⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext i
    simp [hc i]

/-- For nonempty $\iota$, $\dim_{\mathbb{C}} W = 1$. -/
theorem finrank_constSubmodule {ι : Type*} [Nonempty ι] :
    Module.finrank ℂ (constSubmodule ι) = 1 := by
  rw [constSubmodule_def]
  refine finrank_span_singleton ?_
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i₀) h
  simp at hi

/-- The constant-vector subspace $W$ as a subrepresentation of `definingRep`. -/
def constSubrep (ι : Type*) :
    Subrepresentation (definingRep ι) where
  toSubmodule := constSubmodule ι
  apply_mem_toSubmodule σ _ hv := by
    rw [mem_constSubmodule_iff] at hv ⊢
    obtain ⟨c, hc⟩ := hv
    exact ⟨c, fun i ↦ hc (σ⁻¹ i)⟩

/-- Underlying submodule of `Papers.arxiv_2102_00506.constSubrep`. -/
@[simp, grind =]
theorem constSubrep_toSubmodule (ι : Type*) :
    (constSubrep ι).toSubmodule = constSubmodule ι := by rfl

/-- The defining representation restricts to the trivial representation on $W$. -/
theorem isTrivial_constSubrep {ι : Type*} :
    Representation.IsTrivial (constSubrep ι).toRepresentation :=
  ⟨fun σ ↦ by
    ext ⟨v, hv⟩
    have hv' : v ∈ constSubmodule ι := hv
    rw [mem_constSubmodule_iff] at hv'
    obtain ⟨c, hc⟩ := hv'
    change (definingRep ι σ v).ofLp _ = v.ofLp _
    simp [hc]⟩

/-- Characterization of the orthogonal complement $W^\perp \subset \mathbb{C}^\iota$: a vector
lies in $W^\perp$ if and only if the sum of its coordinates vanishes. -/
theorem mem_constSubmodule_orthogonal_iff {ι : Type*} [Fintype ι] {v : EuclideanSpace ℂ ι} :
    v ∈ (constSubmodule ι)ᗮ ↔ ∑ i : ι, v.ofLp i = 0 := by
  rw [constSubmodule_def, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  constructor
  · intro h
    have hconj := congrArg star h
    simpa [star_sum] using hconj
  · intro h
    simpa [star_sum] using congrArg star h

/-- The orthogonal complement $W^\perp$ as a subrepresentation of `definingRep`. -/
def orthConstSubrep (ι : Type*) [Fintype ι] :
    Subrepresentation (definingRep ι) where
  toSubmodule := (constSubmodule ι)ᗮ
  apply_mem_toSubmodule σ v hv := by
    rw [mem_constSubmodule_orthogonal_iff] at hv ⊢
    simp only [definingRep_apply]
    exact (Equiv.sum_comp σ⁻¹ v.ofLp).trans hv

/-- Underlying submodule of `Papers.arxiv_2102_00506.orthConstSubrep`. -/
@[simp, grind =]
theorem orthConstSubrep_toSubmodule (ι : Type*) [Fintype ι] :
    (orthConstSubrep ι).toSubmodule = (constSubmodule ι)ᗮ := by rfl

/-- Complete reducibility of the defining representation: $\mathbb{C}^\iota = W \oplus W^\perp$
as subrepresentations of `definingRep`. -/
theorem isCompl_constSubrep_orthConstSubrep {ι : Type*} [Fintype ι] :
    IsCompl (constSubrep ι) (orthConstSubrep ι) := by
  have hc : IsCompl (constSubmodule ι) (constSubmodule ι)ᗮ :=
    (constSubmodule ι).isCompl_orthogonal
  constructor
  · rw [disjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff,
      Subrepresentation.toSubmodule_inf]
    exact hc.disjoint.eq_bot
  · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff,
      Subrepresentation.toSubmodule_sup]
    exact hc.codisjoint.eq_top

/-- For nonempty $\iota$, $\dim_{\mathbb{C}} W^\perp = |\iota| - 1$. -/
theorem finrank_orthConstSubrep {ι : Type*} [Fintype ι] [Nonempty ι] :
    Module.finrank ℂ (orthConstSubrep ι).toSubmodule = Fintype.card ι - 1 := by
  have hadd := Submodule.finrank_add_eq_of_isCompl (constSubmodule ι).isCompl_orthogonal
  rw [finrank_constSubmodule, finrank_euclideanSpace] at hadd
  change Module.finrank ℂ (constSubmodule ι)ᗮ = Fintype.card ι - 1
  omega

/-- For $|\iota| \ge 2$, the $(n - 1)$-dimensional subrepresentation of $\Sigma_n$ on $W^\perp$
is irreducible. -/
theorem isIrreducible_orthConstSubrep {ι : Type*} [Fintype ι] [Nontrivial ι] :
    Representation.IsIrreducible (orthConstSubrep ι).toRepresentation := by
  classical
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne ι
  let w₀ : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 (Pi.single a₀ (1 : ℂ) - Pi.single b₀ (1 : ℂ))
  have hw₀_mem : w₀ ∈ (orthConstSubrep ι).toSubmodule := by
    change w₀ ∈ (constSubmodule ι)ᗮ
    rw [mem_constSubmodule_orthogonal_iff]
    simp [w₀]
  have hw₀_ne : (⟨w₀, hw₀_mem⟩ : (orthConstSubrep ι).toSubmodule) ≠ 0 := by
    intro h0
    have ha := congrArg (fun x : (orthConstSubrep ι).toSubmodule ↦ x.1.ofLp a₀) h0
    simp [w₀, hab₀] at ha
  have hbot_ne_top : (⊥ : Subrepresentation (orthConstSubrep ι).toRepresentation) ≠ ⊤ := by
    intro h
    have hmem : (⟨w₀, hw₀_mem⟩ : (orthConstSubrep ι).toSubmodule) ∈
        (⊥ : Subrepresentation (orthConstSubrep ι).toRepresentation).toSubmodule := by
      have htop : (⟨w₀, hw₀_mem⟩ : (orthConstSubrep ι).toSubmodule) ∈
          (⊤ : Subrepresentation (orthConstSubrep ι).toRepresentation).toSubmodule := trivial
      rwa [← h] at htop
    exact hw₀_ne ((Submodule.mem_bot ℂ).mp hmem)
  refine { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩, eq_bot_or_eq_top := fun U ↦ ?_ }
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · right
    have hex : ∃ x : (orthConstSubrep ι).toSubmodule, x ∈ U ∧ x ≠ 0 := by
      by_contra h
      push Not at h
      apply hU
      ext x
      change x ∈ U.toSubmodule ↔
        x ∈ (⊥ : Subrepresentation (orthConstSubrep ι).toRepresentation).toSubmodule
      have hbot : (⊥ : Subrepresentation (orthConstSubrep ι).toRepresentation).toSubmodule = ⊥ :=
        rfl
      rw [hbot, Submodule.mem_bot]
      exact ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ U.toSubmodule.zero_mem⟩
    obtain ⟨⟨v, hv_mem⟩, hv_U, hv_ne⟩ := hex
    have hv_sum : ∑ i : ι, v.ofLp i = 0 := mem_constSubmodule_orthogonal_iff.mp hv_mem
    have hdiff : ∃ a b : ι, v.ofLp a ≠ v.ofLp b := by
      by_contra hall
      push Not at hall
      obtain ⟨i₀⟩ := ‹Nontrivial ι›.to_nonempty
      have hconst : ∀ i : ι, v.ofLp i = v.ofLp i₀ := fun i ↦ hall i i₀
      have hsum_c : (Fintype.card ι : ℂ) * v.ofLp i₀ = 0 := by
        simpa [hconst] using hv_sum
      have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hv0 : v.ofLp i₀ = 0 := (mul_eq_zero.mp hsum_c).resolve_left hcard_ne
      apply hv_ne
      apply Subtype.ext
      ext i
      simp [hconst i, hv0]
    obtain ⟨a, b, hab_val⟩ := hdiff
    have hab : a ≠ b := fun h ↦ hab_val (congrArg v.ofLp h)
    let e_ab (x y : ι) : (orthConstSubrep ι).toSubmodule :=
      ⟨WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℂ) x 1 - Pi.single (M := fun _ ↦ ℂ) y 1), by
        change WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℂ) x 1 -
            Pi.single (M := fun _ ↦ ℂ) y 1) ∈ (constSubmodule ι)ᗮ
        rw [mem_constSubmodule_orthogonal_iff]; simp⟩
    have hsub_mem : (⟨v, hv_mem⟩ : (orthConstSubrep ι).toSubmodule) -
        (orthConstSubrep ι).toRepresentation (Equiv.swap a b) ⟨v, hv_mem⟩ ∈ U :=
      U.toSubmodule.sub_mem hv_U (U.apply_mem_toSubmodule (Equiv.swap a b) hv_U)
    have hsub_eq : (⟨v, hv_mem⟩ : (orthConstSubrep ι).toSubmodule) -
        (orthConstSubrep ι).toRepresentation (Equiv.swap a b) ⟨v, hv_mem⟩ =
        (v.ofLp a - v.ofLp b) • e_ab a b := by
      apply Subtype.ext
      ext k
      change v.ofLp k - v.ofLp ((Equiv.swap a b)⁻¹ k) =
        (v.ofLp a - v.ofLp b) *
          (Pi.single (M := fun _ ↦ ℂ) a 1 k - Pi.single (M := fun _ ↦ ℂ) b 1 k)
      rw [Equiv.swap_inv]
      by_cases hka : k = a
      · subst hka; simp [hab]
      · by_cases hkb : k = b
        · subst hkb; simp [hab.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]
    have he_ab_mem : e_ab a b ∈ U := by
      have hnz : v.ofLp a - v.ofLp b ≠ 0 := sub_ne_zero.mpr hab_val
      have hsmul := U.toSubmodule.smul_mem (v.ofLp a - v.ofLp b)⁻¹ (hsub_eq ▸ hsub_mem)
      rwa [inv_smul_smul₀ hnz] at hsmul
    have hall_root : ∀ x y : ι, e_ab x y ∈ U := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        have hz : e_ab x x = 0 := by apply Subtype.ext; ext k; simp [e_ab]
        rw [hz]; exact U.toSubmodule.zero_mem
      · let τ₁ : Equiv.Perm ι := Equiv.swap a x
        let τ₂ : Equiv.Perm ι := Equiv.swap (τ₁ b) y
        have hτ₁x : τ₁ a = x := Equiv.swap_apply_left a x
        have hτ₁b_ne_x : τ₁ b ≠ x := by
          rw [← hτ₁x]; exact τ₁.injective.ne hab.symm
        let τ : Equiv.Perm ι := τ₂ * τ₁
        have hτa : τ a = x := by
          simp [τ, τ₂, hτ₁x, Equiv.swap_apply_of_ne_of_ne hτ₁b_ne_x.symm hxy]
        have hτb : τ b = y := by
          simp [τ, τ₂, Equiv.swap_apply_left]
        have himg : (orthConstSubrep ι).toRepresentation τ (e_ab a b) = e_ab x y := by
          apply Subtype.ext
          ext k
          change (Pi.single (M := fun _ ↦ ℂ) a 1 (τ⁻¹ k) -
              Pi.single (M := fun _ ↦ ℂ) b 1 (τ⁻¹ k)) =
            Pi.single (M := fun _ ↦ ℂ) x 1 k - Pi.single (M := fun _ ↦ ℂ) y 1 k
          have hinv_a : τ.symm x = a := by rw [← hτa]; exact τ.symm_apply_apply a
          have hinv_b : τ.symm y = b := by rw [← hτb]; exact τ.symm_apply_apply b
          have hne_a : ∀ z, z ≠ x → τ.symm z ≠ a :=
            fun z hz h ↦ hz (by rw [← hτa, ← h]; exact (τ.apply_symm_apply z).symm)
          have hne_b : ∀ z, z ≠ y → τ.symm z ≠ b :=
            fun z hz h ↦ hz (by rw [← hτb, ← h]; exact (τ.apply_symm_apply z).symm)
          simp only [Pi.single_apply, Equiv.Perm.inv_def]
          by_cases hkx : k = x <;> by_cases hky : k = y
          · exact absurd (hkx.symm.trans hky) hxy
          · subst hkx; simp [hinv_a, hky, hab]
          · subst hky; simp [hinv_b, hkx, hab.symm]
          · simp [hne_a k hkx, hne_b k hky, hkx, hky]
        rw [← himg]
        exact U.apply_mem_toSubmodule τ he_ab_mem
    ext ⟨w, hw⟩
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨i₀⟩ := ‹Nontrivial ι›.to_nonempty
    have hw_sum : ∑ i : ι, w.ofLp i = 0 := mem_constSubmodule_orthogonal_iff.mp hw
    have hw_eq : (⟨w, hw⟩ : (orthConstSubrep ι).toSubmodule) =
        ∑ i : ι, w.ofLp i • e_ab i i₀ := by
      apply Subtype.ext
      ext k
      have hsum_apply : (∑ i : ι, w.ofLp i • e_ab i i₀).1.ofLp k =
          ∑ i : ι, w.ofLp i *
            (Pi.single (M := fun _ ↦ ℂ) i 1 k - Pi.single (M := fun _ ↦ ℂ) i₀ 1 k) := by
        have hcoe : (∑ i : ι, w.ofLp i • e_ab i i₀).1 =
            ∑ i : ι, w.ofLp i • (e_ab i i₀).1 := map_sum (orthConstSubrep ι).toSubmodule.subtype _ _
        rw [hcoe]
        change (WithLp.ofLp (∑ i : ι, w.ofLp i • (e_ab i i₀).1)) k = _
        simp [e_ab]
      rw [hsum_apply]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, zero_mul, sub_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hw_eq]
    exact U.toSubmodule.sum_mem fun i _ ↦ U.toSubmodule.smul_mem (w.ofLp i) (hall_root i i₀)

/-- The defining representation of the group algebra $\mathbb{C}[\Sigma_n]$ into $M_n(\mathbb{C})$
induced linearly by $\chi(\sigma) = R_\sigma$. -/
def definingRepAlgebraHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ℂ[Equiv.Perm ι] →ₐ[ℂ] Matrix ι ι ℂ :=
  MonoidAlgebra.lift ℂ (Matrix ι ι ℂ) (Equiv.Perm ι) (Matrix.permMatrixHom (R := ℂ))

/-- Definitional expansion of `Papers.arxiv_2102_00506.definingRepAlgebraHom`. -/
theorem definingRepAlgebraHom_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    definingRepAlgebraHom ι =
      MonoidAlgebra.lift ℂ (Matrix ι ι ℂ) (Equiv.Perm ι) (Matrix.permMatrixHom (R := ℂ)) := by
  rfl

/-- Evaluation of `definingRepAlgebraHom` on a single group element $c \cdot \sigma$. -/
@[simp, grind =]
theorem definingRepAlgebraHom_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (c : ℂ) :
    definingRepAlgebraHom ι (MonoidAlgebra.single σ c) =
      c • Matrix.permMatrixHom (R := ℂ) σ := by
  simp [definingRepAlgebraHom_def]

/-- Action of $\chi(\sum_\sigma c_\sigma \sigma)$ on a vector $v \in \mathbb{C}^\iota$ equals
$\sum_\sigma c_\sigma (R_\sigma v)$. -/
theorem definingRepAlgebraHom_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ℂ[Equiv.Perm ι]) (v : ι → ℂ) :
    definingRepAlgebraHom ι x *ᵥ v =
      ∑ σ : Equiv.Perm ι, x.coeff σ • (Matrix.permMatrixHom (R := ℂ) σ *ᵥ v) := by
  have hx : x = ∑ σ : Equiv.Perm ι, MonoidAlgebra.single σ (x.coeff σ) := by
    ext τ
    simp [MonoidAlgebra.coeff_sum]
  conv_lhs => rw [hx]
  rw [map_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [definingRepAlgebraHom_single, Matrix.smul_mulVec]

end DefiningRepresentation

section ConjugacyPartitions

/-- Every integer partition $\mu$ of $|\iota|$ is realized as the cycle-length partition of some
permutation $\sigma \in \mathrm{Perm}(\iota)$. -/
theorem exists_partition_eq (ι : Type*) [Fintype ι] [DecidableEq ι]
    (μ : (Fintype.card ι).Partition) :
    ∃ σ : Equiv.Perm ι, σ.partition = μ := by
  let m : Multiset ℕ := μ.parts.filter fun k ↦ 2 ≤ k
  have hm_sum : m.sum ≤ Fintype.card ι := by
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.filter_le (fun k ↦ 2 ≤ k) μ.parts)
    calc m.sum ≤ m.sum + t.sum := Nat.le_add_right _ _
      _ = μ.parts.sum := by rw [← Multiset.sum_add, ← ht]
      _ = Fintype.card ι := μ.parts_sum
  have hm_ge2 : ∀ a ∈ m, 2 ≤ a := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff ι).mpr ⟨hm_sum, hm_ge2⟩
  refine ⟨σ, Nat.Partition.ext_iff.mpr ?_⟩
  rw [Equiv.Perm.parts_partition, hσ]
  have hsplit := (Multiset.filter_add_not (fun k : ℕ ↦ 2 ≤ k) μ.parts).symm
  have hones : μ.parts.filter (fun k ↦ ¬ 2 ≤ k) =
      Multiset.replicate (Fintype.card ι - σ.support.card) 1 := by
    have hall1 : ∀ a ∈ μ.parts.filter (fun k ↦ ¬ 2 ≤ k), a = 1 := by
      intro a ha
      obtain ⟨hmem, hlt⟩ := Multiset.mem_filter.mp ha
      have hpos := μ.parts_pos hmem
      omega
    have hrep := Multiset.eq_replicate_card.mpr hall1
    have hcard : (μ.parts.filter (fun k ↦ ¬ 2 ≤ k)).card = Fintype.card ι - σ.support.card := by
      have hsum_all : m.sum + (μ.parts.filter (fun k ↦ ¬ 2 ≤ k)).sum = Fintype.card ι := by
        rw [← Multiset.sum_add, ← hsplit, μ.parts_sum]
      have hsum_ones : (μ.parts.filter (fun k ↦ ¬ 2 ≤ k)).sum =
          (μ.parts.filter (fun k ↦ ¬ 2 ≤ k)).card := by
        conv_lhs => rw [hrep]
        simp
      have hsum_m : m.sum = σ.support.card := by rw [← hσ, Equiv.Perm.sum_cycleType]
      omega
    rw [hrep, hcard]
  rw [← hones]
  exact hsplit.symm

/-- Canonical bijection between conjugacy classes of $\Sigma_n$ and integer partitions of $n$,
sending $[\sigma] \mapsto \mu_\sigma$. -/
def conjClassesPartitionEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ConjClasses (Equiv.Perm ι) ≃ (Fintype.card ι).Partition :=
  Equiv.ofBijective
    (Quotient.lift (fun σ : Equiv.Perm ι ↦ σ.partition) fun _ _ h ↦
      Equiv.Perm.partition_eq_of_isConj.mp h)
    ⟨fun c₁ c₂ h ↦ by
      obtain ⟨σ₁, rfl⟩ := ConjClasses.exists_rep c₁
      obtain ⟨σ₂, rfl⟩ := ConjClasses.exists_rep c₂
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr h),
      fun μ ↦ by
        obtain ⟨σ, hσ⟩ := exists_partition_eq ι μ
        exact ⟨ConjClasses.mk σ, hσ⟩⟩

/-- Evaluation of `Papers.arxiv_2102_00506.conjClassesPartitionEquiv` on a conjugacy class
$[\sigma]$. -/
@[simp, grind =]
theorem conjClassesPartitionEquiv_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    conjClassesPartitionEquiv ι (ConjClasses.mk σ) = σ.partition := by rfl

end ConjugacyPartitions

end Papers.arxiv_2102_00506
