module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Khosravi, Cheryl E. Praeger, "Normal
   edge-transitive Cayley graphs and Frattini-like subgroups", arXiv:2102.10876 (v1),
   https://arxiv.org/abs/2102.10876, DOI: https://doi.org/10.1016/j.jalgebra.2021.03.035.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10876.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import PaperLib.FieldTheory.Galois.SemilinearGroup.Defs
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Almost Simple Groups and $\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$ in Example 2.4

This module formalizes the entirety of Example 2.4 (``) of Behnam Khosravi and
Cheryl E. Praeger, *Normal edge-transitive Cayley graphs and Frattini-like subgroups*
(`arXiv:2102.10876v1`), under standard Lean axioms:

1. **Simple groups**: if $G$ is finite simple, $\Phi(G) = \Phi(G; C) = \bot$.
2. **General finite almost simple groups**: for every finite almost simple group $G$ with
   $\mathrm{Soc}(G) \neq \top$, $\Phi(G) = \bot$ (proved directly from the nilpotency of
   $\Phi(G)$ and non-solvability of $\mathrm{Soc}(G)$), hence $G$ has a maximal subgroup not
   containing $\mathrm{Soc}(G)$, while every $N \in \mathcal{A}_{\max}(G; C)$ contains
   $\mathrm{Soc}(G)$, so $\Phi(G) = \bot < \mathrm{Soc}(G) \le \Phi(G; C)$.
3. **The symmetric group $\mathrm{Sym}(5)$**: $\Phi(S_5) = \bot$, $\mathcal{A}_{\max}(S_5; C) =
   \{A_5\}$, and $\Phi(S_5; C) = A_5$.
4. **The projective semilinear group $\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$**: for every prime
   $p$ (in particular every odd prime $p$), over $F = \mathrm{GF}(2^{p^2})$ the canonical
   inclusion $\mathrm{PSL}(2, F) \to \mathrm{PGL}(2, F)$ is an isomorphism, and the semidirect
   product $G = \mathrm{PGL}(2, F) \rtimes \mathrm{RingAut}(F)$ is a finite almost simple group
   with socle $T \cong \mathrm{PSL}(2, 2^{p^2})$, unique maximal proper normal subgroup
   $T.p$ of index $p$, $\mathcal{A}_{\max}(G; C) = \{T.p\}$, and
   $\Phi(G) = \bot < T < T.p = \Phi(G; C)$.

## Main declarations

* **General simple and almost simple groups**:
  `Papers.arxiv_2102_10876.frattini_eq_bot_of_isSimpleGroup`,
  `Papers.arxiv_2102_10876.frattini_and_relFrattini_eq_bot_of_isNonabelianSimple`,
  `Papers.arxiv_2102_10876.socle_le_of_mem_maxInvNormalProperSubgroups_of_isAlmostSimple`,
  `Papers.arxiv_2102_10876.socle_le_relFrattini_of_isAlmostSimple`,
  `Papers.arxiv_2102_10876.frattini_eq_bot_of_isAlmostSimple`,
  `Papers.arxiv_2102_10876.exists_isCoatom_not_socle_le_of_isAlmostSimple`,
  `Papers.arxiv_2102_10876.frattini_lt_relFrattini_of_isAlmostSimple`.
* **Symmetric group $\mathrm{Sym}(5)$**:
  `Papers.arxiv_2102_10876.frattini_perm_fin_five`,
  `Papers.arxiv_2102_10876.maxInvNormalProperSubgroups_perm_fin_five`,
  `Papers.arxiv_2102_10876.relFrattini_perm_fin_five`,
  `Papers.arxiv_2102_10876.frattini_lt_relFrattini_perm_fin_five`.
* **Projective semilinear group $\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$**:
  `Papers.arxiv_2102_10876.pglTwoRingAutAction`,
  `Papers.arxiv_2102_10876.PGammaLTwo`,
  `Papers.arxiv_2102_10876.pgammaLTwoPGLSubgroup`,
  `Papers.arxiv_2102_10876.pslTwoIsoPGLTwoOfFiniteCharTwo`,
  `Papers.arxiv_2102_10876.PGammaLTwoPowSq`,
  `Papers.arxiv_2102_10876.pgammaLTwoPowSqMaxSubgroup`,
  `Papers.arxiv_2102_10876.isAlmostSimple_pgammaLTwoPowSq`,
  `Papers.arxiv_2102_10876.maxInvNormalProperSubgroups_pgammaLTwoPowSq`,
  `Papers.arxiv_2102_10876.relFrattini_pgammaLTwoPowSq`,
  `Papers.arxiv_2102_10876.index_pgammaLTwoPowSqMaxSubgroup`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.10876v1`):
* Example 2.4 (``, lines 334–344): simple case (line 336), general almost simple
  groups and $(S_5, A_5)$ (lines 338–340), and $G = \mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$ with
  $T = \mathrm{PSL}(2, 2^{p^2})$, $\mathcal{A}_{\max}(G; C) = \{T.p\}$, and
  $\Phi(G; C) = T.p$ (lines 341–342).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10876

open scoped MatrixGroups

/-! ### 1. General Simple and Almost Simple Groups and $(S_5, A_5)$ -/

section AlmostSimpleGeneral

variable {G : Type*} [Group G]

/-- In any finite simple group $G$, the classical Frattini subgroup $\Phi(G)$ is trivial. -/
theorem frattini_eq_bot_of_isSimpleGroup [Finite G] [IsSimpleGroup G] :
    frattini G = ⊥ := by
  rcases (Subgroup.normal_of_characteristic (frattini G)).eq_bot_or_eq_top with hbot | htop
  · exact hbot
  · obtain ⟨M, hM, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
    exact (hM.1 (top_le_iff.mp (htop ▸ frattini_le_coatom hM))).elim

/-- In any finite nonabelian simple group $G$, $\Phi(G) = \bot$ and $\Phi(G; C) = \bot$ for every
subset $C \subseteq G$. -/
theorem frattini_and_relFrattini_eq_bot_of_isNonabelianSimple [Finite G]
    [Group.IsNonabelianSimple G] (C : Set G) : frattini G = ⊥ ∧ relFrattini G C = ⊥ :=
  ⟨frattini_eq_bot_of_isSimpleGroup, relFrattini_eq_bot_of_isSimpleGroup C⟩

/-- In an almost simple group $G$ with $\mathrm{Soc}(G) \neq \top$, every
$N \in \mathcal{A}_{\max}(G; C)$ contains $\mathrm{Soc}(G)$. -/
theorem socle_le_of_mem_maxInvNormalProperSubgroups_of_isAlmostSimple [Group.IsAlmostSimple G]
    (hProper : Subgroup.socle G ≠ ⊤) {C : Set G} {N : Subgroup G}
    (hN : N ∈ maxInvNormalProperSubgroups G C) : Subgroup.socle G ≤ N := by
  have hSoc : (Subgroup.socle G).IsAlmostSimpleSocle :=
    Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp inferInstance
  have hSoc_mem : Subgroup.socle G ∈ invNormalProperSubgroups G C :=
    ⟨inferInstance, hProper, IsAutSetStabInvariant.of_characteristic C _⟩
  have := hN.prop.1
  refine hSoc.le_of_normal_of_ne_bot fun hbot ↦ hSoc.isMinimalNormal.ne_bot ?_
  exact ((mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2 hSoc_mem (hbot ▸ bot_le)).trans
    hbot

/-- In an almost simple group $G$ with $\mathrm{Soc}(G) \neq \top$, $\mathrm{Soc}(G) \le
\Phi(G; C)$ for every subset $C \subseteq G$. -/
theorem socle_le_relFrattini_of_isAlmostSimple [Group.IsAlmostSimple G]
    (hProper : Subgroup.socle G ≠ ⊤) (C : Set G) : Subgroup.socle G ≤ relFrattini G C :=
  le_iInf₂ fun _ hN ↦ socle_le_of_mem_maxInvNormalProperSubgroups_of_isAlmostSimple hProper hN

/-- In any finite almost simple group $G$, the classical Frattini subgroup $\Phi(G)$ is trivial.
Since $\Phi(G)$ is a nilpotent (hence solvable) normal subgroup and any nontrivial normal
subgroup of $G$ contains the nonabelian simple socle $\mathrm{Soc}(G)$, $\Phi(G) = \bot$. -/
theorem frattini_eq_bot_of_isAlmostSimple [Finite G] [Group.IsAlmostSimple G] :
    frattini G = ⊥ := by
  have hSoc : (Subgroup.socle G).IsAlmostSimpleSocle :=
    Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp inferInstance
  by_contra hne
  have _ : (frattini G).Normal := Subgroup.normal_of_characteristic (frattini G)
  have hle : Subgroup.socle G ≤ frattini G := hSoc.le_of_normal_of_ne_bot hne
  have _ : Group.IsNilpotent (frattini G) := frattini_nilpotent
  have _ : Group.IsSolvable (frattini G) := inferInstance
  have hSocSolv : Group.IsSolvable (Subgroup.socle G) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
  have _ : Group.IsNonabelianSimple (Subgroup.socle G) := hSoc.isNonabelianSimple
  exact Group.IsNonabelianSimple.not_isSolvable hSocSolv

/-- Every finite almost simple group $G$ possesses a maximal proper subgroup $M$ not containing
its socle $\mathrm{Soc}(G)$, proved directly from $\Phi(G) = \bot$. -/
theorem exists_isCoatom_not_socle_le_of_isAlmostSimple [Finite G] [Group.IsAlmostSimple G] :
    ∃ M : Subgroup G, IsCoatom M ∧ ¬ Subgroup.socle G ≤ M := by
  have hSoc : (Subgroup.socle G).IsAlmostSimpleSocle :=
    Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp inferInstance
  by_contra! hall
  have hle : Subgroup.socle G ≤ frattini G := by
    rw [frattini]; exact le_iInf₂ fun M hM ↦ hall M hM
  rw [frattini_eq_bot_of_isAlmostSimple, le_bot_iff] at hle
  exact hSoc.isMinimalNormal.ne_bot hle

/-- In any finite almost simple group $G$ with $\mathrm{Soc}(G) \neq \top$, the relative Frattini
subgroup strictly contains the classical Frattini subgroup: $\bot = \Phi(G) < \mathrm{Soc}(G)
\le \Phi(G; C)$ for every subset $C \subseteq G$. -/
theorem frattini_lt_relFrattini_of_isAlmostSimple [Finite G] [Group.IsAlmostSimple G]
    (hProper : Subgroup.socle G ≠ ⊤) (C : Set G) : frattini G < relFrattini G C := by
  have hSoc : (Subgroup.socle G).IsAlmostSimpleSocle :=
    Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp inferInstance
  rw [frattini_eq_bot_of_isAlmostSimple]
  exact lt_of_lt_of_le (lt_of_le_of_ne bot_le hSoc.isMinimalNormal.ne_bot.symm)
    (socle_le_relFrattini_of_isAlmostSimple hProper C)

/-- The classical Frattini subgroup of $\mathrm{Sym}(5)$ is trivial ($\Phi(S_5) = \bot$). -/
theorem frattini_perm_fin_five : frattini (Equiv.Perm (Fin 5)) = ⊥ :=
  frattini_eq_bot_of_isAlmostSimple

/-- In $\mathrm{Sym}(5)$, $\mathcal{A}_{\max}(\mathrm{Sym}(5); C) =
\{\mathrm{Soc}(\mathrm{Sym}(5))\}$ for every subset $C$. -/
theorem maxInvNormalProperSubgroups_perm_fin_five (C : Set (Equiv.Perm (Fin 5))) :
    maxInvNormalProperSubgroups (Equiv.Perm (Fin 5)) C =
      {Subgroup.socle (Equiv.Perm (Fin 5))} := by
  have hProper : Subgroup.socle (Equiv.Perm (Fin 5)) ≠ ⊤ := by
    rw [Subgroup.socle_perm_fin_five]; intro htop
    have hidx := congrArg Subgroup.index htop
    rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx; omega
  have hMax : ∀ K : Subgroup (Equiv.Perm (Fin 5)),
      Subgroup.socle (Equiv.Perm (Fin 5)) ≤ K → K ≠ ⊤ →
        K = Subgroup.socle (Equiv.Perm (Fin 5)) := by
    intro K hle hKne; by_contra hne
    have hrel_ne_one : (Subgroup.socle (Equiv.Perm (Fin 5))).relIndex K ≠ 1 :=
      fun h1 ↦ hne (le_antisymm (Subgroup.relIndex_eq_one.mp h1) hle)
    have hK_ne_one : K.index ≠ 1 := mt Subgroup.index_eq_one.mp hKne
    have hprod : (Subgroup.socle (Equiv.Perm (Fin 5))).relIndex K * K.index = 2 := by
      rw [Subgroup.relIndex_mul_index hle, Subgroup.socle_perm_fin_five,
        alternatingGroup.index_eq_two]
    rcases (by omega : (Subgroup.socle (Equiv.Perm (Fin 5))).relIndex K = 0 ∨
        (Subgroup.socle (Equiv.Perm (Fin 5))).relIndex K ≥ 2) with h0 | hge2
    · rw [h0, zero_mul] at hprod; omega
    · rcases (by omega : K.index = 0 ∨ K.index ≥ 2) with hk0 | hk2
      · rw [hk0, mul_zero] at hprod; omega
      · have := Nat.mul_le_mul hge2 hk2; omega
  ext N; rw [Set.mem_singleton_iff]
  refine ⟨fun hN ↦ hMax N
    (socle_le_of_mem_maxInvNormalProperSubgroups_of_isAlmostSimple hProper hN) hN.prop.2.1, ?_⟩
  rintro rfl; rw [mem_maxInvNormalProperSubgroups_iff_forall_eq]
  exact ⟨⟨inferInstance, hProper, IsAutSetStabInvariant.of_characteristic C _⟩,
    fun M hM hle ↦ hMax M hle hM.2.1⟩

/-- In $\mathrm{Sym}(5)$, $\Phi(\mathrm{Sym}(5); C) = \mathrm{Soc}(\mathrm{Sym}(5)) = A_5$. -/
theorem relFrattini_perm_fin_five (C : Set (Equiv.Perm (Fin 5))) :
    relFrattini (Equiv.Perm (Fin 5)) C = Subgroup.socle (Equiv.Perm (Fin 5)) := by
  rw [relFrattini_def, maxInvNormalProperSubgroups_perm_fin_five]; simp

/-- Concrete separation $\Phi(\mathrm{Sym}(5)) < \Phi(\mathrm{Sym}(5); C)$ on $\mathrm{Sym}(5)$. -/
theorem frattini_lt_relFrattini_perm_fin_five (C : Set (Equiv.Perm (Fin 5))) :
    frattini (Equiv.Perm (Fin 5)) < relFrattini (Equiv.Perm (Fin 5)) C := by
  rw [frattini_perm_fin_five, relFrattini_perm_fin_five]
  exact lt_of_le_of_ne bot_le (Subgroup.socle_ne_bot_of_finite (G := Equiv.Perm (Fin 5))).symm

end AlmostSimpleGeneral

/-! ### 2. The Projective Semilinear Group $\mathrm{P}\Gamma\mathrm{L}(2, F)$ -/

section PGammaLTwoConstruction

variable (F : Type*) [Field F]

/-- Entrywise action of a ring automorphism $\sigma \in \mathrm{RingAut}(F)$ as a group
automorphism of $\mathrm{PGL}(2, F)$. -/
def pglTwoMapRingAut (σ : RingAut F) : MulAut PGL(2, F) where
  toFun := Matrix.ProjGenLinGroup.map (n := Fin 2) (σ : F →+* F)
  invFun := Matrix.ProjGenLinGroup.map (n := Fin 2) (σ.symm : F →+* F)
  left_inv g := by
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    change Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (σ.symm : F →+* F)
        (Matrix.GeneralLinearGroup.map (σ : F →+* F) g)) = Matrix.ProjGenLinGroup.mk g
    congr 1; ext i j; exact σ.symm_apply_apply (g i j)
  right_inv g := by
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    change Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (σ : F →+* F)
        (Matrix.GeneralLinearGroup.map (σ.symm : F →+* F) g)) = Matrix.ProjGenLinGroup.mk g
    congr 1; ext i j; exact σ.apply_symm_apply (g i j)
  map_mul' := map_mul _

/-- Homomorphism $\mathrm{RingAut}(F) \to* \mathrm{MulAut}(\mathrm{PGL}(2, F))$ acting entrywise
on matrix representatives. -/
def pglTwoRingAutAction : RingAut F →* MulAut PGL(2, F) where
  toFun := pglTwoMapRingAut F
  map_one' := by
    ext g
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    change Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (RingHom.id F) g) = Matrix.ProjGenLinGroup.mk g
    congr 1
  map_mul' σ τ := by
    ext g
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    change Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map ((σ * τ : RingAut F) : F →+* F) g) =
      Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (σ : F →+* F)
          (Matrix.GeneralLinearGroup.map (τ : F →+* F) g))
    congr 1

/-- Evaluation of `pglTwoRingAutAction` on a matrix class in $\mathrm{PGL}(2, F)$. -/
@[simp] theorem pglTwoRingAutAction_apply_mk (σ : RingAut F) (g : GL (Fin 2) F) :
    pglTwoRingAutAction F σ (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (σ : F →+* F) g) :=
  rfl

/-- The projective semilinear group
$\mathrm{P}\Gamma\mathrm{L}(2, F) := \mathrm{PGL}(2, F) \rtimes \mathrm{RingAut}(F)$. -/
abbrev PGammaLTwo : Type _ := PGL(2, F) ⋊[pglTwoRingAutAction F] RingAut F

/-- The normal subgroup $\mathrm{PGL}(2, F) \trianglelefteq \mathrm{P}\Gamma\mathrm{L}(2, F)$
realized as the kernel of the Galois projection $\mathrm{P}\Gamma\mathrm{L}(2, F) \to
\mathrm{RingAut}(F)$. -/
def pgammaLTwoPGLSubgroup : Subgroup (PGammaLTwo F) :=
  (SemidirectProduct.rightHom (φ := pglTwoRingAutAction F)).ker

/-- Membership in `pgammaLTwoPGLSubgroup F` holds iff the Galois component is trivial. -/
@[simp] theorem mem_pgammaLTwoPGLSubgroup_iff {x : PGammaLTwo F} :
    x ∈ pgammaLTwoPGLSubgroup F ↔ x.right = 1 :=
  Iff.rfl

/-- `pgammaLTwoPGLSubgroup F` is normal in `PGammaLTwo F`. -/
instance instNormalPGammaLTwoPGLSubgroup : (pgammaLTwoPGLSubgroup F).Normal :=
  MonoidHom.normal_ker _

/-- Canonical isomorphism `pgammaLTwoPGLSubgroup F ≃* PGL(2, F)`. -/
def pgammaLTwoPGLSubgroupEquiv : pgammaLTwoPGLSubgroup F ≃* PGL(2, F) where
  toFun x := x.1.left
  invFun g := ⟨SemidirectProduct.inl g, rfl⟩
  left_inv x := Subtype.ext (SemidirectProduct.ext rfl x.2.symm)
  right_inv _ := rfl
  map_mul' x y := by
    have hx : x.1.right = 1 := x.2
    change x.1.left * pglTwoRingAutAction F x.1.right y.1.left = x.1.left * y.1.left
    rw [hx, map_one, MulAut.one_apply]

/-- Canonical isomorphism $\mathrm{P}\Gamma\mathrm{L}(2, F) / \mathrm{PGL}(2, F) \simeq^*
\mathrm{RingAut}(F)$. -/
noncomputable def pgammaLTwoQuotientPGLEquiv :
    PGammaLTwo F ⧸ pgammaLTwoPGLSubgroup F ≃* RingAut F :=
  QuotientGroup.quotientKerEquivOfSurjective
    (SemidirectProduct.rightHom (φ := pglTwoRingAutAction F))
    fun σ ↦ ⟨SemidirectProduct.inr σ, rfl⟩

/-- The entrywise action of $\mathrm{RingAut}(F)$ on $\mathrm{PGL}(2, F)$ is faithful. -/
theorem pglTwoRingAutAction_injective : Function.Injective (pglTwoRingAutAction F) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  ext x
  let mat : Matrix (Fin 2) (Fin 2) F := !![1, x; 0, 1]
  have hdet : mat.det = 1 := by simp [mat]
  let g : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero mat (hdet ▸ one_ne_zero)
  have hfix : pglTwoRingAutAction F σ (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk g := by
    rw [MonoidHom.mem_ker.mp hσ, MulAut.one_apply]
  rw [pglTwoRingAutAction_apply_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hfix
  obtain ⟨u, hu⟩ := hfix
  have h00 : (u : F) = 1 := by
    have h := congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 0) hu
    simpa [g, mat, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h01 : σ x * (u : F) = x := by
    have h := congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) hu
    simpa [g, mat, Matrix.mul_apply, Fin.sum_univ_two] using h
  simpa [h00] using h01

/-- In characteristic $2$ over a finite field, the inclusion $\mathrm{PSL}(2, F) \to
\mathrm{PGL}(2, F)$ is an isomorphism because squaring is a bijection on $F$. -/
noncomputable def pslTwoIsoPGLTwoOfFiniteCharTwo [Finite F] [CharP F 2] :
    PSL(2, F) ≃* PGL(2, F) :=
  MulEquiv.ofBijective Matrix.ProjectiveSpecialLinearGroup.toPGL
    ⟨Matrix.ProjectiveSpecialLinearGroup.toPGL_injective,
      Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_roots fun r ↦ by
        have hbij : Function.Bijective (frobenius F 2) :=
          Finite.injective_iff_bijective.mp (frobenius_inj F 2)
        obtain ⟨x, hx⟩ := hbij.2 (r : F)
        have hx0 : x ≠ 0 := fun h0 ↦ r.ne_zero (by simpa [h0, frobenius_def] using hx.symm)
        refine ⟨Units.mk0 x hx0, Units.ext ?_⟩
        simpa [Fintype.card_fin, frobenius_def] using hx⟩

/-- Over any field $F$ with $|F| \ge 4$, $\mathrm{PSL}(2, F)$ is a nonabelian simple group. -/
theorem isNonabelianSimple_pslTwo_of_four_le_natCard (hF : 4 ≤ Nat.card F) :
    Group.IsNonabelianSimple PSL(2, F) := by
  have hS : IsSimpleGroup PSL(2, F) :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hF
  refine ⟨fun hComm ↦ ?_⟩
  let u : SL(2, F) := Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (1 : F)
  let l : SL(2, F) := Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (1 : F)
  have hcomm_psl : (u : PSL(2, F)) * (l : PSL(2, F)) = (l : PSL(2, F)) * (u : PSL(2, F)) :=
    hComm.is_comm.comm _ _
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hcomm_psl
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hcomm_psl
  obtain ⟨c, _, hc⟩ := hcomm_psl
  have hlu : ((l * u : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      ((u * l : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * Matrix.scalar (Fin 2) c := by
    have hprod : (l * u : SL(2, F)) = (u * l) * ((u * l)⁻¹ * (l * u)) := by group
    rw [hprod, Matrix.SpecialLinearGroup.coe_mul, ← hc]
  have h10 : (1 : F) = c := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 0) hlu
    simpa [u, l, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.scalar_apply] using h
  have h11 : (1 + 1 : F) = c := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 1) hlu
    simpa [u, l, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.scalar_apply] using h
  have h11' : (1 + 1 : F) = 1 := h11.trans h10.symm
  have hzero : (1 : F) = 0 := by
    have := congrArg (fun z : F ↦ z - 1) h11'
    simp at this
  exact one_ne_zero hzero

/-- Over a finite field $F$ of characteristic $2$ with $|F| \ge 4$, $\mathrm{PGL}(2, F)$ is an
almost-simple socle of $\mathrm{P}\Gamma\mathrm{L}(2, F)$. -/
theorem isAlmostSimpleSocle_pgammaLTwoPGLSubgroup [Finite F] [CharP F 2]
    (hF : 4 ≤ Nat.card F) : (pgammaLTwoPGLSubgroup F).IsAlmostSimpleSocle := by
  have hPSL : Group.IsNonabelianSimple PSL(2, F) :=
    isNonabelianSimple_pslTwo_of_four_le_natCard F hF
  have hPGL : Group.IsNonabelianSimple PGL(2, F) :=
    @Group.IsNonabelianSimple.of_mulEquiv _ _ _ _ hPSL (pslTwoIsoPGLTwoOfFiniteCharTwo F)
  have hS : Group.IsNonabelianSimple (pgammaLTwoPGLSubgroup F) :=
    @Group.IsNonabelianSimple.of_mulEquiv _ _ _ _ hPGL (pgammaLTwoPGLSubgroupEquiv F).symm
  refine ⟨inferInstance, hS, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  rw [Subgroup.mem_bot]
  have hcomm_inl : ∀ g : PGL(2, F),
      SemidirectProduct.inl g * x = x * SemidirectProduct.inl g := fun g ↦
    Subgroup.mem_centralizer_iff.mp hx (SemidirectProduct.inl g) rfl
  have hact_eq : ∀ g : PGL(2, F),
      g * x.left = x.left * pglTwoRingAutAction F x.right g := fun g ↦ by
    have h := congrArg SemidirectProduct.left (hcomm_inl g)
    simpa [SemidirectProduct.mul_left] using h
  have hconj : ∀ g : PGL(2, F),
      pglTwoRingAutAction F x.right g = x.left⁻¹ * g * x.left := fun g ↦ by
    have h := hact_eq g
    calc pglTwoRingAutAction F x.right g
        = x.left⁻¹ * (x.left * pglTwoRingAutAction F x.right g) := by simp
      _ = x.left⁻¹ * (g * x.left) := by rw [← h]
      _ = x.left⁻¹ * g * x.left := by rw [mul_assoc]
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective x.left
  have hfix_mat : ∀ (M : GL (Fin 2) F),
      (Matrix.GeneralLinearGroup.map (x.right : F →+* F) M) = M →
      ∃ u : Fˣ, (A⁻¹ * M * A : GL (Fin 2) F) = M * Matrix.GeneralLinearGroup.scalar (Fin 2) u :=
    fun M hM ↦ by
      have h1 := hconj (Matrix.ProjGenLinGroup.mk M)
      rw [← hA, pglTwoRingAutAction_apply_mk, hM, ← map_inv, ← map_mul, ← map_mul] at h1
      obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h1.symm
      refine ⟨u⁻¹, ?_⟩
      have hmul := congrArg (fun Y ↦ Y * Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹) hu
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at hmul
      exact hmul
  let U1 : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp)
  let L1 : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp)
  have hU1_fix : Matrix.GeneralLinearGroup.map (x.right : F →+* F) U1 = U1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U1]
  have hL1_fix : Matrix.GeneralLinearGroup.map (x.right : F →+* F) L1 = L1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L1]
  obtain ⟨u₁, hu₁⟩ := hfix_mat U1 hU1_fix
  obtain ⟨u₂, hu₂⟩ := hfix_mat L1 hL1_fix
  have hcommU : (U1 * A : Matrix (Fin 2) (Fin 2) F) =
      (A : Matrix (Fin 2) (Fin 2) F) * (U1 * Matrix.GeneralLinearGroup.scalar (Fin 2) u₁) := by
    have h := congrArg (fun M : GL (Fin 2) F ↦ (A * M : Matrix (Fin 2) (Fin 2) F)) hu₁
    simpa [← Matrix.mul_assoc] using h
  have hcommL : (L1 * A : Matrix (Fin 2) (Fin 2) F) =
      (A : Matrix (Fin 2) (Fin 2) F) * (L1 * Matrix.GeneralLinearGroup.scalar (Fin 2) u₂) := by
    have h := congrArg (fun M : GL (Fin 2) F ↦ (A * M : Matrix (Fin 2) (Fin 2) F)) hu₂
    simpa [← Matrix.mul_assoc] using h
  set a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) F) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) F) 1 1
  have hu₁_det : (u₁ : F) ^ 2 = 1 := by
    have hd := congrArg Matrix.GeneralLinearGroup.det hu₁
    simp only [map_mul, map_inv, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hd
    have hcancel : A.det⁻¹ * U1.det * A.det = U1.det := by
      rw [mul_comm (A.det⁻¹) U1.det, mul_assoc, inv_mul_cancel, mul_one]
    rw [hcancel] at hd
    have h1 : u₁ ^ 2 = 1 := left_eq_mul.mp hd
    simpa using congrArg Units.val h1
  have hu₂_det : (u₂ : F) ^ 2 = 1 := by
    have hd := congrArg Matrix.GeneralLinearGroup.det hu₂
    simp only [map_mul, map_inv, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hd
    have hcancel : A.det⁻¹ * L1.det * A.det = L1.det := by
      rw [mul_comm (A.det⁻¹) L1.det, mul_assoc, inv_mul_cancel, mul_one]
    rw [hcancel] at hd
    have h1 : u₂ ^ 2 = 1 := left_eq_mul.mp hd
    simpa using congrArg Units.val h1
  have hsq_eq_one : ∀ y : F, y ^ 2 = 1 → y = 1 := fun y hy ↦ by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hsub : (y + 1) ^ 2 = 0 := by
      calc (y + 1) ^ 2 = y ^ 2 + 2 * y + 1 := by ring
        _ = 1 + 0 * y + 1 := by rw [hy, h2]
        _ = (2 : F) := by ring
        _ = 0 := h2
    have hsum0 : y + 1 = 0 := sq_eq_zero_iff.mp hsub
    calc y = (y + 1) + 1 - 2 := by ring
      _ = 0 + 1 - 0 := by rw [hsum0, h2]
      _ = 1 := by ring
  have hu₁_one : (u₁ : F) = 1 := hsq_eq_one _ hu₁_det
  have hu₂_one : (u₂ : F) = 1 := hsq_eq_one _ hu₂_det
  have hU00 : a + c = a := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) hcommU
    simpa [U1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hu₁_one, a, c] using h
  have hU01 : b + d = a + b := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 1) hcommU
    simpa [U1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hu₁_one, a, b, d] using h
  have hL11 : b + d = d := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 1) hcommL
    simpa [L1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hu₂_one, b, d] using h
  have hc0 : c = 0 := by
    have := congrArg (fun z : F ↦ z - a) hU00
    simpa using this
  have hb0 : b = 0 := by
    have := congrArg (fun z : F ↦ z - d) hL11
    simpa using this
  have hda : d = a := by simpa [hb0] using hU01
  have ha0 : a ≠ 0 := by
    intro ha
    have hdetA : (A : Matrix (Fin 2) (Fin 2) F).det = 0 := by
      simp [Matrix.det_fin_two, a, b, c, d, ha, hb0, hc0, hda]
    exact A.det.ne_zero (by simpa using hdetA)
  have hA_scalar : A = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 a ha0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb0, hc0, hda]
  have hx_left : x.left = 1 := by
    rw [← hA, hA_scalar, Matrix.ProjGenLinGroup.mk_scalar]
  have hx_right : x.right = 1 := pglTwoRingAutAction_injective F (by
    ext g; rw [hconj g, hx_left]; simp)
  exact SemidirectProduct.ext hx_left hx_right

end PGammaLTwoConstruction

/-! ### 3. Concrete Example $G = \mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$ -/

section Example24Concrete

/-- The finite field $\mathrm{GF}(2^{p^2})$ for a prime $p$. -/
abbrev GaloisFieldTwoPowSq (p : ℕ) : Type :=
  @GaloisField 2 ⟨Nat.prime_two⟩ (p ^ 2)

/-- The projective semilinear group $\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$ over
$\mathrm{GF}(2^{p^2})$. -/
noncomputable abbrev PGammaLTwoPowSq (p : ℕ) : Type := PGammaLTwo (GaloisFieldTwoPowSq p)

/-- The canonical socle $T = \mathrm{PGL}(2, 2^{p^2}) \cong \mathrm{PSL}(2, 2^{p^2})$ inside
$\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$. -/
noncomputable abbrev pgammaLTwoPowSqSocle (p : ℕ) : Subgroup (PGammaLTwoPowSq p) :=
  pgammaLTwoPGLSubgroup (GaloisFieldTwoPowSq p)

/-- The unique maximal proper subgroup of $\mathrm{RingAut}(\mathrm{GF}(2^{p^2})) \cong C_{p^2}$
of order $p$, formed as the subgroup of $p$-th powers. -/
noncomputable def ringAutUniqueMaxSubgroup (p : ℕ) :
    Subgroup (RingAut (GaloisFieldTwoPowSq p)) :=
  Subgroup.closure {σ : RingAut (GaloisFieldTwoPowSq p) | ∃ τ, τ ^ p = σ}

/-- The unique maximal proper normal subgroup $T.p \trianglelefteq
\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$, defined as the preimage of the unique order-$p$
subgroup of $\mathrm{RingAut}(\mathrm{GF}(2^{p^2}))$ under the Galois projection. -/
noncomputable def pgammaLTwoPowSqMaxSubgroup (p : ℕ) : Subgroup (PGammaLTwoPowSq p) :=
  (ringAutUniqueMaxSubgroup p).comap
    (SemidirectProduct.rightHom (φ := pglTwoRingAutAction (GaloisFieldTwoPowSq p)))

private lemma natCard_galoisFieldTwoPowSq {p : ℕ} (hp : p.Prime) :
    Nat.card (GaloisFieldTwoPowSq p) = 2 ^ (p ^ 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact GaloisField.card 2 (p ^ 2) (pow_ne_zero 2 hp.ne_zero)

private lemma four_le_natCard_galoisFieldTwoPowSq {p : ℕ} (hp : p.Prime) :
    4 ≤ Nat.card (GaloisFieldTwoPowSq p) := by
  rw [natCard_galoisFieldTwoPowSq hp]
  have h2le : 2 ≤ p ^ 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (p ^ 2) := Nat.pow_le_pow_right (by norm_num) h2le

/-- For every prime $p$, $\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$ is finite. -/
instance instFinitePGammaLTwoPowSq (p : ℕ) : Finite (PGammaLTwoPowSq p) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF : Finite (GaloisFieldTwoPowSq p) := inferInstance
  have hPGL : Finite PGL(2, GaloisFieldTwoPowSq p) := Quotient.finite _
  have hAut : Finite (RingAut (GaloisFieldTwoPowSq p)) :=
    Finite.of_equiv _
      (PaperLib.SemilinearGroup.ringAutEquivGalZMod 2 (GaloisFieldTwoPowSq p)).symm.toEquiv
  exact Finite.of_equiv (PGL(2, GaloisFieldTwoPowSq p) × RingAut (GaloisFieldTwoPowSq p))
    { toFun := fun ⟨g, σ⟩ ↦ ⟨g, σ⟩
      invFun := fun x ↦ (x.left, x.right)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For every prime $p$, $\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$ is almost simple with socle
$\mathrm{PGL}(2, 2^{p^2}) \simeq^* \mathrm{PSL}(2, 2^{p^2})$. -/
theorem isAlmostSimple_pgammaLTwoPowSq {p : ℕ} (hp : p.Prime) :
    Group.IsAlmostSimple (PGammaLTwoPowSq p) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨⟨pgammaLTwoPowSqSocle p,
    isAlmostSimpleSocle_pgammaLTwoPGLSubgroup (GaloisFieldTwoPowSq p)
      (four_le_natCard_galoisFieldTwoPowSq hp)⟩⟩

/-- The socle of $\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$ equals `pgammaLTwoPowSqSocle p`. -/
theorem socle_pgammaLTwoPowSq {p : ℕ} (hp : p.Prime) :
    Subgroup.socle (PGammaLTwoPowSq p) = pgammaLTwoPowSqSocle p := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (isAlmostSimpleSocle_pgammaLTwoPGLSubgroup (GaloisFieldTwoPowSq p)
    (four_le_natCard_galoisFieldTwoPowSq hp)).socle_eq

private lemma natCard_ringAut_galoisFieldTwoPowSq {p : ℕ} (hp : p.Prime) :
    Nat.card (RingAut (GaloisFieldTwoPowSq p)) = p ^ 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [PaperLib.SemilinearGroup.card_ringAut (p := 2) (F := GaloisFieldTwoPowSq p)]
  exact GaloisField.finrank 2 (pow_ne_zero 2 hp.ne_zero)

private lemma isCyclic_ringAut_galoisFieldTwoPowSq {p : ℕ} :
    IsCyclic (RingAut (GaloisFieldTwoPowSq p)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isCyclic_of_surjective
    (PaperLib.SemilinearGroup.ringAutEquivGalZMod 2 (GaloisFieldTwoPowSq p)).symm.toMonoidHom
    (PaperLib.SemilinearGroup.ringAutEquivGalZMod 2 (GaloisFieldTwoPowSq p)).symm.surjective

private lemma exists_generator_ringAut {p : ℕ} (hp : p.Prime) :
    ∃ g : RingAut (GaloisFieldTwoPowSq p),
      orderOf g = p ^ 2 ∧ Subgroup.zpowers g = ⊤ := by
  have _ : IsCyclic (RingAut (GaloisFieldTwoPowSq p)) := isCyclic_ringAut_galoisFieldTwoPowSq
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := RingAut (GaloisFieldTwoPowSq p))
  have hz : Subgroup.zpowers g = ⊤ := by
    rw [eq_top_iff]; intro x _; exact hg x
  have hord : orderOf g = p ^ 2 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, natCard_ringAut_galoisFieldTwoPowSq hp]
  exact ⟨g, hord, hz⟩

private lemma ringAutUniqueMaxSubgroup_eq_zpowers {p : ℕ}
    {g : RingAut (GaloisFieldTwoPowSq p)} (hg : Subgroup.zpowers g = ⊤) :
    ringAutUniqueMaxSubgroup p = Subgroup.zpowers (g ^ p) := by
  apply le_antisymm
  · rw [ringAutUniqueMaxSubgroup, Subgroup.closure_le]
    rintro σ ⟨τ, rfl⟩
    have hτ : τ ∈ Subgroup.zpowers g := hg ▸ Subgroup.mem_top τ
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
    change (g ^ k) ^ p ∈ Subgroup.zpowers (g ^ p)
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨k, ?_⟩
    calc (g ^ p) ^ k = (g ^ (p : ℤ)) ^ k := by rw [zpow_natCast]
      _ = g ^ ((p : ℤ) * k) := (zpow_mul g (p : ℤ) k).symm
      _ = g ^ (k * (p : ℤ)) := by rw [mul_comm]
      _ = (g ^ k) ^ (p : ℤ) := zpow_mul g k (p : ℤ)
      _ = (g ^ k) ^ p := zpow_natCast _ p
  · rw [Subgroup.zpowers_le]
    exact Subgroup.subset_closure ⟨g, rfl⟩

private lemma natCard_ringAutUniqueMaxSubgroup {p : ℕ} (hp : p.Prime) :
    Nat.card (ringAutUniqueMaxSubgroup p) = p := by
  obtain ⟨g, hord, hz⟩ := exists_generator_ringAut hp
  rw [ringAutUniqueMaxSubgroup_eq_zpowers hz, Nat.card_zpowers,
    orderOf_pow' g hp.ne_zero, hord, sq, Nat.gcd_mul_left_left, Nat.mul_div_right _ hp.pos]

private lemma ringAutUniqueMaxSubgroup_ne_top {p : ℕ} (hp : p.Prime) :
    ringAutUniqueMaxSubgroup p ≠ ⊤ := by
  intro htop
  have hcard := congrArg (fun H : Subgroup (RingAut (GaloisFieldTwoPowSq p)) ↦ Nat.card H) htop
  rw [natCard_ringAutUniqueMaxSubgroup hp, Subgroup.card_top,
    natCard_ringAut_galoisFieldTwoPowSq hp] at hcard
  have hp1 : 1 < p := hp.one_lt
  nlinarith

private lemma le_ringAutUniqueMaxSubgroup_of_ne_top {p : ℕ} (hp : p.Prime)
    {H : Subgroup (RingAut (GaloisFieldTwoPowSq p))} (hH : H ≠ ⊤) :
    H ≤ ringAutUniqueMaxSubgroup p := by
  obtain ⟨g, hord, hz⟩ := exists_generator_ringAut hp
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Finite (RingAut (GaloisFieldTwoPowSq p)) :=
    Finite.of_equiv _
      (PaperLib.SemilinearGroup.ringAutEquivGalZMod 2 (GaloisFieldTwoPowSq p)).symm.toEquiv
  have hcard_aut : Nat.card (RingAut (GaloisFieldTwoPowSq p)) = p ^ 2 :=
    natCard_ringAut_galoisFieldTwoPowSq hp
  have hdvd : Nat.card H ∣ p ^ 2 := by
    have h0 := Subgroup.card_subgroup_dvd_card H
    rwa [hcard_aut] at h0
  have hlt : Nat.card H < p ^ 2 := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (pow_pos hp.pos 2) hdvd) fun heq ↦ hH ?_
    exact Subgroup.eq_top_of_card_eq H (heq.trans hcard_aut.symm)
  obtain ⟨k, hk_le, hk_card⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_lt : k < 2 := by
    by_contra! h2
    have hk2 : k = 2 := le_antisymm hk_le h2
    rw [hk2] at hk_card; omega
  have hH_card_dvd_p : Nat.card H ∣ p := by
    interval_cases k
    · simp [hk_card]
    · simp [hk_card]
  intro x hx
  have hx_pow_p : x ^ p = 1 := by
    have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    obtain ⟨m, hm⟩ := hH_card_dvd_p
    have h2 : (⟨x, hx⟩ : H) ^ (Nat.card H * m) = 1 := by rw [pow_mul, h1, one_pow]
    have h3 : x ^ (Nat.card H * m) = 1 := by simpa using congrArg Subtype.val h2
    rwa [← hm] at h3
  have hx_mem : x ∈ Subgroup.zpowers g := hz ▸ Subgroup.mem_top x
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
  have ha_p : g ^ (a * p) = 1 := by
    rw [zpow_mul, ha, zpow_natCast, hx_pow_p]
  have hdvd_ap : ((p ^ 2 : ℕ) : ℤ) ∣ a * p := by
    rw [← hord]
    exact orderOf_dvd_iff_zpow_eq_one.mpr ha_p
  have hp_dvd_a : (p : ℤ) ∣ a := by
    obtain ⟨m, hm⟩ := hdvd_ap
    refine ⟨m, ?_⟩
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast at hm
    nlinarith
  obtain ⟨b, hb⟩ := hp_dvd_a
  rw [ringAutUniqueMaxSubgroup_eq_zpowers hz, Subgroup.mem_zpowers_iff]
  refine ⟨b, ?_⟩
  rw [← ha, hb, ← zpow_natCast, ← zpow_mul]

/-- Every proper normal subgroup $N \trianglelefteq \mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$
is contained in `pgammaLTwoPowSqMaxSubgroup p`. -/
theorem le_pgammaLTwoPowSqMaxSubgroup_of_normal_of_ne_top {p : ℕ} (hp : p.Prime)
    {N : Subgroup (PGammaLTwoPowSq p)} [N.Normal] (hN : N ≠ ⊤) :
    N ≤ pgammaLTwoPowSqMaxSubgroup p := by
  let π := SemidirectProduct.rightHom (φ := pglTwoRingAutAction (GaloisFieldTwoPowSq p))
  have hmap_ne_top : N.map π ≠ ⊤ := by
    intro htop
    by_cases hNbot : N = ⊥
    · subst hNbot
      rw [Subgroup.map_bot] at htop
      have hcard := congrArg (fun H : Subgroup (RingAut (GaloisFieldTwoPowSq p)) ↦ Nat.card H)
        htop
      rw [Subgroup.card_bot, Subgroup.card_top, natCard_ringAut_galoisFieldTwoPowSq hp] at hcard
      have hp1 : 1 < p := hp.one_lt
      nlinarith
    · have hSoc : pgammaLTwoPowSqSocle p ≤ N := by
        let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact (isAlmostSimpleSocle_pgammaLTwoPGLSubgroup (GaloisFieldTwoPowSq p)
          (four_le_natCard_galoisFieldTwoPowSq hp)).le_of_normal_of_ne_bot hNbot
      have hNtop : N = ⊤ := by
        rw [eq_top_iff]; intro x _
        have hmem : π x ∈ N.map π := htop ▸ Subgroup.mem_top _
        obtain ⟨y, hyN, hy_eq⟩ := Subgroup.mem_map.mp hmem
        have hdiff : x * y⁻¹ ∈ pgammaLTwoPowSqSocle p := by
          change π (x * y⁻¹) = 1
          rw [map_mul, map_inv, hy_eq, mul_inv_cancel]
        have hx : x * y⁻¹ * y ∈ N := N.mul_mem (hSoc hdiff) hyN
        simpa using hx
      exact hN hNtop
  intro x hx
  exact le_ringAutUniqueMaxSubgroup_of_ne_top hp hmap_ne_top (Subgroup.mem_map_of_mem π hx)

/-- `pgammaLTwoPowSqMaxSubgroup p` is a proper normal subgroup of
$\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$ strictly containing the socle. -/
theorem socle_lt_pgammaLTwoPowSqMaxSubgroup {p : ℕ} (hp : p.Prime) :
    Subgroup.socle (PGammaLTwoPowSq p) < pgammaLTwoPowSqMaxSubgroup p := by
  rw [socle_pgammaLTwoPowSq hp]
  refine lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ ?_
  · rw [pgammaLTwoPowSqMaxSubgroup, Subgroup.mem_comap]
    change x.right ∈ ringAutUniqueMaxSubgroup p
    have hxr : x.right = 1 := hx
    rw [hxr]
    exact (ringAutUniqueMaxSubgroup p).one_mem
  · obtain ⟨g, hord, hz⟩ := exists_generator_ringAut hp
    have hgp_mem : g ^ p ∈ ringAutUniqueMaxSubgroup p := by
      rw [ringAutUniqueMaxSubgroup_eq_zpowers hz]
      exact Subgroup.mem_zpowers (g ^ p)
    have hgp_ne : g ^ p ≠ 1 := fun h1 ↦ by
      have hdvd : p ^ 2 ∣ p := hord ▸ orderOf_dvd_of_pow_eq_one h1
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
      have hp1 : 1 < p := hp.one_lt
      nlinarith
    have hinr : SemidirectProduct.inr (φ := pglTwoRingAutAction (GaloisFieldTwoPowSq p))
        (g ^ p) ∈ pgammaLTwoPowSqMaxSubgroup p := hgp_mem
    rw [← heq] at hinr
    exact hgp_ne hinr

/-- `pgammaLTwoPowSqMaxSubgroup p` is a proper subgroup of
$\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$. -/
theorem pgammaLTwoPowSqMaxSubgroup_ne_top {p : ℕ} (hp : p.Prime) :
    pgammaLTwoPowSqMaxSubgroup p ≠ ⊤ := by
  intro htop
  apply ringAutUniqueMaxSubgroup_ne_top hp
  rw [eq_top_iff]; intro σ _
  have hmem : SemidirectProduct.inr (φ := pglTwoRingAutAction (GaloisFieldTwoPowSq p)) σ ∈
      pgammaLTwoPowSqMaxSubgroup p := htop ▸ Subgroup.mem_top _
  exact hmem

/-- `pgammaLTwoPowSqMaxSubgroup p` is normal in $\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$. -/
theorem normal_pgammaLTwoPowSqMaxSubgroup {p : ℕ} :
    (pgammaLTwoPowSqMaxSubgroup p).Normal := by
  have _ : IsCyclic (RingAut (GaloisFieldTwoPowSq p)) := isCyclic_ringAut_galoisFieldTwoPowSq
  have hcomm : IsMulCommutative (RingAut (GaloisFieldTwoPowSq p)) := inferInstance
  have hnorm : (ringAutUniqueMaxSubgroup p).Normal :=
    { conj_mem := fun n hn g ↦ by
        rw [hcomm.is_comm.comm g n, mul_inv_cancel_right]; exact hn }
  exact Subgroup.Normal.comap hnorm _

/-- `pgammaLTwoPowSqMaxSubgroup p` is characteristic in
$\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$, being the unique maximal proper normal subgroup. -/
theorem characteristic_pgammaLTwoPowSqMaxSubgroup {p : ℕ} (hp : p.Prime) :
    (pgammaLTwoPowSqMaxSubgroup p).Characteristic := by
  have _ : (pgammaLTwoPowSqMaxSubgroup p).Normal := normal_pgammaLTwoPowSqMaxSubgroup
  rw [Subgroup.characteristic_iff_comap_eq]
  intro σ
  have _ : ((pgammaLTwoPowSqMaxSubgroup p).comap σ.toMonoidHom).Normal :=
    Subgroup.Normal.comap inferInstance _
  have hne : (pgammaLTwoPowSqMaxSubgroup p).comap σ.toMonoidHom ≠ ⊤ := by
    intro htop
    apply pgammaLTwoPowSqMaxSubgroup_ne_top hp
    rw [eq_top_iff]; intro x _
    have h := htop ▸ Subgroup.mem_top (σ.symm x)
    simpa using h
  have hle1 : (pgammaLTwoPowSqMaxSubgroup p).comap σ.toMonoidHom ≤
      pgammaLTwoPowSqMaxSubgroup p :=
    le_pgammaLTwoPowSqMaxSubgroup_of_normal_of_ne_top hp hne
  have hcard : Nat.card ↥((pgammaLTwoPowSqMaxSubgroup p).comap σ.toMonoidHom) =
      Nat.card ↥(pgammaLTwoPowSqMaxSubgroup p) := by
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨σ.symm y, by simpa using hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (σ.apply_symm_apply y) }
  exact Subgroup.eq_of_le_of_card_ge hle1 (le_of_eq hcard.symm)

/-- For every prime $p$ (in particular every odd prime $p$) and every subset
$C \subseteq \mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$, the unique element of
$\mathcal{A}_{\max}(\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2}); C)$ is
`pgammaLTwoPowSqMaxSubgroup p` ($= T.p$). -/
theorem maxInvNormalProperSubgroups_pgammaLTwoPowSq {p : ℕ} (hp : p.Prime)
    (C : Set (PGammaLTwoPowSq p)) :
    maxInvNormalProperSubgroups (PGammaLTwoPowSq p) C = {pgammaLTwoPowSqMaxSubgroup p} := by
  have _ : (pgammaLTwoPowSqMaxSubgroup p).Normal := normal_pgammaLTwoPowSqMaxSubgroup
  have hchar := characteristic_pgammaLTwoPowSqMaxSubgroup hp
  have hmem : pgammaLTwoPowSqMaxSubgroup p ∈
      invNormalProperSubgroups (PGammaLTwoPowSq p) C :=
    ⟨inferInstance, pgammaLTwoPowSqMaxSubgroup_ne_top hp, fun σ _ ↦
      Subgroup.characteristic_iff_map_eq.mp hchar σ⟩
  ext N
  rw [Set.mem_singleton_iff, mem_maxInvNormalProperSubgroups_iff_forall_eq]
  refine ⟨fun ⟨hN, hmax⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · have _ : N.Normal := hN.1
    exact (hmax hmem (le_pgammaLTwoPowSqMaxSubgroup_of_normal_of_ne_top hp hN.2.1)).symm
  · subst hEq
    refine ⟨hmem, fun K hK hle ↦ ?_⟩
    have _ : K.Normal := hK.1
    exact le_antisymm (le_pgammaLTwoPowSqMaxSubgroup_of_normal_of_ne_top hp hK.2.1) hle

/-- For every prime $p$ and every subset $C \subseteq \mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$,
the relative Frattini subgroup satisfies $\Phi(G; C) = T.p$, strictly containing the socle
$T = \mathrm{PSL}(2, 2^{p^2})$ and strictly larger than $\Phi(G) = \bot$. -/
theorem relFrattini_pgammaLTwoPowSq {p : ℕ} (hp : p.Prime) (C : Set (PGammaLTwoPowSq p)) :
    relFrattini (PGammaLTwoPowSq p) C = pgammaLTwoPowSqMaxSubgroup p ∧
      Subgroup.socle (PGammaLTwoPowSq p) < relFrattini (PGammaLTwoPowSq p) C ∧
      frattini (PGammaLTwoPowSq p) = ⊥ ∧
      frattini (PGammaLTwoPowSq p) < relFrattini (PGammaLTwoPowSq p) C := by
  have _ : Group.IsAlmostSimple (PGammaLTwoPowSq p) := isAlmostSimple_pgammaLTwoPowSq hp
  have hphi : relFrattini (PGammaLTwoPowSq p) C = pgammaLTwoPowSqMaxSubgroup p := by
    rw [relFrattini_def, maxInvNormalProperSubgroups_pgammaLTwoPowSq hp C, iInf_singleton]
  have hsoc_lt : Subgroup.socle (PGammaLTwoPowSq p) < relFrattini (PGammaLTwoPowSq p) C := by
    rw [hphi]; exact socle_lt_pgammaLTwoPowSqMaxSubgroup hp
  have hsoc_ne_top : Subgroup.socle (PGammaLTwoPowSq p) ≠ ⊤ :=
    ne_of_lt (lt_of_lt_of_le hsoc_lt le_top)
  have hfrat_bot : frattini (PGammaLTwoPowSq p) = ⊥ :=
    frattini_eq_bot_of_isAlmostSimple
  have hfrat_lt : frattini (PGammaLTwoPowSq p) < relFrattini (PGammaLTwoPowSq p) C :=
    frattini_lt_relFrattini_of_isAlmostSimple hsoc_ne_top C
  exact ⟨hphi, hsoc_lt, hfrat_bot, hfrat_lt⟩

/-- The index of the unique maximal proper normal subgroup $T.p$ in
$\mathrm{P}\Gamma\mathrm{L}(2, 2^{p^2})$ equals $p$. -/
theorem index_pgammaLTwoPowSqMaxSubgroup {p : ℕ} (hp : p.Prime) :
    (pgammaLTwoPowSqMaxSubgroup p).index = p := by
  let π := SemidirectProduct.rightHom (φ := pglTwoRingAutAction (GaloisFieldTwoPowSq p))
  have hsurj : Function.Surjective π := fun σ ↦ ⟨SemidirectProduct.inr σ, rfl⟩
  rw [pgammaLTwoPowSqMaxSubgroup, Subgroup.index_comap_of_surjective _ hsurj]
  have hmul : Nat.card (ringAutUniqueMaxSubgroup p) * (ringAutUniqueMaxSubgroup p).index =
      Nat.card (RingAut (GaloisFieldTwoPowSq p)) :=
    Subgroup.card_mul_index (ringAutUniqueMaxSubgroup p)
  have hcard_sub : Nat.card (ringAutUniqueMaxSubgroup p) = p :=
    natCard_ringAutUniqueMaxSubgroup hp
  have hcard_aut : Nat.card (RingAut (GaloisFieldTwoPowSq p)) = p * p := by
    simpa [sq] using natCard_ringAut_galoisFieldTwoPowSq hp
  rw [hcard_sub, hcard_aut] at hmul
  exact Nat.eq_of_mul_eq_mul_left hp.pos hmul

end Example24Concrete

end Papers.arxiv_2102_10876
