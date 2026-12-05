module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Soncodi, "Automorphisms of the
   Lattice of Classical Modal Logics", arXiv:2103.12709v1, https://arxiv.org/abs/2103.12709,
   DOI: https://doi.org/10.1007/s11225-015-9638-8. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12709.ModalContexts
public import Papers.arxiv_2103_12709.PrimeURTables
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Left-Hand-Right-Hand Proof Transformation and Automorphisms of $\mathrm{CExt}\mathbf{E}$

Syntactic Left-Hand-Right-Hand (LH-RH) derivation transport under prime uniform replacements
$\varrho \in \mathcal{R}_p(1)$, induced complete-lattice order automorphisms
$f_\varrho : \mathrm{CExt}\mathbf{E} \simeq_o \mathrm{CExt}\mathbf{E}$ sending
$\mathbf{S} \mapsto \mathbf{S}_\varrho$, failure of $\mathbf{K}$-invariance under modal
complementation $\varrho_6$, faithfulness via the four atomic $\mathbf{E}[0, 1]$ modal systems
for every propositional variable type `K`, and the $24$-element automorphism subgroup
$\mathcal{A}_p(1) \le \mathrm{Aut}(\mathrm{CExt}\mathbf{E})$ isomorphic to $\mathrm{S}_4$,
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.PrimeUR.mapLogic`,
  `Papers.arxiv_2103_12709.PrimeUR.mem_mapLogic_iff`,
  `Papers.arxiv_2103_12709.PrimeUR.applyFormula_mem_mapLogic_iff`,
  `Papers.arxiv_2103_12709.PrimeUR.mem_mapLogic_iff_exists_equiv`,
  `Papers.arxiv_2103_12709.derivable_applyFormula_primeUR`,
  `Papers.arxiv_2103_12709.derivable_applyFormula_primeUR_iff`,
  `Papers.arxiv_2103_12709.PrimeUR.mapLogic_extend`,
  `Papers.arxiv_2103_12709.PrimeUR.mapLogic_ofNbhdFrame`: image classical modal logic
  $\mathbf{S}_\varrho \in \mathrm{CExt}\mathbf{E}$, two-sided LH-RH Hilbert derivation
  transport, and compatibility with axiomatic extensions and Scott–Montague neighborhood frames.
- `Papers.arxiv_2103_12709.PrimeUR.logicOrderIso`,
  `Papers.arxiv_2103_12709.PrimeUR.mapLogic_bot`,
  `Papers.arxiv_2103_12709.PrimeUR.mapLogic_top`,
  `Papers.arxiv_2103_12709.PrimeUR.mapLogic_inf`,
  `Papers.arxiv_2103_12709.PrimeUR.mapLogic_sup`,
  `Papers.arxiv_2103_12709.PrimeUR.mapLogic_sInf`,
  `Papers.arxiv_2103_12709.PrimeUR.mapLogic_sSup`,
  `Papers.arxiv_2103_12709.PrimeUR.rep_mem_mapLogic_iff`,
  `Papers.arxiv_2103_12709.ext_modalContextE_rep`,
  `Papers.arxiv_2103_12709.mapLogic_table2PrimeUR_six_normalK_ne`: complete-lattice order
  automorphisms $f_\varrho$ of `ClassicalModalLogic K`, context-representative correspondence,
  and non-invariance of normal modal logic $\mathbf{K}$.
- `Papers.arxiv_2103_12709.PrimeUR.mapLogic_injective_on_primeUR`,
  `Papers.arxiv_2103_12709.PrimeUR.logicOrderIso_injective`,
  `Papers.arxiv_2103_12709.PrimeUR.toLogicAut`,
  `Papers.arxiv_2103_12709.autSubgroup`,
  `Papers.arxiv_2103_12709.coe_autSubgroup`,
  `Papers.arxiv_2103_12709.autSubgroupMulEquivPrimeUR`,
  `Papers.arxiv_2103_12709.autSubgroupMulEquivPermFin4`,
  `Papers.arxiv_2103_12709.card_autSubgroup`,
  `Papers.arxiv_2103_12709.instNontrivialLogicAut`,
  `Papers.arxiv_2103_12709.nontrivial_logicOrderIso`: faithfulness across all variable types
  `K`, the $24$-element subgroup $\mathcal{A}_p(1) \cong \mathcal{R}_p(1) \cong \mathrm{S}_4$ of
  lattice automorphisms, and non-rigidity of $\mathrm{CExt}\mathbf{E}$.

## Source correspondence

- `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`), Section 4
  (LH-RH proof transformation and non-invariance of base $\mathbf{K}$, lines 1595–1684):
  `derivable_applyFormula_primeUR`, `derivable_applyFormula_primeUR_iff`,
  `top_box_notMem_mapLogic_table2PrimeUR_six_normalK`,
  `mapLogic_table2PrimeUR_six_normalK_ne`.
- `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`), Section 5
  (`\section{Automorphisms of CExtE}`, Theorem 15(a)–(b), lines 1686–1784):
  `ext_modalContextE_rep`, `PrimeUR.mapLogic`, `PrimeUR.mem_mapLogic_iff_exists_equiv`,
  `PrimeUR.logicOrderIso`, `PrimeUR.mapLogic_bot`, `PrimeUR.mapLogic_top`,
  `PrimeUR.mapLogic_inf`, `PrimeUR.mapLogic_sup`, `PrimeUR.mapLogic_sInf`,
  `PrimeUR.mapLogic_sSup`, `PrimeUR.rep_mem_mapLogic_iff`, `E01Atom.extend_toFormula_inj`,
  `PrimeUR.mapLogic_extend_e01Atom`, `PrimeUR.mapLogic_injective_on_primeUR`,
  `PrimeUR.logicOrderIso_injective`, `PrimeUR.toLogicAut`, `autSubgroup`, `coe_autSubgroup`,
  `autSubgroupMulEquivPrimeUR`, `autSubgroupMulEquivPermFin4`, `card_autSubgroup`,
  `instNontrivialLogicAut`, `nontrivial_logicOrderIso`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12709

open ModalLogic

/-! ### Left-Hand-Right-Hand Proof Transformation and Lattice Automorphisms -/

section LHRHProofTransformationAndLatticeAutomorphisms
universe u w

namespace PrimeUR

private lemma applyFormula_one_mem_iff {K : Type u} {S : ClassicalModalLogic K}
    {φ : ModalFormula K} :
    (1 : UniformReplacement).applyFormula φ ∈ S ↔ φ ∈ S := by
  have heq := equiv_of_bot (UniformReplacement.equiv_bot_applyFormula_one φ) S
  exact ⟨heq.mp, heq.mpr⟩

private lemma applyFormula_mul_mem_iff {K : Type u} {S : ClassicalModalLogic K}
    {φ : ModalFormula K} (ρ ρ' : UniformReplacement) :
    ρ'.applyFormula (ρ.applyFormula φ) ∈ S ↔ (ρ * ρ').applyFormula φ ∈ S := by
  have heq := equiv_of_bot (UniformReplacement.equiv_bot_applyFormula_mul ρ ρ' φ) S
  exact ⟨heq.mp, heq.mpr⟩

/-- Image classical modal logic $\mathbf{S}_\varrho \in \mathrm{CExt}\mathbf{E}$ of a classical
modal logic `S : ClassicalModalLogic K` under a prime uniform replacement $\varrho \in
\mathcal{R}_p(1)$, consisting of all modal formulas $\psi$ such that $\psi * \varrho^{-1} \in S$
(equivalently, all formulas $\mathbf{E}$-equiprovable to $\varphi * \varrho$ for some
$\varphi \in S$), closed under modus ponens, uniform substitution, and replacement of
equivalents via the Left-Hand-Right-Hand (LH-RH) proof transformation. -/
def mapLogic {K : Type u} (ϱ : PrimeUR) (S : ClassicalModalLogic K) :
    ClassicalModalLogic K where
  carrier := {ψ : ModalFormula K | ϱ⁻¹.val.applyFormula ψ ∈ S}
  prop_taut' _ hψ :=
    (@bot_le (ClassicalModalLogic K) _ _ S)
      (ϱ⁻¹.val.mem_bot_applyFormula ((⊥ : ClassicalModalLogic K).prop_taut hψ))
  box_dual' ψ :=
    (@bot_le (ClassicalModalLogic K) _ _ S)
      (ϱ⁻¹.val.mem_bot_applyFormula ((⊥ : ClassicalModalLogic K).box_dual ψ))
  mp' _ _ himp hφ := by
    rw [Set.mem_ofPred_eq, UniformReplacement.applyFormula_imp] at himp
    exact S.mp himp hφ
  subst' φ σ hφ := by
    change ϱ⁻¹.val.applyFormula (φ.bindVar σ) ∈ S
    rw [UniformReplacement.applyFormula_bindVar]
    exact S.subst (fun k ↦ ϱ⁻¹.val.applyFormula (σ k)) hφ
  re_dia' _ _ h := by
    rw [Set.mem_ofPred_eq, UniformReplacement.applyFormula_biff] at h ⊢
    rw [UniformReplacement.applyFormula_dia, UniformReplacement.applyFormula_dia]
    exact ClassicalModalLogic.equiv_iff.mp
      (ϱ⁻¹.val.equiv_applySingle (ClassicalModalLogic.equiv_iff.mpr h))

lemma mapLogic_def {K : Type u} (ϱ : PrimeUR) (S : ClassicalModalLogic K) :
    (ϱ.mapLogic S : Set (ModalFormula K)) =
      {ψ : ModalFormula K | ϱ⁻¹.val.applyFormula ψ ∈ S} := by rfl

/-- Membership characterization for `PrimeUR.mapLogic`: $\varphi \in \mathbf{S}_\varrho$ if and
only if $\varphi * \varrho^{-1} \in \mathbf{S}$. -/
@[grind =] theorem mem_mapLogic_iff {K : Type u} {ϱ : PrimeUR} {S : ClassicalModalLogic K}
    {φ : ModalFormula K} :
    φ ∈ ϱ.mapLogic S ↔ (ϱ⁻¹ : PrimeUR).val.applyFormula φ ∈ S := by rfl

/-- Left-Hand-Right-Hand theoremhood correspondence: $\varphi * \varrho \in \mathbf{S}_\varrho$
if and only if $\varphi \in \mathbf{S}$. -/
@[simp, grind =] theorem applyFormula_mem_mapLogic_iff {K : Type u} {ϱ : PrimeUR}
    {S : ClassicalModalLogic K} {φ : ModalFormula K} :
    ϱ.val.applyFormula φ ∈ ϱ.mapLogic S ↔ φ ∈ S := by
  rw [mem_mapLogic_iff, applyFormula_mul_mem_iff, Units.mul_inv, applyFormula_one_mem_iff]

/-- Provable equivalence in `ϱ.mapLogic S` between $\varrho$-transformed formulas corresponds to
provable equivalence in `S`. -/
theorem equiv_applyFormula_mapLogic_iff {K : Type u} {ϱ : PrimeUR} {S : ClassicalModalLogic K}
    {φ ψ : ModalFormula K} :
    (ϱ.mapLogic S).Equiv (ϱ.val.applyFormula φ) (ϱ.val.applyFormula ψ) ↔ S.Equiv φ ψ := by
  rw [ClassicalModalLogic.equiv_iff, ← UniformReplacement.applyFormula_biff,
    applyFormula_mem_mapLogic_iff, ClassicalModalLogic.equiv_iff]

/-- Forward image characterization of `PrimeUR.mapLogic`: $\psi \in \mathbf{S}_\varrho$ if and
only if $\psi$ is $\mathbf{E}$-equiprovable to $\varphi * \varrho$ for some
$\varphi \in \mathbf{S}$. -/
theorem mem_mapLogic_iff_exists_equiv {K : Type u} {ϱ : PrimeUR} {S : ClassicalModalLogic K}
    {ψ : ModalFormula K} :
    ψ ∈ ϱ.mapLogic S ↔ ∃ φ ∈ S, (⊥ : ClassicalModalLogic K).Equiv ψ (ϱ.val.applyFormula φ) := by
  refine ⟨fun h ↦ ⟨ϱ⁻¹.val.applyFormula ψ, mem_mapLogic_iff.mp h, ?_⟩,
    fun ⟨φ, hφ, heq⟩ ↦ (equiv_of_bot heq (ϱ.mapLogic S)).mpr
      (applyFormula_mem_mapLogic_iff.mpr hφ)⟩
  have hmul := UniformReplacement.equiv_bot_applyFormula_mul ϱ⁻¹.val ϱ.val ψ
  rw [Units.inv_mul] at hmul
  exact (hmul.trans (UniformReplacement.equiv_bot_applyFormula_one ψ)).symm

end PrimeUR

/-- Syntactic Left-Hand-Right-Hand (LH-RH) derivation transport: any Hilbert derivation of
$\varphi$ over $\mathbf{E}$ from axiom set $A$ transforms under $\varrho \in \mathcal{R}_p(1)$
into a valid Hilbert derivation of $\varphi * \varrho$ from $\{\alpha * \varrho \mid \alpha \in
A\}$. -/
theorem derivable_applyFormula_primeUR {K : Type u} {A : Set (ModalFormula K)}
    {φ : ModalFormula K} (h : ClassicalModalLogic.Derivable A φ) (ϱ : PrimeUR) :
    ClassicalModalLogic.Derivable ((fun α ↦ ϱ.val.applyFormula α) '' A)
      (ϱ.val.applyFormula φ) := by
  let B : Set (ModalFormula K) := (fun α ↦ ϱ.val.applyFormula α) '' A
  have hsub : A ⊆ ((ϱ⁻¹.mapLogic (ClassicalModalLogic.extend B)) : Set (ModalFormula K)) := by
    intro α hα
    rw [SetLike.mem_coe, PrimeUR.mem_mapLogic_iff, inv_inv, ClassicalModalLogic.mem_extend]
    exact .ax ⟨α, hα, rfl⟩
  have hmem := h.mem_of_subset hsub
  rwa [PrimeUR.mem_mapLogic_iff, inv_inv, ClassicalModalLogic.mem_extend] at hmem

/-- Two-sided LH-RH derivability equivalence: $\varphi * \varrho$ is derivable over $\mathbf{E}$
from $\{\alpha * \varrho \mid \alpha \in A\}$ if and only if $\varphi$ is derivable from $A$. -/
theorem derivable_applyFormula_primeUR_iff {K : Type u} {A : Set (ModalFormula K)}
    {φ : ModalFormula K} (ϱ : PrimeUR) :
    ClassicalModalLogic.Derivable ((fun α ↦ ϱ.val.applyFormula α) '' A)
      (ϱ.val.applyFormula φ) ↔ ClassicalModalLogic.Derivable A φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ derivable_applyFormula_primeUR h ϱ⟩
  have hinv := derivable_applyFormula_primeUR h ϱ⁻¹
  rw [← ClassicalModalLogic.mem_extend] at hinv ⊢
  have hsub : (fun α ↦ ϱ⁻¹.val.applyFormula α) '' ((fun α ↦ ϱ.val.applyFormula α) '' A) ⊆
      (ClassicalModalLogic.extend A : Set (ModalFormula K)) := by
    rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    have heq := equiv_of_bot
      ((UniformReplacement.equiv_bot_applyFormula_mul ϱ.val ϱ⁻¹.val α).trans
        (Units.mul_inv ϱ ▸ UniformReplacement.equiv_bot_applyFormula_one α))
      (ClassicalModalLogic.extend A)
    exact heq.mpr (ClassicalModalLogic.subset_extend A hα)
  have hmem : ϱ⁻¹.val.applyFormula (ϱ.val.applyFormula φ) ∈ ClassicalModalLogic.extend A :=
    (ClassicalModalLogic.extend_le_iff.mpr hsub) hinv
  have heq := equiv_of_bot
    ((UniformReplacement.equiv_bot_applyFormula_mul ϱ.val ϱ⁻¹.val φ).trans
      (Units.mul_inv ϱ ▸ UniformReplacement.equiv_bot_applyFormula_one φ))
    (ClassicalModalLogic.extend A)
  exact heq.mp hmem

/-- Every classical modal logic over $\mathbb{N}$ is uniquely determined by the context classes
whose canonical DCF representatives belong to it. -/
theorem ext_modalContextE_rep {S₁ S₂ : ClassicalModalLogic ℕ}
    (h : ∀ (v d : ℕ) (x : ModalContextE v d), x.rep ∈ S₁ ↔ x.rep ∈ S₂) : S₁ = S₂ := by
  refine ClassicalModalLogic.ext_mem fun φ ↦ ?_
  obtain ⟨v, d, hφ⟩ := exists_inContext φ
  rw [ModalContextE.mem_logic_iff_rep_mem S₁ hφ, ModalContextE.mem_logic_iff_rep_mem S₂ hφ,
    h v d (ModalContextE.ofFormula φ hφ)]

namespace PrimeUR

/-- Monotonicity of `PrimeUR.mapLogic`. -/
theorem mapLogic_mono {K : Type u} (ϱ : PrimeUR) {S₁ S₂ : ClassicalModalLogic K}
    (h : S₁ ≤ S₂) : ϱ.mapLogic S₁ ≤ ϱ.mapLogic S₂ :=
  fun _ hψ ↦ mem_mapLogic_iff.mpr (h (mem_mapLogic_iff.mp hψ))

/-- Identity law for `PrimeUR.mapLogic`. -/
@[simp, grind =] theorem mapLogic_one {K : Type u} (S : ClassicalModalLogic K) :
    (1 : PrimeUR).mapLogic S = S :=
  ClassicalModalLogic.ext_mem fun _ ↦ by
    rw [mem_mapLogic_iff, inv_one, Units.val_one, applyFormula_one_mem_iff]

/-- Right-action composition law for `PrimeUR.mapLogic`:
`(ϱ₁ * ϱ₂).mapLogic S = ϱ₂.mapLogic (ϱ₁.mapLogic S)`. -/
@[simp, grind =] theorem mapLogic_mul {K : Type u} (ϱ₁ ϱ₂ : PrimeUR)
    (S : ClassicalModalLogic K) :
    (ϱ₁ * ϱ₂).mapLogic S = ϱ₂.mapLogic (ϱ₁.mapLogic S) :=
  ClassicalModalLogic.ext_mem fun _ ↦ by
    rw [mem_mapLogic_iff, mem_mapLogic_iff, mem_mapLogic_iff, applyFormula_mul_mem_iff,
      ← Units.val_mul, ← mul_inv_rev]

/-- Left inverse cancellation for `PrimeUR.mapLogic`. -/
@[simp, grind =] theorem mapLogic_inv_cancel_left {K : Type u} (ϱ : PrimeUR)
    (S : ClassicalModalLogic K) :
    ϱ⁻¹.mapLogic (ϱ.mapLogic S) = S := by
  rw [← mapLogic_mul, mul_inv_cancel, mapLogic_one]

/-- Right inverse cancellation for `PrimeUR.mapLogic`. -/
@[simp, grind =] theorem mapLogic_inv_cancel_right {K : Type u} (ϱ : PrimeUR)
    (S : ClassicalModalLogic K) :
    ϱ.mapLogic (ϱ⁻¹.mapLogic S) = S := by
  rw [← mapLogic_mul, inv_mul_cancel, mapLogic_one]

/-- Order-embedding equivalence for `PrimeUR.mapLogic`:
`ϱ.mapLogic S₁ ≤ ϱ.mapLogic S₂ ↔ S₁ ≤ S₂`. -/
@[simp, grind =] theorem mapLogic_le_mapLogic_iff {K : Type u} {ϱ : PrimeUR}
    {S₁ S₂ : ClassicalModalLogic K} :
    ϱ.mapLogic S₁ ≤ ϱ.mapLogic S₂ ↔ S₁ ≤ S₂ :=
  ⟨fun h ↦ by simpa only [mapLogic_inv_cancel_left] using ϱ⁻¹.mapLogic_mono h,
    fun h ↦ ϱ.mapLogic_mono h⟩

/-- Injectivity of `ϱ.mapLogic` on `ClassicalModalLogic K`. -/
theorem mapLogic_injective {K : Type u} (ϱ : PrimeUR) :
    Function.Injective (ϱ.mapLogic : ClassicalModalLogic K → ClassicalModalLogic K) :=
  fun _ _ h ↦ le_antisymm (mapLogic_le_mapLogic_iff.mp h.le) (mapLogic_le_mapLogic_iff.mp h.ge)

@[simp, grind =] theorem mapLogic_inj {K : Type u} {ϱ : PrimeUR}
    {S₁ S₂ : ClassicalModalLogic K} :
    ϱ.mapLogic S₁ = ϱ.mapLogic S₂ ↔ S₁ = S₂ :=
  (ϱ.mapLogic_injective).eq_iff

/-- Surjectivity of `ϱ.mapLogic` on `ClassicalModalLogic K`. -/
theorem mapLogic_surjective {K : Type u} (ϱ : PrimeUR) :
    Function.Surjective (ϱ.mapLogic : ClassicalModalLogic K → ClassicalModalLogic K) :=
  fun S ↦ ⟨ϱ⁻¹.mapLogic S, ϱ.mapLogic_inv_cancel_right S⟩

/-- Bijectivity of `ϱ.mapLogic` on `ClassicalModalLogic K`. -/
theorem mapLogic_bijective {K : Type u} (ϱ : PrimeUR) :
    Function.Bijective (ϱ.mapLogic : ClassicalModalLogic K → ClassicalModalLogic K) :=
  ⟨ϱ.mapLogic_injective, ϱ.mapLogic_surjective⟩

/-- `PrimeUR.mapLogic` commutes with axiomatic extension `ClassicalModalLogic.extend`:
$(\mathbf{E} \oplus A)_\varrho = \mathbf{E} \oplus \{\varphi * \varrho \mid \varphi \in A\}$. -/
@[simp, grind =] theorem mapLogic_extend {K : Type u} (ϱ : PrimeUR)
    (A : Set (ModalFormula K)) :
    ϱ.mapLogic (ClassicalModalLogic.extend A) =
      ClassicalModalLogic.extend ((fun φ ↦ ϱ.val.applyFormula φ) '' A) := by
  refine le_antisymm ?_ (ClassicalModalLogic.extend_le_iff.mpr ?_)
  · rw [← mapLogic_le_mapLogic_iff (ϱ := ϱ⁻¹), mapLogic_inv_cancel_left,
      ClassicalModalLogic.extend_le_iff]
    intro φ hφ
    rw [SetLike.mem_coe, mem_mapLogic_iff, inv_inv]
    exact ClassicalModalLogic.subset_extend _ ⟨φ, hφ, rfl⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    rw [SetLike.mem_coe, applyFormula_mem_mapLogic_iff]
    exact ClassicalModalLogic.subset_extend A hφ

/-- Dual compatibility of `PrimeUR.mapLogic` with Scott–Montague neighborhood frame logics:
$\mathrm{Log}_{\mathrm{sm}}(N)_\varrho = \mathrm{Log}_{\mathrm{sm}}(\varrho^{-1} \cdot N)$. -/
theorem mapLogic_ofNbhdFrame {K : Type u} {W : Type w} (ϱ : PrimeUR)
    (N : W → Set (Set W)) :
    ϱ.mapLogic (ClassicalModalLogic.ofNbhdFrame (K := K) N) =
      ClassicalModalLogic.ofNbhdFrame (ϱ⁻¹.val.transformNbhd N) :=
  ClassicalModalLogic.ext_mem fun _ ↦ by
    rw [mem_mapLogic_iff, ClassicalModalLogic.mem_ofNbhdFrame,
      ClassicalModalLogic.mem_ofNbhdFrame, UniformReplacement.smValidOnFrame_applyFormula_iff]

/-- Complete-lattice order automorphism $f_\varrho : \mathrm{CExt}\mathbf{E} \to
\mathrm{CExt}\mathbf{E}$ sending $\mathbf{S} \mapsto \mathbf{S}_\varrho$ (`ϱ.mapLogic`) induced
on `ClassicalModalLogic K` by a prime uniform replacement $\varrho \in \mathcal{R}_p(1)$. -/
def logicOrderIso {K : Type u} (ϱ : PrimeUR) :
    ClassicalModalLogic K ≃o ClassicalModalLogic K where
  toFun := ϱ.mapLogic
  invFun := ϱ⁻¹.mapLogic
  left_inv := ϱ.mapLogic_inv_cancel_left
  right_inv := ϱ.mapLogic_inv_cancel_right
  map_rel_iff' := mapLogic_le_mapLogic_iff

@[simp, grind =] theorem logicOrderIso_apply {K : Type u} (ϱ : PrimeUR)
    (S : ClassicalModalLogic K) :
    ϱ.logicOrderIso S = ϱ.mapLogic S := by rfl

/-- The inverse order isomorphism `(ϱ.logicOrderIso).symm` equals `(ϱ⁻¹).logicOrderIso`. -/
@[simp] theorem logicOrderIso_symm {K : Type u} (ϱ : PrimeUR) :
    (ϱ.logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K).symm =
      ϱ⁻¹.logicOrderIso := by rfl

/-- The group inverse `(ϱ.logicOrderIso)⁻¹` in the automorphism group of `ClassicalModalLogic K`
equals `(ϱ⁻¹).logicOrderIso`. -/
@[simp] theorem logicOrderIso_inv {K : Type u} (ϱ : PrimeUR) :
    (ϱ.logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K)⁻¹ =
      ϱ⁻¹.logicOrderIso := by rfl

/-- The identity prime uniform replacement `1` induces the identity order automorphism on
`ClassicalModalLogic K`. -/
@[simp] theorem logicOrderIso_one {K : Type u} :
    ((1 : PrimeUR).logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K) = 1 := by
  ext S φ
  simp [RelIso.one_apply]

/-- Diagrammatic composition law for `PrimeUR.logicOrderIso` via `OrderIso.trans`:
`(ϱ₁ * ϱ₂).logicOrderIso = ϱ₁.logicOrderIso.trans ϱ₂.logicOrderIso`. -/
theorem logicOrderIso_mul_trans {K : Type u} (ϱ₁ ϱ₂ : PrimeUR) :
    ((ϱ₁ * ϱ₂).logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K) =
      ϱ₁.logicOrderIso.trans ϱ₂.logicOrderIso := by
  ext S φ
  simp

/-- Group-multiplication composition law for `PrimeUR.logicOrderIso` in
`ClassicalModalLogic K ≃o ClassicalModalLogic K`:
`(ϱ₁ * ϱ₂).logicOrderIso = ϱ₂.logicOrderIso * ϱ₁.logicOrderIso`. -/
@[simp] theorem logicOrderIso_mul {K : Type u} (ϱ₁ ϱ₂ : PrimeUR) :
    ((ϱ₁ * ϱ₂).logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K) =
      (ϱ₂.logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K) *
        ϱ₁.logicOrderIso := by
  ext S φ
  simp [RelIso.mul_apply]

/-- Minimal classical modal logic $\mathbf{E}$ (`⊥`) is fixed by every prime uniform
replacement. -/
@[simp, grind =] theorem mapLogic_bot {K : Type u} (ϱ : PrimeUR) :
    ϱ.mapLogic (⊥ : ClassicalModalLogic K) = ⊥ :=
  ϱ.logicOrderIso.map_bot

/-- Inconsistent modal logic $\mathbf{F}$ (`⊤`) is fixed by every prime uniform replacement. -/
@[simp, grind =] theorem mapLogic_top {K : Type u} (ϱ : PrimeUR) :
    ϱ.mapLogic (⊤ : ClassicalModalLogic K) = ⊤ :=
  ϱ.logicOrderIso.map_top

/-- `PrimeUR.mapLogic` preserves lattice infima $\mathbf{S}_1 \odot \mathbf{S}_2$:
`ϱ.mapLogic (S₁ ⊓ S₂) = ϱ.mapLogic S₁ ⊓ ϱ.mapLogic S₂`. -/
@[simp, grind =] theorem mapLogic_inf {K : Type u} (ϱ : PrimeUR)
    (S₁ S₂ : ClassicalModalLogic K) :
    ϱ.mapLogic (S₁ ⊓ S₂) = ϱ.mapLogic S₁ ⊓ ϱ.mapLogic S₂ :=
  ϱ.logicOrderIso.map_inf S₁ S₂

/-- `PrimeUR.mapLogic` preserves lattice suprema $\mathbf{S}_1 \oplus \mathbf{S}_2$:
`ϱ.mapLogic (S₁ ⊔ S₂) = ϱ.mapLogic S₁ ⊔ ϱ.mapLogic S₂`. -/
@[simp, grind =] theorem mapLogic_sup {K : Type u} (ϱ : PrimeUR)
    (S₁ S₂ : ClassicalModalLogic K) :
    ϱ.mapLogic (S₁ ⊔ S₂) = ϱ.mapLogic S₁ ⊔ ϱ.mapLogic S₂ :=
  ϱ.logicOrderIso.map_sup S₁ S₂

/-- `PrimeUR.mapLogic` preserves arbitrary infima in `ClassicalModalLogic K`. -/
@[simp] theorem mapLogic_sInf {K : Type u} (ϱ : PrimeUR)
    (𝒮 : Set (ClassicalModalLogic K)) :
    ϱ.mapLogic (sInf 𝒮) = sInf (ϱ.mapLogic '' 𝒮) := by
  simpa only [sInf_image, logicOrderIso_apply] using ϱ.logicOrderIso.map_sInf 𝒮

/-- `PrimeUR.mapLogic` preserves arbitrary suprema in `ClassicalModalLogic K`. -/
@[simp] theorem mapLogic_sSup {K : Type u} (ϱ : PrimeUR)
    (𝒮 : Set (ClassicalModalLogic K)) :
    ϱ.mapLogic (sSup 𝒮) = sSup (ϱ.mapLogic '' 𝒮) := by
  simpa only [sSup_image, logicOrderIso_apply] using ϱ.logicOrderIso.map_sSup 𝒮

@[simp, grind =] theorem mapLogic_eq_bot_iff {K : Type u} {ϱ : PrimeUR}
    {S : ClassicalModalLogic K} :
    ϱ.mapLogic S = ⊥ ↔ S = ⊥ :=
  ⟨fun h ↦ ϱ.mapLogic_injective (h.trans (ϱ.mapLogic_bot).symm),
    fun h ↦ by rw [h, mapLogic_bot]⟩

@[simp, grind =] theorem mapLogic_eq_top_iff {K : Type u} {ϱ : PrimeUR}
    {S : ClassicalModalLogic K} :
    ϱ.mapLogic S = ⊤ ↔ S = ⊤ :=
  ⟨fun h ↦ ϱ.mapLogic_injective (h.trans (ϱ.mapLogic_top).symm),
    fun h ↦ by rw [h, mapLogic_top]⟩

/-- Prime uniform replacements preserve and reflect coatoms (Post-complete maximal consistent
classical modal logics) in `ClassicalModalLogic K`. -/
@[simp] theorem isCoatom_mapLogic_iff {K : Type u} {ϱ : PrimeUR}
    {S : ClassicalModalLogic K} :
    IsCoatom (ϱ.mapLogic S) ↔ IsCoatom S :=
  ϱ.logicOrderIso.isCoatom_iff S

/-- Prime uniform replacements preserve and reflect atoms in `ClassicalModalLogic K`. -/
@[simp] theorem isAtom_mapLogic_iff {K : Type u} {ϱ : PrimeUR}
    {S : ClassicalModalLogic K} :
    IsAtom (ϱ.mapLogic S) ↔ IsAtom S :=
  ϱ.logicOrderIso.isAtom_iff S

/-- Context-representative membership characterization for `PrimeUR.mapLogic`: for any context
class $x \in \mathbf{E}[v, d]$, `x.rep ∈ ϱ.mapLogic S` holds if and only if
`ϱ⁻¹.val.applyFormula x.rep ∈ S`. -/
theorem rep_mem_mapLogic_iff {v d : ℕ} {ϱ : PrimeUR} {S : ClassicalModalLogic ℕ}
    {x : ModalContextE v d} :
    x.rep ∈ ϱ.mapLogic S ↔ ϱ⁻¹.val.applyFormula x.rep ∈ S := by
  rfl

end PrimeUR

/-- Non-invariance of normal modal logic $\mathbf{K}$ under prime uniform replacements: under
modal complementation $\varrho_6$, the necessitation axiom $\Box\top \in \mathbf{K}$ does not
belong to $\mathbf{K}_{\varrho_6}$. -/
theorem top_box_notMem_mapLogic_table2PrimeUR_six_normalK (K : Type u) :
    (ModalFormula.top.box : ModalFormula K) ∉
      (UniformReplacement.table2PrimeUR 6).mapLogic (ClassicalModalLogic.normalK K) := by
  intro hmem
  rw [PrimeUR.mem_mapLogic_iff, UniformReplacement.inv_table2PrimeUR,
    show UniformReplacement.table2InvIdx 6 = 6 by rw [UniformReplacement.table2InvIdx_def]; rfl,
    UniformReplacement.val_table2PrimeUR,
    UniformReplacement.applyFormula_box_of_modalDepth_eq_zero _ (by simp)] at hmem
  have hneg : (ModalFormula.top.box.neg : ModalFormula K) ∈ ClassicalModalLogic.normalK K := by
    have heq := equiv_of_bot
      (UniformReplacement.equiv_bot_neg_applySingle_neg_table2BoxFormula 6
        (.top : ModalFormula K))
      (ClassicalModalLogic.normalK K)
    rw [UniformReplacement.table2BoxFormula_def] at heq
    exact heq.mp hmem
  have htaut :
      ((ModalFormula.top.box.neg : ModalFormula K).imp
        (ModalFormula.top.box.imp .bot)).IsPropTautology := by
    rw [ModalFormula.isPropTautology_iff]
    intro _ vBox _
    cases vBox .top <;> simp
  have hbot : (ModalFormula.bot : ModalFormula K) ∈ ClassicalModalLogic.normalK K :=
    (ClassicalModalLogic.normalK K).mp
      ((ClassicalModalLogic.normalK K).mp
        ((ClassicalModalLogic.normalK K).prop_taut htaut) hneg)
      ClassicalModalLogic.top_box_mem_normalK
  exact (ClassicalModalLogic.normalK_lt_top K).ne
    (ClassicalModalLogic.bot_mem_iff_eq_top.mp hbot)

/-- Normal modal logic $\mathbf{K}$ is not closed under prime uniform replacement automorphisms:
$\mathbf{K}_{\varrho_6} \ne \mathbf{K}$ for every propositional variable type `K : Type u`. -/
theorem mapLogic_table2PrimeUR_six_normalK_ne (K : Type u) :
    (UniformReplacement.table2PrimeUR 6).mapLogic (ClassicalModalLogic.normalK K) ≠
      ClassicalModalLogic.normalK K :=
  fun hEq ↦ top_box_notMem_mapLogic_table2PrimeUR_six_normalK K
    (hEq.symm ▸ ClassicalModalLogic.top_box_mem_normalK)

end LHRHProofTransformationAndLatticeAutomorphisms

/-! ### Prime-Replacement Automorphism Subgroup and Non-Rigidity of $\mathrm{CExt}\mathbf{E}$ -/

section LogicAutomorphismSubgroup
universe u

/-- One-world neighborhood frame on `Unit` realizing the exact $(\Diamond\top, \Diamond\bot)$
Boolean truth-value pair of `A : E01Atom`. -/
private def atomOneWorldNbhd (A : E01Atom) (_ : Unit) : Set (Set Unit) :=
  match A with
  | .W => ∅
  | .D => {Set.univ}
  | .C => {∅}
  | .V => {∅, Set.univ}

private lemma empty_ne_univ_unit : (∅ : Set Unit) ≠ Set.univ :=
  fun h ↦ Set.notMem_empty () (h.symm ▸ Set.mem_univ ())

private lemma smSatisfies_toFormula_atomOneWorldNbhd {K : Type u} (A B : E01Atom)
    (V : K → Set Unit) (w : Unit) :
    (A.toFormula : ModalFormula K).SmSatisfies (atomOneWorldNbhd B) V w ↔ A = B := by
  cases w
  rw [E01Atom.smSatisfies_toFormula]
  have hp :
      (@decide ((ModalFormula.top : ModalFormula K).dia.SmSatisfies (atomOneWorldNbhd B) V ())
        (Classical.dec _),
       @decide ((ModalFormula.bot : ModalFormula K).dia.SmSatisfies (atomOneWorldNbhd B) V ())
        (Classical.dec _)) = E01Atom.equivBoolProd B := by
    cases B <;>
      simp [atomOneWorldNbhd, ModalFormula.smSatisfies_dia, empty_ne_univ_unit,
        empty_ne_univ_unit.symm]
  rw [hp, E01Atom.equivBoolProd.injective.eq_iff, eq_comm]

private lemma toFormula_mem_ofNbhdFrame_atomOneWorldNbhd_iff {K : Type u} (A B : E01Atom) :
    (A.toFormula : ModalFormula K) ∈
      ClassicalModalLogic.ofNbhdFrame (atomOneWorldNbhd B) ↔ A = B := by
  rw [ClassicalModalLogic.mem_ofNbhdFrame, ModalFormula.smValidOnFrame_iff]
  exact ⟨fun h ↦
      (smSatisfies_toFormula_atomOneWorldNbhd A B (fun _ ↦ ∅) ()).mp (h (fun _ ↦ ∅) ()),
    fun h V w ↦ (smSatisfies_toFormula_atomOneWorldNbhd A B V w).mpr h⟩

private lemma toFormula_mem_mapLogic_ofNbhdFrame_atomOneWorldNbhd_iff {K : Type u}
    (ϱ : PrimeUR) (A B : E01Atom) :
    (A.toFormula : ModalFormula K) ∈
      ϱ.mapLogic (ClassicalModalLogic.ofNbhdFrame (atomOneWorldNbhd B)) ↔
      PrimeUR.mulEquivPermE01Atom ϱ A = B := by
  rw [PrimeUR.mem_mapLogic_iff]
  have heq := equiv_of_bot (E01Atom.equiv_bot_applyFormula_toFormula (K := K) ϱ⁻¹ A)
    (ClassicalModalLogic.ofNbhdFrame (atomOneWorldNbhd B))
  have hperm : (PrimeUR.mulEquivPermE01Atom ϱ⁻¹)⁻¹ A = PrimeUR.mulEquivPermE01Atom ϱ A := by
    rw [map_inv, inv_inv]
  rw [hperm] at heq
  exact ⟨fun h ↦ (toFormula_mem_ofNbhdFrame_atomOneWorldNbhd_iff _ B).mp (heq.mp h),
    fun h ↦ heq.mpr ((toFormula_mem_ofNbhdFrame_atomOneWorldNbhd_iff _ B).mpr h)⟩

namespace E01Atom

/-- Over any propositional variable type `K`, an $\mathbf{E}[0, 1]$ atom formula `A.toFormula`
belongs to the axiomatic extension $\mathbf{E} \oplus \{B\}$ generated by `B.toFormula` if and
only if $A = B$. -/
@[grind =] theorem toFormula_mem_extend_toFormula_iff {K : Type u} (A B : E01Atom) :
    (A.toFormula : ModalFormula K) ∈
      ClassicalModalLogic.extend {(B.toFormula : ModalFormula K)} ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ClassicalModalLogic.subset_extend _ (Set.mem_singleton _)⟩
  have hle : ClassicalModalLogic.extend {(B.toFormula : ModalFormula K)} ≤
      ClassicalModalLogic.ofNbhdFrame (atomOneWorldNbhd B) :=
    ClassicalModalLogic.extend_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
      (toFormula_mem_ofNbhdFrame_atomOneWorldNbhd_iff B B).mpr rfl
  exact (toFormula_mem_ofNbhdFrame_atomOneWorldNbhd_iff A B).mp (hle h)

/-- Over any propositional variable type `K`, `A.toFormula` is Hilbert-derivable over
$\mathbf{E}$ from `{B.toFormula}` if and only if $A = B$. -/
@[simp, grind =] theorem derivable_toFormula_singleton_iff {K : Type u} (A B : E01Atom) :
    ClassicalModalLogic.Derivable {(B.toFormula : ModalFormula K)} A.toFormula ↔ A = B := by
  rw [← ClassicalModalLogic.mem_extend, toFormula_mem_extend_toFormula_iff]

/-- The four atomic $\mathbf{E}[0, 1]$ modal systems $\mathbf{E} \oplus \{\mathrm{W}\}$,
$\mathbf{E} \oplus \{\mathrm{D}\}$, $\mathbf{E} \oplus \{\mathrm{C}\}$, and $\mathbf{E} \oplus
\{\mathrm{V}\}$ in `ClassicalModalLogic K` are pairwise distinct for every variable type `K`. -/
@[simp, grind =] theorem extend_toFormula_inj {K : Type u} {A B : E01Atom} :
    ClassicalModalLogic.extend {(A.toFormula : ModalFormula K)} =
      ClassicalModalLogic.extend {(B.toFormula : ModalFormula K)} ↔ A = B :=
  ⟨fun h ↦ (toFormula_mem_extend_toFormula_iff A B).mp
      (h ▸ ClassicalModalLogic.subset_extend _ (Set.mem_singleton _)),
    fun h ↦ h ▸ rfl⟩

end E01Atom

namespace PrimeUR

/-- Permutation action of `PrimeUR.mapLogic` on the four atomic $\mathbf{E}[0, 1]$ axiomatic
systems: $(\mathbf{E} \oplus \{B\})_\varrho = \mathbf{E} \oplus \{\pi_\varrho^{-1}(B)\}$. -/
theorem mapLogic_extend_e01Atom {K : Type u} (ϱ : PrimeUR) (B : E01Atom) :
    ϱ.mapLogic (ClassicalModalLogic.extend {(B.toFormula : ModalFormula K)}) =
      ClassicalModalLogic.extend
        {(((mulEquivPermE01Atom ϱ)⁻¹ B).toFormula : ModalFormula K)} := by
  rw [mapLogic_extend, Set.image_singleton]
  have heq := E01Atom.equiv_bot_applyFormula_toFormula (K := K) ϱ B
  refine le_antisymm (ClassicalModalLogic.extend_le_iff.mpr (Set.singleton_subset_iff.mpr ?_))
    (ClassicalModalLogic.extend_le_iff.mpr (Set.singleton_subset_iff.mpr ?_))
  · exact (equiv_of_bot heq _).mpr (ClassicalModalLogic.subset_extend _ (Set.mem_singleton _))
  · exact (equiv_of_bot heq _).mp (ClassicalModalLogic.subset_extend _ (Set.mem_singleton _))

/-- Faithfulness of `PrimeUR.mapLogic` across all variable types `K : Type u`: distinct prime
uniform replacements induce distinct transformations of `ClassicalModalLogic K` by inducing
distinct permutations of the $\mathbf{E}[0, 1]$ systems. -/
theorem mapLogic_injective_on_primeUR (K : Type u) :
    Function.Injective
      (fun ϱ : PrimeUR ↦ (ϱ.mapLogic : ClassicalModalLogic K → ClassicalModalLogic K)) := by
  intro ϱ₁ ϱ₂ hEq
  refine mulEquivPermE01Atom.injective (Equiv.ext fun A ↦ ?_)
  have hA :
      (A.toFormula : ModalFormula K) ∈
        ϱ₁.mapLogic
          (ClassicalModalLogic.ofNbhdFrame (atomOneWorldNbhd (mulEquivPermE01Atom ϱ₁ A))) :=
    (toFormula_mem_mapLogic_ofNbhdFrame_atomOneWorldNbhd_iff ϱ₁ A _).mpr rfl
  have hS :
      ϱ₁.mapLogic
        (ClassicalModalLogic.ofNbhdFrame (atomOneWorldNbhd (mulEquivPermE01Atom ϱ₁ A))) =
      ϱ₂.mapLogic
        (ClassicalModalLogic.ofNbhdFrame (atomOneWorldNbhd (mulEquivPermE01Atom ϱ₁ A))) :=
    congrFun hEq _
  have hA' :
      (A.toFormula : ModalFormula K) ∈
        ϱ₂.mapLogic
          (ClassicalModalLogic.ofNbhdFrame (atomOneWorldNbhd (mulEquivPermE01Atom ϱ₁ A))) :=
    hS ▸ hA
  exact ((toFormula_mem_mapLogic_ofNbhdFrame_atomOneWorldNbhd_iff ϱ₂ A _).mp hA').symm

/-- Faithfulness of `PrimeUR.logicOrderIso` for every propositional variable type `K : Type u`:
$\varrho_1 = \varrho_2$ whenever $f_{\varrho_1} = f_{\varrho_2}$ on `ClassicalModalLogic K`. -/
theorem logicOrderIso_injective (K : Type u) :
    Function.Injective
      (fun ϱ : PrimeUR ↦ (ϱ.logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K)) :=
  fun _ _ h ↦ mapLogic_injective_on_primeUR K (funext fun S ↦ DFunLike.congr_fun h S)

@[simp, grind =] theorem logicOrderIso_inj {K : Type u} {ϱ₁ ϱ₂ : PrimeUR} :
    (ϱ₁.logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K) = ϱ₂.logicOrderIso ↔
      ϱ₁ = ϱ₂ :=
  (logicOrderIso_injective K).eq_iff

/-- Group homomorphism $\mathcal{R}_p(1) \to^* \mathrm{Aut}(\mathrm{CExt}\mathbf{E})$ sending
$\varrho \mapsto f_{\varrho^{-1}}$, aligning the right action
$(\mathbf{S}_{\varrho_1})_{\varrho_2} = \mathbf{S}_{\varrho_1 \varrho_2}$ with left composition
`(e₁ * e₂) S = e₁ (e₂ S)` in `ClassicalModalLogic K ≃o ClassicalModalLogic K`. -/
def toLogicAut (K : Type u) :
    PrimeUR →* (ClassicalModalLogic K ≃o ClassicalModalLogic K) where
  toFun ϱ := (ϱ⁻¹).logicOrderIso
  map_one' := by rw [inv_one, logicOrderIso_one]
  map_mul' ϱ₁ ϱ₂ := by rw [mul_inv_rev, logicOrderIso_mul]

lemma toLogicAut_def (K : Type u) (ϱ : PrimeUR) :
    toLogicAut K ϱ = (ϱ⁻¹).logicOrderIso (K := K) := by rfl

@[simp, grind =] theorem toLogicAut_apply {K : Type u} (ϱ : PrimeUR)
    (S : ClassicalModalLogic K) :
    toLogicAut K ϱ S = ϱ⁻¹.mapLogic S := by rfl

/-- Injectivity of `PrimeUR.toLogicAut K` for every variable type `K : Type u`. -/
theorem toLogicAut_injective (K : Type u) : Function.Injective (toLogicAut K) :=
  fun _ _ h ↦ inv_injective (logicOrderIso_injective K h)

end PrimeUR

/-- Subgroup $\mathcal{A}_p(1) \le \mathrm{Aut}(\mathrm{CExt}\mathbf{E})$ of complete-lattice
order automorphisms of `ClassicalModalLogic K` induced by prime uniform replacements
$\varrho \in \mathcal{R}_p(1)$. -/
def autSubgroup (K : Type u) :
    Subgroup (ClassicalModalLogic K ≃o ClassicalModalLogic K) :=
  (PrimeUR.toLogicAut K).range

lemma autSubgroup_def (K : Type u) :
    autSubgroup K = (PrimeUR.toLogicAut K).range := by rfl

/-- Every prime uniform replacement automorphism `ϱ.logicOrderIso` belongs to `autSubgroup K`. -/
theorem logicOrderIso_mem_autSubgroup {K : Type u} (ϱ : PrimeUR) :
    (ϱ.logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K) ∈ autSubgroup K :=
  ⟨ϱ⁻¹, by simp [PrimeUR.toLogicAut_def]⟩

/-- Membership characterization for `autSubgroup K`: an order automorphism of
`ClassicalModalLogic K` lies in $\mathcal{A}_p(1)$ if and only if it equals `ϱ.logicOrderIso`
for some $\varrho \in \mathcal{R}_p(1)$. -/
@[grind =] theorem mem_autSubgroup_iff {K : Type u}
    {f : ClassicalModalLogic K ≃o ClassicalModalLogic K} :
    f ∈ autSubgroup K ↔ ∃ ϱ : PrimeUR, ϱ.logicOrderIso = f :=
  ⟨fun ⟨ϱ, hϱ⟩ ↦ ⟨ϱ⁻¹, hϱ⟩, fun ⟨ϱ, hϱ⟩ ↦ ⟨ϱ⁻¹, by simpa [PrimeUR.toLogicAut_def] using hϱ⟩⟩

/-- The underlying set of `autSubgroup K` equals $\{f_\varrho \mid \varrho \in
\mathcal{R}_p(1)\}$. -/
theorem coe_autSubgroup (K : Type u) :
    (autSubgroup K : Set (ClassicalModalLogic K ≃o ClassicalModalLogic K)) =
      Set.range (fun ϱ : PrimeUR ↦
        (ϱ.logicOrderIso : ClassicalModalLogic K ≃o ClassicalModalLogic K)) := by
  ext f
  exact mem_autSubgroup_iff

/-- Group isomorphism between the prime-replacement automorphism subgroup `autSubgroup K` and
`PrimeUR` ($\mathcal{R}_p(1)$), valid for every propositional variable type `K : Type u`. -/
noncomputable def autSubgroupMulEquivPrimeUR (K : Type u) :
    autSubgroup K ≃* PrimeUR :=
  (MonoidHom.ofInjective (PrimeUR.toLogicAut_injective K)).symm

@[simp] theorem autSubgroupMulEquivPrimeUR_symm_apply {K : Type u} (ϱ : PrimeUR) :
    ((autSubgroupMulEquivPrimeUR K).symm ϱ :
      ClassicalModalLogic K ≃o ClassicalModalLogic K) = (ϱ⁻¹).logicOrderIso := by rfl

@[simp] theorem autSubgroupMulEquivPrimeUR_apply_logicOrderIso {K : Type u} (ϱ : PrimeUR) :
    autSubgroupMulEquivPrimeUR K ⟨ϱ.logicOrderIso, logicOrderIso_mem_autSubgroup ϱ⟩ = ϱ⁻¹ := by
  apply (autSubgroupMulEquivPrimeUR K).symm.injective
  ext S φ
  simp [autSubgroupMulEquivPrimeUR_symm_apply]

/-- Group isomorphism between the subgroup $\mathcal{A}_p(1)$ (`autSubgroup K`) of complete-
lattice automorphisms of $\mathrm{CExt}\mathbf{E}$ and the symmetric group `Equiv.Perm (Fin 4)`
($\mathrm{S}_4$), valid for every propositional variable type `K : Type u`. -/
noncomputable def autSubgroupMulEquivPermFin4 (K : Type u) :
    autSubgroup K ≃* Equiv.Perm (Fin 4) :=
  (autSubgroupMulEquivPrimeUR K).trans PrimeUR.mulEquivPermFin4

@[simp] theorem autSubgroupMulEquivPermFin4_symm_apply {K : Type u} (σ : Equiv.Perm (Fin 4)) :
    ((autSubgroupMulEquivPermFin4 K).symm σ :
      ClassicalModalLogic K ≃o ClassicalModalLogic K) =
      (PrimeUR.mulEquivPermFin4.symm σ⁻¹).logicOrderIso := by
  rw [map_inv]
  exact autSubgroupMulEquivPrimeUR_symm_apply (PrimeUR.mulEquivPermFin4.symm σ)

@[simp] theorem autSubgroupMulEquivPermFin4_apply_logicOrderIso {K : Type u} (ϱ : PrimeUR) :
    autSubgroupMulEquivPermFin4 K ⟨ϱ.logicOrderIso, logicOrderIso_mem_autSubgroup ϱ⟩ =
      (PrimeUR.mulEquivPermFin4 ϱ)⁻¹ := by
  change PrimeUR.mulEquivPermFin4
    (autSubgroupMulEquivPrimeUR K ⟨ϱ.logicOrderIso, logicOrderIso_mem_autSubgroup ϱ⟩) = _
  rw [autSubgroupMulEquivPrimeUR_apply_logicOrderIso, map_inv]

/-- Finite enumeration of `autSubgroup K` transported from `PrimeUR`. -/
noncomputable instance instFintypeAutSubgroup (K : Type u) : Fintype (autSubgroup K) :=
  Fintype.ofEquiv PrimeUR (autSubgroupMulEquivPrimeUR K).symm.toEquiv

/-- `Fintype.card` of the prime-replacement automorphism subgroup $\mathcal{A}_p(1)$ equals $24$
for every variable type `K : Type u`. -/
@[simp] theorem fintypeCard_autSubgroup (K : Type u) : Fintype.card (autSubgroup K) = 24 := by
  rw [Fintype.card_congr (autSubgroupMulEquivPrimeUR K).toEquiv, PrimeUR.card_primeUR]

/-- Cardinality `Nat.card` of the prime-replacement automorphism subgroup $\mathcal{A}_p(1)$
equals $24$ for every variable type `K : Type u`. -/
theorem card_autSubgroup (K : Type u) : Nat.card (autSubgroup K) = 24 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_autSubgroup]

/-- Non-rigidity of the lattice $\mathrm{CExt}\mathbf{E}$ of classical modal logics: for every
propositional variable type `K : Type u`, the order automorphism group
`ClassicalModalLogic K ≃o ClassicalModalLogic K` is nontrivial. -/
scoped instance instNontrivialLogicAut (K : Type u) :
    Nontrivial (ClassicalModalLogic K ≃o ClassicalModalLogic K) :=
  ⟨⟨(UniformReplacement.table2PrimeUR 0).logicOrderIso,
    (UniformReplacement.table2PrimeUR 6).logicOrderIso,
    fun h ↦ by
      have hidx := UniformReplacement.table2PrimeUR_bijective.1
        ((PrimeUR.logicOrderIso_injective K) h)
      exact absurd (congrArg Fin.val hidx) (by decide)⟩⟩

/-- Theorem form of non-rigidity of $\mathrm{CExt}\mathbf{E}$: for every propositional variable
type `K : Type u`, `ClassicalModalLogic K ≃o ClassicalModalLogic K` is nontrivial. -/
theorem nontrivial_logicOrderIso (K : Type u) :
    Nontrivial (ClassicalModalLogic K ≃o ClassicalModalLogic K) :=
  inferInstance

end LogicAutomorphismSubgroup

end Papers.arxiv_2103_12709

end
