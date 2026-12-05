module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Romain Azaïs, "Isomorphic
   unordered labeled trees up to substitution ciphering", arXiv:2105.05685 (v1),
   https://arxiv.org/abs/2105.05685, DOI: https://doi.org/10.1007/978-3-030-79987-8_27. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05685.TreeIsomorphism
import Mathlib.Tactic

/-!
# Substitution Ciphers, Tree Cipherings, Subgroup Restrictions, and Benchmarks

This module formalizes Section 2.2 (Tree cipherings), Remark 1 (Subgroup-restricted substitution
ciphers), Section 3.2 (Common node features preserved by a tree ciphering), Appendix A (Proof of
Theorem 1), and the concrete labeled-tree examples of Figures 2 and 5 from Florian Ingels and
Romain Azaïs, *"Isomorphic unordered labeled trees up to substitution ciphering"*
(`arXiv:2105.05685v1`), building on `Defs` and `TreeIsomorphism` under standard Lean axioms:

1. **Bijective binary relations (`annex:proof`)**:
   - Preservation of `IsBijectiveRel` under identity (`isBijectiveRel_id`), converse
     (`IsBijectiveRel.relInv`), and composition (`IsBijectiveRel.relComp`), canonical equivalence
     extraction `IsBijectiveRel.toEquiv`, and `isBijectiveRel_iff_exists_equiv`.
2. **Substitution ciphers $f_\varphi$, Appendix A Lemmas 1–2, and Theorem 1 (`ss:cipherings`)**:
   - Substitution cipher `substitutionCipher` ($f_\varphi : \mathcal{A}(T_1) \simeq
     \mathcal{A}(T_2)$), characterizations `isTreeCiphering_iff_label_eq_iff` and
     `isTreeCiphering_iff_exists_equiv`, Appendix A Lemma 1 (`inducedRel_comp`) and Lemma 2
     (`inducedRel_symm`), groupoid operations on `TreeCiphering`, equivalence-relation structure
     `cipherIsoSetoid` (Theorem 1), and preservation of common node features (Section 3.2).
3. **Subgroup-restricted substitution ciphers $\sim_G$ (`rmk:restriction`)**:
   - Equivalence-relation structure `restrictedCipherIsoSetoid`, bridges linking
     `IsRestrictedTreeCiphering G` to `inducedRel` and permutation-subgroup membership
     (`isRestrictedTreeCiphering_iff_exists_mem_inducedRel`,
     `isRestrictedTreeCiphering_iff_cipher_mem_of_alphabet_eq_univ`), and the trivial-subgroup
     characterization `restrictedCipherIso_bot_iff`.
4. **Concrete labeled-tree benchmarks (`fig:tree_exple`, `fig:rel_induite`)**:
   - Figure 2 (`fig2Tree` constructed via `RootedTree.ofParentMap`): `fig2LabeledTree1`,
     `fig2LabeledTree2`, `isTreeCiphering_fig2GoodIsom`, `not_isTreeCiphering_fig2BadIsom`, and
     `cipherIso_fig2`.
   - Figure 5 (`fig4Tree` equipped with `fig5LabeledTree1`, `fig5LabeledTree2` under `fig3Isom`):
     `fig5_inducedRel_B_alpha`, `fig5_inducedRel_B_beta`, `fig5_inducedRel_C_gamma`,
     `fig5_inducedRel_D_gamma`, and `not_isTreeCiphering_fig5`.

## Main declarations

- `Papers.arxiv_2105_05685.isBijectiveRel_id`, `Papers.arxiv_2105_05685.IsBijectiveRel.toEquiv`,
  `Papers.arxiv_2105_05685.isBijectiveRel_iff_exists_equiv`
- `Papers.arxiv_2105_05685.substitutionCipher`,
  `Papers.arxiv_2105_05685.inducedRel_comp`, `Papers.arxiv_2105_05685.inducedRel_symm`,
  `Papers.arxiv_2105_05685.TreeCiphering.commonNodeFeatures`,
  `Papers.arxiv_2105_05685.cipherIsoSetoid`
- `Papers.arxiv_2105_05685.isRestrictedTreeCiphering_iff_exists_mem_inducedRel`,
  `Papers.arxiv_2105_05685.isRestrictedTreeCiphering_iff_cipher_mem_of_alphabet_eq_univ`,
  `Papers.arxiv_2105_05685.restrictedCipherIsoSetoid`,
  `Papers.arxiv_2105_05685.restrictedCipherIso_bot_iff`
- `Papers.arxiv_2105_05685.fig2Tree`, `Papers.arxiv_2105_05685.isTreeCiphering_fig2GoodIsom`,
  `Papers.arxiv_2105_05685.not_isTreeCiphering_fig2BadIsom`,
  `Papers.arxiv_2105_05685.cipherIso_fig2`, `Papers.arxiv_2105_05685.not_isTreeCiphering_fig5`

## Source correspondence

Corresponds to `article.tex`:
- Appendix A (`annex:proof`, lines 858–892): `isBijectiveRel_id`, `IsBijectiveRel.relInv`,
  `IsBijectiveRel.relComp`, `IsBijectiveRel.toEquiv`, `isBijectiveRel_iff_exists_equiv`,
  `inducedRel_comp_subset`, `inducedRel_comp` (Lemma 1), `inducedRel_symm` (Lemma 2).
- Section 2.2 (`ss:cipherings`, lines 518–635), Definition 2 (`def:cipher-tree-isom`), and
  Theorem 1 (`th:equiv_relation`): `substitutionCipher`, `substitutionCipher_apply_iff`,
  `substitutionCipher_alphabetLabel`, `substitutionCipher_label`,
  `isTreeCiphering_iff_label_eq_iff`, `isTreeCiphering_iff_exists_equiv`, `cipherIso_refl`,
  `cipherIso_symm`, `cipherIso_trans`, `cipherIsoSetoid`, `CipherIso.topoIso`.
- Section 3.2 (`ss:bags`, line 676) and Section 3.4 (`ss:preprocessing`, line 747):
  `TreeCiphering.map_nodeDepth`, `TreeCiphering.map_ahuClass`, `TreeCiphering.cipher_label`,
  `TreeCiphering.map_parent`, `TreeCiphering.map_childrenSig_parent`,
  `TreeCiphering.commonNodeFeatures`.
- Remark 1 (`rmk:restriction`, lines 636–639): `IsRestrictedTreeCiphering.isTreeCiphering`,
  `isRestrictedTreeCiphering_iff_exists_mem_inducedRel`,
  `isRestrictedTreeCiphering_iff_cipher_mem_of_alphabet_eq_univ`, `restrictedCipherIso_refl`,
  `restrictedCipherIso_symm`, `restrictedCipherIso_trans`, `restrictedCipherIsoSetoid`,
  `restrictedCipherIso_bot_iff`.
- Figure 2 (`fig:tree_exple`, lines 222–366) and Figure 5 (`fig:rel_induite`, lines 529–618):
  `fig2Tree`, `fig2LabeledTree1`, `fig2LabeledTree2`, `fig2GoodIsom`, `fig2BadIsom`,
  `isTreeCiphering_fig2GoodIsom`, `not_isTreeCiphering_fig2BadIsom`, `cipherIso_fig2`,
  `fig5LabeledTree1`, `fig5LabeledTree2`, `not_isTreeCiphering_fig5`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 1. Bijective Binary Relations and Induced-Relation Basics (Appendix A) -/

/-- The equality relation on any type `E` is a bijective binary relation. -/
theorem isBijectiveRel_id {E : Type*} : IsBijectiveRel (@Eq E) :=
  (isBijectiveRel_def (@Eq E)).mpr
    ⟨fun x ↦ ⟨x, rfl, fun _ hy ↦ hy.symm⟩, fun y ↦ ⟨y, rfl, fun _ hx ↦ hx⟩⟩

namespace IsBijectiveRel

variable {E F G : Type*} {R : E → F → Prop} {S : F → G → Prop}

/-- Left uniqueness for a bijective relation: if `R x y₁` and `R x y₂`, then `y₁ = y₂`. -/
theorem eq_of_rel_left (hR : IsBijectiveRel R) {x : E} {y₁ y₂ : F}
    (h₁ : R x y₁) (h₂ : R x y₂) : y₁ = y₂ :=
  (((isBijectiveRel_def R).mp hR).1 x).unique h₁ h₂

/-- Right uniqueness for a bijective relation: if `R x₁ y` and `R x₂ y`, then `x₁ = x₂`. -/
theorem eq_of_rel_right (hR : IsBijectiveRel R) {x₁ x₂ : E} {y : F}
    (h₁ : R x₁ y) (h₂ : R x₂ y) : x₁ = x₂ :=
  (((isBijectiveRel_def R).mp hR).2 y).unique h₁ h₂

/-- If `R` is a bijective binary relation, then its converse $R^{-1}$ is also bijective. -/
theorem relInv (hR : IsBijectiveRel R) :
    IsBijectiveRel (_root_.Papers.arxiv_2105_05685.relInv R) := by
  obtain ⟨h1, h2⟩ := (isBijectiveRel_def R).mp hR
  rw [isBijectiveRel_def]
  simp only [relInv_apply]
  exact ⟨h2, h1⟩

/-- If `R : E → F → Prop` and `S : F → G → Prop` are bijective binary relations, then their
composition $S \circ R : E \to G \to \mathrm{Prop}$ is also bijective. -/
theorem relComp (hR : IsBijectiveRel R) (hS : IsBijectiveRel S) :
    IsBijectiveRel (_root_.Papers.arxiv_2105_05685.relComp S R) := by
  rw [isBijectiveRel_def] at hR hS ⊢
  simp only [relComp_apply]
  refine ⟨fun x ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨y, hry, hyu⟩ := hR.1 x
    obtain ⟨z, hsz, hzu⟩ := hS.1 y
    refine ⟨z, ⟨y, hry, hsz⟩, fun z' ⟨y', hry', hsz'⟩ ↦ ?_⟩
    have hy : y' = y := hyu y' hry'
    exact hzu z' (hy ▸ hsz')
  · obtain ⟨y, hsy, hyu⟩ := hS.2 z
    obtain ⟨x, hrx, hxu⟩ := hR.2 y
    refine ⟨x, ⟨y, hrx, hsy⟩, fun x' ⟨y', hrx', hsy'⟩ ↦ ?_⟩
    have hy : y' = y := hyu y' hsy'
    exact hxu x' (hy ▸ hrx')

/-- The equivalence `E ≃ F` canonically associated to a bijective binary relation `R`,
characterized by `hR.toEquiv x = y ↔ R x y`. -/
noncomputable def toEquiv (hR : IsBijectiveRel R) : E ≃ F where
  toFun x := Classical.choose (((isBijectiveRel_def R).mp hR).1 x).exists
  invFun y := Classical.choose (((isBijectiveRel_def R).mp hR).2 y).exists
  left_inv x :=
    hR.eq_of_rel_right (Classical.choose_spec (((isBijectiveRel_def R).mp hR).2 _).exists)
      (Classical.choose_spec (((isBijectiveRel_def R).mp hR).1 x).exists)
  right_inv y :=
    hR.eq_of_rel_left (Classical.choose_spec (((isBijectiveRel_def R).mp hR).1 _).exists)
      (Classical.choose_spec (((isBijectiveRel_def R).mp hR).2 y).exists)

/-- Every `x : E` stands in relation `R` to `hR.toEquiv x`. -/
theorem rel_toEquiv (hR : IsBijectiveRel R) (x : E) : R x (hR.toEquiv x) := by
  rw [toEquiv]
  exact Classical.choose_spec (((isBijectiveRel_def R).mp hR).1 x).exists

/-- Every `y : F` stands in relation `R` from `hR.toEquiv.symm y`. -/
theorem rel_toEquiv_symm (hR : IsBijectiveRel R) (y : F) : R (hR.toEquiv.symm y) y := by
  rw [toEquiv]
  exact Classical.choose_spec (((isBijectiveRel_def R).mp hR).2 y).exists

/-- Defining equivalence for the bijection associated to `hR`: `hR.toEquiv x = y ↔ R x y`. -/
@[simp]
theorem toEquiv_apply_eq_iff (hR : IsBijectiveRel R) (x : E) (y : F) :
    hR.toEquiv x = y ↔ R x y :=
  ⟨fun h ↦ h ▸ hR.rel_toEquiv x, fun h ↦ hR.eq_of_rel_left (hR.rel_toEquiv x) h⟩

/-- Inverse equivalence characterization: `hR.toEquiv.symm y = x ↔ R x y`. -/
@[simp]
theorem toEquiv_symm_apply_eq_iff (hR : IsBijectiveRel R) (y : F) (x : E) :
    hR.toEquiv.symm y = x ↔ R x y :=
  ⟨fun h ↦ h ▸ hR.rel_toEquiv_symm y, fun h ↦ hR.eq_of_rel_right (hR.rel_toEquiv_symm y) h⟩

end IsBijectiveRel

/-- A binary relation `R : E → F → Prop` is bijective if and only if it is the graph of an
equivalence `f : E ≃ F`. -/
theorem isBijectiveRel_iff_exists_equiv {E F : Type*} (R : E → F → Prop) :
    IsBijectiveRel R ↔ ∃ f : E ≃ F, ∀ x y, R x y ↔ f x = y := by
  refine ⟨fun hR ↦ ⟨hR.toEquiv, fun x y ↦ (hR.toEquiv_apply_eq_iff x y).symm⟩, ?_⟩
  rintro ⟨f, hf⟩
  rw [isBijectiveRel_def]
  refine ⟨fun x ↦ ⟨f x, (hf x (f x)).mpr rfl, fun y hy ↦ ((hf x y).mp hy).symm⟩,
    fun y ↦ ⟨f.symm y, (hf (f.symm y) y).mpr (f.apply_symm_apply y), fun x hx ↦ ?_⟩⟩
  exact f.injective (((hf x y).mp hx).trans (f.apply_symm_apply y).symm)

/-- For every node `u` of `T₁`, its alphabet label `T₁.alphabetLabel u` stands in relation
$R_\varphi$ to `T₂.alphabetLabel (φ u)`. -/
theorem inducedRel_alphabetLabel {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) (u : V₁) :
    inducedRel T₁ T₂ φ (T₁.alphabetLabel u) (T₂.alphabetLabel (φ u)) :=
  (inducedRel_def _ _ _ _ _).mpr
    ⟨u, (T₁.alphabetLabel_coe u).symm, (T₂.alphabetLabel_coe (φ u)).symm⟩

/-- The relation induced by the identity tree isomorphism on `T` is equality on
$\mathcal{A}(T)$. -/
@[simp]
theorem inducedRel_refl {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (T : LabeledTree V α) :
    inducedRel T T (TreeIsom.refl T.toRootedTree) = @Eq T.AlphabetType := by
  ext x y
  rw [inducedRel_def]
  simp only [TreeIsom.refl_apply]
  refine ⟨fun ⟨u, hx, hy⟩ ↦ Subtype.ext (hx.symm.trans hy), ?_⟩
  rintro rfl
  obtain ⟨u, hu⟩ := T.alphabetLabel_surjective x
  exact ⟨u, hu ▸ (T.alphabetLabel_coe u).symm, hu ▸ (T.alphabetLabel_coe u).symm⟩

/-! ### 2. Substitution Ciphers $f_\varphi$, Appendix A Lemmas, and `TreeCiphering` API -/

section SubstitutionCipher

variable {V₁ V₂ V₃ α₁ α₂ α₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
  {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {T₃ : LabeledTree V₃ α₃}
  {φ : TreeIsom T₁.toRootedTree T₂.toRootedTree}

/-- The substitution cipher $f_\varphi : \mathcal{A}(T_1) \simeq \mathcal{A}(T_2)$ induced by a
tree ciphering $\varphi$, defined by $f_\varphi(x) = y \iff x \mathrel{R_\varphi} y$. -/
noncomputable def substitutionCipher (hφ : IsTreeCiphering T₁ T₂ φ) :
    T₁.AlphabetType ≃ T₂.AlphabetType :=
  ((isTreeCiphering_def T₁ T₂ φ).mp hφ).toEquiv

/-- Defining property of the substitution cipher $f_\varphi$:
$f_\varphi(x) = y \iff x \mathrel{R_\varphi} y$. -/
theorem substitutionCipher_apply_iff (hφ : IsTreeCiphering T₁ T₂ φ)
    (x : T₁.AlphabetType) (y : T₂.AlphabetType) :
    substitutionCipher hφ x = y ↔ inducedRel T₁ T₂ φ x y := by
  rw [substitutionCipher]
  exact ((isTreeCiphering_def T₁ T₂ φ).mp hφ).toEquiv_apply_eq_iff x y

/-- For every node $u \in T_1$, the substitution cipher $f_\varphi$ maps the alphabet label of `u`
to the alphabet label of $\varphi(u)$. -/
@[simp, grind =]
theorem substitutionCipher_alphabetLabel (hφ : IsTreeCiphering T₁ T₂ φ) (u : V₁) :
    substitutionCipher hφ (T₁.alphabetLabel u) = T₂.alphabetLabel (φ u) :=
  (substitutionCipher_apply_iff hφ (T₁.alphabetLabel u) (T₂.alphabetLabel (φ u))).mpr
    (inducedRel_alphabetLabel T₁ T₂ φ u)

/-- Node-wise substitution cipher equation
$\forall u \in T_1, f_\varphi(\overline{u}) = \overline{\varphi(u)}$ at the underlying label
level. -/
theorem substitutionCipher_label (hφ : IsTreeCiphering T₁ T₂ φ) (u : V₁) :
    (substitutionCipher hφ (T₁.alphabetLabel u)).1 = T₂.label (φ u) :=
  (congrArg Subtype.val (substitutionCipher_alphabetLabel hφ u)).trans (T₂.alphabetLabel_coe (φ u))

/-- Node-pair label-equality characterization of a tree ciphering:
$\varphi \in \mathrm{Isom}(T_1, T_2)$ is a tree ciphering if and only if for all $u, v \in T_1$,
$\overline{u} = \overline{v} \iff \overline{\varphi(u)} = \overline{\varphi(v)}$. -/
theorem isTreeCiphering_iff_label_eq_iff :
    IsTreeCiphering T₁ T₂ φ ↔
      ∀ u v : V₁, T₁.label u = T₁.label v ↔ T₂.label (φ u) = T₂.label (φ v) := by
  constructor
  · intro hφ u v
    rw [← T₁.alphabetLabel_eq_iff, ← T₂.alphabetLabel_eq_iff,
      ← substitutionCipher_alphabetLabel hφ u, ← substitutionCipher_alphabetLabel hφ v]
    exact (substitutionCipher hφ).injective.eq_iff.symm
  · intro hiff
    rw [isTreeCiphering_def, isBijectiveRel_def]
    simp only [inducedRel_def]
    constructor
    · intro x
      obtain ⟨u, hu⟩ := T₁.alphabetLabel_surjective x
      have hux : T₁.label u = x.1 := hu ▸ (T₁.alphabetLabel_coe u).symm
      refine ⟨T₂.alphabetLabel (φ u), ⟨u, hux, (T₂.alphabetLabel_coe (φ u)).symm⟩, ?_⟩
      rintro y' ⟨v, hvx, hvy⟩
      apply Subtype.ext
      have huv : T₁.label v = T₁.label u := hvx.trans hux.symm
      rw [← hvy, (hiff v u).mp huv, T₂.alphabetLabel_coe]
    · intro y
      obtain ⟨w, hw⟩ := T₂.alphabetLabel_surjective y
      let u : V₁ := φ.symm w
      have hφu : T₂.label (φ u) = y.1 := by simpa [u] using hw ▸ (T₂.alphabetLabel_coe w).symm
      refine ⟨T₁.alphabetLabel u, ⟨u, (T₁.alphabetLabel_coe u).symm, hφu⟩, ?_⟩
      rintro x' ⟨v, hvx, hvy⟩
      apply Subtype.ext
      have huv : T₂.label (φ v) = T₂.label (φ u) := hvy.trans hφu.symm
      rw [← hvx, (hiff v u).mpr huv, T₁.alphabetLabel_coe]

/-- Equivalence characterization of a tree ciphering: $\varphi \in \mathrm{Isom}(T_1, T_2)$ is a
tree ciphering if and only if there exists a bijection
$f : \mathcal{A}(T_1) \simeq \mathcal{A}(T_2)$ such that $f(\overline{u}) = \overline{\varphi(u)}$
for all $u \in T_1$. -/
theorem isTreeCiphering_iff_exists_equiv :
    IsTreeCiphering T₁ T₂ φ ↔
      ∃ f : T₁.AlphabetType ≃ T₂.AlphabetType,
        ∀ u : V₁, f (T₁.alphabetLabel u) = T₂.alphabetLabel (φ u) := by
  refine ⟨fun hφ ↦ ⟨substitutionCipher hφ, substitutionCipher_alphabetLabel hφ⟩, ?_⟩
  rintro ⟨f, hf⟩
  rw [isTreeCiphering_iff_label_eq_iff]
  intro u v
  rw [← T₁.alphabetLabel_eq_iff, ← T₂.alphabetLabel_eq_iff, ← hf u, ← hf v]
  exact f.injective.eq_iff.symm

/-- For any composable tree isomorphisms $\varphi \in \mathrm{Isom}(T_1, T_2)$ and
$\psi \in \mathrm{Isom}(T_2, T_3)$, the relation $R_{\psi \circ \varphi}$ is contained in the
relational composition $R_\psi \circ R_\varphi$. -/
theorem inducedRel_comp_subset (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree)
    (ψ : TreeIsom T₂.toRootedTree T₃.toRootedTree)
    {x : T₁.AlphabetType} {z : T₃.AlphabetType}
    (h : inducedRel T₁ T₃ (φ.trans ψ) x z) :
    relComp (inducedRel T₂ T₃ ψ) (inducedRel T₁ T₂ φ) x z := by
  rw [inducedRel_def] at h
  rw [relComp_apply]
  obtain ⟨u, hx, hz⟩ := h
  rw [TreeIsom.trans_apply] at hz
  exact ⟨T₂.alphabetLabel (φ u),
    (inducedRel_def _ _ _ _ _).mpr ⟨u, hx, (T₂.alphabetLabel_coe (φ u)).symm⟩,
    (inducedRel_def _ _ _ _ _).mpr ⟨φ u, (T₂.alphabetLabel_coe (φ u)).symm, hz⟩⟩

/-- Composition identity $R_{\psi \circ \varphi} = R_\psi \circ R_\varphi$ when $\psi$ is a tree
ciphering ($T_2 \xrightarrow{\psi} T_3$). -/
theorem inducedRel_comp (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree)
    {ψ : TreeIsom T₂.toRootedTree T₃.toRootedTree} (hψ : IsTreeCiphering T₂ T₃ ψ) :
    inducedRel T₁ T₃ (φ.trans ψ) = relComp (inducedRel T₂ T₃ ψ) (inducedRel T₁ T₂ φ) := by
  ext x z
  refine ⟨inducedRel_comp_subset φ ψ, ?_⟩
  rw [relComp_apply]
  simp only [inducedRel_def, TreeIsom.trans_apply]
  rintro ⟨y, ⟨u, hux, huy⟩, ⟨v, hvy, hvz⟩⟩
  have hlabel : T₂.label (φ u) = T₂.label v := huy.trans hvy.symm
  have hψlabel : T₃.label (ψ (φ u)) = T₃.label (ψ v) :=
    (isTreeCiphering_iff_label_eq_iff.mp hψ (φ u) v).mp hlabel
  exact ⟨u, hux, hψlabel.trans hvz⟩

/-- Symmetric composition identity $R_{\psi \circ \varphi} = R_\psi \circ R_\varphi$ when $\varphi$
is a tree ciphering ($T_1 \xrightarrow{\varphi} T_2$). -/
theorem inducedRel_comp_of_left {φ : TreeIsom T₁.toRootedTree T₂.toRootedTree}
    (hφ : IsTreeCiphering T₁ T₂ φ) (ψ : TreeIsom T₂.toRootedTree T₃.toRootedTree) :
    inducedRel T₁ T₃ (φ.trans ψ) = relComp (inducedRel T₂ T₃ ψ) (inducedRel T₁ T₂ φ) := by
  ext x z
  refine ⟨inducedRel_comp_subset φ ψ, ?_⟩
  rw [relComp_apply]
  simp only [inducedRel_def, TreeIsom.trans_apply]
  rintro ⟨y, ⟨u, hux, huy⟩, ⟨v, hvy, hvz⟩⟩
  let u' : V₁ := φ.symm v
  have hφu' : φ u' = v := φ.apply_symm_apply v
  have hlabel₂ : T₂.label (φ u) = T₂.label (φ u') := by rw [hφu']; exact huy.trans hvy.symm
  have hlabel₁ : T₁.label u = T₁.label u' :=
    (isTreeCiphering_iff_label_eq_iff.mp hφ u u').mpr hlabel₂
  refine ⟨u', hlabel₁.symm.trans hux, ?_⟩
  simpa [hφu'] using hvz

/-- Converse identity $R_\varphi^{-1} = R_{\varphi^{-1}}$ for the relation induced by any tree
isomorphism $\varphi \in \mathrm{Isom}(T_1, T_2)$. -/
theorem inducedRel_symm (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) :
    relInv (inducedRel T₁ T₂ φ) = inducedRel T₂ T₁ φ.symm := by
  ext y x
  rw [relInv_apply, inducedRel_def, inducedRel_def]
  exact ⟨fun ⟨u, hx, hy⟩ ↦ ⟨φ u, hy, by simp [hx]⟩,
    fun ⟨v, hy, hx⟩ ↦ ⟨φ.symm v, hx, by simp [hy]⟩⟩

/-- The identity tree isomorphism on any labeled tree `T` is a tree ciphering
($T \xrightarrow{\mathrm{id}} T$). -/
theorem isTreeCiphering_refl (T : LabeledTree V₁ α₁) :
    IsTreeCiphering T T (TreeIsom.refl T.toRootedTree) := by
  rw [isTreeCiphering_def, inducedRel_refl]
  exact isBijectiveRel_id

/-- If $\varphi \in \mathrm{Isom}(T_1, T_2)$ is a tree ciphering ($T_1 \xrightarrow{\varphi} T_2$),
then its inverse $\varphi^{-1} \in \mathrm{Isom}(T_2, T_1)$ is also a tree ciphering
($T_2 \xrightarrow{\varphi^{-1}} T_1$). -/
theorem IsTreeCiphering.symm (hφ : IsTreeCiphering T₁ T₂ φ) :
    IsTreeCiphering T₂ T₁ φ.symm := by
  rw [isTreeCiphering_def, ← inducedRel_symm]
  exact IsBijectiveRel.relInv ((isTreeCiphering_def T₁ T₂ φ).mp hφ)

/-- If $\varphi \in \mathrm{Isom}(T_1, T_2)$ and $\psi \in \mathrm{Isom}(T_2, T_3)$ are tree
cipherings ($T_1 \xrightarrow{\varphi} T_2$ and $T_2 \xrightarrow{\psi} T_3$), then their
composition $\psi \circ \varphi \in \mathrm{Isom}(T_1, T_3)$ is a tree ciphering
($T_1 \xrightarrow{\psi \circ \varphi} T_3$). -/
theorem IsTreeCiphering.trans {ψ : TreeIsom T₂.toRootedTree T₃.toRootedTree}
    (hφ : IsTreeCiphering T₁ T₂ φ) (hψ : IsTreeCiphering T₂ T₃ ψ) :
    IsTreeCiphering T₁ T₃ (φ.trans ψ) := by
  rw [isTreeCiphering_def, inducedRel_comp φ hψ]
  exact IsBijectiveRel.relComp ((isTreeCiphering_def T₁ T₂ φ).mp hφ)
    ((isTreeCiphering_def T₂ T₃ ψ).mp hψ)

end SubstitutionCipher

namespace TreeCiphering

variable {V₁ V₂ V₃ α₁ α₂ α₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
  {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {T₃ : LabeledTree V₃ α₃}

/-- The substitution cipher $f_\varphi : \mathcal{A}(T_1) \simeq \mathcal{A}(T_2)$ associated to a
bundled tree ciphering `φ : TreeCiphering T₁ T₂`. -/
noncomputable def cipher (φ : TreeCiphering T₁ T₂) : T₁.AlphabetType ≃ T₂.AlphabetType :=
  substitutionCipher φ.isTreeCiphering

/-- The identity tree ciphering on `T`. -/
def refl (T : LabeledTree V₁ α₁) : TreeCiphering T T :=
  ⟨TreeIsom.refl T.toRootedTree, isTreeCiphering_refl T⟩

@[simp, grind =]
theorem refl_apply (T : LabeledTree V₁ α₁) (u : V₁) : TreeCiphering.refl T u = u := by
  rw [← (TreeCiphering.refl T).toTreeIsom_apply, refl, TreeIsom.refl_apply]

/-- The inverse tree ciphering $\varphi^{-1} \in \mathrm{Cipher}(T_2, T_1)$. -/
def symm (φ : TreeCiphering T₁ T₂) : TreeCiphering T₂ T₁ :=
  ⟨φ.toTreeIsom.symm, φ.isTreeCiphering.symm⟩

@[simp, grind =]
theorem symm_apply_apply (φ : TreeCiphering T₁ T₂) (u : V₁) : φ.symm (φ u) = u := by
  rw [← φ.symm.toTreeIsom_apply, ← φ.toTreeIsom_apply, symm, TreeIsom.symm_apply_apply]

@[simp, grind =]
theorem apply_symm_apply (φ : TreeCiphering T₁ T₂) (v : V₂) : φ (φ.symm v) = v := by
  rw [← φ.toTreeIsom_apply, ← φ.symm.toTreeIsom_apply, symm, TreeIsom.apply_symm_apply]

/-- Composition `(φ.trans ψ) u = ψ (φ u)` of tree cipherings. -/
def trans (φ : TreeCiphering T₁ T₂) (ψ : TreeCiphering T₂ T₃) : TreeCiphering T₁ T₃ :=
  ⟨φ.toTreeIsom.trans ψ.toTreeIsom, φ.isTreeCiphering.trans ψ.isTreeCiphering⟩

@[simp, grind =]
theorem trans_apply (φ : TreeCiphering T₁ T₂) (ψ : TreeCiphering T₂ T₃) (u : V₁) :
    (φ.trans ψ) u = ψ (φ u) := by
  rw [← (φ.trans ψ).toTreeIsom_apply, trans, TreeIsom.trans_apply, toTreeIsom_apply,
    toTreeIsom_apply]

instance : Finite (TreeCiphering T₁ T₂) := Finite.of_injective toTreeIsom toTreeIsom_injective
noncomputable instance : Fintype (TreeCiphering T₁ T₂) := Fintype.ofFinite _

@[simp, grind =]
theorem map_root (φ : TreeCiphering T₁ T₂) : φ T₁.root = T₂.root := by
  rw [← φ.toTreeIsom_apply]
  exact φ.toTreeIsom.map_root

/-- Depth preservation under a tree ciphering: $\mathcal{D}(\varphi(u)) = \mathcal{D}(u)$. -/
@[simp, grind =]
theorem map_nodeDepth (φ : TreeCiphering T₁ T₂) (u : V₁) :
    T₂.nodeDepth (φ u) = T₁.nodeDepth u := by
  rw [← φ.toTreeIsom_apply]
  exact φ.toTreeIsom.map_nodeDepth u

/-- AHU equivalence class preservation under a tree ciphering: $[\varphi(u)] = [u]$. -/
@[simp, grind =]
theorem map_ahuClass (φ : TreeCiphering T₁ T₂) (u : V₁) :
    T₂.ahuClass (φ u) = T₁.ahuClass u := by
  rw [← φ.toTreeIsom_apply]
  exact ahuClass_map_treeIsom φ.toTreeIsom u

/-- Alphabet-subtype label compatibility under a tree ciphering:
$f_\varphi(\overline{u}) = \overline{\varphi(u)}$. -/
@[simp, grind =]
theorem cipher_alphabetLabel (φ : TreeCiphering T₁ T₂) (u : V₁) :
    φ.cipher (T₁.alphabetLabel u) = T₂.alphabetLabel (φ u) := by
  rw [cipher, ← φ.toTreeIsom_apply]
  exact substitutionCipher_alphabetLabel φ.isTreeCiphering u

/-- Underlying label compatibility under a tree ciphering:
$(f_\varphi(\overline{u})).1 = \overline{\varphi(u)}$. -/
theorem cipher_label (φ : TreeCiphering T₁ T₂) (u : V₁) :
    (φ.cipher (T₁.alphabetLabel u)).1 = T₂.label (φ u) := by
  rw [cipher, ← φ.toTreeIsom_apply]
  exact substitutionCipher_label φ.isTreeCiphering u

/-- Parent preservation under a tree ciphering:
$\varphi(\mathcal{P}(u)) = \mathcal{P}(\varphi(u))$. -/
theorem map_parent (φ : TreeCiphering T₁ T₂) (u : V₁) :
    φ (T₁.parent u) = T₂.parent (φ u) := by
  rw [← φ.toTreeIsom_apply, ← φ.toTreeIsom_apply]
  exact φ.toTreeIsom.map_parent u

/-- Any tree ciphering preserves the children AHU-class multiset signature $\sigma$. -/
@[simp, grind =]
theorem map_childrenSig (φ : TreeCiphering T₁ T₂) (u : V₁) :
    T₂.childrenSig (φ u) = T₁.childrenSig u := by
  rw [← φ.toTreeIsom_apply]
  exact childrenSig_map_treeIsom φ.toTreeIsom u

/-- Any tree ciphering preserves the parent's children AHU-class multiset signature:
$\sigma(\mathcal{P}(\varphi(u))) = \sigma(\mathcal{P}(u))$. -/
theorem map_childrenSig_parent (φ : TreeCiphering T₁ T₂) (u : V₁) :
    T₂.childrenSig (T₂.parent (φ u)) = T₁.childrenSig (T₁.parent u) := by
  rw [← φ.map_parent u, φ.map_childrenSig]

/-- Bundled statement of the four common features shared by `u` and `φ u` under any tree
ciphering `φ : TreeCiphering T₁ T₂`:
(i) equal depth, (ii) equal AHU equivalence class, (iii) cipher-compatible labels, and
(iv) mapped parents with identical children signatures. -/
theorem commonNodeFeatures (φ : TreeCiphering T₁ T₂) (u : V₁) :
    T₂.nodeDepth (φ u) = T₁.nodeDepth u ∧
      T₂.ahuClass (φ u) = T₁.ahuClass u ∧
      (φ.cipher (T₁.alphabetLabel u)).1 = T₂.label (φ u) ∧
      φ (T₁.parent u) = T₂.parent (φ u) ∧
      T₂.childrenSig (T₂.parent (φ u)) = T₁.childrenSig (T₁.parent u) :=
  ⟨φ.map_nodeDepth u, φ.map_ahuClass u, φ.cipher_label u, φ.map_parent u,
    φ.map_childrenSig_parent u⟩

end TreeCiphering

/-- The number of tree cipherings $\#\mathrm{Cipher}(T_1, T_2)$ is bounded above by the total
number of tree isomorphisms $\#\mathrm{Isom}(T_1, T_2)$. -/
theorem card_treeCiphering_le_card_treeIsom {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) :
    Fintype.card (TreeCiphering T₁ T₂) ≤
      Fintype.card (TreeIsom T₁.toRootedTree T₂.toRootedTree) :=
  Fintype.card_le_of_injective TreeCiphering.toTreeIsom TreeCiphering.toTreeIsom_injective

/-- For topologically isomorphic labeled trees `T₁` and `T₂`, the number of tree cipherings
$\#\mathrm{Cipher}(T_1, T_2)$ is bounded by the factorial search-space cardinality
$N_\equiv(T_1)$. -/
theorem card_treeCiphering_le_nbIsom {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (h : TopoIso T₁.toRootedTree T₂.toRootedTree) :
    Fintype.card (TreeCiphering T₁ T₂) ≤ T₁.nbIsom := by
  rw [← fintypeCard_treeIsom_eq_nbIsom h]
  exact card_treeCiphering_le_card_treeIsom T₁ T₂

/-! ### 3. Cipher Isomorphism $\sim$ (Theorem 1) -/

theorem cipherIso_iff_exists_isTreeCiphering {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) :
    CipherIso T₁ T₂ ↔
      ∃ φ : TreeIsom T₁.toRootedTree T₂.toRootedTree, IsTreeCiphering T₁ T₂ φ := by
  rw [cipherIso_def]
  exact ⟨fun ⟨φ⟩ ↦ ⟨φ.toTreeIsom, φ.isTreeCiphering⟩, fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, hφ⟩⟩⟩

/-- Reflexivity of isomorphism by substitution ciphering ($T \sim T$). -/
theorem cipherIso_refl {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (T : LabeledTree V α) : CipherIso T T :=
  (cipherIso_def T T).mpr ⟨TreeCiphering.refl T⟩

/-- Symmetry of isomorphism by substitution ciphering ($T_1 \sim T_2 \implies T_2 \sim T_1$). -/
theorem cipherIso_symm {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    (h : CipherIso T₁ T₂) : CipherIso T₂ T₁ := by
  obtain ⟨φ⟩ := (cipherIso_def T₁ T₂).mp h
  exact (cipherIso_def T₂ T₁).mpr ⟨φ.symm⟩

/-- Transitivity of isomorphism by substitution ciphering
($T_1 \sim T_2 \wedge T_2 \sim T_3 \implies T_1 \sim T_3$). -/
theorem cipherIso_trans {V₁ V₂ V₃ α₁ α₂ α₃ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂} {T₃ : LabeledTree V₃ α₃}
    (h₁₂ : CipherIso T₁ T₂) (h₂₃ : CipherIso T₂ T₃) : CipherIso T₁ T₃ := by
  obtain ⟨φ⟩ := (cipherIso_def T₁ T₂).mp h₁₂
  obtain ⟨ψ⟩ := (cipherIso_def T₂ T₃).mp h₂₃
  exact (cipherIso_def T₁ T₃).mpr ⟨φ.trans ψ⟩

/-- Equivalence relation (`Setoid`) structure of isomorphism by substitution ciphering $\sim$ on
`LabeledTree V α`. -/
def cipherIsoSetoid (V α : Type*) [Fintype V] [DecidableEq V] [DecidableEq α] :
    Setoid (LabeledTree V α) :=
  ⟨CipherIso, ⟨cipherIso_refl, cipherIso_symm, cipherIso_trans⟩⟩

/-- Isomorphism by substitution ciphering implies topological tree isomorphism
($T_1 \sim T_2 \implies T_1 \equiv T_2$). -/
theorem CipherIso.topoIso {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    (h : CipherIso T₁ T₂) : TopoIso T₁.toRootedTree T₂.toRootedTree := by
  obtain ⟨φ⟩ := (cipherIso_def T₁ T₂).mp h
  exact (topoIso_def T₁.toRootedTree T₂.toRootedTree).mpr ⟨φ.toTreeIsom⟩

/-! ### 4. Subgroup-Restricted Substitution Ciphers $\sim_G$ (Remark 1) -/

/-- Every `G`-restricted tree ciphering is in particular an unrestricted tree ciphering. -/
theorem IsRestrictedTreeCiphering.isTreeCiphering {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} {T₁ : LabeledTree V₁ α} {T₂ : LabeledTree V₂ α}
    {φ : TreeIsom T₁.toRootedTree T₂.toRootedTree}
    (h : IsRestrictedTreeCiphering G T₁ T₂ φ) : IsTreeCiphering T₁ T₂ φ := by
  obtain ⟨g, _, hg⟩ := (isRestrictedTreeCiphering_def G T₁ T₂ φ).mp h
  rw [isTreeCiphering_iff_label_eq_iff]
  intro u v
  rw [← hg u, ← hg v]
  exact g.injective.eq_iff.symm

/-- The identity tree isomorphism is a `G`-restricted tree ciphering for any subgroup `G`. -/
theorem isRestrictedTreeCiphering_refl {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (T : LabeledTree V α) :
    IsRestrictedTreeCiphering G T T (TreeIsom.refl T.toRootedTree) :=
  (isRestrictedTreeCiphering_def _ _ _ _).mpr ⟨1, G.one_mem, fun _ ↦ by simp⟩

/-- Symmetry of `G`-restricted tree cipherings under `TreeIsom.symm`. -/
theorem IsRestrictedTreeCiphering.symm {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} {T₁ : LabeledTree V₁ α} {T₂ : LabeledTree V₂ α}
    {φ : TreeIsom T₁.toRootedTree T₂.toRootedTree}
    (h : IsRestrictedTreeCiphering G T₁ T₂ φ) :
    IsRestrictedTreeCiphering G T₂ T₁ φ.symm := by
  obtain ⟨g, hgG, hg⟩ := (isRestrictedTreeCiphering_def G T₁ T₂ φ).mp h
  rw [isRestrictedTreeCiphering_def]
  refine ⟨g⁻¹, G.inv_mem hgG, fun v ↦ ?_⟩
  have hv := hg (φ.symm v)
  rw [φ.apply_symm_apply] at hv
  rw [← hv]
  exact g.symm_apply_apply (T₁.label (φ.symm v))

/-- Transitivity of `G`-restricted tree cipherings under `TreeIsom.trans`. -/
theorem IsRestrictedTreeCiphering.trans {V₁ V₂ V₃ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)}
    {T₁ : LabeledTree V₁ α} {T₂ : LabeledTree V₂ α} {T₃ : LabeledTree V₃ α}
    {φ : TreeIsom T₁.toRootedTree T₂.toRootedTree}
    {ψ : TreeIsom T₂.toRootedTree T₃.toRootedTree}
    (hφ : IsRestrictedTreeCiphering G T₁ T₂ φ)
    (hψ : IsRestrictedTreeCiphering G T₂ T₃ ψ) :
    IsRestrictedTreeCiphering G T₁ T₃ (φ.trans ψ) := by
  obtain ⟨g₁, hg₁G, hg₁⟩ := (isRestrictedTreeCiphering_def G T₁ T₂ φ).mp hφ
  obtain ⟨g₂, hg₂G, hg₂⟩ := (isRestrictedTreeCiphering_def G T₂ T₃ ψ).mp hψ
  rw [isRestrictedTreeCiphering_def]
  refine ⟨g₂ * g₁, G.mul_mem hg₂G hg₁G, fun u ↦ ?_⟩
  rw [TreeIsom.trans_apply, Equiv.Perm.mul_apply, hg₁ u, hg₂ (φ u)]

/-- Remark 1 characterization: `IsRestrictedTreeCiphering G T₁ T₂ φ` holds if and only if the
induced binary relation $R_\varphi$ agrees with the graph of some permutation $g \in G$. -/
theorem isRestrictedTreeCiphering_iff_exists_mem_inducedRel {V₁ V₂ α : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (T₁ : LabeledTree V₁ α) (T₂ : LabeledTree V₂ α)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) :
    IsRestrictedTreeCiphering G T₁ T₂ φ ↔
      ∃ g ∈ G, ∀ (x : T₁.AlphabetType) (y : T₂.AlphabetType),
        inducedRel T₁ T₂ φ x y ↔ g x.1 = y.1 := by
  rw [isRestrictedTreeCiphering_def]
  constructor
  · rintro ⟨g, hgG, hg⟩
    refine ⟨g, hgG, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩⟩
    · obtain ⟨u, hux, huy⟩ := (inducedRel_def _ _ _ _ _).mp hxy
      rw [← hux, ← huy, hg u]
    · obtain ⟨u, hu⟩ := T₁.alphabetLabel_surjective x
      have hux : T₁.label u = x.1 := hu ▸ (T₁.alphabetLabel_coe u).symm
      have huy : T₂.label (φ u) = y.1 := by rw [← hg u, hux, hxy]
      exact (inducedRel_def _ _ _ _ _).mpr ⟨u, hux, huy⟩
  · rintro ⟨g, hgG, hg⟩
    refine ⟨g, hgG, fun u ↦ ?_⟩
    have hrel := (hg (T₁.alphabetLabel u) (T₂.alphabetLabel (φ u))).mp
      (inducedRel_alphabetLabel T₁ T₂ φ u)
    simpa [T₁.alphabetLabel_coe, T₂.alphabetLabel_coe] using hrel

/-- Remark 1 equivalence when both trees use the full label type `α` ($\mathcal{A}(T_1) =
\mathcal{A}(T_2) = \alpha$): `IsRestrictedTreeCiphering G T₁ T₂ φ` holds if and only if $\varphi$
is a tree ciphering whose substitution cipher $f_\varphi$ belongs to `G` under the canonical
identification $\mathcal{A}(T_i) \simeq \alpha$. -/
theorem isRestrictedTreeCiphering_iff_cipher_mem_of_alphabet_eq_univ {V₁ V₂ α : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [DecidableEq α] [Fintype α]
    (G : Subgroup (Equiv.Perm α)) (T₁ : LabeledTree V₁ α) (T₂ : LabeledTree V₂ α)
    (h₁ : T₁.alphabet = Finset.univ) (h₂ : T₂.alphabet = Finset.univ)
    (φ : TreeIsom T₁.toRootedTree T₂.toRootedTree) :
    IsRestrictedTreeCiphering G T₁ T₂ φ ↔
      ∃ hφ : IsTreeCiphering T₁ T₂ φ,
        ((Equiv.subtypeUnivEquiv (by simp [h₁])).symm.trans
          ((substitutionCipher hφ).trans (Equiv.subtypeUnivEquiv (by simp [h₂])))) ∈ G := by
  constructor
  · intro h
    have hφ : IsTreeCiphering T₁ T₂ φ := h.isTreeCiphering
    obtain ⟨g, hgG, hg⟩ := (isRestrictedTreeCiphering_def G T₁ T₂ φ).mp h
    refine ⟨hφ, ?_⟩
    have h_eq :
        ((Equiv.subtypeUnivEquiv (by simp [h₁])).symm.trans
          ((substitutionCipher hφ).trans (Equiv.subtypeUnivEquiv (by simp [h₂])))) = g := by
      ext a
      have ha : a ∈ T₁.alphabet := by simp [h₁]
      obtain ⟨u, rfl⟩ := (T₁.mem_alphabet_iff).mp ha
      have hsub : (Equiv.subtypeUnivEquiv (by simp [h₁])).symm (T₁.label u) =
          T₁.alphabetLabel u := by
        ext; simp
      simp [Equiv.trans_apply, hsub, hg u]
    rw [h_eq]
    exact hgG
  · rintro ⟨hφ, hmem⟩
    rw [isRestrictedTreeCiphering_def]
    refine ⟨_, hmem, fun u ↦ ?_⟩
    have hsub : (Equiv.subtypeUnivEquiv (by simp [h₁])).symm (T₁.label u) =
        T₁.alphabetLabel u := by
      ext; simp
    simp [Equiv.trans_apply, hsub]

/-- Reflexivity of $\sim_G$. -/
theorem restrictedCipherIso_refl {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (T : LabeledTree V α) :
    RestrictedCipherIso G T T :=
  (restrictedCipherIso_def _ _ _).mpr
    ⟨TreeIsom.refl T.toRootedTree, isRestrictedTreeCiphering_refl G T⟩

/-- Symmetry of $\sim_G$. -/
theorem restrictedCipherIso_symm {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} {T₁ : LabeledTree V₁ α} {T₂ : LabeledTree V₂ α}
    (h : RestrictedCipherIso G T₁ T₂) : RestrictedCipherIso G T₂ T₁ := by
  obtain ⟨φ, hφ⟩ := (restrictedCipherIso_def _ _ _).mp h
  exact (restrictedCipherIso_def _ _ _).mpr ⟨φ.symm, hφ.symm⟩

/-- Transitivity of $\sim_G$. -/
theorem restrictedCipherIso_trans {V₁ V₂ V₃ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)}
    {T₁ : LabeledTree V₁ α} {T₂ : LabeledTree V₂ α} {T₃ : LabeledTree V₃ α}
    (h₁₂ : RestrictedCipherIso G T₁ T₂) (h₂₃ : RestrictedCipherIso G T₂ T₃) :
    RestrictedCipherIso G T₁ T₃ := by
  obtain ⟨φ, hφ⟩ := (restrictedCipherIso_def _ _ _).mp h₁₂
  obtain ⟨ψ, hψ⟩ := (restrictedCipherIso_def _ _ _).mp h₂₃
  exact (restrictedCipherIso_def _ _ _).mpr ⟨φ.trans ψ, hφ.trans hψ⟩

/-- Equivalence relation (`Setoid`) structure of subgroup-restricted cipher isomorphism $\sim_G$ on
`LabeledTree V α`. -/
def restrictedCipherIsoSetoid (V α : Type*) [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) : Setoid (LabeledTree V α) :=
  ⟨RestrictedCipherIso G,
    ⟨restrictedCipherIso_refl G, restrictedCipherIso_symm, restrictedCipherIso_trans⟩⟩

/-- Subgroup-restricted cipher isomorphism implies unrestricted cipher isomorphism
($T_1 \sim_G T_2 \implies T_1 \sim T_2$). -/
theorem RestrictedCipherIso.cipherIso {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} {T₁ : LabeledTree V₁ α} {T₂ : LabeledTree V₂ α}
    (h : RestrictedCipherIso G T₁ T₂) : CipherIso T₁ T₂ := by
  obtain ⟨φ, hφ⟩ := (restrictedCipherIso_def _ _ _).mp h
  exact (cipherIso_def _ _).mpr ⟨⟨φ, hφ.isTreeCiphering⟩⟩

/-- When $G = \{\mathrm{id}\}$ is the trivial subgroup `⊥`, $T_1 \sim_G T_2$ holds if and only if
there exists a label-preserving tree isomorphism $\varphi \in \mathrm{Isom}(T_1, T_2)$ satisfying
$\overline{\varphi(u)} = \overline{u}$ for all $u \in T_1$. -/
theorem restrictedCipherIso_bot_iff {V₁ V₂ α : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    {T₁ : LabeledTree V₁ α} {T₂ : LabeledTree V₂ α} :
    RestrictedCipherIso (⊥ : Subgroup (Equiv.Perm α)) T₁ T₂ ↔
      ∃ φ : TreeIsom T₁.toRootedTree T₂.toRootedTree,
        ∀ u : V₁, T₂.label (φ u) = T₁.label u := by
  rw [restrictedCipherIso_def]
  simp only [isRestrictedTreeCiphering_def]
  refine exists_congr fun φ ↦ ⟨fun ⟨g, hg, hlabel⟩ ↦ ?_,
    fun hlabel ↦ ⟨1, Subgroup.mem_bot.mpr rfl, fun u ↦ (hlabel u).symm⟩⟩
  rw [Subgroup.mem_bot] at hg
  subst hg
  exact fun u ↦ (hlabel u).symm

/-! ### 5. Concrete Benchmarks from Figure 2 (`fig:tree_exple`) and Figure 5 (`fig:rel_induite`) -/

/-- Parent map for the 5-node benchmark tree on `Fin 5`:
root `0` (`u₁`) has children `1` (`u₂`) and `2` (`u₃`); `3` (`u₄`) is the child of `1`; and
`4` (`u₅`) is the child of `2`. -/
def fig2Parent : Fin 5 → Fin 5
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 2

theorem fig2Parent_def :
    fig2Parent = fun v ↦ if v = 3 then 1 else if v = 4 then 2 else 0 := by
  funext v; fin_cases v <;> rfl

@[simp]
theorem fig2Parent_apply (v : Fin 5) :
    fig2Parent v = if v = 3 then 1 else if v = 4 then 2 else 0 := by
  fin_cases v <;> rfl

private lemma fig2Parent_zero : fig2Parent 0 = 0 := rfl

private lemma fig2Parent_reaches_zero (v : Fin 5) : ∃ k, fig2Parent^[k] v = 0 := by
  fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- The 5-node unordered rooted benchmark tree from Figure 2, rooted at `0`. -/
def fig2Tree : RootedTree (Fin 5) :=
  RootedTree.ofParentMap 0 fig2Parent fig2Parent_zero fig2Parent_reaches_zero

@[simp]
theorem fig2Tree_root : fig2Tree.root = 0 := by
  rw [fig2Tree, RootedTree.ofParentMap_root]

@[simp]
theorem fig2Tree_parent (v : Fin 5) : fig2Tree.parent v = fig2Parent v := by
  rw [fig2Tree, RootedTree.ofParentMap_parent]

theorem fig2Tree_children (u : Fin 5) :
    fig2Tree.children u = Finset.univ.filter fun v : Fin 5 ↦ v ≠ 0 ∧ fig2Parent v = u := by
  rw [fig2Tree, RootedTree.ofParentMap_children]

/-- Labeling `(A, B, B, A, C)` of the first 5-node tree $T_1$. -/
def fig2Label1 : Fin 5 → Latin3
  | 0 => .A | 1 => .B | 2 => .B | 3 => .A | 4 => .C

@[simp]
theorem fig2Label1_apply (v : Fin 5) :
    fig2Label1 v = if v = 0 ∨ v = 3 then .A else if v = 4 then .C else .B := by
  fin_cases v <;> rfl

/-- Labeling `(α, β, β, α, γ)` of the second 5-node tree $T_2$. -/
def fig2Label2 : Fin 5 → Greek3
  | 0 => .α | 1 => .β | 2 => .β | 3 => .α | 4 => .γ

@[simp]
theorem fig2Label2_apply (v : Fin 5) :
    fig2Label2 v = if v = 0 ∨ v = 3 then .α else if v = 4 then .γ else .β := by
  fin_cases v <;> rfl

/-- The first 5-node labeled benchmark tree $T_1$. -/
abbrev fig2LabeledTree1 : LabeledTree (Fin 5) Latin3 := ⟨fig2Tree, fig2Label1⟩

/-- The second 5-node labeled benchmark tree $T_2$. -/
abbrev fig2LabeledTree2 : LabeledTree (Fin 5) Greek3 := ⟨fig2Tree, fig2Label2⟩

/-- The identity tree isomorphism between the 5-node benchmark trees $T_1$ and $T_2$. -/
def fig2GoodIsom : TreeIsom fig2Tree fig2Tree := TreeIsom.refl fig2Tree

@[simp]
theorem fig2GoodIsom_apply (u : Fin 5) : fig2GoodIsom u = u := by
  rw [fig2GoodIsom, TreeIsom.refl_apply]

/-- Branch-swapping permutation on `Fin 5` (`1 ↔ 2`, `3 ↔ 4`). -/
def fig2BadEquiv : Fin 5 ≃ Fin 5 where
  toFun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3
  invFun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

@[simp]
theorem fig2BadEquiv_apply (u : Fin 5) :
    fig2BadEquiv u =
      if u = 1 then 2 else if u = 2 then 1 else if u = 3 then 4
      else if u = 4 then 3 else u := by
  fin_cases u <;> rfl

/-- The branch-swapping permutation `fig2BadEquiv` is a tree isomorphism of `fig2Tree`. -/
theorem isTreeIsom_fig2BadEquiv : IsTreeIsom fig2Tree fig2Tree fig2BadEquiv := by
  rw [isTreeIsom_def, fig2Tree_root]
  refine ⟨fun u v h ↦ ?_, by simp⟩
  rw [fig2Tree_children] at h ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fig2Parent_apply,
    fig2BadEquiv_apply] at h ⊢
  revert u v h
  decide

/-- The branch-swapping tree isomorphism between the 5-node benchmark trees $T_1$ and $T_2$. -/
def fig2BadIsom : TreeIsom fig2Tree fig2Tree :=
  ⟨fig2BadEquiv, fun {u v} h ↦ ((isTreeIsom_def _ _ _).mp isTreeIsom_fig2BadEquiv).1 u v h,
    by rw [fig2Tree_root]; simp⟩

@[simp]
theorem fig2BadIsom_apply (u : Fin 5) : fig2BadIsom u = fig2BadEquiv u := by
  rw [← TreeIsom.toEquiv_apply, fig2BadIsom]

/-- The identity tree isomorphism `fig2GoodIsom` on the 5-node benchmark trees induces the
substitution cipher `A ↦ α, B ↦ β, C ↦ γ` and is therefore a tree ciphering. -/
theorem isTreeCiphering_fig2GoodIsom :
    IsTreeCiphering fig2LabeledTree1 fig2LabeledTree2 fig2GoodIsom := by
  rw [isTreeCiphering_iff_label_eq_iff]
  intro u v
  simp only [fig2GoodIsom_apply, fig2Label1_apply, fig2Label2_apply]
  fin_cases u <;> fin_cases v <;> decide

/-- Bundled tree ciphering between `fig2LabeledTree1` and `fig2LabeledTree2`. -/
def fig2GoodCiphering : TreeCiphering fig2LabeledTree1 fig2LabeledTree2 :=
  ⟨fig2GoodIsom, isTreeCiphering_fig2GoodIsom⟩

/-- Under the branch-swapping tree isomorphism `fig2BadIsom`, the label `A` relates to both `α`
(at the root `0`) and `γ` (at node `3`, mapped to `4`), so `fig2BadIsom` is not a tree
ciphering. -/
theorem not_isTreeCiphering_fig2BadIsom :
    ¬IsTreeCiphering fig2LabeledTree1 fig2LabeledTree2 fig2BadIsom := by
  intro h
  have hiff := isTreeCiphering_iff_label_eq_iff.mp h
  have h03 : fig2LabeledTree1.label 0 = fig2LabeledTree1.label 3 := by simp
  have hbad := (hiff 0 3).mp h03
  simp at hbad

/-- The two 5-node labeled benchmark trees $T_1$ and $T_2$ are isomorphic by substitution ciphering
($T_1 \sim T_2$). -/
theorem cipherIso_fig2 : CipherIso fig2LabeledTree1 fig2LabeledTree2 :=
  (cipherIso_def _ _).mpr ⟨fig2GoodCiphering⟩

/-- Labeling `(A, B, C, C, B, A, C, D)` of the first 8-node benchmark tree $T_1$. -/
def fig5Label1 : Fin 8 → Latin4
  | 0 => .A | 1 => .B | 2 => .C | 3 => .C | 4 => .B | 5 => .A | 6 => .C | 7 => .D

@[simp]
theorem fig5Label1_apply (v : Fin 8) :
    fig5Label1 v =
      if v = 0 ∨ v = 5 then .A else if v = 1 ∨ v = 4 then .B
      else if v = 7 then .D else .C := by
  fin_cases v <;> rfl

/-- Labeling `(α, γ, α, γ, α, γ, β, γ)` of the second 8-node benchmark tree $T_2$. -/
def fig5Label2 : Fin 8 → Greek3
  | 0 => .α | 1 => .γ | 2 => .α | 3 => .γ | 4 => .α | 5 => .γ | 6 => .β | 7 => .γ

@[simp]
theorem fig5Label2_apply (v : Fin 8) :
    fig5Label2 v =
      if v = 0 ∨ v = 2 ∨ v = 4 then .α else if v = 6 then .β else .γ := by
  fin_cases v <;> rfl

/-- The first 8-node labeled benchmark tree $T_1$. -/
abbrev fig5LabeledTree1 : LabeledTree (Fin 8) Latin4 := ⟨fig4Tree, fig5Label1⟩

/-- The second 8-node labeled benchmark tree $T_2$. -/
abbrev fig5LabeledTree2 : LabeledTree (Fin 8) Greek3 := ⟨fig4Tree, fig5Label2⟩

/-- The induced relation $R_\varphi$ for `fig3Isom` on `fig5LabeledTree1` and `fig5LabeledTree2`
relates `B` (at node `1`) to `α` (at node `2 = fig3Isom 1`). -/
theorem fig5_inducedRel_B_alpha :
    inducedRel fig5LabeledTree1 fig5LabeledTree2 fig3Isom
      (fig5LabeledTree1.alphabetLabel 1) (fig5LabeledTree2.alphabetLabel 2) := by
  rw [inducedRel_def]
  exact ⟨1, by simp, by simp⟩

/-- The induced relation $R_\varphi$ for `fig3Isom` on `fig5LabeledTree1` and `fig5LabeledTree2`
also relates `B` (at node `4`) to `β` (at node `6 = fig3Isom 4`). -/
theorem fig5_inducedRel_B_beta :
    inducedRel fig5LabeledTree1 fig5LabeledTree2 fig3Isom
      (fig5LabeledTree1.alphabetLabel 1) (fig5LabeledTree2.alphabetLabel 6) := by
  rw [inducedRel_def]
  exact ⟨4, by simp, by simp⟩

/-- The induced relation $R_\varphi$ for `fig3Isom` on `fig5LabeledTree1` and `fig5LabeledTree2`
relates `C` (at node `2`) to `γ` (at node `1 = fig3Isom 2`). -/
theorem fig5_inducedRel_C_gamma :
    inducedRel fig5LabeledTree1 fig5LabeledTree2 fig3Isom
      (fig5LabeledTree1.alphabetLabel 2) (fig5LabeledTree2.alphabetLabel 1) := by
  rw [inducedRel_def]
  exact ⟨2, by simp, by simp⟩

/-- The induced relation $R_\varphi$ for `fig3Isom` on `fig5LabeledTree1` and `fig5LabeledTree2`
also relates `D` (at node `7`) to `γ` (at node `7 = fig3Isom 7`). -/
theorem fig5_inducedRel_D_gamma :
    inducedRel fig5LabeledTree1 fig5LabeledTree2 fig3Isom
      (fig5LabeledTree1.alphabetLabel 7) (fig5LabeledTree2.alphabetLabel 1) := by
  rw [inducedRel_def]
  exact ⟨7, by simp, by simp⟩

/-- The tree isomorphism `fig3Isom` on the 8-node labeled benchmark trees `fig5LabeledTree1` and
`fig5LabeledTree2` is not a tree ciphering because the induced relation $R_\varphi$ is neither
functional ($B$ relates to both $\alpha$ and $\beta$) nor injective ($C$ and $D$ both relate to
$\gamma$). -/
theorem not_isTreeCiphering_fig5 :
    ¬IsTreeCiphering fig5LabeledTree1 fig5LabeledTree2 fig3Isom := by
  intro h
  have hiff := isTreeCiphering_iff_label_eq_iff.mp h
  have h14 : fig5LabeledTree1.label 1 = fig5LabeledTree1.label 4 := by simp
  have h26 := (hiff 1 4).mp h14
  simp at h26

end Papers.arxiv_2105_05685
