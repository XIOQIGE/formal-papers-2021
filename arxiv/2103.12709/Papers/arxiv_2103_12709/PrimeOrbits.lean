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

public import Papers.arxiv_2103_12709.CharacteristicMinmatrices
public import Papers.arxiv_2103_12709.ContextAutomorphisms

/-!
# Prime Substitutions, Prime Orbits, and Context-$(0, 1)$ and $(2, 1)$ CMM Examples

The group $\mathcal{S}_p(v, 0) \cong \mathrm{S}_{2^v}$ of prime (invertible) level-$0$ uniform
substitutions, the single-minterm invertibility criterion and induced context lattice automorphisms,
collapse and substitution immunity in $\mathbf{E}[v, d]$, prime orbits of DCF minterms and the
complete-orbit decomposition of every CMM, the $16$-element Boolean CMM lattice
$\mathbf{E}\llbracket 0, 1 \rrbracket$ over $\{\mathrm{W}, \mathrm{D}, \mathrm{C}, \mathrm{V}\}$,
strict context refinements by $\mathbf{Ver}$ in $\mathbf{E}[1, 1]$ and by normal $\mathbf{K}$ and
$\mathbf{D}$ in $\mathbf{E}[2, 1]$, and the $64$-minterm structure of
${}_2^1\llbracket \mathbf{K} \rrbracket$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.PrimeSubst`,
  `Papers.arxiv_2103_12709.PrimeSubst.mulEquivPerm`,
  `Papers.arxiv_2103_12709.PrimeSubst.mulEquivPermFin`,
  `Papers.arxiv_2103_12709.card_primeSubst`,
  `Papers.arxiv_2103_12709.DCFMinterm.primeSubstEquiv`,
  `Papers.arxiv_2103_12709.ModalContextE.primeSubstOrderIso`,
  `Papers.arxiv_2103_12709.LevelZeroSubst.isUnit_iff_forall_existsUnique_ofMinterm`,
  `Papers.arxiv_2103_12709.LevelZeroSubst.isUnit_iff_forall_existsUnique_ofMinterm_zero`: the
  group $\mathcal{S}_p(v, 0) \cong \mathrm{S}_{2^v}$ of cardinality $(2^v)!$, single-minterm
  invertibility, and induced minterm permutations and context lattice automorphisms.
- `Papers.arxiv_2103_12709.ModalContextE.Collapses`,
  `Papers.arxiv_2103_12709.ModalContextE.CollapsesUnder`,
  `Papers.arxiv_2103_12709.ModalContextE.IsImmuneTo`,
  `Papers.arxiv_2103_12709.ModalContextE.collapses_iff_not_isCMM`,
  `Papers.arxiv_2103_12709.DCFMinterm.primeOrbit`, `Papers.arxiv_2103_12709.PrimeOrbit`,
  `Papers.arxiv_2103_12709.ModalContextE.IsCMM.primeOrbit_subset_or_disjoint`,
  `Papers.arxiv_2103_12709.ModalContextE.IsCMM.toFinset_eq_biUnion_primeOrbits`: collapse,
  substitution immunity, prime orbits, and complete-orbit decomposition of CMMs.
- `Papers.arxiv_2103_12709.E01Atom.unitNbhd`,
  `Papers.arxiv_2103_12709.E01Atom.cmm_ofNbhdFrame_unitNbhd`,
  `Papers.arxiv_2103_12709.ModalContextE.isCMM_zero_one`,
  `Papers.arxiv_2103_12709.ContextCMM.orderIsoModalContext01`,
  `Papers.arxiv_2103_12709.ContextCMM.isAtom_zero_one_iff`,
  `Papers.arxiv_2103_12709.card_contextCMM_zero_one`,
  `Papers.arxiv_2103_12709.verum`,
  `Papers.arxiv_2103_12709.cmm_verum_lt_cmm_logicOf_V`: the $16$-element CMM lattice
  $\mathbf{E}\llbracket 0, 1 \rrbracket$ and strict refinement $\llbracket \mathbf{Ver} \rrbracket
  \subsetneq \llbracket \mathbf{V} \rrbracket$ in $\mathbf{E}[1, 1]$.
- `Papers.arxiv_2103_12709.normalD`,
  `Papers.arxiv_2103_12709.cmm_logicOf_normalK_two_one`,
  `Papers.arxiv_2103_12709.cmm_logicOf_normalD_two_one`,
  `Papers.arxiv_2103_12709.fig1ContextK`,
  `Papers.arxiv_2103_12709.cmm_zero_one_normalK`,
  `Papers.arxiv_2103_12709.cmm_zero_one_normalD`,
  `Papers.arxiv_2103_12709.cmm_normalK_lt_cmm_fig1ContextK`,
  `Papers.arxiv_2103_12709.cmm_normalD_lt_cmm_logicOf_D`,
  `Papers.arxiv_2103_12709.mem_toFinset_cmm_normalK_two_one_iff`,
  `Papers.arxiv_2103_12709.equivToFinsetCMMNormalKTwoOne`,
  `Papers.arxiv_2103_12709.card_toFinset_cmm_normalK_two_one`: normal $\mathbf{K}$ and
  $\mathbf{D}$ as $\mathbf{E}[2, 1]$ systems, strict refinement below Figure 1's $\mathbf{E}[0, 1]$
  systems $\mathbf{K}$ and $\mathbf{D}$, and the $64$-minterm structure of
  ${}_2^1\llbracket \mathbf{K} \rrbracket$.

## Source correspondence

Formalizes Section 3 (*Prime substitutions and prime orbits*, Theorems 3, 4, 5, Corollary 6,
Figure ``, $\mathbf{Ver}$ in $\mathbf{E}[1, 1]$, and normal $\mathbf{K}$ and
$\mathbf{D}$ in $\mathbf{E}[2, 1]$ with $|{}_2^1\llbracket \mathbf{K} \rrbracket| = 64$, lines
757–986) of Adrian Soncodi, *Automorphisms of the Lattice of Classical Modal Logics*, *Studia
Logica* 104 (2015), `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`).
Lines 988–1056 sketch a normal-DNF $\mathbf{K}[1, 2]$ preview deferred to `\cite{Soncodi}`, whereas
strict CMM-meet collapse in $\mathbf{E}\llbracket v, d \rrbracket$ for Theorem 2(b) is proved
unconditionally in `Papers.arxiv_2103_12709.ContextCMM.exists_val_inf_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12709

open ModalLogic

/-! ### Prime Substitutions $\mathcal{S}_p(v, 0)$, Symmetric Group Isomorphism, and Automorphisms -/

section PrimeSubstitutions

/-- Level-$1$ uniform replacements fix `σ.toSubst k` syntactically for every $k \in \mathbb{N}$. -/
@[simp, grind =] theorem LevelZeroSubst.applyFormula_toSubst {v : ℕ} (σ : LevelZeroSubst v)
    (k : ℕ) (ρ : UniformReplacement) : ρ.applyFormula (σ.toSubst k) = σ.toSubst k :=
  ρ.applyFormula_eq_self_of_modalDepth_eq_zero (σ.modalDepth_toSubst_eq_zero k)

/-- The group $\mathcal{S}_p(v, 0) = (\mathcal{S}(v, 0))^\times$ of invertible (*prime*) level-$0$
uniform substitutions in $v$ propositional variables. -/
abbrev PrimeSubst (v : ℕ) : Type := (LevelZeroSubst v)ˣ

namespace PrimeSubst

/-- Group isomorphism $\mathcal{S}_p(v, 0) \simeq^* \mathrm{Perm}(\mathrm{DCFMinterm}(v, 0))$. -/
noncomputable def mulEquivPerm (v : ℕ) : PrimeSubst v ≃* Equiv.Perm (DCFMinterm v 0) where
  toFun ς :=
    { toFun := ς.val.toEnd
      invFun := ς⁻¹.val.toEnd
      left_inv := fun ε ↦ by
        have h := congrFun (LevelZeroSubst.toEnd_mul ς⁻¹.val ς.val) ε
        rw [Units.inv_mul, LevelZeroSubst.toEnd_one, id_eq] at h; exact h.symm
      right_inv := fun ε ↦ by
        have h := congrFun (LevelZeroSubst.toEnd_mul ς.val ς⁻¹.val) ε
        rw [Units.mul_inv, LevelZeroSubst.toEnd_one, id_eq] at h; exact h.symm }
  invFun e :=
    let fe : Function.End (DCFMinterm v 0) := ⇑e
    let feInv : Function.End (DCFMinterm v 0) := ⇑e.symm
    { val := (LevelZeroSubst.toEndMulEquiv v).symm fe
      inv := (LevelZeroSubst.toEndMulEquiv v).symm feInv
      val_inv := (LevelZeroSubst.toEndMulEquiv v).injective <| by
        rw [map_mul, map_one, (LevelZeroSubst.toEndMulEquiv v).apply_symm_apply,
          (LevelZeroSubst.toEndMulEquiv v).apply_symm_apply]; exact e.self_comp_symm
      inv_val := (LevelZeroSubst.toEndMulEquiv v).injective <| by
        rw [map_mul, map_one, (LevelZeroSubst.toEndMulEquiv v).apply_symm_apply,
          (LevelZeroSubst.toEndMulEquiv v).apply_symm_apply]; exact e.symm_comp_self }
  left_inv ς := Units.ext <| by
    change (LevelZeroSubst.toEndMulEquiv v).symm ς.val.toEnd = ς.val
    rw [show (ς.val.toEnd : Function.End (DCFMinterm v 0)) = LevelZeroSubst.toEndMulEquiv v ς.val
      from (funext (LevelZeroSubst.toEndMulEquiv_apply ς.val)).symm, MulEquiv.symm_apply_apply]
  right_inv e := Equiv.ext fun ε ↦ (LevelZeroSubst.toEndMulEquiv_apply _ ε).symm.trans
    (congrFun ((LevelZeroSubst.toEndMulEquiv v).apply_symm_apply (⇑e : Function.End _)) ε)
  map_mul' ς₁ ς₂ := Equiv.ext fun ε ↦ congrFun (LevelZeroSubst.toEnd_mul ς₁.val ς₂.val) ε

@[simp, grind =] theorem mulEquivPerm_apply {v : ℕ} (ς : PrimeSubst v)
    (ε : DCFMinterm v 0) : mulEquivPerm v ς ε = ς.val.toEnd ε := by rfl
@[simp, grind =] theorem mulEquivPerm_symm_val {v : ℕ}
    (e : Equiv.Perm (DCFMinterm v 0)) : ((mulEquivPerm v).symm e).val =
      (LevelZeroSubst.toEndMulEquiv v).symm (⇑e : Function.End (DCFMinterm v 0)) := by rfl

/-- Group isomorphism $\mathcal{S}_p(v, 0) \simeq^* \mathrm{Perm}(\mathrm{Fin}\ (2^v))$. -/
noncomputable def mulEquivPermFin (v : ℕ) : PrimeSubst v ≃* Equiv.Perm (Fin (2 ^ v)) :=
  (mulEquivPerm v).trans
    (Equiv.permCongrHom (Fintype.equivFinOfCardEq (card_dcfMinterm_zero v)))

@[simp, grind =] theorem mulEquivPermFin_apply {v : ℕ} (ς : PrimeSubst v) (i : Fin (2 ^ v)) :
    mulEquivPermFin v ς i = Fintype.equivFinOfCardEq (card_dcfMinterm_zero v)
      (mulEquivPerm v ς ((Fintype.equivFinOfCardEq (card_dcfMinterm_zero v)).symm i)) := by rfl

/-- Finite enumeration instance on `PrimeSubst v`. -/
noncomputable instance instFintype (v : ℕ) : Fintype (PrimeSubst v) :=
  Fintype.ofEquiv (Equiv.Perm (DCFMinterm v 0)) (mulEquivPerm v).symm.toEquiv

end PrimeSubst

/-- There are $(2^v)!$ prime uniform substitutions in `PrimeSubst v`. -/
theorem card_primeSubst (v : ℕ) : Fintype.card (PrimeSubst v) = (2 ^ v).factorial := by
  rw [Fintype.card_congr (PrimeSubst.mulEquivPermFin v).toEquiv, Fintype.card_perm,
    Fintype.card_fin]

namespace DCFMinterm

/-- Bijection $f_\varsigma : \mathrm{DCFMinterm}(v, d) \simeq \mathrm{DCFMinterm}(v, d)$ sending
$\mu$ to the unique DCF minterm representing `(ModalContextE.ofMinterm μ).applySubst ς.val`. -/
noncomputable def primeSubstEquiv (v d : ℕ) (ς : PrimeSubst v) : Equiv.Perm (DCFMinterm v d) where
  toFun μ := μ.preimageSubst ς⁻¹.val
  invFun μ := μ.preimageSubst ς.val
  left_inv μ := by dsimp only; rw [← preimageSubst_mul, Units.mul_inv, preimageSubst_one]
  right_inv μ := by dsimp only; rw [← preimageSubst_mul, Units.inv_mul, preimageSubst_one]

lemma primeSubstEquiv_def (v d : ℕ) (ς : PrimeSubst v) (μ : DCFMinterm v d) :
    primeSubstEquiv v d ς μ = μ.preimageSubst ς⁻¹.val := by rfl
@[simp, grind =] theorem primeSubstEquiv_symm_apply {v d : ℕ} (ς : PrimeSubst v)
    (μ : DCFMinterm v d) : (primeSubstEquiv v d ς).symm μ = μ.preimageSubst ς.val := by rfl
@[simp, grind =] theorem primeSubstEquiv_inv {v d : ℕ} (ς : PrimeSubst v) :
    (primeSubstEquiv v d ς)⁻¹ = primeSubstEquiv v d ς⁻¹ := by ext μ; rfl
@[simp, grind =] theorem primeSubstEquiv_one (v d : ℕ) (μ : DCFMinterm v d) :
    primeSubstEquiv v d 1 μ = μ := by
  rw [primeSubstEquiv_def, inv_one, Units.val_one, preimageSubst_one]
/-- Right-action composition law for `DCFMinterm.primeSubstEquiv`. -/
@[simp, grind =] theorem primeSubstEquiv_mul {v d : ℕ} (ς₁ ς₂ : PrimeSubst v)
    (μ : DCFMinterm v d) : primeSubstEquiv v d (ς₁ * ς₂) μ =
      primeSubstEquiv v d ς₂ (primeSubstEquiv v d ς₁ μ) := by
  rw [primeSubstEquiv_def, primeSubstEquiv_def, primeSubstEquiv_def, mul_inv_rev, Units.val_mul,
    preimageSubst_mul]

end DCFMinterm

namespace ModalContextE

/-- Every prime substitution $\varsigma \in \mathcal{S}_p(v, 0)$ sends `ofMinterm μ` to
`ofMinterm (DCFMinterm.primeSubstEquiv v d ς μ)`. -/
@[simp, grind =] theorem ofMinterm_applySubst_primeSubst {v d : ℕ} (μ : DCFMinterm v d)
    (ς : PrimeSubst v) :
    (ofMinterm μ).applySubst ς.val = ofMinterm (DCFMinterm.primeSubstEquiv v d ς μ) := by
  ext ν
  rw [mem_toFinset_applySubst, toFinset_ofMinterm, toFinset_ofMinterm, Finset.mem_singleton,
    Finset.mem_singleton, ← DCFMinterm.primeSubstEquiv_symm_apply, Equiv.symm_apply_eq, eq_comm]

/-- Under a prime substitution $\varsigma$, `(x.applySubst ς.val).toFinset` equals the image of
`x.toFinset` under `DCFMinterm.primeSubstEquiv v d ς`. -/
@[simp, grind =] theorem toFinset_applySubst_primeSubst {v d : ℕ} (x : ModalContextE v d)
    (ς : PrimeSubst v) :
    (x.applySubst ς.val).toFinset = x.toFinset.image (DCFMinterm.primeSubstEquiv v d ς) := by
  ext ν
  rw [mem_toFinset_applySubst, ← DCFMinterm.primeSubstEquiv_symm_apply, Finset.mem_image]
  exact ⟨fun h ↦ ⟨_, h, Equiv.apply_symm_apply _ ν⟩,
    fun ⟨μ, hμ, hEq⟩ ↦ hEq ▸ (Equiv.symm_apply_apply _ μ).symm ▸ hμ⟩

/-- Lattice automorphism $f_\varsigma : \mathbf{E}[v, d] \simeq_o \mathbf{E}[v, d]$ induced by
$\varsigma \in \mathcal{S}_p(v, 0)$ via $x \mapsto x \circ \varsigma$. -/
noncomputable def primeSubstOrderIso (v d : ℕ) (ς : PrimeSubst v) :
    ModalContextE v d ≃o ModalContextE v d where
  toFun x := x.applySubst ς.val
  invFun x := x.applySubst ς⁻¹.val
  left_inv x := by dsimp only; rw [applySubst_mul, Units.mul_inv, applySubst_one]
  right_inv x := by dsimp only; rw [applySubst_mul, Units.inv_mul, applySubst_one]
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ applySubst_mono ς.val h⟩
    change x.applySubst ς.val ≤ y.applySubst ς.val at h
    have h' := applySubst_mono ς⁻¹.val h; dsimp only at h'
    rwa [applySubst_mul, applySubst_mul, Units.mul_inv, applySubst_one, applySubst_one] at h'

@[simp, grind =] theorem primeSubstOrderIso_apply {v d : ℕ} (ς : PrimeSubst v)
    (x : ModalContextE v d) : primeSubstOrderIso v d ς x = x.applySubst ς.val := by rfl
@[simp, grind =] theorem primeSubstOrderIso_symm {v d : ℕ} (ς : PrimeSubst v) :
    (primeSubstOrderIso v d ς).symm = primeSubstOrderIso v d ς⁻¹ := by ext; rfl

end ModalContextE

namespace LevelZeroSubst

/-- Single-minterm characterization: at any modal degree $d$, `σ : LevelZeroSubst v` is invertible
(`IsUnit σ`) iff it sends every level-$d$ DCF minterm to a single level-$d$ DCF minterm. -/
theorem isUnit_iff_forall_existsUnique_ofMinterm {v : ℕ} (d : ℕ) {σ : LevelZeroSubst v} :
    IsUnit σ ↔ ∀ μ : DCFMinterm v d, ∃! ν : DCFMinterm v d,
      (ModalContextE.ofMinterm μ).applySubst σ = ModalContextE.ofMinterm ν := by
  refine ⟨fun hσ μ ↦ ?_, fun h ↦ ?_⟩
  · let ς : PrimeSubst v := hσ.unit
    have hval : ς.val = σ := hσ.unit_spec
    refine ⟨DCFMinterm.primeSubstEquiv v d ς μ, ?_, fun ν hν ↦ ?_⟩
    · rw [← hval, ModalContextE.ofMinterm_applySubst_primeSubst]
    · rw [← hval, ModalContextE.ofMinterm_applySubst_primeSubst] at hν
      exact Finset.singleton_injective (by simpa using congr_arg ModalContextE.toFinset hν.symm)
  · have hsurj : Function.Surjective σ.toEnd := fun ε ↦ by
      let μ : DCFMinterm v d := ε.specialDescendant (Nat.zero_le d)
      obtain ⟨ν, hν, -⟩ := h μ
      have hmem : ν ∈ ((ModalContextE.ofMinterm μ).applySubst σ).toFinset := by
        rw [hν, ModalContextE.toFinset_ofMinterm]; exact Finset.mem_singleton_self ν
      rw [ModalContextE.mem_toFinset_applySubst, ModalContextE.toFinset_ofMinterm,
        Finset.mem_singleton] at hmem
      refine ⟨DCFMinterm.ofZero ν.vars, DCFMinterm.ext_zero fun i ↦ ?_⟩
      have hvars := congr_fun (congr_arg DCFMinterm.vars hmem) i
      rwa [DCFMinterm.vars_preimageSubst, DCFMinterm.vars_specialDescendant] at hvars
    let e : Equiv.Perm (DCFMinterm v 0) :=
      Equiv.ofBijective σ.toEnd (Finite.surjective_iff_bijective.mp hsurj)
    let fe : Function.End (DCFMinterm v 0) := ⇑e
    let ς : PrimeSubst v := (PrimeSubst.mulEquivPerm v).symm e
    have hval : ς.val = σ := by
      rw [PrimeSubst.mulEquivPerm_symm_val]
      exact (LevelZeroSubst.toEndMulEquiv v).injective
        (((LevelZeroSubst.toEndMulEquiv v).apply_symm_apply fe).trans
          (funext fun ε ↦ (LevelZeroSubst.toEndMulEquiv_apply σ ε).symm))
    exact hval ▸ ς.isUnit

/-- Level-$0$ specialization of the single-minterm characterization of prime substitutions. -/
theorem isUnit_iff_forall_existsUnique_ofMinterm_zero {v : ℕ} {σ : LevelZeroSubst v} :
    IsUnit σ ↔ ∀ μ : DCFMinterm v 0, ∃! ν : DCFMinterm v 0,
      (ModalContextE.ofMinterm μ).applySubst σ = ModalContextE.ofMinterm ν :=
  isUnit_iff_forall_existsUnique_ofMinterm 0

end LevelZeroSubst
end PrimeSubstitutions

/-! ### Collapse, Substitution Immunity, Prime Orbits, and Complete-Orbit Decomposition -/

section CollapseAndPrimeOrbits

namespace ModalContextE

/-- A modal context element $\xi \in \mathbf{E}[v, d]$ *collapses* if `ξ.logicOf v d` proves the
canonical representative of some $x \in \mathbf{E}[v, d]$ with `ξ ⊓ x < ξ`. -/
def Collapses (v d : ℕ) (ξ : ModalContextE v d) : Prop :=
  ∃ x : ModalContextE v d, x.rep ∈ ξ.logicOf v d ∧ ξ ⊓ x < ξ
lemma collapses_def (v d : ℕ) (ξ : ModalContextE v d) :
    ξ.Collapses v d = ∃ x : ModalContextE v d, x.rep ∈ ξ.logicOf v d ∧ ξ ⊓ x < ξ := by rfl

/-- Element $\xi \in \mathbf{E}[v, d]$ *collapses under* `σ` if `ξ ⊓ ξ.applySubst σ < ξ`. -/
def CollapsesUnder (v d : ℕ) (ξ : ModalContextE v d) (σ : LevelZeroSubst v) : Prop :=
  ξ ⊓ ξ.applySubst σ < ξ
lemma collapsesUnder_def (v d : ℕ) (ξ : ModalContextE v d) (σ : LevelZeroSubst v) :
    ξ.CollapsesUnder v d σ = (ξ ⊓ ξ.applySubst σ < ξ) := by rfl

/-- Element $\xi \in \mathbf{E}[v, d]$ is *immune* to `σ` if `ξ ≤ ξ.applySubst σ`. -/
def IsImmuneTo (v d : ℕ) (ξ : ModalContextE v d) (σ : LevelZeroSubst v) : Prop :=
  ξ ≤ ξ.applySubst σ
lemma isImmuneTo_def (v d : ℕ) (ξ : ModalContextE v d) (σ : LevelZeroSubst v) :
    ξ.IsImmuneTo v d σ = (ξ ≤ ξ.applySubst σ) := by rfl
@[grind =] theorem isImmuneTo_iff_inf_eq {v d : ℕ} {ξ : ModalContextE v d}
    {σ : LevelZeroSubst v} : ξ.IsImmuneTo v d σ ↔ ξ ⊓ ξ.applySubst σ = ξ := by
  rw [isImmuneTo_def, inf_eq_left]
@[simp, grind =] theorem collapsesUnder_iff_not_isImmuneTo {v d : ℕ} {ξ : ModalContextE v d}
    {σ : LevelZeroSubst v} : ξ.CollapsesUnder v d σ ↔ ¬ ξ.IsImmuneTo v d σ := by
  rw [collapsesUnder_def, isImmuneTo_def]
  exact ⟨fun h hle ↦ h.ne (inf_eq_left.mpr hle),
    fun h ↦ lt_of_le_of_ne inf_le_left (mt inf_eq_left.mp h)⟩

/-- An element $\xi \in \mathbf{E}[v, d]$ collapses if and only if it is not a CMM. -/
theorem collapses_iff_not_isCMM {v d : ℕ} {ξ : ModalContextE v d} :
    ξ.Collapses v d ↔ ¬ ξ.IsCMM v d := by
  rw [collapses_def, isCMM_iff_cmm_logicOf_eq]
  refine ⟨fun ⟨x, hx, hlt⟩ hEq ↦ ?_, fun hne ↦ ?_⟩
  · exact ((le_inf (cmm_logicOf_le ξ) (rep_mem_iff_cmm_le.mp hx)).trans_lt hlt).ne hEq
  · have hlt : cmm v d (ξ.logicOf v d) < ξ := lt_of_le_of_ne (cmm_logicOf_le ξ) hne
    exact ⟨cmm v d (ξ.logicOf v d), cmm_rep_mem _, by rwa [inf_eq_right.mpr hlt.le]⟩

/-- For every `σ : LevelZeroSubst v`, `(ξ.applySubst σ).rep` belongs to `ξ.logicOf v d`. -/
theorem applySubst_rep_mem_logicOf {v d : ℕ} (ξ : ModalContextE v d) (σ : LevelZeroSubst v) :
    (ξ.applySubst σ).rep ∈ ξ.logicOf v d := by
  have hbind : ξ.rep.bindVar σ.toSubst ∈ ξ.logicOf v d := (ξ.logicOf v d).subst σ.toSubst
    (by rw [logicOf_def]; exact ClassicalModalLogic.subset_extend {ξ.rep} (Set.mem_singleton _))
  rwa [mem_logic_iff_rep_mem (ξ.logicOf v d) (ξ.rep_inContext.bindVar_toSubst σ),
    ← applySubst_def] at hbind

/-- Collapse under any level-$0$ substitution implies collapse. -/
theorem CollapsesUnder.collapses {v d : ℕ} {ξ : ModalContextE v d} {σ : LevelZeroSubst v}
    (h : ξ.CollapsesUnder v d σ) : ξ.Collapses v d := by
  rw [collapses_def]; exact ⟨ξ.applySubst σ, ξ.applySubst_rep_mem_logicOf σ, h⟩

/-- Every CMM in `ModalContextE v d` is immune to every level-$0$ uniform substitution. -/
theorem IsCMM.isImmuneTo {v d : ℕ} {ξ : ModalContextE v d} (hξ : ξ.IsCMM v d)
    (σ : LevelZeroSubst v) : ξ.IsImmuneTo v d σ := by
  by_contra hnot
  exact collapses_iff_not_isCMM.mp ((collapsesUnder_iff_not_isImmuneTo.mpr hnot).collapses) hξ

end ModalContextE

namespace DCFMinterm

/-- Prime orbit of a DCF minterm $\mu \in \mathrm{DCFMinterm}(v, d)$ under `PrimeSubst v`. -/
noncomputable def primeOrbit (v d : ℕ) (μ : DCFMinterm v d) : Finset (DCFMinterm v d) :=
  Finset.univ.image (fun ς : PrimeSubst v ↦ primeSubstEquiv v d ς μ)
lemma primeOrbit_def (v d : ℕ) (μ : DCFMinterm v d) :
    μ.primeOrbit v d = Finset.univ.image (fun ς : PrimeSubst v ↦ primeSubstEquiv v d ς μ) := by rfl
@[simp, grind =] theorem mem_primeOrbit_iff {v d : ℕ} {μ ν : DCFMinterm v d} :
    ν ∈ μ.primeOrbit v d ↔ ∃ ς : PrimeSubst v, primeSubstEquiv v d ς μ = ν := by
  rw [primeOrbit_def, Finset.mem_image]; simp only [Finset.mem_univ, true_and]

/-- Minterm $\nu$ belongs to `μ.primeOrbit v d` iff some prime substitution maps `ofMinterm μ` to
`ofMinterm ν`. -/
theorem mem_primeOrbit_iff_exists_applySubst {v d : ℕ} {μ ν : DCFMinterm v d} :
    ν ∈ μ.primeOrbit v d ↔ ∃ ς : PrimeSubst v,
      (ModalContextE.ofMinterm μ).applySubst ς.val = ModalContextE.ofMinterm ν := by
  rw [mem_primeOrbit_iff]; refine exists_congr fun ς ↦ ?_
  rw [ModalContextE.ofMinterm_applySubst_primeSubst]
  exact ⟨fun h ↦ h ▸ rfl,
    fun h ↦ Finset.singleton_injective (by simpa using congr_arg ModalContextE.toFinset h)⟩

/-- Every DCF minterm belongs to its own prime orbit. -/
theorem mem_primeOrbit_self (v d : ℕ) (μ : DCFMinterm v d) : μ ∈ μ.primeOrbit v d :=
  mem_primeOrbit_iff.mpr ⟨1, primeSubstEquiv_one v d μ⟩
/-- Every prime orbit of a DCF minterm is nonempty. -/
theorem primeOrbit_nonempty (v d : ℕ) (μ : DCFMinterm v d) : (μ.primeOrbit v d).Nonempty :=
  ⟨μ, μ.mem_primeOrbit_self v d⟩

@[simp, grind =] theorem primeOrbit_primeSubstEquiv (v d : ℕ) (ς : PrimeSubst v)
    (μ : DCFMinterm v d) : (primeSubstEquiv v d ς μ).primeOrbit v d = μ.primeOrbit v d := by
  ext ν; simp only [mem_primeOrbit_iff]
  exact ⟨fun ⟨ς', h⟩ ↦ ⟨ς * ς', by rwa [primeSubstEquiv_mul]⟩,
    fun ⟨ς', h⟩ ↦ ⟨ς⁻¹ * ς', by rwa [← primeSubstEquiv_mul, mul_inv_cancel_left]⟩⟩

theorem primeOrbit_eq_of_mem {v d : ℕ} {μ ν : DCFMinterm v d} (h : ν ∈ μ.primeOrbit v d) :
    ν.primeOrbit v d = μ.primeOrbit v d := by
  obtain ⟨ς, rfl⟩ := mem_primeOrbit_iff.mp h; exact primeOrbit_primeSubstEquiv v d ς μ

/-- Two prime orbits in `DCFMinterm v d` are either equal or disjoint. -/
theorem primeOrbit_eq_or_disjoint (v d : ℕ) (μ ν : DCFMinterm v d) :
    μ.primeOrbit v d = ν.primeOrbit v d ∨ Disjoint (μ.primeOrbit v d) (ν.primeOrbit v d) := by
  by_cases h : Disjoint (μ.primeOrbit v d) (ν.primeOrbit v d)
  · exact Or.inr h
  · obtain ⟨τ, hτμ, hτν⟩ := Finset.not_disjoint_iff.mp h
    exact Or.inl ((primeOrbit_eq_of_mem hτμ).symm.trans (primeOrbit_eq_of_mem hτν))

end DCFMinterm

/-- Type $\Omega([\mathit{1}])$ of prime orbits of DCF minterms in modal context $(v, d)$. -/
@[expose] def PrimeOrbit (v d : ℕ) : Type :=
  {ω : Finset (DCFMinterm v d) // ∃ μ : DCFMinterm v d, ω = μ.primeOrbit v d}

namespace PrimeOrbit

/-- Extensionality for `PrimeOrbit v d` via underlying `Finset (DCFMinterm v d)`. -/
@[ext] theorem ext {v d : ℕ} {ω₁ ω₂ : PrimeOrbit v d} (h : ω₁.val = ω₂.val) : ω₁ = ω₂ :=
  Subtype.ext h
/-- Decidable equality instance on `PrimeOrbit v d`. -/
instance instDecidableEq (v d : ℕ) : DecidableEq (PrimeOrbit v d) :=
  inferInstanceAs
    (DecidableEq {ω : Finset (DCFMinterm v d) // ∃ μ : DCFMinterm v d, ω = μ.primeOrbit v d})
/-- Finite enumeration instance on `PrimeOrbit v d`. -/
noncomputable instance instFintype (v d : ℕ) : Fintype (PrimeOrbit v d) := by
  classical
  exact Subtype.fintype
    (fun ω : Finset (DCFMinterm v d) ↦ ∃ μ : DCFMinterm v d, ω = μ.primeOrbit v d)

/-- Prime orbit containing a given DCF minterm $\mu \in \mathrm{DCFMinterm}(v, d)$. -/
noncomputable def ofMinterm (v d : ℕ) (μ : DCFMinterm v d) : PrimeOrbit v d :=
  ⟨μ.primeOrbit v d, μ, rfl⟩
@[simp, grind =] theorem val_ofMinterm (v d : ℕ) (μ : DCFMinterm v d) :
    (ofMinterm v d μ).val = μ.primeOrbit v d := by rfl
/-- Default prime orbit in `PrimeOrbit v d`. -/
noncomputable instance instInhabited (v d : ℕ) : Inhabited (PrimeOrbit v d) :=
  ⟨ofMinterm v d default⟩

/-- Every prime orbit in `PrimeOrbit v d` is nonempty. -/
theorem nonempty {v d : ℕ} (ω : PrimeOrbit v d) : ω.val.Nonempty := by
  obtain ⟨μ, hμ⟩ := ω.prop; exact hμ ▸ μ.primeOrbit_nonempty v d

/-- Distinct prime orbits in `PrimeOrbit v d` are disjoint. -/
theorem disjoint_of_ne {v d : ℕ} {ω₁ ω₂ : PrimeOrbit v d} (hne : ω₁ ≠ ω₂) :
    Disjoint ω₁.val ω₂.val := by
  obtain ⟨μ₁, h₁⟩ := ω₁.prop; obtain ⟨μ₂, h₂⟩ := ω₂.prop
  rcases DCFMinterm.primeOrbit_eq_or_disjoint v d μ₁ μ₂ with hEq | hdisj
  · exact False.elim (hne (ext (h₁.trans (hEq.trans h₂.symm))))
  · rwa [h₁, h₂]

/-- The prime orbits in `PrimeOrbit v d` partition `Finset.univ : Finset (DCFMinterm v d)`. -/
theorem biUnion_univ (v d : ℕ) :
    (Finset.univ : Finset (PrimeOrbit v d)).biUnion (fun ω ↦ ω.val) = Finset.univ := by
  ext μ; rw [Finset.mem_biUnion]
  exact ⟨fun _ ↦ Finset.mem_univ μ,
    fun _ ↦ ⟨ofMinterm v d μ, Finset.mem_univ _, μ.mem_primeOrbit_self v d⟩⟩

end PrimeOrbit

namespace ModalContextE

/-- Incomplete-orbit collapse: if $\xi \in \mathbf{E}[v, d]$ contains at least one minterm of a
prime orbit $\omega$, but not all of $\omega$, then $\xi$ collapses under some
$\varsigma \in \mathcal{S}_p(v, 0)$. -/
theorem exists_primeSubst_collapsesUnder_of_incomplete_primeOrbit {v d : ℕ}
    {ξ : ModalContextE v d} {ω : PrimeOrbit v d}
    (hnonempty : (ω.val ∩ ξ.toFinset).Nonempty) (hnot : ¬ ω.val ⊆ ξ.toFinset) :
    ∃ ς : PrimeSubst v, ξ.CollapsesUnder v d ς.val := by
  obtain ⟨μ₁, hμ₁⟩ := hnonempty; obtain ⟨hμ₁ω, hμ₁ξ⟩ := Finset.mem_inter.mp hμ₁
  obtain ⟨μₓ, hμₓω, hμₓξ⟩ := Finset.not_subset.mp hnot; obtain ⟨μ₀, hωEq⟩ := ω.prop
  have hω₁ : ω.val = μ₁.primeOrbit v d :=
    hωEq.trans (DCFMinterm.primeOrbit_eq_of_mem (hωEq ▸ hμ₁ω)).symm
  obtain ⟨ς, hς⟩ := DCFMinterm.mem_primeOrbit_iff.mp (hω₁ ▸ hμₓω)
  refine ⟨ς, collapsesUnder_iff_not_isImmuneTo.mpr fun himm ↦ ?_⟩
  rw [isImmuneTo_def, le_iff_toFinset_subset, toFinset_applySubst_primeSubst] at himm
  have hEq := Finset.eq_of_subset_of_card_le himm
    (Finset.card_image_of_injective ξ.toFinset (DCFMinterm.primeSubstEquiv v d ς).injective).le
  exact hμₓξ (hEq ▸ Finset.mem_image.mpr ⟨μ₁, hμ₁ξ, hς⟩)

/-- Complete-orbit decomposition of CMMs: for every CMM $\xi \in \mathbf{E}[v, d]$ and every prime
orbit $\omega$, either $\omega \subseteq \xi$ or $\omega$ is disjoint from $\xi$. -/
theorem IsCMM.primeOrbit_subset_or_disjoint {v d : ℕ} {ξ : ModalContextE v d}
    (hξ : ξ.IsCMM v d) (ω : PrimeOrbit v d) :
    ω.val ⊆ ξ.toFinset ∨ Disjoint ω.val ξ.toFinset := by
  rcases (ω.val ∩ ξ.toFinset).eq_empty_or_nonempty with hemp | hne
  · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
  · refine Or.inl (Classical.byContradiction fun hnot ↦ ?_)
    obtain ⟨ς, hcol⟩ := exists_primeSubst_collapsesUnder_of_incomplete_primeOrbit hne hnot
    exact collapsesUnder_iff_not_isImmuneTo.mp hcol (hξ.isImmuneTo ς.val)

/-- Set $\Omega(\xi)$ of complete prime orbits contained in $\xi \in \mathbf{E}[v, d]$. -/
noncomputable def primeOrbits (v d : ℕ) (ξ : ModalContextE v d) : Finset (PrimeOrbit v d) :=
  Finset.univ.filter fun ω : PrimeOrbit v d ↦ ω.val ⊆ ξ.toFinset
lemma primeOrbits_def (v d : ℕ) (ξ : ModalContextE v d) :
    ξ.primeOrbits v d = Finset.univ.filter fun ω : PrimeOrbit v d ↦ ω.val ⊆ ξ.toFinset := by rfl
@[simp, grind =] theorem mem_primeOrbits_iff {v d : ℕ} {ξ : ModalContextE v d}
    {ω : PrimeOrbit v d} : ω ∈ ξ.primeOrbits v d ↔ ω.val ⊆ ξ.toFinset := by
  rw [primeOrbits_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ ω)
@[simp] theorem primeOrbits_top (v d : ℕ) :
    (⊤ : ModalContextE v d).primeOrbits v d = Finset.univ := by
  ext ω; rw [mem_primeOrbits_iff, toFinset_top]
  exact ⟨fun _ ↦ Finset.mem_univ ω, fun _ ↦ Finset.subset_univ ω.val⟩

/-- Every CMM in `ModalContextE v d` equals the disjoint union of `ξ.primeOrbits v d`. -/
theorem IsCMM.toFinset_eq_biUnion_primeOrbits {v d : ℕ} {ξ : ModalContextE v d}
    (hξ : ξ.IsCMM v d) : ξ.toFinset = (ξ.primeOrbits v d).biUnion (fun ω ↦ ω.val) := by
  ext μ; rw [Finset.mem_biUnion]
  refine ⟨fun hμ ↦ ?_, fun ⟨ω, hω, hμω⟩ ↦ (mem_primeOrbits_iff.mp hω) hμω⟩
  rcases hξ.primeOrbit_subset_or_disjoint (PrimeOrbit.ofMinterm v d μ) with hsub | hdisj
  · exact ⟨PrimeOrbit.ofMinterm v d μ, mem_primeOrbits_iff.mpr hsub, μ.mem_primeOrbit_self v d⟩
  · exact False.elim (Finset.disjoint_left.mp hdisj (μ.mem_primeOrbit_self v d) hμ)

end ModalContextE
end CollapseAndPrimeOrbits

/-! ### The $16$-Element CMM Lattice $\mathbf{E}\llbracket 0, 1 \rrbracket$ and $\mathbf{Ver}$ -/

section ContextZeroOneAndVerum

/-- Evaluating `(DCFMinterm.equivE01Atom.symm A).modals` at `Finset.univ` recovers the
$\Diamond\top$ component `(E01Atom.equivBoolProd A).1`. -/
@[simp, grind =] theorem modals_equivE01Atom_symm_univ (A : E01Atom) :
    (DCFMinterm.equivE01Atom.symm A).modals Finset.univ = (E01Atom.equivBoolProd A).1 := by
  have hp := (DCFMinterm.equivBoolProd_primaryLabel (DCFMinterm.equivE01Atom.symm A)).symm.trans
    (congr_arg E01Atom.equivBoolProd (DCFMinterm.primaryLabel_equivE01Atom_symm A))
  exact congr_arg Prod.fst hp

/-- Evaluating `(DCFMinterm.equivE01Atom.symm A).modals` at `∅` recovers the $\Diamond\bot$
component `(E01Atom.equivBoolProd A).2`. -/
@[simp, grind =] theorem modals_equivE01Atom_symm_empty (A : E01Atom) :
    (DCFMinterm.equivE01Atom.symm A).modals ∅ = (E01Atom.equivBoolProd A).2 := by
  have hp := (DCFMinterm.equivBoolProd_primaryLabel (DCFMinterm.equivE01Atom.symm A)).symm.trans
    (congr_arg E01Atom.equivBoolProd (DCFMinterm.primaryLabel_equivE01Atom_symm A))
  exact congr_arg Prod.snd hp

namespace E01Atom

/-- Every atom formula `(A.toFormula : ModalFormula ℕ)` belongs to $\mathcal{F}(v, d + 1)$. -/
theorem toFormula_inContext (v d : ℕ) (A : E01Atom) :
    InContext v (d + 1) (A.toFormula : ModalFormula ℕ) := by
  rw [inContext_iff, varList_toFormula, modalDepth_toFormula]
  exact ⟨fun _ hk ↦ False.elim (List.not_mem_nil hk), Nat.succ_le_succ (Nat.zero_le d)⟩

/-- Equiprovability in $\mathbf{E}$ between `(DCFMinterm.equivE01Atom.symm A).toFormula` and
`A.toFormula`. -/
theorem equiv_bot_dcfMinterm01_toFormula (A : E01Atom) :
    (⊥ : ClassicalModalLogic ℕ).Equiv
      (DCFMinterm.equivE01Atom.symm A).toFormula (A.toFormula : ModalFormula ℕ) := by
  rw [equiv_bot_iff_smSatisfies]; intro W N V w
  rw [smSatisfies_dcfMinterm_toFormula, smSatisfies_toFormula,
    DCFMinterm.equivE01Atom.eq_symm_apply, DCFMinterm.equivE01Atom_apply,
    ← E01Atom.equivBoolProd.apply_eq_iff_eq, DCFMinterm.equivBoolProd_primaryLabel]
  have hu : (evalMinterm (v := 0) 1 N V w).modals Finset.univ =
      @decide ((ModalFormula.top : ModalFormula ℕ).dia.SmSatisfies N V w) (Classical.dec _) :=
    Bool.eq_iff_iff.mpr <| by
      rw [modals_evalMinterm_eq_true_iff, @decide_eq_true_iff _ (Classical.dec _),
        ModalFormula.smSatisfies_dia]; simp
  have he : (evalMinterm (v := 0) 1 N V w).modals ∅ =
      @decide ((ModalFormula.bot : ModalFormula ℕ).dia.SmSatisfies N V w) (Classical.dec _) :=
    Bool.eq_iff_iff.mpr <| by
      rw [modals_evalMinterm_eq_true_iff, @decide_eq_true_iff _ (Classical.dec _),
        ModalFormula.smSatisfies_dia]; simp
  rw [hu, he]

/-- Singleton `ModalContextE 0 1` class of `DCFMinterm.equivE01Atom.symm A` equals
`ModalContextE.ofFormula A.toFormula`. -/
theorem ofMinterm_equivE01Atom_symm (A : E01Atom) :
    ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm A) =
      ModalContextE.ofFormula A.toFormula (A.toFormula_inContext 0 0) := by
  rw [ModalContextE.ofMinterm_eq_ofFormula, ModalContextE.ofFormula_eq_iff]
  exact A.equiv_bot_dcfMinterm01_toFormula

/-- One-world neighborhood frame on `Unit` realizing the modal state of `A : E01Atom`. -/
def unitNbhd (A : E01Atom) (_ : Unit) : Set (Set Unit) :=
  {X : Set Unit |
    (X = ∅ ∧ (equivBoolProd A).1 = false) ∨ (X = Set.univ ∧ (equivBoolProd A).2 = false)}
lemma unitNbhd_def (A : E01Atom) (u : Unit) : A.unitNbhd u =
    {X : Set Unit |
      (X = ∅ ∧ (equivBoolProd A).1 = false) ∨ (X = Set.univ ∧ (equivBoolProd A).2 = false)} := by
  rfl

private lemma evalMinterm_unitNbhd (A : E01Atom) (V : ℕ → Set Unit) (u : Unit) :
    evalMinterm (v := 0) 1 A.unitNbhd V u = DCFMinterm.equivE01Atom.symm A := by
  apply DCFMinterm.equivE01Atom.injective
  rw [Equiv.apply_symm_apply, DCFMinterm.equivE01Atom_apply,
    ← equivBoolProd.apply_eq_iff_eq, DCFMinterm.equivBoolProd_primaryLabel]
  have hne : (Set.univ : Set Unit) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨(), trivial⟩
  have h₁ : (evalMinterm (v := 0) 1 A.unitNbhd V u).modals Finset.univ = (equivBoolProd A).1 := by
    rw [← Bool.not_inj_iff, Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true',
      ← not_iff_not, Bool.not_eq_false, Bool.not_eq_false, modals_evalMinterm_eq_true_iff,
      unitNbhd_def]
    simp [hne.symm]
  have h₂ : (evalMinterm (v := 0) 1 A.unitNbhd V u).modals ∅ = (equivBoolProd A).2 := by
    rw [← Bool.not_inj_iff, Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true',
      ← not_iff_not, Bool.not_eq_false, Bool.not_eq_false, modals_evalMinterm_eq_true_iff,
      unitNbhd_def]
    simp [hne]
  exact Prod.ext h₁ h₂

/-- The context-$(0, 1)$ CMM of `ClassicalModalLogic.ofNbhdFrame A.unitNbhd` is the singleton
minterm class corresponding to `A`. -/
theorem cmm_ofNbhdFrame_unitNbhd (A : E01Atom) :
    cmm 0 1 (ClassicalModalLogic.ofNbhdFrame A.unitNbhd : ClassicalModalLogic ℕ) =
      ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm A) := by
  ext μ
  rw [mem_toFinset_cmm_iff, ModalContextE.toFinset_ofMinterm, Finset.mem_singleton,
    ClassicalModalLogic.mem_ofNbhdFrame, ModalFormula.smValidOnFrame_iff]
  simp only [ModalFormula.smSatisfies_neg, smSatisfies_dcfMinterm_toFormula, evalMinterm_unitNbhd]
  exact ⟨fun h ↦ Classical.byContradiction fun hne ↦ h fun _ _ ↦ Ne.symm hne,
    fun hEq h ↦ h (fun _ ↦ ∅) () hEq.symm⟩

end E01Atom

/-- Every element of `ModalContextE 0 1` is a Characteristic Minmatrix (`IsCMM 0 1`). -/
theorem ModalContextE.isCMM_zero_one (ξ : ModalContextE 0 1) : ξ.IsCMM 0 1 := by
  have hsup : ξ.toFinset.sup ofMinterm = ξ := by
    refine le_antisymm (Finset.sup_le fun μ hμ ↦ ?_) fun μ hμ ↦ ?_
    · rw [le_iff_toFinset_subset, toFinset_ofMinterm, Finset.singleton_subset_iff]; exact hμ
    · exact (Finset.le_sup (f := ofMinterm) hμ) (by simp)
  rw [← hsup]
  refine isCMM_finset_sup ξ.toFinset ofMinterm fun μ _ ↦
    isCMM_iff.mpr ⟨ClassicalModalLogic.ofNbhdFrame (DCFMinterm.equivE01Atom μ).unitNbhd, ?_⟩
  rw [E01Atom.cmm_ofNbhdFrame_unitNbhd, Equiv.symm_apply_apply]

namespace ContextCMM

/-- Order isomorphism $\mathbf{E}\llbracket 0, 1 \rrbracket \simeq_o \mathbf{E}[0, 1]$. -/
noncomputable def orderIsoModalContext01 : ContextCMM 0 1 ≃o ModalContextE 0 1 where
  toFun := Subtype.val
  invFun ξ := ⟨ξ, ξ.isCMM_zero_one⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem orderIsoModalContext01_apply (a : ContextCMM 0 1) :
    orderIsoModalContext01 a = a.val := by rfl
@[simp, grind =] theorem orderIsoModalContext01_symm_val (ξ : ModalContextE 0 1) :
    (orderIsoModalContext01.symm ξ).val = ξ := by rfl

private lemma isAtom_finset_iff {α : Type*} {s : Finset α} :
    IsAtom s ↔ ∃ x : α, s = {x} := by
  classical
  rw [isAtom_iff_le_of_ge]
  refine ⟨fun ⟨hne, hmin⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact ⟨x, Finset.Subset.antisymm
      (hmin {x} (Finset.singleton_ne_empty x) (Finset.singleton_subset_iff.mpr hx))
      (Finset.singleton_subset_iff.mpr hx)⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Finset.singleton_ne_empty x, fun t ht hsub ↦ ?_⟩
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    rw [Finset.mem_singleton.mp (hsub hy)] at hy
    exact Finset.singleton_subset_iff.mpr hy

/-- Characterization of the four atoms of `ContextCMM 0 1` as $\{\mathrm{W}, \mathrm{D},
\mathrm{C}, \mathrm{V}\}$. -/
theorem isAtom_zero_one_iff {a : ContextCMM 0 1} :
    IsAtom a ↔
      ∃ A : E01Atom, a.val = ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm A) := by
  have hiso : IsAtom a ↔ IsAtom a.val.toFinset := by
    rw [← OrderIso.isAtom_iff orderIsoModalContext01 (a := a), orderIsoModalContext01_apply,
      ← OrderIso.isAtom_iff (ModalContextE.dcfOrderIso 0 1) (a := a.val),
      ModalContextE.dcfOrderIso_apply]
  rw [hiso, isAtom_finset_iff]
  refine ⟨fun ⟨μ, hμ⟩ ↦ ⟨DCFMinterm.equivE01Atom μ, ?_⟩, fun ⟨A, hA⟩ ↦ ?_⟩
  · rw [Equiv.symm_apply_apply]
    exact ModalContextE.toFinset_injective (hμ.trans (ModalContextE.toFinset_ofMinterm μ).symm)
  · exact ⟨DCFMinterm.equivE01Atom.symm A, by rw [hA, ModalContextE.toFinset_ofMinterm]⟩

end ContextCMM

/-- There are $16$ distinct CMMs in `ContextCMM 0 1`. -/
theorem card_contextCMM_zero_one : Fintype.card (ContextCMM 0 1) = 16 := by
  rw [Fintype.card_congr ContextCMM.orderIsoModalContext01.toEquiv,
    ModalContextE.card_modalContextE, card_dcfMinterm_zero_one]; rfl

/-- The normal modal logic $\mathbf{Ver} = \mathbf{E} \oplus \{\neg\Diamond p_0\}$. -/
def verum : ClassicalModalLogic ℕ := ClassicalModalLogic.extend {(ModalFormula.var 0).dia.neg}
lemma verum_def : verum = ClassicalModalLogic.extend {(ModalFormula.var 0).dia.neg} := by rfl

/-- The defining axiom $\neg\Diamond p_0$ belongs to `verum`. -/
theorem neg_dia_var_zero_mem_verum : (ModalFormula.var 0).dia.neg ∈ verum :=
  ClassicalModalLogic.subset_extend _ (Set.mem_singleton _)

private def verumSepNbhd (_ : Bool) : Set (Set Bool) := {∅, Set.univ}
private lemma verumSepNbhd_def (b : Bool) : verumSepNbhd b = {∅, Set.univ} := rfl

/-- Strict context refinement in $\mathbf{E}[1, 1]$: `cmm 1 1 verum` is strictly below the
context-$(1, 1)$ CMM of the $\mathbf{E}[0, 1]$ system $\mathbf{V}$. -/
theorem cmm_verum_lt_cmm_logicOf_V :
    cmm 1 1 verum <
      cmm 1 1 ((ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm .V)).logicOf 0 1) := by
  let LV := (ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm .V)).logicOf 0 1
  have hLV_le : LV ≤ verum := by
    dsimp only [LV]
    rw [ModalContextE.logicOf_def, ClassicalModalLogic.extend_le_iff, Set.singleton_subset_iff,
      SetLike.mem_coe, E01Atom.ofMinterm_equivE01Atom_symm .V,
      ← ModalContextE.mem_logic_iff_rep_mem verum (E01Atom.toFormula_inContext 0 0 .V),
      E01Atom.toFormula_V]
    have h₁ : (ModalFormula.top : ModalFormula ℕ).dia.neg ∈ verum :=
      verum.subst (fun _ ↦ .top) neg_dia_var_zero_mem_verum
    have h₂ : (ModalFormula.bot : ModalFormula ℕ).dia.neg ∈ verum :=
      verum.subst (fun _ ↦ .bot) neg_dia_var_zero_mem_verum
    refine verum.mp (verum.mp (verum.prop_taut (ModalFormula.isPropTautology_iff.mpr
      fun vVar vBox vDia ↦ ?_)) h₁) h₂
    simp; cases vDia .top <;> cases vDia .bot <;> simp
  refine lt_of_le_of_ne (cmm_antitone 1 1 hLV_le) fun hEq ↦ ?_
  have hax : InContext 1 1 (ModalFormula.var 0).dia.neg :=
    ((InContext.var 0 Nat.zero_lt_one).dia).neg
  have hmemLV : (ModalFormula.var 0).dia.neg ∈ LV :=
    (mem_iff_cmm_le hax).mpr (hEq ▸ (mem_iff_cmm_le hax).mp neg_dia_var_zero_mem_verum)
  have hLV_nbhd : LV ≤ ClassicalModalLogic.ofNbhdFrame verumSepNbhd := by
    dsimp only [LV]
    rw [ModalContextE.logicOf_def, ClassicalModalLogic.extend_le_iff, Set.singleton_subset_iff,
      SetLike.mem_coe, E01Atom.ofMinterm_equivE01Atom_symm .V,
      ← ModalContextE.mem_logic_iff_rep_mem _ (E01Atom.toFormula_inContext 0 0 .V),
      ClassicalModalLogic.mem_ofNbhdFrame, ModalFormula.smValidOnFrame_iff, E01Atom.toFormula_V]
    intro V w; simp [ModalFormula.smSatisfies_dia, verumSepNbhd_def]
  have hval := ModalFormula.smValidOnFrame_iff.mp
    (ClassicalModalLogic.mem_ofNbhdFrame.mp (hLV_nbhd hmemLV)) (fun _ ↦ {true}) false
  rw [ModalFormula.smSatisfies_neg, ModalFormula.smSatisfies_dia] at hval
  apply hval
  have hcompl : ((ModalFormula.var 0 : ModalFormula ℕ).smTruthSet verumSepNbhd
      (fun _ ↦ ({true} : Set Bool)))ᶜ = {false} := by
    ext b; cases b <;> simp
  rw [hcompl, verumSepNbhd_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h ↦ Set.notMem_empty false (h ▸ rfl), fun h ↦ ?_⟩
  have ht : true ∈ (Set.univ : Set Bool) := trivial
  rw [← h] at ht; exact Bool.noConfusion ht

end ContextZeroOneAndVerum

/-! ### Normal $\mathbf{K}$ and $\mathbf{D}$ in $\mathbf{E}[2, 1]$ -/

section NormalKAndDInContextTwoOne

/-- The serial normal modal logic $\mathbf{D} = \mathbf{K} \oplus \{\Diamond\top\}$. -/
def normalD : ClassicalModalLogic ℕ :=
  ClassicalModalLogic.extend
    ((ClassicalModalLogic.normalK ℕ : Set (ModalFormula ℕ)) ∪
      {(ModalFormula.top : ModalFormula ℕ).dia})
lemma normalD_def :
    normalD = ClassicalModalLogic.extend
      ((ClassicalModalLogic.normalK ℕ : Set (ModalFormula ℕ)) ∪
        {(ModalFormula.top : ModalFormula ℕ).dia}) := by rfl

/-- Minimal normal modal logic `ClassicalModalLogic.normalK ℕ` is included in `normalD`. -/
theorem normalK_le_normalD : ClassicalModalLogic.normalK ℕ ≤ normalD :=
  fun _ h ↦ ClassicalModalLogic.subset_extend _ (Or.inl h)

/-- The seriality axiom $\Diamond\top$ belongs to `normalD`. -/
theorem top_dia_mem_normalD : (ModalFormula.top : ModalFormula ℕ).dia ∈ normalD :=
  ClassicalModalLogic.subset_extend _ (Or.inr (Set.mem_singleton _))

private abbrev normalKDistAx : ModalFormula ℕ :=
  (((ModalFormula.var 0).imp (ModalFormula.var 1)).box).imp
    (((ModalFormula.var 0).box).imp ((ModalFormula.var 1).box))

private lemma normalKDistAx_inContext : InContext 2 1 normalKDistAx := by
  have hp₀ : InContext 2 0 (.var 0) := InContext.var 0 (by omega)
  have hp₁ : InContext 2 0 (.var 1) := InContext.var 0 (by omega)
  exact ((hp₀.imp hp₁).box).imp (hp₀.box.imp hp₁.box)

private lemma normalK_eq_extend_pair :
    ClassicalModalLogic.normalK ℕ =
      ClassicalModalLogic.extend {ModalFormula.top.box, normalKDistAx} := by
  refine le_antisymm ?_ ?_
  · rw [ClassicalModalLogic.normalK_def, ClassicalModalLogic.extend_le_iff]
    rintro χ (rfl | ⟨φ, ψ, rfl⟩)
    · exact ClassicalModalLogic.subset_extend _ (Or.inl rfl)
    · let L := ClassicalModalLogic.extend {ModalFormula.top.box, normalKDistAx}
      have hax : normalKDistAx ∈ L :=
        ClassicalModalLogic.subset_extend _ (Or.inr (Set.mem_singleton _))
      let σ : ℕ → ModalFormula ℕ := fun n ↦ if n = 0 then φ else if n = 1 then ψ else .var n
      have hsub := L.subst σ hax
      simp only [normalKDistAx, σ, ModalFormula.bindVar_imp, ModalFormula.bindVar_box,
        ModalFormula.bindVar_var, ↓reduceIte, Nat.one_ne_zero] at hsub
      exact hsub
  · refine ClassicalModalLogic.extend_le_iff.mpr fun χ hχ ↦ ?_
    rcases hχ with rfl | hχ
    · exact ClassicalModalLogic.top_box_mem_normalK
    · rw [Set.mem_singleton_iff.mp hχ]
      exact ClassicalModalLogic.box_imp_dist_mem_normalK (.var 0) (.var 1)

private lemma normalD_eq_extend_triple :
    normalD = ClassicalModalLogic.extend
      {ModalFormula.top.box, normalKDistAx, ModalFormula.top.dia} := by
  refine le_antisymm ?_ ?_
  · rw [normalD_def, ClassicalModalLogic.extend_le_iff]
    rintro χ (hK | hD)
    · rw [normalK_eq_extend_pair] at hK
      exact (ClassicalModalLogic.extend_le_iff.mpr fun x hx ↦
        ClassicalModalLogic.subset_extend _ (by
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hx)))) hK
    · rw [Set.mem_singleton_iff.mp hD]
      exact ClassicalModalLogic.subset_extend _ (Or.inr (Or.inr (Set.mem_singleton _)))
  · refine ClassicalModalLogic.extend_le_iff.mpr fun χ hχ ↦ ?_
    rcases hχ with rfl | rfl | hχ
    · exact normalK_le_normalD ClassicalModalLogic.top_box_mem_normalK
    · exact normalK_le_normalD (ClassicalModalLogic.box_imp_dist_mem_normalK (.var 0) (.var 1))
    · rw [Set.mem_singleton_iff.mp hχ]; exact top_dia_mem_normalD

/-- Minimal normal modal logic `ClassicalModalLogic.normalK ℕ` is an $\mathbf{E}[2, 1]$ system: it
coincides with `(cmm 2 1 (ClassicalModalLogic.normalK ℕ)).logicOf 2 1`. -/
theorem cmm_logicOf_normalK_two_one :
    (cmm 2 1 (ClassicalModalLogic.normalK ℕ)).logicOf 2 1 = ClassicalModalLogic.normalK ℕ := by
  classical
  let s : Finset (ModalFormula ℕ) := {ModalFormula.top.box, normalKDistAx}
  have hs : (s : Set (ModalFormula ℕ)) = {ModalFormula.top.box, normalKDistAx} := by
    simp [s]
  rw [normalK_eq_extend_pair, ← hs]
  refine cmm_logicOf_eq_extend_of_forall_inContext fun χ hχ ↦ ?_
  rcases Finset.mem_insert.mp hχ with rfl | hχ
  · exact (inContext_top 2 0).box
  · rw [Finset.mem_singleton.mp hχ]; exact normalKDistAx_inContext

/-- Serial normal modal logic `normalD` is an $\mathbf{E}[2, 1]$ system: it coincides with
`(cmm 2 1 normalD).logicOf 2 1`. -/
theorem cmm_logicOf_normalD_two_one : (cmm 2 1 normalD).logicOf 2 1 = normalD := by
  classical
  let s : Finset (ModalFormula ℕ) := {ModalFormula.top.box, normalKDistAx, ModalFormula.top.dia}
  have hs : (s : Set (ModalFormula ℕ)) =
      {ModalFormula.top.box, normalKDistAx, ModalFormula.top.dia} := by simp [s]
  rw [normalD_eq_extend_triple, ← hs]
  refine cmm_logicOf_eq_extend_of_forall_inContext fun χ hχ ↦ ?_
  rcases Finset.mem_insert.mp hχ with rfl | hχ
  · exact (inContext_top 2 0).box
  · rcases Finset.mem_insert.mp hχ with rfl | hχ
    · exact normalKDistAx_inContext
    · rw [Finset.mem_singleton.mp hχ]; exact (inContext_top 2 0).dia

private lemma bot_dia_neg_mem_normalK :
    (ModalFormula.bot : ModalFormula ℕ).dia.neg ∈ ClassicalModalLogic.normalK ℕ := by
  let K := ClassicalModalLogic.normalK ℕ
  have hbn : (ModalFormula.bot : ModalFormula ℕ).neg.box ∈ K :=
    ClassicalModalLogic.Equiv.mp
      (K.re_box (K.prop_taut (ModalFormula.isPropTautology_iff.mpr fun _ _ _ ↦ by simp)))
      ClassicalModalLogic.top_box_mem_normalK
  have hd := K.dia_dual .bot
  refine K.mp (K.mp (K.prop_taut (ModalFormula.isPropTautology_iff.mpr
    fun vVar vBox vDia ↦ ?_)) hd) hbn
  simp; cases vDia .bot <;> cases vBox (ModalFormula.bot.neg) <;> simp

private lemma box_and_biff_mem_normalK (α β : ModalFormula ℕ) :
    ((α.and β).box.biff (α.box.and β.box)) ∈ ClassicalModalLogic.normalK ℕ := by
  let K := ClassicalModalLogic.normalK ℕ
  have h₁ : ((α.and β).box.imp α.box) ∈ K :=
    K.mp (ClassicalModalLogic.box_imp_dist_mem_normalK (α.and β) α)
      (ClassicalModalLogic.box_mem_normalK (K.prop_taut (ModalFormula.isPropTautology_iff.mpr
        fun vVar vBox vDia ↦ by
          simp; cases α.evalProp vVar vBox vDia <;> cases β.evalProp vVar vBox vDia <;> simp)))
  have h₂ : ((α.and β).box.imp β.box) ∈ K :=
    K.mp (ClassicalModalLogic.box_imp_dist_mem_normalK (α.and β) β)
      (ClassicalModalLogic.box_mem_normalK (K.prop_taut (ModalFormula.isPropTautology_iff.mpr
        fun vVar vBox vDia ↦ by
          simp; cases α.evalProp vVar vBox vDia <;> cases β.evalProp vVar vBox vDia <;> simp)))
  have h₃ : (α.box.imp (β.box.imp (α.and β).box)) ∈ K := by
    have ht : (α.imp (β.imp (α.and β))).box ∈ K :=
      ClassicalModalLogic.box_mem_normalK (K.prop_taut (ModalFormula.isPropTautology_iff.mpr
        fun vVar vBox vDia ↦ by
          simp; cases α.evalProp vVar vBox vDia <;> cases β.evalProp vVar vBox vDia <;> simp))
    have hstep := K.mp (ClassicalModalLogic.box_imp_dist_mem_normalK α (β.imp (α.and β))) ht
    have hdist := ClassicalModalLogic.box_imp_dist_mem_normalK β (α.and β)
    refine K.mp (K.mp (K.prop_taut (ModalFormula.isPropTautology_iff.mpr
      fun vVar vBox vDia ↦ ?_)) hstep) hdist
    simp; cases vBox α <;> cases vBox (β.imp (α.and β)) <;>
      cases vBox β <;> cases vBox (α.and β) <;> simp
  refine K.mp (K.mp (K.mp (K.prop_taut (ModalFormula.isPropTautology_iff.mpr
    fun vVar vBox vDia ↦ ?_)) h₁) h₂) h₃
  simp; cases vBox (α.and β) <;> cases vBox α <;> cases vBox β <;> simp

private lemma dia_or_biff_mem_normalK (φ ψ : ModalFormula ℕ) :
    ((φ.or ψ).dia.biff (φ.dia.or ψ.dia)) ∈ ClassicalModalLogic.normalK ℕ := by
  let K := ClassicalModalLogic.normalK ℕ
  have heq₁ : K.Equiv (φ.or ψ).dia (φ.or ψ).neg.box.neg := K.dia_dual (φ.or ψ)
  have heq₂ : K.Equiv (φ.or ψ).neg.box.neg (φ.neg.and ψ.neg).box.neg :=
    (ClassicalModalLogic.Equiv.box (L := K) (K.prop_taut
      (ModalFormula.isPropTautology_iff.mpr fun _ _ _ ↦ by simp))).neg
  have heq₃ : K.Equiv (φ.neg.and ψ.neg).box.neg (φ.neg.box.and ψ.neg.box).neg :=
    (ClassicalModalLogic.equiv_iff.mpr (box_and_biff_mem_normalK φ.neg ψ.neg)).neg
  have heq₄ : K.Equiv (φ.neg.box.and ψ.neg.box).neg (φ.neg.box.neg.or ψ.neg.box.neg) :=
    K.prop_taut (ModalFormula.isPropTautology_iff.mpr fun _ _ _ ↦ by simp)
  have heq₅ : K.Equiv (φ.neg.box.neg.or ψ.neg.box.neg) (φ.dia.or ψ.dia) :=
    (ClassicalModalLogic.Equiv.symm (K.dia_dual φ)).or
      (ClassicalModalLogic.Equiv.symm (K.dia_dual ψ))
  exact heq₁.trans (heq₂.trans (heq₃.trans (heq₄.trans heq₅)))

/-- The context-$(0, 1)$ minmatrix $\mathrm{D} + \mathrm{V}$ labeled $\mathbf{K}$ in Figure 1,
consisting of the two $\neg\Diamond\bot$-compatible atoms `E01Atom.D` and `E01Atom.V`. -/
noncomputable def fig1ContextK : ModalContextE 0 1 :=
  ModalContextE.ofFinset {DCFMinterm.equivE01Atom.symm .D, DCFMinterm.equivE01Atom.symm .V}
lemma fig1ContextK_def :
    fig1ContextK = ModalContextE.ofFinset
      {DCFMinterm.equivE01Atom.symm .D, DCFMinterm.equivE01Atom.symm .V} := by rfl

private lemma fig1ContextK_eq_ofFormula :
    fig1ContextK = ModalContextE.ofFormula (ModalFormula.bot : ModalFormula ℕ).dia.neg
      (((inContext_bot 0 0).dia).neg) := by
  ext μ
  rw [fig1ContextK_def, ModalContextE.toFinset_ofFinset, ModalContextE.toFinset_ofFormula,
    dcfOf_neg, dcfOf_dia_succ, dcfOf_bot, ← DCFMinterm.equivE01Atom.symm_apply_apply μ]
  generalize DCFMinterm.equivE01Atom μ = A
  cases A <;> simp [DCFMinterm.equivE01Atom.symm.injective.eq_iff]

private lemma evalMinterm_univ_unit :
    evalMinterm (v := 0) 1 (SetRel.toNbhd (Set.univ : SetRel Unit Unit)) (fun _ ↦ ∅) () =
      DCFMinterm.equivE01Atom.symm .D := by
  let R₁ : SetRel Unit Unit := Set.univ
  apply DCFMinterm.equivE01Atom.injective
  rw [Equiv.apply_symm_apply, DCFMinterm.equivE01Atom_apply,
    ← E01Atom.equivBoolProd.apply_eq_iff_eq, DCFMinterm.equivBoolProd_primaryLabel]
  have hu : (evalMinterm (v := 0) 1 R₁.toNbhd (fun _ ↦ ∅) ()).modals Finset.univ = true := by
    rw [modals_evalMinterm_eq_true_iff, SetRel.mem_toNbhd_iff]
    intro hsub
    have hc := hsub (SetRel.mem_succ_iff.mpr (Set.mem_univ ((), ())))
    simp at hc
  have he : (evalMinterm (v := 0) 1 R₁.toNbhd (fun _ ↦ ∅) ()).modals ∅ = false := by
    rw [Bool.eq_false_iff, ne_eq, modals_evalMinterm_eq_true_iff, not_not, SetRel.mem_toNbhd_iff]
    intro _ _; simp
  rw [hu, he, E01Atom.equivBoolProd_D]

/-- In variable-free degree-$1$ context $(0, 1)$, the CMM of `ClassicalModalLogic.normalK ℕ`
coincides with Figure 1's minmatrix `fig1ContextK` ($\mathrm{D} + \mathrm{V}$). -/
theorem cmm_zero_one_normalK :
    cmm 0 1 (ClassicalModalLogic.normalK ℕ) = fig1ContextK := by
  refine le_antisymm ?_ ?_
  · rw [fig1ContextK_eq_ofFormula]
    exact (mem_iff_cmm_le _).mp bot_dia_neg_mem_normalK
  · rw [ModalContextE.le_iff_toFinset_subset, fig1ContextK_def, ModalContextE.toFinset_ofFinset]
    intro μ hμ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
    rw [mem_toFinset_cmm_iff]
    rcases hμ with rfl | rfl
    · intro hneg
      have hval := ModalFormula.smValidOnFrame_iff.mp
        (ClassicalModalLogic.mem_ofNbhdFrame.mp
          (ClassicalModalLogic.normalK_le_ofNbhdFrame_toNbhd (Set.univ : SetRel Unit Unit) hneg))
        (fun _ ↦ ∅) ()
      exact (ModalFormula.smSatisfies_neg.mp hval)
        (smSatisfies_dcfMinterm_toFormula.mpr evalMinterm_univ_unit)
    · let R₀ : SetRel Unit Unit := ∅
      have hev : evalMinterm (v := 0) 1 R₀.toNbhd (fun _ ↦ ∅) () =
          DCFMinterm.equivE01Atom.symm .V := by
        apply DCFMinterm.equivE01Atom.injective
        rw [Equiv.apply_symm_apply, DCFMinterm.equivE01Atom_apply,
          ← E01Atom.equivBoolProd.apply_eq_iff_eq, DCFMinterm.equivBoolProd_primaryLabel]
        have hu : (evalMinterm (v := 0) 1 R₀.toNbhd (fun _ ↦ ∅) ()).modals Finset.univ =
            false := by
          rw [Bool.eq_false_iff, ne_eq, modals_evalMinterm_eq_true_iff, not_not,
            SetRel.mem_toNbhd_iff]
          intro _ hx; exact False.elim (SetRel.mem_succ_iff.mp hx)
        have he : (evalMinterm (v := 0) 1 R₀.toNbhd (fun _ ↦ ∅) ()).modals ∅ = false := by
          rw [Bool.eq_false_iff, ne_eq, modals_evalMinterm_eq_true_iff, not_not,
            SetRel.mem_toNbhd_iff]
          intro _ hx; exact False.elim (SetRel.mem_succ_iff.mp hx)
        rw [hu, he, E01Atom.equivBoolProd_V]
      intro hneg
      have hval := ModalFormula.smValidOnFrame_iff.mp
        (ClassicalModalLogic.mem_ofNbhdFrame.mp
          (ClassicalModalLogic.normalK_le_ofNbhdFrame_toNbhd R₀ hneg)) (fun _ ↦ ∅) ()
      exact (ModalFormula.smSatisfies_neg.mp hval) (smSatisfies_dcfMinterm_toFormula.mpr hev)

/-- In variable-free degree-$1$ context $(0, 1)$, the CMM of `normalD` coincides with the singleton
atom minmatrix `E01Atom.D` from Figure 1. -/
theorem cmm_zero_one_normalD :
    cmm 0 1 normalD = ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm .D) := by
  refine le_antisymm ?_ ?_
  · rw [E01Atom.ofMinterm_equivE01Atom_symm .D]
    refine (mem_iff_cmm_le _).mp ?_
    rw [E01Atom.toFormula_D]
    exact normalD.mp (normalD.mp (normalD.prop_taut
      (ModalFormula.isPropTautology_iff.mpr fun vVar vBox vDia ↦ by
        simp; cases vDia .top <;> cases vDia .bot <;> simp)) top_dia_mem_normalD)
      (normalK_le_normalD bot_dia_neg_mem_normalK)
  · rw [ModalContextE.le_iff_toFinset_subset, ModalContextE.toFinset_ofMinterm,
      Finset.singleton_subset_iff, mem_toFinset_cmm_iff]
    let R₁ : SetRel Unit Unit := Set.univ
    have hD_le : normalD ≤ ClassicalModalLogic.ofNbhdFrame R₁.toNbhd := by
      rw [normalD_def, ClassicalModalLogic.extend_le_iff]
      rintro χ (hK | hD)
      · exact ClassicalModalLogic.normalK_le_ofNbhdFrame_toNbhd R₁ hK
      · rw [Set.mem_singleton_iff.mp hD, SetLike.mem_coe, ClassicalModalLogic.mem_ofNbhdFrame,
          ModalFormula.smValidOnFrame_iff]
        intro V ⟨⟩
        rw [ModalFormula.smSatisfies_dia, ModalFormula.smTruthSet_top, Set.compl_univ,
          SetRel.mem_toNbhd_iff]
        intro hsub
        exact Set.notMem_empty () (hsub (SetRel.mem_succ_iff.mpr (Set.mem_univ ((), ()))))
    intro hneg
    have hval := ModalFormula.smValidOnFrame_iff.mp
      (ClassicalModalLogic.mem_ofNbhdFrame.mp (hD_le hneg)) (fun _ ↦ ∅) ()
    exact (ModalFormula.smSatisfies_neg.mp hval)
      (smSatisfies_dcfMinterm_toFormula.mpr evalMinterm_univ_unit)

private def nonNormalDSepNbhd (_ : Fin 3) : Set (Set (Fin 3)) := {Set.univ, {0, 1}, {1, 2}}
private lemma nonNormalDSepNbhd_def (w : Fin 3) :
    nonNormalDSepNbhd w = {Set.univ, {0, 1}, {1, 2}} := rfl

private lemma logicOf_D_le_ofNbhdFrame_nonNormalDSepNbhd :
    (ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm .D)).logicOf 0 1 ≤
      ClassicalModalLogic.ofNbhdFrame nonNormalDSepNbhd := by
  rw [ModalContextE.logicOf_def, ClassicalModalLogic.extend_le_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, E01Atom.ofMinterm_equivE01Atom_symm .D,
    ← ModalContextE.mem_logic_iff_rep_mem _ (E01Atom.toFormula_inContext 0 0 .D),
    ClassicalModalLogic.mem_ofNbhdFrame, ModalFormula.smValidOnFrame_iff, E01Atom.toFormula_D]
  intro V w
  rw [ModalFormula.smSatisfies_and, ModalFormula.smSatisfies_dia, ModalFormula.smSatisfies_neg,
    ModalFormula.smSatisfies_dia, ModalFormula.smTruthSet_top, ModalFormula.smTruthSet_bot,
    Set.compl_univ, Set.compl_empty, nonNormalDSepNbhd_def]
  refine ⟨?_, by simp⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h ↦ Set.notMem_empty (0 : Fin 3) (h ▸ trivial),
    fun h ↦ Set.notMem_empty (0 : Fin 3) (h ▸ by simp),
    fun h ↦ Set.notMem_empty (1 : Fin 3) (h ▸ by simp)⟩

private lemma not_smValidOnFrame_normalKDistAx_nonNormalDSepNbhd :
    ¬ normalKDistAx.SmValidOnFrame nonNormalDSepNbhd := by
  rw [ModalFormula.smValidOnFrame_iff]
  intro hval
  let V : ℕ → Set (Fin 3) := fun n ↦ if n = 0 then {0, 1} else {1}
  have h₀ := hval V 0
  simp only [normalKDistAx, ModalFormula.smSatisfies_imp, ModalFormula.smSatisfies_box] at h₀
  have hts₀ : (ModalFormula.var 0 : ModalFormula ℕ).smTruthSet nonNormalDSepNbhd V = {0, 1} := rfl
  have hts₁ : (ModalFormula.var 1 : ModalFormula ℕ).smTruthSet nonNormalDSepNbhd V = {1} := rfl
  have htsImp : ((ModalFormula.var 0 : ModalFormula ℕ).imp (.var 1)).smTruthSet
      nonNormalDSepNbhd V = {1, 2} := by
    ext ⟨x, hx⟩
    rcases x with _ | _ | _ | x
    · simp [ModalFormula.imp_def, V]
    · simp [ModalFormula.imp_def, V]
    · simp [ModalFormula.imp_def, V]
    · omega
  have hmemImp : ((ModalFormula.var 0 : ModalFormula ℕ).imp (.var 1)).smTruthSet
      nonNormalDSepNbhd V ∈ nonNormalDSepNbhd 0 := by
    rw [htsImp, nonNormalDSepNbhd_def]; simp
  have hmem₀ : (ModalFormula.var 0 : ModalFormula ℕ).smTruthSet nonNormalDSepNbhd V ∈
      nonNormalDSepNbhd 0 := by
    rw [hts₀, nonNormalDSepNbhd_def]; simp
  have hmem₁ : (ModalFormula.var 1 : ModalFormula ℕ).smTruthSet nonNormalDSepNbhd V ∈
      nonNormalDSepNbhd 0 := (h₀ hmemImp) hmem₀
  rw [hts₁, nonNormalDSepNbhd_def] at hmem₁
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem₁
  rcases hmem₁ with hEq | hEq | hEq
  · have h : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := trivial
    rw [← hEq] at h; simp at h
  · have h : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
    rw [← hEq] at h; simp at h
  · have h : (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by simp
    rw [← hEq] at h; simp at h

/-- Strict context refinement in $\mathbf{E}[2, 1]$: `cmm 2 1 (ClassicalModalLogic.normalK ℕ)` is
strictly below the context-$(2, 1)$ CMM of Figure 1's $\mathbf{E}[0, 1]$ system $\mathbf{K}$. -/
theorem cmm_normalK_lt_cmm_fig1ContextK :
    cmm 2 1 (ClassicalModalLogic.normalK ℕ) < cmm 2 1 (fig1ContextK.logicOf 0 1) := by
  have hle_logic : fig1ContextK.logicOf 0 1 ≤ ClassicalModalLogic.normalK ℕ :=
    ModalContextE.logicOf_le_iff.mpr cmm_zero_one_normalK.le
  refine lt_of_le_of_ne (cmm_antitone 2 1 hle_logic) fun hEq ↦ ?_
  have hmem : normalKDistAx ∈ fig1ContextK.logicOf 0 1 :=
    (mem_iff_cmm_le normalKDistAx_inContext).mpr (hEq ▸ (mem_iff_cmm_le normalKDistAx_inContext).mp
      (ClassicalModalLogic.box_imp_dist_mem_normalK (.var 0) (.var 1)))
  have hD_le_K : ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm .D) ≤ fig1ContextK := by
    rw [ModalContextE.le_iff_toFinset_subset, ModalContextE.toFinset_ofMinterm, fig1ContextK_def,
      ModalContextE.toFinset_ofFinset, Finset.singleton_subset_iff]
    simp
  have hfig_le_D : fig1ContextK.logicOf 0 1 ≤
      (ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm .D)).logicOf 0 1 :=
    ModalContextE.logicOf_le_iff.mpr ((ModalContextE.cmm_logicOf_le _).trans hD_le_K)
  exact not_smValidOnFrame_normalKDistAx_nonNormalDSepNbhd
    (ClassicalModalLogic.mem_ofNbhdFrame.mp
      (logicOf_D_le_ofNbhdFrame_nonNormalDSepNbhd (hfig_le_D hmem)))

/-- Strict context refinement in $\mathbf{E}[2, 1]$: `cmm 2 1 normalD` is strictly below the
context-$(2, 1)$ CMM of Figure 1's $\mathbf{E}[0, 1]$ system $\mathbf{D}$. -/
theorem cmm_normalD_lt_cmm_logicOf_D :
    cmm 2 1 normalD <
      cmm 2 1 ((ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm .D)).logicOf 0 1) := by
  let LD := (ModalContextE.ofMinterm (DCFMinterm.equivE01Atom.symm .D)).logicOf 0 1
  have hle_logic : LD ≤ normalD :=
    ModalContextE.logicOf_le_iff.mpr cmm_zero_one_normalD.le
  refine lt_of_le_of_ne (cmm_antitone 2 1 hle_logic) fun hEq ↦ ?_
  have hmem : normalKDistAx ∈ LD :=
    (mem_iff_cmm_le normalKDistAx_inContext).mpr (hEq ▸ (mem_iff_cmm_le normalKDistAx_inContext).mp
      (normalK_le_normalD (ClassicalModalLogic.box_imp_dist_mem_normalK (.var 0) (.var 1))))
  exact not_smValidOnFrame_normalKDistAx_nonNormalDSepNbhd
    (ClassicalModalLogic.mem_ofNbhdFrame.mp (logicOf_D_le_ofNbhdFrame_nonNormalDSepNbhd hmem))

private def normalK5WorldRel (m₀ : DCFMinterm 2 0 → Bool) :
    SetRel (Option (DCFMinterm 2 0)) (Option (DCFMinterm 2 0)) :=
  {p | ∃ ε : DCFMinterm 2 0, p = (none, some ε) ∧ m₀ ε = true}

private def normalK5WorldVal (v₀ : Fin 2 → Bool) (k : ℕ) : Set (Option (DCFMinterm 2 0)) :=
  if hk : k < 2 then
    {w | match w with | none => v₀ ⟨k, hk⟩ = true | some ε => ε.vars ⟨k, hk⟩ = true}
  else ∅

private lemma evalMinterm_zero_normalK5World_some (v₀ : Fin 2 → Bool)
    (m₀ : DCFMinterm 2 0 → Bool) (ε : DCFMinterm 2 0) :
    evalMinterm (v := 2) 0 (normalK5WorldRel m₀).toNbhd (normalK5WorldVal v₀) (some ε) = ε := by
  refine DCFMinterm.ext_zero fun i ↦ ?_
  rw [Bool.eq_iff_iff, vars_evalMinterm_eq_true_iff]
  simp [normalK5WorldVal, i.isLt]

private lemma evalMinterm_one_normalK5World_none (v₀ : Fin 2 → Bool)
    (m₀ : DCFMinterm 2 0 → Bool) :
    evalMinterm (v := 2) 1 (normalK5WorldRel m₀).toNbhd (normalK5WorldVal v₀) none =
      DCFMinterm.mkSucc v₀ (fun Φ ↦ decide (∃ ε ∈ Φ, m₀ ε = true)) := by
  refine DCFMinterm.ext_succ (funext fun i ↦ ?_) (funext fun Φ ↦ ?_)
  · rw [DCFMinterm.vars_mkSucc, Bool.eq_iff_iff, vars_evalMinterm_eq_true_iff]
    simp [normalK5WorldVal, i.isLt]
  · rw [congr_fun (DCFMinterm.modals_mkSucc _ _) Φ, Bool.eq_iff_iff,
      modals_evalMinterm_eq_true_iff, decide_eq_true_iff, SetRel.mem_toNbhd_iff]
    refine ⟨fun hnot ↦ ?_, fun ⟨ε, hεΦ, hmε⟩ hsub ↦ ?_⟩
    · exact Classical.byContradiction fun hno ↦ hnot fun u hu ↦ by
        obtain ⟨ε, hpair, hmε⟩ := SetRel.mem_succ_iff.mp hu
        injection hpair with _ huEq; subst huEq
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, evalMinterm_zero_normalK5World_some]
        exact fun hεΦ ↦ hno ⟨ε, hεΦ, hmε⟩
    · have hmem : some ε ∈ (normalK5WorldRel m₀).succ none :=
        SetRel.mem_succ_iff.mpr ⟨ε, rfl, hmε⟩
      have hc := hsub hmem
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, evalMinterm_zero_normalK5World_some] at hc
      exact hc hεΦ

private lemma modals_eq_decide_exists_of_additivity {μ : DCFMinterm 2 1}
    (h₀ : μ.modals ∅ = false)
    (hU : ∀ Φ₁ Φ₂ : Finset (DCFMinterm 2 0),
      μ.modals (Φ₁ ∪ Φ₂) = (μ.modals Φ₁ || μ.modals Φ₂))
    (Φ : Finset (DCFMinterm 2 0)) :
    μ.modals Φ = decide (∃ ε ∈ Φ, μ.modals {ε} = true) := by
  classical
  induction Φ using Finset.induction_on with
  | empty => simp [h₀]
  | insert a s _ ih =>
    have hins : insert a s = ({a} : Finset (DCFMinterm 2 0)) ∪ s :=
      (Finset.singleton_union a s).symm
    rw [hins, hU, ih, ← hins]
    cases ha : μ.modals {a} <;> simp [ha]

/-- Characterization of the DCF minterms in `(cmm 2 1 (ClassicalModalLogic.normalK ℕ)).toFinset` by
$\Diamond\bot$-falsity and finite $\Diamond$-additivity across level-$0$ DCF minmatrices. -/
theorem mem_toFinset_cmm_normalK_two_one_iff {μ : DCFMinterm 2 1} :
    μ ∈ (cmm 2 1 (ClassicalModalLogic.normalK ℕ)).toFinset ↔
      μ.modals ∅ = false ∧
        ∀ Φ₁ Φ₂ : Finset (DCFMinterm 2 0),
          μ.modals (Φ₁ ∪ Φ₂) = (μ.modals Φ₁ || μ.modals Φ₂) := by
  refine ⟨fun hμ ↦ ⟨?_, fun Φ₁ Φ₂ ↦ ?_⟩, fun ⟨h₀, hU⟩ ↦ ?_⟩
  · have hθ₀ : InContext 2 1 (ModalFormula.bot : ModalFormula ℕ).dia.neg :=
      ((inContext_bot 2 0).dia).neg
    have hmem := ((mem_iff_cmm_le hθ₀).mp bot_dia_neg_mem_normalK) hμ
    rw [ModalContextE.toFinset_ofFormula, dcfOf_neg, dcfOf_dia_succ, dcfOf_bot] at hmem
    simpa using hmem
  · let θ : ModalFormula ℕ :=
      (dcfMinmatrixFormula (Φ₁ ∪ Φ₂)).dia.biff
        ((dcfMinmatrixFormula Φ₁).dia.or (dcfMinmatrixFormula Φ₂).dia)
    have hθ : InContext 2 1 θ :=
      ((dcfMinmatrixFormula_inContext (Φ₁ ∪ Φ₂)).dia).biff
        (((dcfMinmatrixFormula_inContext Φ₁).dia).or ((dcfMinmatrixFormula_inContext Φ₂).dia))
    have hθK : θ ∈ ClassicalModalLogic.normalK ℕ := by
      let K := ClassicalModalLogic.normalK ℕ
      have heqU : K.Equiv (dcfMinmatrixFormula (Φ₁ ∪ Φ₂))
          ((dcfMinmatrixFormula Φ₁).or (dcfMinmatrixFormula Φ₂)) :=
        ClassicalModalLogic.equiv_iff.mpr ((bot_le : (⊥ : ClassicalModalLogic ℕ) ≤ K)
          (ClassicalModalLogic.equiv_iff.mp (equiv_dcfMinmatrixFormula_union Φ₁ Φ₂).symm))
      exact heqU.dia.trans (dia_or_biff_mem_normalK _ _)
    have hmem := ((mem_iff_cmm_le hθ).mp hθK) hμ
    rw [ModalContextE.toFinset_ofFormula] at hmem
    simp only [θ, ModalFormula.biff_def, dcfOf_and, dcfOf_imp, dcfOf_or, dcfOf_dia_succ,
      dcfOf_dcfMinmatrixFormula, Finset.mem_inter, Finset.mem_union, Finset.mem_compl,
      Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h₁ : μ.modals Φ₁ <;> cases h₂ : μ.modals Φ₂ <;>
      cases h₁₂ : μ.modals (Φ₁ ∪ Φ₂) <;> simp_all
  · have hμEq : μ = evalMinterm (v := 2) 1 (normalK5WorldRel (fun ε ↦ μ.modals {ε})).toNbhd
        (normalK5WorldVal μ.vars) none := by
      rw [evalMinterm_one_normalK5World_none]
      exact DCFMinterm.ext_succ (DCFMinterm.vars_mkSucc _ _).symm
        (funext fun Φ ↦ (modals_eq_decide_exists_of_additivity h₀ hU Φ).trans
          (congr_fun (DCFMinterm.modals_mkSucc μ.vars
            (fun Ψ ↦ decide (∃ ε ∈ Ψ, μ.modals {ε} = true))) Φ).symm)
    rw [mem_toFinset_cmm_iff]
    intro hneg
    have hval := ModalFormula.smValidOnFrame_iff.mp
      (ClassicalModalLogic.mem_ofNbhdFrame.mp
        (ClassicalModalLogic.normalK_le_ofNbhdFrame_toNbhd
          (normalK5WorldRel (fun ε ↦ μ.modals {ε})) hneg))
      (normalK5WorldVal μ.vars) none
    exact (ModalFormula.smSatisfies_neg.mp hval)
      (smSatisfies_dcfMinterm_toFormula.mpr hμEq.symm)

/-- Canonical bijection between the DCF minterms of ${}_2^1\llbracket \mathbf{K} \rrbracket$ and
`(Fin 2 → Bool) × (DCFMinterm 2 0 → Bool)`, recording the $2$ propositional variable states and the
$4$ singleton modal factor states $\Diamond(p_0^{\pm} \land p_1^{\pm})$. -/
noncomputable def equivToFinsetCMMNormalKTwoOne :
    {μ // μ ∈ (cmm 2 1 (ClassicalModalLogic.normalK ℕ)).toFinset} ≃
      (Fin 2 → Bool) × (DCFMinterm 2 0 → Bool) where
  toFun μ := (μ.1.vars, fun ε ↦ μ.1.modals {ε})
  invFun p :=
    ⟨DCFMinterm.mkSucc p.1 (fun Φ ↦ decide (∃ ε ∈ Φ, p.2 ε = true)),
      mem_toFinset_cmm_normalK_two_one_iff.mpr ⟨by simp [DCFMinterm.modals_mkSucc], fun Φ₁ Φ₂ ↦ by
        simp only [DCFMinterm.modals_mkSucc]
        by_cases h₁ : ∃ ε ∈ Φ₁, p.2 ε = true <;> by_cases h₂ : ∃ ε ∈ Φ₂, p.2 ε = true
        · simp only [h₁, h₂, decide_true, Bool.or_self, decide_eq_true_eq, Finset.mem_union]
          obtain ⟨ε, hε, hp⟩ := h₁; exact ⟨ε, Or.inl hε, hp⟩
        · simp only [h₁, h₂, decide_true, decide_false, Bool.or_false, decide_eq_true_eq,
            Finset.mem_union]
          obtain ⟨ε, hε, hp⟩ := h₁; exact ⟨ε, Or.inl hε, hp⟩
        · simp only [h₁, h₂, decide_false, decide_true, Bool.false_or, decide_eq_true_eq,
            Finset.mem_union]
          obtain ⟨ε, hε, hp⟩ := h₂; exact ⟨ε, Or.inr hε, hp⟩
        · simp only [h₁, h₂, decide_false, Bool.or_self, decide_eq_false_iff_not]
          rintro ⟨ε, hε, hp⟩
          rcases Finset.mem_union.mp hε with hε₁ | hε₂
          · exact h₁ ⟨ε, hε₁, hp⟩
          · exact h₂ ⟨ε, hε₂, hp⟩⟩⟩
  left_inv μ := by
    obtain ⟨h₀, hU⟩ := mem_toFinset_cmm_normalK_two_one_iff.mp μ.2
    exact Subtype.ext (DCFMinterm.ext_succ (DCFMinterm.vars_mkSucc _ _)
      (funext fun Φ ↦ (congr_fun (DCFMinterm.modals_mkSucc _ _) Φ).trans
        (modals_eq_decide_exists_of_additivity h₀ hU Φ).symm))
  right_inv p := by
    rcases p with ⟨v₀, m₀⟩
    refine Prod.ext (DCFMinterm.vars_mkSucc _ _) (funext fun ε ↦ ?_)
    dsimp only
    rw [congr_fun (DCFMinterm.modals_mkSucc v₀ (fun Φ ↦ decide (∃ τ ∈ Φ, m₀ τ = true))) {ε}]
    cases hm : m₀ ε <;> simp [hm]

/-- Forward action of `equivToFinsetCMMNormalKTwoOne` extracts `(μ.vars, fun ε ↦ μ.modals {ε})`. -/
@[simp, grind =] theorem equivToFinsetCMMNormalKTwoOne_apply
    (μ : {μ // μ ∈ (cmm 2 1 (ClassicalModalLogic.normalK ℕ)).toFinset}) :
    equivToFinsetCMMNormalKTwoOne μ = (μ.1.vars, fun ε ↦ μ.1.modals {ε}) := by rfl

/-- The $\mathbf{E}[2, 1]$ characteristic minmatrix ${}_2^1\llbracket \mathbf{K} \rrbracket$ of the
minimal normal modal logic `ClassicalModalLogic.normalK ℕ` consists of $64$ DCF minterms. -/
theorem card_toFinset_cmm_normalK_two_one :
    (cmm 2 1 (ClassicalModalLogic.normalK ℕ)).toFinset.card = 64 := by
  rw [← Fintype.card_coe, Fintype.card_congr equivToFinsetCMMNormalKTwoOne, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, card_dcfMinterm_zero]
  rfl

end NormalKAndDInContextTwoOne

end Papers.arxiv_2103_12709

end
