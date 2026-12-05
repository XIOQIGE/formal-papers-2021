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

public import Papers.arxiv_2103_12709.PrimeOrbits
public import Papers.arxiv_2103_12709.ContextAutomorphisms
public import Papers.arxiv_2103_12709.LogicAutomorphisms
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Option

/-!
# Extended Uniform Replacements, Coatoms, Makinson's Theorem, and $\mathbf{K}$-Transforms

Extended level-$1$ uniform replacements ($2^{32}$ elements), the $31{,}104$-element prime
extended uniform replacement group with $16$-minterm balance and Soncodi's non-$\mathcal{R}(1)$
inverse pair $(\chi, \chi^{-1})$, the four $1$-world coatoms $\mathbf{W}_w, \mathbf{D}_d,
\mathbf{C}_c, \mathbf{V}_v$ with nonempty `Subsingleton` neighborhood-frame classification and
Lewis's $2$-world neighborhood counterexample, Makinson's theorem for consistent normal logics,
non-normality and pairwise distinctness of all $24$ transforms $\mathbf{K}_\varrho$, and
modified Kripke frame semantics for $\mathbf{K}_{\varrho_{18}}$, $\mathbf{K}_{\varrho_{12}}$,
and $\mathbf{K}_{\varrho_6}$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.ExtendedUR`,
  `Papers.arxiv_2103_12709.ExtendedUR.card_extendedUR`,
  `Papers.arxiv_2103_12709.ExtendedUR.isUnit_iff_bijective_pairMap`,
  `Papers.arxiv_2103_12709.ExtendedUR.unitsEquivSigma`,
  `Papers.arxiv_2103_12709.ExtendedUR.card_units`,
  `Papers.arxiv_2103_12709.ExtendedUR.card_units_eq`,
  `Papers.arxiv_2103_12709.ExtendedUR.card_filter_eta_units`,
  `Papers.arxiv_2103_12709.UniformReplacement.toExtendedUR`,
  `Papers.arxiv_2103_12709.PrimeUR.toExtendedURUnits`: the $2^{32}$-element monoid of
  extended level-$1$ uniform replacements, its $31{,}104$-element unit group with $16$-minterm
  balance, and canonical injective embeddings of $\mathcal{R}(1)$ and $\mathcal{R}_p(1)$.
- `Papers.arxiv_2103_12709.soncodiChi`,
  `Papers.arxiv_2103_12709.soncodiChiInv`,
  `Papers.arxiv_2103_12709.soncodiChi_mul_soncodiChiInv`,
  `Papers.arxiv_2103_12709.soncodiChiInv_mul_soncodiChi`,
  `Papers.arxiv_2103_12709.isUnit_soncodiChi`,
  `Papers.arxiv_2103_12709.soncodiChi_notMem_range_toExtendedUR`: Soncodi's explicit
  invertible extended uniform replacement pair $(\chi, \chi^{-1})$ outside $\mathcal{R}(1)$.
- `Papers.arxiv_2103_12709.logicWw`,
  `Papers.arxiv_2103_12709.logicDd`,
  `Papers.arxiv_2103_12709.logicCc`,
  `Papers.arxiv_2103_12709.logicVv`,
  `Papers.arxiv_2103_12709.oneWorldCoatom`,
  `Papers.arxiv_2103_12709.isCoatom_oneWorldCoatom`,
  `Papers.arxiv_2103_12709.oneWorldCoatom_injective`,
  `Papers.arxiv_2103_12709.orbit_logicVv_eq_four_coatoms`,
  `Papers.arxiv_2103_12709.ofNbhdFrame_mem_four_coatoms_of_subsingleton`,
  `Papers.arxiv_2103_12709.exists_isCoatom_notMem_four_coatoms`: the four distinct $1$-world
  coatoms forming a single $\mathcal{R}_p(1)$-orbit, exact classification of nonempty
  `Subsingleton` neighborhood-frame logics, and existence of a fifth coatom via `lewisNbhd`.
- `Papers.arxiv_2103_12709.IsNormal`,
  `Papers.arxiv_2103_12709.isNormal_iff_normalK_le`,
  `Papers.arxiv_2103_12709.makinson_normal_le_logicDd_or_logicVv`,
  `Papers.arxiv_2103_12709.setOf_normalK_le_and_isCoatom`,
  `Papers.arxiv_2103_12709.not_isNormal_mapLogic_normalK`,
  `Papers.arxiv_2103_12709.mapLogic_normalK_injective`: normality of classical modal logics,
  Makinson's theorem classifying the normal coatoms as $\{\mathbf{D}_d, \mathbf{V}_v\}$, and
  non-normality and pairwise distinctness of all $24$ prime transforms $\mathbf{K}_\varrho$.
- `Papers.arxiv_2103_12709.SatisfiesSwapDiaBox`,
  `Papers.arxiv_2103_12709.SatisfiesNegTargetDia`,
  `Papers.arxiv_2103_12709.SatisfiesNegModalityDia`,
  `Papers.arxiv_2103_12709.mem_mapLogic_table2PrimeUR_18_ofNbhdFrame_toNbhd_iff`,
  `Papers.arxiv_2103_12709.mem_mapLogic_table2PrimeUR_12_ofNbhdFrame_toNbhd_iff`,
  `Papers.arxiv_2103_12709.mem_mapLogic_table2PrimeUR_6_ofNbhdFrame_toNbhd_iff`: modified
  Kripke frame semantics characterizing the $\varrho_{18}$-, $\varrho_{12}$-, and
  $\varrho_6$-transforms of relational frame logics.

## Source correspondence

Formalizes Section 6 (`\section{Final Remarks}`, lines 1807–1876; note that exhaustion of
invertible level-$1$ uniform replacements on lines 1807–1813 is proved upstream as
`UniformReplacement.setOf_isUnit_eq_range_table2UR` in `PrimeURTables.lean`, and
$|\mathrm{Aut}(\mathbf{E}\llbracket 0, 1 \rrbracket)| = 24$ on line 1834 is proved as
`card_contextCMM_zero_one_orderIso` in `LatticeAutomorphisms.lean`) of Adrian Soncodi,
*Automorphisms of the Lattice of Classical Modal Logics*, *Studia Logica* 104 (2015),
`ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`):
- Extended uniform replacements, group order $24 \cdot 2^4 \cdot 3^4 = 31{,}104$, $16$-minterm
  balance, and $(\chi, \chi^{-1})$ (lines 1815–1837): `ExtendedUR`,
  `ExtendedUR.card_extendedUR`, `ExtendedUR.card_units`, `ExtendedUR.card_units_eq`,
  `ExtendedUR.card_filter_eta_units`, `soncodiChi`, `soncodiChiInv`,
  `soncodiChi_mul_soncodiChiInv`, `soncodiChiInv_mul_soncodiChi`,
  `soncodiChi_notMem_range_toExtendedUR`.
- Four $1$-world coatoms $\mathbf{W}_w, \mathbf{D}_d, \mathbf{C}_c, \mathbf{V}_v$ and
  Makinson's theorem (lines 1846–1852): `logicWw`, `logicDd`, `logicCc`, `logicVv`,
  `isCoatom_oneWorldCoatom`, `oneWorldCoatom_injective`, `orbit_logicVv_eq_four_coatoms`,
  `ofNbhdFrame_mem_four_coatoms_of_subsingleton`, `makinson_normal_le_logicDd_or_logicVv`,
  `setOf_normalK_le_and_isCoatom`.
- Distinctness and non-normality of non-identity $\mathbf{K}_\varrho$ transforms (lines
  1854–1859): `IsNormal`, `not_isNormal_mapLogic_normalK`, `mapLogic_normalK_injective`.
- Modified Kripke frame semantics for $\mathbf{K}_\varrho$ and extensions (lines 1863–1876):
  `SatisfiesSwapDiaBox`, `SatisfiesNegTargetDia`, `SatisfiesNegModalityDia`,
  `mem_mapLogic_table2PrimeUR_18_ofNbhdFrame_toNbhd_iff`,
  `mem_mapLogic_table2PrimeUR_12_ofNbhdFrame_toNbhd_iff`,
  `mem_mapLogic_table2PrimeUR_6_ofNbhdFrame_toNbhd_iff`.

## Formalization Notes

Two informal concluding remarks in Section 6 require mathematical qualification (documented in
`README.md#formalization-notes`):
1. **Coatoms of $\mathrm{CExt}\mathbf{E}$ vs. $1$-world coatoms (`ModLogicE-arx-3.tex` lines
   1846–1852)**: `logicWw`, `logicDd`, `logicCc`, and `logicVv` are four distinct coatoms of
   `ClassicalModalLogic ℕ` forming a single $\mathcal{R}_p(1)$-orbit, and they exhaust the
   logics of all nonempty `Subsingleton` neighborhood frames
   (`ofNbhdFrame_mem_four_coatoms_of_subsingleton`), whereas Lewis's $2$-world neighborhood
   frame `lewisNbhd` yields a coatom outside `{logicWw, logicDd, logicCc, logicVv}`
   (`exists_isCoatom_notMem_four_coatoms`).
2. **Table 2 index in modified Kripke semantics (`ModLogicE-arx-3.tex` lines 1867–1870)**:
   under $\varrho_6(e) = {!}\Diamond e$, $\Diamond\bot \in \mathbf{K}_{\varrho_6}$
   (`bot_dia_mem_mapLogic_table2PrimeUR_6_normalK`), which fails on the empty Kripke frame
   under the negated-target witness clause (`not_satisfiesNegTargetDia_empty_bot_dia`). The
   negated-target witness clause characterizes $\varrho_{12}(e) = \Diamond{!}e$
   (`mem_mapLogic_table2PrimeUR_12_ofNbhdFrame_toNbhd_iff`), while $\varrho_6(e) = {!}\Diamond e$
   is characterized by the negated-modality clause
   (`mem_mapLogic_table2PrimeUR_6_ofNbhdFrame_toNbhd_iff`).
-/

public section
namespace Papers.arxiv_2103_12709
open ModalLogic

/-- An *extended level-$1$ uniform replacement*
$\chi(e) = \eta(e, \Diamond\top, \Diamond e, \Diamond\neg e, \Diamond\bot)$. -/
@[ext] structure ExtendedUR : Type where
  /-- Five-argument Boolean truth table $\eta(a, d_1, b, c, d_0)$. -/
  eta : Bool → Bool → Bool → Bool → Bool → Bool

namespace ExtendedUR
/-- Default extended uniform replacement $\chi_0(e) = \Diamond e$. -/
instance instInhabited : Inhabited ExtendedUR := ⟨⟨fun _ _ b _ _ ↦ b⟩⟩
/-- Canonical bijection between `ExtendedUR` and Boolean functions on `Bool^5`. -/
def equivBool5Fun : ExtendedUR ≃ ((Bool × Bool × Bool × Bool × Bool) → Bool) :=
  ⟨fun χ t ↦ χ.eta t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2,
   fun f ↦ ⟨fun a d₁ b c d₀ ↦ f (a, d₁, b, c, d₀)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equivBool5Fun_apply (χ : ExtendedUR)
    (t : Bool × Bool × Bool × Bool × Bool) :
    equivBool5Fun χ t = χ.eta t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by rfl
/-- Decidable equality on `ExtendedUR` over $\mathrm{Bool}^5$. -/
instance instDecidableEq : DecidableEq ExtendedUR := fun χ₁ χ₂ ↦
  decidable_of_iff (equivBool5Fun χ₁ = equivBool5Fun χ₂) equivBool5Fun.injective.eq_iff
/-- Finite enumeration instance on `ExtendedUR`. -/
instance instFintype : Fintype ExtendedUR := Fintype.ofEquiv _ equivBool5Fun.symm
/-- There are $2^{32}$ extended level-$1$ uniform replacements. -/
theorem card_extendedUR : Fintype.card ExtendedUR = 2 ^ 32 := by
  rw [Fintype.card_congr equivBool5Fun, Fintype.card_fun]; simp [Fintype.card_prod]
private def phi (χ : ExtendedUR) (p q : Bool × Bool) : Bool × Bool :=
  (χ.eta true p.1 q.1 q.2 p.2, χ.eta false p.1 q.2 q.1 p.2)
private def equivPhi : ExtendedUR ≃ ((Bool × Bool) → (Bool × Bool) → (Bool × Bool)) :=
  ⟨phi, fun f ↦ ⟨fun a d₁ b c d₀ ↦ if a then (f (d₁, d₀) (b, c)).1 else (f (d₁, d₀) (c, b)).2⟩,
   fun χ ↦ by ext a _ _ _ _; cases a <;> rfl,
   fun _ ↦ funext fun ⟨_, _⟩ ↦ funext fun ⟨_, _⟩ ↦ rfl⟩
@[simp] private theorem phi_symm (f : (Bool × Bool) → (Bool × Bool) → (Bool × Bool)) :
    (equivPhi.symm f).phi = f := equivPhi.apply_symm_apply f
/-- Induced state-pair map $F_\chi(p, q) = (\phi_\chi(p, p), \phi_\chi(p, q))$. -/
def pairMap (χ : ExtendedUR) : (Bool × Bool) × (Bool × Bool) → (Bool × Bool) × (Bool × Bool) :=
  fun pq ↦ (χ.phi pq.1 pq.1, χ.phi pq.1 pq.2)
lemma pairMap_def (χ : ExtendedUR) : χ.pairMap = fun pq ↦
    ((χ.eta true pq.1.1 pq.1.1 pq.1.2 pq.1.2, χ.eta false pq.1.1 pq.1.2 pq.1.1 pq.1.2),
     (χ.eta true pq.1.1 pq.2.1 pq.2.2 pq.1.2, χ.eta false pq.1.1 pq.2.2 pq.2.1 pq.1.2)) := by rfl
@[simp, grind =] theorem pairMap_apply (χ : ExtendedUR) (p q : Bool × Bool) : χ.pairMap (p, q) =
    ((χ.eta true p.1 p.1 p.2 p.2, χ.eta false p.1 p.2 p.1 p.2),
     (χ.eta true p.1 q.1 q.2 p.2, χ.eta false p.1 q.2 q.1 p.2)) := by rfl
/-- An extended uniform replacement `χ` is uniquely determined by its state-pair map
`χ.pairMap`. -/
theorem pairMap_injective : Function.Injective pairMap := fun _ _ h ↦
  equivPhi.injective <| funext fun p ↦ funext fun q ↦ congrArg Prod.snd (congrFun h (p, q))

/-- Identity extended uniform replacement $1(e) = \Diamond e$. -/
instance instOne : One ExtendedUR := ⟨⟨fun _ _ b _ _ ↦ b⟩⟩
lemma one_def : (1 : ExtendedUR) = ⟨fun _ _ b _ _ ↦ b⟩ := by rfl
@[simp, grind =] theorem eta_one (a d₁ b c d₀ : Bool) : (1 : ExtendedUR).eta a d₁ b c d₀ = b :=
  by rfl
/-- Right-replacement composition $\chi_1 \cdot \chi_2$ representing $(\chi_1(e)) * \chi_2$. -/
instance instMul : Mul ExtendedUR := ⟨fun χ₁ χ₂ ↦ ⟨fun a d₁ b c d₀ ↦
  χ₁.eta a (χ₂.eta true d₁ d₁ d₀ d₀) (χ₂.eta a d₁ b c d₀)
    (χ₂.eta (!a) d₁ c b d₀) (χ₂.eta false d₁ d₀ d₁ d₀)⟩⟩
lemma mul_def (χ₁ χ₂ : ExtendedUR) : χ₁ * χ₂ = ⟨fun a d₁ b c d₀ ↦
    χ₁.eta a (χ₂.eta true d₁ d₁ d₀ d₀) (χ₂.eta a d₁ b c d₀)
      (χ₂.eta (!a) d₁ c b d₀) (χ₂.eta false d₁ d₀ d₁ d₀)⟩ := by rfl
@[simp, grind =] theorem eta_mul (χ₁ χ₂ : ExtendedUR) (a d₁ b c d₀ : Bool) :
    (χ₁ * χ₂).eta a d₁ b c d₀ = χ₁.eta a (χ₂.eta true d₁ d₁ d₀ d₀) (χ₂.eta a d₁ b c d₀)
      (χ₂.eta (!a) d₁ c b d₀) (χ₂.eta false d₁ d₀ d₁ d₀) := by rfl
/-- The identity extended uniform replacement induces the identity state-pair map. -/
@[simp, grind =] theorem pairMap_one : (1 : ExtendedUR).pairMap = id :=
  funext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
/-- Multiplication in `ExtendedUR` corresponds to composition of state-pair maps. -/
@[simp, grind =] theorem pairMap_mul (χ₁ χ₂ : ExtendedUR) :
    (χ₁ * χ₂).pairMap = χ₁.pairMap ∘ χ₂.pairMap := funext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
/-- Monoid structure on `ExtendedUR`. -/
instance instMonoid : Monoid ExtendedUR where
  one_mul _ := rfl; mul_one _ := rfl
  mul_assoc _ _ _ := pairMap_injective <| by simp [Function.comp_assoc]

private lemma mul_phi_eq {χ₁ χ₂ : ExtendedUR} (h : χ₁ * χ₂ = 1) (p q : Bool × Bool) :
    χ₁.phi (χ₂.phi p p) (χ₂.phi p p) = p ∧ χ₁.phi (χ₂.phi p p) (χ₂.phi p q) = q :=
  Prod.mk.inj <| congrFun (show χ₁.pairMap ∘ χ₂.pairMap = id by
    rw [← pairMap_mul, h, pairMap_one]) (p, q)
private lemma fixedPerms_ext {s₁ s₂ : Σ π : Equiv.Perm (Bool × Bool),
    ∀ p : Bool × Bool, {ψ : Equiv.Perm (Bool × Bool) // ψ p = π p}}
    (hπ : s₁.1 = s₂.1) (hψ : ∀ p q : Bool × Bool, (s₁.2 p).val q = (s₂.2 p).val q) : s₁ = s₂ := by
  rcases s₁ with ⟨π₁, _⟩; rcases s₂ with ⟨_, _⟩; cases hπ
  exact congrArg (Sigma.mk π₁) (funext fun p ↦ Subtype.ext (Equiv.ext (hψ p)))
private def unitsEquivFixedPerms : ExtendedURˣ ≃ Σ π : Equiv.Perm (Bool × Bool),
    ∀ p : Bool × Bool, {ψ : Equiv.Perm (Bool × Bool) // ψ p = π p} where
  toFun u := ⟨⟨fun p ↦ u.val.phi p p, fun p ↦ u⁻¹.val.phi p p,
      fun p ↦ (mul_phi_eq u.inv_val p p).1, fun p ↦ (mul_phi_eq u.val_inv p p).1⟩,
    fun p ↦ ⟨⟨u.val.phi p, u⁻¹.val.phi (u.val.phi p p), fun q ↦ (mul_phi_eq u.inv_val p q).2,
      fun q' ↦ by have h := (mul_phi_eq u.val_inv (u.val.phi p p) q').2
                  rwa [(mul_phi_eq u.inv_val p p).1] at h⟩, rfl⟩⟩
  invFun s :=
    let f (p q : Bool × Bool) := (s.2 p).val q
    let g (p' q' : Bool × Bool) := (s.2 (s.1.symm p')).val.symm q'
    ⟨equivPhi.symm f, equivPhi.symm g, by
      apply pairMap_injective; rw [pairMap_mul, pairMap_one]; funext ⟨p', q'⟩
      have h1 := ((s.2 (s.1.symm p')).2).trans (s.1.apply_symm_apply p')
      have hp : g p' p' = s.1.symm p' := (s.2 _).val.symm_apply_eq.mpr h1.symm
      simp [pairMap, g, f, hp, h1],
     by apply pairMap_injective; rw [pairMap_mul, pairMap_one]; funext ⟨p, q⟩
        have hψ : (s.2 (s.1.symm (s.1 p))).val = (s.2 p).val :=
          congrArg (fun x ↦ (s.2 x).val) (s.1.symm_apply_apply p)
        have hp' : (s.2 p).val.symm (s.1 p) = p := (s.2 p).val.symm_apply_eq.mpr (s.2 p).2.symm
        simp [pairMap, f, g, (s.2 p).2, hψ, hp']⟩
  left_inv u := Units.ext (equivPhi.symm_apply_apply u.val)
  right_inv s := fixedPerms_ext (Equiv.ext fun p ↦ by
      change (equivPhi.symm fun p q ↦ (s.2 p).val q).phi p p = s.1 p; simp [(s.2 p).2])
    (fun p q ↦ by change (equivPhi.symm fun p q ↦ (s.2 p).val q).phi p q = _; simp)
/-- An extended uniform replacement `χ` is invertible in `ExtendedUR` if and only if its
induced state-pair map `χ.pairMap` is bijective. -/
theorem isUnit_iff_bijective_pairMap {χ : ExtendedUR} :
    IsUnit χ ↔ Function.Bijective χ.pairMap := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ Function.bijective_iff_has_inverse.mpr ⟨u⁻¹.val.pairMap,
    fun ⟨p, q⟩ ↦ Prod.ext (mul_phi_eq u.inv_val p q).1 (mul_phi_eq u.inv_val p q).2,
    fun ⟨p, q⟩ ↦ Prod.ext (mul_phi_eq u.val_inv p q).1 (mul_phi_eq u.val_inv p q).2⟩,
    fun hbij ↦ ?_⟩
  have hd : Function.Bijective (fun p ↦ χ.phi p p) := Finite.injective_iff_bijective.mp
    fun _ _ hE ↦ (Prod.mk.inj (hbij.1 (Prod.ext hE hE))).1
  have hf (p : Bool × Bool) : Function.Bijective (χ.phi p) := Finite.injective_iff_bijective.mp
    fun q₁ q₂ hE ↦ (Prod.mk.inj (@hbij.1 (p, q₁) (p, q₂) (Prod.ext rfl hE))).2
  let u := unitsEquivFixedPerms.symm ⟨.ofBijective _ hd, fun p ↦ ⟨.ofBijective _ (hf p), rfl⟩⟩
  exact (equivPhi.symm_apply_apply χ : u.val = χ) ▸ u.isUnit
/-- Decomposition of `ExtendedURˣ` into base permutation and off-diagonal bijections. -/
def unitsEquivSigma : ExtendedURˣ ≃ Σ π : Equiv.Perm (Bool × Bool),
    ∀ p : Bool × Bool, {q : Bool × Bool // q ≠ p} ≃ {q' : Bool × Bool // q' ≠ π p} :=
  unitsEquivFixedPerms.trans <| Equiv.sigmaCongrRight fun π ↦ Equiv.piCongrRight fun p ↦
    (Equiv.subtypeEquiv ((Equiv.optionSubtypeNe p).symm.equivCongr (Equiv.refl (Bool × Bool)))
      fun ψ ↦ by simp [Equiv.equivCongr]).trans (Equiv.optionSubtype (π p))
/-- Finite enumeration of the prime extended uniform replacement group `ExtendedURˣ`. -/
noncomputable instance instFintypeUnits : Fintype ExtendedURˣ := .ofEquiv _ unitsEquivSigma.symm
/-- The group `ExtendedURˣ` of prime extended uniform replacements has cardinality
$24 \cdot 2^4 \cdot 3^4$. -/
theorem card_units : Fintype.card ExtendedURˣ = 24 * 2 ^ 4 * 3 ^ 4 := by
  have hc (p : Bool × Bool) : Fintype.card {q : Bool × Bool // q ≠ p} = 3 := by
    rcases p with ⟨_ | _, _ | _⟩ <;> decide
  have hf (π : Equiv.Perm (Bool × Bool)) (p : Bool × Bool) :
      Fintype.card ({q : Bool × Bool // q ≠ p} ≃ {q' : Bool × Bool // q' ≠ π p}) = 6 := by
    rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq (hc p))
      (Fintype.equivFinOfCardEq (hc (π p)))), Fintype.card_perm, Fintype.card_fin]; rfl
  have hp (π : Equiv.Perm (Bool × Bool)) : Fintype.card
      (∀ p : Bool × Bool, {q : Bool × Bool // q ≠ p} ≃ {q' : Bool × Bool // q' ≠ π p}) = 6 ^ 4 :=
    by rw [Fintype.card_pi]; simp [hf π, Fintype.card_prod]
  have hperm : Fintype.card (Equiv.Perm (Bool × Bool)) = 24 := by
    rw [← Fintype.card_congr PrimeUR.mulEquivPermBoolProd.toEquiv, PrimeUR.card_primeUR]
  rw [Fintype.card_congr unitsEquivSigma, Fintype.card_sigma]; simp [hp, hperm]
/-- The group `ExtendedURˣ` of prime extended uniform replacements has $31{,}104$ elements. -/
theorem card_units_eq : Fintype.card ExtendedURˣ = 31104 := card_units
/-- Every prime extended uniform replacement `χ : ExtendedURˣ` evaluates to `true` on
precisely $16$ of the $32$ five-argument Boolean truth-table rows. -/
theorem card_filter_eta_units (χ : ExtendedURˣ) :
    (Finset.univ.filter fun t : Bool × Bool × Bool × Bool × Bool ↦
      χ.val.eta t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).card = 16 := by
  let ψ := (unitsEquivFixedPerms χ).2
  let e : (Bool × Bool × Bool × Bool × Bool) ≃ Bool × (Bool × Bool) × (Bool × Bool) :=
    ⟨fun ⟨a, d₁, b, c, d₀⟩ ↦ (a, (d₁, d₀), (ψ (d₁, d₀)).val (if a then (b, c) else (c, b))),
     fun ⟨a, ⟨d₁, d₀⟩, r⟩ ↦ let q := (ψ (d₁, d₀)).val.symm r
       if a then (true, d₁, q.1, q.2, d₀) else (false, d₁, q.2, q.1, d₀),
     fun ⟨a, _, _, _, _⟩ ↦ by cases a <;> simp, fun ⟨a, ⟨_, _⟩, _⟩ ↦ by cases a <;> simp⟩
  let q : Bool × (Bool × Bool) × (Bool × Bool) → Prop :=
    fun x ↦ (if x.1 then x.2.2.1 else x.2.2.2) = true
  have hp (t : Bool × Bool × Bool × Bool × Bool) :
      (χ.val.eta t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) ↔ q (e t) := by
    rcases t with ⟨_ | _, _, _, _, _⟩ <;> rfl
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquiv e hp), Fintype.card_subtype]
  decide
end ExtendedUR

namespace UniformReplacement
/-- Canonical injective monoid homomorphism $\mathcal{R}(1) \to^* \mathrm{ExtendedUR}$. -/
def toExtendedUR : UniformReplacement →* ExtendedUR :=
  { toFun := fun ρ ↦ ⟨fun a _ b c _ ↦ ρ.eta a b c⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
lemma toExtendedUR_def (ρ : UniformReplacement) :
    ρ.toExtendedUR = ⟨fun a _ b c _ ↦ ρ.eta a b c⟩ := by rfl
@[simp, grind =] theorem eta_toExtendedUR (ρ : UniformReplacement) (a d₁ b c d₀ : Bool) :
    ρ.toExtendedUR.eta a d₁ b c d₀ = ρ.eta a b c := by rfl
/-- The canonical monoid homomorphism `UniformReplacement.toExtendedUR` is injective. -/
theorem toExtendedUR_injective : Function.Injective toExtendedUR := fun _ _ h ↦
  UniformReplacement.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ by
    simpa using congrArg (fun χ ↦ χ.eta a true b c false) h
end UniformReplacement
namespace PrimeUR
/-- Canonical injective group homomorphism $\mathcal{R}_p(1) \to^* \mathrm{ExtendedUR}^\times$. -/
def toExtendedURUnits : PrimeUR →* ExtendedURˣ := Units.map UniformReplacement.toExtendedUR
@[simp, grind =] theorem val_toExtendedURUnits (ϱ : PrimeUR) :
    (ϱ.toExtendedURUnits).val = ϱ.val.toExtendedUR := by rfl
/-- The canonical group homomorphism `PrimeUR.toExtendedURUnits` is injective. -/
theorem toExtendedURUnits_injective : Function.Injective toExtendedURUnits :=
  Units.map_injective UniformReplacement.toExtendedUR_injective
end PrimeUR

/-- Soncodi's explicit non-$\mathcal{R}(1)$ prime extended uniform replacement $\chi$. -/
def soncodiChi : ExtendedUR :=
  ⟨fun a d₁ b c d₀ ↦ (!(!d₁ || (a || (b == (!d₀ || c))))) || (b && (!d₁ || a))⟩
lemma soncodiChi_def : soncodiChi =
    ⟨fun a d₁ b c d₀ ↦ (!(!d₁ || (a || (b == (!d₀ || c))))) || (b && (!d₁ || a))⟩ := by rfl
@[simp, grind =] theorem eta_soncodiChi (a d₁ b c d₀ : Bool) : soncodiChi.eta a d₁ b c d₀ =
    ((!(!d₁ || (a || (b == (!d₀ || c))))) || (b && (!d₁ || a))) := by rfl
/-- Explicit multiplicative inverse $\chi^{-1}$ of `soncodiChi` in `ExtendedUR`. -/
def soncodiChiInv : ExtendedUR :=
  ⟨fun a d₁ b c d₀ ↦ (!(!d₁ || (a || (b == (d₀ || c))))) || (b && (!d₁ || a))⟩
lemma soncodiChiInv_def : soncodiChiInv =
    ⟨fun a d₁ b c d₀ ↦ (!(!d₁ || (a || (b == (d₀ || c))))) || (b && (!d₁ || a))⟩ := by rfl
@[simp, grind =] theorem eta_soncodiChiInv (a d₁ b c d₀ : Bool) : soncodiChiInv.eta a d₁ b c d₀ =
    ((!(!d₁ || (a || (b == (d₀ || c))))) || (b && (!d₁ || a))) := by rfl
/-- Right inverse identity `soncodiChi * soncodiChiInv = 1` in `ExtendedUR`. -/
theorem soncodiChi_mul_soncodiChiInv : soncodiChi * soncodiChiInv = 1 := by
  ext a d₁ b c d₀; rw [ExtendedUR.eta_mul, ExtendedUR.eta_one]; revert a d₁ b c d₀; decide
/-- Left inverse identity `soncodiChiInv * soncodiChi = 1` in `ExtendedUR`. -/
theorem soncodiChiInv_mul_soncodiChi : soncodiChiInv * soncodiChi = 1 := by
  ext a d₁ b c d₀; rw [ExtendedUR.eta_mul, ExtendedUR.eta_one]; revert a d₁ b c d₀; decide
/-- Soncodi's extended uniform replacement `soncodiChi` is a unit in `ExtendedUR`. -/
theorem isUnit_soncodiChi : IsUnit soncodiChi :=
  ⟨⟨soncodiChi, soncodiChiInv, soncodiChi_mul_soncodiChiInv, soncodiChiInv_mul_soncodiChi⟩, rfl⟩
/-- Soncodi's unit `soncodiChi` does not lie in the image of ordinary level-$1$ uniform
replacements `UniformReplacement.toExtendedUR`. -/
theorem soncodiChi_notMem_range_toExtendedUR :
    soncodiChi ∉ Set.range UniformReplacement.toExtendedUR := fun ⟨ρ, hρ⟩ ↦ by
  have h₁ : ρ.eta false false false = false := by
    simpa using congrArg (fun χ ↦ χ.eta false true false false true) hρ
  have h₂ : ρ.eta false false false = true := by
    simpa using congrArg (fun χ ↦ χ.eta false true false false false) hρ
  exact Bool.false_ne_true (h₁.symm.trans h₂)
/-- The five-argument truth table of `soncodiChi` evaluates to `true` on $16$ of its $32$
rows. -/
theorem card_filter_eta_soncodiChi :
    (Finset.univ.filter fun t : Bool × Bool × Bool × Bool × Bool ↦
      soncodiChi.eta t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).card = 16 := by decide

section CoatomsAndTransforms
universe u w
variable {K : Type u} {W : Type w}
private lemma mp₁ {L : ClassicalModalLogic K} {α β : ModalFormula K} (hα : α ∈ L)
    (ht : (α.imp β).IsPropTautology) : β ∈ L := L.mp (L.prop_taut ht) hα
private lemma mp₂ {L : ClassicalModalLogic K} {α₁ α₂ β : ModalFormula K} (h₁ : α₁ ∈ L)
    (h₂ : α₂ ∈ L) (ht : (α₁.imp (α₂.imp β)).IsPropTautology) : β ∈ L :=
  L.mp (L.mp (L.prop_taut ht) h₁) h₂
private lemma mp₃ {L : ClassicalModalLogic K} {α₁ α₂ α₃ β : ModalFormula K} (h₁ : α₁ ∈ L)
    (h₂ : α₂ ∈ L) (h₃ : α₃ ∈ L) (ht : (α₁.imp (α₂.imp (α₃.imp β))).IsPropTautology) : β ∈ L :=
  L.mp (L.mp (L.mp (L.prop_taut ht) h₁) h₂) h₃
private lemma equiv_top_of_mem {L : ClassicalModalLogic K} {φ : ModalFormula K} (h : φ ∈ L) :
    L.Equiv φ .top := ClassicalModalLogic.equiv_iff.mpr <| mp₁ h (by grind)
private lemma equiv_bot_of_neg {L : ClassicalModalLogic K} {φ : ModalFormula K} (h : φ.neg ∈ L) :
    L.Equiv φ .bot := ClassicalModalLogic.equiv_iff.mpr <| mp₁ h (by grind)
private lemma extend_singleton_congr {α β : ModalFormula K}
    (h : (⊥ : ClassicalModalLogic K).Equiv α β) :
    ClassicalModalLogic.extend {α} = ClassicalModalLogic.extend {β} :=
  le_antisymm (ClassicalModalLogic.extend_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
      (equiv_of_bot h _).mpr <| ClassicalModalLogic.subset_extend _ <| Set.mem_singleton _)
    (ClassicalModalLogic.extend_le_iff.mpr <| Set.singleton_subset_iff.mpr <|
      (equiv_of_bot h _).mp <| ClassicalModalLogic.subset_extend _ <| Set.mem_singleton _)

/-- Logic $\mathbf{W}_w = \mathbf{E} \oplus \{\Diamond p_0\}$. -/
def logicWw : ClassicalModalLogic ℕ := ClassicalModalLogic.extend {(ModalFormula.var 0).dia}
lemma logicWw_def : logicWw = ClassicalModalLogic.extend {(ModalFormula.var 0).dia} := by rfl
/-- Logic $\mathbf{D}_d = \mathbf{E} \oplus \{\Diamond p_0 \leftrightarrow p_0\}$. -/
def logicDd : ClassicalModalLogic ℕ := .extend {((ModalFormula.var 0).dia).biff (.var 0)}
lemma logicDd_def : logicDd = .extend {((ModalFormula.var 0).dia).biff (.var 0)} := by rfl
/-- Logic $\mathbf{C}_c = \mathbf{E} \oplus \{\Diamond p_0 \leftrightarrow \neg p_0\}$. -/
def logicCc : ClassicalModalLogic ℕ :=
  .extend {((ModalFormula.var 0).dia).biff (ModalFormula.var 0).neg}
lemma logicCc_def : logicCc = .extend {((ModalFormula.var 0).dia).biff (ModalFormula.var 0).neg} :=
  by rfl
/-- Logic $\mathbf{V}_v = \mathbf{E} \oplus \{\neg\Diamond p_0\}$. -/
def logicVv : ClassicalModalLogic ℕ := ClassicalModalLogic.extend {((ModalFormula.var 0).dia).neg}
lemma logicVv_def : logicVv = .extend {((ModalFormula.var 0).dia).neg} := by rfl
/-- Definitional agreement between `logicVv` ($\mathbf{E} \oplus \{\neg\Diamond p_0\}$) and
`verum`. -/
theorem logicVv_eq_verum : logicVv = verum := logicVv_def.trans verum_def.symm

private def collapseDiaToBot : ModalFormula K → ModalFormula K
  | .var k => .var k | .top => .top | .bot => .bot | .neg φ => (collapseDiaToBot φ).neg
  | .and φ ψ => (collapseDiaToBot φ).and (collapseDiaToBot ψ)
  | .or φ ψ => (collapseDiaToBot φ).or (collapseDiaToBot ψ)
  | .dia _ => .bot | .box _ => ModalFormula.bot.neg
private lemma equiv_logicVv_collapseDiaToBot (φ : ModalFormula ℕ) :
    logicVv.Equiv φ (collapseDiaToBot φ) := by
  have hnd (ψ : ModalFormula ℕ) : ψ.dia.neg ∈ logicVv :=
    logicVv.subst (fun _ ↦ ψ) (φ := (ModalFormula.var 0).dia.neg)
      (by rw [logicVv_def]; exact ClassicalModalLogic.subset_extend _ (Set.mem_singleton _))
  induction φ with
  | var _ | top | bot => exact ClassicalModalLogic.Equiv.refl logicVv _
  | and _ _ ih₁ ih₂ => exact ih₁.and ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.or ih₂
  | neg _ ih => exact ih.neg
  | dia ψ _ => exact equiv_bot_of_neg (hnd ψ)
  | box ψ _ =>
    exact (ClassicalModalLogic.equiv_iff.mpr (logicVv.box_dual ψ)).trans
      (equiv_bot_of_neg (hnd ψ.neg)).neg
private lemma subsingleton_set_cases [Subsingleton W] (w₀ : W) (X : Set W) :
    (w₀ ∈ X ∧ X = Set.univ) ∨ (w₀ ∉ X ∧ X = ∅) := by
  by_cases hw : w₀ ∈ X
  · exact Or.inl ⟨hw, Set.eq_univ_of_forall fun w ↦ Subsingleton.elim w₀ w ▸ hw⟩
  · exact Or.inr ⟨hw, Set.eq_empty_of_forall_notMem fun w h ↦ hw (Subsingleton.elim w w₀ ▸ h)⟩
private lemma logicVv_le_ofNbhd [Subsingleton W] {w₀ : W} {N : W → Set (Set W)}
    (h0 : ∅ ∈ N w₀) (h1 : Set.univ ∈ N w₀) : logicVv ≤ ClassicalModalLogic.ofNbhdFrame N := by
  rw [logicVv_def, ClassicalModalLogic.extend_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    ClassicalModalLogic.mem_ofNbhdFrame, ModalFormula.smValidOnFrame_iff]
  intro V w; cases Subsingleton.elim w₀ w
  rw [ModalFormula.smSatisfies_neg, ModalFormula.smSatisfies_dia, not_not]
  rcases subsingleton_set_cases w₀ ((ModalFormula.var 0).smTruthSet N V)ᶜ with
    ⟨-, hEq⟩ | ⟨-, hEq⟩ <;> [exact hEq ▸ h1; exact hEq ▸ h0]

/-- The logic `logicVv` ($\mathbf{E} \oplus \{\neg\Diamond p_0\}$) is a coatom of
`ClassicalModalLogic ℕ`. -/
theorem isCoatom_logicVv : IsCoatom logicVv := by
  refine ⟨fun htop ↦ ClassicalModalLogic.ofNbhdFrame_ne_top (E01Atom.unitNbhd .V) (top_unique
    (htop ▸ logicVv_le_ofNbhd (w₀ := ()) (by simp [E01Atom.unitNbhd_def])
      (by simp [E01Atom.unitNbhd_def]))), fun M hlt ↦ ?_⟩
  obtain ⟨φ, hφM, hφV⟩ : ∃ φ ∈ M, φ ∉ logicVv := by
    by_contra hall; push Not at hall; exact not_le_of_gt hlt hall
  have hcM : collapseDiaToBot φ ∈ M := (ClassicalModalLogic.equiv_iff.mpr
    (hlt.le (ClassicalModalLogic.equiv_iff.mp (equiv_logicVv_collapseDiaToBot φ)))).mp hφM
  have hcnot : ¬ (collapseDiaToBot φ).IsPropTautology :=
    fun ht ↦ hφV ((equiv_logicVv_collapseDiaToBot φ).mpr (logicVv.prop_taut ht))
  rw [ModalFormula.isPropTautology_iff] at hcnot; push Not at hcnot
  obtain ⟨vVar, vBox, vDia, hfalse⟩ := hcnot
  have hev (vV' : ℕ → Bool) (vB' vD' : ModalFormula ℕ → Bool) (ψ : ModalFormula ℕ) :
      ((collapseDiaToBot ψ).bindVar (fun k ↦ if vVar k then .top else .bot)).evalProp
        vV' vB' vD' = (collapseDiaToBot ψ).evalProp vVar vBox vDia := by
    induction ψ with
    | var k =>
      simp only [collapseDiaToBot, ModalFormula.bindVar_var, ModalFormula.evalProp_var]
      cases vVar k <;> simp
    | _ => simp_all [collapseDiaToBot]
  refine ClassicalModalLogic.bot_mem_iff_eq_top.mp (mp₁
    (M.subst (fun k ↦ if vVar k then .top else .bot) hcM)
    (ModalFormula.isPropTautology_iff.mpr fun vVar' vBox' vDia' ↦ ?_))
  rw [ModalFormula.evalProp_imp, hev vVar' vBox' vDia', Bool.eq_false_iff.mpr hfalse]; rfl

private lemma logicOrderIso_logicVv_aux (i : Fin 24) (φ₀ : ModalFormula ℕ) {ψ : ModalFormula ℕ}
    (hf : UniformReplacement.table2DiaFormula i (.var 0) = φ₀)
    (ht : (φ₀.neg.biff ψ).IsPropTautology) :
    (UniformReplacement.table2PrimeUR i).logicOrderIso logicVv = ClassicalModalLogic.extend {ψ} :=
  by rw [PrimeUR.logicOrderIso_apply, logicVv_def, PrimeUR.mapLogic_extend, Set.image_singleton,
       UniformReplacement.val_table2PrimeUR, UniformReplacement.applyFormula_neg,
       UniformReplacement.applyFormula_dia, UniformReplacement.applyFormula_var]
     exact extend_singleton_congr
       (((hf ▸ UniformReplacement.equiv_bot_applySingle_table2DiaFormula i
         (.var 0 : ModalFormula ℕ)).neg).trans
         (ClassicalModalLogic.equiv_iff.mpr ((⊥ : ClassicalModalLogic ℕ).prop_taut ht)))
/-- Modal complementation `UniformReplacement.table2PrimeUR 6` ($\varrho_6(e) = \neg\Diamond e$)
maps `logicVv` to `logicWw`. -/
theorem logicOrderIso_table2PrimeUR_six_logicVv :
    (UniformReplacement.table2PrimeUR 6).logicOrderIso logicVv = logicWw :=
  logicOrderIso_logicVv_aux 6 ((ModalFormula.var 0).dia.neg)
    (by rw [UniformReplacement.table2DiaFormula_def]; rfl) (by grind)
/-- The prime uniform replacement `UniformReplacement.table2PrimeUR 7` maps `logicVv` to
`logicDd`. -/
theorem logicOrderIso_table2PrimeUR_seven_logicVv :
    (UniformReplacement.table2PrimeUR 7).logicOrderIso logicVv = logicDd :=
  logicOrderIso_logicVv_aux 7 ((ModalFormula.var 0).dia.neg.biff (.var 0))
    (by rw [UniformReplacement.table2DiaFormula_def]; rfl) (by grind)
/-- The prime uniform replacement `UniformReplacement.table2PrimeUR 1` maps `logicVv` to
`logicCc`. -/
theorem logicOrderIso_table2PrimeUR_one_logicVv :
    (UniformReplacement.table2PrimeUR 1).logicOrderIso logicVv = logicCc :=
  logicOrderIso_logicVv_aux 1 ((ModalFormula.var 0).dia.biff (.var 0))
    (by rw [UniformReplacement.table2DiaFormula_def]; rfl) (by grind)
/-- The logic `logicWw` ($\mathbf{E} \oplus \{\Diamond p_0\}$) is a coatom of
`ClassicalModalLogic ℕ`. -/
theorem isCoatom_logicWw : IsCoatom logicWw := by
  rw [← logicOrderIso_table2PrimeUR_six_logicVv, PrimeUR.logicOrderIso_apply,
    PrimeUR.isCoatom_mapLogic_iff]; exact isCoatom_logicVv
/-- The trivial modal logic `logicDd` ($\mathbf{E} \oplus \{\Diamond p_0 \leftrightarrow p_0\}$)
is a coatom of `ClassicalModalLogic ℕ`. -/
theorem isCoatom_logicDd : IsCoatom logicDd := by
  rw [← logicOrderIso_table2PrimeUR_seven_logicVv, PrimeUR.logicOrderIso_apply,
    PrimeUR.isCoatom_mapLogic_iff]; exact isCoatom_logicVv
/-- The logic `logicCc` ($\mathbf{E} \oplus \{\Diamond p_0 \leftrightarrow \neg p_0\}$) is a
coatom of `ClassicalModalLogic ℕ`. -/
theorem isCoatom_logicCc : IsCoatom logicCc := by
  rw [← logicOrderIso_table2PrimeUR_one_logicVv, PrimeUR.logicOrderIso_apply,
    PrimeUR.isCoatom_mapLogic_iff]; exact isCoatom_logicVv

/-- Assignment of each `E01Atom` to its $1$-world coatom of `ClassicalModalLogic ℕ`. -/
def oneWorldCoatom : E01Atom → ClassicalModalLogic ℕ
  | .W => logicWw | .D => logicDd | .C => logicCc | .V => logicVv
@[simp, grind =] theorem oneWorldCoatom_W : oneWorldCoatom .W = logicWw := by rfl
@[simp, grind =] theorem oneWorldCoatom_D : oneWorldCoatom .D = logicDd := by rfl
@[simp, grind =] theorem oneWorldCoatom_C : oneWorldCoatom .C = logicCc := by rfl
@[simp, grind =] theorem oneWorldCoatom_V : oneWorldCoatom .V = logicVv := by rfl
/-- For every `A : E01Atom`, the associated $1$-world logic `oneWorldCoatom A` is a coatom of
`ClassicalModalLogic ℕ`. -/
theorem isCoatom_oneWorldCoatom (A : E01Atom) : IsCoatom (oneWorldCoatom A) := by
  cases A; exacts [isCoatom_logicWw, isCoatom_logicDd, isCoatom_logicCc, isCoatom_logicVv]
private lemma eq_of_isCoatom_of_le_of_ne_top {L M : ClassicalModalLogic ℕ}
    (hL : IsCoatom L) (hle : L ≤ M) (hM : M ≠ ⊤) : L = M :=
  eq_of_le_of_not_lt hle fun hlt ↦ hM (hL.2 M hlt)
private lemma ofNbhdFrame_subsingleton_eq [Subsingleton W] (w₀ : W) (N : W → Set (Set W)) :
    (ClassicalModalLogic.ofNbhdFrame N : ClassicalModalLogic ℕ) = oneWorldCoatom
      (E01Atom.equivBoolProd.symm (@decide ((∅ : Set W) ∉ N w₀) (Classical.dec _),
        @decide ((Set.univ : Set W) ∉ N w₀) (Classical.dec _))) := by
  have _ : Nonempty W := ⟨w₀⟩
  have hax {L : ClassicalModalLogic ℕ} {φ : ModalFormula ℕ}
      (hL : L = ClassicalModalLogic.extend {φ}) (hc : IsCoatom L)
      (hv : ∀ V : ℕ → Set W, φ.SmSatisfies N V w₀) : L = ClassicalModalLogic.ofNbhdFrame N := by
    refine eq_of_isCoatom_of_le_of_ne_top hc ?_ (ClassicalModalLogic.ofNbhdFrame_ne_top N)
    rw [hL, ClassicalModalLogic.extend_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      ClassicalModalLogic.mem_ofNbhdFrame, ModalFormula.smValidOnFrame_iff]
    intro V w; exact Subsingleton.elim w₀ w ▸ hv V
  symm; by_cases h0 : (∅ : Set W) ∈ N w₀ <;> by_cases h1 : (Set.univ : Set W) ∈ N w₀ <;>
    simp only [h0, h1, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
      E01Atom.equivBoolProd_symm_ff, E01Atom.equivBoolProd_symm_ft,
      E01Atom.equivBoolProd_symm_tf, E01Atom.equivBoolProd_symm_tt,
      oneWorldCoatom_V, oneWorldCoatom_C, oneWorldCoatom_D, oneWorldCoatom_W]
  · exact eq_of_isCoatom_of_le_of_ne_top isCoatom_logicVv (logicVv_le_ofNbhd h0 h1)
      (ClassicalModalLogic.ofNbhdFrame_ne_top N)
  · refine hax logicCc_def isCoatom_logicCc fun V ↦ ?_
    rw [ModalFormula.smSatisfies_biff, ModalFormula.smSatisfies_dia, ModalFormula.smSatisfies_neg,
      ModalFormula.smSatisfies_var]
    rcases subsingleton_set_cases w₀ (V 0) with ⟨-, hEq⟩ | ⟨-, hEq⟩ <;> simp [hEq, h0, h1]
  · refine hax logicDd_def isCoatom_logicDd fun V ↦ ?_
    rw [ModalFormula.smSatisfies_biff, ModalFormula.smSatisfies_dia, ModalFormula.smSatisfies_var]
    rcases subsingleton_set_cases w₀ (V 0) with ⟨-, hEq⟩ | ⟨-, hEq⟩ <;> simp [hEq, h0, h1]
  · refine hax logicWw_def isCoatom_logicWw fun V ↦ ?_
    rw [ModalFormula.smSatisfies_dia]
    rcases subsingleton_set_cases w₀ ((ModalFormula.var 0).smTruthSet N V)ᶜ with
      ⟨-, hEq⟩ | ⟨-, hEq⟩ <;> [exact hEq ▸ h1; exact hEq ▸ h0]
/-- On any nonempty `Subsingleton` world type `W`, the logic `ClassicalModalLogic.ofNbhdFrame N`
of any neighborhood frame `N` belongs to `{logicWw, logicDd, logicCc, logicVv}`. -/
theorem ofNbhdFrame_mem_four_coatoms_of_subsingleton [Nonempty W] [Subsingleton W]
    (N : W → Set (Set W)) : (ClassicalModalLogic.ofNbhdFrame N : ClassicalModalLogic ℕ) ∈
      ({logicWw, logicDd, logicCc, logicVv} : Set (ClassicalModalLogic ℕ)) := by
  rw [ofNbhdFrame_subsingleton_eq (Classical.arbitrary W) N]
  generalize E01Atom.equivBoolProd.symm _ = A; cases A <;> simp
/-- On any nonempty `Subsingleton` world type `W`, the logic `ClassicalModalLogic.ofNbhdFrame N`
of any neighborhood frame `N` is a coatom of `ClassicalModalLogic ℕ`. -/
theorem isCoatom_ofNbhdFrame_of_subsingleton [Nonempty W] [Subsingleton W] (N : W → Set (Set W)) :
    IsCoatom (ClassicalModalLogic.ofNbhdFrame N : ClassicalModalLogic ℕ) := by
  rcases ofNbhdFrame_mem_four_coatoms_of_subsingleton N with h | h | h | h
  exacts [h ▸ isCoatom_logicWw, h ▸ isCoatom_logicDd, h ▸ isCoatom_logicCc, h ▸ isCoatom_logicVv]
/-- The neighborhood-frame logic of `A.unitNbhd` on `Unit` equals `oneWorldCoatom A`. -/
theorem ofNbhdFrame_unitNbhd_eq_oneWorldCoatom (A : E01Atom) :
    (ClassicalModalLogic.ofNbhdFrame A.unitNbhd : ClassicalModalLogic ℕ) = oneWorldCoatom A := by
  rw [ofNbhdFrame_subsingleton_eq () A.unitNbhd]
  have hne : (Set.univ : Set Unit) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨(), trivial⟩
  congr 1; apply E01Atom.equivBoolProd.injective; rw [Equiv.apply_symm_apply]
  cases A <;> simp [E01Atom.unitNbhd_def, hne, hne.symm]
/-- The four $1$-world coatoms `logicWw`, `logicDd`, `logicCc`, and `logicVv` are pairwise
distinct (`Function.Injective oneWorldCoatom`). -/
theorem oneWorldCoatom_injective : Function.Injective oneWorldCoatom := fun A B hEq ↦ by
  have hc : cmm 0 1 (ClassicalModalLogic.ofNbhdFrame A.unitNbhd : ClassicalModalLogic ℕ) =
      cmm 0 1 (ClassicalModalLogic.ofNbhdFrame B.unitNbhd : ClassicalModalLogic ℕ) := by
    rw [ofNbhdFrame_unitNbhd_eq_oneWorldCoatom, ofNbhdFrame_unitNbhd_eq_oneWorldCoatom, hEq]
  rw [E01Atom.cmm_ofNbhdFrame_unitNbhd, E01Atom.cmm_ofNbhdFrame_unitNbhd] at hc
  exact DCFMinterm.equivE01Atom.symm.injective <| Finset.singleton_injective <| by
    simpa only [ModalContextE.toFinset_ofMinterm] using congrArg ModalContextE.toFinset hc
/-- The `PrimeUR`-orbit of `logicVv` under `PrimeUR.mapLogic` is precisely the $4$-element set
`{logicWw, logicDd, logicCc, logicVv}`. -/
theorem orbit_logicVv_eq_four_coatoms : Set.range (fun ϱ : PrimeUR ↦ ϱ.mapLogic logicVv) =
    ({logicWw, logicDd, logicCc, logicVv} : Set (ClassicalModalLogic ℕ)) := by
  ext S; refine ⟨?_, ?_⟩
  · rintro ⟨ϱ, rfl⟩
    have hm : ϱ.mapLogic logicVv =
        ClassicalModalLogic.ofNbhdFrame (ϱ⁻¹.val.transformNbhd (E01Atom.unitNbhd .V)) := by
      rw [← oneWorldCoatom_V, ← ofNbhdFrame_unitNbhd_eq_oneWorldCoatom,
        PrimeUR.mapLogic_ofNbhdFrame]
    change ϱ.mapLogic logicVv ∈ {logicWw, logicDd, logicCc, logicVv}; rw [hm]
    exact ofNbhdFrame_mem_four_coatoms_of_subsingleton (W := Unit) _
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨_, by simpa using logicOrderIso_table2PrimeUR_six_logicVv⟩,
      ⟨_, by simpa using logicOrderIso_table2PrimeUR_seven_logicVv⟩,
      ⟨_, by simpa using logicOrderIso_table2PrimeUR_one_logicVv⟩, ⟨1, PrimeUR.mapLogic_one _⟩]

/-- Normality of a classical modal logic (necessitation and Kripke distribution). -/
def IsNormal (L : ClassicalModalLogic K) : Prop :=
  (∀ φ ∈ L, φ.box ∈ L) ∧ ∀ φ ψ : ModalFormula K, ((φ.imp ψ).box.imp (φ.box.imp ψ.box)) ∈ L
lemma isNormal_def (L : ClassicalModalLogic K) : IsNormal L =
    ((∀ φ ∈ L, φ.box ∈ L) ∧ ∀ φ ψ : ModalFormula K, ((φ.imp ψ).box.imp (φ.box.imp ψ.box)) ∈ L) :=
  by rfl
/-- A classical modal logic `L : ClassicalModalLogic K` satisfies `IsNormal L` if and only if it
contains the minimal normal modal logic `ClassicalModalLogic.normalK K`. -/
@[simp, grind =] theorem isNormal_iff_normalK_le {L : ClassicalModalLogic K} :
    IsNormal L ↔ ClassicalModalLogic.normalK K ≤ L := by
  rw [isNormal_def, ClassicalModalLogic.normalK_def, ClassicalModalLogic.extend_le_iff]
  refine ⟨fun ⟨hnec, hdist⟩ ↦ ?_, fun hle ↦ ⟨fun φ hφ ↦ ?_, fun φ ψ ↦ hle (Or.inr ⟨φ, ψ, rfl⟩)⟩⟩
  · rintro _ (h | ⟨φ, ψ, rfl⟩)
    exacts [Set.mem_singleton_iff.mp h ▸ hnec .top (L.prop_taut (by grind)), hdist φ ψ]
  · exact (equiv_top_of_mem hφ).box.mpr (hle (Or.inl (Set.mem_singleton _)))
private def reflUnitRel : SetRel Unit Unit := Set.univ
private lemma ofNbhdFrame_reflUnitRel_eq_logicDd :
    (ClassicalModalLogic.ofNbhdFrame reflUnitRel.toNbhd : ClassicalModalLogic ℕ) = logicDd := by
  rw [ofNbhdFrame_subsingleton_eq () reflUnitRel.toNbhd]
  have hne : ¬ reflUnitRel.succ () ⊆ ∅ := fun h ↦ Set.notMem_empty () (h trivial)
  simp [SetRel.mem_toNbhd_iff, hne]
/-- The minimal normal modal logic `ClassicalModalLogic.normalK ℕ` is contained in `logicDd`. -/
theorem normalK_le_logicDd : ClassicalModalLogic.normalK ℕ ≤ logicDd :=
  ofNbhdFrame_reflUnitRel_eq_logicDd ▸ ClassicalModalLogic.normalK_le_ofNbhdFrame_toNbhd
    reflUnitRel
/-- The minimal normal modal logic `ClassicalModalLogic.normalK ℕ` is contained in `logicVv`. -/
theorem normalK_le_logicVv : ClassicalModalLogic.normalK ℕ ≤ logicVv := by
  let R₀ : SetRel Unit Unit := ∅
  have he : (ClassicalModalLogic.ofNbhdFrame R₀.toNbhd : ClassicalModalLogic ℕ) = logicVv := by
    rw [ofNbhdFrame_subsingleton_eq () R₀.toNbhd]; simp [R₀, SetRel.mem_toNbhd_iff]
  exact he ▸ ClassicalModalLogic.normalK_le_ofNbhdFrame_toNbhd R₀

private lemma box_bot_imp_neg_dia (φ : ModalFormula ℕ) :
    ((ModalFormula.bot : ModalFormula ℕ).box.imp φ.dia.neg) ∈ ClassicalModalLogic.normalK ℕ :=
  mp₂ ((ClassicalModalLogic.normalK ℕ).mp
    (ClassicalModalLogic.box_imp_dist_mem_normalK .bot φ.neg)
    (ClassicalModalLogic.box_mem_normalK <| (ClassicalModalLogic.normalK ℕ).prop_taut (by grind)))
    ((ClassicalModalLogic.normalK ℕ).dia_dual φ) (by grind)
private lemma bot_box_imp_mem {L : ClassicalModalLogic ℕ} {φ : ModalFormula ℕ} (h : φ ∈ L) :
    ((ModalFormula.bot : ModalFormula ℕ).box.imp φ) ∈ L := mp₁ h (by grind)
private def botBoxImpLogic (L : ClassicalModalLogic ℕ)
    (hK : ClassicalModalLogic.normalK ℕ ≤ L) : ClassicalModalLogic ℕ where
  carrier := {φ | ((ModalFormula.bot : ModalFormula ℕ).box.imp φ) ∈ L}
  prop_taut' _ ht := bot_box_imp_mem (L.prop_taut ht)
  box_dual' φ := bot_box_imp_mem (L.box_dual φ)
  mp' _ _ h₁ h₂ := mp₂ h₁ h₂ (by grind)
  subst' φ σ hφ := by
    change ((ModalFormula.bot : ModalFormula ℕ).box.imp (φ.bindVar σ)) ∈ L
    simpa only [ModalFormula.bindVar_imp, ModalFormula.bindVar_box, ModalFormula.bindVar_bot]
      using L.subst σ hφ
  re_dia' φ ψ _ := mp₂ (hK (box_bot_imp_neg_dia φ)) (hK (box_bot_imp_neg_dia ψ)) (by grind)
private def evalRefl (v : ℕ → Bool) : ModalFormula ℕ → Bool
  | .var k => v k | .top => true | .bot => false
  | .and α β => evalRefl v α && evalRefl v β | .or α β => evalRefl v α || evalRefl v β
  | .neg α => !evalRefl v α | .dia α => evalRefl v α | .box α => evalRefl v α
private lemma equiv_bindVar_evalRefl {L : ClassicalModalLogic ℕ}
    (hK : ClassicalModalLogic.normalK ℕ ≤ L)
    (hser : (ModalFormula.bot : ModalFormula ℕ).box.neg ∈ L) (v : ℕ → Bool) (φ : ModalFormula ℕ) :
    L.Equiv (φ.bindVar fun k ↦ if v k then .top else .bot)
      (if evalRefl v φ then .top else .bot) := by
  let bf (b : Bool) : ModalFormula ℕ := if b then .top else .bot
  have ht {α β : ModalFormula ℕ} (h : (α.biff β).IsPropTautology) :=
    ClassicalModalLogic.equiv_iff.mpr (L.prop_taut h)
  have hneg (b : Bool) : L.Equiv (bf b).neg (bf (!b)) := by cases b <;> exact ht (by grind)
  have hbox (b : Bool) : L.Equiv (bf b).box (bf b) := by
    cases b; exacts [equiv_bot_of_neg hser,
      equiv_top_of_mem (hK ClassicalModalLogic.top_box_mem_normalK)]
  have hdia (b : Bool) : L.Equiv (bf b).dia (bf b) := by
    have hd := (ClassicalModalLogic.equiv_iff.mpr (L.dia_dual (bf b))).trans
      (((hneg b).box.trans (hbox (!b))).neg.trans (hneg (!b)))
    simpa only [Bool.not_not] using hd
  have hb2 (b₁ b₂ : Bool) : L.Equiv ((bf b₁).and (bf b₂)) (bf (b₁ && b₂)) ∧
      L.Equiv ((bf b₁).or (bf b₂)) (bf (b₁ || b₂)) := by
    cases b₁ <;> cases b₂ <;> exact ⟨ht (by grind), ht (by grind)⟩
  change L.Equiv (φ.bindVar fun k ↦ bf (v k)) (bf (evalRefl v φ))
  induction φ with
  | var _ | top | bot => exact ClassicalModalLogic.Equiv.refl L _
  | and α β ih₁ ih₂ => exact (ih₁.and ih₂).trans (hb2 _ _).1
  | or α β ih₁ ih₂ => exact (ih₁.or ih₂).trans (hb2 _ _).2
  | neg α ih => exact ih.neg.trans (hneg (evalRefl v α))
  | box α ih => exact ih.box.trans (hbox (evalRefl v α))
  | dia α ih => exact ih.dia.trans (hdia (evalRefl v α))
/-- Makinson's theorem: every consistent classical modal logic over `ℕ` extending
`ClassicalModalLogic.normalK ℕ` is contained in `logicDd` or `logicVv`. -/
theorem makinson_normal_le_logicDd_or_logicVv {L : ClassicalModalLogic ℕ}
    (hK : ClassicalModalLogic.normalK ℕ ≤ L) (hcon : L ≠ ⊤) : L ≤ logicDd ∨ L ≤ logicVv := by
  by_cases hV : L ≤ logicVv; · exact Or.inr hV
  refine Or.inl ?_; let S := botBoxImpLogic L hK
  have hVS : logicVv ≤ S := by
    rw [logicVv_def, ClassicalModalLogic.extend_le_iff, Set.singleton_subset_iff]
    exact hK (box_bot_imp_neg_dia (.var 0))
  have hStop : S = ⊤ := by
    by_contra hSne
    exact hV (eq_of_isCoatom_of_le_of_ne_top isCoatom_logicVv hVS hSne ▸ fun _ ↦ bot_box_imp_mem)
  have hser : (ModalFormula.bot : ModalFormula ℕ).box.neg ∈ L :=
    mp₁ (hStop ▸ ClassicalModalLogic.mem_top (.bot : ModalFormula ℕ)) (by grind)
  have hsat (V : ℕ → Set Unit) (φ : ModalFormula ℕ) : φ.Satisfies reflUnitRel V () ↔
      evalRefl (fun k ↦ @decide (() ∈ V k) (Classical.dec _)) φ = true := by
    induction φ with
    | dia _ ih => exact ⟨fun ⟨⟨⟩, _, h⟩ ↦ ih.mp h, fun h ↦ ⟨(), trivial, ih.mpr h⟩⟩
    | box _ ih => exact ⟨fun h ↦ ih.mp (h () trivial), fun h ⟨⟩ _ ↦ ih.mpr h⟩
    | _ => simp_all [evalRefl]
  rw [← ofNbhdFrame_reflUnitRel_eq_logicDd]; intro φ hφL
  rw [ClassicalModalLogic.mem_ofNbhdFrame, ModalFormula.smValidOnFrame_toNbhd,
    ModalFormula.validOnFrame_iff]; intro V ⟨⟩; rw [hsat]; by_contra hfalse
  have heq := equiv_bindVar_evalRefl hK hser (fun k ↦ @decide (() ∈ V k) (Classical.dec _)) φ
  simp only [Bool.eq_false_iff.mpr hfalse, Bool.false_eq_true, ↓reduceIte] at heq
  exact hcon (ClassicalModalLogic.bot_mem_iff_eq_top.mp (heq.mp (L.subst _ hφL)))
/-- The coatoms of `ClassicalModalLogic ℕ` extending `ClassicalModalLogic.normalK ℕ` are
precisely `logicDd` and `logicVv`. -/
theorem setOf_normalK_le_and_isCoatom :
    {M : ClassicalModalLogic ℕ | ClassicalModalLogic.normalK ℕ ≤ M ∧ IsCoatom M} =
      {logicDd, logicVv} := by
  ext M; refine ⟨fun ⟨hK, hM⟩ ↦ ?_, ?_⟩
  · rcases makinson_normal_le_logicDd_or_logicVv hK hM.1 with hle | hle
    · exact Or.inl (eq_of_isCoatom_of_le_of_ne_top hM hle isCoatom_logicDd.1)
    · exact Or.inr (eq_of_isCoatom_of_le_of_ne_top hM hle isCoatom_logicVv.1)
  · rintro (rfl | rfl)
    exacts [⟨normalK_le_logicDd, isCoatom_logicDd⟩, ⟨normalK_le_logicVv, isCoatom_logicVv⟩]
/-- Two-world neighborhood frame on `Bool` separating coatoms from $1$-world coatoms. -/
def lewisNbhd (b : Bool) : Set (Set Bool) :=
  if b then {X : Set Bool | X ≠ ∅} else {X : Set Bool | X ≠ Set.univ}
lemma lewisNbhd_def (b : Bool) :
    lewisNbhd b = if b then {X : Set Bool | X ≠ ∅} else {X : Set Bool | X ≠ Set.univ} := by rfl
/-- Variable-free formula $(\Diamond\top \lor \Diamond\bot) \land \neg\Diamond\Diamond\top$. -/
def lewisFormula : ModalFormula ℕ := .and (.or (.dia .top) (.dia .bot)) (.neg (.dia (.dia .top)))
lemma lewisFormula_def :
    lewisFormula = .and (.or (.dia .top) (.dia .bot)) (.neg (.dia (.dia .top))) := by rfl
/-- The variable-free formula `lewisFormula` is valid on the $2$-world neighborhood frame
`lewisNbhd`. -/
theorem lewisFormula_mem_ofNbhdFrame_lewisNbhd :
    lewisFormula ∈ (ClassicalModalLogic.ofNbhdFrame lewisNbhd : ClassicalModalLogic ℕ) := by
  rw [ClassicalModalLogic.mem_ofNbhdFrame, ModalFormula.smValidOnFrame_iff]; intro V b
  have hdt : ((ModalFormula.top : ModalFormula ℕ).dia).smTruthSet lewisNbhd V = {true} := by
    ext x; cases x <;> simp [ModalFormula.smTruthSet_dia, lewisNbhd_def]
  rw [lewisFormula_def, ModalFormula.smSatisfies_and, ModalFormula.smSatisfies_or,
    ModalFormula.smSatisfies_neg, ModalFormula.smSatisfies_dia (φ := ModalFormula.top.dia), hdt]
  cases b <;> simp [ModalFormula.smSatisfies_dia, lewisNbhd_def, Set.ext_iff]
/-- The negation `lewisFormula.neg` belongs to all four $1$-world coatoms `logicWw`, `logicDd`,
`logicCc`, and `logicVv`. -/
theorem lewisFormula_neg_mem_inf_four_coatoms :
    lewisFormula.neg ∈ logicWw ⊓ logicDd ⊓ logicCc ⊓ logicVv := by
  have hm (A : E01Atom) : lewisFormula.neg ∈ oneWorldCoatom A := by
    rw [← ofNbhdFrame_unitNbhd_eq_oneWorldCoatom A, ClassicalModalLogic.mem_ofNbhdFrame,
      ModalFormula.smValidOnFrame_iff]; intro V ⟨⟩
    have hne : (Set.univ : Set Unit) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨(), trivial⟩
    have hdt : ((ModalFormula.top : ModalFormula ℕ).dia).smTruthSet A.unitNbhd V =
        if A = .W ∨ A = .D then Set.univ else ∅ := by
      ext ⟨⟩; cases A <;> simp [ModalFormula.smTruthSet_dia, E01Atom.unitNbhd_def, hne.symm]
    rw [lewisFormula_def, ModalFormula.smSatisfies_neg, ModalFormula.smSatisfies_and,
      ModalFormula.smSatisfies_or, ModalFormula.smSatisfies_neg,
      ModalFormula.smSatisfies_dia (φ := ModalFormula.top.dia), hdt]
    cases A <;> simp [ModalFormula.smSatisfies_dia, E01Atom.unitNbhd_def, hne, hne.symm]
  exact ⟨⟨⟨hm .W, hm .D⟩, hm .C⟩, hm .V⟩
/-- There exists a coatom of `ClassicalModalLogic ℕ` outside the four $1$-world coatoms
`{logicWw, logicDd, logicCc, logicVv}`. -/
theorem exists_isCoatom_notMem_four_coatoms : ∃ M : ClassicalModalLogic ℕ,
    IsCoatom M ∧ M ∉ ({logicWw, logicDd, logicCc, logicVv} : Set (ClassicalModalLogic ℕ)) := by
  obtain ⟨M, hle, hM⟩ := ClassicalModalLogic.exists_le_isCoatom_of_ne_top
    (ClassicalModalLogic.ofNbhdFrame_ne_top (K := ℕ) lewisNbhd)
  have hno (hneg : lewisFormula.neg ∈ M) : False := hM.1 <|
    ClassicalModalLogic.bot_mem_iff_eq_top.mp <|
      (equiv_bot_of_neg hneg).mp (hle lewisFormula_mem_ofNbhdFrame_lewisNbhd)
  have hall := lewisFormula_neg_mem_inf_four_coatoms
  refine ⟨M, hM, fun h ↦ ?_⟩; rcases h with rfl | rfl | rfl | rfl
  exacts [hno hall.1.1.1, hno hall.1.1.2, hno hall.1.2, hno hall.2]
private lemma dec_eq {P Q : Prop} (h : P ↔ Q) :
    @decide P (Classical.dec _) = @decide Q (Classical.dec _) :=
  (@decide_eq_decide _ _ (Classical.dec _) (Classical.dec _)).mpr h
private lemma dTrue {P : Prop} : @decide P (Classical.dec P) = true ↔ P :=
  @decide_eq_true_iff P (Classical.dec P)
private lemma dFalse {P : Prop} : @decide P (Classical.dec P) = false ↔ ¬ P :=
  @decide_eq_false_iff_not P (Classical.dec P)
private def forkFin3Rel : SetRel (Fin 3) (Fin 3) := {(0, 1), (0, 2)}
private lemma decide_notMem_fork_toNbhd (Z : Set (Fin 3)) :
    @decide (Z ∉ forkFin3Rel.toNbhd 0) (Classical.dec _) =
      @decide (¬ ((1 : Fin 3) ∈ Z ∧ (2 : Fin 3) ∈ Z)) (Classical.dec _) :=
  dec_eq <| not_congr <| SetRel.mem_toNbhd_iff.trans
    ⟨fun h ↦ ⟨h (Or.inl rfl), h (Or.inr rfl)⟩, fun ⟨h₁, h₂⟩ _ hx ↦ by
      rcases hx with hx | hx; · exact (Prod.mk.injEq .. ▸ hx).2 ▸ h₁
      · exact (Prod.mk.injEq .. ▸ Set.mem_singleton_iff.mp hx).2 ▸ h₂⟩
/-- Every non-identity prime uniform replacement transform `ϱ.mapLogic (normalK ℕ)`
($\varrho \ne 1$) of minimal normal modal logic over `ℕ` fails to be normal. -/
theorem not_isNormal_mapLogic_normalK (ϱ : PrimeUR) (hϱ : ϱ ≠ 1) :
    ¬ IsNormal (ϱ.mapLogic (ClassicalModalLogic.normalK ℕ)) := by
  intro hN; rw [isNormal_iff_normalK_le] at hN
  obtain ⟨j, hj⟩ := UniformReplacement.table2PrimeUR_bijective.2 ϱ⁻¹
  let ρ := UniformReplacement.table2UR j
  have hfr (R : SetRel (Fin 3) (Fin 3)) : ClassicalModalLogic.normalK ℕ ≤
      ClassicalModalLogic.ofNbhdFrame (ρ.transformNbhd R.toNbhd) :=
    hN.trans <| (show ϱ⁻¹.val = ρ by rw [← hj, UniformReplacement.val_table2PrimeUR]) ▸
      PrimeUR.mapLogic_ofNbhdFrame ϱ R.toNbhd ▸
      PrimeUR.mapLogic_mono ϱ (ClassicalModalLogic.normalK_le_ofNbhdFrame_toNbhd R)
  have huniv (R : SetRel (Fin 3) (Fin 3)) : Set.univ ∈ ρ.transformNbhd R.toNbhd 0 :=
    ModalFormula.smValidOnFrame_iff.mp (ClassicalModalLogic.mem_ofNbhdFrame.mp
      (hfr R ClassicalModalLogic.top_box_mem_normalK)) (fun _ ↦ ∅) 0
  have hin (Z : Set (Fin 3)) : Z ∈ ρ.transformNbhd forkFin3Rel.toNbhd 0 ↔
      ρ.eta (@decide ((0 : Fin 3) ∈ Zᶜ) (Classical.dec _))
        (@decide (¬ ((1 : Fin 3) ∈ Z ∧ (2 : Fin 3) ∈ Z)) (Classical.dec _))
        (@decide (¬ ((1 : Fin 3) ∈ Zᶜ ∧ (2 : Fin 3) ∈ Zᶜ)) (Classical.dec _)) = false := by
    rw [UniformReplacement.mem_transformNbhd_iff, decide_notMem_fork_toNbhd,
      decide_notMem_fork_toNbhd]
  have h₁ : ρ.eta false false false = false := by
    simpa [UniformReplacement.mem_transformNbhd_iff, SetRel.mem_toNbhd_iff] using huniv ∅
  have h₂ : ρ.eta false false true = false := by simpa [hin] using huniv forkFin3Rel
  have hup (Z₀ Z₁ : Set (Fin 3)) (hsub : Z₀ ⊆ Z₁)
      (hz₀ : Z₀ ∈ ρ.transformNbhd forkFin3Rel.toNbhd 0) :
      Z₁ ∈ ρ.transformNbhd forkFin3Rel.toNbhd 0 := by
    have hv := ModalFormula.smValidOnFrame_iff.mp (ClassicalModalLogic.mem_ofNbhdFrame.mp
      (hfr forkFin3Rel (ClassicalModalLogic.box_imp_dist_mem_normalK (.var 0) (.var 1))))
      (fun k ↦ if k = 0 then Z₀ else Z₁) 0
    simp only [ModalFormula.smSatisfies_imp, ModalFormula.smSatisfies_box,
      ModalFormula.smTruthSet_imp, ModalFormula.smTruthSet_var, ↓reduceIte,
      Nat.one_ne_zero] at hv
    have hu : Z₀ᶜ ∪ Z₁ = Set.univ := Set.eq_univ_of_forall fun x ↦
      (Classical.em (x ∈ Z₀)).imp_left (fun h ↦ hsub h) |>.symm
    rw [hu] at hv; exact hv (huniv forkFin3Rel) hz₀
  have h₃ (h0 : ρ.eta true true false = false) : ρ.eta false true false = false := by
    simpa [hin] using hup ∅ {0} (Set.empty_subset _) (by simpa [hin] using h0)
  have h₄ (h0 : ρ.eta true true true = false) : ρ.eta false true true = false := by
    simpa [hin] using hup {1} {0, 1} (fun _ hx ↦ Or.inr hx) (by simpa [hin] using h0)
  have hj0 : j = 0 := by
    dsimp only [ρ] at h₁ h₂ h₃ h₄; clear hN hj hfr huniv hin hup ρ hϱ ϱ
    simp only [UniformReplacement.eta_table2UR] at h₁ h₂ h₃ h₄; revert j h₁ h₂ h₃ h₄; decide
  exact hϱ <| inv_eq_one.mp <| hj ▸ hj0 ▸ Units.ext (by
    rw [UniformReplacement.val_table2PrimeUR, UniformReplacement.table2UR_zero, Units.val_one])
/-- All $24$ prime uniform replacement transforms `ϱ.mapLogic (ClassicalModalLogic.normalK ℕ)`
for `ϱ : PrimeUR` are pairwise distinct. -/
theorem mapLogic_normalK_injective :
    Function.Injective (fun ϱ : PrimeUR ↦ ϱ.mapLogic (ClassicalModalLogic.normalK ℕ)) := by
  intro ϱ₁ ϱ₂ hEq; dsimp only at hEq
  have hfix : (ϱ₁ * ϱ₂⁻¹).mapLogic (ClassicalModalLogic.normalK ℕ) =
      ClassicalModalLogic.normalK ℕ := by
    rw [PrimeUR.mapLogic_mul, hEq, PrimeUR.mapLogic_inv_cancel_left]
  by_contra hne; exact not_isNormal_mapLogic_normalK (ϱ₁ * ϱ₂⁻¹) (mt mul_inv_eq_one.mp hne)
    (hfix.symm ▸ isNormal_iff_normalK_le.mpr le_rfl)

/-- Modified Kripke satisfaction swapping the clauses for $\Diamond$ and $\Box$. -/
@[expose] def SatisfiesSwapDiaBox (R : SetRel W W) (V : K → Set W) : W → ModalFormula K → Prop
  | w, .var k => w ∈ V k | _, .top => True | _, .bot => False
  | w, .neg φ => ¬ SatisfiesSwapDiaBox R V w φ
  | w, .and φ ψ => SatisfiesSwapDiaBox R V w φ ∧ SatisfiesSwapDiaBox R V w ψ
  | w, .or φ ψ => SatisfiesSwapDiaBox R V w φ ∨ SatisfiesSwapDiaBox R V w ψ
  | w, .dia φ => ∀ u : W, (w, u) ∈ R → SatisfiesSwapDiaBox R V u φ
  | w, .box φ => ∃ u : W, (w, u) ∈ R ∧ SatisfiesSwapDiaBox R V u φ
/-- Modified Kripke satisfaction with negated target witnesses. -/
@[expose] def SatisfiesNegTargetDia (R : SetRel W W) (V : K → Set W) : W → ModalFormula K → Prop
  | w, .var k => w ∈ V k | _, .top => True | _, .bot => False
  | w, .neg φ => ¬ SatisfiesNegTargetDia R V w φ
  | w, .and φ ψ => SatisfiesNegTargetDia R V w φ ∧ SatisfiesNegTargetDia R V w ψ
  | w, .or φ ψ => SatisfiesNegTargetDia R V w φ ∨ SatisfiesNegTargetDia R V w ψ
  | w, .dia φ => ∃ u : W, (w, u) ∈ R ∧ ¬ SatisfiesNegTargetDia R V u φ
  | w, .box φ => ∀ u : W, (w, u) ∈ R → ¬ SatisfiesNegTargetDia R V u φ
/-- Modified Kripke satisfaction with negated outer modalities. -/
@[expose] def SatisfiesNegModalityDia (R : SetRel W W) (V : K → Set W) : W → ModalFormula K → Prop
  | w, .var k => w ∈ V k | _, .top => True | _, .bot => False
  | w, .neg φ => ¬ SatisfiesNegModalityDia R V w φ
  | w, .and φ ψ => SatisfiesNegModalityDia R V w φ ∧ SatisfiesNegModalityDia R V w ψ
  | w, .or φ ψ => SatisfiesNegModalityDia R V w φ ∨ SatisfiesNegModalityDia R V w ψ
  | w, .dia φ => ¬ ∃ u : W, (w, u) ∈ R ∧ SatisfiesNegModalityDia R V u φ
  | w, .box φ => ∃ u : W, (w, u) ∈ R ∧ ¬ SatisfiesNegModalityDia R V u φ
private lemma sat_single (i : Fin 24) (R : SetRel W W) (V : K → Set W) (w : W)
    (θ : ModalFormula K) : ((UniformReplacement.table2UR i).applySingle θ).Satisfies R V w ↔
      (UniformReplacement.table2UR i).eta (@decide (θ.Satisfies R V w) (Classical.dec _))
        (@decide (∃ u : W, (w, u) ∈ R ∧ θ.Satisfies R V u) (Classical.dec _))
        (@decide (∃ u : W, (w, u) ∈ R ∧ ¬ θ.Satisfies R V u) (Classical.dec _)) = true := by
  have h₃ : @decide (θ.neg.dia.SmSatisfies R.toNbhd V w) (Classical.dec _) =
      @decide (∃ u : W, (w, u) ∈ R ∧ ¬ θ.Satisfies R V u) (Classical.dec _) :=
    dec_eq (ModalFormula.smSatisfies_toNbhd.trans ModalFormula.satisfies_dia)
  rw [← ModalFormula.smSatisfies_toNbhd, UniformReplacement.smSatisfies_applySingle,
    dec_eq ModalFormula.smSatisfies_toNbhd,
    dec_eq (ModalFormula.smSatisfies_toNbhd.trans ModalFormula.satisfies_dia), h₃]
/-- Swapped-modality Kripke satisfaction `SatisfiesSwapDiaBox R V w φ` agrees with standard
Kripke satisfaction of `(UniformReplacement.table2UR 18).applyFormula φ`. -/
theorem satisfiesSwapDiaBox_iff_satisfies_applyFormula_table2UR_18 (R : SetRel W W)
    (V : K → Set W) (w : W) (φ : ModalFormula K) : SatisfiesSwapDiaBox R V w φ ↔
      ((UniformReplacement.table2UR 18).applyFormula φ).Satisfies R V w := by
  have he (a b c) : (UniformReplacement.table2UR 18).eta a b c = !c := by
    rw [UniformReplacement.eta_table2UR]; rfl
  induction φ generalizing w with
  | dia ψ ih =>
    simp only [SatisfiesSwapDiaBox, UniformReplacement.applyFormula_dia, sat_single, he,
      Bool.not_eq_true', dFalse, not_exists, not_and, not_not]
    exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ ih u
  | box ψ ih =>
    simp only [SatisfiesSwapDiaBox, UniformReplacement.applyFormula_box, ModalFormula.satisfies_neg,
      sat_single, he, Bool.not_eq_true', dFalse, not_not]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u
  | _ => simp_all [SatisfiesSwapDiaBox]
/-- Negated-target Kripke satisfaction `SatisfiesNegTargetDia R V w φ` agrees with standard
Kripke satisfaction of `(UniformReplacement.table2UR 12).applyFormula φ`. -/
theorem satisfiesNegTargetDia_iff_satisfies_applyFormula_table2UR_12 (R : SetRel W W)
    (V : K → Set W) (w : W) (φ : ModalFormula K) : SatisfiesNegTargetDia R V w φ ↔
      ((UniformReplacement.table2UR 12).applyFormula φ).Satisfies R V w := by
  have he (a b c) : (UniformReplacement.table2UR 12).eta a b c = c := by
    rw [UniformReplacement.eta_table2UR]; rfl
  induction φ generalizing w with
  | dia ψ ih =>
    simp only [SatisfiesNegTargetDia, UniformReplacement.applyFormula_dia, sat_single, he, dTrue]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ (ih u).not
  | box ψ ih =>
    simp only [SatisfiesNegTargetDia, UniformReplacement.applyFormula_box,
      ModalFormula.satisfies_neg, sat_single, he, dTrue, not_not, not_exists, not_and]
    exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ (ih u).not
  | _ => simp_all [SatisfiesNegTargetDia]
/-- Negated-modality Kripke satisfaction `SatisfiesNegModalityDia R V w φ` agrees with standard
Kripke satisfaction of `(UniformReplacement.table2UR 6).applyFormula φ`. -/
theorem satisfiesNegModalityDia_iff_satisfies_applyFormula_table2UR_6 (R : SetRel W W)
    (V : K → Set W) (w : W) (φ : ModalFormula K) : SatisfiesNegModalityDia R V w φ ↔
      ((UniformReplacement.table2UR 6).applyFormula φ).Satisfies R V w := by
  have he (a b c) : (UniformReplacement.table2UR 6).eta a b c = !b := by
    rw [UniformReplacement.eta_table2UR]; rfl
  induction φ generalizing w with
  | dia ψ ih =>
    simp only [SatisfiesNegModalityDia, UniformReplacement.applyFormula_dia, sat_single, he,
      Bool.not_eq_true', dFalse]
    exact not_congr (exists_congr fun u ↦ and_congr_right fun _ ↦ ih u)
  | box ψ ih =>
    simp only [SatisfiesNegModalityDia, UniformReplacement.applyFormula_box,
      ModalFormula.satisfies_neg, sat_single, he, Bool.not_eq_true', dFalse, not_not]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ (ih u).not
  | _ => simp_all [SatisfiesNegModalityDia]
private lemma mem_mapLogic_involution_toNbhd_iff {S : (K → Set W) → W → ModalFormula K → Prop}
    (i : Fin 24) (hi : UniformReplacement.table2InvIdx i = i) (R : SetRel W W)
    (φ : ModalFormula K)
    (hS : ∀ V w, S V w φ ↔ ((UniformReplacement.table2UR i).applyFormula φ).Satisfies R V w) :
    φ ∈ (UniformReplacement.table2PrimeUR i).mapLogic (ClassicalModalLogic.ofNbhdFrame R.toNbhd) ↔
      ∀ (V : K → Set W) (w : W), S V w φ := by
  rw [PrimeUR.mem_mapLogic_iff, UniformReplacement.inv_table2PrimeUR, hi,
    UniformReplacement.val_table2PrimeUR, ClassicalModalLogic.mem_ofNbhdFrame,
    ModalFormula.smValidOnFrame_toNbhd, ModalFormula.validOnFrame_iff]
  exact forall_congr' fun V ↦ forall_congr' fun w ↦ (hS V w).symm
/-- For any relational frame `R : SetRel W W`, membership in the
`UniformReplacement.table2PrimeUR 18`-transform of `ClassicalModalLogic.ofNbhdFrame R.toNbhd`
is characterized by validity under `SatisfiesSwapDiaBox R`. -/
theorem mem_mapLogic_table2PrimeUR_18_ofNbhdFrame_toNbhd_iff (R : SetRel W W)
    (φ : ModalFormula K) : φ ∈ (UniformReplacement.table2PrimeUR 18).mapLogic
      (ClassicalModalLogic.ofNbhdFrame R.toNbhd) ↔ ∀ V w, SatisfiesSwapDiaBox R V w φ :=
  mem_mapLogic_involution_toNbhd_iff 18 (by rw [UniformReplacement.table2InvIdx_def]; rfl) R φ
    fun V w ↦ satisfiesSwapDiaBox_iff_satisfies_applyFormula_table2UR_18 R V w φ
/-- For any relational frame `R : SetRel W W`, membership in the
`UniformReplacement.table2PrimeUR 12`-transform of `ClassicalModalLogic.ofNbhdFrame R.toNbhd`
is characterized by validity under `SatisfiesNegTargetDia R`. -/
theorem mem_mapLogic_table2PrimeUR_12_ofNbhdFrame_toNbhd_iff (R : SetRel W W)
    (φ : ModalFormula K) : φ ∈ (UniformReplacement.table2PrimeUR 12).mapLogic
      (ClassicalModalLogic.ofNbhdFrame R.toNbhd) ↔ ∀ V w, SatisfiesNegTargetDia R V w φ :=
  mem_mapLogic_involution_toNbhd_iff 12 (by rw [UniformReplacement.table2InvIdx_def]; rfl) R φ
    fun V w ↦ satisfiesNegTargetDia_iff_satisfies_applyFormula_table2UR_12 R V w φ
/-- For any relational frame `R : SetRel W W`, membership in the
`UniformReplacement.table2PrimeUR 6`-transform of `ClassicalModalLogic.ofNbhdFrame R.toNbhd`
is characterized by validity under `SatisfiesNegModalityDia R`. -/
theorem mem_mapLogic_table2PrimeUR_6_ofNbhdFrame_toNbhd_iff (R : SetRel W W)
    (φ : ModalFormula K) : φ ∈ (UniformReplacement.table2PrimeUR 6).mapLogic
      (ClassicalModalLogic.ofNbhdFrame R.toNbhd) ↔ ∀ V w, SatisfiesNegModalityDia R V w φ :=
  mem_mapLogic_involution_toNbhd_iff 6 (by rw [UniformReplacement.table2InvIdx_def]; rfl) R φ
    fun V w ↦ satisfiesNegModalityDia_iff_satisfies_applyFormula_table2UR_6 R V w φ
/-- For any variable type `K`, the formula `ModalFormula.bot.dia` ($\Diamond\bot$) belongs to
the `UniformReplacement.table2PrimeUR 6`-transform of `ClassicalModalLogic.normalK K`. -/
theorem bot_dia_mem_mapLogic_table2PrimeUR_6_normalK :
    (ModalFormula.bot : ModalFormula K).dia ∈
      (UniformReplacement.table2PrimeUR 6).mapLogic (ClassicalModalLogic.normalK K) := by
  rw [PrimeUR.mem_mapLogic_iff, UniformReplacement.inv_table2PrimeUR,
    show UniformReplacement.table2InvIdx 6 = 6 by rw [UniformReplacement.table2InvIdx_def]; rfl,
    UniformReplacement.val_table2PrimeUR, UniformReplacement.applyFormula_dia,
    UniformReplacement.applyFormula_bot]
  have heq := equiv_of_bot
    (UniformReplacement.equiv_bot_applySingle_table2DiaFormula 6 (.bot : ModalFormula K))
    (ClassicalModalLogic.normalK K)
  rw [show UniformReplacement.table2DiaFormula 6 (.bot : ModalFormula K) =
    (.bot : ModalFormula K).dia.neg by rw [UniformReplacement.table2DiaFormula_def]; rfl] at heq
  let K0 := ClassicalModalLogic.normalK K
  exact heq.mpr <| mp₃ (K0.box_dual .top)
    (K0.re_dia (φ := (.top : ModalFormula K).neg) (ψ := .bot) (K0.prop_taut (by grind)))
    ClassicalModalLogic.top_box_mem_normalK (by grind)
/-- On the empty Kripke frame on `Unit`, `ModalFormula.bot.dia` ($\Diamond\bot$) is refuted at
`()` under `SatisfiesNegTargetDia`, separating `SatisfiesNegTargetDia` from
`UniformReplacement.table2PrimeUR 6` on `ClassicalModalLogic.normalK ℕ`. -/
theorem not_satisfiesNegTargetDia_empty_bot_dia :
    ¬ SatisfiesNegTargetDia (∅ : SetRel Unit Unit) (fun _ : ℕ ↦ ∅) () (.dia .bot) := by
  simp [SatisfiesNegTargetDia]
end CoatomsAndTransforms
end Papers.arxiv_2103_12709
end
