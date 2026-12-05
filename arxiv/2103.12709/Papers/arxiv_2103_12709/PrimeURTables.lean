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

public import Papers.arxiv_2103_12709.UniformReplacements

/-!
# Prime Uniform Replacements, Symmetric Group Isomorphism, and Explicit Tables

The four atomic modal states $\{\mathrm{W}, \mathrm{D}, \mathrm{C}, \mathrm{V}\}$ of the
variable-free degree-$1$ context $\mathbf{E}[0, 1]$, the $256$-element endomorphism monoid
isomorphism $\mathcal{R}(1) \cong \mathrm{End}(\mathrm{Bool} \times \mathrm{Bool}) \cong
\mathrm{End}(\{\mathrm{W}, \mathrm{D}, \mathrm{C}, \mathrm{V}\})$, the $24$-element group
$\mathcal{R}_p(1)$ of prime uniform replacements isomorphic to $\mathrm{S}_4$, explicit compact
$\Diamond$- and $\Box$-formulas and inverses for $\varrho_0, \dots, \varrho_{23}$, and
complemental-argument product expansions, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.E01Atom`, `Papers.arxiv_2103_12709.E01Atom.equivBoolProd`,
  `Papers.arxiv_2103_12709.E01Atom.equivFin4`, `Papers.arxiv_2103_12709.E01Atom.toFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.toBoolPairEnd`,
  `Papers.arxiv_2103_12709.UniformReplacement.toE01End`,
  `Papers.arxiv_2103_12709.UniformReplacement.card_uniformReplacement`.
- `Papers.arxiv_2103_12709.PrimeUR`, `Papers.arxiv_2103_12709.PrimeUR.mulEquivPermBoolProd`,
  `Papers.arxiv_2103_12709.PrimeUR.mulEquivPermE01Atom`,
  `Papers.arxiv_2103_12709.PrimeUR.mulEquivPermFin4`,
  `Papers.arxiv_2103_12709.PrimeUR.card_primeUR`,
  `Papers.arxiv_2103_12709.E01Atom.smSatisfies_applyFormula_toFormula`,
  `Papers.arxiv_2103_12709.E01Atom.equiv_bot_applyFormula_toFormula`.
- `Papers.arxiv_2103_12709.UniformReplacement.table2UR`,
  `Papers.arxiv_2103_12709.UniformReplacement.table2InvIdx`,
  `Papers.arxiv_2103_12709.UniformReplacement.table2S4Tuple`,
  `Papers.arxiv_2103_12709.UniformReplacement.table2DiaFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.table2BoxFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.table2PrimeUR`,
  `Papers.arxiv_2103_12709.UniformReplacement.table2PrimeUR_bijective`,
  `Papers.arxiv_2103_12709.UniformReplacement.setOf_isUnit_eq_range_table2UR`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_bot_applySingle_table2DiaFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_bot_neg_applySingle_neg_table2BoxFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_bot_toFormula_applyFormula_table2UR`.
- `Papers.arxiv_2103_12709.signedDiaPair`, `Papers.arxiv_2103_12709.PrimeUR.pairPerm`,
  `Papers.arxiv_2103_12709.PrimeUR.equiv_bot_primeUR_complemental_pair`,
  `Papers.arxiv_2103_12709.PrimeUR.table3Formula`,
  `Papers.arxiv_2103_12709.PrimeUR.equiv_bot_table3Formula`.

## Source correspondence

- `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`), Section 4,
  monoid $\mathcal{R}(1)$ of cardinality $256$, Table 2, Theorem 11, Equation `(\ref{eq:MeM!e})`,
  and Table 3 (lines 1214–1447): `E01Atom`, `UniformReplacement.toBoolPairEnd`,
  `UniformReplacement.toE01End`, `UniformReplacement.card_uniformReplacement`, `PrimeUR`,
  `PrimeUR.mulEquivPermBoolProd`, `PrimeUR.mulEquivPermE01Atom`, `PrimeUR.mulEquivPermFin4`,
  `PrimeUR.card_primeUR`, `E01Atom.smSatisfies_applyFormula_toFormula`,
  `E01Atom.equiv_bot_applyFormula_toFormula`, `UniformReplacement.table2UR`,
  `UniformReplacement.table2InvIdx`, `UniformReplacement.table2S4Tuple`,
  `UniformReplacement.table2UR_injective`, `UniformReplacement.table2UR_mul_inv`,
  `UniformReplacement.table2PrimeUR_bijective`,
  `UniformReplacement.setOf_isUnit_eq_range_table2UR`,
  `UniformReplacement.equiv_bot_applySingle_table2DiaFormula`,
  `UniformReplacement.equiv_bot_neg_applySingle_neg_table2BoxFormula`,
  `UniformReplacement.equiv_bot_toFormula_applyFormula_table2UR`, `signedDiaPair`,
  `PrimeUR.pairPerm`, `PrimeUR.equiv_bot_primeUR_complemental_pair`, `PrimeUR.table3Formula`,
  `PrimeUR.equiv_bot_table3Formula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12709

open ModalLogic

section PrimeUniformReplacementsAndSymmetricGroup
universe u w

/-- The four atomic modal states $\mathrm{W}, \mathrm{D}, \mathrm{C}, \mathrm{V}$ of the
variable-free degree-$1$ context $\mathbf{E}[0, 1]$, encoding the truth-value pairs of
$(\Diamond\top, \Diamond\bot)$. -/
inductive E01Atom : Type
  /-- Atom $\mathrm{W} = \Diamond\top \land \Diamond\bot$, state `(true, true)`. -/
  | W
  /-- Atom $\mathrm{D} = \Diamond\top \land \neg\Diamond\bot$, state `(true, false)`. -/
  | D
  /-- Atom $\mathrm{C} = \neg\Diamond\top \land \Diamond\bot$, state `(false, true)`. -/
  | C
  /-- Atom $\mathrm{V} = \neg\Diamond\top \land \neg\Diamond\bot$, state `(false, false)`. -/
  | V
  deriving DecidableEq

namespace E01Atom

/-- Default $\mathbf{E}[0, 1]$ atom `E01Atom.W`. -/
instance instInhabited : Inhabited E01Atom := ⟨.W⟩

/-- Canonical bijection between `E01Atom` and `Bool × Bool`, sending $\mathrm{W} \mapsto
(\mathrm{true}, \mathrm{true})$, $\mathrm{D} \mapsto (\mathrm{true}, \mathrm{false})$,
$\mathrm{C} \mapsto (\mathrm{false}, \mathrm{true})$, and $\mathrm{V} \mapsto (\mathrm{false},
\mathrm{false})$. -/
def equivBoolProd : E01Atom ≃ Bool × Bool where
  toFun | .W => (true, true) | .D => (true, false) | .C => (false, true) | .V => (false, false)
  invFun | (true, true) => .W | (true, false) => .D | (false, true) => .C | (false, false) => .V
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ⟨_ | _, _ | _⟩ <;> rfl

@[simp, grind =] theorem equivBoolProd_W : equivBoolProd .W = (true, true) := by rfl
@[simp, grind =] theorem equivBoolProd_D : equivBoolProd .D = (true, false) := by rfl
@[simp, grind =] theorem equivBoolProd_C : equivBoolProd .C = (false, true) := by rfl
@[simp, grind =] theorem equivBoolProd_V : equivBoolProd .V = (false, false) := by rfl
@[simp, grind =] theorem equivBoolProd_symm_tt : equivBoolProd.symm (true, true) = .W := by rfl
@[simp, grind =] theorem equivBoolProd_symm_tf : equivBoolProd.symm (true, false) = .D := by rfl
@[simp, grind =] theorem equivBoolProd_symm_ft : equivBoolProd.symm (false, true) = .C := by rfl
@[simp, grind =] theorem equivBoolProd_symm_ff : equivBoolProd.symm (false, false) = .V := by rfl

/-- Finite enumeration of `E01Atom` transported along `E01Atom.equivBoolProd`. -/
instance instFintype : Fintype E01Atom := Fintype.ofEquiv (Bool × Bool) equivBoolProd.symm

/-- Canonical bijection between `E01Atom` and `Fin 4` ($\mathrm{W} \mapsto 0$, $\mathrm{D} \mapsto
1$, $\mathrm{C} \mapsto 2$, $\mathrm{V} \mapsto 3$). -/
def equivFin4 : E01Atom ≃ Fin 4 where
  toFun | .W => 0 | .D => 1 | .C => 2 | .V => 3
  invFun | 0 => .W | 1 => .D | 2 => .C | 3 => .V
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega

@[simp, grind =] theorem equivFin4_W : equivFin4 .W = 0 := by rfl
@[simp, grind =] theorem equivFin4_D : equivFin4 .D = 1 := by rfl
@[simp, grind =] theorem equivFin4_C : equivFin4 .C = 2 := by rfl
@[simp, grind =] theorem equivFin4_V : equivFin4 .V = 3 := by rfl
@[simp, grind =] theorem equivFin4_symm_zero : equivFin4.symm 0 = .W := by rfl
@[simp, grind =] theorem equivFin4_symm_one : equivFin4.symm 1 = .D := by rfl
@[simp, grind =] theorem equivFin4_symm_two : equivFin4.symm 2 = .C := by rfl
@[simp, grind =] theorem equivFin4_symm_three : equivFin4.symm 3 = .V := by rfl

/-- `E01Atom` has cardinality $4$. -/
@[simp] theorem card_e01Atom : Fintype.card E01Atom = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Defining variable-free degree-$1$ modal formula of an `E01Atom`. -/
def toFormula {K : Type u} : E01Atom → ModalFormula K
  | .W => ModalFormula.top.dia.and ModalFormula.bot.dia
  | .D => ModalFormula.top.dia.and ModalFormula.bot.dia.neg
  | .C => ModalFormula.top.dia.neg.and ModalFormula.bot.dia
  | .V => ModalFormula.top.dia.neg.and ModalFormula.bot.dia.neg

lemma toFormula_def {K : Type u} (A : E01Atom) :
    (A.toFormula : ModalFormula K) = match A with
      | .W => ModalFormula.top.dia.and ModalFormula.bot.dia
      | .D => ModalFormula.top.dia.and ModalFormula.bot.dia.neg
      | .C => ModalFormula.top.dia.neg.and ModalFormula.bot.dia
      | .V => ModalFormula.top.dia.neg.and ModalFormula.bot.dia.neg := by cases A <;> rfl

@[simp, grind =] theorem toFormula_W {K : Type u} :
    (E01Atom.W.toFormula : ModalFormula K) = ModalFormula.top.dia.and ModalFormula.bot.dia := by rfl
@[simp, grind =] theorem toFormula_D {K : Type u} :
    (E01Atom.D.toFormula : ModalFormula K) =
      ModalFormula.top.dia.and ModalFormula.bot.dia.neg := by rfl
@[simp, grind =] theorem toFormula_C {K : Type u} :
    (E01Atom.C.toFormula : ModalFormula K) =
      ModalFormula.top.dia.neg.and ModalFormula.bot.dia := by rfl
@[simp, grind =] theorem toFormula_V {K : Type u} :
    (E01Atom.V.toFormula : ModalFormula K) =
      ModalFormula.top.dia.neg.and ModalFormula.bot.dia.neg := by rfl
@[simp, grind =] theorem modalDepth_toFormula {K : Type u} (A : E01Atom) :
    (A.toFormula : ModalFormula K).modalDepth = 1 := by cases A <;> simp
@[simp, grind =] theorem varList_toFormula {K : Type u} (A : E01Atom) :
    (A.toFormula : ModalFormula K).varList = [] := by cases A <;> simp

/-- A world $w$ satisfies `A.toFormula` iff its $(\Diamond\top, \Diamond\bot)$ Boolean truth-value
pair equals `E01Atom.equivBoolProd A`. -/
@[simp, grind =] theorem smSatisfies_toFormula {K : Type u} {W : Type w} (A : E01Atom)
    (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    (A.toFormula : ModalFormula K).SmSatisfies N V w ↔
      (@decide ((ModalFormula.top : ModalFormula K).dia.SmSatisfies N V w) (Classical.dec _),
        @decide ((ModalFormula.bot : ModalFormula K).dia.SmSatisfies N V w) (Classical.dec _)) =
        equivBoolProd A := by
  cases A <;> simp

end E01Atom

namespace UniformReplacement

/-- Monoid isomorphism $\mathcal{R}(1) \simeq^* \mathrm{End}(\mathrm{Bool} \times \mathrm{Bool})$
sending `ρ` to `(b₁, b₀) ↦ (ρ.eta true b₁ b₀, ρ.eta false b₀ b₁)`. -/
def toBoolPairEnd : UniformReplacement ≃* Function.End (Bool × Bool) where
  toFun ρ p := (ρ.eta true p.1 p.2, ρ.eta false p.2 p.1)
  invFun f := ⟨fun a b c ↦ if a then (f (b, c)).1 else (f (c, b)).2⟩
  left_inv ρ := by ext a b c; cases a <;> rfl
  right_inv f := funext fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := funext fun ⟨_, _⟩ ↦ Prod.ext (eta_mul _ _ _ _ _) (eta_mul _ _ _ _ _)

@[simp, grind =] theorem toBoolPairEnd_apply (ρ : UniformReplacement) (p : Bool × Bool) :
    toBoolPairEnd ρ p = (ρ.eta true p.1 p.2, ρ.eta false p.2 p.1) := by rfl
@[simp, grind =] theorem toBoolPairEnd_symm_eta (f : Function.End (Bool × Bool)) (a b c : Bool) :
    (toBoolPairEnd.symm f).eta a b c = if a then (f (b, c)).1 else (f (c, b)).2 := by rfl

/-- Monoid isomorphism $\mathcal{R}(1) \simeq^* \mathrm{End}(\mathrm{E01Atom})$ obtained by
transporting `UniformReplacement.toBoolPairEnd` along `E01Atom.equivBoolProd`. -/
def toE01End : UniformReplacement ≃* Function.End E01Atom where
  toFun ρ A := E01Atom.equivBoolProd.symm (toBoolPairEnd ρ (E01Atom.equivBoolProd A))
  invFun g := toBoolPairEnd.symm
    (fun p : Bool × Bool ↦ E01Atom.equivBoolProd (g (E01Atom.equivBoolProd.symm p)))
  left_inv ρ := by ext a b c; cases a <;> simp <;> rfl
  right_inv g := funext fun A ↦ by cases A <;> exact E01Atom.equivBoolProd.symm_apply_apply _
  map_mul' ρ ρ' := funext fun A ↦ by
    change E01Atom.equivBoolProd.symm (toBoolPairEnd (ρ * ρ') (E01Atom.equivBoolProd A)) =
      E01Atom.equivBoolProd.symm (toBoolPairEnd ρ (E01Atom.equivBoolProd
        (E01Atom.equivBoolProd.symm (toBoolPairEnd ρ' (E01Atom.equivBoolProd A)))))
    rw [Equiv.apply_symm_apply, map_mul]; rfl

@[simp, grind =] theorem toE01End_apply (ρ : UniformReplacement) (A : E01Atom) :
    toE01End ρ A = E01Atom.equivBoolProd.symm (toBoolPairEnd ρ (E01Atom.equivBoolProd A)) := by rfl

/-- There are $256$ level-$1$ uniform replacements in $\mathcal{R}(1)$. -/
theorem card_uniformReplacement : Fintype.card UniformReplacement = 256 := by
  let e : UniformReplacement ≃ ((Bool × Bool) → (Bool × Bool)) := toBoolPairEnd.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]; rfl

end UniformReplacement

/-- The group $\mathcal{R}_p(1) = \mathrm{Units}(\mathcal{R}(1))$ of invertible (*prime*) level-$1$
uniform replacements. -/
abbrev PrimeUR : Type := UniformReplacementˣ

namespace PrimeUR

/-- Group isomorphism $\mathcal{R}_p(1) \simeq^* \mathrm{Perm}(\mathrm{Bool} \times
\mathrm{Bool})$. -/
def mulEquivPermBoolProd : PrimeUR ≃* Equiv.Perm (Bool × Bool) where
  toFun ϱ :=
    { toFun := UniformReplacement.toBoolPairEnd ϱ.val
      invFun := UniformReplacement.toBoolPairEnd ϱ⁻¹.val
      left_inv := fun p ↦ by
        have h := congrFun (map_mul UniformReplacement.toBoolPairEnd ϱ⁻¹.val ϱ.val) p
        rw [Units.inv_mul, map_one] at h; exact h.symm
      right_inv := fun p ↦ by
        have h := congrFun (map_mul UniformReplacement.toBoolPairEnd ϱ.val ϱ⁻¹.val) p
        rw [Units.mul_inv, map_one] at h; exact h.symm }
  invFun e :=
    let fe : Function.End (Bool × Bool) := ⇑e; let feInv : Function.End (Bool × Bool) := ⇑e.symm
    { val := UniformReplacement.toBoolPairEnd.symm fe
      inv := UniformReplacement.toBoolPairEnd.symm feInv
      val_inv := by
        rw [← map_mul]
        exact UniformReplacement.toBoolPairEnd.symm.map_eq_one_iff.mpr e.self_comp_symm
      inv_val := by
        rw [← map_mul]
        exact UniformReplacement.toBoolPairEnd.symm.map_eq_one_iff.mpr e.symm_comp_self }
  left_inv ϱ := Units.ext (UniformReplacement.toBoolPairEnd.symm_apply_apply ϱ.val)
  right_inv e := Equiv.ext fun p ↦
    congrFun (UniformReplacement.toBoolPairEnd.apply_symm_apply (⇑e : Function.End _)) p
  map_mul' ϱ₁ ϱ₂ := Equiv.ext fun p ↦
    congrFun (map_mul UniformReplacement.toBoolPairEnd ϱ₁.val ϱ₂.val) p

@[simp, grind =] theorem mulEquivPermBoolProd_apply (ϱ : PrimeUR) (p : Bool × Bool) :
    mulEquivPermBoolProd ϱ p = UniformReplacement.toBoolPairEnd ϱ.val p := by rfl
@[simp, grind =] theorem mulEquivPermBoolProd_symm_val (e : Equiv.Perm (Bool × Bool)) :
    (mulEquivPermBoolProd.symm e).val =
      UniformReplacement.toBoolPairEnd.symm (⇑e : Function.End (Bool × Bool)) := by rfl

/-- Group isomorphism $\mathcal{R}_p(1) \simeq^* \mathrm{Perm}(\mathrm{E01Atom})$ describing the
induced permutation action on $\{\mathrm{W}, \mathrm{D}, \mathrm{C}, \mathrm{V}\}$. -/
def mulEquivPermE01Atom : PrimeUR ≃* Equiv.Perm E01Atom :=
  mulEquivPermBoolProd.trans (Equiv.permCongrHom E01Atom.equivBoolProd.symm)

@[simp, grind =] theorem mulEquivPermE01Atom_apply (ϱ : PrimeUR) (A : E01Atom) :
    mulEquivPermE01Atom ϱ A = UniformReplacement.toE01End ϱ.val A := by rfl

/-- Group isomorphism $\mathcal{R}_p(1) \simeq^* \mathrm{Perm}(\mathrm{Fin}\ 4)$ between the group
of prime uniform replacements and the symmetric group $\mathrm{S}_4$. -/
def mulEquivPermFin4 : PrimeUR ≃* Equiv.Perm (Fin 4) :=
  mulEquivPermE01Atom.trans (Equiv.permCongrHom E01Atom.equivFin4)

@[simp, grind =] theorem mulEquivPermFin4_apply (ϱ : PrimeUR) (i : Fin 4) :
    mulEquivPermFin4 ϱ i =
      E01Atom.equivFin4 (mulEquivPermE01Atom ϱ (E01Atom.equivFin4.symm i)) := by rfl

/-- Finite enumeration of `PrimeUR` transported from `Equiv.Perm (Bool × Bool)`. -/
instance instFintype : Fintype PrimeUR :=
  Fintype.ofEquiv (Equiv.Perm (Bool × Bool)) mulEquivPermBoolProd.symm.toEquiv

/-- There are $24$ prime uniform replacements in $\mathcal{R}_p(1)$. -/
theorem card_primeUR : Fintype.card PrimeUR = 24 := by
  rw [Fintype.card_congr mulEquivPermFin4.toEquiv, Fintype.card_perm, Fintype.card_fin]
  rfl

end PrimeUR

namespace E01Atom

/-- Under any uniform replacement `ρ`, a world $w$ satisfies `ρ.applyFormula A.toFormula` iff
`UniformReplacement.toE01End ρ` maps the $\mathbf{E}[0, 1]$ state of $w$ to `A`. -/
theorem smSatisfies_applyFormula_toFormula {K : Type u} {W : Type w} (A : E01Atom)
    (ρ : UniformReplacement) (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    (ρ.applyFormula (A.toFormula : ModalFormula K)).SmSatisfies N V w ↔
      UniformReplacement.toE01End ρ
        (equivBoolProd.symm
          (@decide ((ModalFormula.top : ModalFormula K).dia.SmSatisfies N V w) (Classical.dec _),
           @decide ((ModalFormula.bot : ModalFormula K).dia.SmSatisfies N V w)
             (Classical.dec _))) = A := by
  have htop_neg : @decide ((ModalFormula.top : ModalFormula K).neg.dia.SmSatisfies N V w)
      (Classical.dec _) =
      @decide ((ModalFormula.bot : ModalFormula K).dia.SmSatisfies N V w) (Classical.dec _) :=
    @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr
      (by simp [ModalFormula.smSatisfies_dia])
  have hbot_neg : @decide ((ModalFormula.bot : ModalFormula K).neg.dia.SmSatisfies N V w)
      (Classical.dec _) =
      @decide ((ModalFormula.top : ModalFormula K).dia.SmSatisfies N V w) (Classical.dec _) :=
    @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr
      (by simp [ModalFormula.smSatisfies_dia])
  rw [UniformReplacement.toE01End_apply, Equiv.apply_symm_apply, Equiv.symm_apply_eq,
    UniformReplacement.toBoolPairEnd_apply]
  cases A <;> simp [htop_neg, hbot_neg]

/-- Every prime uniform replacement `ϱ` permutes the four $\mathbf{E}[0, 1]$ atom formulas up to
$\mathbf{E}$-equiprovability via `(PrimeUR.mulEquivPermE01Atom ϱ)⁻¹`. -/
theorem equiv_bot_applyFormula_toFormula {K : Type u} (ϱ : PrimeUR) (A : E01Atom) :
    (⊥ : ClassicalModalLogic K).Equiv (ϱ.val.applyFormula (A.toFormula : ModalFormula K))
      (((PrimeUR.mulEquivPermE01Atom ϱ)⁻¹ A).toFormula) := by
  refine ClassicalModalLogic.equiv_iff.mpr
    (ClassicalModalLogic.mem_bot_iff_smValid.mpr (ModalFormula.smValid_iff.mpr fun W N V w ↦ ?_))
  rw [ModalFormula.smSatisfies_biff, smSatisfies_applyFormula_toFormula,
    smSatisfies_toFormula, ← PrimeUR.mulEquivPermE01Atom_apply,
    ← Equiv.Perm.eq_inv_iff_eq, ← equivBoolProd.symm.injective.eq_iff, Equiv.symm_apply_apply]

end E01Atom

namespace UniformReplacement

/-- Explicit enumeration $\varrho_0, \dots, \varrho_{23}$ of the $24$ prime level-$1$ uniform
replacements in $\mathcal{R}(1)$. -/
def table2UR (i : Fin 24) : UniformReplacement :=
  match i.val with
  | 0 => ⟨fun _ b _ ↦ b⟩ | 1 => ⟨fun a b _ ↦ b == a⟩
  | 2 => ⟨fun a b c ↦ b == (a || c)⟩ | 3 => ⟨fun a b c ↦ b == (a || !c)⟩
  | 4 => ⟨fun a b c ↦ b == (!a || c)⟩ | 5 => ⟨fun a b c ↦ b == (!a || !c)⟩
  | 6 => ⟨fun _ b _ ↦ !b⟩ | 7 => ⟨fun a b _ ↦ (!b) == a⟩
  | 8 => ⟨fun a b c ↦ (!b) == (a || c)⟩ | 9 => ⟨fun a b c ↦ (!b) == (a || !c)⟩
  | 10 => ⟨fun a b c ↦ (!b) == (!a || c)⟩ | 11 => ⟨fun a b c ↦ (!b) == (!a || !c)⟩
  | 12 => ⟨fun _ _ c ↦ c⟩ | 13 => ⟨fun a _ c ↦ c == a⟩
  | 14 => ⟨fun a b c ↦ c == (a || b)⟩ | 15 => ⟨fun a b c ↦ c == (a || !b)⟩
  | 16 => ⟨fun a b c ↦ c == (!a || b)⟩ | 17 => ⟨fun a b c ↦ c == (!a || !b)⟩
  | 18 => ⟨fun _ _ c ↦ !c⟩ | 19 => ⟨fun a _ c ↦ (!c) == a⟩
  | 20 => ⟨fun a b c ↦ (!c) == (a || b)⟩ | 21 => ⟨fun a b c ↦ (!c) == (a || !b)⟩
  | 22 => ⟨fun a b c ↦ (!c) == (!a || b)⟩ | _ => ⟨fun a b c ↦ (!c) == (!a || !b)⟩

lemma eta_table2UR (i : Fin 24) (a b c : Bool) :
    (table2UR i).eta a b c = match i.val with
      | 0 => b | 1 => b == a | 2 => b == (a || c) | 3 => b == (a || !c)
      | 4 => b == (!a || c) | 5 => b == (!a || !c) | 6 => !b | 7 => (!b) == a
      | 8 => (!b) == (a || c) | 9 => (!b) == (a || !c) | 10 => (!b) == (!a || c)
      | 11 => (!b) == (!a || !c) | 12 => c | 13 => c == a | 14 => c == (a || b)
      | 15 => c == (a || !b) | 16 => c == (!a || b) | 17 => c == (!a || !b)
      | 18 => !c | 19 => (!c) == a | 20 => (!c) == (a || b) | 21 => (!c) == (a || !b)
      | 22 => (!c) == (!a || b) | _ => (!c) == (!a || !b) := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;> rfl

/-- Index map $i \mapsto j$ such that $\varrho_i^{-1} = \varrho_j$ among the $24$ prime uniform
replacements. -/
def table2InvIdx (i : Fin 24) : Fin 24 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 6 | 7 => 7 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10
  | 12 => 12 | 13 => 19 | 14 => 16 | 15 => 17 | 16 => 14 | 17 => 15
  | 18 => 18 | 19 => 13 | 20 => 23 | 21 => 22 | 22 => 21 | _ => 20

lemma table2InvIdx_def (i : Fin 24) :
    table2InvIdx i = match i.val with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
      | 6 => 6 | 7 => 7 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10
      | 12 => 12 | 13 => 19 | 14 => 16 | 15 => 17 | 16 => 14 | 17 => 15
      | 18 => 18 | 19 => 13 | 20 => 23 | 21 => 22 | 22 => 21 | _ => 20 := by rfl

/-- Explicit image $4$-tuples $(\mathrm{W} * \varrho_i, \mathrm{D} * \varrho_i, \mathrm{C} *
\varrho_i, \mathrm{V} * \varrho_i)$ of the four $\mathbf{E}[0, 1]$ atoms under $\varrho_0, \dots,
\varrho_{23}$. -/
def table2S4Tuple (i : Fin 24) : E01Atom × E01Atom × E01Atom × E01Atom :=
  match i.val with
  | 0 => (.W, .D, .C, .V) | 1 => (.D, .W, .V, .C) | 2 => (.W, .D, .V, .C)
  | 3 => (.D, .W, .C, .V) | 4 => (.W, .V, .C, .D) | 5 => (.C, .D, .W, .V)
  | 6 => (.V, .C, .D, .W) | 7 => (.C, .V, .W, .D) | 8 => (.C, .V, .D, .W)
  | 9 => (.V, .C, .W, .D) | 10 => (.D, .C, .V, .W) | 11 => (.V, .W, .D, .C)
  | 12 => (.W, .C, .D, .V) | 13 => (.C, .W, .V, .D) | 14 => (.W, .C, .V, .D)
  | 15 => (.C, .W, .D, .V) | 16 => (.W, .V, .D, .C) | 17 => (.D, .C, .W, .V)
  | 18 => (.V, .D, .C, .W) | 19 => (.D, .V, .W, .C) | 20 => (.D, .V, .C, .W)
  | 21 => (.V, .D, .W, .C) | 22 => (.C, .D, .V, .W) | _ => (.V, .W, .C, .D)

lemma table2S4Tuple_def (i : Fin 24) :
    table2S4Tuple i = match i.val with
      | 0 => (.W, .D, .C, .V) | 1 => (.D, .W, .V, .C) | 2 => (.W, .D, .V, .C)
      | 3 => (.D, .W, .C, .V) | 4 => (.W, .V, .C, .D) | 5 => (.C, .D, .W, .V)
      | 6 => (.V, .C, .D, .W) | 7 => (.C, .V, .W, .D) | 8 => (.C, .V, .D, .W)
      | 9 => (.V, .C, .W, .D) | 10 => (.D, .C, .V, .W) | 11 => (.V, .W, .D, .C)
      | 12 => (.W, .C, .D, .V) | 13 => (.C, .W, .V, .D) | 14 => (.W, .C, .V, .D)
      | 15 => (.C, .W, .D, .V) | 16 => (.W, .V, .D, .C) | 17 => (.D, .C, .W, .V)
      | 18 => (.V, .D, .C, .W) | 19 => (.D, .V, .W, .C) | 20 => (.D, .V, .C, .W)
      | 21 => (.V, .D, .W, .C) | 22 => (.C, .D, .V, .W) | _ => (.V, .W, .C, .D) := by rfl

/-- Explicit compact $\Diamond$-replacement formulas $\varrho_i(\psi)$ for $0 \le i < 24$. -/
def table2DiaFormula {K : Type u} (i : Fin 24) (ψ : ModalFormula K) : ModalFormula K :=
  match i.val with
  | 0 => ψ.dia | 1 => ψ.dia.biff ψ
  | 2 => ψ.dia.biff (ψ.or ψ.neg.dia) | 3 => ψ.dia.biff (ψ.or ψ.neg.dia.neg)
  | 4 => ψ.dia.biff (ψ.neg.or ψ.neg.dia) | 5 => ψ.dia.biff (ψ.neg.or ψ.neg.dia.neg)
  | 6 => ψ.dia.neg | 7 => ψ.dia.neg.biff ψ
  | 8 => ψ.dia.neg.biff (ψ.or ψ.neg.dia) | 9 => ψ.dia.neg.biff (ψ.or ψ.neg.dia.neg)
  | 10 => ψ.dia.neg.biff (ψ.neg.or ψ.neg.dia) | 11 => ψ.dia.neg.biff (ψ.neg.or ψ.neg.dia.neg)
  | 12 => ψ.neg.dia | 13 => ψ.neg.dia.biff ψ
  | 14 => ψ.neg.dia.biff (ψ.or ψ.dia) | 15 => ψ.neg.dia.biff (ψ.or ψ.dia.neg)
  | 16 => ψ.neg.dia.biff (ψ.neg.or ψ.dia) | 17 => ψ.neg.dia.biff (ψ.neg.or ψ.dia.neg)
  | 18 => ψ.neg.dia.neg | 19 => ψ.neg.dia.neg.biff ψ
  | 20 => ψ.neg.dia.neg.biff (ψ.or ψ.dia) | 21 => ψ.neg.dia.neg.biff (ψ.or ψ.dia.neg)
  | 22 => ψ.neg.dia.neg.biff (ψ.neg.or ψ.dia) | _ => ψ.neg.dia.neg.biff (ψ.neg.or ψ.dia.neg)

lemma table2DiaFormula_def {K : Type u} (i : Fin 24) (ψ : ModalFormula K) :
    table2DiaFormula i ψ = match i.val with
      | 0 => ψ.dia | 1 => ψ.dia.biff ψ
      | 2 => ψ.dia.biff (ψ.or ψ.neg.dia) | 3 => ψ.dia.biff (ψ.or ψ.neg.dia.neg)
      | 4 => ψ.dia.biff (ψ.neg.or ψ.neg.dia) | 5 => ψ.dia.biff (ψ.neg.or ψ.neg.dia.neg)
      | 6 => ψ.dia.neg | 7 => ψ.dia.neg.biff ψ
      | 8 => ψ.dia.neg.biff (ψ.or ψ.neg.dia) | 9 => ψ.dia.neg.biff (ψ.or ψ.neg.dia.neg)
      | 10 => ψ.dia.neg.biff (ψ.neg.or ψ.neg.dia) | 11 => ψ.dia.neg.biff (ψ.neg.or ψ.neg.dia.neg)
      | 12 => ψ.neg.dia | 13 => ψ.neg.dia.biff ψ
      | 14 => ψ.neg.dia.biff (ψ.or ψ.dia) | 15 => ψ.neg.dia.biff (ψ.or ψ.dia.neg)
      | 16 => ψ.neg.dia.biff (ψ.neg.or ψ.dia) | 17 => ψ.neg.dia.biff (ψ.neg.or ψ.dia.neg)
      | 18 => ψ.neg.dia.neg | 19 => ψ.neg.dia.neg.biff ψ
      | 20 => ψ.neg.dia.neg.biff (ψ.or ψ.dia) | 21 => ψ.neg.dia.neg.biff (ψ.or ψ.dia.neg)
      | 22 => ψ.neg.dia.neg.biff (ψ.neg.or ψ.dia)
      | _ => ψ.neg.dia.neg.biff (ψ.neg.or ψ.dia.neg) := by rfl

/-- Explicit compact $\Box$-dual replacement formulas $\neg\varrho_i(\neg\psi)$ in terms of $\Box$
for $0 \le i < 24$. -/
def table2BoxFormula {K : Type u} (i : Fin 24) (ψ : ModalFormula K) : ModalFormula K :=
  match i.val with
  | 0 => ψ.box | 1 => ψ.box.biff ψ.neg
  | 2 => ψ.box.biff (ψ.neg.or ψ.neg.box.neg) | 3 => ψ.box.biff (ψ.neg.or ψ.neg.box)
  | 4 => ψ.box.biff (ψ.or ψ.neg.box.neg) | 5 => ψ.box.biff (ψ.or ψ.neg.box)
  | 6 => ψ.box.neg | 7 => ψ.box.neg.biff ψ.neg
  | 8 => ψ.box.neg.biff (ψ.neg.or ψ.neg.box.neg) | 9 => ψ.box.neg.biff (ψ.neg.or ψ.neg.box)
  | 10 => ψ.box.neg.biff (ψ.or ψ.neg.box.neg) | 11 => ψ.box.neg.biff (ψ.or ψ.neg.box)
  | 12 => ψ.neg.box | 13 => ψ.neg.box.biff ψ.neg
  | 14 => ψ.neg.box.biff (ψ.neg.or ψ.box.neg) | 15 => ψ.neg.box.biff (ψ.neg.or ψ.box)
  | 16 => ψ.neg.box.biff (ψ.or ψ.box.neg) | 17 => ψ.neg.box.biff (ψ.or ψ.box)
  | 18 => ψ.neg.box.neg | 19 => ψ.neg.box.neg.biff ψ.neg
  | 20 => ψ.neg.box.neg.biff (ψ.neg.or ψ.box.neg) | 21 => ψ.neg.box.neg.biff (ψ.neg.or ψ.box)
  | 22 => ψ.neg.box.neg.biff (ψ.or ψ.box.neg) | _ => ψ.neg.box.neg.biff (ψ.or ψ.box)

lemma table2BoxFormula_def {K : Type u} (i : Fin 24) (ψ : ModalFormula K) :
    table2BoxFormula i ψ = match i.val with
      | 0 => ψ.box | 1 => ψ.box.biff ψ.neg
      | 2 => ψ.box.biff (ψ.neg.or ψ.neg.box.neg) | 3 => ψ.box.biff (ψ.neg.or ψ.neg.box)
      | 4 => ψ.box.biff (ψ.or ψ.neg.box.neg) | 5 => ψ.box.biff (ψ.or ψ.neg.box)
      | 6 => ψ.box.neg | 7 => ψ.box.neg.biff ψ.neg
      | 8 => ψ.box.neg.biff (ψ.neg.or ψ.neg.box.neg) | 9 => ψ.box.neg.biff (ψ.neg.or ψ.neg.box)
      | 10 => ψ.box.neg.biff (ψ.or ψ.neg.box.neg) | 11 => ψ.box.neg.biff (ψ.or ψ.neg.box)
      | 12 => ψ.neg.box | 13 => ψ.neg.box.biff ψ.neg
      | 14 => ψ.neg.box.biff (ψ.neg.or ψ.box.neg) | 15 => ψ.neg.box.biff (ψ.neg.or ψ.box)
      | 16 => ψ.neg.box.biff (ψ.or ψ.box.neg) | 17 => ψ.neg.box.biff (ψ.or ψ.box)
      | 18 => ψ.neg.box.neg | 19 => ψ.neg.box.neg.biff ψ.neg
      | 20 => ψ.neg.box.neg.biff (ψ.neg.or ψ.box.neg) | 21 => ψ.neg.box.neg.biff (ψ.neg.or ψ.box)
      | 22 => ψ.neg.box.neg.biff (ψ.or ψ.box.neg)
      | _ => ψ.neg.box.neg.biff (ψ.or ψ.box) := by rfl

/-- The zeroth prime uniform replacement $\varrho_0$ equals the monoid identity `1`. -/
@[simp] theorem table2UR_zero : table2UR 0 = 1 := by
  rw [one_def]; rfl

/-- The inverse index map `table2InvIdx` is an involution on `Fin 24`. -/
theorem table2InvIdx_involutive : Function.Involutive table2InvIdx := by
  intro i; revert i; decide

/-- Right inverse identity $\varrho_i \cdot \varrho_{\mathrm{inv}(i)} = 1$ for $0 \le i < 24$. -/
theorem table2UR_mul_inv_right : ∀ i : Fin 24, table2UR i * table2UR (table2InvIdx i) = 1 := by
  intro i; ext a b c; rw [eta_mul, eta_one]; revert i a b c; decide

/-- Left inverse identity $\varrho_{\mathrm{inv}(i)} \cdot \varrho_i = 1$ for $0 \le i < 24$. -/
theorem table2UR_mul_inv_left (i : Fin 24) : table2UR (table2InvIdx i) * table2UR i = 1 := by
  have h := table2UR_mul_inv_right (table2InvIdx i)
  rwa [table2InvIdx_involutive i] at h

/-- Every $\varrho_i$ ($0 \le i < 24$) has two-sided multiplicative inverse
$\varrho_{\mathrm{inv}(i)}$ in `UniformReplacement`. -/
theorem table2UR_mul_inv (i : Fin 24) :
    table2UR i * table2UR (table2InvIdx i) = 1 ∧ table2UR (table2InvIdx i) * table2UR i = 1 :=
  ⟨table2UR_mul_inv_right i, table2UR_mul_inv_left i⟩

/-- Bundled unit `PrimeUR` corresponding to index `i : Fin 24`. -/
def table2PrimeUR (i : Fin 24) : PrimeUR :=
  ⟨table2UR i, table2UR (table2InvIdx i), table2UR_mul_inv_right i, table2UR_mul_inv_left i⟩

lemma table2PrimeUR_def (i : Fin 24) :
    table2PrimeUR i =
      ⟨table2UR i, table2UR (table2InvIdx i),
        table2UR_mul_inv_right i, table2UR_mul_inv_left i⟩ := by rfl

@[simp, grind =] theorem val_table2PrimeUR (i : Fin 24) :
    (table2PrimeUR i).val = table2UR i := by rfl

@[simp, grind =] theorem inv_table2PrimeUR (i : Fin 24) :
    (table2PrimeUR i)⁻¹ = table2PrimeUR (table2InvIdx i) := by ext; rfl

private def s4TupleToFin24 : E01Atom × E01Atom × E01Atom × E01Atom → Fin 24
  | (.W, .D, .C, .V) => 0 | (.D, .W, .V, .C) => 1 | (.W, .D, .V, .C) => 2
  | (.D, .W, .C, .V) => 3 | (.W, .V, .C, .D) => 4 | (.C, .D, .W, .V) => 5
  | (.V, .C, .D, .W) => 6 | (.C, .V, .W, .D) => 7 | (.C, .V, .D, .W) => 8
  | (.V, .C, .W, .D) => 9 | (.D, .C, .V, .W) => 10 | (.V, .W, .D, .C) => 11
  | (.W, .C, .D, .V) => 12 | (.C, .W, .V, .D) => 13 | (.W, .C, .V, .D) => 14
  | (.C, .W, .D, .V) => 15 | (.W, .V, .D, .C) => 16 | (.D, .C, .W, .V) => 17
  | (.V, .D, .C, .W) => 18 | (.D, .V, .W, .C) => 19 | (.D, .V, .C, .W) => 20
  | (.V, .D, .W, .C) => 21 | (.C, .D, .V, .W) => 22 | (.V, .W, .C, .D) => 23
  | _ => 0

private lemma leftInverse_s4TupleToFin24 : Function.LeftInverse s4TupleToFin24 table2S4Tuple := by
  intro i; revert i; decide

/-- The $24$ atom-permutation $4$-tuples in `table2S4Tuple` are pairwise distinct. -/
theorem table2S4Tuple_injective : Function.Injective table2S4Tuple :=
  leftInverse_s4TupleToFin24.injective

/-- For every `i : Fin 24`, `table2S4Tuple i` coincides with the inverse permutation action of
`table2PrimeUR i` on `(W, D, C, V)`. -/
theorem table2S4Tuple_eq_inv_perm (i : Fin 24) :
    table2S4Tuple i =
      ((PrimeUR.mulEquivPermE01Atom (table2PrimeUR i))⁻¹ .W,
       (PrimeUR.mulEquivPermE01Atom (table2PrimeUR i))⁻¹ .D,
       (PrimeUR.mulEquivPermE01Atom (table2PrimeUR i))⁻¹ .C,
       (PrimeUR.mulEquivPermE01Atom (table2PrimeUR i))⁻¹ .V) := by
  simp only [← map_inv, inv_table2PrimeUR, PrimeUR.mulEquivPermE01Atom_apply, val_table2PrimeUR]
  revert i; decide

/-- The enumeration `table2UR : Fin 24 → UniformReplacement` is injective. -/
theorem table2UR_injective : Function.Injective table2UR := by
  intro i j hij
  have hp : table2PrimeUR i = table2PrimeUR j := Units.ext hij
  exact table2S4Tuple_injective
    ((table2S4Tuple_eq_inv_perm i).trans (hp ▸ (table2S4Tuple_eq_inv_perm j).symm))

/-- `table2PrimeUR : Fin 24 → PrimeUR` is a bijection between `Fin 24` and $\mathcal{R}_p(1)$. -/
theorem table2PrimeUR_bijective : Function.Bijective table2PrimeUR :=
  (Fintype.bijective_iff_injective_and_card table2PrimeUR).mpr
    ⟨fun i j h ↦ table2UR_injective (congrArg Units.val h), by
      rw [Fintype.card_fin, PrimeUR.card_primeUR]⟩

/-- A uniform replacement `ρ` is invertible (`IsUnit ρ`) if and only if it belongs to the $24$-item
enumeration `Set.range table2UR`. -/
theorem setOf_isUnit_eq_range_table2UR :
    {ρ : UniformReplacement | IsUnit ρ} = Set.range table2UR := by
  ext ρ
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ (table2PrimeUR i).isUnit⟩
  obtain ⟨i, hi⟩ := table2PrimeUR_bijective.2 h.unit
  exact ⟨i, (congrArg Units.val hi).trans h.unit_spec⟩

private lemma decide_smSatisfies_neg_aux {K : Type u} {W : Type w} (φ : ModalFormula K)
    (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    @decide (φ.neg.SmSatisfies N V w) (Classical.dec _) =
      !(@decide (φ.SmSatisfies N V w) (Classical.dec _)) :=
  Bool.eq_iff_iff.mpr (by simp)

private lemma decide_smSatisfies_neg_neg_dia_aux {K : Type u} {W : Type w} (φ : ModalFormula K)
    (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    @decide (φ.neg.neg.dia.SmSatisfies N V w) (Classical.dec _) =
      @decide (φ.dia.SmSatisfies N V w) (Classical.dec _) :=
  @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr (by simp)

private lemma evalProp_table2DiaFormula {K : Type u} (i : Fin 24) (ψ : ModalFormula K)
    (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool) :
    (table2DiaFormula i ψ).evalProp vVar vBox vDia =
      (table2UR i).eta (ψ.evalProp vVar vBox vDia) (vDia ψ) (vDia ψ.neg) := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;>
    simp [table2DiaFormula, table2UR]

private lemma evalProp_table2BoxFormula_dual {K : Type u} (i : Fin 24) (ψ : ModalFormula K)
    (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool) {b c : Bool}
    (hbe : vBox ψ = !c) (hbne : vBox ψ.neg = !b) :
    (table2BoxFormula i ψ).evalProp vVar vBox vDia =
      !(table2UR i).eta (!(ψ.evalProp vVar vBox vDia)) c b := by
  (rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;> try omega) <;>
    (cases b <;> cases c <;> rcases ha : ψ.evalProp vVar vBox vDia with _ | _ <;>
      simp_all [table2BoxFormula, table2UR])

private lemma evalProp_sm_eq {K : Type u} {W : Type w} (N : W → Set (Set W)) (V : K → Set W)
    (w : W) (φ : ModalFormula K) :
    φ.evalProp (fun k ↦ @decide ((ModalFormula.var k).SmSatisfies N V w) (Classical.dec _))
      (fun θ ↦ !(@decide (θ.neg.dia.SmSatisfies N V w) (Classical.dec _)))
      (fun θ ↦ @decide (θ.dia.SmSatisfies N V w) (Classical.dec _)) =
      @decide (φ.SmSatisfies N V w) (Classical.dec _) := by
  induction φ with
  | var _ | dia _ => rfl
  | top | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact Bool.eq_iff_iff.mpr (by simp [ih₁, ih₂])
  | neg _ ih => exact Bool.eq_iff_iff.mpr (by simp [ih])
  | box _ _ => exact Bool.eq_iff_iff.mpr (by simp)

/-- Each single-step replacement `(table2UR i).applySingle ψ` is $\mathbf{E}$-equiprovable to its
compact $\Diamond$-formula `table2DiaFormula i ψ`. -/
theorem equiv_bot_applySingle_table2DiaFormula {K : Type u} (i : Fin 24) (ψ : ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv ((table2UR i).applySingle ψ) (table2DiaFormula i ψ) := by
  refine ClassicalModalLogic.equiv_iff.mpr
    (ClassicalModalLogic.mem_bot_iff_smValid.mpr (ModalFormula.smValid_iff.mpr fun W N V w ↦ ?_))
  rw [ModalFormula.smSatisfies_biff, smSatisfies_applySingle,
    ← @decide_eq_true_iff ((table2DiaFormula i ψ).SmSatisfies N V w) (Classical.dec _),
    ← evalProp_sm_eq N V w (table2DiaFormula i ψ), evalProp_table2DiaFormula,
    evalProp_sm_eq N V w ψ]

/-- Each negated dual replacement `((table2UR i).applySingle ψ.neg).neg` is
$\mathbf{E}$-equiprovable to its compact $\Box$-dual formula `table2BoxFormula i ψ`. -/
theorem equiv_bot_neg_applySingle_neg_table2BoxFormula {K : Type u} (i : Fin 24)
    (ψ : ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv (((table2UR i).applySingle ψ.neg).neg)
      (table2BoxFormula i ψ) := by
  refine ClassicalModalLogic.equiv_iff.mpr
    (ClassicalModalLogic.mem_bot_iff_smValid.mpr (ModalFormula.smValid_iff.mpr fun W N V w ↦ ?_))
  have h₁ := decide_smSatisfies_neg_aux ψ N V w
  have h₂ := decide_smSatisfies_neg_neg_dia_aux ψ N V w
  rw [ModalFormula.smSatisfies_biff, ModalFormula.smSatisfies_neg,
    smSatisfies_applySingle, h₁, h₂, Bool.not_eq_true, ← Bool.not_eq_true',
    ← @decide_eq_true_iff ((table2BoxFormula i ψ).SmSatisfies N V w) (Classical.dec _),
    ← evalProp_sm_eq N V w (table2BoxFormula i ψ),
    evalProp_table2BoxFormula_dual i ψ _ _ _ rfl (congrArg Bool.not h₂),
    evalProp_sm_eq N V w ψ]

/-- Action of `table2UR i` on the four $\mathbf{E}[0, 1]$ atom formulas `(W, D, C, V)` matches the
four entries of `table2S4Tuple i` up to $\mathbf{E}$-equiprovability. -/
theorem equiv_bot_toFormula_applyFormula_table2UR {K : Type u} (i : Fin 24) :
    (⊥ : ClassicalModalLogic K).Equiv ((table2UR i).applyFormula E01Atom.W.toFormula)
        (table2S4Tuple i).1.toFormula ∧
      (⊥ : ClassicalModalLogic K).Equiv ((table2UR i).applyFormula E01Atom.D.toFormula)
        (table2S4Tuple i).2.1.toFormula ∧
      (⊥ : ClassicalModalLogic K).Equiv ((table2UR i).applyFormula E01Atom.C.toFormula)
        (table2S4Tuple i).2.2.1.toFormula ∧
      (⊥ : ClassicalModalLogic K).Equiv ((table2UR i).applyFormula E01Atom.V.toFormula)
        (table2S4Tuple i).2.2.2.toFormula := by
  rw [table2S4Tuple_eq_inv_perm i]
  exact ⟨E01Atom.equiv_bot_applyFormula_toFormula (table2PrimeUR i) .W,
    E01Atom.equiv_bot_applyFormula_toFormula (table2PrimeUR i) .D,
    E01Atom.equiv_bot_applyFormula_toFormula (table2PrimeUR i) .C,
    E01Atom.equiv_bot_applyFormula_toFormula (table2PrimeUR i) .V⟩

end UniformReplacement

/-- Conjunction $(\text{¡}_{p_1} \Diamond\psi) \land (\text{¡}_{p_2} \Diamond\neg\psi)$ of signed
complemental modal factors determined by a Boolean sign pair `p : Bool × Bool`. -/
def signedDiaPair {K : Type u} (p : Bool × Bool) (ψ : ModalFormula K) : ModalFormula K :=
  (if p.1 then ψ.dia else ψ.dia.neg).and (if p.2 then ψ.neg.dia else ψ.neg.dia.neg)

lemma signedDiaPair_def {K : Type u} (p : Bool × Bool) (ψ : ModalFormula K) :
    signedDiaPair p ψ =
      (if p.1 then ψ.dia else ψ.dia.neg).and
        (if p.2 then ψ.neg.dia else ψ.neg.dia.neg) := by rfl

@[simp, grind =] theorem smSatisfies_signedDiaPair {K : Type u} {W : Type w}
    (p : Bool × Bool) (ψ : ModalFormula K) (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    (signedDiaPair p ψ).SmSatisfies N V w ↔
      (@decide (ψ.dia.SmSatisfies N V w) (Classical.dec _),
        @decide (ψ.neg.dia.SmSatisfies N V w) (Classical.dec _)) = p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [signedDiaPair_def]

namespace PrimeUR

/-- Permutation of `Bool × Bool` induced by a prime uniform replacement `ϱ` at fixed truth value
`a : Bool` of the argument formula, sending `(b, c) ↦ (ϱ.val.eta a b c, ϱ.val.eta (!a) c b)`. -/
def pairPerm (ϱ : PrimeUR) (a : Bool) : Equiv.Perm (Bool × Bool) where
  toFun p := (ϱ.val.eta a p.1 p.2, ϱ.val.eta (!a) p.2 p.1)
  invFun p := (ϱ⁻¹.val.eta a p.1 p.2, ϱ⁻¹.val.eta (!a) p.2 p.1)
  left_inv := fun ⟨b, c⟩ ↦ by
    have h₁ : (ϱ⁻¹.val * ϱ.val).eta a b c = b := by rw [Units.inv_mul, UniformReplacement.eta_one]
    have h₂ : (ϱ⁻¹.val * ϱ.val).eta (!a) c b = c := by
      rw [Units.inv_mul, UniformReplacement.eta_one]
    simp only [UniformReplacement.eta_mul, Bool.not_not] at h₁ h₂; exact Prod.ext h₁ h₂
  right_inv := fun ⟨b, c⟩ ↦ by
    have h₁ : (ϱ.val * ϱ⁻¹.val).eta a b c = b := by rw [Units.mul_inv, UniformReplacement.eta_one]
    have h₂ : (ϱ.val * ϱ⁻¹.val).eta (!a) c b = c := by
      rw [Units.mul_inv, UniformReplacement.eta_one]
    simp only [UniformReplacement.eta_mul, Bool.not_not] at h₁ h₂; exact Prod.ext h₁ h₂

@[simp, grind =] theorem pairPerm_apply (ϱ : PrimeUR) (a : Bool) (p : Bool × Bool) :
    pairPerm ϱ a p = (ϱ.val.eta a p.1 p.2, ϱ.val.eta (!a) p.2 p.1) := by rfl
@[simp, grind =] theorem pairPerm_symm (ϱ : PrimeUR) (a : Bool) :
    (pairPerm ϱ a).symm = pairPerm ϱ⁻¹ a := by rfl
@[simp, grind =] theorem pairPerm_inv (ϱ : PrimeUR) (a : Bool) :
    (pairPerm ϱ a)⁻¹ = pairPerm ϱ⁻¹ a := by rfl
@[simp] theorem pairPerm_one (a : Bool) : pairPerm 1 a = 1 := by
  ext ⟨b, c⟩ <;> simp [UniformReplacement.eta_one]
theorem pairPerm_mul (ϱ₁ ϱ₂ : PrimeUR) (a : Bool) :
    pairPerm (ϱ₁ * ϱ₂) a = pairPerm ϱ₁ a * pairPerm ϱ₂ a := by
  ext ⟨b, c⟩ <;> cases a <;> simp [UniformReplacement.eta_mul]

/-- Complemental-argument product identity in $\mathbf{E}$: for every prime uniform replacement `ϱ`,
Boolean signs `s₁, s₂`, and formula `ψ`, the signed product $(\text{¡}_{s_1}\varrho(\psi)) \land
(\text{¡}_{s_2}\varrho(\neg\psi))$ is $\mathbf{E}$-equiprovable to $(\psi \land
\mathrm{signedDiaPair}(\pi_{\varrho^{-1}, \mathrm{true}}(s_1, s_2), \psi)) \lor (\neg\psi \land
\mathrm{signedDiaPair}(\pi_{\varrho^{-1}, \mathrm{false}}(s_1, s_2), \psi))$. -/
theorem equiv_bot_primeUR_complemental_pair {K : Type u} (ϱ : PrimeUR) (s₁ s₂ : Bool)
    (ψ : ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv
      ((if s₁ then ϱ.val.applySingle ψ else (ϱ.val.applySingle ψ).neg).and
        (if s₂ then ϱ.val.applySingle ψ.neg else (ϱ.val.applySingle ψ.neg).neg))
      ((ψ.and (signedDiaPair (pairPerm ϱ⁻¹ true (s₁, s₂)) ψ)).or
        (ψ.neg.and (signedDiaPair (pairPerm ϱ⁻¹ false (s₁, s₂)) ψ))) := by
  refine ClassicalModalLogic.equiv_iff.mpr
    (ClassicalModalLogic.mem_bot_iff_smValid.mpr (ModalFormula.smValid_iff.mpr fun W N V w ↦ ?_))
  let a := @decide (ψ.SmSatisfies N V w) (Classical.dec _)
  let b := @decide (ψ.dia.SmSatisfies N V w) (Classical.dec _)
  let c := @decide (ψ.neg.dia.SmSatisfies N V w) (Classical.dec _)
  have hneg₁ : @decide (ψ.neg.SmSatisfies N V w) (Classical.dec _) = !a :=
    UniformReplacement.decide_smSatisfies_neg_aux ψ N V w
  have hneg₂ : @decide (ψ.neg.neg.dia.SmSatisfies N V w) (Classical.dec _) = b :=
    UniformReplacement.decide_smSatisfies_neg_neg_dia_aux ψ N V w
  have hlhs₁ : (if s₁ then ϱ.val.applySingle ψ else (ϱ.val.applySingle ψ).neg).SmSatisfies
      N V w ↔ ϱ.val.eta a b c = s₁ := by
    cases s₁ <;> simp [UniformReplacement.smSatisfies_applySingle, a, b, c]
  have hlhs₂ :
      (if s₂ then ϱ.val.applySingle ψ.neg else (ϱ.val.applySingle ψ.neg).neg).SmSatisfies
        N V w ↔ ϱ.val.eta (!a) c b = s₂ := by
    cases s₂ <;> simp [UniformReplacement.smSatisfies_applySingle, hneg₁, hneg₂, c]
  rw [ModalFormula.smSatisfies_biff, ModalFormula.smSatisfies_and, hlhs₁, hlhs₂,
    ← Prod.mk.injEq, ← pairPerm_apply ϱ a (b, c), ← Equiv.eq_symm_apply, pairPerm_symm]
  have ha : ψ.SmSatisfies N V w ↔ a = true := (@decide_eq_true_iff _ (Classical.dec _)).symm
  simp only [ModalFormula.smSatisfies_or, ModalFormula.smSatisfies_and,
    ModalFormula.smSatisfies_neg, smSatisfies_signedDiaPair, ha]
  change (b, c) = pairPerm ϱ⁻¹ a (s₁, s₂) ↔
    (a = true ∧ (b, c) = pairPerm ϱ⁻¹ true (s₁, s₂)) ∨
      (¬ a = true ∧ (b, c) = pairPerm ϱ⁻¹ false (s₁, s₂))
  cases a <;> simp

/-- Explicit simplified complemental-argument product formula for $\varrho_i$ ($0 \le i < 24$) and
signs `s₁, s₂ : Bool`, collapsing the outer case split on `ψ` whenever the `true` and `false`
inverse sign pairs coincide. -/
def table3Formula {K : Type u} (i : Fin 24) (s₁ s₂ : Bool) (ψ : ModalFormula K) :
    ModalFormula K :=
  let pTrue := pairPerm (UniformReplacement.table2PrimeUR i)⁻¹ true (s₁, s₂)
  let pFalse := pairPerm (UniformReplacement.table2PrimeUR i)⁻¹ false (s₁, s₂)
  if pTrue = pFalse then signedDiaPair pTrue ψ
  else
    (ψ.and (signedDiaPair pTrue ψ)).or
      (ψ.neg.and (signedDiaPair pFalse ψ))

lemma table3Formula_def {K : Type u} (i : Fin 24) (s₁ s₂ : Bool) (ψ : ModalFormula K) :
    table3Formula i s₁ s₂ ψ =
      if pairPerm (UniformReplacement.table2PrimeUR i)⁻¹ true (s₁, s₂) =
          pairPerm (UniformReplacement.table2PrimeUR i)⁻¹ false (s₁, s₂) then
        signedDiaPair (pairPerm (UniformReplacement.table2PrimeUR i)⁻¹ true (s₁, s₂)) ψ
      else
        (ψ.and (signedDiaPair (pairPerm (UniformReplacement.table2PrimeUR i)⁻¹ true (s₁, s₂)) ψ)).or
          (ψ.neg.and
            (signedDiaPair (pairPerm (UniformReplacement.table2PrimeUR i)⁻¹ false (s₁, s₂)) ψ)) :=
  by rfl

/-- Equiprovability in $\mathbf{E}$ between $(\text{¡}_{s_1}\varrho_i(\psi)) \land
(\text{¡}_{s_2}\varrho_i(\neg\psi))$ and `table3Formula i s₁ s₂ ψ` for all $0 \le i < 24$. -/
theorem equiv_bot_table3Formula {K : Type u} (i : Fin 24) (s₁ s₂ : Bool) (ψ : ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv
      ((if s₁ then (UniformReplacement.table2UR i).applySingle ψ
        else ((UniformReplacement.table2UR i).applySingle ψ).neg).and
       (if s₂ then (UniformReplacement.table2UR i).applySingle ψ.neg
        else ((UniformReplacement.table2UR i).applySingle ψ.neg).neg))
      (table3Formula i s₁ s₂ ψ) := by
  refine (equiv_bot_primeUR_complemental_pair
    (UniformReplacement.table2PrimeUR i) s₁ s₂ ψ).trans ?_
  rw [table3Formula_def]
  split_ifs with hEq
  · rw [← hEq]
    refine ClassicalModalLogic.equiv_iff.mpr
      ((⊥ : ClassicalModalLogic K).prop_taut (ModalFormula.isPropTautology_iff.mpr
        fun vVar vBox vDia ↦ ?_))
    rcases ha : ψ.evalProp vVar vBox vDia with _ | _ <;>
      rcases hs : (signedDiaPair
        (pairPerm (UniformReplacement.table2PrimeUR i)⁻¹ true (s₁, s₂)) ψ).evalProp
        vVar vBox vDia with _ | _ <;>
      simp_all
  · exact ClassicalModalLogic.Equiv.refl ⊥ _

end PrimeUR
end PrimeUniformReplacementsAndSymmetricGroup

end Papers.arxiv_2103_12709

end
