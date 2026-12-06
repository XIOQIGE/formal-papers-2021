module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kaya, Melis Bolat, Serkan Onar, Bayram
   Ali Ersoy, Kostaq Hila, "$\phi$-$\delta$-Primary Hyperideals in Krasner Hyperrings",
   arXiv:2111.02501 (v2), https://arxiv.org/abs/2111.02501. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Hyperstructure.HyperidealOps
public import PaperLib.Algebra.Hyperstructure.Localization

/-!
# Core Definitions for $\phi$-$\delta$-Primary Hyperideals in Krasner Hyperrings

This module introduces the foundational definitions, order relations, standard families of
hyperideal reduction and expansion functions, and generalized prime and primary hyperideal
predicates for commutative Krasner hyperrings from `arXiv:2111.02501v2`:

1. **Reduction values, subset order, and option colons (`reductionSet`, `leReductionVal`,
   `LeReduction`, `colonOptionElem`, `colonOption`)**: representation of functions
   $\phi : L(\Re) \to L(\Re) \cup \{\emptyset\}$ via `Option (Hyperideal R)` (`none` for
   $\emptyset$ and `some I` for $I$), preserving the strict distinction between $\phi_\emptyset(N)
   = \emptyset$ and $\phi_0(N) = \{0\}$.
2. **Hyperideal reductions and expansions (`HyperidealReduction`, `HyperidealExpansion`,
   `HyperidealExpansion.inf₂`, `HyperidealExpansion.infFinset`)**: bundled monotone shrinking
   (`\phi(N) \subseteq N`) and expanding (`N \subseteq \delta(N)`) operators on `Hyperideal R`,
   together with closure of hyperideal expansions under binary and finite intersections.
3. **Standard reduction and expansion families (`phiEmpty`, `phiZero`, `phiOne`, `phiPow`,
   `phiTwo`, `phiOmega`, `deltaZero`, `deltaOne`, `deltaRes`, `deltaAnn`, `deltaAdd`)**:
   explicit constructions and the complete inequality chain
   $\phi_\emptyset \le \phi_0 \le \phi_w \le \dots \le \phi_{n+1} \le \phi_n \le \dots \le \phi_2
   \le \phi_1$.
4. **$\phi$-prime, $\phi$-primary, and $\phi$-$\delta$-primary hyperideals (`IsPhiPrime`,
   `IsPhiPrimary`, `IsDeltaPrimary`, `IsPhiDeltaPrimary`)**: definitions, weakly / almost /
   $n$-almost / $w$-specializations, and the seven classification equivalences connecting prime,
   primary, $\delta$-primary, weakly prime, and almost prime hyperideals.
5. **Quotient, localization, product, and idempotent helpers (`quotientReduction`,
   `localizeOpt`, `inducedLocReduction`, `prodReduction`, `prodHyperidealReduction`,
   `prodHyperidealExpansion`, `idempotentSubHyperideal`)**: induced reduction and expansion
   operators on quotients, localizations, Cartesian products, and idempotent principal
   hyperideals.

## Main declarations
- `reductionSet`, `leReductionVal`, `LeReduction`, `colonOptionElem`, `colonOption`: set-valued
  semantics, inclusion order, and colon sets for `Option (Hyperideal R)`.
- `HyperidealExpansion`, `HyperidealReduction`, `HyperidealExpansion.inf₂`,
  `HyperidealExpansion.infFinset`: bundled expansion and reduction functions and
  finite-intersection closure of expansions.
- `phiEmpty`, `phiZero`, `phiOne`, `phiPow`, `phiTwo`, `phiOmega`: standard reduction chain and
  comparison lemmas.
- `deltaZero`, `deltaOne`, `deltaRes`, `deltaAnn`, `deltaAdd`: standard hyperideal expansions.
- `IsPhiPrime`, `IsWeaklyPrime`, `IsAlmostPrime`, `IsNAlmostPrime`, `IsOmegaPrime`, `IsPhiPrimary`,
  `IsWeaklyPrimary`, `IsAlmostPrimary`, `IsNAlmostPrimary`, `IsOmegaPrimary`, `IsDeltaPrimary`,
  `IsPhiDeltaPrimary`, `IsWeaklyDeltaPrimary`, `IsAlmostDeltaPrimary`, `IsNAlmostDeltaPrimary`,
  `IsOmegaDeltaPrimary`: generalized prime and primary hyperideal predicates and equivalences.
- `quotientReduction`, `localizeOpt`, `inducedLocReduction`, `prodReduction`,
  `prodHyperidealReduction`, `prodHyperidealExpansion`, `idempotentSubHyperideal`: induced
  operators on quotients, localizations, products, and idempotent principal subhyperrings.

## Source correspondence
- Compiled source: `main.tex` (`arXiv:2111.02501v2`)
  - Section 1 (lines 164–196): hyperideal expansions and reductions.
  - Section 2, Definition (lines 209–214), Example `exam1` (lines 216–235), Example `ex1prime`
    (lines 237–251): `IsPhiPrime`, `phiEmpty`, `phiZero`, `phiTwo`, `phiPow`, `phiOmega`, `phiOne`,
    reduction chain inequalities, and specializations.
  - Section 3, Definition (lines 538–549), Example `exam2` (lines 551–557), Example `ex1primary`
    (lines 559–576): `IsPhiPrimary` and specializations.
  - Section 4, Definition (lines 908–912), Examples (lines 915–958), Definition (lines 960–965),
    Remark (lines 967–970), Example `ex1` (lines 972–996), Definition (lines 1003–1017):
    `HyperidealReduction`, `HyperidealExpansion`, `deltaZero`, `deltaOne`, `deltaRes`, `deltaAnn`,
    `deltaAdd`, `IsPhiDeltaPrimary`, `expInf`, seven equivalence bridges, and `IsWeaklyDeltaPrimary`
    through `IsOmegaDeltaPrimary`.

## Formalization notes
None in the definitions of this module; see `README.md#formalization-notes` for statement
discrepancies in Sections 2–4.
-/

public section

namespace Papers.arxiv_2111_02501

/-! ### Section 1: Option-Valued Hyperideal Sets, Order, and Colons -/

section OptionOps
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- Underlying subset of `R` associated with `o : Option (Hyperideal R)`, mapping `none`
(representing `∅`) to `∅` and `some I` to `(I : Set R)`. -/
@[expose] def reductionSet (o : Option (Hyperideal R)) : Set R :=
  match o with
  | none => ∅
  | some I => (I : Set R)

/-- Definitional unfolding of `reductionSet`. -/
lemma reductionSet_def (o : Option (Hyperideal R)) :
    reductionSet o = match o with | none => ∅ | some I => (I : Set R) := rfl

/-- `reductionSet none` is the empty set. -/
@[simp, grind =] theorem reductionSet_none : reductionSet (none : Option (Hyperideal R)) = ∅ := rfl

/-- `reductionSet (some I)` is the carrier set `(I : Set R)`. -/
@[simp, grind =] theorem reductionSet_some (I : Hyperideal R) :
    reductionSet (some I) = (I : Set R) := rfl

/-- `0` belongs to `reductionSet o` if and only if `o` is `some I` for some hyperideal `I`. -/
@[simp] theorem zero_mem_reductionSet_iff {o : Option (Hyperideal R)} :
    (0 : R) ∈ reductionSet o ↔ ∃ I : Hyperideal R, o = some I := by
  cases o with
  | none => simp
  | some I => simp [I.zero_mem]

/-- Subset inclusion order on `Option (Hyperideal R)`: `leReductionVal o₁ o₂` holds when
`reductionSet o₁ ⊆ reductionSet o₂`. -/
@[expose] def leReductionVal (o₁ o₂ : Option (Hyperideal R)) : Prop :=
  reductionSet o₁ ⊆ reductionSet o₂

/-- Definitional unfolding of `leReductionVal`. -/
lemma leReductionVal_def (o₁ o₂ : Option (Hyperideal R)) :
    leReductionVal o₁ o₂ = (reductionSet o₁ ⊆ reductionSet o₂) := rfl

/-- Characterization of `leReductionVal`. -/
@[grind =] theorem leReductionVal_iff {o₁ o₂ : Option (Hyperideal R)} :
    leReductionVal o₁ o₂ ↔ reductionSet o₁ ⊆ reductionSet o₂ := Iff.rfl

/-- Reflexivity of `leReductionVal`. -/
@[refl] theorem leReductionVal_refl (o : Option (Hyperideal R)) : leReductionVal o o :=
  Set.Subset.rfl

/-- Transitivity of `leReductionVal`. -/
@[trans] theorem leReductionVal_trans {o₁ o₂ o₃ : Option (Hyperideal R)}
    (h₁ : leReductionVal o₁ o₂) (h₂ : leReductionVal o₂ o₃) : leReductionVal o₁ o₃ :=
  Set.Subset.trans h₁ h₂

/-- Antisymmetry of `leReductionVal`. -/
theorem leReductionVal_antisymm {o₁ o₂ : Option (Hyperideal R)}
    (h₁ : leReductionVal o₁ o₂) (h₂ : leReductionVal o₂ o₁) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some J =>
      have h0 : (0 : R) ∈ (∅ : Set R) := h₂ J.zero_mem
      exact False.elim h0
  | some I =>
    cases o₂ with
    | none =>
      have h0 : (0 : R) ∈ (∅ : Set R) := h₁ I.zero_mem
      exact False.elim h0
    | some J =>
      congr 1
      exact le_antisymm h₁ h₂

/-- `none` (`∅`) is the bottom element for `leReductionVal`. -/
@[simp] theorem leReductionVal_none (o : Option (Hyperideal R)) : leReductionVal none o :=
  Set.empty_subset _

/-- `leReductionVal (some I) (some J)` is equivalent to `I ≤ J`. -/
@[simp] theorem leReductionVal_some_iff {I J : Hyperideal R} :
    leReductionVal (some I) (some J) ↔ I ≤ J := Iff.rfl

/-- `some I` is never below `none` (`∅`) under `leReductionVal`. -/
@[simp] theorem not_leReductionVal_some_none (I : Hyperideal R) :
    ¬ leReductionVal (some I) none := by
  intro h
  exact h I.zero_mem

/-- Pointwise subset inclusion order on functions `Hyperideal R → Option (Hyperideal R)`. -/
@[expose] def LeReduction (ϕ σ : Hyperideal R → Option (Hyperideal R)) : Prop :=
  ∀ I : Hyperideal R, leReductionVal (ϕ I) (σ I)

/-- Definitional unfolding of `LeReduction`. -/
lemma leReduction_def (ϕ σ : Hyperideal R → Option (Hyperideal R)) :
    LeReduction ϕ σ = ∀ I : Hyperideal R, leReductionVal (ϕ I) (σ I) := rfl

/-- Reflexivity of `LeReduction`. -/
@[refl] theorem LeReduction.refl (ϕ : Hyperideal R → Option (Hyperideal R)) :
    LeReduction ϕ ϕ :=
  fun I ↦ leReductionVal_refl (ϕ I)

/-- Transitivity of `LeReduction`. -/
@[trans] theorem LeReduction.trans {ϕ₁ ϕ₂ ϕ₃ : Hyperideal R → Option (Hyperideal R)}
    (h₁ : LeReduction ϕ₁ ϕ₂) (h₂ : LeReduction ϕ₂ ϕ₃) : LeReduction ϕ₁ ϕ₃ :=
  fun I ↦ leReductionVal_trans (h₁ I) (h₂ I)

end OptionOps

section OptionColon
variable {R : Type*} [CommKrasnerHyperring R]

/-- Element-colon set `{r : R | r * a ∈ reductionSet o}` for `o : Option (Hyperideal R)` and
`a : R`, recovering `(I.colonElem a : Set R)` when `o = some I` and `∅` when `o = none`. -/
@[expose] def colonOptionElem (o : Option (Hyperideal R)) (a : R) : Set R :=
  {r : R | r * a ∈ reductionSet o}

/-- Membership characterization for `colonOptionElem`. -/
@[simp, grind =] theorem mem_colonOptionElem_iff {o : Option (Hyperideal R)} {a r : R} :
    r ∈ colonOptionElem o a ↔ r * a ∈ reductionSet o := Iff.rfl

/-- `colonOptionElem none a` is empty. -/
@[simp] theorem colonOptionElem_none (a : R) :
    colonOptionElem (none : Option (Hyperideal R)) a = ∅ := rfl

/-- `colonOptionElem (some I) a` coincides with `(I.colonElem a : Set R)`. -/
@[simp] theorem colonOptionElem_some (I : Hyperideal R) (a : R) :
    colonOptionElem (some I) a = (I.colonElem a : Set R) := rfl

/-- Hyperideal-colon set `{r : R | ∀ x ∈ M, r * x ∈ reductionSet o}` for
`o : Option (Hyperideal R)` and `M : Hyperideal R`. -/
@[expose] def colonOption (o : Option (Hyperideal R)) (M : Hyperideal R) : Set R :=
  {r : R | ∀ x ∈ M, r * x ∈ reductionSet o}

/-- Membership characterization for `colonOption`. -/
@[simp, grind =] theorem mem_colonOption_iff {o : Option (Hyperideal R)} {M : Hyperideal R}
    {r : R} : r ∈ colonOption o M ↔ ∀ x ∈ M, r * x ∈ reductionSet o := Iff.rfl

/-- `colonOption none M` is empty because `0 ∈ M` and `r * 0 = 0 ∉ ∅`. -/
@[simp] theorem colonOption_none (M : Hyperideal R) :
    colonOption (none : Option (Hyperideal R)) M = ∅ := by
  ext r
  simp only [mem_colonOption_iff, reductionSet_none, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨0, M.zero_mem, id⟩

/-- `colonOption (some I) M` coincides with `(I.colon M : Set R)`. -/
@[simp] theorem colonOption_some (I M : Hyperideal R) :
    colonOption (some I) M = (I.colon M : Set R) := rfl

end OptionColon

/-! ### Section 2: Hyperideal Expansion and Reduction Functions -/

/-- A hyperideal expansion function `δ : Hyperideal R → Hyperideal R` on a non-unital Krasner
hyperring `R`, satisfying `N ≤ δ N` and `N ≤ M → δ N ≤ δ M` for all hyperideals `N, M`. -/
@[ext] structure HyperidealExpansion (R : Type*) [NonUnitalKrasnerHyperring R] where
  /-- Underlying map on `Hyperideal R`. -/
  toFun : Hyperideal R → Hyperideal R
  /-- Inflationary property `N ≤ toFun N`. -/
  le_apply' : ∀ N : Hyperideal R, N ≤ toFun N
  /-- Monotonicity `N ≤ M → toFun N ≤ toFun M`. -/
  mono' : Monotone toFun

namespace HyperidealExpansion
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- `FunLike` instance for `HyperidealExpansion R`. -/
instance instFunLike :
    FunLike (HyperidealExpansion R) (Hyperideal R) (Hyperideal R) where
  coe δ := δ.toFun
  coe_injective δ₁ δ₂ h := by
    cases δ₁
    cases δ₂
    congr

/-- Every hyperideal `N` is contained in `δ N`. -/
theorem le_apply (δ : HyperidealExpansion R) (N : Hyperideal R) : N ≤ δ N :=
  δ.le_apply' N

/-- Hyperideal expansions are monotone with respect to hyperideal inclusion. -/
theorem mono (δ : HyperidealExpansion R) {N M : Hyperideal R} (h : N ≤ M) : δ N ≤ δ M :=
  δ.mono' h

/-- Pointwise inclusion order `δ ≤ γ` on hyperideal expansions. -/
@[expose] def Le (δ γ : HyperidealExpansion R) : Prop :=
  ∀ N : Hyperideal R, δ N ≤ γ N

/-- Reflexivity of `HyperidealExpansion.Le`. -/
@[refl] theorem Le.refl (δ : HyperidealExpansion R) : Le δ δ :=
  fun _ ↦ le_rfl

/-- Transitivity of `HyperidealExpansion.Le`. -/
@[trans] theorem Le.trans {δ₁ δ₂ δ₃ : HyperidealExpansion R}
    (h₁ : Le δ₁ δ₂) (h₂ : Le δ₂ δ₃) : Le δ₁ δ₃ :=
  fun N ↦ (h₁ N).trans (h₂ N)

/-- Binary intersection `N ↦ δ₁ N ⊓ δ₂ N` of two hyperideal expansions is a hyperideal expansion.
-/
@[expose] def inf₂ (δ₁ δ₂ : HyperidealExpansion R) : HyperidealExpansion R where
  toFun N := δ₁ N ⊓ δ₂ N
  le_apply' N := le_inf (δ₁.le_apply N) (δ₂.le_apply N)
  mono' _ _ h := le_inf (inf_le_left.trans (δ₁.mono h)) (inf_le_right.trans (δ₂.mono h))

/-- Evaluation of `HyperidealExpansion.inf₂`. -/
@[simp] theorem inf₂_apply (δ₁ δ₂ : HyperidealExpansion R) (N : Hyperideal R) :
    inf₂ δ₁ δ₂ N = δ₁ N ⊓ δ₂ N := rfl

/-- Finite intersection `N ↦ ⨅ δ ∈ s, δ N` of a finite family of hyperideal expansions is a
hyperideal expansion. -/
@[expose] def infFinset (s : Finset (HyperidealExpansion R)) : HyperidealExpansion R where
  toFun N := ⨅ δ ∈ s, δ N
  le_apply' N := le_iInf₂ fun δ _ ↦ δ.le_apply N
  mono' _ _ h := le_iInf₂ fun δ hδ ↦ (iInf₂_le δ hδ).trans (δ.mono h)

/-- Evaluation of `HyperidealExpansion.infFinset`. -/
@[simp] theorem infFinset_apply (s : Finset (HyperidealExpansion R)) (N : Hyperideal R) :
    infFinset s N = ⨅ δ ∈ s, δ N := rfl

end HyperidealExpansion

/-- A hyperideal reduction function `ϕ : Hyperideal R → Option (Hyperideal R)` on a non-unital
Krasner hyperring `R`, satisfying `ϕ(N) ⊆ N` and `N ≤ M → ϕ(N) ⊆ ϕ(M)` for all `N, M`. -/
@[ext] structure HyperidealReduction (R : Type*) [NonUnitalKrasnerHyperring R] where
  /-- Underlying map from `Hyperideal R` to `Option (Hyperideal R)`. -/
  toFun : Hyperideal R → Option (Hyperideal R)
  /-- Deflationary property `reductionSet (toFun N) ⊆ (N : Set R)`. -/
  apply_le' : ∀ N : Hyperideal R, reductionSet (toFun N) ⊆ (N : Set R)
  /-- Monotonicity `N ≤ M → reductionSet (toFun N) ⊆ reductionSet (toFun M)`. -/
  mono' : ∀ ⦃N M : Hyperideal R⦄, N ≤ M → leReductionVal (toFun N) (toFun M)

namespace HyperidealReduction
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- `FunLike` instance for `HyperidealReduction R`. -/
instance instFunLike :
    FunLike (HyperidealReduction R) (Hyperideal R) (Option (Hyperideal R)) where
  coe ϕ := ϕ.toFun
  coe_injective ϕ₁ ϕ₂ h := by
    cases ϕ₁
    cases ϕ₂
    congr

/-- Every hyperideal reduction satisfies `reductionSet (ϕ N) ⊆ (N : Set R)`. -/
theorem apply_le (ϕ : HyperidealReduction R) (N : Hyperideal R) :
    reductionSet (ϕ N) ⊆ (N : Set R) :=
  ϕ.apply_le' N

/-- Hyperideal reductions are monotone with respect to hyperideal inclusion. -/
theorem mono (ϕ : HyperidealReduction R) {N M : Hyperideal R} (h : N ≤ M) :
    leReductionVal (ϕ N) (ϕ M) :=
  ϕ.mono' h

/-- Pointwise inclusion order `LeReduction ϕ σ` on bundled hyperideal reductions. -/
@[expose] def Le (ϕ σ : HyperidealReduction R) : Prop :=
  LeReduction ϕ σ

/-- Reflexivity of `HyperidealReduction.Le`. -/
@[refl] theorem Le.refl (ϕ : HyperidealReduction R) : Le ϕ ϕ :=
  LeReduction.refl ϕ

/-- Transitivity of `HyperidealReduction.Le`. -/
@[trans] theorem Le.trans {ϕ₁ ϕ₂ ϕ₃ : HyperidealReduction R}
    (h₁ : Le ϕ₁ ϕ₂) (h₂ : Le ϕ₂ ϕ₃) : Le ϕ₁ ϕ₃ :=
  LeReduction.trans h₁ h₂

end HyperidealReduction

/-! ### Section 3: Standard Reduction and Expansion Families -/

section StandardReductionsNonUnital
variable (R : Type*) [NonUnitalKrasnerHyperring R]

/-- The empty reduction `ϕ_∅(N) = ∅` (`none`). -/
@[expose] def phiEmpty : HyperidealReduction R where
  toFun _ := none
  apply_le' _ := Set.empty_subset _
  mono' _ _ _ := leReductionVal_none none

/-- The zero reduction `ϕ_0(N) = {0}` (`some ⊥`). -/
@[expose] def phiZero : HyperidealReduction R where
  toFun _ := some ⊥
  apply_le' _ := leReductionVal_some_iff.mpr bot_le
  mono' _ _ _ := leReductionVal_refl (some ⊥)

/-- The identity reduction `ϕ_1(N) = N` (`some N`). -/
@[expose] def phiOne : HyperidealReduction R where
  toFun N := some N
  apply_le' _ := le_rfl
  mono' _ _ h := h

/-- Evaluation of `phiEmpty`. -/
@[simp] theorem phiEmpty_apply (N : Hyperideal R) : phiEmpty R N = none := rfl

/-- Evaluation of `phiZero`. -/
@[simp] theorem phiZero_apply (N : Hyperideal R) : phiZero R N = some ⊥ := rfl

/-- Evaluation of `phiOne`. -/
@[simp] theorem phiOne_apply (N : Hyperideal R) : phiOne R N = some N := rfl

/-- Inequality `ϕ_∅ ≤ ϕ_0`. -/
theorem phiEmpty_le_phiZero : HyperidealReduction.Le (phiEmpty R) (phiZero R) :=
  fun _ ↦ leReductionVal_none _

end StandardReductionsNonUnital

section StandardReductionsUnital
variable (R : Type*) [KrasnerHyperring R]

/-- The `n`-th power reduction `ϕ_n(N) = N ^ n` (`some (N ^ n)`) for `1 ≤ n`. -/
@[expose] def phiPow (n : ℕ) (hn : 1 ≤ n) : HyperidealReduction R where
  toFun N := some (N ^ n)
  apply_le' N := Hyperideal.pow_le_self (Nat.ne_of_gt hn) N
  mono' _ _ h := Hyperideal.pow_mono h n

/-- The square reduction `ϕ_2(N) = N ^ 2` (`some (N ^ 2)`). -/
@[expose] def phiTwo : HyperidealReduction R :=
  phiPow R 2 (by decide)

/-- The omega reduction `ϕ_w(N) = ⨅ n : ℕ, N ^ (n + 1)` (`some (⨅ n : ℕ, N ^ (n + 1))`). -/
@[expose] def phiOmega : HyperidealReduction R where
  toFun N := some (⨅ n : ℕ, N ^ (n + 1))
  apply_le' N := leReductionVal_some_iff.mpr
    ((iInf_le (fun n : ℕ ↦ N ^ (n + 1)) 0).trans_eq (Hyperideal.pow_one N))
  mono' _ _ h := leReductionVal_some_iff.mpr
    (le_iInf fun n ↦ (iInf_le _ n).trans (Hyperideal.pow_mono h (n + 1)))

/-- Evaluation of `phiPow`. -/
@[simp] theorem phiPow_apply (n : ℕ) (hn : 1 ≤ n) (N : Hyperideal R) :
    phiPow R n hn N = some (N ^ n) := rfl

/-- Evaluation of `phiTwo`. -/
@[simp] theorem phiTwo_apply (N : Hyperideal R) : phiTwo R N = some (N ^ 2) := rfl

/-- Evaluation of `phiOmega`. -/
@[simp] theorem phiOmega_apply (N : Hyperideal R) :
    phiOmega R N = some (⨅ n : ℕ, N ^ (n + 1)) := rfl

/-- Inequality `ϕ_0 ≤ ϕ_w`. -/
theorem phiZero_le_phiOmega : HyperidealReduction.Le (phiZero R) (phiOmega R) :=
  fun _ ↦ leReductionVal_some_iff.mpr bot_le

/-- Inequality `ϕ_w ≤ ϕ_n` for all `1 ≤ n`. -/
theorem phiOmega_le_phiPow (n : ℕ) (hn : 1 ≤ n) :
    HyperidealReduction.Le (phiOmega R) (phiPow R n hn) := by
  intro N
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact leReductionVal_some_iff.mpr (iInf_le (fun m : ℕ ↦ N ^ (m + 1)) k)

/-- Descending power chain `ϕ_{n+1} ≤ ϕ_n` for all `1 ≤ n`. -/
theorem phiPow_succ_le_phiPow (n : ℕ) (hn : 1 ≤ n) :
    HyperidealReduction.Le (phiPow R (n + 1) (Nat.le_succ_of_le hn)) (phiPow R n hn) :=
  fun N ↦ Hyperideal.pow_le_pow_of_le_left (Nat.le_succ n) N

/-- Monotonicity `ϕ_m ≤ ϕ_n` whenever `1 ≤ n ≤ m`. -/
theorem phiPow_le_phiPow {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    HyperidealReduction.Le (phiPow R m (hn.trans hnm)) (phiPow R n hn) :=
  fun N ↦ Hyperideal.pow_le_pow_of_le_left hnm N

/-- Inequality `ϕ_n ≤ ϕ_2` for all `2 ≤ n`. -/
theorem phiPow_le_phiTwo {n : ℕ} (hn : 2 ≤ n) :
    HyperidealReduction.Le (phiPow R n (le_trans (by decide) hn)) (phiTwo R) :=
  phiPow_le_phiPow R (by decide) hn

/-- Inequality `ϕ_2 ≤ ϕ_1`. -/
theorem phiTwo_le_phiOne : HyperidealReduction.Le (phiTwo R) (phiOne R) :=
  fun N ↦ Hyperideal.pow_le_self (by decide) N

end StandardReductionsUnital

section StandardExpansions
variable (R : Type*)

/-- The identity expansion `δ_0(N) = N`. -/
@[expose] def deltaZero [NonUnitalKrasnerHyperring R] : HyperidealExpansion R where
  toFun N := N
  le_apply' _ := le_rfl
  mono' _ _ h := h

/-- The radical expansion `δ_1(N) = √N`. -/
@[expose] def deltaOne [CommKrasnerHyperring R] : HyperidealExpansion R where
  toFun N := N.radical
  le_apply' _ := Hyperideal.le_radical
  mono' _ _ h := Hyperideal.radical_mono h

/-- The residual expansion `δ_{res}(N) = (N : M)` for a fixed hyperideal `M`. -/
@[expose] def deltaRes [CommKrasnerHyperring R] (M : Hyperideal R) : HyperidealExpansion R where
  toFun N := N.colon M
  le_apply' _ := Hyperideal.le_colon
  mono' _ _ h := Hyperideal.colon_mono_left h

/-- The double-annihilator expansion `δ_{ann}(N) = ann(ann(N))`. -/
@[expose] def deltaAnn [CommKrasnerHyperring R] : HyperidealExpansion R where
  toFun N := N.ann.ann
  le_apply' _ := Hyperideal.le_ann_ann
  mono' _ _ h := Hyperideal.ann_ann_mono h

/-- The join expansion `δ_M(N) = N ⊔ M` for a fixed hyperideal `M`. -/
@[expose]
def deltaAdd [NonUnitalKrasnerHyperring R] (M : Hyperideal R) : HyperidealExpansion R where
  toFun N := N ⊔ M
  le_apply' _ := le_sup_left
  mono' _ _ h := sup_le_sup_right h M

/-- Evaluation of `deltaZero`. -/
@[simp] theorem deltaZero_apply [NonUnitalKrasnerHyperring R] (N : Hyperideal R) :
    deltaZero R N = N := rfl

/-- Evaluation of `deltaOne`. -/
@[simp] theorem deltaOne_apply [CommKrasnerHyperring R] (N : Hyperideal R) :
    deltaOne R N = N.radical := rfl

/-- Evaluation of `deltaRes`. -/
@[simp] theorem deltaRes_apply [CommKrasnerHyperring R] (M N : Hyperideal R) :
    deltaRes R M N = N.colon M := rfl

/-- Evaluation of `deltaAnn`. -/
@[simp] theorem deltaAnn_apply [CommKrasnerHyperring R] (N : Hyperideal R) :
    deltaAnn R N = N.ann.ann := rfl

/-- Evaluation of `deltaAdd`. -/
@[simp] theorem deltaAdd_apply [NonUnitalKrasnerHyperring R] (M N : Hyperideal R) :
    deltaAdd R M N = N ⊔ M := rfl

/-- `δ_0` is the least hyperideal expansion: `δ_0 ≤ δ` for every expansion `δ`. -/
theorem deltaZero_le {R : Type*} [NonUnitalKrasnerHyperring R] (δ : HyperidealExpansion R) :
    HyperidealExpansion.Le (deltaZero R) δ :=
  fun N ↦ δ.le_apply N

/-- Inequality `δ_0 ≤ δ_1`. -/
theorem deltaZero_le_deltaOne [CommKrasnerHyperring R] :
    HyperidealExpansion.Le (deltaZero R) (deltaOne R) :=
  deltaZero_le (deltaOne R)

end StandardExpansions

/-! ### Section 4: $\phi$-Prime, $\phi$-Primary, and $\phi$-$\delta$-Primary Hyperideals -/

section PredicatesNonUnital
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- A proper hyperideal `N` of `R` is `ϕ`-prime (for `ϕ : Hyperideal R → Option (Hyperideal R)`)
if `a * b ∈ N` and `a * b ∉ reductionSet (ϕ N)` imply `a ∈ N ∨ b ∈ N`. -/
@[expose] def IsPhiPrime (ϕ : Hyperideal R → Option (Hyperideal R)) (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ reductionSet (ϕ N) → a ∈ N ∨ b ∈ N

/-- Characterization of `IsPhiPrime`. -/
@[grind =] theorem isPhiPrime_iff {ϕ : Hyperideal R → Option (Hyperideal R)} {N : Hyperideal R} :
    IsPhiPrime ϕ N ↔ N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ reductionSet (ϕ N) → a ∈ N ∨ b ∈ N :=
  Iff.rfl

/-- A proper hyperideal `N` of `R` is weakly prime if `a * b ∈ N` and `a * b ≠ 0` imply
`a ∈ N ∨ b ∈ N`. -/
@[expose] def IsWeaklyPrime (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ≠ 0 → a ∈ N ∨ b ∈ N

/-- A proper hyperideal `N` of `R` is `δ`-primary (for `δ : HyperidealExpansion R`) if `a * b ∈ N`
implies `a ∈ N ∨ b ∈ δ N`. -/
@[expose] def IsDeltaPrimary (δ : HyperidealExpansion R) (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a ∈ N ∨ b ∈ δ N

/-- Characterization of `IsDeltaPrimary`. -/
@[grind =] theorem isDeltaPrimary_iff {δ : HyperidealExpansion R} {N : Hyperideal R} :
    IsDeltaPrimary δ N ↔ N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a ∈ N ∨ b ∈ δ N := Iff.rfl

/-- A proper hyperideal `N` of `R` is `ϕ`-`δ`-primary if `a * b ∈ N` and
`a * b ∉ reductionSet (ϕ N)` imply `a ∈ N ∨ b ∈ δ N`. -/
@[expose] def IsPhiDeltaPrimary (ϕ : Hyperideal R → Option (Hyperideal R))
    (δ : HyperidealExpansion R) (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ reductionSet (ϕ N) → a ∈ N ∨ b ∈ δ N

/-- Characterization of `IsPhiDeltaPrimary`. -/
@[grind =] theorem isPhiDeltaPrimary_iff {ϕ : Hyperideal R → Option (Hyperideal R)}
    {δ : HyperidealExpansion R} {N : Hyperideal R} :
    IsPhiDeltaPrimary ϕ δ N ↔
      N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ reductionSet (ϕ N) → a ∈ N ∨ b ∈ δ N :=
  Iff.rfl

/-- Weakly `δ`-primary hyperideal: `ϕ_0`-`δ`-primary. -/
@[expose] def IsWeaklyDeltaPrimary (δ : HyperidealExpansion R) (N : Hyperideal R) : Prop :=
  IsPhiDeltaPrimary (phiZero R) δ N

/-- `N` is weakly prime if and only if `N` is `ϕ_0`-prime. -/
theorem isWeaklyPrime_iff_isPhiPrime_phiZero (N : Hyperideal R) :
    IsWeaklyPrime N ↔ IsPhiPrime (phiZero R) N := by
  simp [IsWeaklyPrime, IsPhiPrime]

/-- `N` is `ϕ`-prime if and only if `N` is `ϕ`-`δ_0`-primary. -/
theorem isPhiPrime_iff_isPhiDeltaPrimary_deltaZero
    (ϕ : Hyperideal R → Option (Hyperideal R)) (N : Hyperideal R) :
    IsPhiPrime ϕ N ↔ IsPhiDeltaPrimary ϕ (deltaZero R) N := Iff.rfl

/-- `N` is `δ`-primary if and only if `N` is `ϕ_∅`-`δ`-primary. -/
theorem isDeltaPrimary_iff_isPhiDeltaPrimary_phiEmpty
    (δ : HyperidealExpansion R) (N : Hyperideal R) :
    IsDeltaPrimary δ N ↔ IsPhiDeltaPrimary (phiEmpty R) δ N := by
  simp [IsDeltaPrimary, IsPhiDeltaPrimary]

/-- `N` is weakly prime if and only if `N` is `ϕ_0`-`δ_0`-primary. -/
theorem isWeaklyPrime_iff_isPhiDeltaPrimary_phiZero_deltaZero (N : Hyperideal R) :
    IsWeaklyPrime N ↔ IsPhiDeltaPrimary (phiZero R) (deltaZero R) N := by
  rw [isWeaklyPrime_iff_isPhiPrime_phiZero, isPhiPrime_iff_isPhiDeltaPrimary_deltaZero]

end PredicatesNonUnital

section PredicatesUnital
variable {R : Type*} [KrasnerHyperring R]

/-- Almost prime hyperideal: `ϕ_2`-prime. -/
@[expose] def IsAlmostPrime (N : Hyperideal R) : Prop :=
  IsPhiPrime (phiTwo R) N

/-- `n`-almost prime hyperideal (`1 ≤ n`): `ϕ_n`-prime. -/
@[expose] def IsNAlmostPrime (n : ℕ) (hn : 1 ≤ n) (N : Hyperideal R) : Prop :=
  IsPhiPrime (phiPow R n hn) N

/-- `w`-prime hyperideal: `ϕ_w`-prime. -/
@[expose] def IsOmegaPrime (N : Hyperideal R) : Prop :=
  IsPhiPrime (phiOmega R) N

/-- Almost `δ`-primary hyperideal: `ϕ_2`-`δ`-primary. -/
@[expose] def IsAlmostDeltaPrimary (δ : HyperidealExpansion R) (N : Hyperideal R) : Prop :=
  IsPhiDeltaPrimary (phiTwo R) δ N

/-- `n`-almost `δ`-primary hyperideal (`1 ≤ n`): `ϕ_n`-`δ`-primary. -/
@[expose] def IsNAlmostDeltaPrimary (n : ℕ) (hn : 1 ≤ n) (δ : HyperidealExpansion R)
    (N : Hyperideal R) : Prop :=
  IsPhiDeltaPrimary (phiPow R n hn) δ N

/-- `w`-`δ`-primary hyperideal: `ϕ_w`-`δ`-primary. -/
@[expose] def IsOmegaDeltaPrimary (δ : HyperidealExpansion R) (N : Hyperideal R) : Prop :=
  IsPhiDeltaPrimary (phiOmega R) δ N

/-- `N` is almost prime if and only if `N` is `ϕ_2`-prime. -/
theorem isAlmostPrime_iff_isPhiPrime_phiTwo (N : Hyperideal R) :
    IsAlmostPrime N ↔ IsPhiPrime (phiTwo R) N := Iff.rfl

/-- `N` is `n`-almost prime if and only if `N` is `ϕ_n`-prime. -/
theorem isNAlmostPrime_iff_isPhiPrime_phiPow (n : ℕ) (hn : 1 ≤ n) (N : Hyperideal R) :
    IsNAlmostPrime n hn N ↔ IsPhiPrime (phiPow R n hn) N := Iff.rfl

/-- `N` is `w`-prime if and only if `N` is `ϕ_w`-prime. -/
theorem isOmegaPrime_iff_isPhiPrime_phiOmega (N : Hyperideal R) :
    IsOmegaPrime N ↔ IsPhiPrime (phiOmega R) N := Iff.rfl

/-- `N` is almost prime if and only if `N` is `ϕ_2`-`δ_0`-primary. -/
theorem isAlmostPrime_iff_isPhiDeltaPrimary_phiTwo_deltaZero (N : Hyperideal R) :
    IsAlmostPrime N ↔ IsPhiDeltaPrimary (phiTwo R) (deltaZero R) N := Iff.rfl

end PredicatesUnital

section PredicatesComm
variable {R : Type*} [CommKrasnerHyperring R]

/-- A proper hyperideal `N` of a commutative Krasner hyperring `R` is `ϕ`-primary if
`a * b ∈ N` and `a * b ∉ reductionSet (ϕ N)` imply `a ∈ N ∨ ∃ k : ℕ, b ^ k ∈ N`. -/
@[expose] def IsPhiPrimary (ϕ : Hyperideal R → Option (Hyperideal R)) (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ reductionSet (ϕ N) → a ∈ N ∨ ∃ k : ℕ, b ^ k ∈ N

/-- Characterization of `IsPhiPrimary`. -/
@[grind =] theorem isPhiPrimary_iff {ϕ : Hyperideal R → Option (Hyperideal R)}
    {N : Hyperideal R} :
    IsPhiPrimary ϕ N ↔
      N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ reductionSet (ϕ N) → a ∈ N ∨ ∃ k : ℕ, b ^ k ∈ N :=
  Iff.rfl

/-- Characterization of `IsPhiPrimary` via `Hyperideal.radical`. -/
theorem isPhiPrimary_iff_radical {ϕ : Hyperideal R → Option (Hyperideal R)}
    {N : Hyperideal R} :
    IsPhiPrimary ϕ N ↔
      N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ reductionSet (ϕ N) → a ∈ N ∨ b ∈ N.radical :=
  Iff.rfl

/-- Weakly primary hyperideal: `ϕ_0`-primary. -/
@[expose] def IsWeaklyPrimary (N : Hyperideal R) : Prop :=
  IsPhiPrimary (phiZero R) N

/-- Almost primary hyperideal: `ϕ_2`-primary. -/
@[expose] def IsAlmostPrimary (N : Hyperideal R) : Prop :=
  IsPhiPrimary (phiTwo R) N

/-- `n`-almost primary hyperideal (`1 ≤ n`): `ϕ_n`-primary. -/
@[expose] def IsNAlmostPrimary (n : ℕ) (hn : 1 ≤ n) (N : Hyperideal R) : Prop :=
  IsPhiPrimary (phiPow R n hn) N

/-- `w`-primary hyperideal: `ϕ_w`-primary. -/
@[expose] def IsOmegaPrimary (N : Hyperideal R) : Prop :=
  IsPhiPrimary (phiOmega R) N

/-- `N` is prime if and only if `N` is `ϕ_∅`-prime. -/
theorem isPrime_iff_isPhiPrime_phiEmpty (N : Hyperideal R) :
    N.IsPrime ↔ IsPhiPrime (phiEmpty R) N := by
  rw [Hyperideal.isPrime_iff_mem, IsPhiPrime]
  simp

/-- `N` is primary if and only if `N` is `ϕ_∅`-primary. -/
theorem isPrimary_iff_isPhiPrimary_phiEmpty (N : Hyperideal R) :
    N.IsPrimary ↔ IsPhiPrimary (phiEmpty R) N := by
  rw [Hyperideal.isPrimary_iff, isPhiPrimary_iff_radical]
  simp

/-- `N` is weakly primary if and only if `N` is `ϕ_0`-primary. -/
theorem isWeaklyPrimary_iff_isPhiPrimary_phiZero (N : Hyperideal R) :
    IsWeaklyPrimary N ↔ IsPhiPrimary (phiZero R) N := Iff.rfl

/-- `N` is almost primary if and only if `N` is `ϕ_2`-primary. -/
theorem isAlmostPrimary_iff_isPhiPrimary_phiTwo (N : Hyperideal R) :
    IsAlmostPrimary N ↔ IsPhiPrimary (phiTwo R) N := Iff.rfl

/-- `N` is `n`-almost primary if and only if `N` is `ϕ_n`-primary. -/
theorem isNAlmostPrimary_iff_isPhiPrimary_phiPow (n : ℕ) (hn : 1 ≤ n) (N : Hyperideal R) :
    IsNAlmostPrimary n hn N ↔ IsPhiPrimary (phiPow R n hn) N := Iff.rfl

/-- `N` is `w`-primary if and only if `N` is `ϕ_w`-primary. -/
theorem isOmegaPrimary_iff_isPhiPrimary_phiOmega (N : Hyperideal R) :
    IsOmegaPrimary N ↔ IsPhiPrimary (phiOmega R) N := Iff.rfl

/-- `N` is prime if and only if `N` is `ϕ_∅`-`δ_0`-primary. -/
theorem isPrime_iff_isPhiDeltaPrimary_phiEmpty_deltaZero (N : Hyperideal R) :
    N.IsPrime ↔ IsPhiDeltaPrimary (phiEmpty R) (deltaZero R) N := by
  rw [isPrime_iff_isPhiPrime_phiEmpty, isPhiPrime_iff_isPhiDeltaPrimary_deltaZero]

/-- `N` is primary if and only if `N` is `ϕ_∅`-`δ_1`-primary. -/
theorem isPrimary_iff_isPhiDeltaPrimary_phiEmpty_deltaOne (N : Hyperideal R) :
    N.IsPrimary ↔ IsPhiDeltaPrimary (phiEmpty R) (deltaOne R) N := by
  rw [Hyperideal.isPrimary_iff, IsPhiDeltaPrimary]
  simp

/-- `N` is `ϕ`-primary if and only if `N` is `ϕ`-`δ_1`-primary. -/
theorem isPhiPrimary_iff_isPhiDeltaPrimary_deltaOne
    (ϕ : Hyperideal R → Option (Hyperideal R)) (N : Hyperideal R) :
    IsPhiPrimary ϕ N ↔ IsPhiDeltaPrimary ϕ (deltaOne R) N :=
  isPhiPrimary_iff_radical

end PredicatesComm

/-! ### Section 5: Quotient, Localization, Product, and Idempotent Helpers -/

section QuotientLocalizationHelpers

/-- Induced reduction function `ϕ_M(K) = (ϕ(π_M⁻¹(K)) ⊔ M) / M` (or `none` when
`ϕ(π_M⁻¹(K)) = none`) on the quotient hyperring `R ⧸ M`. -/
def quotientReduction {R : Type*} [NonUnitalKrasnerHyperring R] (M : Hyperideal R)
    (ϕ : Hyperideal R → Option (Hyperideal R)) (K : Hyperideal (R ⧸ M)) :
    Option (Hyperideal (R ⧸ M)) :=
  match ϕ (K.comap (Hyperideal.mkQ M)) with
  | none => none
  | some I => some ((I ⊔ M).map (Hyperideal.mkQ M))

/-- Any element `x ∈ reductionSet (ϕ T)` projects into `reductionSet (quotientReduction M ϕ (T/M))`
whenever `M ≤ T`. -/
theorem mem_quotientReduction_map_of_mem {R : Type*} [NonUnitalKrasnerHyperring R]
    {M T : Hyperideal R} (hMT : M ≤ T) (ϕ : Hyperideal R → Option (Hyperideal R))
    {x : R} (hx : x ∈ reductionSet (ϕ T)) :
    Hyperideal.mkQ M x ∈ reductionSet (quotientReduction M ϕ (T.map (Hyperideal.mkQ M))) := by
  have hcomap : (T.map (Hyperideal.mkQ M)).comap (Hyperideal.mkQ M) = T :=
    Hyperideal.comap_map_of_ker_le (Hyperideal.mkQ_surjective M)
      (by simpa [Hyperideal.ker_mkQ] using hMT)
  unfold quotientReduction
  rw [hcomap]
  cases h : ϕ T with
  | none =>
    rw [h] at hx
    exact False.elim hx
  | some I =>
    rw [h] at hx
    exact (Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective M)).mpr
      ⟨x, (le_sup_left : I ≤ I ⊔ M) hx, rfl⟩

/-- Localization `o_S` of an option-valued hyperideal `o : Option (Hyperideal R)`. -/
@[expose] def localizeOpt {R : Type*} [CommKrasnerHyperring R] (S : Submonoid R)
    (o : Option (Hyperideal R)) : Option (Hyperideal (KrasnerLocalization S)) :=
  match o with
  | none => none
  | some I => some (KrasnerLocalization.mapIdeal S I)

/-- `localizeOpt S none` is `none`. -/
@[simp] theorem localizeOpt_none {R : Type*} [CommKrasnerHyperring R] (S : Submonoid R) :
    localizeOpt S none = none := rfl

/-- `localizeOpt S (some I)` is `some (KrasnerLocalization.mapIdeal S I)`. -/
@[simp] theorem localizeOpt_some {R : Type*} [CommKrasnerHyperring R] (S : Submonoid R)
    (I : Hyperideal R) :
    localizeOpt S (some I) = some (KrasnerLocalization.mapIdeal S I) := rfl

/-- Any `a ∈ reductionSet o` gives a fraction `mk S a s ∈ reductionSet (localizeOpt S o)`. -/
theorem mk_mem_localizeOpt {R : Type*} [CommKrasnerHyperring R] {S : Submonoid R}
    {o : Option (Hyperideal R)} {a : R} (ha : a ∈ reductionSet o) (s : S) :
    KrasnerLocalization.mk S a s ∈ reductionSet (localizeOpt S o) := by
  cases o with
  | none => exact False.elim ha
  | some I => exact KrasnerLocalization.mk_mem_mapIdeal ha s

/-- Induced localization reduction `ϕ_S(M) = (ϕ(M ∩ R))_S` on `KrasnerLocalization S`. -/
def inducedLocReduction {R : Type*} [CommKrasnerHyperring R] (S : Submonoid R)
    (ϕ : Hyperideal R → Option (Hyperideal R))
    (M : Hyperideal (KrasnerLocalization S)) :
    Option (Hyperideal (KrasnerLocalization S)) :=
  localizeOpt S (ϕ (M.comap (KrasnerLocalization.locKrasnerHom S)))

/-- For any monotone hyperideal reduction `ϕ`, `ϕ(T)_S ⊆ inducedLocReduction S ϕ (T_S)`. -/
theorem localizeOpt_le_inducedLocReduction {R : Type*} [CommKrasnerHyperring R]
    (S : Submonoid R) (ϕ : HyperidealReduction R) (T : Hyperideal R) :
    leReductionVal (localizeOpt S (ϕ T))
      (inducedLocReduction S ϕ (KrasnerLocalization.mapIdeal S T)) := by
  have hle : T ≤ (KrasnerLocalization.mapIdeal S T).comap (KrasnerLocalization.locKrasnerHom S) :=
    fun x hx ↦ KrasnerLocalization.mk_mem_mapIdeal hx 1
  have hmono := ϕ.mono hle
  unfold inducedLocReduction
  cases h₁ : ϕ T with
  | none => simp
  | some I =>
    cases h₂ :
      ϕ ((KrasnerLocalization.mapIdeal S T).comap (KrasnerLocalization.locKrasnerHom S)) with
    | none =>
      rw [leReductionVal, h₁, h₂] at hmono
      exact False.elim (hmono I.zero_mem)
    | some J =>
      rw [leReductionVal, h₁, h₂, reductionSet_some, reductionSet_some] at hmono
      exact leReductionVal_some_iff.mpr (KrasnerLocalization.mapIdeal_mono S hmono)

end QuotientLocalizationHelpers

section ProductAndIdempotentHelpers

/-- Product function `φ₁ × φ₂` on hyperideals of `KrasnerProd R₁ R₂`, sending `K` to
`some (prod I₁ I₂)` when `φ₁ (prodFst K) = some I₁` and `φ₂ (prodSnd K) = some I₂`, and `none`
otherwise. -/
@[expose]
def prodReduction {R₁ R₂ : Type*} [NonUnitalKrasnerHyperring R₁]
    [NonUnitalKrasnerHyperring R₂]
    (φ₁ : Hyperideal R₁ → Option (Hyperideal R₁))
    (φ₂ : Hyperideal R₂ → Option (Hyperideal R₂))
    (K : Hyperideal (KrasnerProd R₁ R₂)) :
    Option (Hyperideal (KrasnerProd R₁ R₂)) :=
  match φ₁ (Hyperideal.prodFst K), φ₂ (Hyperideal.prodSnd K) with
  | some I₁, some I₂ => some (Hyperideal.prod I₁ I₂)
  | _, _ => none

/-- Membership characterization for `reductionSet (prodReduction φ₁ φ₂ K)`:
`p ∈ reductionSet (prodReduction φ₁ φ₂ K) ↔ p.fst ∈ reductionSet (φ₁ (prodFst K)) ∧
p.snd ∈ reductionSet (φ₂ (prodSnd K))`. -/
@[simp, grind =] theorem mem_reductionSet_prodReduction {R₁ R₂ : Type*}
    [NonUnitalKrasnerHyperring R₁] [NonUnitalKrasnerHyperring R₂]
    (φ₁ : Hyperideal R₁ → Option (Hyperideal R₁))
    (φ₂ : Hyperideal R₂ → Option (Hyperideal R₂))
    (K : Hyperideal (KrasnerProd R₁ R₂)) (p : KrasnerProd R₁ R₂) :
    p ∈ reductionSet (prodReduction φ₁ φ₂ K) ↔
      p.fst ∈ reductionSet (φ₁ (Hyperideal.prodFst K)) ∧
      p.snd ∈ reductionSet (φ₂ (Hyperideal.prodSnd K)) := by
  unfold prodReduction
  cases h₁ : φ₁ (Hyperideal.prodFst K) <;> cases h₂ : φ₂ (Hyperideal.prodSnd K) <;>
    simp

/-- Bundled product `HyperidealReduction` formed from reductions `φ₁` and `φ₂`. -/
@[expose]
def prodHyperidealReduction {R₁ R₂ : Type*} [NonUnitalKrasnerHyperring R₁]
    [NonUnitalKrasnerHyperring R₂]
    (φ₁ : HyperidealReduction R₁) (φ₂ : HyperidealReduction R₂) :
    HyperidealReduction (KrasnerProd R₁ R₂) where
  toFun := prodReduction φ₁ φ₂
  apply_le' K p hp := by
    rw [mem_reductionSet_prodReduction] at hp
    have h1 : (⟨p.fst, 0⟩ : KrasnerProd R₁ R₂) ∈ K := φ₁.apply_le (Hyperideal.prodFst K) hp.1
    have h2 : (⟨0, p.snd⟩ : KrasnerProd R₁ R₂) ∈ K := φ₂.apply_le (Hyperideal.prodSnd K) hp.2
    have hsum : p ∈ HyperAdd.hadd (⟨p.fst, 0⟩ : KrasnerProd R₁ R₂) ⟨0, p.snd⟩ := by
      rw [KrasnerProd.mem_hadd_iff]
      simp
    exact K.hadd_subset h1 h2 hsum
  mono' K₁ K₂ hK p hp := by
    rw [mem_reductionSet_prodReduction] at hp ⊢
    have h1 : Hyperideal.prodFst K₁ ≤ Hyperideal.prodFst K₂ := fun x hx ↦ hK hx
    have h2 : Hyperideal.prodSnd K₁ ≤ Hyperideal.prodSnd K₂ := fun y hy ↦ hK hy
    exact ⟨φ₁.mono h1 hp.1, φ₂.mono h2 hp.2⟩

/-- Bundled product `HyperidealExpansion` formed from expansions `γ₁` and `γ₂`. -/
@[expose]
def prodHyperidealExpansion {R₁ R₂ : Type*} [KrasnerHyperring R₁] [KrasnerHyperring R₂]
    (γ₁ : HyperidealExpansion R₁) (γ₂ : HyperidealExpansion R₂) :
    HyperidealExpansion (KrasnerProd R₁ R₂) where
  toFun K := Hyperideal.prod (γ₁ (Hyperideal.prodFst K)) (γ₂ (Hyperideal.prodSnd K))
  le_apply' K := by
    calc
      K = Hyperideal.prod (Hyperideal.prodFst K) (Hyperideal.prodSnd K) := Hyperideal.eq_prod K
      _ ≤ Hyperideal.prod (γ₁ (Hyperideal.prodFst K)) (γ₂ (Hyperideal.prodSnd K)) :=
        Hyperideal.prod_mono (γ₁.le_apply _) (γ₂.le_apply _)
  mono' K₁ K₂ hK := by
    have h1 : Hyperideal.prodFst K₁ ≤ Hyperideal.prodFst K₂ := fun x hx ↦ hK hx
    have h2 : Hyperideal.prodSnd K₁ ≤ Hyperideal.prodSnd K₂ := fun y hy ↦ hK hy
    exact Hyperideal.prod_mono (γ₁.mono h1) (γ₂.mono h2)

/-- Restriction of a hyperideal `M : Hyperideal R` to the unital principal hyperring
`Hyperideal.span ({e} : Set R)` generated by an idempotent `e` (`e * e = e`). -/
@[expose] def idempotentSubHyperideal {R : Type*} [CommKrasnerHyperring R] {e : R} (he : e * e = e)
    (M : Hyperideal R) :
    @Hyperideal (Hyperideal.span ({e} : Set R))
      (CommKrasnerHyperring.idempotentSpanHyperring he).toNonUnitalKrasnerHyperring where
  carrier := {x : Hyperideal.span ({e} : Set R) | (x : R) ∈ M}
  zero_mem' := M.zero_mem
  hadd_subset' {_ _} hx hy _ hz := M.hadd_subset hx hy hz
  neg_mem' {_} hx := M.neg_mem hx
  mul_left_mem' r {_} hx := M.mul_left_mem r.1 hx
  mul_right_mem' {_} r hx := M.mul_right_mem r.1 hx

/-- Membership characterization for `idempotentSubHyperideal`. -/
@[simp] theorem mem_idempotentSubHyperideal_iff {R : Type*} [CommKrasnerHyperring R]
    {e : R} (he : e * e = e) (M : Hyperideal R) (x : Hyperideal.span ({e} : Set R)) :
    x ∈ idempotentSubHyperideal he M ↔ (x : R) ∈ M := Iff.rfl

end ProductAndIdempotentHelpers

end Papers.arxiv_2111_02501

end
