module
/- Source paper attribution (adapted work):
   Adapted from Maria Axenovich, Christian Winter (https://arxiv.org/abs/2110.07648); copyright
   (c) 2021 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
public import PaperLib.Combinatorics.Ramsey.PosetRamsey
public import PaperLib.Order.Extension.ForestPoset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Perm
/-!
# Forbidden-Fan Poset Structure, Good Cube Embeddings, and the Prefix-Chain Shift Lemma
Foundational definitions and structural/extremal results for two-color off-diagonal poset Ramsey
numbers $R(P, Q)$ in finite Boolean lattices:
1. **Two-color poset Ramsey API and finite ground-set Boolean lattices**: universe-polymorphic
   two-color Ramsey predicate `Papers.arxiv_2110_07648.IsPosetRamsey₂` and threshold
   `Papers.arxiv_2110_07648.posetRamsey₂` (with `false` representing blue and `true` representing
   red), symmetry, order-embedding monotonicity, Boolean-complementation order-dual invariance
   (`Papers.arxiv_2110_07648.finsetComplOrderIso`,
   `Papers.arxiv_2110_07648.posetRamsey₂_orderDual`,
   `Papers.arxiv_2110_07648.posetRamsey₂_orderDual_left_finset`), the exact base evaluation
   $R(Q_1, Q_n) = n + 1$ (`Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_one`), and
   powerset-subposet order isomorphisms (`Papers.arxiv_2110_07648.powersetOrderIsoFinset`,
   `Papers.arxiv_2110_07648.powersetOrderIsoFin`,
   `Papers.arxiv_2110_07648.isPosetRamseyOn_powerset_iff`).
2. **Structure of $\Lambda$-free and $V$-free posets**: up-trees
   (`Papers.arxiv_2110_07648.IsUpTree`), down-trees (`Papers.arxiv_2110_07648.IsDownTree`),
   vertexwise-incomparable subposets (`Papers.arxiv_2110_07648.IndepSubposets`), independent
   up-tree / down-tree / chain covers (`Papers.arxiv_2110_07648.IsIndepUpTreeCover`,
   `Papers.arxiv_2110_07648.IsIndepDownTreeCover`,
   `Papers.arxiv_2110_07648.IsIndepChainCover`), unconditional $\Lambda$-freeness of pairwise
   independent unions of up-trees
   (`Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_of_iUnion_indep_upTrees`),
   characterizations of finite $\Lambda$-free and $V$-free posets alongside unconditional
   $(\Lambda, V)$-free chain covers
   (`Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_and_dual_iff_isIndepChainCover`), the
   finite disjoint-chain decomposition
   $P \simeq_o \Sigma_{i : \mathrm{Fin}\,k} \mathrm{Fin}\,(\ell_i)$
   (`Papers.arxiv_2110_07648.exists_orderIso_sigma_fin_of_isPosetPatternFree`), and `[Finite P]`
   sharpness disproofs on `ℤ` and `ℕ`.
3. **$X$-good Boolean cube embeddings**: `Papers.arxiv_2110_07648.IsGoodCubeEmbedding`,
   `Papers.arxiv_2110_07648.IsGoodCubeCopy`, `Papers.arxiv_2110_07648.HasMonoGoodCubeCopy`,
   range-preserving singleton-representative relabeling
   (`Papers.arxiv_2110_07648.exists_subset_goodCubeEmbedding_range_eq`), and the
   proper-ground-subset embedding lemma
   (`Papers.arxiv_2110_07648.exists_ssubset_goodCubeEmbedding`).
4. **Prefix-chain shift lemma and $R(Q_2, Q_n)$ upper bound**: ordered prefix subsets
   `Papers.arxiv_2110_07648.prefixFinset`, the dichotomy between a red $X$-good copy of
   $\mathcal{Q}(X)$ and a blue prefix chain of length $k + 1$
   (`Papers.arxiv_2110_07648.exists_red_goodCubeCopy_or_blue_prefixChain`), the chain-free
   avoidance corollary (`Papers.arxiv_2110_07648.exists_cubeCopy_disjoint_of_isEmpty_chain`), and
   the Grósz–Methuku–Tompkins upper bound $R(Q_2, Q_n) \le n + (2 + \varepsilon) n / \log_2 n$
   (`Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_upper`).
## Main declarations

- `Papers.arxiv_2110_07648.IsPosetRamsey₂`, `Papers.arxiv_2110_07648.posetRamsey₂`,
  `Papers.arxiv_2110_07648.finsetComplOrderIso`, `Papers.arxiv_2110_07648.posetRamsey₂_orderDual`,
  `Papers.arxiv_2110_07648.posetRamsey₂_orderDual_left_finset`,
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_one`,
  `Papers.arxiv_2110_07648.powersetOrderIsoFinset`, `Papers.arxiv_2110_07648.powersetOrderIsoFin`,
  `Papers.arxiv_2110_07648.isPosetRamseyOn_powerset_iff`: two-color poset Ramsey numbers and
  finite powerset isomorphisms.
- `Papers.arxiv_2110_07648.IsUpTree`, `Papers.arxiv_2110_07648.IsDownTree`,
  `Papers.arxiv_2110_07648.IndepSubposets`, `Papers.arxiv_2110_07648.IsIndepUpTreeCover`,
  `Papers.arxiv_2110_07648.IsIndepDownTreeCover`, `Papers.arxiv_2110_07648.IsIndepChainCover`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_of_iUnion_indep_upTrees`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_iff_isIndepUpTreeCover`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_dual_fanPoset_two_iff_isIndepDownTreeCover`,
  `Papers.arxiv_2110_07648.isIndepChainCover_of_isPosetPatternFree_fanPoset_two_and_dual`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_and_dual_iff_isIndepChainCover`,
  `Papers.arxiv_2110_07648.exists_orderIso_sigma_fin_of_isPosetPatternFree`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_and_not_isIndepUpTreeCover_int`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_dual_fanPoset_two_and_not_isIndepDownTreeCover_int`,
  `Papers.arxiv_2110_07648.not_isPosetRamsey₂_nat`: characterizations and finiteness sharpness for
  $\Lambda$-free and $V$-free posets.
- `Papers.arxiv_2110_07648.IsGoodCubeEmbedding`, `Papers.arxiv_2110_07648.IsGoodCubeCopy`,
  `Papers.arxiv_2110_07648.HasMonoGoodCubeCopy`,
  `Papers.arxiv_2110_07648.exists_subset_goodCubeEmbedding_range_eq`,
  `Papers.arxiv_2110_07648.exists_ssubset_goodCubeEmbedding`: $X$-good Boolean sublattice
  embeddings.
- `Papers.arxiv_2110_07648.prefixFinset`,
  `Papers.arxiv_2110_07648.exists_red_goodCubeCopy_or_blue_prefixChain`,
  `Papers.arxiv_2110_07648.exists_cubeCopy_disjoint_of_isEmpty_chain`,
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_upper`: recursive prefix-chain shift
  lemma and asymptotic upper bound on $R(Q_2, Q_n)$.

## Source correspondence

Corresponds to `Ramsey_Qn_V-preprint.tex` (Sections 1–2.3):
- Section 1 & Section 2.1 (definitions, duality, and $R(Q_1, Q_n) = n + 1$ on line 172):
  `Papers.arxiv_2110_07648.IsPosetRamsey₂`, `Papers.arxiv_2110_07648.posetRamsey₂`,
  `Papers.arxiv_2110_07648.finsetComplOrderIso`, `Papers.arxiv_2110_07648.posetRamsey₂_orderDual`,
  `Papers.arxiv_2110_07648.posetRamsey₂_orderDual_left_finset`,
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_one`,
  `Papers.arxiv_2110_07648.powersetOrderIsoFinset`, `Papers.arxiv_2110_07648.powersetOrderIsoFin`.
- `\label{strucL}` (line 265, and line 286 dual): `Papers.arxiv_2110_07648.IsUpTree`,
  `Papers.arxiv_2110_07648.IsDownTree`, `Papers.arxiv_2110_07648.IndepSubposets`,
  `Papers.arxiv_2110_07648.IsIndepUpTreeCover`, `Papers.arxiv_2110_07648.IsIndepDownTreeCover`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_of_iUnion_indep_upTrees`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_of_sUnion_indep_upTrees`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_iff_isIndepUpTreeCover`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_dual_fanPoset_two_iff_isIndepDownTreeCover`, plus
  finiteness-sharpness disproofs
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_and_not_isIndepUpTreeCover_int`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_dual_fanPoset_two_and_not_isIndepDownTreeCover_int`,
  and `Papers.arxiv_2110_07648.not_isPosetRamsey₂_nat` (for `\label{thm-MAIN}`, line 192).
- `\label{strucI}`: `Papers.arxiv_2110_07648.IsIndepChainCover`,
  `Papers.arxiv_2110_07648.isIndepChainCover_of_isPosetPatternFree_fanPoset_two_and_dual`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_and_dual_iff_isIndepChainCover`,
  `Papers.arxiv_2110_07648.exists_orderIso_sigma_fin_of_isPosetPatternFree`.
- `\label{embed_lem}`: `Papers.arxiv_2110_07648.IsGoodCubeEmbedding`,
  `Papers.arxiv_2110_07648.IsGoodCubeCopy`, `Papers.arxiv_2110_07648.HasMonoGoodCubeCopy`,
  `Papers.arxiv_2110_07648.exists_subset_goodCubeEmbedding_range_eq`,
  `Papers.arxiv_2110_07648.exists_ssubset_goodCubeEmbedding`.
- `\label{shift_lem}`: `Papers.arxiv_2110_07648.prefixFinset`,
  `Papers.arxiv_2110_07648.exists_red_goodCubeCopy_or_blue_prefixChain`.
- `\label{shift_cor}`: `Papers.arxiv_2110_07648.exists_cubeCopy_disjoint_of_isEmpty_chain`.
- `\label{thm_grosz}` (upper bound, Section 2.3 proof):
  `Papers.arxiv_2110_07648.posetRamsey₂_finset_fin_two_upper`.
-/

@[expose] public section

namespace Papers.arxiv_2110_07648

open Order

/-! ### 1. Two-Color Off-Diagonal Poset Ramsey Numbers and Powerset Subposets -/

section TwoColorPosetRamsey

universe u v

/-- Universe-polymorphic `Bool`-indexed poset family assigning `ULift P` to `false` (blue) and
`ULift Q` to `true` (red). -/
def twoColorPoset (P : Type u) (Q : Type v) : Bool → Type (max u v)
  | false => ULift.{v} P
  | true => ULift.{u} Q

@[scoped simp] lemma twoColorPoset_false (P : Type u) (Q : Type v) :
    twoColorPoset P Q false = ULift.{v} P := rfl

@[scoped simp] lemma twoColorPoset_true (P : Type u) (Q : Type v) :
    twoColorPoset P Q true = ULift.{u} Q := rfl

/-- Pointwise `LE` instance on `Papers.arxiv_2110_07648.twoColorPoset P Q`. -/
scoped instance instLETwoColorPoset (P : Type u) (Q : Type v) [LE P] [LE Q] (c : Bool) :
    LE (twoColorPoset P Q c) :=
  match c with
  | false => inferInstanceAs (LE (ULift.{v} P)) | true => inferInstanceAs (LE (ULift.{u} Q))

/-- Pointwise `PartialOrder` instance on `Papers.arxiv_2110_07648.twoColorPoset P Q` whose
underlying `LE` coincides definitionally with `Papers.arxiv_2110_07648.instLETwoColorPoset`. -/
scoped instance instPartialOrderTwoColorPoset (P : Type u) (Q : Type v)
    [PartialOrder P] [PartialOrder Q] (c : Bool) :
    PartialOrder (twoColorPoset P Q c) where
  toLE := instLETwoColorPoset P Q c
  lt := match c with | false => fun x y ↦ x.down < y.down | true => fun x y ↦ x.down < y.down
  le_refl := match c with | false => fun x ↦ le_refl x.down | true => fun x ↦ le_refl x.down
  le_trans := match c with | false => fun _ _ _ ↦ le_trans | true => fun _ _ _ ↦ le_trans
  lt_iff_le_not_ge := match c with
    | false => fun _ _ ↦ lt_iff_le_not_ge | true => fun _ _ ↦ lt_iff_le_not_ge
  le_antisymm := match c with
    | false => fun _ _ h₁ h₂ ↦ ULift.ext (le_antisymm h₁ h₂)
    | true => fun _ _ h₁ h₂ ↦ ULift.ext (le_antisymm h₁ h₂)

/-- Pointwise `Finite` instance on `Papers.arxiv_2110_07648.twoColorPoset P Q`. -/
scoped instance instFiniteTwoColorPoset (P : Type u) (Q : Type v) [Finite P] [Finite Q]
    (c : Bool) : Finite (twoColorPoset P Q c) := match c with
  | false => inferInstanceAs (Finite (ULift.{v} P)) | true => inferInstanceAs (Finite (ULift.{u} Q))

private def uliftOrderIso (α : Type u) [LE α] : ULift.{v} α ≃o α :=
  { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }

/-- Two-color Boolean-lattice poset Ramsey predicate: every blue/red (`false`/`true`) coloring of
`Finset (Fin N)` contains either a blue (`false`) induced copy of `P` or a red (`true`) induced
copy of `Q`. -/
def IsPosetRamsey₂ (N : ℕ) (P : Type u) (Q : Type v) [LE P] [LE Q] : Prop :=
  IsPosetRamsey N (twoColorPoset P Q)

/-- Definitional equality for `Order.IsPosetRamsey₂`. -/
lemma isPosetRamsey₂_def (N : ℕ) (P : Type u) (Q : Type v) [LE P] [LE Q] :
    IsPosetRamsey₂ N P Q = IsPosetRamsey N (twoColorPoset P Q) := rfl

@[scoped simp, scoped grind =]
lemma isPosetRamsey₂_iff {N : ℕ} {P : Type u} {Q : Type v} [LE P] [LE Q] :
    IsPosetRamsey₂ N P Q ↔
      ∀ χ : Finset (Fin N) → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true := by
  rw [isPosetRamsey₂_def, isPosetRamsey_iff]
  refine forall_congr' fun χ ↦ ?_
  rw [Bool.exists_bool]
  exact or_congr (HasMonoPosetCopy.congr_left (uliftOrderIso P))
    (HasMonoPosetCopy.congr_left (uliftOrderIso Q))

/-- The two-color off-diagonal Boolean-lattice poset Ramsey number $R(P, Q)$: the least dimension
`N : ℕ` such that every `Bool`-coloring of `Finset (Fin N)` contains either a blue (`false`) copy
of `P` or a red (`true`) copy of `Q`. -/
noncomputable def posetRamsey₂ (P : Type u) (Q : Type v) [LE P] [LE Q] : ℕ :=
  posetRamsey (twoColorPoset P Q)

/-- Definitional equality for `Order.posetRamsey₂`. -/
lemma posetRamsey₂_def (P : Type u) (Q : Type v) [LE P] [LE Q] :
    posetRamsey₂ P Q = posetRamsey (twoColorPoset P Q) := rfl

/-- Upward monotonicity of `Order.IsPosetRamsey₂` in the Boolean lattice dimension `N`. -/
private lemma IsPosetRamsey₂.mono {M N : ℕ} {P : Type u} {Q : Type v} [LE P] [LE Q]
    (hMN : M ≤ N) (h : IsPosetRamsey₂ M P Q) : IsPosetRamsey₂ N P Q :=
  IsPosetRamsey.mono hMN h

/-- Attainment: for finite partial orders `P` and `Q`, `Finset (Fin (posetRamsey₂ P Q))` satisfies
`IsPosetRamsey₂`. -/
theorem isPosetRamsey₂_posetRamsey₂ (P : Type u) (Q : Type v)
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] :
    IsPosetRamsey₂ (posetRamsey₂ P Q) P Q :=
  isPosetRamsey_posetRamsey (twoColorPoset P Q)

/-- Upper-bound threshold characterization of `Order.posetRamsey₂` for finite partial orders. -/
theorem posetRamsey₂_le_iff {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] {N : ℕ} :
    posetRamsey₂ P Q ≤ N ↔ IsPosetRamsey₂ N P Q :=
  posetRamsey_le_iff (twoColorPoset P Q)

/-- Lower-bound threshold characterization of `Order.posetRamsey₂` for finite partial orders. -/
theorem le_posetRamsey₂_iff {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] {N : ℕ} :
    N ≤ posetRamsey₂ P Q ↔ ∀ M < N, ¬ IsPosetRamsey₂ M P Q :=
  le_posetRamsey_iff (twoColorPoset P Q)

/-- Any dimension `N` failing `IsPosetRamsey₂ N P Q` lies strictly below `posetRamsey₂ P Q`. -/
theorem lt_posetRamsey₂_of_not_isPosetRamsey₂ {P : Type u} {Q : Type v}
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] {N : ℕ}
    (h : ¬ IsPosetRamsey₂ N P Q) : N < posetRamsey₂ P Q :=
  lt_posetRamsey_of_not_isPosetRamsey (twoColorPoset P Q) h

end TwoColorPosetRamsey

section TwoColorSymmetryAndFunctoriality

/-- Swapping the two target posets preserves `Order.IsPosetRamsey₂` via color negation. -/
theorem isPosetRamsey₂_comm {N : ℕ} {P Q : Type*} [LE P] [LE Q] :
    IsPosetRamsey₂ N P Q ↔ IsPosetRamsey₂ N Q P := by
  simp only [isPosetRamsey₂_iff]
  exact ⟨fun h χ ↦ (h (Bool.not ∘ χ)).symm.imp
      (fun ⟨f, hf⟩ ↦ ⟨f, fun x ↦ by simpa using hf x⟩)
      (fun ⟨f, hf⟩ ↦ ⟨f, fun x ↦ by simpa using hf x⟩),
    fun h χ ↦ (h (Bool.not ∘ χ)).symm.imp
      (fun ⟨f, hf⟩ ↦ ⟨f, fun x ↦ by simpa using hf x⟩)
      (fun ⟨f, hf⟩ ↦ ⟨f, fun x ↦ by simpa using hf x⟩)⟩

/-- Symmetry of the two-color poset Ramsey number: $R(P, Q) = R(Q, P)$. -/
private lemma posetRamsey₂_comm (P Q : Type*) [LE P] [LE Q] :
    posetRamsey₂ P Q = posetRamsey₂ Q P := by
  simp only [posetRamsey₂_def, posetRamsey_def, ← isPosetRamsey₂_def]
  congr 1; ext N; exact isPosetRamsey₂_comm

/-- Order-isomorphism invariance of `Order.posetRamsey₂` in both arguments. -/
theorem posetRamsey₂_congr {P₁ P₂ Q₁ Q₂ : Type*} [LE P₁] [LE P₂] [LE Q₁] [LE Q₂]
    (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) :
    posetRamsey₂ P₁ Q₁ = posetRamsey₂ P₂ Q₂ := by
  simp only [posetRamsey₂_def, posetRamsey_def, ← isPosetRamsey₂_def, isPosetRamsey₂_iff]
  congr 1; ext N
  exact forall_congr' fun _ ↦
    or_congr (HasMonoPosetCopy.congr_left eP) (HasMonoPosetCopy.congr_left eQ)

/-- Monotonicity of `Order.posetRamsey₂` under order embeddings of finite target posets. -/
theorem posetRamsey₂_le_of_orderEmbedding {P₁ P₂ Q₁ Q₂ : Type*}
    [LE P₁] [PartialOrder P₂] [Finite P₂] [LE Q₁] [PartialOrder Q₂] [Finite Q₂]
    (fP : P₁ ↪o P₂) (fQ : Q₁ ↪o Q₂) :
    posetRamsey₂ P₁ Q₁ ≤ posetRamsey₂ P₂ Q₂ :=
  posetRamsey_le_of_orderEmbedding (P₁ := twoColorPoset P₁ Q₁) (P₂ := twoColorPoset P₂ Q₂) fun
    | false => (uliftOrderIso P₁).toOrderEmbedding.trans
        (fP.trans (uliftOrderIso P₂).symm.toOrderEmbedding)
    | true => (uliftOrderIso Q₁).toOrderEmbedding.trans
        (fQ.trans (uliftOrderIso Q₂).symm.toOrderEmbedding)

/-- On equal arguments, `Order.posetRamsey₂ P P` coincides with `Order.posetRamseyDiag 2 P`. -/
theorem posetRamsey₂_self_eq_posetRamseyDiag (P : Type*) [LE P] :
    posetRamsey₂ P P = posetRamseyDiag 2 P := by
  rw [posetRamsey₂_def, posetRamseyDiag_def]
  have hcongr : posetRamsey (twoColorPoset P P) = posetRamsey (fun _ : Bool ↦ P) :=
    posetRamsey_congr_poset fun | false => uliftOrderIso P | true => uliftOrderIso P
  let σ : Fin 2 ≃ Bool :=
    { toFun := fun | ⟨0, _⟩ => false | ⟨1, _⟩ => true
      invFun := fun | false => 0 | true => 1
      left_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      right_inv := fun | false => rfl | true => rfl }
  exact hcongr.trans (posetRamsey_comp_equiv σ).symm

/-- Order isomorphism `Finset α ≃o (Finset α)ᵒᵈ` given by complementation `A ↦ toDual Aᶜ` in a
finite ground type `α`. -/
def finsetComplOrderIso (α : Type*) [Fintype α] [DecidableEq α] : Finset α ≃o (Finset α)ᵒᵈ where
  toFun A := OrderDual.toDual Aᶜ
  invFun B := (OrderDual.ofDual B)ᶜ
  left_inv A := compl_compl A
  right_inv B := congrArg OrderDual.toDual (compl_compl (OrderDual.ofDual B))
  map_rel_iff' := compl_le_compl_iff_le

@[scoped simp] lemma finsetComplOrderIso_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) : finsetComplOrderIso α A = OrderDual.toDual Aᶜ := rfl

@[scoped simp] lemma finsetComplOrderIso_symm_apply {α : Type*} [Fintype α] [DecidableEq α]
    (B : (Finset α)ᵒᵈ) : (finsetComplOrderIso α).symm B = (OrderDual.ofDual B)ᶜ := rfl

private def orderDualComplEmbedding {N : ℕ} {P : Type*} [LE P] (f : Pᵒᵈ ↪o Finset (Fin N)) :
    P ↪o Finset (Fin N) :=
  ⟨⟨fun x ↦ (f (OrderDual.toDual x))ᶜ,
    fun _ _ h ↦ OrderDual.toDual.injective (f.injective (compl_inj_iff.mp h))⟩,
    compl_le_compl_iff_le.trans f.map_rel_iff⟩

private def toOrderDualComplEmbedding {N : ℕ} {P : Type*} [LE P] (f : P ↪o Finset (Fin N)) :
    Pᵒᵈ ↪o Finset (Fin N) :=
  ⟨⟨fun x ↦ (f (OrderDual.ofDual x))ᶜ,
    fun _ _ h ↦ OrderDual.ofDual.injective (f.injective (compl_inj_iff.mp h))⟩,
    compl_le_compl_iff_le.trans f.map_rel_iff⟩

/-- Reversing the order on both target posets preserves `Order.IsPosetRamsey₂` via Boolean
complementation on `Finset (Fin N)`. -/
theorem isPosetRamsey₂_orderDual {N : ℕ} {P Q : Type*} [LE P] [LE Q] :
    IsPosetRamsey₂ N Pᵒᵈ Qᵒᵈ ↔ IsPosetRamsey₂ N P Q := by
  simp only [isPosetRamsey₂_iff]
  refine ⟨fun h χ ↦ (h fun A ↦ χ Aᶜ).imp
      (fun ⟨f, hf⟩ ↦ ⟨orderDualComplEmbedding f, fun x ↦ hf (OrderDual.toDual x)⟩)
      (fun ⟨f, hf⟩ ↦ ⟨orderDualComplEmbedding f, fun x ↦ hf (OrderDual.toDual x)⟩),
    fun h χ ↦ (h fun A ↦ χ Aᶜ).imp
      (fun ⟨f, hf⟩ ↦ ⟨toOrderDualComplEmbedding f, fun x ↦ hf (OrderDual.ofDual x)⟩)
      (fun ⟨f, hf⟩ ↦ ⟨toOrderDualComplEmbedding f, fun x ↦ hf (OrderDual.ofDual x)⟩)⟩

/-- Order-dual invariance of `Order.posetRamsey₂`: $R(P^{\mathrm{od}}, Q^{\mathrm{od}}) = R(P, Q)$.
-/
theorem posetRamsey₂_orderDual (P Q : Type*) [LE P] [LE Q] :
    posetRamsey₂ Pᵒᵈ Qᵒᵈ = posetRamsey₂ P Q := by
  simp only [posetRamsey₂_def, posetRamsey_def, ← isPosetRamsey₂_def]
  congr 1; ext N; exact isPosetRamsey₂_orderDual

/-- Self-duality of `Finset (Fin n)` yields $R(P^{\mathrm{od}}, Q_n) = R(P, Q_n)$ for every
relational type `P` and dimension `n : ℕ`. -/
theorem posetRamsey₂_orderDual_left_finset (P : Type*) [LE P] (n : ℕ) :
    posetRamsey₂ Pᵒᵈ (Finset (Fin n)) = posetRamsey₂ P (Finset (Fin n)) := by
  rw [← posetRamsey₂_orderDual P (Finset (Fin n))]
  exact posetRamsey₂_congr (OrderIso.refl Pᵒᵈ) (finsetComplOrderIso (Fin n))

end TwoColorSymmetryAndFunctoriality

section PowersetBooleanLattice

/-- Canonical order isomorphism `↥Z.powerset ≃o Finset ↥Z` between the powerset subposet of a
finite ground set `Z : Finset α` and `Finset ↥Z`. -/
def powersetOrderIsoFinset {α : Type*} [DecidableEq α] (Z : Finset α) :
    ↥Z.powerset ≃o Finset ↥Z where
  toFun W := Z.attach.filter fun x ↦ x.1 ∈ W.1
  invFun S := ⟨S.image Subtype.val, Finset.mem_powerset.mpr fun y hy ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy; exact x.2⟩
  left_inv W := Subtype.ext <| Finset.ext fun y ↦ by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨_, hxW, hxy⟩ ↦ hxy ▸ hxW,
      fun hyW ↦ ⟨⟨y, Finset.mem_powerset.mp W.2 hyW⟩, hyW, rfl⟩⟩
  right_inv S := Finset.ext fun x ↦ by
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_image]
    exact ⟨fun ⟨_, hyS, hyx⟩ ↦ Subtype.ext hyx ▸ hyS, fun hxS ↦ ⟨x, hxS, rfl⟩⟩
  map_rel_iff' {W₁ W₂} := by
    change Z.attach.filter (fun x ↦ x.1 ∈ W₁.1) ⊆
        Z.attach.filter (fun x ↦ x.1 ∈ W₂.1) ↔ W₁.1 ⊆ W₂.1
    refine ⟨fun h y hy₁ ↦ ?_, fun h x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩⟩
    exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ ⟨y, Finset.mem_powerset.mp W₁.2 hy₁⟩, hy₁⟩))).2

@[scoped simp, scoped grind =] lemma mem_powersetOrderIsoFinset_iff {α : Type*} [DecidableEq α]
    {Z : Finset α} (W : ↥Z.powerset) (x : ↥Z) :
    x ∈ powersetOrderIsoFinset Z W ↔ x.1 ∈ W.1 := by simp [powersetOrderIsoFinset]

@[scoped simp, scoped grind =] lemma powersetOrderIsoFinset_symm_coe {α : Type*} [DecidableEq α]
    {Z : Finset α} (S : Finset ↥Z) :
    ((powersetOrderIsoFinset Z).symm S : Finset α) = S.image Subtype.val := rfl

/-- Order isomorphism identifying `↥Z.powerset` (for `Z.card = n`) with `Finset (Fin n)`. -/
noncomputable def powersetOrderIsoFin {α : Type*} [DecidableEq α] {Z : Finset α} {n : ℕ}
    (hZ : Z.card = n) : ↥Z.powerset ≃o Finset (Fin n) :=
  (powersetOrderIsoFinset Z).trans
    (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hZ])))

/-- For any finite ground set `Z : Finset α` with `Z.card = n`, `↥Z.powerset` is poset-Ramsey for
`P` iff `Finset (Fin n)` is poset-Ramsey for `P`. -/
theorem isPosetRamseyOn_powerset_iff {α κ : Type*} {Z : Finset α} {n : ℕ}
    (hZ : Z.card = n) {P : κ → Type*} [∀ c, LE (P c)] :
    IsPosetRamseyOn ↥Z.powerset P ↔ IsPosetRamsey n P := by
  classical exact (powersetOrderIsoFin hZ).isPosetRamseyOn_iff

/-- Two-color Ramsey characterization on `↥Z.powerset` for a ground set `Z` of size `N`. -/
theorem isPosetRamsey₂_iff_forall_powerset {α : Type*} {Z : Finset α} {N : ℕ}
    (hZ : Z.card = N) {P Q : Type*} [LE P] [LE Q] :
    IsPosetRamsey₂ N P Q ↔
      ∀ χ : ↥Z.powerset → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true := by
  rw [isPosetRamsey₂_def, ← isPosetRamseyOn_powerset_iff hZ, isPosetRamseyOn_iff]
  refine forall_congr' fun χ ↦ Bool.exists_bool.trans
    (or_congr (HasMonoPosetCopy.congr_left (uliftOrderIso P))
      (HasMonoPosetCopy.congr_left (uliftOrderIso Q)))

end PowersetBooleanLattice

/-! ### 2. Structure of Posets Avoiding $\Lambda$ or $V$ -/

section ForbiddenFanStructure

/-- A partial order `T` is an up-tree if `T` has a unique minimal element and every principal lower
interval `Set.Iic x` is a chain. -/
def IsUpTree (T : Type*) [PartialOrder T] : Prop :=
  (∃! r : T, IsMin r) ∧ ∀ x : T, IsChain (· ≤ ·) (Set.Iic x)

/-- Definitional equality for `Order.IsUpTree`. -/
lemma isUpTree_def (T : Type*) [PartialOrder T] :
    IsUpTree T = ((∃! r : T, IsMin r) ∧ ∀ x : T, IsChain (· ≤ ·) (Set.Iic x)) := rfl

@[scoped grind =] lemma isUpTree_iff {T : Type*} [PartialOrder T] :
    IsUpTree T ↔ (∃! r : T, IsMin r) ∧ ∀ x : T, IsChain (· ≤ ·) (Set.Iic x) := Iff.rfl

/-- Order isomorphisms preserve and reflect up-trees. -/
theorem OrderIso.isUpTree_iff {T₁ T₂ : Type*} [PartialOrder T₁] [PartialOrder T₂]
    (e : T₁ ≃o T₂) : IsUpTree T₁ ↔ IsUpTree T₂ := by
  have hfor : (∀ x : T₁, IsChain (· ≤ ·) (Set.Iic x)) ↔
      (∀ y : T₂, IsChain (· ≤ ·) (Set.Iic y)) := by
    rw [← isForestPoset_iff_forall_isChain_Iic, ← isForestPoset_iff_forall_isChain_Iic]
    exact e.isForestPoset_iff
  refine and_congr ?_ hfor
  exact ⟨fun ⟨r, hr, huniq⟩ ↦ ⟨e r, e.isMin_apply.mpr hr, fun y hy ↦
      (e.apply_symm_apply y).symm.trans (congrArg e (huniq _ (e.symm.isMin_apply.mpr hy)))⟩,
    fun ⟨u, hu, huniq⟩ ↦ ⟨e.symm u, e.symm.isMin_apply.mpr hu, fun x hx ↦
      (e.symm_apply_apply x).symm.trans (congrArg e.symm (huniq _ (e.isMin_apply.mpr hx)))⟩⟩

/-- A partial order `T` is a down-tree if `T` has a unique maximal element and every principal upper
interval `Set.Ici x` is a chain. -/
def IsDownTree (T : Type*) [PartialOrder T] : Prop :=
  (∃! u : T, IsMax u) ∧ ∀ x : T, IsChain (· ≤ ·) (Set.Ici x)

/-- Definitional equality for `Order.IsDownTree`. -/
lemma isDownTree_def (T : Type*) [PartialOrder T] :
    IsDownTree T = ((∃! u : T, IsMax u) ∧ ∀ x : T, IsChain (· ≤ ·) (Set.Ici x)) := rfl

@[scoped grind =] lemma isDownTree_iff {T : Type*} [PartialOrder T] :
    IsDownTree T ↔ (∃! u : T, IsMax u) ∧ ∀ x : T, IsChain (· ≤ ·) (Set.Ici x) := Iff.rfl

/-- A partial order `T` is a down-tree iff its order dual `Tᵒᵈ` is an up-tree. -/
theorem isDownTree_iff_isUpTree_orderDual {T : Type*} [PartialOrder T] :
    IsDownTree T ↔ IsUpTree Tᵒᵈ := by
  rw [isDownTree_iff, isUpTree_iff, ← isDualForestPoset_iff_forall_isChain_Ici,
    ← isForestPoset_iff_forall_isChain_Iic, isForestPoset_orderDual_iff]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun ⟨u, hu, huniq⟩ ↦ ⟨OrderDual.toDual u, hu.toDual, fun v hv ↦
      congrArg OrderDual.toDual (huniq (OrderDual.ofDual v) hv.ofDual)⟩,
    fun ⟨v, hv, huniq⟩ ↦ ⟨OrderDual.ofDual v, hv.ofDual, fun u hu ↦
      congrArg OrderDual.ofDual (huniq (OrderDual.toDual u) hu.toDual)⟩⟩

/-- Order isomorphisms preserve and reflect down-trees. -/
theorem OrderIso.isDownTree_iff {T₁ T₂ : Type*} [PartialOrder T₁] [PartialOrder T₂]
    (e : T₁ ≃o T₂) : IsDownTree T₁ ↔ IsDownTree T₂ := by
  rw [isDownTree_iff_isUpTree_orderDual, isDownTree_iff_isUpTree_orderDual]
  exact OrderIso.isUpTree_iff e.dual

/-- Two subsets `S₁, S₂ : Set P` are independent subposets if every element of `S₁` is incomparable
with every element of `S₂`. -/
def IndepSubposets {P : Type*} [LE P] (S₁ S₂ : Set P) : Prop :=
  ∀ ⦃x⦄, x ∈ S₁ → ∀ ⦃y⦄, y ∈ S₂ → ¬ (x ≤ y ∨ y ≤ x)

/-- Definitional equality for `Papers.arxiv_2110_07648.IndepSubposets`. -/
lemma indepSubposets_def {P : Type*} [LE P] (S₁ S₂ : Set P) :
    IndepSubposets S₁ S₂ = (∀ ⦃x⦄, x ∈ S₁ → ∀ ⦃y⦄, y ∈ S₂ → ¬ (x ≤ y ∨ y ≤ x)) := rfl

@[scoped grind =] lemma indepSubposets_iff {P : Type*} [LE P] {S₁ S₂ : Set P} :
    IndepSubposets S₁ S₂ ↔ ∀ ⦃x⦄, x ∈ S₁ → ∀ ⦃y⦄, y ∈ S₂ → ¬ (x ≤ y ∨ y ≤ x) := Iff.rfl

/-- Symmetry of `Papers.arxiv_2110_07648.IndepSubposets`. -/
theorem IndepSubposets.symm {P : Type*} [LE P] {S₁ S₂ : Set P} (h : IndepSubposets S₁ S₂) :
    IndepSubposets S₂ S₁ :=
  fun _ hx _ hy hcmp ↦ h hy hx hcmp.symm

/-- Independent subposets of a preorder are disjoint. -/
theorem IndepSubposets.disjoint {P : Type*} [Preorder P] {S₁ S₂ : Set P}
    (h : IndepSubposets S₁ S₂) : Disjoint S₁ S₂ :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ h hx₁ hx₂ (Or.inl le_rfl)

/-- A partial order `P` is an independent collection of up-trees if `P` is covered by a set `𝒞` of
pairwise independent induced up-trees. -/
def IsIndepUpTreeCover (P : Type*) [PartialOrder P] : Prop :=
  ∃ 𝒞 : Set (Set P), (∀ T ∈ 𝒞, IsUpTree ↥T) ∧
    (∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ≠ T₂ → IndepSubposets T₁ T₂) ∧ ⋃₀ 𝒞 = Set.univ

/-- Definitional equality for `Papers.arxiv_2110_07648.IsIndepUpTreeCover`. -/
lemma isIndepUpTreeCover_def (P : Type*) [PartialOrder P] :
    IsIndepUpTreeCover P = ∃ 𝒞 : Set (Set P), (∀ T ∈ 𝒞, IsUpTree ↥T) ∧
      (∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ≠ T₂ → IndepSubposets T₁ T₂) ∧ ⋃₀ 𝒞 = Set.univ := rfl

@[scoped grind =] lemma isIndepUpTreeCover_iff {P : Type*} [PartialOrder P] :
    IsIndepUpTreeCover P ↔ ∃ 𝒞 : Set (Set P), (∀ T ∈ 𝒞, IsUpTree ↥T) ∧
      (∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ≠ T₂ → IndepSubposets T₁ T₂) ∧ ⋃₀ 𝒞 = Set.univ := Iff.rfl

private lemma IsIndepUpTreeCover.comap {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) : IsIndepUpTreeCover P₂ → IsIndepUpTreeCover P₁ := by
  rintro ⟨𝒞, htree, hindep, hcover⟩
  let subIso (T : Set P₂) : ↥(e ⁻¹' T) ≃o ↥T :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩, invFun := fun y ↦ ⟨e.symm y.1, by simp⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := e.map_rel_iff }
  refine ⟨(fun T : Set P₂ ↦ e ⁻¹' T) '' 𝒞, fun _ ⟨T, hT, h⟩ ↦
    h ▸ (OrderIso.isUpTree_iff (subIso T)).mpr (htree T hT), ?_, ?_⟩
  · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ hne x hx y hy hcmp
    exact hindep T₁ hT₁ T₂ hT₂ (fun h ↦ hne (congrArg _ h)) hx hy
      (hcmp.imp e.map_rel_iff.mpr e.map_rel_iff.mpr)
  · ext x; simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_preimage,
      Set.mem_univ, iff_true]; exact Set.mem_sUnion.mp (hcover ▸ Set.mem_univ (e x))

/-- Order isomorphisms preserve and reflect independent up-tree covers. -/
theorem OrderIso.isIndepUpTreeCover_iff {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) : IsIndepUpTreeCover P₁ ↔ IsIndepUpTreeCover P₂ :=
  ⟨IsIndepUpTreeCover.comap e.symm, IsIndepUpTreeCover.comap e⟩

/-- A partial order `P` is an independent collection of down-trees if `P` is covered by a set `𝒞`
of pairwise independent induced down-trees. -/
def IsIndepDownTreeCover (P : Type*) [PartialOrder P] : Prop :=
  ∃ 𝒞 : Set (Set P), (∀ T ∈ 𝒞, IsDownTree ↥T) ∧
    (∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ≠ T₂ → IndepSubposets T₁ T₂) ∧ ⋃₀ 𝒞 = Set.univ

/-- Definitional equality for `Papers.arxiv_2110_07648.IsIndepDownTreeCover`. -/
lemma isIndepDownTreeCover_def (P : Type*) [PartialOrder P] :
    IsIndepDownTreeCover P = ∃ 𝒞 : Set (Set P), (∀ T ∈ 𝒞, IsDownTree ↥T) ∧
      (∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ≠ T₂ → IndepSubposets T₁ T₂) ∧ ⋃₀ 𝒞 = Set.univ := rfl

@[scoped grind =] lemma isIndepDownTreeCover_iff {P : Type*} [PartialOrder P] :
    IsIndepDownTreeCover P ↔ ∃ 𝒞 : Set (Set P), (∀ T ∈ 𝒞, IsDownTree ↥T) ∧
      (∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ≠ T₂ → IndepSubposets T₁ T₂) ∧ ⋃₀ 𝒞 = Set.univ := Iff.rfl

/-- A partial order `P` is an independent collection of chains if `P` is covered by a set `𝒞` of
pairwise independent nonempty chains. -/
def IsIndepChainCover (P : Type*) [PartialOrder P] : Prop :=
  ∃ 𝒞 : Set (Set P), (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) C) ∧
    (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → IndepSubposets C₁ C₂) ∧ ⋃₀ 𝒞 = Set.univ

/-- Definitional equality for `Papers.arxiv_2110_07648.IsIndepChainCover`. -/
lemma isIndepChainCover_def (P : Type*) [PartialOrder P] :
    IsIndepChainCover P = ∃ 𝒞 : Set (Set P), (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) C) ∧
      (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → IndepSubposets C₁ C₂) ∧ ⋃₀ 𝒞 = Set.univ := rfl

@[scoped grind =] lemma isIndepChainCover_iff {P : Type*} [PartialOrder P] :
    IsIndepChainCover P ↔ ∃ 𝒞 : Set (Set P), (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) C) ∧
      (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → IndepSubposets C₁ C₂) ∧ ⋃₀ 𝒞 = Set.univ := Iff.rfl

private lemma isPosetPatternFree_orderDual_left_iff {Q P : Type*} [LE Q] [LE P] :
    IsPosetPatternFree Qᵒᵈ P ↔ IsPosetPatternFree Q Pᵒᵈ := by
  simp only [isPosetPatternFree_iff_isEmpty_orderEmbedding]
  exact ⟨fun ⟨h⟩ ↦ ⟨fun f ↦ h ⟨⟨fun q ↦ f (OrderDual.ofDual q),
      fun _ _ hq ↦ OrderDual.ofDual.injective (f.injective hq)⟩, f.map_rel_iff⟩⟩,
    fun ⟨h⟩ ↦ ⟨fun f ↦ h ⟨⟨fun q ↦ OrderDual.toDual (f (OrderDual.toDual q)),
      fun _ _ hq ↦ OrderDual.toDual.injective (f.injective (OrderDual.toDual.injective hq))⟩,
      f.map_rel_iff⟩⟩⟩

/-- A partial order `P` avoids $\Lambda = \mathrm{FanPoset}\,2$ iff `P` is a forest poset. -/
theorem isPosetPatternFree_fanPoset_two_iff_isForestPoset {P : Type*} [PartialOrder P] :
    IsPosetPatternFree (FanPoset 2) P ↔ IsForestPoset P := by
  rw [isPosetPatternFree_iff, FanPoset.hasPosetPattern_iff]
  constructor
  · intro hfree x x' y hxy hx'y
    by_contra hncmp
    push Not at hncmp
    rcases hncmp with ⟨hnle₁, hnle₂⟩
    have hne : x ≠ x' := fun h ↦ hnle₁ h.le
    have hlt₁ : x < y := lt_of_le_of_ne hxy fun h ↦ hnle₂ (h ▸ hx'y)
    have hlt₂ : x' < y := lt_of_le_of_ne hx'y fun h ↦ hnle₁ (h ▸ hxy)
    classical
    refine hfree ⟨y, {x, x'}, Finset.card_pair hne, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hnle₁
      · exact hnle₂
      · exact (hab rfl).elim
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
  · rintro hfor ⟨t, A, hcard, hanti, hlt⟩
    obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    rcases hfor (hlt x hx).le (hlt x' hx').le with hle | hle
    · exact hanti hx hx' hne hle
    · exact hanti hx' hx hne.symm hle

/-- A partial order `P` avoids $V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$ iff `P` is a dual forest
poset. -/
theorem isPosetPatternFree_dual_fanPoset_two_iff_isDualForestPoset {P : Type*} [PartialOrder P] :
    IsPosetPatternFree (FanPoset 2)ᵒᵈ P ↔ IsDualForestPoset P :=
  isPosetPatternFree_orderDual_left_iff.trans
    (isPosetPatternFree_fanPoset_two_iff_isForestPoset.trans isForestPoset_orderDual_iff)

/-- Any indexed union of pairwise independent up-trees inside a partial order `P` avoids
$\Lambda = \mathrm{FanPoset}\,2$ (requiring no finiteness assumption on `P` or `ι`). -/
theorem isPosetPatternFree_fanPoset_two_of_iUnion_indep_upTrees {P ι : Type*} [PartialOrder P]
    {ℱ : ι → Set P} (htree : ∀ i, IsUpTree ↥(ℱ i))
    (hindep : Pairwise fun i j ↦ IndepSubposets (ℱ i) (ℱ j)) :
    IsPosetPatternFree (FanPoset 2) ↥(⋃ i, ℱ i) := by
  rw [isPosetPatternFree_fanPoset_two_iff_isForestPoset]
  rintro ⟨x, hx⟩ ⟨x', hx'⟩ ⟨y, hy⟩ hxy hx'y
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i', hx'i'⟩ := Set.mem_iUnion.mp hx'
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
  have hij : i = j := by_contra fun hne ↦ hindep hne hxi hyj (Or.inl hxy)
  have hi'j : i' = j := by_contra fun hne ↦ hindep hne hx'i' hyj (Or.inl hx'y)
  rw [hij] at hxi; rw [hi'j] at hx'i'
  exact (isForestPoset_iff_forall_isChain_Iic.mpr (htree j).2)
    (x := ⟨x, hxi⟩) (x' := ⟨x', hx'i'⟩) (y := ⟨y, hyj⟩) hxy hx'y

/-- Any set union `⋃₀ 𝒞` of pairwise independent up-trees inside a partial order `P` avoids
$\Lambda = \mathrm{FanPoset}\,2$. -/
theorem isPosetPatternFree_fanPoset_two_of_sUnion_indep_upTrees {P : Type*} [PartialOrder P]
    {𝒞 : Set (Set P)} (htree : ∀ T ∈ 𝒞, IsUpTree ↥T)
    (hindep : ∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ≠ T₂ → IndepSubposets T₁ T₂) :
    IsPosetPatternFree (FanPoset 2) ↥(⋃₀ 𝒞) := by
  have hiU : IsPosetPatternFree (FanPoset 2) ↥(⋃ T : ↥𝒞, T.1) :=
    isPosetPatternFree_fanPoset_two_of_iUnion_indep_upTrees (fun T ↦ htree T.1 T.2)
      (fun T₁ T₂ hne ↦ hindep T₁.1 T₁.2 T₂.1 T₂.2 (fun h ↦ hne (Subtype.ext h)))
  exact (Set.orderIsoOfEq _ _ Set.sUnion_eq_iUnion.symm).isPosetPatternFree_iff.mp hiU

/-- A finite partial order `P` avoids $\Lambda = \mathrm{FanPoset}\,2$ if and only if `P` is an
independent collection of up-trees. -/
theorem isPosetPatternFree_fanPoset_two_iff_isIndepUpTreeCover {P : Type*} [PartialOrder P]
    [Finite P] : IsPosetPatternFree (FanPoset 2) P ↔ IsIndepUpTreeCover P := by
  constructor
  · intro hfree
    have hfor : IsForestPoset P := isPosetPatternFree_fanPoset_two_iff_isForestPoset.mp hfree
    refine ⟨Set.range (fun r : {r : P // IsMin r} ↦ Set.Ici (r : P)), ?_, ?_, ?_⟩
    · rintro _ ⟨r, rfl⟩
      exact ⟨⟨⟨r.1, le_rfl⟩, fun z _ ↦ z.2, fun z hz ↦ Subtype.ext (le_antisymm (hz z.2) z.2)⟩,
        fun _ _ ha _ hb _ ↦ hfor ha hb⟩
    · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne x hx y hy hcmp
      have hr₁ : hfor.minRoot x = r₁ := Subtype.ext (hfor.minRoot_eq_of_isMin_of_le r₁.2 hx)
      have hr₂ : hfor.minRoot y = r₂ := Subtype.ext (hfor.minRoot_eq_of_isMin_of_le r₂.2 hy)
      rcases hcmp with hxy | hyx
      · exact hne (congrArg (fun r : {r : P // IsMin r} ↦ Set.Ici (r : P))
          (hr₁.symm.trans ((hfor.minRoot_eq_of_le hxy).trans hr₂)))
      · exact hne (congrArg (fun r : {r : P // IsMin r} ↦ Set.Ici (r : P))
          (hr₁.symm.trans ((hfor.minRoot_eq_of_le hyx).symm.trans hr₂)))
    · ext x
      simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_Ici, Set.mem_univ,
        iff_true]
      exact ⟨hfor.minRoot x, hfor.minRoot_le x⟩
  · rintro ⟨𝒞, htree, hindep, hcover⟩
    have hsU := isPosetPatternFree_fanPoset_two_of_sUnion_indep_upTrees htree hindep
    exact ((Set.orderIsoOfEq _ _ hcover).trans OrderIso.Set.univ).isPosetPatternFree_iff.mp hsU

private lemma isIndepDownTreeCover_iff_isIndepUpTreeCover_orderDual {P : Type*} [PartialOrder P] :
    IsIndepDownTreeCover P ↔ IsIndepUpTreeCover Pᵒᵈ := by
  let dualSubIso (T : Set P) : (↥T)ᵒᵈ ≃o ↥(OrderDual.ofDual ⁻¹' T) :=
    { toFun := fun x ↦ ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
      invFun := fun y ↦ OrderDual.toDual ⟨OrderDual.ofDual y.1, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let dualSubIso' (S : Set Pᵒᵈ) : (↥S)ᵒᵈ ≃o ↥(OrderDual.toDual ⁻¹' S) :=
    { toFun := fun x ↦ ⟨OrderDual.ofDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
      invFun := fun y ↦ OrderDual.toDual ⟨OrderDual.toDual y.1, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  constructor
  · rintro ⟨𝒞, htree, hindep, hcover⟩
    refine ⟨(fun T : Set P ↦ OrderDual.ofDual ⁻¹' T) '' 𝒞, fun _ ⟨T, hT, h⟩ ↦
      h ▸ (OrderIso.isUpTree_iff (dualSubIso T)).mp
        (isDownTree_iff_isUpTree_orderDual.mp (htree T hT)), ?_, ?_⟩
    · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ hne x hx y hy hcmp
      exact hindep T₁ hT₁ T₂ hT₂ (fun h ↦ hne (congrArg _ h)) hx hy hcmp.symm
    · ext x; simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_preimage,
        Set.mem_univ, iff_true]
      exact Set.mem_sUnion.mp (hcover ▸ Set.mem_univ (OrderDual.ofDual x))
  · rintro ⟨𝒞, htree, hindep, hcover⟩
    refine ⟨(fun S : Set Pᵒᵈ ↦ OrderDual.toDual ⁻¹' S) '' 𝒞, fun _ ⟨S, hS, h⟩ ↦
      h ▸ isDownTree_iff_isUpTree_orderDual.mpr
        ((OrderIso.isUpTree_iff (dualSubIso' S).dual).mp (htree S hS)), ?_, ?_⟩
    · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne x hx y hy hcmp
      exact hindep S₁ hS₁ S₂ hS₂ (fun h ↦ hne (congrArg _ h)) hx hy hcmp.symm
    · ext x; simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_preimage,
        Set.mem_univ, iff_true]
      exact Set.mem_sUnion.mp (hcover ▸ Set.mem_univ (OrderDual.toDual x))

/-- Order isomorphisms preserve and reflect independent down-tree covers. -/
theorem OrderIso.isIndepDownTreeCover_iff {P₁ P₂ : Type*} [PartialOrder P₁]
    [PartialOrder P₂] (e : P₁ ≃o P₂) : IsIndepDownTreeCover P₁ ↔ IsIndepDownTreeCover P₂ := by
  rw [isIndepDownTreeCover_iff_isIndepUpTreeCover_orderDual,
    isIndepDownTreeCover_iff_isIndepUpTreeCover_orderDual]
  exact OrderIso.isIndepUpTreeCover_iff e.dual

/-- A finite partial order `P` avoids $V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$ if and only if `P`
is an independent collection of down-trees. -/
theorem isPosetPatternFree_dual_fanPoset_two_iff_isIndepDownTreeCover {P : Type*}
    [PartialOrder P] [Finite P] :
    IsPosetPatternFree (FanPoset 2)ᵒᵈ P ↔ IsIndepDownTreeCover P :=
  isPosetPatternFree_orderDual_left_iff.trans
    (isPosetPatternFree_fanPoset_two_iff_isIndepUpTreeCover.trans
      isIndepDownTreeCover_iff_isIndepUpTreeCover_orderDual.symm)

/-- Any partial order `P` avoiding both $\Lambda = \mathrm{FanPoset}\,2$ and
$V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$ is an independent collection of chains. -/
theorem isIndepChainCover_of_isPosetPatternFree_fanPoset_two_and_dual {P : Type*}
    [PartialOrder P] (hΛ : IsPosetPatternFree (FanPoset 2) P)
    (hV : IsPosetPatternFree (FanPoset 2)ᵒᵈ P) :
    IsIndepChainCover P := by
  have hfor := isForestPoset_iff.mp (isPosetPatternFree_fanPoset_two_iff_isForestPoset.mp hΛ)
  have hdfor :=
    isDualForestPoset_iff.mp (isPosetPatternFree_dual_fanPoset_two_iff_isDualForestPoset.mp hV)
  have htr : ∀ {a b c : P}, (a ≤ b ∨ b ≤ a) → (b ≤ c ∨ c ≤ b) → (a ≤ c ∨ c ≤ a)
    | _, _, _, Or.inl hab, Or.inl hbc => Or.inl (hab.trans hbc)
    | _, _, _, Or.inl hab, Or.inr hcb => hfor hab hcb
    | _, _, _, Or.inr hba, Or.inl hbc => hdfor hba hbc
    | _, _, _, Or.inr hba, Or.inr hcb => Or.inr (hcb.trans hba)
  refine ⟨Set.range (fun x : P ↦ {y : P | x ≤ y ∨ y ≤ x}), ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨⟨x, Or.inl le_rfl⟩, fun _ hy _ hz _ ↦ htr hy.symm hz⟩
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne u hu v hv hcmp
    exact hne (Set.ext fun w ↦ ⟨fun hw ↦ htr (htr hv (htr hcmp.symm hu.symm)) hw,
      fun hw ↦ htr (htr hu (htr hcmp hv.symm)) hw⟩)
  · ext x; simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]; exact ⟨x, Or.inl le_rfl⟩

/-- Any partial order `P` avoids both $\Lambda$ and $V$ if and only if `P` is an independent
collection of chains. -/
theorem isPosetPatternFree_fanPoset_two_and_dual_iff_isIndepChainCover {P : Type*}
    [PartialOrder P] :
    IsPosetPatternFree (FanPoset 2) P ∧ IsPosetPatternFree (FanPoset 2)ᵒᵈ P ↔
      IsIndepChainCover P := by
  refine ⟨fun ⟨hΛ, hV⟩ ↦ isIndepChainCover_of_isPosetPatternFree_fanPoset_two_and_dual hΛ hV, ?_⟩
  rintro ⟨𝒞, hchain, hindep, hcover⟩
  rw [isPosetPatternFree_fanPoset_two_iff_isForestPoset,
    isPosetPatternFree_dual_fanPoset_two_iff_isDualForestPoset, isForestPoset_iff,
    isDualForestPoset_iff]
  have same {u v : P} {C₁ C₂ : Set P} (h₁ : C₁ ∈ 𝒞) (h₂ : C₂ ∈ 𝒞) (hu : u ∈ C₁) (hv : v ∈ C₂)
      (huv : u ≤ v) : C₁ = C₂ := by_contra fun hne ↦ hindep C₁ h₁ C₂ h₂ hne hu hv (Or.inl huv)
  refine ⟨fun x x' y hxy hx'y ↦ ?_, fun x y y' hxy hxy' ↦ ?_⟩
  · obtain ⟨C₁, hC₁, hx⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ x)
    obtain ⟨C₂, hC₂, hx'⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ x')
    obtain ⟨C₃, hC₃, hy⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ y)
    exact (hchain C₃ hC₃).2.total (same hC₁ hC₃ hx hy hxy ▸ hx) (same hC₂ hC₃ hx' hy hx'y ▸ hx')
  · obtain ⟨C₁, hC₁, hx⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ x)
    obtain ⟨C₂, hC₂, hy⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ y)
    obtain ⟨C₃, hC₃, hy'⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ y')
    exact (hchain C₁ hC₁).2.total (same hC₁ hC₂ hx hy hxy ▸ hy) (same hC₁ hC₃ hx hy' hxy' ▸ hy')

/-- Order isomorphisms preserve and reflect independent chain covers. -/
theorem OrderIso.isIndepChainCover_iff {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ≃o P₂) : IsIndepChainCover P₁ ↔ IsIndepChainCover P₂ := by
  rw [← isPosetPatternFree_fanPoset_two_and_dual_iff_isIndepChainCover,
    ← isPosetPatternFree_fanPoset_two_and_dual_iff_isIndepChainCover]
  exact and_congr e.isPosetPatternFree_iff e.isPosetPatternFree_iff

private noncomputable def chainOrderIsoFin {C : Type*} [PartialOrder C] [Finite C]
    (htot : ∀ a b : C, a ≤ b ∨ b ≤ a) : C ≃o Fin (Nat.card C) := by
  let instLin : LinearOrder C := { le_total := htot, toDecidableLE := Classical.decRel _ }
  let instFin : Fintype C := Fintype.ofFinite C
  exact (@Fintype.orderIsoFinOfCardEq C instLin instFin (Nat.card C)
    Nat.card_eq_fintype_card.symm).symm

private def sigmaOrderIsoOfEquiv {α₁ α₂ : Type*} {β₁ : α₁ → Type*} {β₂ : α₂ → Type*}
    [∀ a, LE (β₁ a)] [∀ a, LE (β₂ a)] (eα : α₁ ≃ α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) :
    (Σ a, β₁ a) ≃o (Σ a, β₂ a) where
  toEquiv := Equiv.sigmaCongr eα fun a ↦ (eβ a).toEquiv
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Equiv.sigmaCongr, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      Equiv.sigmaCongrLeft_apply, OrderIso.coe_toEquiv]
    by_cases ha : a₁ = a₂
    · subst ha; simp
    · exact iff_of_false (fun h ↦ ha (eα.injective (Sigma.le_def.mp h).1))
        (fun h ↦ ha (Sigma.le_def.mp h).1)

/-- Every finite partial order `P` avoiding both $\Lambda = \mathrm{FanPoset}\,2$ and
$V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$ is order-isomorphic to a finite disjoint sum of finite
chains $\Sigma_{i : \mathrm{Fin}\,k} \mathrm{Fin}\,(\ell_i)$ with $k = |\min(P)|$ and
$\ell_i \le |P|$. -/
theorem exists_orderIso_sigma_fin_of_isPosetPatternFree {P : Type*} [PartialOrder P] [Finite P]
    (hΛ : IsPosetPatternFree (FanPoset 2) P) (hV : IsPosetPatternFree (FanPoset 2)ᵒᵈ P) :
    ∃ (k : ℕ) (ℓ : Fin k → ℕ),
      k = Nat.card {r : P // IsMin r} ∧
        (∀ i, ℓ i ≤ Nat.card P) ∧
        Nonempty (P ≃o Σ i : Fin k, Fin (ℓ i)) := by
  have hfor : IsForestPoset P := isPosetPatternFree_fanPoset_two_iff_isForestPoset.mp hΛ
  have hdfor : IsDualForestPoset P :=
    isPosetPatternFree_dual_fanPoset_two_iff_isDualForestPoset.mp hV
  let k : ℕ := Nat.card {r : P // IsMin r}
  let eMin : {r : P // IsMin r} ≃ Fin k := Finite.equivFin {r : P // IsMin r}
  let ℓ : Fin k → ℕ := fun i ↦ Nat.card {x : P // (eMin.symm i : P) ≤ x}
  refine ⟨k, ℓ, rfl, fun i ↦ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective, ?_⟩
  refine ⟨hfor.orderIsoSigmaIsMin.trans (sigmaOrderIsoOfEquiv eMin fun r ↦ ?_)⟩
  have htot : ∀ a b : {x : P // (r : P) ≤ x}, a ≤ b ∨ b ≤ a := fun a b ↦ by
    by_cases hab : a = b
    · exact Or.inl hab.le
    · exact (hdfor.isChain_Ici r.1) a.2 b.2 (fun h ↦ hab (Subtype.ext h))
  have hcard : Nat.card {x : P // (r : P) ≤ x} = ℓ (eMin r) := by
    dsimp only [ℓ]; rw [eMin.symm_apply_apply]
  exact (chainOrderIsoFin htot).trans (Fin.castOrderIso hcard)

end ForbiddenFanStructure

/-! ### 3. $X$-Good Embeddings of Boolean Lattices -/

section GoodCubeEmbeddings

/-- An order embedding `φ : ↥X.powerset ↪o ↥Z.powerset` is `X`-good if `(φ U).1 ∩ X = U.1` for
every `U : ↥X.powerset`. -/
def IsGoodCubeEmbedding {α : Type*} [DecidableEq α] (X Z : Finset α)
    (φ : ↥X.powerset ↪o ↥Z.powerset) : Prop :=
  ∀ U : ↥X.powerset, (φ U).1 ∩ X = U.1

/-- Definitional equality for `Order.IsGoodCubeEmbedding`. -/
lemma isGoodCubeEmbedding_def {α : Type*} [DecidableEq α] (X Z : Finset α)
    (φ : ↥X.powerset ↪o ↥Z.powerset) :
    IsGoodCubeEmbedding X Z φ = (∀ U : ↥X.powerset, (φ U).1 ∩ X = U.1) := rfl

@[scoped simp, scoped grind =] lemma isGoodCubeEmbedding_iff {α : Type*} [DecidableEq α]
    {X Z : Finset α} {φ : ↥X.powerset ↪o ↥Z.powerset} :
    IsGoodCubeEmbedding X Z φ ↔ ∀ U : ↥X.powerset, (φ U).1 ∩ X = U.1 := Iff.rfl

/-- A subset `Q' : Set ↥Z.powerset` is an `X`-good copy of `↥X.powerset` in `↥Z.powerset` if `Q'`
is the range of an `X`-good order embedding. -/
def IsGoodCubeCopy {α : Type*} [DecidableEq α] (X Z : Finset α) (Q' : Set ↥Z.powerset) : Prop :=
  ∃ φ : ↥X.powerset ↪o ↥Z.powerset, IsGoodCubeEmbedding X Z φ ∧ Set.range φ = Q'

/-- Definitional equality for `Papers.arxiv_2110_07648.IsGoodCubeCopy`. -/
lemma isGoodCubeCopy_def {α : Type*} [DecidableEq α] (X Z : Finset α) (Q' : Set ↥Z.powerset) :
    IsGoodCubeCopy X Z Q' =
      (∃ φ : ↥X.powerset ↪o ↥Z.powerset, IsGoodCubeEmbedding X Z φ ∧ Set.range φ = Q') := rfl

@[scoped grind =] lemma isGoodCubeCopy_iff {α : Type*} [DecidableEq α] {X Z : Finset α}
    {Q' : Set ↥Z.powerset} : IsGoodCubeCopy X Z Q' ↔
      ∃ φ : ↥X.powerset ↪o ↥Z.powerset, IsGoodCubeEmbedding X Z φ ∧ Set.range φ = Q' := Iff.rfl

/-- A coloring `χ : ↥Z.powerset → κ` contains a monochromatic `X`-good copy of `↥X.powerset` in
color `c` if there exists an `X`-good embedding `φ` whose image is constantly colored `c`. -/
def HasMonoGoodCubeCopy {α κ : Type*} [DecidableEq α] (X Z : Finset α)
    (χ : ↥Z.powerset → κ) (c : κ) : Prop :=
  ∃ φ : ↥X.powerset ↪o ↥Z.powerset, IsGoodCubeEmbedding X Z φ ∧ ∀ U, χ (φ U) = c

/-- Definitional equality for `Papers.arxiv_2110_07648.HasMonoGoodCubeCopy`. -/
lemma hasMonoGoodCubeCopy_def {α κ : Type*} [DecidableEq α] (X Z : Finset α)
    (χ : ↥Z.powerset → κ) (c : κ) : HasMonoGoodCubeCopy X Z χ c =
      (∃ φ : ↥X.powerset ↪o ↥Z.powerset, IsGoodCubeEmbedding X Z φ ∧ ∀ U, χ (φ U) = c) := rfl

@[scoped grind =] lemma hasMonoGoodCubeCopy_iff {α κ : Type*} [DecidableEq α] {X Z : Finset α}
    {χ : ↥Z.powerset → κ} {c : κ} : HasMonoGoodCubeCopy X Z χ c ↔
      ∃ φ : ↥X.powerset ↪o ↥Z.powerset, IsGoodCubeEmbedding X Z φ ∧ ∀ U, χ (φ U) = c := Iff.rfl

/-- A monochromatic `X`-good copy of `↥X.powerset` (with `X.card = n`) yields a monochromatic
induced copy of `Finset (Fin n)`. -/
theorem HasMonoGoodCubeCopy.hasMonoPosetCopy {α κ : Type*} [DecidableEq α]
    {X Z : Finset α} {n : ℕ} (hX : X.card = n) {χ : ↥Z.powerset → κ} {c : κ}
    (h : HasMonoGoodCubeCopy X Z χ c) :
    HasMonoPosetCopy (Finset (Fin n)) χ c := by
  obtain ⟨φ, -, hmono⟩ := h
  exact ⟨(powersetOrderIsoFin hX).symm.toOrderEmbedding.trans φ, fun _ ↦ hmono _⟩

/-- Every order embedding `φ : Finset (Fin n) ↪o ↥Z.powerset` admits an `n`-element subset
`X ⊆ Z` and an `X`-good embedding `φ' : ↥X.powerset ↪o ↥Z.powerset` with the exact same range as
`φ`. -/
theorem exists_subset_goodCubeEmbedding_range_eq {α : Type*} [DecidableEq α] {n : ℕ}
    {Z : Finset α} (φ : Finset (Fin n) ↪o ↥Z.powerset) :
    ∃ X ⊆ Z, X.card = n ∧ ∃ φ' : ↥X.powerset ↪o ↥Z.powerset,
      IsGoodCubeEmbedding X Z φ' ∧ Set.range φ' = Set.range φ := by
  have hne : ∀ a : Fin n, ((φ {a}).1 \ (φ (Finset.univ.erase a)).1).Nonempty := fun a ↦ by
    rw [Finset.sdiff_nonempty]; intro hsub
    have ha := Finset.mem_erase.mp (φ.map_rel_iff.mp hsub (Finset.mem_singleton_self a))
    exact ha.1 rfl
  let b : Fin n → α := fun a ↦ (hne a).choose
  have hb_mem : ∀ a : Fin n, b a ∈ (φ {a}).1 ∧ b a ∉ (φ (Finset.univ.erase a)).1 :=
    fun a ↦ Finset.mem_sdiff.mp (hne a).choose_spec
  have hb_Z : ∀ a : Fin n, b a ∈ Z := fun a ↦ Finset.mem_powerset.mp (φ {a}).2 (hb_mem a).1
  have hb_iff : ∀ (A : Finset (Fin n)) (a : Fin n), b a ∈ (φ A).1 ↔ a ∈ A := fun A a ↦
    ⟨fun hba ↦ by_contra fun haA ↦ (hb_mem a).2
      (φ.monotone (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ haA (by rwa [← h]), Finset.mem_univ x⟩)
        hba),
     fun haA ↦ φ.monotone (Finset.singleton_subset_iff.mpr haA) (hb_mem a).1⟩
  have hb_inj : Function.Injective b := fun a₁ a₂ heq ↦
    (Finset.mem_singleton.mp ((hb_iff {a₁} a₂).mp (heq ▸ (hb_mem a₁).1))).symm
  let X : Finset α := Finset.univ.map ⟨b, hb_inj⟩
  have hXZ : X ⊆ Z := fun _ hx ↦ by obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx; exact hb_Z a
  have hXcard : X.card = n := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let ePow : ↥X.powerset ≃o Finset (Fin n) :=
    { toFun := fun U ↦ Finset.univ.filter fun a : Fin n ↦ b a ∈ U.1
      invFun := fun A ↦ ⟨A.map ⟨b, hb_inj⟩, Finset.mem_powerset.mpr
        (Finset.map_subset_map.mpr (Finset.subset_univ A))⟩
      left_inv := fun U ↦ by
        apply Subtype.ext; ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨_, hba, hax⟩ ↦ hax ▸ hba, fun hxU ↦ ?_⟩
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp U.2 hxU)
        exact ⟨a, hxU, rfl⟩
      right_inv := fun A ↦ by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, hb_inj.eq_iff, exists_eq_right]
      map_rel_iff' := fun {U₁ U₂} ↦ by
        change (Finset.univ.filter fun a : Fin n ↦ b a ∈ U₁.1) ⊆
            (Finset.univ.filter fun a : Fin n ↦ b a ∈ U₂.1) ↔ U₁.1 ⊆ U₂.1
        refine ⟨fun h x hx₁ ↦ ?_, fun h a ha ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, h (Finset.mem_filter.mp ha).2⟩⟩
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp U₁.2 hx₁)
        exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hx₁⟩))).2 }
  let φ' : ↥X.powerset ↪o ↥Z.powerset := ePow.toOrderEmbedding.trans φ
  refine ⟨X, hXZ, hXcard, φ', fun U ↦ ?_, ?_⟩
  · ext x; simp only [Finset.mem_inter]
    refine ⟨fun ⟨hxφ, hxX⟩ ↦ ?_, fun hxU ↦ ⟨?_, Finset.mem_powerset.mp U.2 hxU⟩⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hxX
      exact (Finset.mem_filter.mp ((hb_iff (ePow U) a).mp hxφ)).2
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp U.2 hxU)
      exact (hb_iff (ePow U) a).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hxU⟩)
  · ext W
    exact ⟨fun ⟨U, hU⟩ ↦ ⟨ePow U, hU⟩, fun ⟨A, hA⟩ ↦ ⟨ePow.symm A, by
      change φ (ePow (ePow.symm A)) = W; rwa [ePow.apply_symm_apply]⟩⟩

/-- If `n < Z.card` and `Finset (Fin n)` embeds into `↥Z.powerset`, then there exists a proper
subset `X ⊂ Z` of size `n` admitting an `X`-good embedding `↥X.powerset ↪o ↥Z.powerset`. -/
theorem exists_ssubset_goodCubeEmbedding {α : Type*} [DecidableEq α] {n : ℕ} {Z : Finset α}
    (hZ : n < Z.card) (φ : Finset (Fin n) ↪o ↥Z.powerset) :
    ∃ X ⊂ Z, X.card = n ∧ ∃ φ' : ↥X.powerset ↪o ↥Z.powerset, IsGoodCubeEmbedding X Z φ' := by
  obtain ⟨X, hXZ, hXcard, φ', hgood, -⟩ := exists_subset_goodCubeEmbedding_range_eq φ
  exact ⟨X, Finset.ssubset_iff_subset_ne.mpr ⟨hXZ, fun hEq ↦ by subst hEq; omega⟩,
    hXcard, φ', hgood⟩

/-- A coloring `χ : ↥Z.powerset → κ` contains a monochromatic copy of `Finset (Fin n)` in color `c`
if and only if some `n`-element subset `X ⊆ Z` admits a monochromatic `X`-good copy in color `c`. -/
theorem hasMonoPosetCopy_finset_fin_powerset_iff {α κ : Type*} [DecidableEq α]
    {Z : Finset α} {n : ℕ} {χ : ↥Z.powerset → κ} {c : κ} :
    HasMonoPosetCopy (Finset (Fin n)) χ c ↔
      ∃ X ⊆ Z, X.card = n ∧ HasMonoGoodCubeCopy X Z χ c := by
  constructor
  · rintro ⟨φ, hcol⟩
    obtain ⟨X, hXZ, hXcard, φ', hgood, hrange⟩ := exists_subset_goodCubeEmbedding_range_eq φ
    refine ⟨X, hXZ, hXcard, φ', hgood, fun U ↦ ?_⟩
    obtain ⟨A, hA⟩ : φ' U ∈ Set.range φ := hrange ▸ Set.mem_range_self U
    exact hA ▸ hcol A
  · rintro ⟨X, -, hXcard, hgood⟩; exact hgood.hasMonoPosetCopy hXcard

end GoodCubeEmbeddings

/-! ### 4. Red Copy of $Q_n$ vs. Blue Chain and the $R(Q_2, Q_n)$ Upper Bound -/

section PrefixChainAndShift

/-- Given a bijection `π : Fin k ≃ ↥Y` ordering a finite set `Y : Finset α` and an index
`i : Fin (k + 1)`, `prefixFinset π i` is the subset of the first `i` elements of `Y` along `π`. -/
def prefixFinset {α : Type*} {Y : Finset α} {k : ℕ} (π : Fin k ≃ ↥Y) (i : Fin (k + 1)) :
    Finset α :=
  (Finset.univ.filter fun j : Fin k ↦ j.val < i.val).map
    (π.toEmbedding.trans (Function.Embedding.subtype _))

/-- Definitional equality for `Order.prefixFinset`. -/
lemma prefixFinset_def {α : Type*} {Y : Finset α} {k : ℕ} (π : Fin k ≃ ↥Y) (i : Fin (k + 1)) :
    prefixFinset π i = (Finset.univ.filter fun j : Fin k ↦ j.val < i.val).map
      (π.toEmbedding.trans (Function.Embedding.subtype _)) := rfl

@[scoped simp] lemma prefixFinset_zero {α : Type*} {Y : Finset α} {k : ℕ} (π : Fin k ≃ ↥Y) :
    prefixFinset π 0 = ∅ := by simp [prefixFinset]

@[scoped simp] lemma prefixFinset_last {α : Type*} {Y : Finset α} {k : ℕ} (π : Fin k ≃ ↥Y) :
    prefixFinset π (Fin.last k) = Y := by
  ext y
  simp only [prefixFinset, Fin.val_last, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    Fin.is_lt, and_self, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.coe_subtype]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (π j).2,
    fun hy ↦ ⟨π.symm ⟨y, hy⟩, congrArg Subtype.val (π.apply_symm_apply ⟨y, hy⟩)⟩⟩

@[scoped simp] lemma prefixFinset_subset {α : Type*} {Y : Finset α} {k : ℕ} (π : Fin k ≃ ↥Y)
    (i : Fin (k + 1)) : prefixFinset π i ⊆ Y := fun y hy ↦ by
  simp only [prefixFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype] at hy
  obtain ⟨j, -, rfl⟩ := hy; exact (π j).2

@[scoped simp] lemma card_prefixFinset {α : Type*} {Y : Finset α} {k : ℕ} (π : Fin k ≃ ↥Y)
    (i : Fin (k + 1)) : (prefixFinset π i).card = i.val := by
  rw [prefixFinset, Finset.card_map]
  let emb : Fin i.val ↪ Fin k :=
    ⟨fun m ↦ ⟨m.val, lt_of_lt_of_le m.isLt (Nat.le_of_lt_succ i.isLt)⟩,
     fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have heq : (Finset.univ.filter fun j : Fin k ↦ j.val < i.val) = Finset.univ.map emb := by
    ext j
    simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

@[scoped simp] lemma prefixFinset_subset_iff {α : Type*} {Y : Finset α} {k : ℕ} (π : Fin k ≃ ↥Y)
    {i₁ i₂ : Fin (k + 1)} : prefixFinset π i₁ ⊆ prefixFinset π i₂ ↔ i₁ ≤ i₂ := by
  refine ⟨fun h ↦ Fin.le_def.mpr (by simpa only [card_prefixFinset] using Finset.card_le_card h),
    fun h y hy ↦ ?_⟩
  simp only [prefixFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨j, hj, rfl⟩ := hy
  exact ⟨j, lt_of_lt_of_le hj h, rfl⟩

private def pairPowersetVertex {α : Type*} [DecidableEq α] {X Y : Finset α} {k : ℕ}
    (π : Fin k ≃ ↥Y) (U : ↥X.powerset) (i : Fin (k + 1)) : ↥(X ∪ Y).powerset :=
  ⟨U.1 ∪ prefixFinset π i, Finset.mem_powerset.mpr (Finset.union_subset
    ((Finset.mem_powerset.mp U.2).trans Finset.subset_union_left)
    ((prefixFinset_subset π i).trans Finset.subset_union_right))⟩

private lemma pairPowersetVertex_inter_left {α : Type*} [DecidableEq α] {X Y : Finset α} {k : ℕ}
    (hdisj : Disjoint X Y) (π : Fin k ≃ ↥Y) (U : ↥X.powerset) (i : Fin (k + 1)) :
    (pairPowersetVertex π U i).1 ∩ X = U.1 := by
  ext x; simp only [pairPowersetVertex, Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨h, hxX⟩ ↦ h.elim id fun hxP ↦
    (Finset.disjoint_left.mp hdisj hxX (prefixFinset_subset π i hxP)).elim,
    fun hxU ↦ ⟨Or.inl hxU, Finset.mem_powerset.mp U.2 hxU⟩⟩

private lemma pairPowersetVertex_inter_right {α : Type*} [DecidableEq α] {X Y : Finset α} {k : ℕ}
    (hdisj : Disjoint X Y) (π : Fin k ≃ ↥Y) (U : ↥X.powerset) (i : Fin (k + 1)) :
    (pairPowersetVertex π U i).1 ∩ Y = prefixFinset π i := by
  ext y; simp only [pairPowersetVertex, Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨h, hyY⟩ ↦ h.elim (fun hyU ↦
    (Finset.disjoint_left.mp hdisj (Finset.mem_powerset.mp U.2 hyU) hyY).elim) id,
    fun hyP ↦ ⟨Or.inr hyP, prefixFinset_subset π i hyP⟩⟩

private lemma pairPowersetVertex_le_iff {α : Type*} [DecidableEq α] {X Y : Finset α} {k : ℕ}
    (hdisj : Disjoint X Y) (π : Fin k ≃ ↥Y) {U₁ U₂ : ↥X.powerset} {i₁ i₂ : Fin (k + 1)} :
    pairPowersetVertex π U₁ i₁ ≤ pairPowersetVertex π U₂ i₂ ↔ U₁ ≤ U₂ ∧ i₁ ≤ i₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hU, hi⟩ ↦
    Finset.union_subset_union hU ((prefixFinset_subset_iff π).mpr hi)⟩
  · change U₁.1 ⊆ U₂.1
    rw [← pairPowersetVertex_inter_left hdisj π U₁ i₁,
      ← pairPowersetVertex_inter_left hdisj π U₂ i₂]
    exact Finset.inter_subset_inter_right h
  · rw [← prefixFinset_subset_iff π, ← pairPowersetVertex_inter_right hdisj π U₁ i₁,
      ← pairPowersetVertex_inter_right hdisj π U₂ i₂]
    exact Finset.inter_subset_inter_right h

/-- For disjoint finite sets `X, Y : Finset α`, any blue/red coloring `χ` of `↥(X ∪ Y).powerset`,
and any linear ordering `π : Fin k ≃ ↥Y`, either `↥(X ∪ Y).powerset` contains a red (`true`)
`X`-good copy of `↥X.powerset` or a blue (`false`) chain of length `k + 1` of the form
`(Xseq 0, prefixFinset π 0), …, (Xseq k, prefixFinset π k)` with `Monotone Xseq`. -/
theorem exists_red_goodCubeCopy_or_blue_prefixChain {α : Type*} [DecidableEq α]
    {X Y : Finset α} {k : ℕ} (hdisj : Disjoint X Y)
    (χ : ↥(X ∪ Y).powerset → Bool) (π : Fin k ≃ ↥Y) :
    HasMonoGoodCubeCopy X (X ∪ Y) χ true ∨
      ∃ Xseq : Fin (k + 1) → ↥X.powerset, Monotone Xseq ∧
        ∀ i : Fin (k + 1),
          χ ⟨(Xseq i).1 ∪ prefixFinset π i,
            Finset.mem_powerset.mpr (Finset.union_subset
              ((Finset.mem_powerset.mp (Xseq i).2).trans Finset.subset_union_left)
              ((prefixFinset_subset π i).trans Finset.subset_union_right))⟩ = false := by
  classical
  by_cases hchain : ∃ Xseq : Fin (k + 1) → ↥X.powerset, Monotone Xseq ∧
      ∀ i : Fin (k + 1), χ (pairPowersetVertex π (Xseq i) i) = false
  · exact Or.inr hchain
  · left
    let HasChain (U : ↥X.powerset) (m : ℕ) (hm : m ≤ k + 1) : Prop :=
      ∃ f : Fin m → ↥X.powerset, Monotone f ∧ (∀ j : Fin m, f j ≤ U) ∧
        ∀ j : Fin m, χ (pairPowersetVertex π (f j) ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) = false
    let S (U : ↥X.powerset) : Finset (Fin (k + 1)) :=
      Finset.univ.filter fun i : Fin (k + 1) ↦ HasChain U i.val (le_of_lt i.isLt)
    have hSne : ∀ U : ↥X.powerset, (S U).Nonempty := fun U ↦
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Fin.elim0,
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩⟩
    let L (U : ↥X.powerset) : Fin (k + 1) := (S U).max' (hSne U)
    have hL_mono : Monotone L := fun U₁ U₂ hU ↦ by
      apply Finset.le_max'
      obtain ⟨f, hfmono, hfU₁, hfcol⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ (hSne U₁))).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hfmono, fun j ↦ (hfU₁ j).trans hU, hfcol⟩
    have hL_red : ∀ U : ↥X.powerset, χ (pairPowersetVertex π U (L U)) = true := fun U ↦ by
      by_contra hnot
      have hblue : χ (pairPowersetVertex π U (L U)) = false := Bool.eq_false_iff.mpr hnot
      obtain ⟨f, hfmono, hfU, hfcol⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ (hSne U))).2
      let f' : Fin ((L U).val + 1) → ↥X.powerset := fun j ↦
        if hj : j.val < (L U).val then f ⟨j.val, hj⟩ else U
      have hf'mono : Monotone f' := fun j₁ j₂ hj₁₂ ↦ by
        dsimp only [f']; split_ifs with h1 h2 h2
        · exact hfmono (Fin.mk_le_mk.mpr hj₁₂)
        · exact hfU ⟨j₁.val, h1⟩
        · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hj₁₂) h2) h1
        · exact le_rfl
      have hf'U : ∀ j : Fin ((L U).val + 1), f' j ≤ U := fun j ↦ by
        dsimp only [f']; split_ifs with hj
        · exact hfU ⟨j.val, hj⟩
        · exact le_rfl
      have hf'col : ∀ (j : Fin ((L U).val + 1)) (hm : (L U).val + 1 ≤ k + 1),
          χ (pairPowersetVertex π (f' j) ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) = false := by
        intro j hm; dsimp only [f']; split_ifs with hj
        · exact hfcol ⟨j.val, hj⟩
        · have hfin : (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin (k + 1)) = L U :=
            Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.not_lt.mp hj))
          simpa only [hfin] using hblue
      have hLU_le : (L U).val + 1 ≤ k + 1 := Nat.succ_le_of_lt (L U).isLt
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (L U).isLt) with hk | hlt
      · refine hchain ⟨fun i ↦ f' ⟨i.val, by omega⟩,
          fun i₁ i₂ hi ↦ hf'mono (Fin.mk_le_mk.mpr hi), fun i ↦ ?_⟩
        have hc := hf'col ⟨i.val, by omega⟩ hLU_le
        have hfin : (⟨i.val, lt_of_lt_of_le (by omega : i.val < (L U).val + 1) hLU_le⟩ :
            Fin (k + 1)) = i := Fin.ext rfl
        rwa [hfin] at hc
      · let i' : Fin (k + 1) := ⟨(L U).val + 1, Nat.add_lt_add_right hlt 1⟩
        have hi'mem : i' ∈ S U := Finset.mem_filter.mpr
          ⟨Finset.mem_univ i', f', hf'mono, hf'U, fun j ↦ hf'col j hLU_le⟩
        exact Nat.not_succ_le_self (L U).val (Finset.le_max' (S U) i' hi'mem)
    let φ : ↥X.powerset ↪o ↥(X ∪ Y).powerset :=
      OrderEmbedding.ofMapLEIff (fun U ↦ pairPowersetVertex π U (L U)) fun U₁ U₂ ↦
        (pairPowersetVertex_le_iff hdisj π).trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, hL_mono h⟩⟩
    exact ⟨φ, fun U ↦ pairPowersetVertex_inter_left hdisj π U (L U), hL_red⟩

/-- If `X` and `Y` are disjoint finite sets with `X.card = n` and `Y.card = k`, and a subposet
`P : Set ↥(X ∪ Y).powerset` contains no chain of size `k + 1`, then `↥(X ∪ Y).powerset` contains
an induced copy of `Finset (Fin n)` disjoint from `P`. -/
theorem exists_cubeCopy_disjoint_of_isEmpty_chain {α : Type*} [DecidableEq α]
    {X Y : Finset α} {n k : ℕ} (hdisj : Disjoint X Y) (hX : X.card = n) (hY : Y.card = k)
    (P : Set ↥(X ∪ Y).powerset) (hchain : IsEmpty (Fin (k + 1) ↪o ↥P)) :
    ∃ φ : Finset (Fin n) ↪o ↥(X ∪ Y).powerset, ∀ u, φ u ∉ P := by
  classical
  let χ : ↥(X ∪ Y).powerset → Bool := fun W ↦ decide (W ∉ P)
  let π : Fin k ≃ ↥Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])).symm
  rcases exists_red_goodCubeCopy_or_blue_prefixChain hdisj χ π with ⟨φ₀, -, hred⟩ |
    ⟨Xseq, hmono, hblue⟩
  · exact ⟨(powersetOrderIsoFin hX).symm.toOrderEmbedding.trans φ₀,
      fun u ↦ of_decide_eq_true (hred ((powersetOrderIsoFin hX).symm u))⟩
  · exfalso
    have hmemP : ∀ i : Fin (k + 1), pairPowersetVertex π (Xseq i) i ∈ P := fun i ↦
      by_contra fun hnot ↦ Bool.false_ne_true ((hblue i).symm.trans (decide_eq_true hnot))
    let emb : Fin (k + 1) ↪o ↥P :=
      OrderEmbedding.ofMapLEIff (fun i ↦ ⟨pairPowersetVertex π (Xseq i) i, hmemP i⟩)
        fun i₁ i₂ ↦ (pairPowersetVertex_le_iff hdisj π).trans ⟨fun h ↦ h.2, fun h ↦ ⟨hmono h, h⟩⟩
    exact hchain.false emb

/-- Base evaluation of two-color Boolean-lattice poset Ramsey numbers:
$R(Q_1, Q_n) = n + 1$ for every `n : ℕ`. -/
theorem posetRamsey₂_finset_fin_one (n : ℕ) :
    posetRamsey₂ (Finset (Fin 1)) (Finset (Fin n)) = n + 1 := by
  apply le_antisymm
  · rw [posetRamsey₂_le_iff]
    let X : Finset (Fin (n + 1)) := Finset.univ.map Fin.castSuccEmb
    let Y : Finset (Fin (n + 1)) := {Fin.last n}
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_singleton_right]
      simp only [X, Finset.mem_map, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
      rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
    have hX : X.card = n := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hXY : (X ∪ Y).card = n + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hX, Finset.card_singleton]
    rw [isPosetRamsey₂_iff_forall_powerset hXY]; intro χ
    let π : Fin 1 ≃ ↥Y :=
      { toFun := fun _ ↦ ⟨Fin.last n, Finset.mem_singleton_self _⟩, invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun y ↦ Subtype.ext (Finset.mem_singleton.mp y.2).symm }
    rcases exists_red_goodCubeCopy_or_blue_prefixChain hdisj χ π with hred | ⟨Xseq, hmono, hblue⟩
    · exact Or.inr (hred.hasMonoPosetCopy hX)
    · left
      let v₀ := pairPowersetVertex π (Xseq 0) 0
      let v₁ := pairPowersetVertex π (Xseq 1) 1
      have hvlt : v₀ < v₁ := lt_of_le_of_ne
        ((pairPowersetVertex_le_iff hdisj π).mpr ⟨hmono (by decide : (0 : Fin 2) ≤ 1), by decide⟩)
        fun heq ↦ absurd (((pairPowersetVertex_le_iff hdisj π).mp heq.ge).2) (by decide)
      let emb : Finset (Fin 1) ↪o ↥(X ∪ Y).powerset :=
        OrderEmbedding.ofMapLEIff (fun A ↦ if (0 : Fin 1) ∈ A then v₁ else v₀) fun A B ↦ by
          by_cases hA : (0 : Fin 1) ∈ A
          · by_cases hB : (0 : Fin 1) ∈ B
            · simp only [hA, hB, ↓reduceIte, le_rfl, true_iff]
              exact fun x _ ↦ Subsingleton.elim x 0 ▸ hB
            · simp only [hA, hB, ↓reduceIte, hvlt.not_ge, false_iff]; exact fun hAB ↦ hB (hAB hA)
          · have hA0 : A = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
              hA (Subsingleton.elim x 0 ▸ hx)
            subst hA0; split_ifs <;> simp [hvlt.le]
      refine ⟨emb, fun A ↦ ?_⟩
      change χ (if (0 : Fin 1) ∈ A then v₁ else v₀) = false; split_ifs; exacts [hblue 1, hblue 0]
  · apply lt_posetRamsey₂_of_not_isPosetRamsey₂
    rw [isPosetRamsey₂_iff]; push Not
    refine ⟨fun A : Finset (Fin n) ↦ decide (A ≠ ∅), ?_, ?_⟩
    · rintro ⟨f, hf⟩
      have h0 : f ∅ = ∅ :=
        by_contra fun h ↦ Bool.false_ne_true ((hf ∅).symm.trans (decide_eq_true h))
      have h1 : f {0} = ∅ :=
        by_contra fun h ↦ Bool.false_ne_true ((hf {0}).symm.trans (decide_eq_true h))
      exact absurd (f.injective (h0.trans h1.symm)) (by decide)
    · rintro ⟨f, hf⟩
      obtain ⟨A, hA⟩ :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩).surjective ∅
      have hcol := hf A; rw [hA] at hcol; simp at hcol

private lemma exists_prefixFinset_ne_of_ne {α : Type*} {Y : Finset α} {k : ℕ}
    {π₁ π₂ : Fin k ≃ ↥Y} (hne : π₁ ≠ π₂) :
    ∃ i : Fin (k + 1), prefixFinset π₁ i ≠ prefixFinset π₂ i := by
  classical
  by_contra hall; push Not at hall; apply hne; ext j
  have hmem_succ : ∀ (π : Fin k ≃ ↥Y) (y : α),
      y ∈ prefixFinset π j.succ \ prefixFinset π j.castSucc ↔ y = (π j).1 := fun π y ↦ by
    simp only [prefixFinset, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype, Fin.val_succ, Fin.val_castSucc]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨⟨m, hm_lt, rfl⟩, hnot⟩
      have hmj : m = j := Fin.ext (by_contra fun hmj_ne ↦
        hnot ⟨m, lt_of_le_of_ne (Nat.le_of_lt_succ hm_lt) hmj_ne, rfl⟩)
      rw [hmj]
    · subst hy
      refine ⟨⟨j, Nat.lt_succ_self j.val, rfl⟩, fun ⟨m, hm_lt, hmj⟩ ↦
        (π.injective (Subtype.ext hmj) ▸ hm_lt).false⟩
  have hsdiff : prefixFinset π₁ j.succ \ prefixFinset π₁ j.castSucc =
      prefixFinset π₂ j.succ \ prefixFinset π₂ j.castSucc := by rw [hall j.succ, hall j.castSucc]
  have h1 : (π₁ j).1 ∈ prefixFinset π₁ j.succ \ prefixFinset π₁ j.castSucc :=
    (hmem_succ π₁ (π₁ j).1).mpr rfl
  rwa [hsdiff, hmem_succ π₂] at h1

private theorem isPosetRamsey₂_finset_fin_two_of_pow_lt_factorial {n k : ℕ}
    (hfac : 2 ^ (2 * n) < k.factorial) :
    IsPosetRamsey₂ (n + k) (Finset (Fin 2)) (Finset (Fin n)) := by
  let X : Finset (Fin (n + k)) := Finset.univ.map (Fin.castAddEmb k)
  let Y : Finset (Fin (n + k)) := Finset.univ.map (Fin.natAddEmb n)
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro z hzX hzY
    simp only [X, Y, Finset.mem_map, Finset.mem_univ, true_and, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply] at hzX hzY
    obtain ⟨i, rfl⟩ := hzX; obtain ⟨j, hj⟩ := hzY
    have hval := congrArg Fin.val hj
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
  have hX : X.card = n := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hY : Y.card = k := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hXY : (X ∪ Y).card = n + k := by rw [Finset.card_union_of_disjoint hdisj, hX, hY]
  rw [isPosetRamsey₂_iff_forall_powerset hXY]; intro χ
  by_cases hred : HasMonoPosetCopy (Finset (Fin n)) χ true
  · exact Or.inr hred
  · left
    have hchain : ∀ π : Fin k ≃ ↥Y,
        ∃ Xseq : Fin (k + 1) → ↥X.powerset, Monotone Xseq ∧
          ∀ i : Fin (k + 1), χ (pairPowersetVertex π (Xseq i) i) = false := fun π ↦
      (exists_red_goodCubeCopy_or_blue_prefixChain hdisj χ π).resolve_left
        fun hgood ↦ hred (hgood.hasMonoPosetCopy hX)
    let Xseq (π : Fin k ≃ ↥Y) : Fin (k + 1) → ↥X.powerset := (hchain π).choose
    have hXmono : ∀ π, Monotone (Xseq π) := fun π ↦ (hchain π).choose_spec.1
    have hXblue : ∀ π i, χ (pairPowersetVertex π (Xseq π i) i) = false :=
      fun π ↦ (hchain π).choose_spec.2
    have hcard_dom : Fintype.card (Fin k ≃ ↥Y) = k.factorial := by
      have eY : ↥Y ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) eY),
        Fintype.card_perm, Fintype.card_fin]
    have hcard_cod : Fintype.card (↥X.powerset × ↥X.powerset) = 2 ^ (2 * n) := by
      rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset, hX,
        Nat.mul_comm 2 n, pow_mul, sq]
    obtain ⟨π₁, π₂, hne, heq_end⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun π : Fin k ≃ ↥Y ↦ (Xseq π 0, Xseq π (Fin.last k)))
      (by rw [hcard_dom, hcard_cod]; exact hfac)
    have heq0 : Xseq π₁ 0 = Xseq π₂ 0 := congrArg Prod.fst heq_end
    have heqlast : Xseq π₁ (Fin.last k) = Xseq π₂ (Fin.last k) := congrArg Prod.snd heq_end
    obtain ⟨i, hi_ne⟩ := exists_prefixFinset_ne_of_ne hne
    have hi_ne0 : i ≠ 0 := fun h ↦ hi_ne (by rw [h, prefixFinset_zero, prefixFinset_zero])
    have hi_nelast : i ≠ Fin.last k :=
      fun h ↦ hi_ne (by rw [h, prefixFinset_last, prefixFinset_last])
    have hi_pos : 0 < i := Nat.pos_of_ne_zero fun h ↦ hi_ne0 (Fin.ext h)
    have hi_lt : i < Fin.last k := lt_of_le_of_ne (Fin.le_last i) hi_nelast
    let bot := pairPowersetVertex π₁ (Xseq π₁ 0) 0
    let b := pairPowersetVertex π₁ (Xseq π₁ i) i
    let c := pairPowersetVertex π₂ (Xseq π₂ i) i
    let top := pairPowersetVertex π₁ (Xseq π₁ (Fin.last k)) (Fin.last k)
    have hbot2 : bot = pairPowersetVertex π₂ (Xseq π₂ 0) 0 :=
      Subtype.ext (by simp only [bot, pairPowersetVertex, heq0, prefixFinset_zero])
    have htop2 : top = pairPowersetVertex π₂ (Xseq π₂ (Fin.last k)) (Fin.last k) :=
      Subtype.ext (by simp only [top, pairPowersetVertex, heqlast, prefixFinset_last])
    have hbot_lt_b : bot < b := lt_of_le_of_ne
      ((pairPowersetVertex_le_iff hdisj π₁).mpr ⟨hXmono π₁ hi_pos.le, hi_pos.le⟩)
      fun h ↦ hi_pos.not_ge (((pairPowersetVertex_le_iff hdisj π₁).mp h.ge).2)
    have hbot_lt_c : bot < c := hbot2 ▸ lt_of_le_of_ne
      ((pairPowersetVertex_le_iff hdisj π₂).mpr ⟨hXmono π₂ hi_pos.le, hi_pos.le⟩)
      fun h ↦ hi_pos.not_ge (((pairPowersetVertex_le_iff hdisj π₂).mp h.ge).2)
    have hb_lt_top : b < top := lt_of_le_of_ne
      ((pairPowersetVertex_le_iff hdisj π₁).mpr ⟨hXmono π₁ hi_lt.le, hi_lt.le⟩)
      fun h ↦ hi_lt.not_ge (((pairPowersetVertex_le_iff hdisj π₁).mp h.ge).2)
    have hc_lt_top : c < top := htop2 ▸ lt_of_le_of_ne
      ((pairPowersetVertex_le_iff hdisj π₂).mpr ⟨hXmono π₂ hi_lt.le, hi_lt.le⟩)
      fun h ↦ hi_lt.not_ge (((pairPowersetVertex_le_iff hdisj π₂).mp h.ge).2)
    have hnot_bc : ¬ b ≤ c := fun hbc ↦ by
      have hsub : prefixFinset π₁ i ⊆ prefixFinset π₂ i := by
        rw [← pairPowersetVertex_inter_right hdisj π₁ (Xseq π₁ i) i,
          ← pairPowersetVertex_inter_right hdisj π₂ (Xseq π₂ i) i]
        exact Finset.inter_subset_inter_right hbc
      exact hi_ne (Finset.eq_of_subset_of_card_le hsub (by simp only [card_prefixFinset, le_rfl]))
    have hnot_cb : ¬ c ≤ b := fun hcb ↦ by
      have hsub : prefixFinset π₂ i ⊆ prefixFinset π₁ i := by
        rw [← pairPowersetVertex_inter_right hdisj π₂ (Xseq π₂ i) i,
          ← pairPowersetVertex_inter_right hdisj π₁ (Xseq π₁ i) i]
        exact Finset.inter_subset_inter_right hcb
      exact hi_ne.symm (Finset.eq_of_subset_of_card_le hsub
        (by simp only [card_prefixFinset, le_rfl]))
    have hd : IsDiamondQuadruple top b c bot :=
      ⟨hbot_lt_b, hbot_lt_c, hb_lt_top, hc_lt_top, hnot_bc, hnot_cb⟩
    refine ⟨hd.toOrderEmbedding, fun s ↦ ?_⟩
    have hs : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} := by
      by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
      · right; right; right; ext ⟨m, hm⟩; match m, hm with | 0, _ => simp [h0] | 1, _ => simp [h1]
      · right; left; ext ⟨m, hm⟩; match m, hm with | 0, _ => simp [h0] | 1, _ => simp [h1]
      · right; right; left; ext ⟨m, hm⟩; match m, hm with | 0, _ => simp [h0] | 1, _ => simp [h1]
      · left; ext ⟨m, hm⟩; match m, hm with | 0, _ => simp [h0] | 1, _ => simp [h1]
    rcases hs with rfl | rfl | rfl | rfl
    · simpa only [IsDiamondQuadruple.toOrderEmbedding_empty] using hXblue π₁ 0
    · simpa only [IsDiamondQuadruple.toOrderEmbedding_zero] using hXblue π₁ i
    · simpa only [IsDiamondQuadruple.toOrderEmbedding_one] using hXblue π₂ i
    · simpa only [IsDiamondQuadruple.toOrderEmbedding_pair] using hXblue π₁ (Fin.last k)

private lemma pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    simpa only [mul_one] using Real.exp_nat_mul 1 k
  rw [hexp, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h1
  rw [div_pow, div_le_iff₀ (by positivity)]; linarith

/-- Grósz–Methuku–Tompkins asymptotic upper bound on $R(Q_2, Q_n)$: for every $\varepsilon > 0$,
there exists $n_0 \ge 2$ such that for all $n \ge n_0$,
$R(Q_2, Q_n) \le n + (2 + \varepsilon) n / \log_2 n$. -/
theorem posetRamsey₂_finset_fin_two_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (2 + ε) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := ε / (16 + 4 * ε)
  have hδ : 0 < δ := by positivity
  have h1m2δ : 0 < 1 - 2 * δ := by
    have hlt : 2 * δ < 1 := by
      calc 2 * δ = (2 * ε) / (16 + 4 * ε) := by dsimp only [δ]; ring
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hident : (2 + ε / 2) * (1 - 2 * δ) = 2 + ε / 4 := by dsimp only [δ]; field_simp; ring
  let L₀ : ℝ := max 1 (max (4 / (ε * Real.log 2))
    (max (1 / ((2 + ε / 2) * Real.log 2 * δ ^ 2)) (max (8 * (2 + ε) / ε) (8 / ε))))
  let n₀ : ℕ := max 2 ⌈Real.exp L₀⌉₊
  refine ⟨n₀, le_max_left 2 _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have : 2 ≤ n := (le_max_left 2 _).trans hn; positivity
  have hn_exp : Real.exp L₀ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 2 _).trans hn))
  let L : ℝ := Real.log (n : ℝ)
  have hLL₀ : L₀ ≤ L := (Real.le_log_iff_exp_le hn_pos).mpr hn_exp
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hLL₀)
  have hL_c1 : 4 / (ε * Real.log 2) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hLL₀)
  have hL_c2 : 1 / ((2 + ε / 2) * Real.log 2 * δ ^ 2) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL₀))
  have hL_c3 : 8 * (2 + ε) / ε ≤ L := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL₀)))
  have hL_c4 : 8 / ε ≤ L := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL₀)))
  have hlogb_eq : Real.logb 2 (n : ℝ) = L / Real.log 2 := by rw [Real.logb]
  let x : ℝ := (2 + ε) * ((n : ℝ) / Real.logb 2 (n : ℝ))
  have hx_eq : x = (2 + ε) * Real.log 2 * ((n : ℝ) / L) := by
    dsimp only [x]; rw [hlogb_eq]; field_simp
  let k : ℕ := ⌊x⌋₊
  have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le (by dsimp only [x]; rw [hlogb_eq]; positivity)
  have hexpL : Real.exp L = (n : ℝ) := Real.exp_log hn_pos
  have hn_div_L : L / 2 ≤ (n : ℝ) / L := by
    have hsq : L ^ 2 / 2 ≤ Real.exp L := by simpa using Real.pow_div_factorial_le_exp L hL_pos.le 2
    rw [hexpL] at hsq
    exact (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hL_pos).mpr (by nlinarith)
  have hslack_one : 1 ≤ (ε / 2) * Real.log 2 * ((n : ℝ) / L) := by
    have h1 := (div_le_iff₀ (by positivity)).mp hL_c1
    have h2 : 1 ≤ (ε / 2) * Real.log 2 * (L / 2) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hn_div_L (by positivity : 0 ≤ (ε / 2) * Real.log 2)
    linarith
  have hk_lower : (2 + ε / 2) * Real.log 2 * ((n : ℝ) / L) ≤ (k : ℝ) := by
    have hfloor : x - 1 < (k : ℝ) := Nat.sub_one_lt_floor x
    have hx_split : x = (2 + ε / 2) * Real.log 2 * ((n : ℝ) / L) +
        (ε / 2) * Real.log 2 * ((n : ℝ) / L) := by rw [hx_eq]; ring
    linarith
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_lower
  have hk_exp : Real.exp ((1 - 2 * δ) * L) ≤ (k : ℝ) := by
    have hδL : δ * L ≤ Real.exp (δ * L) := by linarith [Real.add_one_le_exp (δ * L)]
    have hsplit : Real.exp L = Real.exp (δ * L) *
        (Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hquot : δ * Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L) ≤ (n : ℝ) / L := by
      rw [le_div_iff₀ hL_pos, ← hexpL, hsplit]
      calc δ * Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L) * L
          = (δ * L) * (Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L)) := by ring
        _ ≤ Real.exp (δ * L) * (Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L)) :=
            mul_le_mul_of_nonneg_right hδL (by positivity)
    have hc2' := (div_le_iff₀ (by positivity)).mp hL_c2
    have hcoef : 1 ≤ (2 + ε / 2) * Real.log 2 * (δ * Real.exp (δ * L)) := by
      have hmono := mul_le_mul_of_nonneg_left hδL
        (by positivity : 0 ≤ (2 + ε / 2) * Real.log 2 * δ)
      nlinarith
    calc Real.exp ((1 - 2 * δ) * L)
        ≤ ((2 + ε / 2) * Real.log 2 * (δ * Real.exp (δ * L))) *
            Real.exp ((1 - 2 * δ) * L) := le_mul_of_one_le_left (Real.exp_pos _).le hcoef
      _ = (2 + ε / 2) * Real.log 2 * (δ * Real.exp (δ * L) * Real.exp ((1 - 2 * δ) * L)) := by ring
      _ ≤ (2 + ε / 2) * Real.log 2 * ((n : ℝ) / L) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
      _ ≤ (k : ℝ) := hk_lower
  have hlogk : (1 - 2 * δ) * L ≤ Real.log (k : ℝ) := (Real.le_log_iff_exp_le hk_pos).mpr hk_exp
  have hklogk : (2 + ε / 4) * Real.log 2 * (n : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
    have hprod := mul_le_mul hk_lower hlogk (by positivity) hk_pos.le
    have hcancel : ((n : ℝ) / L) * L = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hL_pos.ne'
    have hlhs : ((2 + ε / 2) * Real.log 2 * ((n : ℝ) / L)) * ((1 - 2 * δ) * L) =
        (2 + ε / 4) * Real.log 2 * (n : ℝ) := by
      calc ((2 + ε / 2) * Real.log 2 * ((n : ℝ) / L)) * ((1 - 2 * δ) * L)
          = ((2 + ε / 2) * (1 - 2 * δ)) * Real.log 2 * (((n : ℝ) / L) * L) := by ring
        _ = (2 + ε / 4) * Real.log 2 * (n : ℝ) := by rw [hident, hcancel]
    linarith
  have hk_upper_eps : (k : ℝ) ≤ (ε / 8) * Real.log 2 * (n : ℝ) := by
    have hc3' := (div_le_iff₀ hε).mp hL_c3
    have hdiv : (2 + ε) / L ≤ ε / 8 :=
      (div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 8)).mpr (by linarith)
    calc (k : ℝ) ≤ x := hk_le_x
      _ = ((2 + ε) / L) * (Real.log 2 * (n : ℝ)) := by rw [hx_eq]; ring
      _ ≤ (ε / 8) * (Real.log 2 * (n : ℝ)) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (ε / 8) * Real.log 2 * (n : ℝ) := by ring
  have hklog_sub : (2 * (n : ℝ) + 1) * Real.log 2 ≤ (k : ℝ) * (Real.log (k : ℝ) - 1) := by
    have hLn : L ≤ (n : ℝ) := by rw [← hexpL]; linarith [Real.add_one_le_exp L]
    have hc4' := (div_le_iff₀ hε).mp (hL_c4.trans hLn)
    have h1 : (2 + ε / 8) * Real.log 2 * (n : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) := by
      linarith
    have h2 : (2 * (n : ℝ) + 1) * Real.log 2 ≤ (2 + ε / 8) * Real.log 2 * (n : ℝ) := by nlinarith
    linarith
  have hpow_le : (2 : ℝ) ^ (2 * n + 1) ≤ ((k : ℝ) / Real.exp 1) ^ k := by
    have hlhs : (2 : ℝ) ^ (2 * n + 1) = Real.exp ((2 * (n : ℝ) + 1) * Real.log 2) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 1)), Real.log_pow]
      push_cast; rfl
    have hrhs : ((k : ℝ) / Real.exp 1) ^ k = Real.exp ((k : ℝ) * (Real.log (k : ℝ) - 1)) := by
      rw [← Real.exp_log (pow_pos (by positivity : 0 < (k : ℝ) / Real.exp 1) k), Real.log_pow,
        Real.log_div hk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlhs, hrhs]; exact Real.exp_le_exp.mpr hklog_sub
  have hfac : 2 ^ (2 * n) < k.factorial := by
    have hstrict : ((2 ^ (2 * n) : ℕ) : ℝ) < (2 : ℝ) ^ (2 * n + 1) := by
      push_cast; rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * n)]
    exact Nat.cast_lt.mp (lt_of_lt_of_le hstrict (hpow_le.trans (pow_div_exp_le_factorial k)))
  have hram : posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) ≤ n + k :=
    posetRamsey₂_le_iff.mpr (isPosetRamsey₂_finset_fin_two_of_pow_lt_factorial hfac)
  calc (posetRamsey₂ (Finset (Fin 2)) (Finset (Fin n)) : ℝ)
      ≤ ((n + k : ℕ) : ℝ) := Nat.cast_le.mpr hram
    _ = (n : ℝ) + (k : ℝ) := Nat.cast_add n k
    _ ≤ (n : ℝ) + x := by linarith

end PrefixChainAndShift

/-! ### 5. Benchmark Witnesses on $\Lambda$ and $V$ -/

section BenchmarkWitnesses

/-- The canonical fan poset $\Lambda = \mathrm{FanPoset}\,2$ is a down-tree with unique maximum
`FanPoset.top`. -/
theorem isDownTree_fanPoset_two : IsDownTree (FanPoset 2) := by
  refine ⟨⟨FanPoset.top, fun x _ ↦ FanPoset.le_top_ctor x,
    fun u hu ↦ FanPoset.top_le_iff.mp (hu (FanPoset.le_top_ctor u))⟩, fun x a ha b hb _ ↦ ?_⟩
  rcases FanPoset.le_iff.mp ha with rfl | rfl
  · exact Or.inl hb
  · rcases FanPoset.le_iff.mp hb with rfl | rfl
    exacts [Or.inr ha, Or.inl le_rfl]

/-- The canonical fan poset $\Lambda = \mathrm{FanPoset}\,2$ is not an up-tree (`leaf 0` and
`leaf 1` are incomparable below `top`). -/
theorem not_isUpTree_fanPoset_two : ¬ IsUpTree (FanPoset 2) := by
  intro h
  have hchain := h.2 FanPoset.top (FanPoset.le_top_ctor (FanPoset.leaf 0))
    (FanPoset.le_top_ctor (FanPoset.leaf 1)) (by decide)
  rcases hchain with hle | hle <;> exact absurd hle (by decide)

/-- The dual fan poset $V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$ is an up-tree. -/
theorem isUpTree_orderDual_fanPoset_two : IsUpTree (FanPoset 2)ᵒᵈ :=
  isDownTree_iff_isUpTree_orderDual.mp isDownTree_fanPoset_two

/-- The dual fan poset $V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$ is $\Lambda$-free. -/
theorem isPosetPatternFree_fanPoset_two_orderDual_fanPoset_two :
    IsPosetPatternFree (FanPoset 2) (FanPoset 2)ᵒᵈ :=
  isPosetPatternFree_fanPoset_two_iff_isForestPoset.mpr
    (isForestPoset_iff_forall_isChain_Iic.mpr isUpTree_orderDual_fanPoset_two.2)

/-- The infinite linear order `ℤ` avoids $\Lambda = \mathrm{FanPoset}\,2$ yet is not an independent
collection of up-trees. -/
theorem isPosetPatternFree_fanPoset_two_and_not_isIndepUpTreeCover_int :
    IsPosetPatternFree (FanPoset 2) ℤ ∧ ¬ IsIndepUpTreeCover ℤ := by
  refine ⟨isPosetPatternFree_fanPoset_two_iff_isForestPoset.mpr
    (isForestPoset_iff.mpr fun a b _ _ _ ↦ le_total a b), fun ⟨𝒞, htree, hindep, hcover⟩ ↦ ?_⟩
  obtain ⟨T, hT, -⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ (0 : ℤ))
  obtain ⟨r, hr, -⟩ := (htree T hT).1
  obtain ⟨S, hS, hsub⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ (r.1 - 1))
  have hle : r.1 - 1 ≤ r.1 := by omega
  have hST : S = T := by_contra fun hne ↦ hindep S hS T hT hne hsub r.2 (Or.inl hle)
  have hge : r.1 ≤ r.1 - 1 := hr (show (⟨r.1 - 1, hST ▸ hsub⟩ : ↥T) ≤ r from hle)
  omega

/-- The infinite linear order `ℤ` avoids $V = (\mathrm{FanPoset}\,2)^{\mathrm{od}}$ yet is not an
independent collection of down-trees. -/
theorem isPosetPatternFree_dual_fanPoset_two_and_not_isIndepDownTreeCover_int :
    IsPosetPatternFree (FanPoset 2)ᵒᵈ ℤ ∧ ¬ IsIndepDownTreeCover ℤ := by
  refine ⟨isPosetPatternFree_dual_fanPoset_two_iff_isDualForestPoset.mpr
    (isDualForestPoset_iff.mpr fun _ a b _ _ ↦ le_total a b), fun ⟨𝒞, htree, hindep, hcover⟩ ↦ ?_⟩
  obtain ⟨T, hT, -⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ (0 : ℤ))
  obtain ⟨r, hr, -⟩ := (htree T hT).1
  obtain ⟨S, hS, hsub⟩ := Set.mem_sUnion.mp (hcover ▸ Set.mem_univ (r.1 + 1))
  have hle : r.1 ≤ r.1 + 1 := by omega
  have hST : S = T := by_contra fun hne ↦ hindep S hS T hT hne hsub r.2 (Or.inr hle)
  have hge : r.1 + 1 ≤ r.1 := hr (show r ≤ (⟨r.1 + 1, hST ▸ hsub⟩ : ↥T) from hle)
  omega

/-- For every Boolean lattice dimension `N` and cube parameter `n`, the infinite chain `ℕ` fails
`Order.IsPosetRamsey₂ N ℕ (Finset (Fin n))`, witnessed by the all-blue (`false`) coloring. -/
theorem not_isPosetRamsey₂_nat (N n : ℕ) : ¬ IsPosetRamsey₂ N ℕ (Finset (Fin n)) := by
  rw [isPosetRamsey₂_iff]
  refine fun h ↦ (h fun _ ↦ false).elim (fun hblue ↦ ?_) (fun hred ↦ ?_)
  · obtain ⟨f, -⟩ := hasMonoPosetCopy_iff.mp hblue
    exact Infinite.not_finite (Finite.of_injective f f.injective)
  · obtain ⟨_, hg⟩ := hasMonoPosetCopy_iff.mp hred; exact Bool.false_ne_true (hg ∅)

end BenchmarkWitnesses

end Papers.arxiv_2110_07648
