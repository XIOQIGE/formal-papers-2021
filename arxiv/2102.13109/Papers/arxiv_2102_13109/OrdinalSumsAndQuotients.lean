module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Monotone and cone preserving mappings on posets",
arXiv:2102.13109 (staged LaTeX source dated 2021-02-25), https://arxiv.org/abs/2102.13109.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Hom.ConePreserving.Quotient
public import PaperLib.Order.Hom.ConePreserving.Semilattice
public import Papers.arxiv_2102_13109.Defs

/-!
# Ordinal Sums, Strongly Monotone Maps, and $S$-Equivalence Quotients (`arXiv:2102.13109`, §5)

Formalization of Section 5 (*Ordinal sums and equivalence relations*) of Ivan Chajda and
Helmut Länger, *Monotone and cone preserving mappings on posets*
(`main.tex`, `arXiv:2102.13109`):

1. **Strictly monotone maps on ordinal sums (Proposition 5.1)**: On the ordinal sum `A ⊕ₗ C` of an
   antichain `A` and a finite chain `C`, every strictly monotone self-map fixes `C` pointwise
   (`strictMono_ordinalSum_fixes_chain`), maps `A` into `A`
   (`strictMono_ordinalSum_stabilizes_antichain`), and is strongly upper cone preserving
   (`strictMono_isStronglyUpperConePreserving_ordinalSum`,
   `strictMono_image_upperCone_pair_ordinalSum`).
2. **Concrete ordinal-sum examples (Example 5.2, Fig. 2)**: The three ordinal sums
   `Fig2aPoset := Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1`,
   `Fig2bPoset := Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2`, and
   `Fig2cPoset := Order.DiscreteAntichain ℕ ⊕ₗ Fin 4`, specialization of Proposition 5.1 to all
   strictly monotone self-maps on each (`fig2a_strictMono_isStronglyUpperConePreserving`,
   `fig2b_strictMono_isStronglyUpperConePreserving`,
   `fig2c_strictMono_isStronglyUpperConePreserving`), and the concrete non-identity strictly
   monotone swap `fig2cSwap` on `Fig2cPoset` (`strictMono_fig2cSwap`, `fig2cSwap_ne_id`,
   `isStronglyUpperConePreserving_fig2cSwap`).
3. **Kernels of strongly monotone maps and $S$-equivalence quotients (Definition 5.3,
   Theorem 5.4)**: For a strongly monotone self-map `f : P → P` on a poset `P`, `Setoid.ker f` is
   an $S$-equivalence (`isStronglyMonotone_ker_isSEquivalence`); for any $S$-equivalence `Θ` on
   `P`, `Order.SEquivQuotient Θ` carries the representative-lifted partial order
   `Order.SEquivQuotient.instPartialOrder Θ` and `Order.SEquivQuotient.mk Θ` is strongly monotone
   (`sEquivQuotient_order_and_stronglyMonotone_mk`, `sEquivalence_ker_and_quotient`).
4. **Six-element double-diamond quotient example (Example 5.5, Fig. 3)**: `fig3Map` is strongly
   monotone (`isStronglyMonotone_fig3Map`), `Setoid.ker fig3Map` is an $S$-equivalence decomposed
   into `{zero}² ∪ {a, b}² ∪ {c, d}² ∪ {one}²` (`isSEquivalence_ker_fig3Map`, `ker_fig3Map_iff`),
   and `Order.SEquivQuotient (Setoid.ker fig3Map)` is order-isomorphic to the four-element chain
   `Fin 4` with `[zero] < [a] < [c] < [one]` (`fig3QuotientOrderIsoFin4`,
   `fig3Quotient_univ_eq`, `fig3Quotient_strict_chain`).

## Main declarations

- **Proposition 5.1**: `Papers.arxiv_2102_13109.strictMono_ordinalSum_fixes_chain`,
  `Papers.arxiv_2102_13109.strictMono_ordinalSum_stabilizes_antichain`,
  `Papers.arxiv_2102_13109.strictMono_isStronglyUpperConePreserving_ordinalSum`,
  `Papers.arxiv_2102_13109.strictMono_image_upperCone_pair_ordinalSum`.
- **Example 5.2 (`Fig. 2`)**: `Papers.arxiv_2102_13109.Fig2aPoset`,
  `Papers.arxiv_2102_13109.Fig2bPoset`, `Papers.arxiv_2102_13109.Fig2cPoset`,
  `Papers.arxiv_2102_13109.fig2a_strictMono_isStronglyUpperConePreserving`,
  `Papers.arxiv_2102_13109.fig2b_strictMono_isStronglyUpperConePreserving`,
  `Papers.arxiv_2102_13109.fig2c_strictMono_isStronglyUpperConePreserving`,
  `Papers.arxiv_2102_13109.fig2cSwap`, `Papers.arxiv_2102_13109.fig2cSwap_def`,
  `Papers.arxiv_2102_13109.fig2cSwap_inl_zero`, `Papers.arxiv_2102_13109.fig2cSwap_inl_one`,
  `Papers.arxiv_2102_13109.fig2cSwap_inl_add_two`, `Papers.arxiv_2102_13109.fig2cSwap_inr`,
  `Papers.arxiv_2102_13109.strictMono_fig2cSwap`, `Papers.arxiv_2102_13109.fig2cSwap_ne_id`,
  `Papers.arxiv_2102_13109.isStronglyUpperConePreserving_fig2cSwap`.
- **Theorem 5.4**: `Papers.arxiv_2102_13109.isStronglyMonotone_ker_isSEquivalence`,
  `Papers.arxiv_2102_13109.sEquivQuotient_order_and_stronglyMonotone_mk`,
  `Papers.arxiv_2102_13109.sEquivalence_ker_and_quotient`.
- **Example 5.5 (`Fig. 3`)**: `Papers.arxiv_2102_13109.isStronglyMonotone_fig3Map`,
  `Papers.arxiv_2102_13109.isSEquivalence_ker_fig3Map`,
  `Papers.arxiv_2102_13109.instIsSEquivalenceKerFig3Map`,
  `Papers.arxiv_2102_13109.ker_fig3Map_iff`,
  `Papers.arxiv_2102_13109.fig3Quotient_mk_a_eq_mk_b`,
  `Papers.arxiv_2102_13109.fig3Quotient_mk_c_eq_mk_d`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4`,
  `Papers.arxiv_2102_13109.val_fig3QuotientOrderIsoFin4_mk`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_mk_zero`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_mk_a`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_mk_b`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_mk_c`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_mk_d`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_mk_one`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_symm_zero`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_symm_one`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_symm_two`,
  `Papers.arxiv_2102_13109.fig3QuotientOrderIsoFin4_symm_three`,
  `Papers.arxiv_2102_13109.fig3Quotient_univ_eq`,
  `Papers.arxiv_2102_13109.fig3Quotient_strict_chain`.

## Source correspondence

- `main.tex`, Section 5 (lines 463–610):
  - Proposition 5.1 (lines 469–484): `strictMono_ordinalSum_fixes_chain`,
    `strictMono_ordinalSum_stabilizes_antichain`,
    `strictMono_isStronglyUpperConePreserving_ordinalSum`,
    `strictMono_image_upperCone_pair_ordinalSum`.
  - Example 5.2 / Fig. 2(a), (b), (c) (lines 486–529): `Fig2aPoset`, `Fig2bPoset`, `Fig2cPoset`,
    `fig2a_strictMono_isStronglyUpperConePreserving`,
    `fig2b_strictMono_isStronglyUpperConePreserving`,
    `fig2c_strictMono_isStronglyUpperConePreserving`, `fig2cSwap`, `strictMono_fig2cSwap`,
    `fig2cSwap_ne_id`, `isStronglyUpperConePreserving_fig2cSwap`.
  - Definition 5.3 / `` (lines 533–541): imported via `IsStronglyMonotone` and
    `Order.IsSEquivalence` from `PaperLib.Order.ConePreserving.Quotient`.
  - Theorem 5.4 (lines 543–565): `isStronglyMonotone_ker_isSEquivalence`,
    `sEquivQuotient_order_and_stronglyMonotone_mk`, `sEquivalence_ker_and_quotient`.
  - Example 5.5 / Fig. 3 (lines 567–610): `isStronglyMonotone_fig3Map`,
    `isSEquivalence_ker_fig3Map`, `ker_fig3Map_iff`, `fig3Quotient_mk_a_eq_mk_b`,
    `fig3Quotient_mk_c_eq_mk_d`, `fig3QuotientOrderIsoFin4`, `fig3Quotient_univ_eq`,
    `fig3Quotient_strict_chain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_13109

open PaperLib.Order

/-! ### Proposition 5.1: Strictly monotone maps on ordinal sums -/

section OrdinalSums

/-- Every strictly monotone self-map on the ordinal sum `A ⊕ₗ C` of an antichain `A` and a finite
chain `C` fixes every element of the upper chain `C` pointwise. -/
theorem strictMono_ordinalSum_fixes_chain {A C : Type*} [PartialOrder A]
    (hA : IsAntichain (· ≤ ·) (Set.univ : Set A)) [LinearOrder C] [Finite C]
    {f : A ⊕ₗ C → A ⊕ₗ C} (hf : StrictMono f) (c : C) :
    f (Sum.inrₗ c) = Sum.inrₗ c :=
  StrictMono.sumLex_inr_eq_self hA hf c

/-- Every strictly monotone self-map on the ordinal sum `A ⊕ₗ C` of an antichain `A` and a finite
chain `C` maps the lower antichain summand `Set.range Sum.inlₗ` into itself. -/
theorem strictMono_ordinalSum_stabilizes_antichain {A C : Type*} [PartialOrder A]
    (hA : IsAntichain (· ≤ ·) (Set.univ : Set A)) [LinearOrder C] [Finite C]
    {f : A ⊕ₗ C → A ⊕ₗ C} (hf : StrictMono f) :
    f '' Set.range (Sum.inlₗ : A → A ⊕ₗ C) ⊆ Set.range (Sum.inlₗ : A → A ⊕ₗ C) := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨a', ha'⟩ := StrictMono.sumLex_inl_mem_range_inl hA hf a
  exact ⟨a', ha'.symm⟩

/-- Every strictly monotone self-map on the ordinal sum `A ⊕ₗ C` of an antichain `A` and a finite
chain `C` is strongly upper cone preserving. -/
theorem strictMono_isStronglyUpperConePreserving_ordinalSum {A C : Type*} [PartialOrder A]
    (hA : IsAntichain (· ≤ ·) (Set.univ : Set A)) [LinearOrder C] [Finite C]
    {f : A ⊕ₗ C → A ⊕ₗ C} (hf : StrictMono f) :
    IsStronglyUpperConePreserving f :=
  StrictMono.isStronglyUpperConePreserving_sumLex hA hf

/-- Binary `upperCone` formulation of strong upper cone preservation on `A ⊕ₗ C`: for any strictly
monotone `f : A ⊕ₗ C → A ⊕ₗ C` (`A` an antichain, `C` a finite chain) and `a, b : A ⊕ₗ C` with
`f a ≠ f b`, `f '' upperCone {a, b} = upperCone {f a, f b}`. -/
theorem strictMono_image_upperCone_pair_ordinalSum {A C : Type*} [PartialOrder A]
    (hA : IsAntichain (· ≤ ·) (Set.univ : Set A)) [LinearOrder C] [Finite C]
    {f : A ⊕ₗ C → A ⊕ₗ C} (hf : StrictMono f) {a b : A ⊕ₗ C} (hab : f a ≠ f b) :
    f '' upperCone {a, b} = upperCone {f a, f b} := by
  rw [upperCone_def, upperCone_def]
  exact (strictMono_isStronglyUpperConePreserving_ordinalSum hA hf).image_upperBounds_pair hab

end OrdinalSums

/-! ### Example 5.2: Concrete ordinal sums (`Fig. 2(a), (b), (c)`) -/

section Fig2Examples

/-- Ordinal sum of a two-element antichain below a one-element chain (`Order.DiscreteAntichain
(Fin 2) ⊕ₗ Fin 1`). -/
abbrev Fig2aPoset : Type :=
  Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 1

/-- Ordinal sum of a two-element antichain below a two-element chain (`Order.DiscreteAntichain
(Fin 2) ⊕ₗ Fin 2`). -/
abbrev Fig2bPoset : Type :=
  Order.DiscreteAntichain (Fin 2) ⊕ₗ Fin 2

/-- Ordinal sum of a countably infinite antichain below a four-element chain
(`Order.DiscreteAntichain ℕ ⊕ₗ Fin 4`). -/
abbrev Fig2cPoset : Type :=
  Order.DiscreteAntichain ℕ ⊕ₗ Fin 4

/-- Every strictly monotone self-map on `Fig2aPoset` is strongly upper cone preserving. -/
theorem fig2a_strictMono_isStronglyUpperConePreserving {f : Fig2aPoset → Fig2aPoset}
    (hf : StrictMono f) :
    IsStronglyUpperConePreserving f :=
  strictMono_isStronglyUpperConePreserving_ordinalSum
    (Order.DiscreteAntichain.isAntichain_subset Set.univ) hf

/-- Every strictly monotone self-map on `Fig2bPoset` is strongly upper cone preserving. -/
theorem fig2b_strictMono_isStronglyUpperConePreserving {f : Fig2bPoset → Fig2bPoset}
    (hf : StrictMono f) :
    IsStronglyUpperConePreserving f :=
  strictMono_isStronglyUpperConePreserving_ordinalSum
    (Order.DiscreteAntichain.isAntichain_subset Set.univ) hf

/-- Every strictly monotone self-map on `Fig2cPoset` is strongly upper cone preserving. -/
theorem fig2c_strictMono_isStronglyUpperConePreserving {f : Fig2cPoset → Fig2cPoset}
    (hf : StrictMono f) :
    IsStronglyUpperConePreserving f :=
  strictMono_isStronglyUpperConePreserving_ordinalSum
    (Order.DiscreteAntichain.isAntichain_subset Set.univ) hf

/-- Concrete non-identity self-map on `Fig2cPoset` swapping `0` and `1` in the antichain summand
`Order.DiscreteAntichain ℕ` and fixing all remaining antichain elements as well as the `Fin 4`
chain pointwise. -/
def fig2cSwap (x : Fig2cPoset) : Fig2cPoset :=
  match ofLex x with
  | Sum.inl a =>
    Sum.inlₗ (Order.DiscreteAntichain.ofVal
      (match a.val with
      | 0 => 1
      | 1 => 0
      | n + 2 => n + 2))
  | Sum.inr c => Sum.inrₗ c

/-- Definitional unfolding of `fig2cSwap`. -/
theorem fig2cSwap_def (x : Fig2cPoset) :
    fig2cSwap x =
      match ofLex x with
      | Sum.inl a =>
        Sum.inlₗ (Order.DiscreteAntichain.ofVal
          (match a.val with
          | 0 => 1
          | 1 => 0
          | n + 2 => n + 2))
      | Sum.inr c => Sum.inrₗ c := by
  rfl

@[simp, grind =]
theorem fig2cSwap_inl_zero :
    fig2cSwap (Sum.inlₗ (Order.DiscreteAntichain.ofVal 0)) =
      Sum.inlₗ (Order.DiscreteAntichain.ofVal 1) := by
  rfl

@[simp, grind =]
theorem fig2cSwap_inl_one :
    fig2cSwap (Sum.inlₗ (Order.DiscreteAntichain.ofVal 1)) =
      Sum.inlₗ (Order.DiscreteAntichain.ofVal 0) := by
  rfl

@[simp, grind =]
theorem fig2cSwap_inl_add_two (n : ℕ) :
    fig2cSwap (Sum.inlₗ (Order.DiscreteAntichain.ofVal (n + 2))) =
      Sum.inlₗ (Order.DiscreteAntichain.ofVal (n + 2)) := by
  rfl

@[simp, grind =]
theorem fig2cSwap_inr (c : Fin 4) :
    fig2cSwap (Sum.inrₗ c) = Sum.inrₗ c := by
  rfl

/-- `fig2cSwap` is strictly monotone on `Fig2cPoset`. -/
theorem strictMono_fig2cSwap : StrictMono fig2cSwap := by
  intro x y hxy
  rcases hx : ofLex x with a₁ | c₁ <;> rcases hy : ofLex y with a₂ | c₂ <;>
    have hx' : x = toLex _ := (toLex_ofLex x).symm.trans (congrArg toLex hx) <;>
    have hy' : y = toLex _ := (toLex_ofLex y).symm.trans (congrArg toLex hy) <;>
    rw [hx', hy'] at hxy ⊢
  · exact False.elim (Order.DiscreteAntichain.not_lt a₁ a₂ (Sum.Lex.inl_lt_inl_iff.mp hxy))
  · rw [fig2cSwap_def, fig2cSwap_inr]
    exact Sum.Lex.inl_lt_inr _ c₂
  · exact False.elim (Sum.Lex.not_inr_lt_inl hxy)
  · rw [fig2cSwap_inr, fig2cSwap_inr]
    exact hxy

/-- `fig2cSwap` is not the identity map on `Fig2cPoset`. -/
theorem fig2cSwap_ne_id : fig2cSwap ≠ id := by
  intro h
  have h0 := congrArg (fun f ↦ f (Sum.inlₗ (Order.DiscreteAntichain.ofVal 0))) h
  rw [fig2cSwap_inl_zero, id_eq] at h0
  have hinl : Order.DiscreteAntichain.ofVal (1 : ℕ) = Order.DiscreteAntichain.ofVal 0 :=
    Sum.inl_injective (ofLex.injective h0)
  have hval : (1 : ℕ) = 0 := congrArg Order.DiscreteAntichain.val hinl
  omega

/-- `fig2cSwap` is strongly upper cone preserving on `Fig2cPoset`. -/
theorem isStronglyUpperConePreserving_fig2cSwap :
    IsStronglyUpperConePreserving fig2cSwap :=
  fig2c_strictMono_isStronglyUpperConePreserving strictMono_fig2cSwap

end Fig2Examples

/-! ### Theorem 5.4: Strongly monotone kernels and $S$-equivalence quotients -/

section SEquivalenceQuotients

open PaperLib

/-- The kernel `Setoid.ker f` of any strongly monotone self-map `f : P → P` on a poset `P` is an
$S$-equivalence on `P`. -/
theorem isStronglyMonotone_ker_isSEquivalence {P : Type*} [PartialOrder P] {f : P → P}
    (hf : IsStronglyMonotone f) :
    Order.IsSEquivalence (Setoid.ker f) :=
  hf.isSEquivalence_ker

/-- For any $S$-equivalence `Θ` on a poset `P`, equipping `Order.SEquivQuotient Θ` with its
partial order `Order.SEquivQuotient.instPartialOrder Θ`, the canonical projection
`Order.SEquivQuotient.mk Θ` is strongly monotone and satisfies
`mk Θ a ≤ mk Θ b ↔ ∃ a' b', Θ a a' ∧ Θ b b' ∧ a' ≤ b'`. -/
theorem sEquivQuotient_order_and_stronglyMonotone_mk {P : Type*} [PartialOrder P]
    (Θ : Setoid P) [Order.IsSEquivalence Θ] :
    IsStronglyMonotone (Order.SEquivQuotient.mk Θ) ∧
      ∀ a b : P, Order.SEquivQuotient.mk Θ a ≤ Order.SEquivQuotient.mk Θ b ↔
        ∃ a' b' : P, Θ a a' ∧ Θ b b' ∧ a' ≤ b' := by
  rw [@isStronglyMonotone_iff P (Order.SEquivQuotient Θ) _
    (Order.SEquivQuotient.instPartialOrder Θ).toPreorder]
  refine ⟨⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩, fun a b ↦ Order.SEquivQuotient.mk_le_mk_iff⟩
  · exact (Order.SEquivQuotient.stronglyMonotone_mk Θ).map_le hab
  · exact (Order.SEquivQuotient.stronglyMonotone_mk Θ).exists_le hab

/-- Joint statement on a poset `P`: for any strongly monotone self-map `f : P → P` and any
$S$-equivalence `Θ` on `P`, `Setoid.ker f` is an $S$-equivalence and `Order.SEquivQuotient.mk Θ`
into the quotient poset `Order.SEquivQuotient Θ` is strongly monotone. -/
theorem sEquivalence_ker_and_quotient {P : Type*} [PartialOrder P] (f : P → P)
    (hf : IsStronglyMonotone f) (Θ : Setoid P) [Order.IsSEquivalence Θ] :
    Order.IsSEquivalence (Setoid.ker f) ∧ IsStronglyMonotone (Order.SEquivQuotient.mk Θ) :=
  ⟨isStronglyMonotone_ker_isSEquivalence hf,
    (sEquivQuotient_order_and_stronglyMonotone_mk Θ).1⟩

end SEquivalenceQuotients

/-! ### Example 5.5: Six-element double-diamond quotient (`Fig. 3`) -/

section Fig3Example

open PaperLib

private lemma fig3Map_rank (x : Fig3El) : (fig3Map x).rank = x.rank := by
  cases x <;>
    simp only [fig3Map_zero, fig3Map_a, fig3Map_b, fig3Map_c, fig3Map_d, fig3Map_one,
      Fig3El.rank_zero, Fig3El.rank_a, Fig3El.rank_b, Fig3El.rank_c, Fig3El.rank_d,
      Fig3El.rank_one]

private lemma fig3Map_idem (x : Fig3El) : fig3Map (fig3Map x) = fig3Map x := by
  cases x <;>
    simp only [fig3Map_zero, fig3Map_a, fig3Map_b, fig3Map_c, fig3Map_d, fig3Map_one]

private lemma fig3Map_eq_iff_rank_eq {x y : Fig3El} :
    fig3Map x = fig3Map y ↔ x.rank = y.rank := by
  cases x <;> cases y <;>
    simp only [fig3Map_zero, fig3Map_a, fig3Map_b, fig3Map_c, fig3Map_d, fig3Map_one,
      Fig3El.rank_zero, Fig3El.rank_a, Fig3El.rank_b, Fig3El.rank_c, Fig3El.rank_d,
      Fig3El.rank_one, reduceCtorEq] <;>
    decide

/-- The endomap `fig3Map` on `Fig3El` is strongly monotone. -/
theorem isStronglyMonotone_fig3Map : IsStronglyMonotone fig3Map := by
  rw [isStronglyMonotone_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ⟨fig3Map x, fig3Map y, fig3Map_idem x, fig3Map_idem y,
    hxy⟩⟩
  rcases Fig3El.le_iff.mp hxy with rfl | hlt
  · exact le_rfl
  · refine Fig3El.le_iff.mpr (Or.inr ?_)
    rwa [fig3Map_rank, fig3Map_rank]

/-- The kernel `Setoid.ker fig3Map` is an $S$-equivalence on `Fig3El`. -/
theorem isSEquivalence_ker_fig3Map : Order.IsSEquivalence (Setoid.ker fig3Map) :=
  isStronglyMonotone_ker_isSEquivalence isStronglyMonotone_fig3Map

/-- Typeclass instance registering `Order.IsSEquivalence (Setoid.ker fig3Map)` so that
`Order.SEquivQuotient (Setoid.ker fig3Map)` inherits its canonical `PartialOrder`. -/
instance instIsSEquivalenceKerFig3Map : Order.IsSEquivalence (Setoid.ker fig3Map) :=
  isSEquivalence_ker_fig3Map

/-- Explicit block decomposition of `Setoid.ker fig3Map` into
`{zero}² ∪ {a, b}² ∪ {c, d}² ∪ {one}²`. -/
theorem ker_fig3Map_iff {x y : Fig3El} :
    Setoid.ker fig3Map x y ↔
      (x = .zero ∧ y = .zero) ∨
      ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
      ((x = .c ∨ x = .d) ∧ (y = .c ∨ y = .d)) ∨
      (x = .one ∧ y = .one) := by
  rw [Setoid.ker_def, fig3Map_eq_iff_rank_eq]
  cases x <;> cases y <;>
    simp only [Fig3El.rank_zero, Fig3El.rank_a, Fig3El.rank_b, Fig3El.rank_c, Fig3El.rank_d,
      Fig3El.rank_one, reduceCtorEq, or_self, or_true, true_or, and_self] <;>
    decide

/-- In `Order.SEquivQuotient (Setoid.ker fig3Map)`, `a` and `b` represent the same equivalence
class. -/
theorem fig3Quotient_mk_a_eq_mk_b :
    Order.SEquivQuotient.mk (Setoid.ker fig3Map) .a =
      Order.SEquivQuotient.mk (Setoid.ker fig3Map) .b := by
  rw [Order.SEquivQuotient.mk_eq_iff, Setoid.ker_def, fig3Map_a, fig3Map_b]

/-- In `Order.SEquivQuotient (Setoid.ker fig3Map)`, `c` and `d` represent the same equivalence
class. -/
theorem fig3Quotient_mk_c_eq_mk_d :
    Order.SEquivQuotient.mk (Setoid.ker fig3Map) .c =
      Order.SEquivQuotient.mk (Setoid.ker fig3Map) .d := by
  rw [Order.SEquivQuotient.mk_eq_iff, Setoid.ker_def, fig3Map_c, fig3Map_d]

/-- Order isomorphism between the quotient poset `Order.SEquivQuotient (Setoid.ker fig3Map)` and
the four-element chain `Fin 4`, sending `[zero] ↦ 0`, `[a] = [b] ↦ 1`, `[c] = [d] ↦ 2`, and
`[one] ↦ 3`. -/
def fig3QuotientOrderIsoFin4 :
    Order.SEquivQuotient (Setoid.ker fig3Map) ≃o Fin 4 where
  toFun q :=
    Quotient.lift
      (fun x : Fig3El ↦
        ⟨x.rank, by
          cases x <;>
            simp only [Fig3El.rank_zero, Fig3El.rank_a, Fig3El.rank_b, Fig3El.rank_c,
              Fig3El.rank_d, Fig3El.rank_one] <;>
            omega⟩)
      (fun x y h ↦ by
        apply Fin.ext
        cases x <;> cases y <;>
          simp only [Setoid.ker_def, fig3Map_zero, fig3Map_a, fig3Map_b, fig3Map_c, fig3Map_d,
            fig3Map_one, reduceCtorEq] at h <;>
          simp only [Fig3El.rank_zero, Fig3El.rank_a, Fig3El.rank_b, Fig3El.rank_c,
            Fig3El.rank_d, Fig3El.rank_one])
      (Order.SEquivQuotient.orderIsoQuotient (Setoid.ker fig3Map) q)
  invFun
    | ⟨0, _⟩ => Order.SEquivQuotient.mk (Setoid.ker fig3Map) .zero
    | ⟨1, _⟩ => Order.SEquivQuotient.mk (Setoid.ker fig3Map) .a
    | ⟨2, _⟩ => Order.SEquivQuotient.mk (Setoid.ker fig3Map) .c
    | ⟨3, _⟩ => Order.SEquivQuotient.mk (Setoid.ker fig3Map) .one
  left_inv q := by
    induction q using Order.SEquivQuotient.ind with | h x =>
    dsimp only
    rw [Order.SEquivQuotient.orderIsoQuotient_apply_mk, Quotient.lift_mk]
    cases x with
    | zero => exact rfl
    | a => exact rfl
    | b => exact fig3Quotient_mk_a_eq_mk_b
    | c => exact rfl
    | d => exact fig3Quotient_mk_c_eq_mk_d
    | one => exact rfl
  right_inv
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => by
      dsimp only
      rw [Order.SEquivQuotient.orderIsoQuotient_apply_mk, Quotient.lift_mk]
      ext
      simp only [Fig3El.rank_zero, Fig3El.rank_a, Fig3El.rank_c, Fig3El.rank_one]
    | ⟨_ + 4, hn⟩ => absurd hn (by omega)
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Order.SEquivQuotient.ind with | h x =>
    induction q₂ using Order.SEquivQuotient.ind with | h y =>
    dsimp only [Equiv.coe_fn_mk]
    rw [Order.SEquivQuotient.orderIsoQuotient_apply_mk,
      Order.SEquivQuotient.orderIsoQuotient_apply_mk, Quotient.lift_mk, Quotient.lift_mk,
      Fin.le_iff_val_le_val, Order.SEquivQuotient.mk_le_mk_iff]
    dsimp only
    constructor
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact ⟨x, y, (Setoid.ker fig3Map).refl' x, (Setoid.ker fig3Map).refl' y,
          Fig3El.le_iff.mpr (Or.inr hlt)⟩
      · refine ⟨y, y, ?_, (Setoid.ker fig3Map).refl' y, le_rfl⟩
        rw [Setoid.ker_def, fig3Map_eq_iff_rank_eq]
        exact heq
    · rintro ⟨a', b', ha', hb', hab'⟩
      have hxa : x.rank = a'.rank := fig3Map_eq_iff_rank_eq.mp ha'
      have hyb : y.rank = b'.rank := fig3Map_eq_iff_rank_eq.mp hb'
      rw [hxa, hyb]
      rcases Fig3El.le_iff.mp hab' with rfl | hlt
      · exact le_rfl
      · exact hlt.le

/-- Evaluation formula for `fig3QuotientOrderIsoFin4` on canonical quotient classes via layer
rank: `(fig3QuotientOrderIsoFin4 (mk (Setoid.ker fig3Map) x)).val = x.rank`. -/
theorem val_fig3QuotientOrderIsoFin4_mk (x : Fig3El) :
    (fig3QuotientOrderIsoFin4 (Order.SEquivQuotient.mk (Setoid.ker fig3Map) x)).val = x.rank := by
  dsimp only [fig3QuotientOrderIsoFin4, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  rw [Order.SEquivQuotient.orderIsoQuotient_apply_mk, Quotient.lift_mk]

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_mk_zero :
    fig3QuotientOrderIsoFin4 (Order.SEquivQuotient.mk (Setoid.ker fig3Map) .zero) = 0 :=
  Fin.ext ((val_fig3QuotientOrderIsoFin4_mk .zero).trans Fig3El.rank_zero)

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_mk_a :
    fig3QuotientOrderIsoFin4 (Order.SEquivQuotient.mk (Setoid.ker fig3Map) .a) = 1 :=
  Fin.ext ((val_fig3QuotientOrderIsoFin4_mk .a).trans Fig3El.rank_a)

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_mk_b :
    fig3QuotientOrderIsoFin4 (Order.SEquivQuotient.mk (Setoid.ker fig3Map) .b) = 1 := by
  rw [← fig3Quotient_mk_a_eq_mk_b, fig3QuotientOrderIsoFin4_mk_a]

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_mk_c :
    fig3QuotientOrderIsoFin4 (Order.SEquivQuotient.mk (Setoid.ker fig3Map) .c) = 2 :=
  Fin.ext ((val_fig3QuotientOrderIsoFin4_mk .c).trans Fig3El.rank_c)

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_mk_d :
    fig3QuotientOrderIsoFin4 (Order.SEquivQuotient.mk (Setoid.ker fig3Map) .d) = 2 := by
  rw [← fig3Quotient_mk_c_eq_mk_d, fig3QuotientOrderIsoFin4_mk_c]

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_mk_one :
    fig3QuotientOrderIsoFin4 (Order.SEquivQuotient.mk (Setoid.ker fig3Map) .one) = 3 :=
  Fin.ext ((val_fig3QuotientOrderIsoFin4_mk .one).trans Fig3El.rank_one)

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_symm_zero :
    fig3QuotientOrderIsoFin4.symm 0 = Order.SEquivQuotient.mk (Setoid.ker fig3Map) .zero :=
  fig3QuotientOrderIsoFin4.symm_apply_eq.mpr fig3QuotientOrderIsoFin4_mk_zero.symm

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_symm_one :
    fig3QuotientOrderIsoFin4.symm 1 = Order.SEquivQuotient.mk (Setoid.ker fig3Map) .a :=
  fig3QuotientOrderIsoFin4.symm_apply_eq.mpr fig3QuotientOrderIsoFin4_mk_a.symm

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_symm_two :
    fig3QuotientOrderIsoFin4.symm 2 = Order.SEquivQuotient.mk (Setoid.ker fig3Map) .c :=
  fig3QuotientOrderIsoFin4.symm_apply_eq.mpr fig3QuotientOrderIsoFin4_mk_c.symm

@[simp, grind =]
theorem fig3QuotientOrderIsoFin4_symm_three :
    fig3QuotientOrderIsoFin4.symm 3 = Order.SEquivQuotient.mk (Setoid.ker fig3Map) .one :=
  fig3QuotientOrderIsoFin4.symm_apply_eq.mpr fig3QuotientOrderIsoFin4_mk_one.symm

/-- Carrier exhaustion of `Order.SEquivQuotient (Setoid.ker fig3Map)` by the four classes
`[zero]`, `[a]`, `[c]`, and `[one]`. -/
theorem fig3Quotient_univ_eq :
    (Set.univ : Set (Order.SEquivQuotient (Setoid.ker fig3Map))) =
      {Order.SEquivQuotient.mk (Setoid.ker fig3Map) .zero,
        Order.SEquivQuotient.mk (Setoid.ker fig3Map) .a,
        Order.SEquivQuotient.mk (Setoid.ker fig3Map) .c,
        Order.SEquivQuotient.mk (Setoid.ker fig3Map) .one} := by
  ext q
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  induction q using Order.SEquivQuotient.ind with | h x =>
  cases x with
  | zero => exact Or.inl rfl
  | a => exact Or.inr (Or.inl rfl)
  | b => exact Or.inr (Or.inl fig3Quotient_mk_a_eq_mk_b.symm)
  | c => exact Or.inr (Or.inr (Or.inl rfl))
  | d => exact Or.inr (Or.inr (Or.inl fig3Quotient_mk_c_eq_mk_d.symm))
  | one => exact Or.inr (Or.inr (Or.inr rfl))

/-- Strict chain ordering `[zero] < [a] < [c] < [one]` in
`Order.SEquivQuotient (Setoid.ker fig3Map)`. -/
theorem fig3Quotient_strict_chain :
    Order.SEquivQuotient.mk (Setoid.ker fig3Map) Fig3El.zero <
      Order.SEquivQuotient.mk (Setoid.ker fig3Map) Fig3El.a ∧
    Order.SEquivQuotient.mk (Setoid.ker fig3Map) Fig3El.a <
      Order.SEquivQuotient.mk (Setoid.ker fig3Map) Fig3El.c ∧
    Order.SEquivQuotient.mk (Setoid.ker fig3Map) Fig3El.c <
      Order.SEquivQuotient.mk (Setoid.ker fig3Map) Fig3El.one := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [← fig3QuotientOrderIsoFin4.lt_iff_lt]
      simp only [fig3QuotientOrderIsoFin4_mk_zero, fig3QuotientOrderIsoFin4_mk_a,
        fig3QuotientOrderIsoFin4_mk_c, fig3QuotientOrderIsoFin4_mk_one]
      decide

end Fig3Example

end Papers.arxiv_2102_13109
