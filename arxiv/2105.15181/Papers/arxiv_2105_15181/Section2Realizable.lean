module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hothem, "Extending higher Bruhat
   orders to non-longest words in $S_n$", arXiv:2105.15181, https://arxiv.org/abs/2105.15181.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15181.Section2
public import Mathlib.Data.List.TFAE

/-!
# Realizable Sets, Convexity, and Ziegler's Order Characterization (§2.3–2.5)

Formalization of the remaining §2 results of Daniel Hothem, *Extending Higher Bruhat Orders to
non-longest words in $S_n$* (`arXiv:2105.15181v1`, `MSthm.tex`),
building on `Papers.arxiv_2105_15181.Section2`:

* **Order-reversing involution (`DGH:rmk:rRev`)**: `rRev_mk`, `rRev_invSetQ`, `rRev_le_rRev_iff`,
  and `rRevOrderIsoDual`.
* **Realizable complements (`DGH:rmk:comp`)**: `complRealizableSet`,
  `isRealizable_sdiff_and_packets`, and `complRealizableSet_le_compl_iff`.
* **Subset packet partitions (`DGH:lem:ABpart`)**: all seven true subset-partition identities
  for `IsRealizable V m A`, `IsRealizable V m B`, `A ⊆ B`, plus the repaired partition of `A_∅`.
* **Ziegler convexity (`DGH:lem:Zreal`)**: `IsTripleConvex`, `isTripleConvex_iff_realizable`, and
  `invSet_convex_and_realizable`.
* **Ziegler's isomorphism (`DGH:thm:Zieg`)**: `emptyRealizableSet`, `univRealizableSet`,
  extrema bounds for all `m`, and `ziegler_isomorphism_theorem`.
* **Admissibility & prefix/inversion equivalences (`DGH:lem:AdmPre`, `DGH:lem:Zequiv`,
  `DGH:cor:Zequiv`, `DGH:lem:SSrel`)**: `admissible_iff_prefixes_realizable`, `realizable_tfae`,
  `exists_elemEquiv_prefix_of_invSet`, and `singleStepLE_tfae`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

* `DGH:lem:ABpart` (`MSthm.tex:565`): the printed identity `A_∅ = A_∅ ∩ B_∅` is false when
  `A ⊂ B` (for instance `A = ∅`, `B = P_{123}`); the true identity is the four-way partition
  `A_∅ = (A_∅ ∩ B_p) ∪ (A_∅ ∩ B_s) ∪ (A_∅ ∩ B_∅) ∪ (A_∅ ∩ B_F)`.
* `DGH:lem:Zequiv` (`MSthm.tex:641`): condition `(3)` (`∃ ρ ∈ A(n, k), J_s ⊆ Inv(ρ) ∧
  J_p ⊆ Inv(ρ)^c`) does not imply `(1)` or `(2)` unless `J` is realizable (`V = Fin 3`,
  `k = 2`, `J = {{0, 1}, {1, 2}}` has `J_s = J_p = ∅` while `J` is non-realizable).
  `realizable_tfae` uses the repaired packet-separation form for `(3)`, and
  `zequiv_partthree_counterexample` records the failure of the literal statement.
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat

/-! ### Complements of Realizable Sets (`DGH:rmk:comp`) and Reversal (`DGH:rmk:rRev`) -/

section ReversalAndComplements

variable {α : Type*} [LinearOrder α]

/-- Complement of a realizable `m`-set `U` inside `V.powersetCard m`. -/
@[expose] def complRealizableSet {V : Finset α} {m : ℕ} (U : RealizableSet V m) :
    RealizableSet V m :=
  ⟨V.powersetCard m \ U.1, Finset.sdiff_subset, isRealizable_sdiff_iff.mpr U.2.2⟩

theorem complRealizableSet_def {V : Finset α} {m : ℕ} (U : RealizableSet V m) :
    complRealizableSet U = ⟨V.powersetCard m \ U.1, Finset.sdiff_subset,
      isRealizable_sdiff_iff.mpr U.2.2⟩ := rfl

@[simp] theorem coe_complRealizableSet {V : Finset α} {m : ℕ} (U : RealizableSet V m) :
    (complRealizableSet U).1 = V.powersetCard m \ U.1 := rfl

@[simp] theorem complRealizableSet_compl {V : Finset α} {m : ℕ} (U : RealizableSet V m) :
    complRealizableSet (complRealizableSet U) = U :=
  Subtype.ext (Finset.sdiff_sdiff_eq_self U.2.1)

/-- Realizable complement theorem (`DGH:rmk:comp`): `V.powersetCard m \ J` is realizable iff
`J` is realizable, and taking complements swaps `(prefixPackets, suffixPackets)` and
`(fullPackets, emptyPackets)`. (Note: `MSthm.tex:550` misprints `(J^c)_s` twice where
`(J^c)_p = J_s`.) -/
theorem isRealizable_sdiff_and_packets (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    (IsRealizable V m (V.powersetCard m \ J) ↔ IsRealizable V m J) ∧
      prefixPackets V m (V.powersetCard m \ J) = suffixPackets V m J ∧
      suffixPackets V m (V.powersetCard m \ J) = prefixPackets V m J ∧
      fullPackets V m (V.powersetCard m \ J) = emptyPackets V m J ∧
      emptyPackets V m (V.powersetCard m \ J) = fullPackets V m J :=
  ⟨isRealizable_sdiff_iff, prefixPackets_sdiff, suffixPackets_sdiff,
    fullPackets_sdiff, emptyPackets_sdiff⟩

private lemma singleStepCov_compl {V : Finset α} {m : ℕ} {U₁ U₂ : RealizableSet V m}
    (h : SingleStepCov U₁ U₂) :
    SingleStepCov (complRealizableSet U₂) (complRealizableSet U₁) := by
  have hle2 : U₂.1.card ≤ (V.powersetCard m).card := Finset.card_le_card U₂.2.1
  have hcard : U₂.1.card = U₁.1.card + 1 := h.2
  refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl h.1, ?_⟩
  rw [coe_complRealizableSet, coe_complRealizableSet,
    Finset.card_sdiff_of_subset U₁.2.1, Finset.card_sdiff_of_subset U₂.2.1]
  omega

private lemma singleStepLE_compl {V : Finset α} {m : ℕ} {U₁ U₂ : RealizableSet V m}
    (h : SingleStepLE U₁ U₂) :
    SingleStepLE (complRealizableSet U₂) (complRealizableSet U₁) := by
  induction h with
  | refl => exact singleStepLE_refl _
  | tail _ hstep ih => exact Relation.ReflTransGen.head (singleStepCov_compl hstep) ih

/-- Complementing realizable sets reverses the single-step inclusion order. -/
theorem complRealizableSet_le_compl_iff {V : Finset α} {m : ℕ} (U₁ U₂ : RealizableSet V m) :
    complRealizableSet U₁ ≤ complRealizableSet U₂ ↔ U₂ ≤ U₁ :=
  ⟨fun h ↦ by
    simpa [complRealizableSet_compl] using
      singleStepLE_compl (U₁ := complRealizableSet U₁) (U₂ := complRealizableSet U₂) h,
   singleStepLE_compl⟩

/-- Strict order-reversing property of `complRealizableSet`. -/
theorem complRealizableSet_lt_compl_iff {V : Finset α} {m : ℕ} (U₁ U₂ : RealizableSet V m) :
    complRealizableSet U₁ < complRealizableSet U₂ ↔ U₂ < U₁ := by
  simp only [lt_iff_le_not_ge, complRealizableSet_le_compl_iff]

/-- Reversal preserves elementary equivalence for `1 ≤ k`, via `invSet_rev` and
`elemEquiv_iff_invSet_eq`. -/
theorem elemEquiv_rev_of_elemEquiv {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    {ρ₁ ρ₂ : AdmOrder V k} (h : ElemEquiv ρ₁ ρ₂) : ElemEquiv ρ₁.rev ρ₂.rev := by
  rw [elemEquiv_iff_invSet_eq hk, invSet_rev hk, invSet_rev hk, invSet_eq_of_elemEquiv h]

/-- Quotient reversal `rRev` applied to a class `[ρ]` (`1 ≤ k`). -/
theorem rRev_mk {V : Finset α} {k : ℕ} (hk : 1 ≤ k) (ρ : AdmOrder V k) :
    rRev (Quotient.mk (higherBruhatOrderSetoid V k) ρ) =
      Quotient.mk (higherBruhatOrderSetoid V k) ρ.rev :=
  invSetQ_injective hk <|
    (invSetQ_rRev hk (Quotient.mk (higherBruhatOrderSetoid V k) ρ)).trans <| by
      rw [invSetQ_mk, invSetQ_mk, invSet_rev hk]

/-- Inversion set of `rRev r` is the complement of `invSetQ r` in `V.powersetCard (k + 1)`. -/
theorem rRev_invSetQ {V : Finset α} {k : ℕ} (hk : 1 ≤ k) (r : HigherBruhatOrder V k) :
    invSetQ (rRev r) = V.powersetCard (k + 1) \ invSetQ r := invSetQ_rRev hk r

/-- `rRev` is an involution on `HigherBruhatOrder V k`. -/
theorem rRev_involutive {V : Finset α} {k : ℕ} (r : HigherBruhatOrder V k) :
    rRev (rRev r) = r := rRev_rRev r

/-- `zieglerOrderIso` intertwines `rRev` and `complRealizableSet`. -/
theorem zieglerOrderIso_rRev {V : Finset α} {k : ℕ} [NeZero k] (r : HigherBruhatOrder V k) :
    zieglerOrderIso (rRev r) = complRealizableSet (zieglerOrderIso r) :=
  Subtype.ext (by simp [rRev_invSetQ (Nat.pos_of_ne_zero (NeZero.ne k)) r])

/-- `rRev` reverses the Manin--Schechtman partial order on `HigherBruhatOrder V k`. -/
theorem rRev_le_rRev_iff {V : Finset α} {k : ℕ} [NeZero k] (r₁ r₂ : HigherBruhatOrder V k) :
    rRev r₁ ≤ rRev r₂ ↔ r₂ ≤ r₁ := by
  rw [← (zieglerOrderIso (V := V) (k := k)).le_iff_le, zieglerOrderIso_rRev,
    zieglerOrderIso_rRev, complRealizableSet_le_compl_iff,
    (zieglerOrderIso (V := V) (k := k)).le_iff_le]

/-- `rRev` strictly reverses the Manin--Schechtman order on `HigherBruhatOrder V k`. -/
theorem rRev_lt_rRev_iff {V : Finset α} {k : ℕ} [NeZero k] (r₁ r₂ : HigherBruhatOrder V k) :
    rRev r₁ < rRev r₂ ↔ r₂ < r₁ := by
  simp only [lt_iff_le_not_ge, rRev_le_rRev_iff]

@[simp] theorem rRev_rMin {V : Finset α} {k : ℕ} (hk : 1 ≤ k) : rRev (rMin V k) = rMax V k :=
  invSetQ_injective hk
    (by rw [invSetQ_rRev hk, invSetQ_rMin, invSetQ_rMax V hk, Finset.sdiff_empty])

@[simp] theorem rRev_rMax {V : Finset α} {k : ℕ} (hk : 1 ≤ k) : rRev (rMax V k) = rMin V k :=
  invSetQ_injective hk
    (by rw [invSetQ_rRev hk, invSetQ_rMax V hk, Finset.sdiff_self, invSetQ_rMin])

/-- `rRev` as an order isomorphism `HigherBruhatOrder V k ≃o (HigherBruhatOrder V k)ᵒᵈ`. -/
noncomputable def rRevOrderIsoDual (V : Finset α) (k : ℕ) [NeZero k] :
    HigherBruhatOrder V k ≃o (HigherBruhatOrder V k)ᵒᵈ where
  toFun r := OrderDual.toDual (rRev r)
  invFun r := rRev (OrderDual.ofDual r)
  left_inv := rRev_involutive
  right_inv r := by
    change OrderDual.toDual (rRev (rRev (OrderDual.ofDual r))) = r
    rw [rRev_involutive, OrderDual.toDual_ofDual]
  map_rel_iff' {a b} :=
    (@OrderDual.toDual_le_toDual (HigherBruhatOrder V k) _ (rRev a) (rRev b)).trans
      (rRev_le_rRev_iff b a)

end ReversalAndComplements

/-! ### Packet Partitions for Nested Realizable Sets (`DGH:lem:ABpart`) -/

section PacketPartitions

variable {α : Type*} [LinearOrder α]

/-- `B_∅ = B_∅ ∩ A_∅` whenever `A ⊆ B`. -/
theorem emptyPackets_eq_inter_of_subset {V : Finset α} {m : ℕ} {A B : Finset (Finset α)}
    (hAB : A ⊆ B) : emptyPackets V m B = emptyPackets V m B ∩ emptyPackets V m A :=
  (Finset.inter_eq_left.mpr (emptyPackets_subset_of_subset hAB)).symm

/-- `B_s = (B_s ∩ A_s) ∪ (B_s ∩ A_∅)` for realizable `A` with `A ⊆ B`. -/
theorem suffixPackets_eq_union_inter_of_subset {V : Finset α} {m : ℕ} {A B : Finset (Finset α)}
    (hA : IsRealizable V m A) (hAB : A ⊆ B) :
    suffixPackets V m B =
      (suffixPackets V m B ∩ suffixPackets V m A) ∪
        (suffixPackets V m B ∩ emptyPackets V m A) := by
  rw [← Finset.inter_union_distrib_left]
  exact (Finset.inter_eq_left.mpr (suffixPackets_subset_of_subset hA hAB)).symm

/-- `B_p = (B_p ∩ A_p) ∪ (B_p ∩ A_∅)` for realizable `A` with `A ⊆ B`. -/
theorem prefixPackets_eq_union_inter_of_subset {V : Finset α} {m : ℕ} {A B : Finset (Finset α)}
    (hA : IsRealizable V m A) (hAB : A ⊆ B) :
    prefixPackets V m B =
      (prefixPackets V m B ∩ prefixPackets V m A) ∪
        (prefixPackets V m B ∩ emptyPackets V m A) := by
  rw [← Finset.inter_union_distrib_left]
  exact (Finset.inter_eq_left.mpr (prefixPackets_subset_of_subset hA hAB)).symm

private lemma inter_packet_four_part {V : Finset α} {m : ℕ} {S C : Finset (Finset α)}
    (hS : S ⊆ V.powersetCard (m + 1)) (hC : IsRealizable V m C) :
    S = (S ∩ prefixPackets V m C) ∪ (S ∩ suffixPackets V m C) ∪
      (S ∩ emptyPackets V m C) ∪ (S ∩ fullPackets V m C) := by
  ext X; simp only [Finset.mem_union, Finset.mem_inter]
  refine ⟨fun hX ↦ ?_, by tauto⟩
  rcases packet_mem_cases hC (hS hX) with h1 | h2 | h3 | h4 <;> tauto

/-- `B_F = (B_F ∩ A_p) ∪ (B_F ∩ A_s) ∪ (B_F ∩ A_∅) ∪ (B_F ∩ A_F)` for realizable `A`. -/
theorem fullPackets_eq_four_part {V : Finset α} {m : ℕ} {A : Finset (Finset α)}
    (hA : IsRealizable V m A) (B : Finset (Finset α)) :
    fullPackets V m B =
      (fullPackets V m B ∩ prefixPackets V m A) ∪ (fullPackets V m B ∩ suffixPackets V m A) ∪
        (fullPackets V m B ∩ emptyPackets V m A) ∪ (fullPackets V m B ∩ fullPackets V m A) :=
  inter_packet_four_part fullPackets_subset hA

/-- `A_s = (A_s ∩ B_s) ∪ (A_s ∩ B_F)` for realizable `B` with `A ⊆ B`. -/
theorem suffixPackets_left_eq_union_inter_of_subset {V : Finset α} {m : ℕ}
    {A B : Finset (Finset α)} (hB : IsRealizable V m B) (hAB : A ⊆ B) :
    suffixPackets V m A =
      (suffixPackets V m A ∩ suffixPackets V m B) ∪
        (suffixPackets V m A ∩ fullPackets V m B) := by
  rw [← Finset.inter_union_distrib_left]
  exact (Finset.inter_eq_left.mpr (suffixPackets_subset_of_subset_right hB hAB)).symm

/-- `A_p = (A_p ∩ B_p) ∪ (A_p ∩ B_F)` for realizable `B` with `A ⊆ B`. -/
theorem prefixPackets_left_eq_union_inter_of_subset {V : Finset α} {m : ℕ}
    {A B : Finset (Finset α)} (hB : IsRealizable V m B) (hAB : A ⊆ B) :
    prefixPackets V m A =
      (prefixPackets V m A ∩ prefixPackets V m B) ∪
        (prefixPackets V m A ∩ fullPackets V m B) := by
  rw [← Finset.inter_union_distrib_left]
  exact (Finset.inter_eq_left.mpr (prefixPackets_subset_of_subset_right hB hAB)).symm

/-- `A_F = A_F ∩ B_F` whenever `A ⊆ B`. -/
theorem fullPackets_left_eq_inter_of_subset {V : Finset α} {m : ℕ} {A B : Finset (Finset α)}
    (hAB : A ⊆ B) : fullPackets V m A = fullPackets V m A ∩ fullPackets V m B :=
  (Finset.inter_eq_left.mpr (fullPackets_subset_of_subset hAB)).symm

/-- Corrected four-way partition of `A_∅` when `B` is realizable (replacing the mistaken
`A_∅ = A_∅ ∩ B_∅` of `MSthm.tex:565`). -/
theorem emptyPackets_left_eq_four_part {V : Finset α} {m : ℕ} (A : Finset (Finset α))
    {B : Finset (Finset α)} (hB : IsRealizable V m B) :
    emptyPackets V m A =
      (emptyPackets V m A ∩ prefixPackets V m B) ∪ (emptyPackets V m A ∩ suffixPackets V m B) ∪
        (emptyPackets V m A ∩ emptyPackets V m B) ∪ (emptyPackets V m A ∩ fullPackets V m B) :=
  inter_packet_four_part emptyPackets_subset hB

/-- Combined packet decomposition for nested realizable `m`-sets `A ⊆ B` (`DGH:lem:ABpart`,
`MSthm.tex:554-569`), giving all seven true printed identities together with the repaired
four-way partition of `A_∅`. -/
theorem packet_partitions_of_subset {V : Finset α} {m : ℕ} {A B : Finset (Finset α)}
    (hA : IsRealizable V m A) (hB : IsRealizable V m B) (hAB : A ⊆ B) :
    emptyPackets V m B = emptyPackets V m B ∩ emptyPackets V m A ∧
    suffixPackets V m B =
      (suffixPackets V m B ∩ suffixPackets V m A) ∪ (suffixPackets V m B ∩ emptyPackets V m A) ∧
    prefixPackets V m B =
      (prefixPackets V m B ∩ prefixPackets V m A) ∪ (prefixPackets V m B ∩ emptyPackets V m A) ∧
    fullPackets V m B =
      (fullPackets V m B ∩ prefixPackets V m A) ∪ (fullPackets V m B ∩ suffixPackets V m A) ∪
        (fullPackets V m B ∩ emptyPackets V m A) ∪ (fullPackets V m B ∩ fullPackets V m A) ∧
    emptyPackets V m A =
      (emptyPackets V m A ∩ prefixPackets V m B) ∪ (emptyPackets V m A ∩ suffixPackets V m B) ∪
        (emptyPackets V m A ∩ emptyPackets V m B) ∪ (emptyPackets V m A ∩ fullPackets V m B) ∧
    suffixPackets V m A =
      (suffixPackets V m A ∩ suffixPackets V m B) ∪ (suffixPackets V m A ∩ fullPackets V m B) ∧
    prefixPackets V m A =
      (prefixPackets V m A ∩ prefixPackets V m B) ∪ (prefixPackets V m A ∩ fullPackets V m B) ∧
    fullPackets V m A = fullPackets V m A ∩ fullPackets V m B :=
  ⟨emptyPackets_eq_inter_of_subset hAB, suffixPackets_eq_union_inter_of_subset hA hAB,
   prefixPackets_eq_union_inter_of_subset hA hAB, fullPackets_eq_four_part hA B,
   emptyPackets_left_eq_four_part A hB, suffixPackets_left_eq_union_inter_of_subset hB hAB,
   prefixPackets_left_eq_union_inter_of_subset hB hAB, fullPackets_left_eq_inter_of_subset hAB⟩

end PacketPartitions

/-! ### Ziegler's Convexity Criterion (`DGH:lem:Zreal`) and Poset Isomorphism (`DGH:thm:Zieg`) -/

section ZieglerConvexityAndIsomorphism

variable {α : Type*} [LinearOrder α]

/-- Triple-convexity condition (`DGH:lem:Zreal`, `MSthm.tex:580`): for every `(m + 1)`-set
`K ⊆ V` and elements `j₁ < j₂ < j₃` in `K`, the intersection of `U` with
`{K \ {j₃}, K \ {j₂}, K \ {j₁}}` is neither `{K \ {j₃}, K \ {j₁}}` nor `{K \ {j₂}}`. -/
@[expose] def IsTripleConvex (V : Finset α) (m : ℕ) (U : Finset (Finset α)) : Prop :=
  ∀ K ∈ V.powersetCard (m + 1), ∀ ⦃j₁ j₂ j₃ : α⦄,
    j₁ ∈ K → j₂ ∈ K → j₃ ∈ K → j₁ < j₂ → j₂ < j₃ →
    ({K.erase j₃, K.erase j₂, K.erase j₁} : Finset (Finset α)) ∩ U ≠
      {K.erase j₃, K.erase j₁} ∧
    ({K.erase j₃, K.erase j₂, K.erase j₁} : Finset (Finset α)) ∩ U ≠ {K.erase j₂}

theorem isTripleConvex_def (V : Finset α) (m : ℕ) (U : Finset (Finset α)) :
    IsTripleConvex V m U ↔
      ∀ K ∈ V.powersetCard (m + 1), ∀ ⦃j₁ j₂ j₃ : α⦄,
        j₁ ∈ K → j₂ ∈ K → j₃ ∈ K → j₁ < j₂ → j₂ < j₃ →
        ({K.erase j₃, K.erase j₂, K.erase j₁} : Finset (Finset α)) ∩ U ≠
          {K.erase j₃, K.erase j₁} ∧
        ({K.erase j₃, K.erase j₂, K.erase j₁} : Finset (Finset α)) ∩ U ≠ {K.erase j₂} := Iff.rfl

private lemma erase_ne_erase_of_ne {K : Finset α} {x y : α} (hx : x ∈ K) (hxy : x ≠ y) :
    K.erase x ≠ K.erase y := fun h ↦
  (Finset.mem_erase.mp (h ▸ Finset.mem_erase.mpr ⟨hxy, hx⟩)).1 rfl

private lemma triple_inter_eq_pair_iff {A B C : Finset α} {U : Finset (Finset α)}
    (hAB : A ≠ B) (hBC : B ≠ C) :
    ({A, B, C} : Finset (Finset α)) ∩ U = {A, C} ↔ A ∈ U ∧ C ∈ U ∧ B ∉ U := by
  refine ⟨fun heq ↦ ⟨(Finset.mem_inter.mp (heq ▸ (by simp : A ∈ ({A, C} : Finset _)))).2,
      (Finset.mem_inter.mp (heq ▸ (by simp : C ∈ ({A, C} : Finset _)))).2, fun hB ↦ ?_⟩,
    fun ⟨hA, hC, hB⟩ ↦ ?_⟩
  · rcases Finset.mem_insert.mp (heq ▸ Finset.mem_inter.mpr ⟨by simp, hB⟩) with h1 | h2
    · exact hAB h1.symm
    · exact hBC (Finset.mem_singleton.mp h2)
  · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, _⟩ ↦ by rcases hx with rfl | rfl | rfl <;> tauto,
      fun hx ↦ by rcases hx with rfl | rfl <;> tauto⟩

private lemma triple_inter_eq_singleton_iff {A B C : Finset α} {U : Finset (Finset α)}
    (hAB : A ≠ B) (hBC : B ≠ C) :
    ({A, B, C} : Finset (Finset α)) ∩ U = {B} ↔ B ∈ U ∧ A ∉ U ∧ C ∉ U := by
  refine ⟨fun heq ↦ ⟨(Finset.mem_inter.mp (heq ▸ (by simp : B ∈ ({B} : Finset _)))).2,
      fun hA ↦ hAB (Finset.mem_singleton.mp (heq ▸ Finset.mem_inter.mpr ⟨by simp, hA⟩)),
      fun hC ↦ hBC.symm (Finset.mem_singleton.mp (heq ▸ Finset.mem_inter.mpr ⟨by simp, hC⟩))⟩,
    fun ⟨hB, hA, hC⟩ ↦ ?_⟩
  ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hx, _⟩ ↦ by rcases hx with rfl | rfl | rfl <;> tauto,
    fun h ↦ by subst h; exact ⟨Or.inr (Or.inl rfl), hB⟩⟩

/-- Ziegler's convexity characterization (`DGH:lem:Zreal`): `U` is realizable iff `U` and its
complement satisfy triple convexity. -/
theorem isTripleConvex_iff_realizable {V : Finset α} {m : ℕ} {U : Finset (Finset α)} :
    IsTripleConvex V m U ↔ IsRealizable V m U := by
  rw [isTripleConvex_def, isRealizable_iff_convex]
  refine ⟨fun htri K hK A B C hA hB hC hAB hBC ↦ ?_,
    fun hconv K hK j₁ j₂ j₃ hj₁ hj₂ hj₃ h12 h23 ↦ ?_⟩
  · have hKc : K.card = m + 1 := (Finset.mem_powersetCard.mp hK).2
    obtain ⟨j₃, hj₃, rfl⟩ := eq_erase_of_mem_packet hKc hA
    obtain ⟨j₂, hj₂, rfl⟩ := eq_erase_of_mem_packet hKc hB
    obtain ⟨j₁, hj₁, rfl⟩ := eq_erase_of_mem_packet hKc hC
    have h23 : j₂ < j₃ := (erase_lexLt_erase_iff hj₃ hj₂).mp hAB
    have h12 : j₁ < j₂ := (erase_lexLt_erase_iff hj₂ hj₁).mp hBC
    have hne1 := erase_ne_erase_of_ne hj₃ h23.ne'
    have hne2 := erase_ne_erase_of_ne hj₂ h12.ne'
    obtain ⟨h1, h2⟩ := htri K hK hj₁ hj₂ hj₃ h12 h23
    rw [ne_eq, triple_inter_eq_pair_iff hne1 hne2] at h1
    rw [ne_eq, triple_inter_eq_singleton_iff hne1 hne2] at h2
    refine ⟨fun ⟨hA', hC'⟩ ↦ ?_, fun hB' ↦ ?_⟩
    · by_contra hB'; exact h1 ⟨hA', hC', hB'⟩
    · by_contra hno; push Not at hno; exact h2 ⟨hB', hno.1, hno.2⟩
  · have hKc : K.card = m + 1 := (Finset.mem_powersetCard.mp hK).2
    have hne1 := erase_ne_erase_of_ne hj₃ h23.ne'
    have hne2 := erase_ne_erase_of_ne hj₂ h12.ne'
    obtain ⟨hc1, hc2⟩ := hconv K hK (mem_packet_erase hKc hj₃) (mem_packet_erase hKc hj₂)
      (mem_packet_erase hKc hj₁) ((erase_lexLt_erase_iff hj₃ hj₂).mpr h23)
      ((erase_lexLt_erase_iff hj₂ hj₁).mpr h12)
    rw [ne_eq, triple_inter_eq_pair_iff hne1 hne2, ne_eq,
      triple_inter_eq_singleton_iff hne1 hne2]
    exact ⟨fun ⟨ha, hc, hb⟩ ↦ hb (hc1 ⟨ha, hc⟩), fun ⟨hb, ha, hc⟩ ↦ (hc2 hb).elim ha hc⟩

@[simp] theorem isTripleConvex_sdiff_iff {V : Finset α} {m : ℕ} {U : Finset (Finset α)} :
    IsTripleConvex V m (V.powersetCard m \ U) ↔ IsTripleConvex V m U := by
  rw [isTripleConvex_iff_realizable, isTripleConvex_iff_realizable, isRealizable_sdiff_iff]

/-- Every inversion set `invSet ρ` of an admissible `k`-order satisfies the equivalent
convexity and realizability conditions of `DGH:lem:Zreal`. -/
theorem invSet_convex_and_realizable {V : Finset α} {k : ℕ} (ρ : AdmOrder V k) :
    (IsTripleConvex V (k + 1) (invSet ρ) ↔ IsRealizable V (k + 1) (invSet ρ)) ∧
      IsTripleConvex V (k + 1) (invSet ρ) ∧ IsRealizable V (k + 1) (invSet ρ) := by
  have hreal : IsRealizable V (k + 1) (invSet ρ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hemp : invSet ρ = ∅ := by
        ext X; simp only [mem_invSet_iff, Finset.notMem_empty, iff_false, not_and, not_exists]
        intro _ a ha b hb hab _
        rw [mem_packet, Finset.card_eq_zero] at ha hb
        exact isStrictTotalOrder_lexLt.irrefl ∅ (ha.2 ▸ hb.2 ▸ hab)
      exact hemp ▸ empty_isRealizable V 1
    · exact invSet_isRealizable hk ρ
  exact ⟨isTripleConvex_iff_realizable, isTripleConvex_iff_realizable.mpr hreal, hreal⟩

/-- The empty subset `∅` as an element of `RealizableSet V m`. -/
@[expose] def emptyRealizableSet (V : Finset α) (m : ℕ) : RealizableSet V m :=
  ⟨∅, Finset.empty_subset _, empty_isRealizable V m⟩

/-- The full subset `V.powersetCard m` as an element of `RealizableSet V m`. -/
@[expose] def univRealizableSet (V : Finset α) (m : ℕ) : RealizableSet V m :=
  ⟨V.powersetCard m, Finset.Subset.rfl, powersetCard_isRealizable V m⟩

@[simp] theorem coe_emptyRealizableSet (V : Finset α) (m : ℕ) :
    (emptyRealizableSet V m).1 = ∅ := rfl

@[simp] theorem coe_univRealizableSet (V : Finset α) (m : ℕ) :
    (univRealizableSet V m).1 = V.powersetCard m := rfl

@[simp] theorem zieglerOrderIso_rMin {V : Finset α} {k : ℕ} [NeZero k] :
    zieglerOrderIso (rMin V k) = emptyRealizableSet V (k + 1) :=
  Subtype.ext (by simp)

@[simp] theorem zieglerOrderIso_rMax {V : Finset α} {k : ℕ} [NeZero k] :
    zieglerOrderIso (rMax V k) = univRealizableSet V (k + 1) :=
  Subtype.ext (by
    rw [zieglerOrderIso_apply, invSetQ_rMax V (Nat.pos_of_ne_zero (NeZero.ne k)),
      coe_univRealizableSet])

/-- `∅` is the minimum element of `RealizableSet V m` for every `m : ℕ`. -/
theorem emptyRealizableSet_le {V : Finset α} {m : ℕ} (U : RealizableSet V m) :
    emptyRealizableSet V m ≤ U := by
  rcases m with _ | k
  · by_cases h0 : U.1 = ∅
    · exact le_of_eq (Subtype.ext h0.symm)
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hU : U.1 = {∅} := Finset.Subset.antisymm
        (fun y hy ↦ by simp [Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp (U.2.1 hy)).2])
        (Finset.singleton_subset_iff.mpr <|
          ((by simpa using (Finset.mem_powersetCard.mp (U.2.1 hx)).2 : x = ∅) ▸ hx))
      exact Relation.ReflTransGen.single ⟨Finset.empty_subset _, by simp [hU]⟩
  · obtain ⟨ρ, hpref⟩ := (isRealizable_iff_exists_admOrder_prefix (by omega) U.2.1).mp U.2.2
    exact singleStepLE_of_prefixes (Finset.empty_subset _) U.2.1 ρ
      (fun _ _ h ↦ by simp at h) hpref

/-- `V.powersetCard m` is the maximum element of `RealizableSet V m` for every `m : ℕ`. -/
theorem le_univRealizableSet {V : Finset α} {m : ℕ} (U : RealizableSet V m) :
    U ≤ univRealizableSet V m := by
  have hle := emptyRealizableSet_le (complRealizableSet U)
  rwa [show emptyRealizableSet V m = complRealizableSet (univRealizableSet V m) from
    Subtype.ext (by simp), complRealizableSet_le_compl_iff] at hle

/-- Uniqueness of the minimal realizable set `∅`. -/
theorem eq_emptyRealizableSet_of_le {V : Finset α} {m : ℕ} {U : RealizableSet V m}
    (h : U ≤ emptyRealizableSet V m) : U = emptyRealizableSet V m :=
  le_antisymm h (emptyRealizableSet_le U)

/-- Uniqueness of the maximal realizable set `V.powersetCard m`. -/
theorem eq_univRealizableSet_of_le {V : Finset α} {m : ℕ} {U : RealizableSet V m}
    (h : univRealizableSet V m ≤ U) : U = univRealizableSet V m :=
  le_antisymm (le_univRealizableSet U) h

/-- Ziegler's isomorphism theorem (`DGH:thm:Zieg`, `MSthm.tex:603-612`): `HigherBruhatOrder V k`
is order-isomorphic via `r ↦ invSetQ r` to `RealizableSet V (k + 1)` under single-step
inclusion, with unique minimum `∅` and unique maximum `V.powersetCard (k + 1)`. -/
theorem ziegler_isomorphism_theorem (V : Finset α) (k : ℕ) [NeZero k] :
    ∃ e : HigherBruhatOrder V k ≃o RealizableSet V (k + 1),
      (∀ r, (e r).1 = invSetQ r) ∧
      e (rMin V k) = emptyRealizableSet V (k + 1) ∧
      e (rMax V k) = univRealizableSet V (k + 1) ∧
      (∀ U : RealizableSet V (k + 1),
        emptyRealizableSet V (k + 1) ≤ U ∧
          (U ≤ emptyRealizableSet V (k + 1) → U = emptyRealizableSet V (k + 1)) ∧
        U ≤ univRealizableSet V (k + 1) ∧
          (univRealizableSet V (k + 1) ≤ U → U = univRealizableSet V (k + 1))) :=
  ⟨zieglerOrderIso, zieglerOrderIso_apply, zieglerOrderIso_rMin, zieglerOrderIso_rMax,
    fun U ↦ ⟨emptyRealizableSet_le U, eq_emptyRealizableSet_of_le,
      le_univRealizableSet U, eq_univRealizableSet_of_le⟩⟩

end ZieglerConvexityAndIsomorphism

/-! ### Prefix Characterizations (`DGH:lem:AdmPre`, `DGH:lem:Zequiv`, `DGH:cor:Zequiv`,
`DGH:lem:SSrel`) -/

section AdmissibilityAndPrefixEquiv

variable {α : Type*} [LinearOrder α]

private lemma tfae_three {P Q R : Prop} (h12 : P ↔ Q) (h13 : P ↔ R) : List.TFAE [P, Q, R] := by
  tfae_have 1 ↔ 2 := h12; tfae_have 1 ↔ 3 := h13; tfae_finish

private lemma isPrefixOf_take {β : Type*} [DecidableEq β] {S : Finset β}
    (ρ : FinsetOrder S) (i : ℕ) : ρ.IsPrefixOf (ρ.toList.take i).toFinset := by
  intro a b ha hbS hbnot
  obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
  obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp ((ρ.mem_toList_iff b).mpr hbS)
  rw [List.length_take] at hia
  have hlt : ia < ib := by
    by_contra hle; rw [not_lt] at hle
    exact hbnot (List.mem_toFinset.mpr (List.mem_iff_getElem.mpr
      ⟨ib, by rw [List.length_take]; omega, by simpa [List.getElem_take] using hbeq⟩))
  exact ⟨ia, ib, lt_of_lt_of_le hia (Nat.min_le_right _ _), hib, hlt,
    by simpa [List.getElem_take] using haeq, hbeq⟩

private lemma take_eq_of_isPrefixOf {β : Type*} [DecidableEq β] {S : Finset β}
    (ρ : FinsetOrder S) {J : Finset β} (hJsub : J ⊆ S) (hpref : ρ.IsPrefixOf J) :
    J = (ρ.toList.take J.card).toFinset ∧ J.card ≤ ρ.toList.length := by
  have hk_le : J.card ≤ ρ.toList.length := ρ.length_toList ▸ Finset.card_le_card hJsub
  refine ⟨(Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by
    rw [List.toFinset_card_of_nodup (ρ.nodup.sublist (List.take_sublist J.card _)),
      List.length_take, min_eq_left hk_le])).symm, hk_le⟩
  by_contra hxJ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  rw [List.length_take] at hi; rw [List.getElem_take] at hxJ
  have hiL : i < ρ.toList.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have hJ_sub : J ⊆ (ρ.toList.take i).toFinset := fun y hy ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp ((ρ.mem_toList_iff y).mpr (hJsub hy))
    obtain ⟨_, _, _, _, _, heqa, heqb⟩ :=
      hpref hy ((ρ.mem_toList_iff _).mp (List.getElem_mem hiL)) hxJ
    have := ρ.nodup.getElem_inj_iff.mp heqa; have := ρ.nodup.getElem_inj_iff.mp heqb
    exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr
      ⟨j, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩)
  have := Finset.card_le_card hJ_sub
  have := (List.toFinset_card_of_nodup (ρ.nodup.sublist (List.take_sublist i _))).le
  have := List.length_take (l := ρ.toList) (i := i); omega

/-- A subset `J ⊆ S` is a prefix of `ρ : FinsetOrder S` iff it equals `(ρ.toList.take i).toFinset`
for some `i ≤ ρ.toList.length`. -/
theorem isPrefixOf_iff_exists_take {β : Type*} [DecidableEq β] {S : Finset β}
    (ρ : FinsetOrder S) (J : Finset β) :
    (J ⊆ S ∧ ρ.IsPrefixOf J) ↔ ∃ i ≤ ρ.toList.length, J = (ρ.toList.take i).toFinset := by
  refine ⟨fun ⟨hJsub, hpref⟩ ↦ ⟨J.card, (take_eq_of_isPrefixOf ρ hJsub hpref).2,
      (take_eq_of_isPrefixOf ρ hJsub hpref).1⟩, fun ⟨i, _, heq⟩ ↦ ?_⟩
  subst heq
  exact ⟨fun _ hx ↦ (ρ.mem_toList_iff _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)),
    isPrefixOf_take ρ i⟩

/-- Equivalent characterization of `FinsetOrder.IsPrefixOf`: every `x ∈ J` precedes every
`y ∈ S \ J`. -/
theorem isPrefixOf_iff_forall_lt_sdiff {β : Type*} [DecidableEq β] {S : Finset β}
    (ρ : FinsetOrder S) {J : Finset β} :
    ρ.IsPrefixOf J ↔ ∀ x ∈ J, ∀ y ∈ S \ J, ρ.lt x y :=
  ⟨fun h _ hx _ hy ↦ h hx (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2,
    fun h _ _ ha hb hbJ ↦ h _ ha _ (Finset.mem_sdiff.mpr ⟨hb, hbJ⟩)⟩

/-- Admissibility via realizable prefixes (`DGH:lem:AdmPre`, `MSthm.tex:624-626`): for `1 ≤ k`
(in particular `1 < k`), a `k`-order `ρ` is admissible iff every prefix of `ρ` is realizable. -/
theorem admissible_iff_prefixes_realizable {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    (ρ : FinsetOrder (V.powersetCard k)) :
    IsAdmissible V k ρ ↔
      ∀ J : Finset (Finset α), J ⊆ V.powersetCard k → ρ.IsPrefixOf J → IsRealizable V k J :=
  isAdmissible_iff_forall_prefix_isRealizable hk ρ

/-- List-prefix variant of `admissible_iff_prefixes_realizable` (`DGH:lem:AdmPre`). -/
theorem admissible_iff_take_prefixes_realizable {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    (ρ : FinsetOrder (V.powersetCard k)) :
    IsAdmissible V k ρ ↔
      ∀ i ≤ ρ.toList.length, IsRealizable V k (ρ.toList.take i).toFinset := by
  classical
  rw [admissible_iff_prefixes_realizable hk ρ]
  refine ⟨fun h i _ ↦ h _ (fun _ hx ↦ (ρ.mem_toList_iff _).mp
      (List.mem_of_mem_take (List.mem_toFinset.mp hx))) (isPrefixOf_take ρ i),
    fun h J hJsub hpref ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := (isPrefixOf_iff_exists_take ρ J).mp ⟨hJsub, hpref⟩
  exact h i hi

/-- Equivalently (`MSthm.tex:546`), `J` is realizable iff every `(m + 1)`-set in `V` lies in
`prefixPackets V m J ∪ suffixPackets V m J ∪ fullPackets V m J ∪ emptyPackets V m J`. -/
theorem isRealizable_iff_packet_partition {V : Finset α} {m : ℕ} {J : Finset (Finset α)} :
    IsRealizable V m J ↔
      V.powersetCard (m + 1) ⊆
        prefixPackets V m J ∪ suffixPackets V m J ∪
          fullPackets V m J ∪ emptyPackets V m J := by
  constructor
  · intro hJ X hX; simp only [Finset.mem_union]
    rcases packet_mem_cases hJ hX with h1 | h2 | h3 | h4 <;> tauto
  · intro hsub X hX; have hm := hsub hX; simp only [Finset.mem_union] at hm
    rcases hm with ((h1 | h2) | h3) | h4
    · exact Or.inl (mem_prefixPackets.mp h1).2.2.2
    · exact Or.inr (mem_suffixPackets.mp h2).2.2.2
    · exact Or.inl fun _ _ hu _ _ _ ↦ (mem_fullPackets.mp h3).2 hu
    · exact Or.inl fun _ v _ hv _ hvJ ↦
        absurd hvJ (Finset.disjoint_left.mp (mem_emptyPackets.mp h4).2 hv)

/-- On a realizable `k`-set `J`, packet separation of `J` and `J^c` in `invSet ρ` coincides with
`suffixPackets V k J ⊆ invSet ρ` and `prefixPackets V k J ⊆ V.powersetCard (k + 1) \ invSet ρ`. -/
theorem packet_separation_iff_suffix_prefix_of_isRealizable {V : Finset α} {k : ℕ}
    {J : Finset (Finset α)} (hJ : IsRealizable V k J) (ρ : AdmOrder V k) :
    (∀ X ∈ V.powersetCard (k + 1),
      ∀ ⦃u v : Finset α⦄, u ∈ packet X k → v ∈ packet X k → lexLt u v →
        (u ∉ J → v ∈ J → X ∈ invSet ρ) ∧ (u ∈ J → v ∉ J → X ∉ invSet ρ)) ↔
    suffixPackets V k J ⊆ invSet ρ ∧
      prefixPackets V k J ⊆ V.powersetCard (k + 1) \ invSet ρ := by
  constructor
  · intro hsep; refine ⟨fun X hXs ↦ ?_, fun X hXp ↦ ?_⟩
    · rw [mem_suffixPackets] at hXs
      obtain ⟨v, hv⟩ := hXs.2.1; rw [Finset.mem_inter] at hv
      obtain ⟨u, hu⟩ := hXs.2.2.1; rw [Finset.mem_sdiff] at hu
      have huv : lexLt u v := (lexLt_trichotomous u v).elim id fun h ↦ h.elim
        (fun e ↦ absurd (e ▸ hv.2) hu.2) (fun h ↦ absurd (hXs.2.2.2 hv.1 hu.1 h hv.2) hu.2)
      exact (hsep X hXs.1 hu.1 hv.1 huv).1 hu.2 hv.2
    · rw [mem_prefixPackets] at hXp
      obtain ⟨u, hu⟩ := hXp.2.1; rw [Finset.mem_inter] at hu
      obtain ⟨v, hv⟩ := hXp.2.2.1; rw [Finset.mem_sdiff] at hv
      have huv : lexLt u v := (lexLt_trichotomous u v).elim id fun h ↦ h.elim
        (fun e ↦ absurd (e ▸ hu.2) hv.2) (fun h ↦ absurd (hXp.2.2.2 hv.1 hu.1 h hu.2) hv.2)
      exact Finset.mem_sdiff.mpr ⟨hXp.1, (hsep X hXp.1 hu.1 hv.1 huv).2 hu.2 hv.2⟩
  · rintro ⟨hs, hp⟩ X hX u v hu hv _
    refine ⟨fun huJ hvJ ↦ ?_, fun huJ hvJ ↦ ?_⟩
    · rcases packet_mem_cases hJ hX with hXp | hXs | hXF | hX0
      · exact absurd ((mem_prefixPackets.mp hXp).2.2.2 hu hv ‹_› hvJ) huJ
      · exact hs hXs
      · exact absurd ((mem_fullPackets.mp hXF).2 hu) huJ
      · exact absurd hvJ (Finset.disjoint_left.mp (mem_emptyPackets.mp hX0).2 hv)
    · rcases packet_mem_cases hJ hX with hXp | hXs | hXF | hX0
      · exact (Finset.mem_sdiff.mp (hp hXp)).2
      · exact absurd ((mem_suffixPackets.mp hXs).2.2.2 hu hv ‹_› huJ) hvJ
      · exact absurd ((mem_fullPackets.mp hXF).2 hv) hvJ
      · exact absurd huJ (Finset.disjoint_left.mp (mem_emptyPackets.mp hX0).2 hu)

/-- Repaired three-way equivalence (`DGH:lem:Zequiv`, `MSthm.tex:635-646`): for `1 ≤ k`
(in particular `k > 1`) and `J ⊆ V.powersetCard k`, realizability of `J`, existence of an
admissible `k`-order having `J` as a prefix, and existence of an admissible `k`-order whose
inversion set separates `J` from `J^c` on every `(k + 1)`-packet are equivalent. -/
theorem realizable_tfae {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    {J : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard k) :
    List.TFAE
      [ IsRealizable V k J,
        ∃ ρ : AdmOrder V k, ρ.toFinsetOrder.IsPrefixOf J,
        ∃ ρ : AdmOrder V k,
          ∀ X ∈ V.powersetCard (k + 1),
            ∀ ⦃u v : Finset α⦄, u ∈ packet X k → v ∈ packet X k → lexLt u v →
              (u ∉ J → v ∈ J → X ∈ invSet ρ) ∧
              (u ∈ J → v ∉ J → X ∉ invSet ρ) ] := by
  have h12 := isRealizable_iff_exists_admOrder_prefix hk hJsub
  refine tfae_three h12 ⟨fun h1 ↦ ?_, ?_⟩
  · obtain ⟨ρ, hpref⟩ := h12.mp h1
    refine ⟨ρ, fun X hX u v hu hv huv ↦ ⟨fun huJ hvJ ↦ ?_, fun huJ hvJ hXinv ↦ ?_⟩⟩
    · exact mem_invSet_iff.mpr ⟨hX, u, hu, v, hv, huv,
        hpref hvJ (packet_subset_powersetCard hX hu) huJ⟩
    · exact ρ.lt_asymm (hpref huJ (packet_subset_powersetCard hX hv) hvJ)
        ((mem_invSet_iff_forall hk hX).mp hXinv hu hv huv)
  · rintro ⟨ρ, hsep⟩
    rw [isRealizable_iff_convex]
    intro X hX A B C hA hB hC hAB hBC
    refine ⟨fun ⟨hAJ, hCJ⟩ ↦ ?_, fun hBJ ↦ ?_⟩
    · by_contra hBJ
      exact (hsep X hX hA hB hAB).2 hAJ hBJ ((hsep X hX hB hC hBC).1 hBJ hCJ)
    · by_contra hn; push Not at hn
      exact (hsep X hX hB hC hBC).2 hBJ hn.2 ((hsep X hX hA hB hAB).1 hn.1 hBJ)

private lemma lexLt_01_02 : lexLt ({0, 1} : Finset (Fin 3)) {0, 2} := by
  rw [show ({0, 1} : Finset (Fin 3)) = Finset.erase {0, 1, 2} 2 by decide,
    show ({0, 2} : Finset (Fin 3)) = Finset.erase {0, 1, 2} 1 by decide]
  exact (erase_lexLt_erase_iff (by simp) (by simp)).mpr (by decide)

private lemma lexLt_02_12 : lexLt ({0, 2} : Finset (Fin 3)) {1, 2} := by
  rw [show ({0, 2} : Finset (Fin 3)) = Finset.erase {0, 1, 2} 1 by decide,
    show ({1, 2} : Finset (Fin 3)) = Finset.erase {0, 1, 2} 0 by decide]
  exact (erase_lexLt_erase_iff (by simp) (by simp)).mpr (by decide)

/-- Concrete counterexample showing that condition `(3)` as literally written in
`DGH:lem:Zequiv` (`MSthm.tex:641`, without assuming `J` is realizable) fails to imply `(1)`. -/
theorem zequiv_partthree_counterexample :
    let V : Finset (Fin 3) := Finset.univ
    let J : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))}
    J ⊆ V.powersetCard 2 ∧ ¬ IsRealizable V 2 J ∧
      ∃ ρ : AdmOrder V 2,
        suffixPackets V 2 J ⊆ invSet ρ ∧
          prefixPackets V 2 J ⊆ V.powersetCard 3 \ invSet ρ := by
  intro V J
  have hJsub : J ⊆ V.powersetCard 2 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [V]
    · rw [Finset.mem_singleton.mp hx]; simp [V]
  have h012 : ({0, 1, 2} : Finset (Fin 3)) ∈ V.powersetCard 3 := by simp [V]
  have hp : ∀ s : Finset (Fin 3), s ⊆ {0, 1, 2} → s.card = 2 → s ∈ packet {0, 1, 2} 2 :=
    fun _ hs hc ↦ mem_packet.mpr ⟨hs, hc⟩
  have h01 := hp {0, 1} (by simp) (by decide)
  have h02 := hp {0, 2} (by simp) (by decide)
  have h12 := hp {1, 2} (by simp) (by decide)
  have h02_nJ : ({0, 2} : Finset (Fin 3)) ∉ J := by decide
  have hnot_real : ¬ IsRealizable V 2 J := fun hreal ↦
    h02_nJ (((isRealizable_iff_convex.mp hreal) {0, 1, 2} h012 h01 h02 h12
      lexLt_01_02 lexLt_02_12).1 ⟨by simp [J], by simp [J]⟩)
  have hX_eq : ∀ X ∈ V.powersetCard 3, X = {0, 1, 2} := fun X hX ↦
    Finset.eq_of_subset_of_card_le (fun x _ ↦ by fin_cases x <;> simp)
      (by rw [(Finset.mem_powersetCard.mp hX).2]; decide)
  refine ⟨hJsub, hnot_real, AdmOrder.lex V 2, ?_, ?_⟩
  · intro X hXs; rw [mem_suffixPackets] at hXs; obtain rfl := hX_eq X hXs.1
    exact absurd (hXs.2.2.2 h01 h02 lexLt_01_02 (by simp [J])) h02_nJ
  · intro X hXp; rw [mem_prefixPackets] at hXp; obtain rfl := hX_eq X hXp.1
    exact absurd (hXp.2.2.2 h02 h12 lexLt_02_12 (by simp [J])) h02_nJ

/-- Prefix lifting (`DGH:cor:Zequiv`, `MSthm.tex:664-665`): if `J` is realizable (`1 ≤ k`) and
`ρ : AdmOrder V k` satisfies `J_s ⊆ invSet ρ` and `J_p ⊆ V.powersetCard (k + 1) \ invSet ρ`,
then `ρ` is elementary equivalent to an admissible `k`-order having `J` as a prefix. -/
theorem exists_elemEquiv_prefix_of_invSet {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    {J : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard k) (hJ : IsRealizable V k J)
    (ρ : AdmOrder V k) (hs : suffixPackets V k J ⊆ invSet ρ)
    (hp : prefixPackets V k J ⊆ V.powersetCard (k + 1) \ invSet ρ) :
    ∃ ρ' : AdmOrder V k, ElemEquiv ρ ρ' ∧ ρ'.toFinsetOrder.IsPrefixOf J :=
  exists_elemEquiv_prefix hk hJsub hJ ρ hs
    (Finset.disjoint_left.mpr fun _ hXp hXinv ↦ (Finset.mem_sdiff.mp (hp hXp)).2 hXinv)

/-- Single-step inclusion characterization (`DGH:lem:SSrel`, `MSthm.tex:672-682`): for `1 ≤ k`
(in particular `k > 1`) and realizable `k`-sets `J ⊆ J'`, single-step inclusion `J ≤ J'`,
joint prefix existence (with `J` preceding `J' \ J`), and joint packet separation
`J_s ∪ J'_s ⊆ invSet ρ` and `J_p ∪ J'_p ⊆ (invSet ρ)^c` are equivalent. -/
theorem singleStepLE_tfae {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    {J J' : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard k) (hJ'sub : J' ⊆ V.powersetCard k)
    (hJ : IsRealizable V k J) (hJ' : IsRealizable V k J') (hJJ' : J ⊆ J') :
    List.TFAE
      [ SingleStepLE ⟨J, hJsub, hJ⟩ ⟨J', hJ'sub, hJ'⟩,
        ∃ ρ : AdmOrder V k,
          ρ.toFinsetOrder.IsPrefixOf J ∧ ρ.toFinsetOrder.IsPrefixOf J' ∧
          (∀ x ∈ J, ∀ y ∈ J' \ J, ρ.lt x y),
        ∃ ρ : AdmOrder V k,
          (suffixPackets V k J ∪ suffixPackets V k J') ⊆ invSet ρ ∧
          (prefixPackets V k J ∪ prefixPackets V k J') ⊆
            V.powersetCard (k + 1) \ invSet ρ ] := by
  have h12 : SingleStepLE ⟨J, hJsub, hJ⟩ ⟨J', hJ'sub, hJ'⟩ ↔
      ∃ ρ : AdmOrder V k, ρ.toFinsetOrder.IsPrefixOf J ∧ ρ.toFinsetOrder.IsPrefixOf J' ∧
        (∀ x ∈ J, ∀ y ∈ J' \ J, ρ.lt x y) := by
    rw [singleStepLE_iff_exists_admOrder_prefixes hk hJsub hJ'sub hJ hJ' hJJ']
    exact ⟨fun ⟨ρ, h1, h2⟩ ↦ ⟨ρ, h1, h2, fun x hx y hy ↦
        h1 hx (hJ'sub (Finset.mem_sdiff.mp hy).1) (Finset.mem_sdiff.mp hy).2⟩,
      fun ⟨ρ, h1, h2, _⟩ ↦ ⟨ρ, h1, h2⟩⟩
  have h13 : SingleStepLE ⟨J, hJsub, hJ⟩ ⟨J', hJ'sub, hJ'⟩ ↔
      ∃ ρ : AdmOrder V k, (suffixPackets V k J ∪ suffixPackets V k J') ⊆ invSet ρ ∧
        (prefixPackets V k J ∪ prefixPackets V k J') ⊆ V.powersetCard (k + 1) \ invSet ρ := by
    rw [singleStepLE_iff_suffixPackets_subset hk hJsub hJ'sub hJ hJ' hJJ']
    refine ⟨fun ⟨ρ, hs, hd⟩ ↦ ⟨ρ, hs, fun X hXp ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_union.mp hXp).elim (fun h ↦ prefixPackets_subset h)
            (fun h ↦ prefixPackets_subset h), Finset.disjoint_left.mp hd hXp⟩⟩,
      fun ⟨ρ, hs, hp⟩ ↦ ⟨ρ, hs, Finset.disjoint_left.mpr fun X hXp hXinv ↦
        (Finset.mem_sdiff.mp (hp hXp)).2 hXinv⟩⟩
  exact tfae_three h12 h13

/-- Elementary-equivalence version of `(3) → (2)` in `DGH:lem:SSrel` (`MSthm.tex:691-698`):
any `ρ` satisfying the packet bounds for both `J ⊆ J'` is elementary equivalent to a `ρ'`
having both `J` and `J'` as prefixes. -/
theorem exists_elemEquiv_two_prefixes_of_invSet {V : Finset α} {k : ℕ} (hk : 1 ≤ k)
    {J J' : Finset (Finset α)} (hJJ' : J ⊆ J') (hJ'sub : J' ⊆ V.powersetCard k)
    (hJ : IsRealizable V k J) (hJ' : IsRealizable V k J') (ρ : AdmOrder V k)
    (hs : (suffixPackets V k J ∪ suffixPackets V k J') ⊆ invSet ρ)
    (hp : (prefixPackets V k J ∪ prefixPackets V k J') ⊆
      V.powersetCard (k + 1) \ invSet ρ) :
    ∃ ρ' : AdmOrder V k, ElemEquiv ρ ρ' ∧
      ρ'.toFinsetOrder.IsPrefixOf J ∧ ρ'.toFinsetOrder.IsPrefixOf J' := by
  have hp_disj : Disjoint (prefixPackets V k J ∪ prefixPackets V k J') (invSet ρ) :=
    Finset.disjoint_left.mpr fun _ hXp hXinv ↦ (Finset.mem_sdiff.mp (hp hXp)).2 hXinv
  exact exists_elemEquiv_two_prefixes hk hJJ' hJ'sub hJ hJ' ρ
    (Finset.subset_union_left.trans hs) (Finset.subset_union_right.trans hs)
    (Finset.disjoint_of_subset_left Finset.subset_union_left hp_disj)
    (Finset.disjoint_of_subset_left Finset.subset_union_right hp_disj)

end AdmissibilityAndPrefixEquiv

end Papers.arxiv_2105_15181
