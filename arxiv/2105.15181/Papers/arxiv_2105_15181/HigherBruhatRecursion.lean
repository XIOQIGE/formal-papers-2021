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

public import Papers.arxiv_2105_15181.SecondBruhat
public import Papers.arxiv_2105_15181.Section2Realizable

/-!
# Recursive Higher Bruhat Endpoint Sets and Suffix-Packet Equivalence (`arXiv:2105.15181v1`)

Foundational results from Section 4 of Daniel Hothem, *Extending Higher Bruhat Orders to
non-longest words in $S_n$* (`arXiv:2105.15181v1`, `GenBruhat.tex`):

* **Existence & uniqueness of admissible `J_s`-orders (`DGH:lem:JSF`, `DGH:cor:rsequiv`)**:
  `nonempty_admOrderOn_of_isRealizable`, `fullPackets_of_suffixPackets_eq_empty`,
  `invSetOn_eq_suffixPackets_of_suffix`, `elemEquivOn_admOrderOn_suffixPackets`, and
  `subsingleton_secondBruhatOrder_suffixPackets`.
* **Suffix-full packet disjointness (`DGH:lem:J1SJ2F`)**:
  `fullPackets_inter_suffixPackets_suffix_eq_empty`.
* **Recursive endpoint sets `L^i` and `M^i` (`GenBruhat.tex:117-127, 161-166, 222-226`)**:
  `lowerBruhatSetFrom`, `upperBruhatSetFrom`, `lowerBruhatSet`, `upperBruhatSet`,
  `lowerBruhatSet_isRealizable_of_prev`, `subset_mem_bruhatDiff_pred`, and
  `subset_mem_bruhatDiff_sub` (`DGH:lem:nobadobs`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat

section SuffixEquivAndDisjointness

variable {α : Type*} [LinearOrder α]

/-- Every realizable `m`-set `J ⊆ V.powersetCard m` (`1 ≤ m`) admits an admissible `J`-order
whose inversion set equals `suffixPackets V m J`. -/
theorem exists_admOrderOn_invSetOn_eq_suffixPackets {V : Finset α} {m : ℕ} (hm : 1 ≤ m)
    {J : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard m) (hJ : IsRealizable V m J) :
    ∃ ρ : AdmOrderOn V m J, invSetOn ρ = suffixPackets V m J := by
  obtain ⟨σ₀, hσ₀⟩ := invSet_surj hm suffixPackets_subset (suffixPackets_isRealizable hJ)
  obtain ⟨σ, heq, hpref⟩ := exists_elemEquiv_prefix hm hJsub hJ σ₀
    (by rw [hσ₀]) (by rw [hσ₀]; exact (disjoint_prefix_suffix V m J))
  refine ⟨admOrderRestrictPrefix σ hJsub hpref, ?_⟩
  rw [invSetOn_admOrderRestrictPrefix hm σ hJsub hpref,
    (invSet_eq_of_elemEquiv heq).symm.trans hσ₀]
  exact Finset.inter_eq_left.mpr Finset.subset_union_left

/-- Every realizable `m`-set `J ⊆ V.powersetCard m` (`1 ≤ m`) has at least one admissible
`J`-order. -/
theorem nonempty_admOrderOn_of_isRealizable {V : Finset α} {m : ℕ} (hm : 1 ≤ m)
    {J : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard m) (hJ : IsRealizable V m J) :
    Nonempty (AdmOrderOn V m J) :=
  let ⟨ρ, _⟩ := exists_admOrderOn_invSetOn_eq_suffixPackets hm hJsub hJ; ⟨ρ⟩

/-- Paper statement of `DGH:lem:JSF` (`GenBruhat.tex:36-41`): `(J_s)_F = ∅`. -/
theorem fullPackets_of_suffixPackets_eq_empty (V : Finset α) (m : ℕ) (J : Finset (Finset α)) :
    fullPackets V (m + 1) (suffixPackets V m J) = ∅ :=
  fullPackets_suffixPackets_eq_empty V m J

/-- Every admissible `J_s`-order has inversion set `(J_s)_s`. -/
theorem invSetOn_eq_suffixPackets_of_suffix {V : Finset α} {m : ℕ} {J : Finset (Finset α)}
    (ρ : AdmOrderOn V (m + 1) (suffixPackets V m J)) :
    invSetOn ρ = suffixPackets V (m + 1) (suffixPackets V m J) := by
  refine Finset.Subset.antisymm ?_ (suffixPackets_subset_invSetOn ρ)
  have hsub := invSetOn_subset_union_full ρ
  rwa [fullPackets_suffixPackets_eq_empty, Finset.union_empty] at hsub

/-- Corollary `DGH:cor:rsequiv` (`GenBruhat.tex:43-48`): any two admissible `J_s`-orders on a
realizable `m`-set `J` are elementary equivalent. -/
theorem elemEquivOn_admOrderOn_suffixPackets {V : Finset α} {m : ℕ} {J : Finset (Finset α)}
    (hJ : IsRealizable V m J) (ρ₁ ρ₂ : AdmOrderOn V (m + 1) (suffixPackets V m J)) :
    ElemEquivOn ρ₁ ρ₂ := by
  rw [elemEquivOn_iff_invSetOn_eq (by omega : 1 ≤ m + 1) suffixPackets_subset
    (suffixPackets_isRealizable hJ)]
  rw [invSetOn_eq_suffixPackets_of_suffix, invSetOn_eq_suffixPackets_of_suffix]

/-- The quotient `SecondBruhatOrder V (m + 1) (suffixPackets V m J)` has at most one element
when `J` is realizable (`DGH:cor:rsequiv`). -/
theorem subsingleton_secondBruhatOrder_suffixPackets {V : Finset α} {m : ℕ}
    {J : Finset (Finset α)} (hJ : IsRealizable V m J) :
    Subsingleton (SecondBruhatOrder V (m + 1) (suffixPackets V m J)) :=
  ⟨fun r₁ r₂ ↦ Quotient.inductionOn₂ r₁ r₂ fun ρ₁ ρ₂ ↦
    Quotient.sound (elemEquivOn_admOrderOn_suffixPackets hJ ρ₁ ρ₂)⟩

/-- Lemma `DGH:lem:J1SJ2F` (`GenBruhat.tex:200-209`): if `U' ⊆ J_s ∪ J_F`, then
`U'_F ∩ (J_s)_s = ∅`. -/
theorem fullPackets_inter_suffixPackets_suffix_eq_empty {V : Finset α} {m : ℕ}
    {J U' : Finset (Finset α)} (hhi : U' ⊆ suffixPackets V m J ∪ fullPackets V m J) :
    fullPackets V (m + 1) U' ∩ suffixPackets V (m + 1) (suffixPackets V m J) = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (disjoint_fullPackets_suffixPackets_suffixPackets hhi)

end SuffixEquivAndDisjointness

/-! ### Recursive Endpoint Sets `L^i` and `M^i` (`GenBruhat.tex:117-127`) -/

section BruhatBounds

variable {α : Type*} [LinearOrder α]

private noncomputable def bruhatBoundsAux (V : Finset α) (k₀ : ℕ) (J : Finset (Finset α)) :
    ℕ → Finset (Finset α) × Finset (Finset α)
  | 0 => (∅, J)
  | d + 1 =>
    let p := bruhatBoundsAux V k₀ J d
    (suffixPackets V (k₀ + d) p.2,
     suffixPackets V (k₀ + d) p.2 ∪ fullPackets V (k₀ + d) (p.2 \ p.1))

/-- Generalized lower endpoint set `L^i` starting from base level `k₀` with `L^{k₀} = ∅` and
`M^{k₀} = J`. -/
noncomputable def lowerBruhatSetFrom (V : Finset α) (k₀ : ℕ) (J : Finset (Finset α)) (i : ℕ) :
    Finset (Finset α) :=
  if i < k₀ then ∅ else (bruhatBoundsAux V k₀ J (i - k₀)).1

/-- Generalized upper endpoint set `M^i` starting from base level `k₀` with `L^{k₀} = ∅` and
`M^{k₀} = J`. -/
noncomputable def upperBruhatSetFrom (V : Finset α) (k₀ : ℕ) (J : Finset (Finset α)) (i : ℕ) :
    Finset (Finset α) :=
  if i < k₀ then ∅ else (bruhatBoundsAux V k₀ J (i - k₀)).2

@[simp] theorem lowerBruhatSetFrom_of_lt (V : Finset α) {k₀ : ℕ} (J : Finset (Finset α))
    {i : ℕ} (hi : i < k₀) : lowerBruhatSetFrom V k₀ J i = ∅ := by
  simp [lowerBruhatSetFrom, hi]

@[simp] theorem upperBruhatSetFrom_of_lt (V : Finset α) {k₀ : ℕ} (J : Finset (Finset α))
    {i : ℕ} (hi : i < k₀) : upperBruhatSetFrom V k₀ J i = ∅ := by
  simp [upperBruhatSetFrom, hi]

@[simp] theorem lowerBruhatSetFrom_base (V : Finset α) (k₀ : ℕ) (J : Finset (Finset α)) :
    lowerBruhatSetFrom V k₀ J k₀ = ∅ := by
  simp [lowerBruhatSetFrom, bruhatBoundsAux]

@[simp] theorem upperBruhatSetFrom_base (V : Finset α) (k₀ : ℕ) (J : Finset (Finset α)) :
    upperBruhatSetFrom V k₀ J k₀ = J := by
  simp [upperBruhatSetFrom, bruhatBoundsAux]

theorem lowerBruhatSetFrom_succ (V : Finset α) {k₀ : ℕ} (J : Finset (Finset α)) {i : ℕ}
    (hi : k₀ ≤ i) :
    lowerBruhatSetFrom V k₀ J (i + 1) = suffixPackets V i (upperBruhatSetFrom V k₀ J i) := by
  have h1 : ¬ i + 1 < k₀ := by omega
  have h2 : ¬ i < k₀ := by omega
  have hsub : i + 1 - k₀ = (i - k₀) + 1 := by omega
  have hadd : k₀ + (i - k₀) = i := by omega
  simp [lowerBruhatSetFrom, upperBruhatSetFrom, h1, h2, hsub, bruhatBoundsAux, hadd]

theorem upperBruhatSetFrom_succ (V : Finset α) {k₀ : ℕ} (J : Finset (Finset α)) {i : ℕ}
    (hi : k₀ ≤ i) :
    upperBruhatSetFrom V k₀ J (i + 1) =
      suffixPackets V i (upperBruhatSetFrom V k₀ J i) ∪
        fullPackets V i (upperBruhatSetFrom V k₀ J i \ lowerBruhatSetFrom V k₀ J i) := by
  have h1 : ¬ i + 1 < k₀ := by omega
  have h2 : ¬ i < k₀ := by omega
  have hsub : i + 1 - k₀ = (i - k₀) + 1 := by omega
  have hadd : k₀ + (i - k₀) = i := by omega
  simp [lowerBruhatSetFrom, upperBruhatSetFrom, h1, h2, hsub, bruhatBoundsAux, hadd]

theorem lowerBruhatSetFrom_subset_upperBruhatSetFrom (V : Finset α) (k₀ : ℕ)
    (J : Finset (Finset α)) (i : ℕ) :
    lowerBruhatSetFrom V k₀ J i ⊆ upperBruhatSetFrom V k₀ J i := by
  by_cases hi : i < k₀
  · simp [hi]
  · obtain ⟨d, rfl⟩ : ∃ d, i = k₀ + d := ⟨i - k₀, by omega⟩
    cases d with
    | zero => simp
    | succ d =>
      rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega,
        lowerBruhatSetFrom_succ V J (by omega), upperBruhatSetFrom_succ V J (by omega)]
      exact Finset.subset_union_left

theorem upperBruhatSetFrom_subset_powersetCard {V : Finset α} {k₀ : ℕ} {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard k₀) {i : ℕ} (hi : k₀ ≤ i) :
    upperBruhatSetFrom V k₀ J i ⊆ V.powersetCard i := by
  obtain ⟨d, rfl⟩ : ∃ d, i = k₀ + d := ⟨i - k₀, by omega⟩
  cases d with
  | zero => simpa using hJsub
  | succ d =>
    rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega, upperBruhatSetFrom_succ V J (by omega)]
    exact Finset.union_subset suffixPackets_subset fullPackets_subset

theorem lowerBruhatSetFrom_subset_powersetCard {V : Finset α} {k₀ : ℕ} {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard k₀) {i : ℕ} (hi : k₀ ≤ i) :
    lowerBruhatSetFrom V k₀ J i ⊆ V.powersetCard i :=
  (lowerBruhatSetFrom_subset_upperBruhatSetFrom V k₀ J i).trans
    (upperBruhatSetFrom_subset_powersetCard hJsub hi)

theorem disjoint_suffix_full_sdiff_bruhatSetFrom (V : Finset α) (k₀ : ℕ)
    (J : Finset (Finset α)) (i : ℕ) :
    Disjoint (suffixPackets V i (upperBruhatSetFrom V k₀ J i))
      (fullPackets V i (upperBruhatSetFrom V k₀ J i \ lowerBruhatSetFrom V k₀ J i)) :=
  (disjoint_full_suffix V i (upperBruhatSetFrom V k₀ J i)).symm.mono_right
    (fullPackets_subset_of_subset Finset.sdiff_subset)

theorem upperBruhatSetFrom_sdiff_lowerBruhatSetFrom_succ (V : Finset α) {k₀ : ℕ}
    (J : Finset (Finset α)) {i : ℕ} (hi : k₀ ≤ i) :
    upperBruhatSetFrom V k₀ J (i + 1) \ lowerBruhatSetFrom V k₀ J (i + 1) =
      fullPackets V i (upperBruhatSetFrom V k₀ J i \ lowerBruhatSetFrom V k₀ J i) := by
  rw [upperBruhatSetFrom_succ V J hi, lowerBruhatSetFrom_succ V J hi]
  exact Finset.union_sdiff_cancel_left (disjoint_suffix_full_sdiff_bruhatSetFrom V k₀ J i)

theorem upperBruhatSetFrom_succ_subset_union_full (V : Finset α) {k₀ : ℕ}
    (J : Finset (Finset α)) {i : ℕ} (hi : k₀ ≤ i) :
    upperBruhatSetFrom V k₀ J (i + 1) ⊆
      suffixPackets V i (upperBruhatSetFrom V k₀ J i) ∪
        fullPackets V i (upperBruhatSetFrom V k₀ J i) := by
  rw [upperBruhatSetFrom_succ V J hi]
  exact Finset.union_subset_union_right (fullPackets_subset_of_subset Finset.sdiff_subset)

theorem fullPackets_lowerBruhatSetFrom_eq_empty (V : Finset α) {k₀ : ℕ}
    (J : Finset (Finset α)) {i : ℕ} (hi : k₀ ≤ i) :
    fullPackets V i (lowerBruhatSetFrom V k₀ J i) = ∅ := by
  obtain ⟨d, rfl⟩ : ∃ d, i = k₀ + d := ⟨i - k₀, by omega⟩
  cases d with
  | zero =>
    rw [Nat.add_zero, lowerBruhatSetFrom_base, Finset.eq_empty_iff_forall_notMem]
    intro X hX
    have hXne : X.Nonempty := Finset.card_pos.mp
      (by rw [(Finset.mem_powersetCard.mp (mem_fullPackets.mp hX).1).2]; omega)
    exact Finset.notMem_empty _ ((mem_fullPackets.mp hX).2
      (mem_packet_erase (Finset.mem_powersetCard.mp (mem_fullPackets.mp hX).1).2
        (Finset.min'_mem X hXne)))
  | succ d =>
    rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega, lowerBruhatSetFrom_succ V J (by omega)]
    exact fullPackets_suffixPackets_eq_empty V (k₀ + d) _

theorem disjoint_fullPackets_upper_suffixPackets_lower (V : Finset α) {k₀ : ℕ}
    (J : Finset (Finset α)) {i : ℕ} (hi : k₀ ≤ i) :
    Disjoint (fullPackets V i (upperBruhatSetFrom V k₀ J i))
      (suffixPackets V i (lowerBruhatSetFrom V k₀ J i)) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = k₀ + d := ⟨i - k₀, by omega⟩
  cases d with
  | zero =>
    rw [Nat.add_zero, lowerBruhatSetFrom_base]
    have hemp : suffixPackets V k₀ (∅ : Finset (Finset α)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro X hX
      obtain ⟨u, hu⟩ := (mem_suffixPackets.mp hX).2.1
      exact Finset.notMem_empty u (Finset.mem_inter.mp hu).2
    rw [hemp]; exact Finset.disjoint_empty_right _
  | succ d =>
    rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega, lowerBruhatSetFrom_succ V J (by omega)]
    exact disjoint_fullPackets_suffixPackets_suffixPackets
      (upperBruhatSetFrom_succ_subset_union_full V J (by omega))

theorem suffixPackets_lowerBruhatSetFrom_subset {V : Finset α} {k₀ : ℕ}
    {J : Finset (Finset α)} {i : ℕ} (hi : k₀ ≤ i)
    (hM : IsRealizable V i (upperBruhatSetFrom V k₀ J i)) :
    suffixPackets V i (lowerBruhatSetFrom V k₀ J i) ⊆ lowerBruhatSetFrom V k₀ J (i + 1) := by
  intro X hXs
  rw [lowerBruhatSetFrom_succ V J hi]
  rcases Finset.mem_union.mp (suffixPackets_subset_of_subset_right hM
    (lowerBruhatSetFrom_subset_upperBruhatSetFrom V k₀ J i) hXs) with hMs | hMF
  · exact hMs
  · exact absurd hXs (Finset.disjoint_left.mp
      (disjoint_fullPackets_upper_suffixPackets_lower V J hi) hMF)

theorem disjoint_prefixPackets_lowerBruhatSetFrom_succ (V : Finset α) {k₀ : ℕ}
    (J : Finset (Finset α)) {i : ℕ} (hi : k₀ ≤ i) :
    Disjoint (prefixPackets V i (lowerBruhatSetFrom V k₀ J i))
      (upperBruhatSetFrom V k₀ J (i + 1)) := by
  rw [upperBruhatSetFrom_succ V J hi, Finset.disjoint_union_right]
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]; intro X hLp hMs
    have hXne : X.Nonempty := Finset.card_pos.mp
      (by rw [(Finset.mem_powersetCard.mp (mem_prefixPackets.mp hLp).1).2]; omega)
    exact packet_erase_notMem_of_suffix hMs hXne
      (lowerBruhatSetFrom_subset_upperBruhatSetFrom V k₀ J i
        (packet_erase_mem_of_prefix hLp hXne))
  · rw [Finset.disjoint_left]; intro X hLp hMF
    obtain ⟨u, hu⟩ := (mem_prefixPackets.mp hLp).2.1
    rw [Finset.mem_inter] at hu
    exact (Finset.mem_sdiff.mp ((mem_fullPackets.mp hMF).2 hu.1)).2 hu.2

theorem fullPackets_upperBruhatSetFrom_eq_union {V : Finset α} {k₀ : ℕ}
    {J : Finset (Finset α)} {i : ℕ} (hi : k₀ ≤ i)
    (hL : IsRealizable V i (lowerBruhatSetFrom V k₀ J i)) :
    fullPackets V i (upperBruhatSetFrom V k₀ J i) =
      (fullPackets V i (upperBruhatSetFrom V k₀ J i) ∩
        prefixPackets V i (lowerBruhatSetFrom V k₀ J i)) ∪
        fullPackets V i (upperBruhatSetFrom V k₀ J i \ lowerBruhatSetFrom V k₀ J i) := by
  ext X; simp only [Finset.mem_union, Finset.mem_inter]
  refine ⟨fun hMF ↦ ?_, fun h ↦ h.elim And.left
    fun hF ↦ fullPackets_subset_of_subset Finset.sdiff_subset hF⟩
  have hXv := (mem_fullPackets.mp hMF).1
  rcases packet_mem_cases hL hXv with hLp | hLs | hLF | hL0
  · exact Or.inl ⟨hMF, hLp⟩
  · exact absurd hLs (Finset.disjoint_left.mp
      (disjoint_fullPackets_upper_suffixPackets_lower V J hi) hMF)
  · rw [fullPackets_lowerBruhatSetFrom_eq_empty V J hi] at hLF
    exact absurd hLF (Finset.notMem_empty X)
  · exact Or.inr (mem_fullPackets.mpr ⟨hXv, fun u hu ↦ Finset.mem_sdiff.mpr
      ⟨(mem_fullPackets.mp hMF).2 hu,
       Finset.disjoint_left.mp (mem_emptyPackets.mp hL0).2 hu⟩⟩)

/-- Unlabelled lemma (`GenBruhat.tex:161-166`): for `k₀ < i`, `L^i` is realizable whenever
`M^{i - 1}` is realizable. -/
theorem lowerBruhatSetFrom_isRealizable_of_prev {V : Finset α} {k₀ : ℕ}
    {J : Finset (Finset α)} {i : ℕ} (hi : k₀ < i)
    (hM : IsRealizable V (i - 1) (upperBruhatSetFrom V k₀ J (i - 1))) :
    IsRealizable V i (lowerBruhatSetFrom V k₀ J i) := by
  rw [show i = (i - 1) + 1 by omega, lowerBruhatSetFrom_succ V J (by omega)]
  exact suffixPackets_isRealizable hM

/-- Lemma `DGH:lem:nobadobs` (one-step form, `GenBruhat.tex:222-226`): for `k₀ < i` and
`X ∈ M^i \ L^i`, every `(i - 1)`-subset of `X` belongs to `M^{i - 1} \ L^{i - 1}`. -/
theorem subset_mem_bruhatDiffFrom_pred {V : Finset α} {k₀ : ℕ} {J : Finset (Finset α)}
    {i : ℕ} (hi : k₀ < i) {X Y : Finset α}
    (hX : X ∈ upperBruhatSetFrom V k₀ J i \ lowerBruhatSetFrom V k₀ J i)
    (hYX : Y ⊆ X) (hYc : Y.card = i - 1) :
    Y ∈ upperBruhatSetFrom V k₀ J (i - 1) \ lowerBruhatSetFrom V k₀ J (i - 1) := by
  have hX' : X ∈ fullPackets V (i - 1)
      (upperBruhatSetFrom V k₀ J (i - 1) \ lowerBruhatSetFrom V k₀ J (i - 1)) := by
    rwa [show i = (i - 1) + 1 by omega,
      upperBruhatSetFrom_sdiff_lowerBruhatSetFrom_succ V J (by omega)] at hX
  exact (mem_fullPackets.mp hX').2 (mem_packet.mpr ⟨hYX, hYc⟩)

/-- Lemma `DGH:lem:nobadobs` (iterated form, `GenBruhat.tex:222-226`): for `1 ≤ l` with
`k₀ + l ≤ i` and `X ∈ M^i \ L^i`, every `(i - l)`-subset of `X` belongs to
`M^{i - l} \ L^{i - l}`. -/
theorem subset_mem_bruhatDiffFrom_sub {V : Finset α} {k₀ : ℕ} {J : Finset (Finset α)}
    {i l : ℕ} (_hl : 1 ≤ l) (hli : k₀ + l ≤ i) {X Y : Finset α}
    (hX : X ∈ upperBruhatSetFrom V k₀ J i \ lowerBruhatSetFrom V k₀ J i)
    (hYX : Y ⊆ X) (hYc : Y.card = i - l) :
    Y ∈ upperBruhatSetFrom V k₀ J (i - l) \ lowerBruhatSetFrom V k₀ J (i - l) := by
  induction l generalizing i X with
  | zero => omega
  | succ l ih =>
    have hXc : X.card = i := by
      have hX' : X ∈ fullPackets V (i - 1)
          (upperBruhatSetFrom V k₀ J (i - 1) \ lowerBruhatSetFrom V k₀ J (i - 1)) := by
        rwa [show i = (i - 1) + 1 by omega,
          upperBruhatSetFrom_sdiff_lowerBruhatSetFrom_succ V J (by omega)] at hX
      have hc := (Finset.mem_powersetCard.mp (mem_fullPackets.mp hX').1).2; omega
    have hYX_lt : (X \ Y).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦ by
      have := Finset.card_le_card hsub; omega
    let x := (X \ Y).min' hYX_lt
    have hx : x ∈ X \ Y := Finset.min'_mem _ hYX_lt
    have hYXe : Y ⊆ X.erase x := fun y hy ↦
      Finset.mem_erase.mpr ⟨fun e ↦ (Finset.mem_sdiff.mp hx).2 (e ▸ hy), hYX hy⟩
    have hXec : (X.erase x).card = i - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hx).1, hXc]
    have hXe_mem := subset_mem_bruhatDiffFrom_pred (by omega : k₀ < i) hX
      (Finset.erase_subset x X) hXec
    cases l with
    | zero =>
      have heq : Y = X.erase x := Finset.eq_of_subset_of_card_le hYXe (by omega)
      simpa [heq] using hXe_mem
    | succ l' =>
      simpa [show i - 1 - (l' + 1) = i - (l' + 1 + 1) by omega] using
        ih (i := i - 1) (by omega) (by omega) hXe_mem hYXe (by omega)

/-! ### Specialization to `k₀ = 2` (`L^i` and `M^i` for Realizable `2`-Sets `J`) -/

/-- Lower endpoint `i`-set `L^i` of a `2`-set `J` (`GenBruhat.tex:117-127`). -/
noncomputable def lowerBruhatSet (V : Finset α) (J : Finset (Finset α)) (i : ℕ) :
    Finset (Finset α) :=
  lowerBruhatSetFrom V 2 J i

/-- Upper endpoint `i`-set `M^i` of a `2`-set `J` (`GenBruhat.tex:117-127`). -/
noncomputable def upperBruhatSet (V : Finset α) (J : Finset (Finset α)) (i : ℕ) :
    Finset (Finset α) :=
  upperBruhatSetFrom V 2 J i

theorem lowerBruhatSet_def (V : Finset α) (J : Finset (Finset α)) (i : ℕ) :
    lowerBruhatSet V J i = lowerBruhatSetFrom V 2 J i := by rfl

theorem upperBruhatSet_def (V : Finset α) (J : Finset (Finset α)) (i : ℕ) :
    upperBruhatSet V J i = upperBruhatSetFrom V 2 J i := by rfl

@[simp] theorem lowerBruhatSet_two (V : Finset α) (J : Finset (Finset α)) :
    lowerBruhatSet V J 2 = ∅ := lowerBruhatSetFrom_base V 2 J

@[simp] theorem upperBruhatSet_two (V : Finset α) (J : Finset (Finset α)) :
    upperBruhatSet V J 2 = J := upperBruhatSetFrom_base V 2 J

theorem lowerBruhatSet_succ (V : Finset α) (J : Finset (Finset α)) {i : ℕ} (hi : 2 ≤ i) :
    lowerBruhatSet V J (i + 1) = suffixPackets V i (upperBruhatSet V J i) :=
  lowerBruhatSetFrom_succ V J hi

theorem upperBruhatSet_succ (V : Finset α) (J : Finset (Finset α)) {i : ℕ} (hi : 2 ≤ i) :
    upperBruhatSet V J (i + 1) =
      suffixPackets V i (upperBruhatSet V J i) ∪
        fullPackets V i (upperBruhatSet V J i \ lowerBruhatSet V J i) :=
  upperBruhatSetFrom_succ V J hi

theorem lowerBruhatSet_three (V : Finset α) (J : Finset (Finset α)) :
    lowerBruhatSet V J 3 = suffixPackets V 2 J := by
  simpa using lowerBruhatSet_succ V J (le_refl 2)

theorem upperBruhatSet_three (V : Finset α) (J : Finset (Finset α)) :
    upperBruhatSet V J 3 = suffixPackets V 2 J ∪ fullPackets V 2 J := by
  simpa using upperBruhatSet_succ V J (le_refl 2)

theorem lowerBruhatSet_subset_upperBruhatSet (V : Finset α) (J : Finset (Finset α)) (i : ℕ) :
    lowerBruhatSet V J i ⊆ upperBruhatSet V J i :=
  lowerBruhatSetFrom_subset_upperBruhatSetFrom V 2 J i

theorem upperBruhatSet_subset_powersetCard {V : Finset α} {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard 2) {i : ℕ} (hi : 2 ≤ i) :
    upperBruhatSet V J i ⊆ V.powersetCard i :=
  upperBruhatSetFrom_subset_powersetCard hJsub hi

theorem lowerBruhatSet_subset_powersetCard {V : Finset α} {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard 2) {i : ℕ} (hi : 2 ≤ i) :
    lowerBruhatSet V J i ⊆ V.powersetCard i :=
  lowerBruhatSetFrom_subset_powersetCard hJsub hi

theorem upperBruhatSet_sdiff_lowerBruhatSet_succ (V : Finset α) (J : Finset (Finset α))
    {i : ℕ} (hi : 2 ≤ i) :
    upperBruhatSet V J (i + 1) \ lowerBruhatSet V J (i + 1) =
      fullPackets V i (upperBruhatSet V J i \ lowerBruhatSet V J i) :=
  upperBruhatSetFrom_sdiff_lowerBruhatSetFrom_succ V J hi

/-- Unlabelled lemma (`GenBruhat.tex:161-166`) for `k₀ = 2`. -/
theorem lowerBruhatSet_isRealizable_of_prev {V : Finset α} {J : Finset (Finset α)} {i : ℕ}
    (hi : 2 < i) (hM : IsRealizable V (i - 1) (upperBruhatSet V J (i - 1))) :
    IsRealizable V i (lowerBruhatSet V J i) :=
  lowerBruhatSetFrom_isRealizable_of_prev hi hM

/-- Lemma `DGH:lem:nobadobs` (`GenBruhat.tex:222-226`) for `k₀ = 2` (one-step). -/
theorem subset_mem_bruhatDiff_pred {V : Finset α} {J : Finset (Finset α)} {i : ℕ} (hi : 2 < i)
    {X Y : Finset α} (hX : X ∈ upperBruhatSet V J i \ lowerBruhatSet V J i)
    (hYX : Y ⊆ X) (hYc : Y.card = i - 1) :
    Y ∈ upperBruhatSet V J (i - 1) \ lowerBruhatSet V J (i - 1) :=
  subset_mem_bruhatDiffFrom_pred hi hX hYX hYc

/-- Lemma `DGH:lem:nobadobs` (`GenBruhat.tex:222-226`) for `k₀ = 2` (iterated `1 ≤ l ≤ i - 2`). -/
theorem subset_mem_bruhatDiff_sub {V : Finset α} {J : Finset (Finset α)} {i l : ℕ}
    (hl : 1 ≤ l) (hli : l ≤ i - 2) {X Y : Finset α}
    (hX : X ∈ upperBruhatSet V J i \ lowerBruhatSet V J i)
    (hYX : Y ⊆ X) (hYc : Y.card = i - l) :
    Y ∈ upperBruhatSet V J (i - l) \ lowerBruhatSet V J (i - l) :=
  subset_mem_bruhatDiffFrom_sub hl (by omega) hX hYX hYc

end BruhatBounds

end Papers.arxiv_2105_15181
