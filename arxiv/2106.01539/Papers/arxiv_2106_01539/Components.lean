module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "Perfect Roman domination in
   middle graphs", arXiv:2106.01539, https://arxiv.org/abs/2106.01539. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01539.Defs
public import PaperLib.Combinatorics.Domination.Product

/-!
# Connected-Component Decomposition for Perfect Roman Domination

Additivity of the perfect Roman domination number `SimpleGraph.perfectRomanDominationNumber`
over binary disjoint sums (`G ⊕g H`), finite indexed disjoint unions (`SimpleGraph.sigmaGraph`),
and connected components (`G.ConnectedComponent`), together with the corresponding graph
isomorphisms for `SimpleGraph.middleGraph` and the component decomposition of
`perfectMiddleRomanDomNumber` under standard Lean axioms.

## Main declarations

- **Perfect Roman domination over disjoint sums**: `isPerfectRomanDomination_sum_iff`,
  `perfectRomanDominationNumber_sum`, `isPerfectRomanDomination_sigmaGraph_iff`,
  `perfectRomanDominationNumber_sigmaGraph`,
  `perfectRomanDominationNumber_eq_sum_connectedComponents`,
  `perfectRomanDominationNumber_eq_sum_toSimpleGraph`.
- **Middle graphs of sums and components**: `middleGraphSumIso`, `edgeSetSigmaEquiv`,
  `middleGraphSigmaIso`, `middleGraphConnectedComponentsIso`,
  `perfectMiddleRomanDomNumber_sum`, `perfectMiddleRomanDomNumber_sigmaGraph`,
  `perfectMiddleRomanDomNumber_eq_sum_connectedComponents`,
  `perfectMiddleRomanDomNumber_eq_sum_toSimpleGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.01539v1`, Section 2):
- Proposition 2.1 (`\label{pro-0}`, `main.tex` L159–162):
  `perfectRomanDominationNumber_eq_sum_connectedComponents` and
  `perfectRomanDominationNumber_eq_sum_toSimpleGraph`.
- Connected-component reduction for middle graphs (`main.tex` L176–177): `middleGraphSumIso`,
  `middleGraphSigmaIso`, `middleGraphConnectedComponentsIso`, `perfectMiddleRomanDomNumber_sum`,
  `perfectMiddleRomanDomNumber_eq_sum_connectedComponents`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2106_01539

open SimpleGraph

/-! ### 1. Perfect Roman Domination over Disjoint Sums and Components -/

section PerfectRomanComponents

/-- A weight function `f : V ⊕ W → ℕ` is a perfect Roman dominating function on `G ⊕g H` iff
its left and right restrictions are perfect Roman dominating functions on `G` and `H`. -/
theorem isPerfectRomanDomination_sum_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V ⊕ W → ℕ) :
    (G ⊕g H).IsPerfectRomanDomination f ↔
      G.IsPerfectRomanDomination (f ∘ Sum.inl) ∧
        H.IsPerfectRomanDomination (f ∘ Sum.inr) := by
  simp only [SimpleGraph.isPerfectRomanDomination_iff, Function.comp_apply]
  refine ⟨fun ⟨hle, hzero⟩ ↦ ⟨⟨fun v ↦ hle (.inl v), fun u hu ↦ ?_⟩,
      ⟨fun w ↦ hle (.inr w), fun u hu ↦ ?_⟩⟩,
    fun ⟨⟨hleG, hG⟩, ⟨hleH, hH⟩⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨y, ⟨hy2, hadj⟩, huniq⟩ := hzero (.inl u) hu
    rcases y with v | w
    · refine ⟨v, ⟨hy2, sum_adj_inl.mp hadj⟩, fun v' ⟨hv'2, hadj'⟩ ↦ ?_⟩
      exact Sum.inl.inj (huniq (.inl v') ⟨hv'2, sum_adj_inl.mpr hadj'⟩)
    · simp at hadj
  · obtain ⟨y, ⟨hy2, hadj⟩, huniq⟩ := hzero (.inr u) hu
    rcases y with v | w
    · simp at hadj
    · refine ⟨w, ⟨hy2, sum_adj_inr.mp hadj⟩, fun w' ⟨hw'2, hadj'⟩ ↦ ?_⟩
      exact Sum.inr.inj (huniq (.inr w') ⟨hw'2, sum_adj_inr.mpr hadj'⟩)
  · rintro (v | w)
    · exact hleG v
    · exact hleH w
  · rintro (u | u) hu
    · obtain ⟨v, ⟨hv2, hadj⟩, huniq⟩ := hG u hu
      refine ⟨.inl v, ⟨hv2, sum_adj_inl.mpr hadj⟩, ?_⟩
      rintro (v' | w') ⟨hy2, hadj'⟩
      · exact congrArg Sum.inl (huniq v' ⟨hy2, sum_adj_inl.mp hadj'⟩)
      · simp at hadj'
    · obtain ⟨w, ⟨hw2, hadj⟩, huniq⟩ := hH u hu
      refine ⟨.inr w, ⟨hw2, sum_adj_inr.mpr hadj⟩, ?_⟩
      rintro (v' | w') ⟨hy2, hadj'⟩
      · simp at hadj'
      · exact congrArg Sum.inr (huniq w' ⟨hy2, sum_adj_inr.mp hadj'⟩)

/-- The perfect Roman domination number is additive over binary disjoint sums:
$\gamma_{pR}(G \oplus H) = \gamma_{pR}(G) + \gamma_{pR}(H)$. -/
theorem perfectRomanDominationNumber_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).perfectRomanDominationNumber =
      G.perfectRomanDominationNumber + H.perfectRomanDominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f₁, hf₁, hsum₁⟩ :=
      G.exists_isPerfectRomanDomination_sum_eq_perfectRomanDominationNumber
    obtain ⟨f₂, hf₂, hsum₂⟩ :=
      H.exists_isPerfectRomanDomination_sum_eq_perfectRomanDominationNumber
    have hf : (G ⊕g H).IsPerfectRomanDomination (Sum.elim f₁ f₂) :=
      (isPerfectRomanDomination_sum_iff G H (Sum.elim f₁ f₂)).mpr ⟨hf₁, hf₂⟩
    exact ((G ⊕g H).perfectRomanDominationNumber_le_of_isPerfectRomanDomination hf).trans_eq
      (by simp [Fintype.sum_sum_type, hsum₁, hsum₂])
  · obtain ⟨f, hf, hsum⟩ :=
      (G ⊕g H).exists_isPerfectRomanDomination_sum_eq_perfectRomanDominationNumber
    have hLR := (isPerfectRomanDomination_sum_iff G H f).mp hf
    have h₁ := G.perfectRomanDominationNumber_le_of_isPerfectRomanDomination hLR.1
    have h₂ := H.perfectRomanDominationNumber_le_of_isPerfectRomanDomination hLR.2
    rw [← hsum, Fintype.sum_sum_type]
    exact Nat.add_le_add h₁ h₂

/-- A weight function `f` on `sigmaGraph G` is a perfect Roman dominating function iff its
restriction to each summand `G i` is a perfect Roman dominating function. -/
theorem isPerfectRomanDomination_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (f : (Σ i, W i) → ℕ) :
    (sigmaGraph G).IsPerfectRomanDomination f ↔
      ∀ i, (G i).IsPerfectRomanDomination fun u ↦ f ⟨i, u⟩ := by
  simp only [SimpleGraph.isPerfectRomanDomination_iff]
  refine ⟨fun ⟨hle, hzero⟩ i ↦ ⟨fun u ↦ hle ⟨i, u⟩, fun u hu ↦ ?_⟩,
    fun h ↦ ⟨fun ⟨i, u⟩ ↦ (h i).1 u, fun ⟨i, u⟩ hu ↦ ?_⟩⟩
  · obtain ⟨⟨j, v⟩, ⟨hv2, hadj⟩, huniq⟩ := hzero ⟨i, u⟩ hu
    obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u v).mp hadj
    refine ⟨v, ⟨hv2, hadj'⟩, fun v' ⟨hv'2, hadj''⟩ ↦ ?_⟩
    have heq : (⟨i, v'⟩ : Σ k, W k) = ⟨i, v⟩ :=
      huniq ⟨i, v'⟩ ⟨hv'2, (sigmaGraph_adj_mk_mk G u v').mpr hadj''⟩
    exact eq_of_heq (Sigma.ext_iff.mp heq).2
  · obtain ⟨v, ⟨hv2, hadj⟩, huniq⟩ := (h i).2 u hu
    refine ⟨⟨i, v⟩, ⟨hv2, (sigmaGraph_adj_mk_mk G u v).mpr hadj⟩, ?_⟩
    rintro ⟨j, v'⟩ ⟨hv'2, hadj'⟩
    obtain ⟨rfl, hadj''⟩ := (sigmaGraph_adj_mk G u v').mp hadj'
    exact congrArg (Sigma.mk i) (huniq v' ⟨hv'2, hadj''⟩)

/-- The perfect Roman domination number is additive over finite indexed disjoint unions:
$\gamma_{pR}(\bigsqcup_i G_i) = \sum_i \gamma_{pR}(G_i)$. -/
theorem perfectRomanDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).perfectRomanDominationNumber =
      ∑ i : ι, (G i).perfectRomanDominationNumber := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Fintype (U i)] (H : ∀ i, SimpleGraph (U i)),
        (sigmaGraph H).perfectRomanDominationNumber =
          ∑ i : α, (H i).perfectRomanDominationNumber)
    ?_ ?_ ?_ ι W G
  · intro α β _ e ih U _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := (sigmaGraphCongrIso e fun i ↦
      (Iso.refl : H (e i) ≃g H (e i))).perfectRomanDominationNumber_eq
    rw [← heq, ih (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro U _ H
    simp
  · intro α _ ih U _ H
    rw [(sigmaGraphOptionIso H).perfectRomanDominationNumber_eq,
      perfectRomanDominationNumber_sum,
      ih (fun i ↦ U (some i)) (fun i ↦ H (some i)), Fintype.sum_option]

/-- The perfect Roman domination number of a finite graph equals the sum of the perfect Roman
domination numbers of its connected components. -/
theorem perfectRomanDominationNumber_eq_sum_connectedComponents {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.perfectRomanDominationNumber =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).perfectRomanDominationNumber := by
  rw [G.connectedComponentSigmaIso.perfectRomanDominationNumber_eq,
    perfectRomanDominationNumber_sigmaGraph]
  rfl

/-- Connected-component additivity of the perfect Roman domination number stated via
`ConnectedComponent.toSimpleGraph`. -/
theorem perfectRomanDominationNumber_eq_sum_toSimpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c] :
    G.perfectRomanDominationNumber =
      ∑ c : G.ConnectedComponent, c.toSimpleGraph.perfectRomanDominationNumber := by
  rw [G.connectedComponentSigmaIso.perfectRomanDominationNumber_eq,
    perfectRomanDominationNumber_sigmaGraph]

end PerfectRomanComponents

/-! ### 2. Middle Graphs of Disjoint Sums and Connected Components -/

section MiddleComponents

private def middleGraphSumEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    ((V ⊕ W) ⊕ (G ⊕g H).edgeSet) ≃ ((V ⊕ G.edgeSet) ⊕ (W ⊕ H.edgeSet)) where
  toFun
    | .inl (.inl v) => .inl (.inl v)
    | .inl (.inr w) => .inr (.inl w)
    | .inr e =>
        Sum.elim (fun eG ↦ .inl (.inr eG)) (fun eH ↦ .inr (.inr eH)) (edgeSetSumEquiv e)
  invFun
    | .inl (.inl v) => .inl (.inl v)
    | .inl (.inr eG) => .inr (edgeSetSumEquiv.symm (.inl eG))
    | .inr (.inl w) => .inl (.inr w)
    | .inr (.inr eH) => .inr (edgeSetSumEquiv.symm (.inr eH))
  left_inv := by
    rintro ((v | w) | e)
    · rfl
    · rfl
    · dsimp only
      rcases he : edgeSetSumEquiv e with eG | eH
      · rw [Sum.elim_inl]
        dsimp only
        rw [← he, Equiv.symm_apply_apply]
      · rw [Sum.elim_inr]
        dsimp only
        rw [← he, Equiv.symm_apply_apply]
  right_inv := by
    rintro ((v | eG) | (w | eH)) <;> simp

private lemma middleGraphSumEquiv_symm_adj_iff {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (x y : (V ⊕ G.edgeSet) ⊕ (W ⊕ H.edgeSet)) :
    (G ⊕g H).middleGraph.Adj ((middleGraphSumEquiv G H).symm x)
        ((middleGraphSumEquiv G H).symm y) ↔
      (G.middleGraph ⊕g H.middleGraph).Adj x y := by
  rcases x with (v | eG) | (w | eH) <;> rcases y with (v' | eG') | (w' | eH')
  · simp [middleGraphSumEquiv]
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inl_inr,
      coe_edgeSetSumEquiv_symm_inl, Sym2.mem_map, sum_adj]
    exact ⟨fun ⟨a, ha, h⟩ ↦ Sum.inl.inj h ▸ ha, fun hv ↦ ⟨v, hv, rfl⟩⟩
  · simp [middleGraphSumEquiv]
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inl_inr,
      coe_edgeSetSumEquiv_symm_inr, Sym2.mem_map, sum_adj]
    simp
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inr_inl,
      coe_edgeSetSumEquiv_symm_inl, Sym2.mem_map, sum_adj]
    exact ⟨fun ⟨a, ha, h⟩ ↦ Sum.inl.inj h ▸ ha, fun hv' ↦ ⟨v', hv', rfl⟩⟩
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inr_inr,
      coe_edgeSetSumEquiv_symm_inl, Sym2.mem_map, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      Sum.inl.injEq, sum_adj]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      exact ⟨a, ha, Sum.inl.inj hab ▸ hb⟩
    · rintro ⟨a, ha₁, ha₂⟩
      exact ⟨.inl a, ⟨a, ha₁, rfl⟩, ⟨a, ha₂, rfl⟩⟩
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inr_inl,
      coe_edgeSetSumEquiv_symm_inl, Sym2.mem_map, sum_adj]
    simp
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inr_inr,
      coe_edgeSetSumEquiv_symm_inl, coe_edgeSetSumEquiv_symm_inr, Sym2.mem_map, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, sum_adj, iff_false, not_and, not_exists]
    rintro _ _ ⟨_, _, rfl⟩ _ _ h
    cases h
  · simp [middleGraphSumEquiv]
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inl_inr,
      coe_edgeSetSumEquiv_symm_inl, Sym2.mem_map, sum_adj]
    simp
  · simp [middleGraphSumEquiv]
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inl_inr,
      coe_edgeSetSumEquiv_symm_inr, Sym2.mem_map, sum_adj]
    exact ⟨fun ⟨a, ha, h⟩ ↦ Sum.inr.inj h ▸ ha, fun hw ↦ ⟨w, hw, rfl⟩⟩
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inr_inl,
      coe_edgeSetSumEquiv_symm_inr, Sym2.mem_map, sum_adj]
    simp
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inr_inr,
      coe_edgeSetSumEquiv_symm_inr, coe_edgeSetSumEquiv_symm_inl, Sym2.mem_map, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, sum_adj, iff_false, not_and, not_exists]
    rintro _ _ ⟨_, _, rfl⟩ _ _ h
    cases h
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inr_inl,
      coe_edgeSetSumEquiv_symm_inr, Sym2.mem_map, sum_adj]
    exact ⟨fun ⟨a, ha, h⟩ ↦ Sum.inr.inj h ▸ ha, fun hw' ↦ ⟨w', hw', rfl⟩⟩
  · simp only [middleGraphSumEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inr_inr,
      coe_edgeSetSumEquiv_symm_inr, Sym2.mem_map, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      Sum.inr.injEq, sum_adj]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      exact ⟨a, ha, Sum.inr.inj hab ▸ hb⟩
    · rintro ⟨a, ha₁, ha₂⟩
      exact ⟨.inr a, ⟨a, ha₁, rfl⟩, ⟨a, ha₂, rfl⟩⟩

/-- The middle graph of a binary disjoint sum `G ⊕g H` is canonically isomorphic to the disjoint
sum `G.middleGraph ⊕g H.middleGraph`. -/
def middleGraphSumIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).middleGraph ≃g G.middleGraph ⊕g H.middleGraph where
  toEquiv := middleGraphSumEquiv G H
  map_rel_iff' := by
    intro a b
    have h := (middleGraphSumEquiv_symm_adj_iff G H
      (middleGraphSumEquiv G H a) (middleGraphSumEquiv G H b)).symm
    simpa only [Equiv.symm_apply_apply] using h

@[simp]
lemma middleGraphSumIso_apply_inl_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) :
    middleGraphSumIso G H (.inl (.inl v)) = .inl (.inl v) := by rfl

@[simp]
lemma middleGraphSumIso_apply_inl_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) :
    middleGraphSumIso G H (.inl (.inr w)) = .inr (.inl w) := by rfl

@[simp]
lemma middleGraphSumIso_apply_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : (G ⊕g H).edgeSet) :
    middleGraphSumIso G H (.inr e) =
      Sum.elim (fun eG ↦ .inl (.inr eG)) (fun eH ↦ .inr (.inr eH)) (edgeSetSumEquiv e) := by
  rfl

@[simp]
lemma middleGraphSumIso_symm_apply_inl_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) :
    (middleGraphSumIso G H).symm (.inl (.inl v)) = .inl (.inl v) := by rfl

@[simp]
lemma middleGraphSumIso_symm_apply_inl_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G.edgeSet) :
    (middleGraphSumIso G H).symm (.inl (.inr e)) = .inr (edgeSetSumEquiv.symm (.inl e)) := by rfl

@[simp]
lemma middleGraphSumIso_symm_apply_inr_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) :
    (middleGraphSumIso G H).symm (.inr (.inl w)) = .inl (.inr w) := by rfl

@[simp]
lemma middleGraphSumIso_symm_apply_inr_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : H.edgeSet) :
    (middleGraphSumIso G H).symm (.inr (.inr e)) = .inr (edgeSetSumEquiv.symm (.inr e)) := by rfl

private def edgeSetSigmaToFun {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (x y : Σ i, W i) (h : (sigmaGraph G).Adj x y) : Σ i, (G i).edgeSet :=
  ⟨x.1, ⟨s(x.2, h.1 ▸ y.2), h.2⟩⟩

private lemma edgeSetSigmaToFun_symm {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (x y : Σ i, W i) (h : (sigmaGraph G).Adj x y) :
    edgeSetSigmaToFun G x y h = edgeSetSigmaToFun G y x h.symm := by
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, v⟩
  obtain ⟨hij, hadj⟩ := h
  dsimp only at hij
  subst hij
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact Subtype.ext Sym2.eq_swap

private lemma mem_edgeSet_map_sigmaMk {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    {i : ι} {e : Sym2 (W i)} (he : e ∈ (G i).edgeSet) :
    e.map (Sigma.mk i) ∈ (sigmaGraph G).edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.map_mk, mem_edgeSet]
  exact (sigmaGraph_adj_mk_mk G u v).mpr ((G i).mem_edgeSet.mp he)

private def edgeSetSigmaTo {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (e : (sigmaGraph G).edgeSet) : Σ i, (G i).edgeSet :=
  e.1.fromRelNdrec (sym := (sigmaGraph G).symm) e.2 (edgeSetSigmaToFun G)
    (edgeSetSigmaToFun_symm G)

private lemma edgeSetSigmaTo_mk {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (i : ι) {u v : W i} (h : s(⟨i, u⟩, ⟨i, v⟩) ∈ (sigmaGraph G).edgeSet) :
    edgeSetSigmaTo G ⟨s(⟨i, u⟩, ⟨i, v⟩), h⟩ =
      ⟨i, ⟨s(u, v), (sigmaGraph_adj_mk_mk G u v).mp ((sigmaGraph G).mem_edgeSet.mp h)⟩⟩ :=
  Sym2.fromRelNdrec_mk ((sigmaGraph G).mem_edgeSet.mp h) (edgeSetSigmaToFun G)
    (edgeSetSigmaToFun_symm G)

private lemma edgeSetSigmaTo_map {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (i : ι) (s : Sym2 (W i)) (hs : s ∈ (G i).edgeSet) :
    edgeSetSigmaTo G ⟨s.map (Sigma.mk i), mem_edgeSet_map_sigmaMk G hs⟩ = ⟨i, ⟨s, hs⟩⟩ := by
  induction s using Sym2.ind with | _ u v =>
  exact edgeSetSigmaTo_mk G i _

/-- The edges of an indexed disjoint union `sigmaGraph G` are in canonical bijection with the
dependent sum of the edge sets `Σ i, (G i).edgeSet`. -/
def edgeSetSigmaEquiv {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).edgeSet ≃ Σ i, (G i).edgeSet where
  toFun := edgeSetSigmaTo G
  invFun
    | ⟨i, ⟨e, he⟩⟩ => ⟨e.map (Sigma.mk i), mem_edgeSet_map_sigmaMk G he⟩
  left_inv := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with | _ x y =>
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    obtain ⟨rfl, _⟩ := (sigmaGraph_adj_mk G u v).mp hs
    exact Subtype.ext (congrArg (fun p : Σ i, (G i).edgeSet ↦ (p.2 : Sym2 (W p.1)).map
      (Sigma.mk p.1)) (edgeSetSigmaTo_mk G i hs) |>.trans rfl)
  right_inv
    | ⟨i, ⟨s, hs⟩⟩ => edgeSetSigmaTo_map G i s hs

@[simp]
lemma coe_edgeSetSigmaEquiv_symm {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (i : ι) (e : (G i).edgeSet) :
    ((edgeSetSigmaEquiv G).symm ⟨i, e⟩ : Sym2 (Σ k, W k)) =
      (e : Sym2 (W i)).map (Sigma.mk i) := by
  rfl

private def middleGraphSigmaEquiv {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    ((Σ i, W i) ⊕ (sigmaGraph G).edgeSet) ≃ Σ i, (W i ⊕ (G i).edgeSet) where
  toFun := Sum.elim (fun x ↦ ⟨x.1, .inl x.2⟩)
    (fun e ↦ ⟨(edgeSetSigmaEquiv G e).1, .inr (edgeSetSigmaEquiv G e).2⟩)
  invFun p := match p.2 with
    | .inl u => .inl ⟨p.1, u⟩
    | .inr e => .inr ((edgeSetSigmaEquiv G).symm ⟨p.1, e⟩)
  left_inv := by
    rintro (⟨i, u⟩ | e)
    · rfl
    · exact congrArg Sum.inr (Equiv.symm_apply_apply (edgeSetSigmaEquiv G) e)
  right_inv := by
    rintro ⟨i, u | e⟩
    · rfl
    · dsimp only
      rw [Sum.elim_inr, Equiv.apply_symm_apply]

private lemma middleGraphSigmaEquiv_symm_adj_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (x y : Σ i, (W i ⊕ (G i).edgeSet)) :
    (sigmaGraph G).middleGraph.Adj ((middleGraphSigmaEquiv G).symm x)
        ((middleGraphSigmaEquiv G).symm y) ↔
      (sigmaGraph fun i ↦ (G i).middleGraph).Adj x y := by
  rcases x with ⟨i, u | e₁⟩ <;> rcases y with ⟨j, v | e₂⟩
  · constructor
    · intro hadj
      simp [middleGraphSigmaEquiv] at hadj
    · intro hadj
      obtain ⟨hij, hadj'⟩ := (sigmaGraph_adj_mk (fun k ↦ (G k).middleGraph)
        (Sum.inl u) (Sum.inl v)).mp hadj
      subst hij
      exact False.elim ((middleGraph_adj_inl_inl (G i) u v).mp hadj')
  · constructor
    · intro hadj
      rw [middleGraphSigmaEquiv, Equiv.coe_fn_symm_mk] at hadj
      simp only [middleGraph_adj_inl_inr, coe_edgeSetSigmaEquiv_symm, Sym2.mem_map] at hadj
      obtain ⟨w, hw, hweq⟩ := hadj
      obtain ⟨rfl, hw'⟩ := Sigma.mk.inj hweq
      subst hw'
      exact (sigmaGraph_adj_mk (fun k ↦ (G k).middleGraph)
        (Sum.inl w) (Sum.inr e₂)).mpr ⟨rfl, hw⟩
    · intro hadj
      obtain ⟨hij, hadj'⟩ := (sigmaGraph_adj_mk (fun k ↦ (G k).middleGraph)
        (Sum.inl u) (Sum.inr e₂)).mp hadj
      subst hij
      simpa [middleGraphSigmaEquiv, Sym2.mem_map] using hadj'
  · constructor
    · intro hadj
      rw [middleGraphSigmaEquiv, Equiv.coe_fn_symm_mk] at hadj
      simp only [middleGraph_adj_inr_inl, coe_edgeSetSigmaEquiv_symm, Sym2.mem_map] at hadj
      obtain ⟨w, hw, hweq⟩ := hadj
      obtain ⟨rfl, hw'⟩ := Sigma.mk.inj hweq
      subst hw'
      exact (sigmaGraph_adj_mk (fun k ↦ (G k).middleGraph)
        (Sum.inr e₁) (Sum.inl w)).mpr ⟨rfl, hw⟩
    · intro hadj
      obtain ⟨hij, hadj'⟩ := (sigmaGraph_adj_mk (fun k ↦ (G k).middleGraph)
        (Sum.inr e₁) (Sum.inl v)).mp hadj
      subst hij
      simpa [middleGraphSigmaEquiv, Sym2.mem_map] using hadj'
  · constructor
    · intro hadj
      rw [middleGraphSigmaEquiv, Equiv.coe_fn_symm_mk] at hadj
      simp only [middleGraph_adj_inr_inr, coe_edgeSetSigmaEquiv_symm, Sym2.mem_map, ne_eq,
        EmbeddingLike.apply_eq_iff_eq] at hadj
      rcases hadj with ⟨hne, ⟨k, z⟩, ⟨w₁, hw₁, heq₁⟩, ⟨w₂, hw₂, heq₂⟩⟩
      obtain ⟨rfl, hw₁'⟩ := Sigma.mk.inj heq₁
      obtain ⟨rfl, hw₂'⟩ := Sigma.mk.inj heq₂
      have hw₁'' : w₁ = z := eq_of_heq hw₁'
      have hw₂'' : w₂ = z := eq_of_heq hw₂'
      rw [hw₁''] at hw₁
      rw [hw₂''] at hw₂
      refine (sigmaGraph_adj_mk (fun k ↦ (G k).middleGraph)
        (Sum.inr e₁) (Sum.inr e₂)).mpr ⟨rfl, ?_⟩
      refine (middleGraph_adj_inr_inr _ _ _).mpr ⟨fun h ↦ hne (congrArg (Sigma.mk _) h), ?_⟩
      exact ⟨z, hw₁, hw₂⟩
    · intro hadj
      obtain ⟨hij, hadj'⟩ := (sigmaGraph_adj_mk (fun k ↦ (G k).middleGraph)
        (Sum.inr e₁) (Sum.inr e₂)).mp hadj
      subst hij
      obtain ⟨hne, w, hw₁, hw₂⟩ := (middleGraph_adj_inr_inr _ _ _).mp hadj'
      simp only [middleGraphSigmaEquiv, Equiv.coe_fn_symm_mk, middleGraph_adj_inr_inr,
        coe_edgeSetSigmaEquiv_symm, Sym2.mem_map, ne_eq, EmbeddingLike.apply_eq_iff_eq]
      refine ⟨fun h ↦ hne (eq_of_heq (Sigma.ext_iff.mp h).2), ⟨⟨i, w⟩, ?_, ?_⟩⟩
      · exact ⟨w, hw₁, rfl⟩
      · exact ⟨w, hw₂, rfl⟩

/-- The middle graph of an indexed disjoint union `sigmaGraph G` is canonically isomorphic to
the indexed disjoint union of the middle graphs `(G i).middleGraph`. -/
def middleGraphSigmaIso {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).middleGraph ≃g sigmaGraph fun i ↦ (G i).middleGraph where
  toEquiv := middleGraphSigmaEquiv G
  map_rel_iff' := by
    intro a b
    have h := (middleGraphSigmaEquiv_symm_adj_iff G
      (middleGraphSigmaEquiv G a) (middleGraphSigmaEquiv G b)).symm
    simpa only [Equiv.symm_apply_apply] using h

@[simp]
lemma middleGraphSigmaIso_apply_inl {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (i : ι) (u : W i) :
    middleGraphSigmaIso G (.inl ⟨i, u⟩) = ⟨i, .inl u⟩ := by rfl

@[simp]
lemma middleGraphSigmaIso_apply_inr {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (e : (sigmaGraph G).edgeSet) :
    middleGraphSigmaIso G (.inr e) =
      ⟨(edgeSetSigmaEquiv G e).1, .inr (edgeSetSigmaEquiv G e).2⟩ := by rfl

@[simp]
lemma middleGraphSigmaIso_symm_apply_inl {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (i : ι) (u : W i) :
    (middleGraphSigmaIso G).symm ⟨i, .inl u⟩ = .inl ⟨i, u⟩ := by rfl

@[simp]
lemma middleGraphSigmaIso_symm_apply_inr {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (i : ι) (e : (G i).edgeSet) :
    (middleGraphSigmaIso G).symm ⟨i, .inr e⟩ = .inr ((edgeSetSigmaEquiv G).symm ⟨i, e⟩) := by rfl

/-- Every graph's middle graph is canonically isomorphic to the indexed disjoint union of the
middle graphs of its connected components. -/
def middleGraphConnectedComponentsIso {V : Type*} (G : SimpleGraph V) :
    G.middleGraph ≃g sigmaGraph fun c : G.ConnectedComponent ↦ c.toSimpleGraph.middleGraph :=
  G.connectedComponentSigmaIso.middleGraph.trans
    (middleGraphSigmaIso fun c : G.ConnectedComponent ↦ c.toSimpleGraph)

@[simp]
lemma middleGraphConnectedComponentsIso_apply_inl {V : Type*} (G : SimpleGraph V) (v : V) :
    middleGraphConnectedComponentsIso G (.inl v) =
      ⟨G.connectedComponentMk v, .inl ⟨v, rfl⟩⟩ := by rfl

@[simp]
lemma middleGraphConnectedComponentsIso_symm_apply_inl {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (v : c) :
    (middleGraphConnectedComponentsIso G).symm ⟨c, .inl v⟩ = .inl v.1 := by rfl

/-- The perfect middle Roman domination number is additive over binary disjoint sums:
$\gamma_{pR}^\star(G \oplus H) = \gamma_{pR}^\star(G) + \gamma_{pR}^\star(H)$. -/
theorem perfectMiddleRomanDomNumber_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    perfectMiddleRomanDomNumber (G ⊕g H) =
      perfectMiddleRomanDomNumber G + perfectMiddleRomanDomNumber H := by
  let _ : Fintype (G ⊕g H).edgeSet := Fintype.ofFinite (G ⊕g H).edgeSet
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber,
    perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber,
    perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber,
    (middleGraphSumIso G H).perfectRomanDominationNumber_eq,
    perfectRomanDominationNumber_sum]

/-- The perfect middle Roman domination number is additive over finite indexed disjoint unions:
$\gamma_{pR}^\star(\bigsqcup_i G_i) = \sum_i \gamma_{pR}^\star(G_i)$. -/
theorem perfectMiddleRomanDomNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    perfectMiddleRomanDomNumber (sigmaGraph G) =
      ∑ i : ι, perfectMiddleRomanDomNumber (G i) := by
  classical
  let _ : Fintype (sigmaGraph G).edgeSet := Fintype.ofFinite (sigmaGraph G).edgeSet
  let _ : ∀ i, Fintype (G i).edgeSet := fun i ↦ Fintype.ofFinite (G i).edgeSet
  rw [perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber,
    (middleGraphSigmaIso G).perfectRomanDominationNumber_eq,
    perfectRomanDominationNumber_sigmaGraph]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (perfectMiddleRomanDomNumber_eq_perfectRomanDominationNumber (G i)).symm

/-- The perfect middle Roman domination number of a finite graph equals the sum of the perfect
middle Roman domination numbers of its connected components. -/
theorem perfectMiddleRomanDomNumber_eq_sum_connectedComponents {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    perfectMiddleRomanDomNumber G =
      ∑ c : G.ConnectedComponent, perfectMiddleRomanDomNumber (G.induce c.supp) := by
  rw [perfectMiddleRomanDomNumber_eq_of_iso G.connectedComponentSigmaIso,
    perfectMiddleRomanDomNumber_sigmaGraph]
  rfl

/-- Connected-component additivity of `perfectMiddleRomanDomNumber` stated via
`ConnectedComponent.toSimpleGraph`. -/
theorem perfectMiddleRomanDomNumber_eq_sum_toSimpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c] :
    perfectMiddleRomanDomNumber G =
      ∑ c : G.ConnectedComponent, perfectMiddleRomanDomNumber c.toSimpleGraph := by
  rw [perfectMiddleRomanDomNumber_eq_of_iso G.connectedComponentSigmaIso,
    perfectMiddleRomanDomNumber_sigmaGraph]

end MiddleComponents

end Papers.arxiv_2106_01539
