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

public import Papers.arxiv_2105_15181.HigherBruhatRecursion

/-!
# Third Higher Bruhat Order for Saturated Paths (`arXiv:2105.15181v1`, §4.1)

Formalization of Section 4.1 (`DGH:ssec:BPaths`, `GenBruhat.tex`,
lines 13–107) of Daniel Hothem, *Extending Higher Bruhat Orders to non-longest words in $S_n$*
(`arXiv:2105.15181v1`): covering characterizations (`covBy_realizableSet_iff`,
`covBy_pathIntervalSet_iff`, `covBy_pathBruhatOrder_iff`, `covBy_secondBruhatOrder_iff`), maximal
chains and full-packet orders $\mathcal{O}_F$ (`PathBruhatMaxChain`, `SecondBruhatMaxChain`,
`maxChainFullOrders`), prefix extension by $\rho_s$ (`DGH:lem:OextA`, `prependSuffixFinsetOrder`,
`admOrdersSuffixBeforeFull`, `extendFullOrder`, `extendedFullOrders`, and converse decomposition),
and choice independence / third Bruhat order $B_3(J)$ (`DGH:lem:choice`, `DGH:cor:choice`,
`DGH:def:J1Higher`, `DGH:eq:maxinv`, `ThirdBruhatOrder`, `ThirdPathBruhatOrder`,
`thirdBruhatOrderIsoPath`, `mem_thirdBruhatImage_iff_invSetOnQ_subset`, `rMinThird`,
`thirdBruhatOrder_ranked`, `flowchartMap`, `flowchartMap_indep`, `flowchartMap_surjective`, and
`flowchart_commutes`). All results use standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat

/-! ### Covering Characterizations -/

section CoveringRelations

private lemma orderIso_covBy_iff {β γ : Type*} [Preorder β] [Preorder γ] (e : β ≃o γ)
    {a b : β} : e a ⋖ e b ↔ a ⋖ b :=
  ⟨fun ⟨hlt, hm⟩ ↦ ⟨e.lt_iff_lt.mp hlt, fun _ h1 h2 ↦ hm (e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩,
   fun ⟨hlt, hm⟩ ↦ ⟨e.lt_iff_lt.mpr hlt, fun c h1 h2 ↦ hm (c := e.symm c)
     (e.lt_iff_lt.mp (by simpa using h1)) (e.lt_iff_lt.mp (by simpa using h2))⟩⟩

variable {α : Type*} [LinearOrder α] {V : Finset α}

private lemma card_lt_of_realizableSet_lt {m : ℕ} {U₁ U₂ : RealizableSet V m} (h : U₁ < U₂) :
    U₁.1.card < U₂.1.card := by
  by_contra hge
  exact h.ne (Subtype.ext (Finset.eq_of_subset_of_card_le (subset_of_singleStepLE h.le) (by omega)))

/-- Covering in `RealizableSet V m` coincides with `SingleStepCov`. -/
theorem covBy_realizableSet_iff {m : ℕ} {U₁ U₂ : RealizableSet V m} :
    U₁ ⋖ U₂ ↔ SingleStepCov U₁ U₂ := by
  refine ⟨fun hcov ↦ ?_, fun hstep ↦ ?_⟩
  · rcases Relation.ReflTransGen.cases_head hcov.1.le with rfl | ⟨W, hstep, hrest⟩
    · exact absurd rfl hcov.1.ne
    · have hlt1 : U₁ < W := lt_of_le_of_ne (Relation.ReflTransGen.single hstep) fun heq ↦ by
        have hc := hstep.2; rw [← heq] at hc; omega
      have hWU2 : W = U₂ := by by_contra hne; exact hcov.2 hlt1 (lt_of_le_of_ne hrest hne)
      exact hWU2 ▸ hstep
  · refine ⟨lt_of_le_of_ne (Relation.ReflTransGen.single hstep) fun heq ↦ ?_, fun _ h1 h2 ↦ ?_⟩
    · have hc := hstep.2; rw [heq] at hc; omega
    · have := card_lt_of_realizableSet_lt h1; have := card_lt_of_realizableSet_lt h2
      have := hstep.2; omega

/-- Covering in `PathIntervalSet V k J` coincides with `SingleStepCov` on underlying sets. -/
theorem covBy_pathIntervalSet_iff {k : ℕ} {J : Finset (Finset α)}
    {K₁ K₂ : PathIntervalSet V k J} : K₁ ⋖ K₂ ↔ SingleStepCov K₁.1 K₂.1 := by
  refine ⟨fun hcov ↦ ?_, fun hstep ↦ ?_⟩
  · have hlt : K₁.1 < K₂.1 := lt_of_le_of_ne hcov.1.le fun heq ↦ hcov.1.ne (Subtype.ext heq)
    rcases Relation.ReflTransGen.cases_head hlt.le with heq | ⟨W, hstep, hrest⟩
    · exact absurd heq hlt.ne
    · let WK : PathIntervalSet V k J :=
        ⟨W, K₁.2.1.trans hstep.1, (subset_of_singleStepLE hrest).trans K₂.2.2⟩
      have hK1W : K₁ < WK := lt_of_le_of_ne (Relation.ReflTransGen.single hstep) fun heq ↦ by
        have hc := hstep.2; rw [← congrArg (fun x : PathIntervalSet V k J ↦ x.1.1.card) heq] at hc
        omega
      have hWK2 : WK = K₂ := by by_contra hne; exact hcov.2 hK1W (lt_of_le_of_ne hrest hne)
      exact (congrArg Subtype.val hWK2) ▸ hstep
  · have hcov := covBy_realizableSet_iff.mpr hstep
    exact ⟨lt_of_le_of_ne hcov.1.le fun heq ↦ hcov.1.ne (congrArg Subtype.val heq),
      fun _ h1 h2 ↦ hcov.2 (lt_of_le_of_ne h1.le fun heq ↦ h1.ne (Subtype.ext heq))
        (lt_of_le_of_ne h2.le fun heq ↦ h2.ne (Subtype.ext heq))⟩

/-- Covering in `PathBruhatOrder V k J` adds a single full packet of `J` to `pathInvSetQ`. -/
theorem covBy_pathBruhatOrder_iff {k : ℕ} [NeZero k] {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    {r₁ r₂ : PathBruhatOrder V k J} :
    r₁ ⋖ r₂ ↔ ∃ X ∈ fullPackets V (k + 1) J,
      X ∉ pathInvSetQ r₁ ∧ pathInvSetQ r₂ = insert X (pathInvSetQ r₁) := by
  rw [← orderIso_covBy_iff (pathZieglerOrderIso V k J hJsub hJ), covBy_pathIntervalSet_iff,
    singleStepCov_iff]; simp only [pathZieglerOrderIso_apply]
  refine ⟨fun ⟨X, _, hnot, hins⟩ ↦ ⟨X, ?_, hnot, hins⟩,
    fun ⟨X, hXF, hnot, hins⟩ ↦ ⟨X, fullPackets_subset hXF, hnot, hins⟩⟩
  exact (Finset.mem_union.mp (pathInvSetQ_subset_union_full r₂
    (hins ▸ Finset.mem_insert_self X _))).resolve_left
    fun hs ↦ hnot (suffixPackets_subset_pathInvSetQ r₁ hs)

/-- Covering in `SecondBruhatOrder V (k + 1) J` adds a single full packet of `J` to `invSetOnQ`. -/
theorem covBy_secondBruhatOrder_iff {k : ℕ} [NeZero k] {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    {r₁ r₂ : SecondBruhatOrder V (k + 1) J} :
    r₁ ⋖ r₂ ↔ ∃ X ∈ fullPackets V (k + 1) J,
      X ∉ invSetOnQ r₁ ∧ invSetOnQ r₂ = insert X (invSetOnQ r₁) := by
  rw [← orderIso_covBy_iff (secondBruhatOrderIsoPathBruhatOrder V k J hJsub hJ),
    covBy_pathBruhatOrder_iff hJsub hJ]; simp only [pathInvSetQ_secondBruhatOrderIsoPathBruhatOrder]

end CoveringRelations

/-! ### Maximal Chains and Full-Packet Orders $\mathcal{O}_F$ (`GenBruhat.tex:18-19`) -/

section MaximalChains

private lemma take_succ_toFinset {β : Type*} [DecidableEq β] (L : List β) {i : ℕ}
    (hi : i < L.length) : (L.take (i + 1)).toFinset = insert (L[i]'hi) (L.take i).toFinset := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.toFinset_append,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_comm,
    Finset.singleton_union]

private lemma finsetOrder_eq_of_take_toFinset_eq {β : Type*} [DecidableEq β] {S : Finset β}
    {f₁ f₂ : FinsetOrder S}
    (htake : ∀ j ≤ S.card, (f₁.toList.take j).toFinset = (f₂.toList.take j).toFinset) :
    f₁ = f₂ := by
  apply FinsetOrder.ext; have hl1 := f₁.length_toList; have hl2 := f₂.length_toList
  refine List.ext_getElem (hl1.trans hl2.symm) fun i hi1 hi2 ↦ ?_
  have hle : i + 1 ≤ S.card := hl1 ▸ hi1
  have hnot1 : f₁.toList[i]'hi1 ∉ (f₁.toList.take i).toFinset := fun hm ↦ by
    obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
    rw [List.length_take] at ht; rw [List.getElem_take] at hteq
    have := f₁.nodup.getElem_inj_iff.mp hteq; omega
  have heq : insert (f₁.toList[i]'hi1) (f₁.toList.take i).toFinset =
      insert (f₂.toList[i]'hi2) (f₁.toList.take i).toFinset := by
    rw [← take_succ_toFinset f₁.toList hi1, htake (i + 1) hle, take_succ_toFinset f₂.toList hi2,
      htake i (Nat.le_of_succ_le hle)]
  exact (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self _ _)).resolve_right hnot1

variable {α : Type*} [LinearOrder α]

/-- A maximal chain from `rMinPath` to `rMaxPath` in `PathBruhatOrder V k J`. -/
@[ext] structure PathBruhatMaxChain (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) where
  /-- Sequence of path equivalence classes along the maximal chain. -/
  chain : Fin ((fullPackets V (k + 1) J).card + 1) → PathBruhatOrder V k J
  /-- The chain begins at `rMinPath`. -/
  start_eq : chain 0 = rMinPath V k J hJsub hJ
  /-- The chain ends at `rMaxPath`. -/
  end_eq : chain ⟨(fullPackets V (k + 1) J).card, Nat.lt_succ_self _⟩ = rMaxPath V k J hJsub hJ
  /-- Adjacent classes along the chain form covering steps. -/
  step_cov : ∀ i : Fin (fullPackets V (k + 1) J).card, chain i.castSucc ⋖ chain i.succ

/-- A maximal chain from `rMinOn` to `rMaxOn` in `SecondBruhatOrder V (k + 1) J`. -/
@[ext] structure SecondBruhatMaxChain (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) where
  /-- Sequence of admissible `J`-order equivalence classes along the maximal chain. -/
  chain : Fin ((fullPackets V (k + 1) J).card + 1) → SecondBruhatOrder V (k + 1) J
  /-- The chain begins at `rMinOn`. -/
  start_eq : chain 0 = rMinOn V k J hJsub hJ
  /-- The chain ends at `rMaxOn`. -/
  end_eq : chain ⟨(fullPackets V (k + 1) J).card, Nat.lt_succ_self _⟩ = rMaxOn V k J hJsub hJ
  /-- Adjacent classes along the chain form covering steps. -/
  step_cov : ∀ i : Fin (fullPackets V (k + 1) J).card, chain i.castSucc ⋖ chain i.succ

@[simp] theorem secondBruhatOrderIsoPathBruhatOrder_rMinOn {V : Finset α} {k : ℕ} [NeZero k]
    {J : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    secondBruhatOrderIsoPathBruhatOrder V k J hJsub hJ (rMinOn V k J hJsub hJ) =
      rMinPath V k J hJsub hJ := pathBruhatOrder_inj (by simp)

@[simp] theorem secondBruhatOrderIsoPathBruhatOrder_rMaxOn {V : Finset α} {k : ℕ} [NeZero k]
    {J : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    secondBruhatOrderIsoPathBruhatOrder V k J hJsub hJ (rMaxOn V k J hJsub hJ) =
      rMaxPath V k J hJsub hJ := pathBruhatOrder_inj (by simp)

/-- Canonical bijection between `SecondBruhatMaxChain` and `PathBruhatMaxChain`. -/
noncomputable def secondBruhatMaxChainEquivPathBruhatMaxChain (V : Finset α) (k : ℕ) [NeZero k]
    (J : Finset (Finset α)) (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    SecondBruhatMaxChain V k J hJsub hJ ≃ PathBruhatMaxChain V k J hJsub hJ :=
  let e := secondBruhatOrderIsoPathBruhatOrder V k J hJsub hJ
  { toFun := fun c ↦
      { chain := fun i ↦ e (c.chain i)
        start_eq := by rw [c.start_eq, secondBruhatOrderIsoPathBruhatOrder_rMinOn]
        end_eq := by rw [c.end_eq, secondBruhatOrderIsoPathBruhatOrder_rMaxOn]
        step_cov := fun i ↦ (orderIso_covBy_iff e).mpr (c.step_cov i) }
    invFun := fun c ↦
      { chain := fun i ↦ e.symm (c.chain i)
        start_eq := invSetOnQ_injective (by omega) hJsub hJ
          ((invSetOnQ_secondBruhatOrderIsoPathBruhatOrder_symm hJsub hJ _).trans
            (by rw [c.start_eq, rMinPath_invSet, rMinOn_invSet]))
        end_eq := invSetOnQ_injective (by omega) hJsub hJ
          ((invSetOnQ_secondBruhatOrderIsoPathBruhatOrder_symm hJsub hJ _).trans
            (by rw [c.end_eq, rMaxPath_invSet, rMaxOn_invSet]))
        step_cov := fun i ↦ (orderIso_covBy_iff e.symm).mpr (c.step_cov i) }
    left_inv := fun c ↦ by ext1; funext i; exact e.symm_apply_apply (c.chain i)
    right_inv := fun c ↦ by ext1; funext i; exact e.apply_symm_apply (c.chain i) }

@[simp] theorem secondBruhatMaxChainEquivPathBruhatMaxChain_chain {V : Finset α} {k : ℕ}
    [NeZero k] {J : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (c : SecondBruhatMaxChain V k J hJsub hJ)
    (i : Fin ((fullPackets V (k + 1) J).card + 1)) :
    (secondBruhatMaxChainEquivPathBruhatMaxChain V k J hJsub hJ c).chain i =
      secondBruhatOrderIsoPathBruhatOrder V k J hJsub hJ (c.chain i) := by rfl

namespace PathBruhatMaxChain
variable {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}
  {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}

/-- The full packet of `J` added to `pathInvSetQ` at step `i` of `c`. -/
noncomputable def stepPacket (c : PathBruhatMaxChain V k J hJsub hJ)
    (i : Fin (fullPackets V (k + 1) J).card) : Finset α :=
  ((covBy_pathBruhatOrder_iff hJsub hJ).mp (c.step_cov i)).choose

theorem stepPacket_mem (c : PathBruhatMaxChain V k J hJsub hJ)
    (i : Fin (fullPackets V (k + 1) J).card) : c.stepPacket i ∈ fullPackets V (k + 1) J :=
  ((covBy_pathBruhatOrder_iff hJsub hJ).mp (c.step_cov i)).choose_spec.1

theorem stepPacket_notMem (c : PathBruhatMaxChain V k J hJsub hJ)
    (i : Fin (fullPackets V (k + 1) J).card) : c.stepPacket i ∉ pathInvSetQ (c.chain i.castSucc) :=
  ((covBy_pathBruhatOrder_iff hJsub hJ).mp (c.step_cov i)).choose_spec.2.1

theorem pathInvSetQ_chain_succ (c : PathBruhatMaxChain V k J hJsub hJ)
    (i : Fin (fullPackets V (k + 1) J).card) :
    pathInvSetQ (c.chain i.succ) = insert (c.stepPacket i) (pathInvSetQ (c.chain i.castSucc)) :=
  ((covBy_pathBruhatOrder_iff hJsub hJ).mp (c.step_cov i)).choose_spec.2.2

private lemma take_stepPacket_invSetQ (c : PathBruhatMaxChain V k J hJsub hJ) (j : ℕ)
    (hj : j ≤ (fullPackets V (k + 1) J).card) :
    ((List.ofFn c.stepPacket).take j).Nodup ∧
      ((List.ofFn c.stepPacket).take j).toFinset ∪ suffixPackets V (k + 1) J =
        pathInvSetQ (c.chain ⟨j, Nat.lt_succ_of_le hj⟩) := by
  induction j with
  | zero =>
    refine ⟨List.nodup_nil, ?_⟩
    rw [show (⟨0, Nat.lt_succ_of_le hj⟩ : Fin _) = 0 from rfl, c.start_eq, rMinPath_invSet]; simp
  | succ j ih =>
    obtain ⟨hnd, heq⟩ := ih (Nat.le_of_succ_le hj); let ji : Fin _ := ⟨j, hj⟩
    have htake : (List.ofFn c.stepPacket).take (j + 1) =
        (List.ofFn c.stepPacket).take j ++ [c.stepPacket ji] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj), Option.toList_some,
        List.getElem_ofFn]
    have hnot : c.stepPacket ji ∉ (List.ofFn c.stepPacket).take j := fun hm ↦
      c.stepPacket_notMem ji (heq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hm))
    refine ⟨htake ▸ List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
      fun _ hx _ hy e ↦ hnot (List.mem_singleton.mp hy ▸ e ▸ hx)⟩, ?_⟩
    rw [htake, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.union_comm _ {c.stepPacket ji}, Finset.singleton_union, Finset.insert_union, heq]
    exact (c.pathInvSetQ_chain_succ ji).symm

/-- Total order on `fullPackets V (k + 1) J` induced by the step packets of `c`. -/
noncomputable def toFullOrder (c : PathBruhatMaxChain V k J hJsub hJ) :
    FinsetOrder (fullPackets V (k + 1) J) :=
  let h := c.take_stepPacket_invSetQ (fullPackets V (k + 1) J).card le_rfl
  have hnd : (List.ofFn c.stepPacket).Nodup :=
    (List.take_of_length_le (by simp) :
      (List.ofFn c.stepPacket).take (fullPackets V (k + 1) J).card = _) ▸ h.1
  have hsub : (List.ofFn c.stepPacket).toFinset ⊆ fullPackets V (k + 1) J := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx); exact c.stepPacket_mem i
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hnd]; simp)
  ⟨List.ofFn c.stepPacket, hnd, fun x ↦ List.mem_toFinset.symm.trans (by rw [heq])⟩

@[simp] theorem toFullOrder_toList (c : PathBruhatMaxChain V k J hJsub hJ) :
    c.toFullOrder.toList = List.ofFn c.stepPacket := by rfl

/-- Initial segments of `c.toFullOrder` recover the inversion sets along `c`. -/
theorem take_toFullOrder_union_suffix (c : PathBruhatMaxChain V k J hJsub hJ) {j : ℕ}
    (hj : j ≤ (fullPackets V (k + 1) J).card) :
    (c.toFullOrder.toList.take j).toFinset ∪ suffixPackets V (k + 1) J =
      pathInvSetQ (c.chain ⟨j, Nat.lt_succ_of_le hj⟩) := (c.take_stepPacket_invSetQ j hj).2

/-- Maximal chains in `PathBruhatOrder V k J` are uniquely determined by `toFullOrder`. -/
theorem toFullOrder_injective : Function.Injective
    (PathBruhatMaxChain.toFullOrder (V := V) (k := k) (J := J) (hJsub := hJsub) (hJ := hJ)) :=
  fun c₁ c₂ h ↦ by
    ext1; funext i; refine pathBruhatOrder_inj ?_
    rw [← c₁.take_toFullOrder_union_suffix (Nat.le_of_lt_succ i.2),
      ← c₂.take_toFullOrder_union_suffix (Nat.le_of_lt_succ i.2), congrArg FinsetOrder.toList h]

end PathBruhatMaxChain

/-- The collection $\mathcal{O}_F$ of full-packet orders induced by maximal chains. -/
noncomputable def maxChainFullOrders (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    Set (FinsetOrder (fullPackets V (k + 1) J)) :=
  Set.range (PathBruhatMaxChain.toFullOrder (V := V) (k := k) (J := J) (hJsub := hJsub) (hJ := hJ))

theorem maxChainFullOrders_def (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    maxChainFullOrders V k J hJsub hJ = Set.range (PathBruhatMaxChain.toFullOrder
      (V := V) (k := k) (J := J) (hJsub := hJsub) (hJ := hJ)) := by rfl

@[simp] theorem mem_maxChainFullOrders_iff {V : Finset α} {k : ℕ} [NeZero k]
    {J : Finset (Finset α)} {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    {ρ_F : FinsetOrder (fullPackets V (k + 1) J)} :
    ρ_F ∈ maxChainFullOrders V k J hJsub hJ ↔
      ∃ c : PathBruhatMaxChain V k J hJsub hJ, c.toFullOrder = ρ_F := by rfl

private lemma exists_cov_chain_of_singleStepLE {V : Finset α} {m : ℕ}
    {A B : RealizableSet V m} (hle : SingleStepLE A B) :
    ∃ ch : Fin ((B.1 \ A.1).card + 1) → RealizableSet V m,
      ch 0 = A ∧ ch ⟨(B.1 \ A.1).card, Nat.lt_succ_self _⟩ = B ∧
      (∀ i, A.1 ⊆ (ch i).1 ∧ (ch i).1 ⊆ B.1) ∧
      (∀ i : Fin (B.1 \ A.1).card, SingleStepCov (ch i.castSucc) (ch i.succ)) := by
  induction hle with
  | refl => exact ⟨fun _ ↦ A, rfl, rfl, fun _ ↦ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩,
      fun i ↦ by exfalso; have hi := i.2; simp at hi⟩
  | @tail C D hAC hCD ih =>
    obtain ⟨chC, h0, hend, hsub, hstep⟩ := ih
    obtain ⟨X, _, hXnotC, hDeq⟩ := singleStepCov_iff.mp hCD
    have hAC_sub := subset_of_singleStepLE hAC
    have hXnotA : X ∉ A.1 := fun h ↦ hXnotC (hAC_sub h)
    have hsdiff : D.1 \ A.1 = insert X (C.1 \ A.1) := by
      rw [hDeq]; ext Y; by_cases hYX : Y = X <;> simp [hYX, hXnotA]
    have hcard : (D.1 \ A.1).card = (C.1 \ A.1).card + 1 := by
      rw [hsdiff, Finset.card_insert_of_notMem fun hm ↦ hXnotC (Finset.mem_sdiff.mp hm).1]
    let chD : Fin ((D.1 \ A.1).card + 1) → RealizableSet V m := fun i ↦
      if hi : i.1 ≤ (C.1 \ A.1).card then chC ⟨i.1, Nat.lt_succ_of_le hi⟩ else D
    refine ⟨chD, by simp [chD, h0],
      by simp only [chD]; rw [dite_eq_right_of_eq_false (eq_false (by omega))],
      fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [chD]; split_ifs
      · exact ⟨(hsub _).1, (hsub _).2.trans hCD.1⟩
      · exact ⟨hAC_sub.trans hCD.1, Finset.Subset.rfl⟩
    · simp only [chD]
      have hi_le : i.castSucc.1 ≤ (C.1 \ A.1).card := by simp only [Fin.val_castSucc]; omega
      rcases lt_or_eq_of_le hi_le with hlt | heq
      · have hsucc_le : i.succ.1 ≤ (C.1 \ A.1).card := by
          simp only [Fin.val_castSucc] at hlt; simp only [Fin.val_succ]; omega
        rw [dite_eq_left_of_eq_true (eq_true hi_le), dite_eq_left_of_eq_true (eq_true hsucc_le)]
        exact hstep ⟨i.1, hlt⟩
      · have hsucc_not : ¬ i.succ.1 ≤ (C.1 \ A.1).card := by
          simp only [Fin.val_castSucc] at heq; simp only [Fin.val_succ]; omega
        rw [dite_eq_left_of_eq_true (eq_true hi_le), dite_eq_right_of_eq_false (eq_false hsucc_not),
          show (⟨i.castSucc.1, Nat.lt_succ_of_le hi_le⟩ : Fin _) =
            ⟨(C.1 \ A.1).card, Nat.lt_succ_self _⟩ from Fin.ext heq, hend]; exact hCD

/-- Every realizable `(k + 1)`-set `J` admits a maximal chain in `PathBruhatOrder V k J`. -/
theorem nonempty_pathBruhatMaxChain {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    Nonempty (PathBruhatMaxChain V k J hJsub hJ) := by
  obtain ⟨ch, h0, hend, hsub, hstep⟩ := exists_cov_chain_of_singleStepLE
    (suffixPathIntervalSet_le hJ (unionSuffixFullPathIntervalSet hJ))
  have hcard : ((unionSuffixFullPathIntervalSet hJ).1.1 \ (suffixPathIntervalSet hJ).1.1).card =
      (fullPackets V (k + 1) J).card :=
    congrArg Finset.card (Finset.union_sdiff_cancel_left (disjoint_full_suffix V (k + 1) J).symm)
  let e := pathZieglerOrderIso V k J hJsub hJ
  let idx : Fin ((fullPackets V (k + 1) J).card + 1) →
      Fin (((unionSuffixFullPathIntervalSet hJ).1.1 \ (suffixPathIntervalSet hJ).1.1).card + 1) :=
    fun i ↦ ⟨i.1, by rw [hcard]; exact i.2⟩
  let K : Fin ((fullPackets V (k + 1) J).card + 1) → PathIntervalSet V k J := fun i ↦
    ⟨ch (idx i), (hsub (idx i)).1, (hsub (idx i)).2⟩
  exact ⟨{ chain := fun i ↦ e.symm (K i)
           start_eq := pathBruhatOrder_inj ((pathInvSetQ_pathZieglerOrderIso_symm hJsub hJ _).trans
             ((congrArg Subtype.val h0).trans (rMinPath_invSet hJsub hJ).symm))
           end_eq := pathBruhatOrder_inj ((pathInvSetQ_pathZieglerOrderIso_symm hJsub hJ _).trans
             ((congrArg (fun x ↦ (ch x).1) (Fin.ext hcard.symm)).trans
               ((congrArg Subtype.val hend).trans (rMaxPath_invSet hJsub hJ).symm)))
           step_cov := fun i ↦ (orderIso_covBy_iff e.symm).mpr (covBy_pathIntervalSet_iff.mpr
             (hstep ⟨i.1, by rw [hcard]; exact i.2⟩)) }⟩

/-- Every realizable `(k + 1)`-set `J` admits a maximal chain in `SecondBruhatOrder V (k + 1) J`. -/
theorem nonempty_secondBruhatMaxChain {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    Nonempty (SecondBruhatMaxChain V k J hJsub hJ) :=
  let ⟨c⟩ := nonempty_pathBruhatMaxChain hJsub hJ
  ⟨(secondBruhatMaxChainEquivPathBruhatMaxChain V k J hJsub hJ).symm c⟩

/-- The set $\mathcal{O}_F$ of full-packet orders induced by maximal chains is nonempty. -/
theorem maxChainFullOrders_nonempty {V : Finset α} {k : ℕ} [NeZero k] {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    (maxChainFullOrders V k J hJsub hJ).Nonempty :=
  let ⟨c⟩ := nonempty_pathBruhatMaxChain hJsub hJ
  ⟨c.toFullOrder, mem_maxChainFullOrders_iff.mpr ⟨c, rfl⟩⟩

end MaximalChains

/-! ### Prefix Extension by $\rho_s$ (`DGH:lem:OextA`, `GenBruhat.tex:20-32`) -/

section OrderExtension

private lemma finsetOrder_append_lt {β : Type*} {S₁ S₂ S : Finset β}
    {f₁ : FinsetOrder S₁} {f₂ : FinsetOrder S₂} {f : FinsetOrder S}
    (hl : f.toList = f₁.toList ++ f₂.toList) {a b : β} :
    f.lt a b ↔ f₁.lt a b ∨ f₂.lt a b ∨ (a ∈ S₁ ∧ b ∈ S₂) := by
  constructor
  · rintro ⟨i, j, hi, hj, hij, rfl, rfl⟩
    simp only [hl, List.length_append] at hi hj; simp only [hl]
    by_cases hj1 : j < f₁.toList.length
    · rw [List.getElem_append_left (hij.trans hj1), List.getElem_append_left hj1]
      exact Or.inl ⟨i, j, hij.trans hj1, hj1, hij, rfl, rfl⟩
    · by_cases hi1 : i < f₁.toList.length
      · rw [List.getElem_append_left hi1, List.getElem_append_right (Nat.le_of_not_lt hj1)]
        exact Or.inr (Or.inr ⟨(f₁.mem_toList_iff _).mp (List.getElem_mem hi1),
          (f₂.mem_toList_iff _).mp (List.getElem_mem (by omega))⟩)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi1),
          List.getElem_append_right (Nat.le_of_not_lt hj1)]
        exact Or.inr (Or.inl ⟨i - f₁.toList.length, j - f₁.toList.length,
          by omega, by omega, by omega, rfl, rfl⟩)
  · rintro (⟨i, j, hi, hj, hij, rfl, rfl⟩ | ⟨i, j, hi, hj, hij, rfl, rfl⟩ | ⟨ha, hb⟩)
    · exact ⟨i, j, by rw [hl, List.length_append]; omega, by rw [hl, List.length_append]; omega,
        hij, by simp [hl, List.getElem_append_left hi], by simp [hl, List.getElem_append_left hj]⟩
    · exact ⟨f₁.toList.length + i, f₁.toList.length + j, by rw [hl, List.length_append]; omega,
        by rw [hl, List.length_append]; omega, by omega, by simp [hl], by simp [hl]⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((f₁.mem_toList_iff a).mpr ha)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((f₂.mem_toList_iff b).mpr hb)
      exact ⟨i, f₁.toList.length + j, by rw [hl, List.length_append]; omega,
        by rw [hl, List.length_append]; omega, by omega,
        by simp [hl, List.getElem_append_left hi], by simp [hl]⟩

variable {α : Type*} [LinearOrder α] {V : Finset α} {k : ℕ} {J : Finset (Finset α)}

/-- Prepend an admissible `J_s`-order `ρ_s` before a total order `ρ_F` on `J_F`. -/
noncomputable def prependSuffixFinsetOrder
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    (ρ_F : FinsetOrder (fullPackets V (k + 1) J)) :
    FinsetOrder (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) where
  toList := ρ_s.toFinsetOrder.toList ++ ρ_F.toList
  nodup := List.nodup_append.mpr ⟨ρ_s.toFinsetOrder.nodup, ρ_F.nodup, fun a ha b hb heq ↦
    Finset.disjoint_left.mp (disjoint_full_suffix V (k + 1) J).symm
      ((ρ_s.toFinsetOrder.mem_toList_iff a).mp ha) (heq ▸ (ρ_F.mem_toList_iff b).mp hb)⟩
  mem_toList_iff x := by
    rw [List.mem_append, ρ_s.toFinsetOrder.mem_toList_iff, ρ_F.mem_toList_iff, Finset.mem_union]

@[simp] theorem prependSuffixFinsetOrder_toList
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    (ρ_F : FinsetOrder (fullPackets V (k + 1) J)) :
    (prependSuffixFinsetOrder ρ_s ρ_F).toList = ρ_s.toFinsetOrder.toList ++ ρ_F.toList := by rfl

@[simp] theorem lt_prependSuffixFinsetOrder_iff
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    (ρ_F : FinsetOrder (fullPackets V (k + 1) J)) {a b : Finset α} :
    (prependSuffixFinsetOrder ρ_s ρ_F).lt a b ↔
      ρ_s.lt a b ∨ ρ_F.lt a b ∨ (a ∈ suffixPackets V (k + 1) J ∧ b ∈ fullPackets V (k + 1) J) :=
  finsetOrder_append_lt (by rfl)

theorem prependSuffixFinsetOrder_isPrefixOf
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    (ρ_F : FinsetOrder (fullPackets V (k + 1) J)) :
    (prependSuffixFinsetOrder ρ_s ρ_F).IsPrefixOf (suffixPackets V (k + 1) J) :=
  fun _ _ ha hbS hbn ↦ (lt_prependSuffixFinsetOrder_iff ρ_s ρ_F).mpr
    (Or.inr (Or.inr ⟨ha, (Finset.mem_union.mp hbS).resolve_left hbn⟩))

/-- The subset $\mathcal{A}_{S \le F}$ of admissible `(J_s ∪ J_F)`-orders placing `J_s` before
`J_F` (`DGH:eqn:AdmJSJF`). -/
noncomputable def admOrdersSuffixBeforeFull (V : Finset α) (k : ℕ) (J : Finset (Finset α)) :
    Set (AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)) :=
  { ρ | ∀ s ∈ suffixPackets V (k + 1) J, ∀ f ∈ fullPackets V (k + 1) J, ρ.lt s f }

theorem admOrdersSuffixBeforeFull_def (V : Finset α) (k : ℕ) (J : Finset (Finset α)) :
    admOrdersSuffixBeforeFull V k J =
      { ρ | ∀ s ∈ suffixPackets V (k + 1) J, ∀ f ∈ fullPackets V (k + 1) J, ρ.lt s f } := by rfl

@[simp] theorem mem_admOrdersSuffixBeforeFull_iff
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)} :
    ρ ∈ admOrdersSuffixBeforeFull V k J ↔
      ∀ s ∈ suffixPackets V (k + 1) J, ∀ f ∈ fullPackets V (k + 1) J, ρ.lt s f := by rfl

/-- Membership in $\mathcal{A}_{S \le F}$ is equivalent to having `J_s` as an initial segment. -/
theorem mem_admOrdersSuffixBeforeFull_iff_isPrefixOf
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)} :
    ρ ∈ admOrdersSuffixBeforeFull V k J ↔ ρ.toFinsetOrder.IsPrefixOf (suffixPackets V (k + 1) J) :=
  ⟨fun h s b hs hbU hbn ↦ h s hs b ((Finset.mem_union.mp hbU).resolve_left hbn),
   fun hpref _ hs _ hf ↦ hpref hs (Finset.mem_union_right _ hf)
     (Finset.disjoint_left.mp (disjoint_full_suffix V (k + 1) J) hf)⟩

/-- Prepending any admissible `J_s`-order `ρ_s` to `ρ_F ∈ maxChainFullOrders V k J hJsub hJ` yields
an admissible `(J_s ∪ J_F)`-order (`DGH:lem:OextA`). -/
theorem prependSuffixFinsetOrder_isAdmissibleOn [NeZero k]
    {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    {ρ_F : FinsetOrder (fullPackets V (k + 1) J)} (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ) :
    IsAdmissibleOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)
      (prependSuffixFinsetOrder ρ_s ρ_F) := by
  obtain ⟨c, rfl⟩ := mem_maxChainFullOrders_iff.mp hρF
  let Js := suffixPackets V (k + 1) J; let JF := fullPackets V (k + 1) J
  let fo := prependSuffixFinsetOrder ρ_s c.toFullOrder
  let γ_s := admOrderOnEquivPathToSet V (k + 1) Js suffixPackets_subset
    (suffixPackets_isRealizable hJ) ρ_s
  have hγs_list : γ_s.toFinsetOrder.toList = ρ_s.toFinsetOrder.toList :=
    congrArg FinsetOrder.toList (admOrderOnEquivPathToSet_toFinsetOrder suffixPackets_subset
      (suffixPackets_isRealizable hJ) ρ_s)
  have hcard_union : (Js ∪ JF).card = Js.card + JF.card :=
    Finset.card_union_of_disjoint (disjoint_full_suffix V (k + 1) J).symm
  have hlen_s : ρ_s.toFinsetOrder.toList.length = Js.card := ρ_s.toFinsetOrder.length_toList
  have hU_real : ∀ m ≤ (Js ∪ JF).card, IsRealizable V (k + 2) (fo.toList.take m).toFinset := by
    intro m hm; by_cases hms : m ≤ Js.card
    · rw [show fo.toList.take m = γ_s.toFinsetOrder.toList.take m by
        rw [prependSuffixFinsetOrder_toList, List.take_append_of_le_length (hlen_s.symm ▸ hms),
          hγs_list]]
      exact γ_s.take_isRealizable hms
    · have hj : m - Js.card ≤ JF.card := by omega
      have ht : (fo.toList.take m).toFinset =
          (c.toFullOrder.toList.take (m - Js.card)).toFinset ∪ Js := by
        rw [prependSuffixFinsetOrder_toList, List.take_append, List.take_of_length_le (by omega),
          List.toFinset_append, Finset.union_comm]
        congr 2; · rw [hlen_s]
        · ext x; exact List.mem_toFinset.trans (ρ_s.toFinsetOrder.mem_toList_iff x)
      rw [ht, c.take_toFullOrder_union_suffix hj]; exact pathInvSetQ_isRealizable _
  have hU_sub : ∀ m, (fo.toList.take m).toFinset ⊆ V.powersetCard (k + 2) := fun m x hx ↦
    Finset.union_subset suffixPackets_subset fullPackets_subset
      ((fo.mem_toList_iff x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
  let ez := zieglerOrderIso (V := V) (k := k + 1)
  let U : Fin ((Js ∪ JF).card + 1) → RealizableSet V (k + 2) := fun m ↦
    ⟨(fo.toList.take m.1).toFinset, hU_sub m.1, hU_real m.1 (Nat.le_of_lt_succ m.2)⟩
  have hinv_ez : ∀ m, invSetQ (ez.symm (U m)) = (U m).1 := fun m ↦ by
    rw [← zieglerOrderIso_apply]; exact congrArg Subtype.val (ez.apply_symm_apply (U m))
  let γ : PathToSet V (k + 1) (Js ∪ JF) :=
    { chain := fun m ↦ ez.symm (U m)
      start_eq := invSetQ_injective (by omega) (by rw [hinv_ez, invSetQ_rMin]; simp [U])
      end_inv := by
        rw [hinv_ez]; change (fo.toList.take (Js ∪ JF).card).toFinset = Js ∪ JF
        rw [List.take_of_length_le fo.length_toList.le]
        ext x; exact List.mem_toFinset.trans (fo.mem_toList_iff x)
      step_cov := fun i ↦ by
        refine (orderIso_covBy_iff ez.symm).mpr (covBy_realizableSet_iff.mpr ?_)
        have hiL : i.1 < fo.toList.length := by rw [fo.length_toList]; exact i.2
        have hnot : fo.toList[i.1]'hiL ∉ (fo.toList.take i.1).toFinset := fun hm ↦ by
          obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
          rw [List.length_take] at ht; rw [List.getElem_take] at hteq
          have := fo.nodup.getElem_inj_iff.mp hteq; omega
        exact singleStepCov_iff.mpr ⟨fo.toList[i.1]'hiL,
          Finset.union_subset suffixPackets_subset fullPackets_subset
            ((fo.mem_toList_iff _).mp (List.getElem_mem hiL)),
          hnot, take_succ_toFinset fo.toList hiL⟩ }
  have hfo_eq : γ.toFinsetOrder = fo := finsetOrder_eq_of_take_toFinset_eq fun j hj ↦
    (γ.take_toFinset_eq_invSetQ hj).trans (hinv_ez ⟨j, Nat.lt_succ_of_le hj⟩)
  have hadm := (pathToSet_toAdmOrderOn γ).admissible
  rw [pathToSet_toAdmOrderOn_toFinsetOrder, hfo_eq] at hadm; exact hadm

/-- Extend `ρ_F ∈ maxChainFullOrders V k J hJsub hJ` by prepending `ρ_s`. -/
noncomputable def extendFullOrder [NeZero k]
    {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    {ρ_F : FinsetOrder (fullPackets V (k + 1) J)} (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ) :
    AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) :=
  ⟨prependSuffixFinsetOrder ρ_s ρ_F, prependSuffixFinsetOrder_isAdmissibleOn ρ_s hρF⟩

@[simp] theorem extendFullOrder_toFinsetOrder [NeZero k]
    {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    {ρ_F : FinsetOrder (fullPackets V (k + 1) J)} (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ) :
    (extendFullOrder ρ_s hρF).toFinsetOrder = prependSuffixFinsetOrder ρ_s ρ_F := by rfl

theorem extendFullOrder_toList [NeZero k]
    {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    {ρ_F : FinsetOrder (fullPackets V (k + 1) J)} (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ) :
    (extendFullOrder ρ_s hρF).toFinsetOrder.toList = ρ_s.toFinsetOrder.toList ++ ρ_F.toList := by
  rfl

theorem extendFullOrder_mem_admOrdersSuffixBeforeFull [NeZero k]
    {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    {ρ_F : FinsetOrder (fullPackets V (k + 1) J)} (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ) :
    extendFullOrder ρ_s hρF ∈ admOrdersSuffixBeforeFull V k J :=
  mem_admOrdersSuffixBeforeFull_iff_isPrefixOf.mpr (prependSuffixFinsetOrder_isPrefixOf ρ_s ρ_F)

/-- The set $\mathcal{O}^{\rho_s}_{S \cup F}$ of extended admissible `(J_s ∪ J_F)`-orders. -/
noncomputable def extendedFullOrders [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    Set (AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)) :=
  { ρ | ∃ (ρ_F : FinsetOrder (fullPackets V (k + 1) J))
      (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ), ρ = extendFullOrder ρ_s hρF }

theorem extendedFullOrders_def [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    extendedFullOrders hJsub hJ ρ_s = { ρ | ∃ (ρ_F : FinsetOrder (fullPackets V (k + 1) J))
      (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ), ρ = extendFullOrder ρ_s hρF } := by rfl

@[simp] theorem mem_extendedFullOrders_iff [NeZero k]
    {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    {ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)}
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)} :
    ρ ∈ extendedFullOrders hJsub hJ ρ_s ↔ ∃ (ρ_F : FinsetOrder (fullPackets V (k + 1) J))
      (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ), ρ = extendFullOrder ρ_s hρF := by rfl

/-- Every extended order in $\mathcal{O}^{\rho_s}_{S \cup F}$ belongs to $\mathcal{A}_{S \le F}$. -/
theorem extendedFullOrders_subset_admOrdersSuffixBeforeFull [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    extendedFullOrders hJsub hJ ρ_s ⊆ admOrdersSuffixBeforeFull V k J := fun _ h ↦ by
  obtain ⟨_, hρF, rfl⟩ := mem_extendedFullOrders_iff.mp h
  exact extendFullOrder_mem_admOrdersSuffixBeforeFull ρ_s hρF

private noncomputable def restrictSuffixPath (hJ : IsRealizable V (k + 1) J)
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)}
    (hρ : ρ ∈ admOrdersSuffixBeforeFull V k J) : PathToSet V (k + 1) (suffixPackets V (k + 1) J) :=
  have hMsub : suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J ⊆ V.powersetCard (k + 2) :=
    Finset.union_subset suffixPackets_subset fullPackets_subset
  have hM := union_suffix_full_isRealizable hJ
  let γ := admOrderOnEquivPathToSet V (k + 1) _ hMsub hM ρ
  have htc := take_card_eq_of_isPrefixOf ρ.toFinsetOrder Finset.subset_union_left
    (mem_admOrdersSuffixBeforeFull_iff_isPrefixOf.mp hρ)
  have hle := Finset.card_le_card
    (Finset.subset_union_left (s₁ := suffixPackets V (k + 1) J) (s₂ := fullPackets V (k + 1) J))
  { chain := fun i ↦ γ.chain ⟨i.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ i.2).trans hle)⟩
    start_eq := γ.start_eq
    end_inv := by
      rw [← γ.take_toFinset_eq_invSetQ hle, admOrderOnEquivPathToSet_toFinsetOrder hMsub hM ρ,
        ← htc.1]
    step_cov := fun i ↦ γ.step_cov ⟨i.1, lt_of_lt_of_le i.2 hle⟩ }

/-- Restrict `ρ ∈ admOrdersSuffixBeforeFull V k J` to an admissible `J_s`-order. -/
noncomputable def restrictSuffixOrder (hJ : IsRealizable V (k + 1) J)
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)}
    (hρ : ρ ∈ admOrdersSuffixBeforeFull V k J) :
    AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J) :=
  pathToSet_toAdmOrderOn (restrictSuffixPath hJ hρ)

@[simp] theorem restrictSuffixOrder_toList (hJ : IsRealizable V (k + 1) J)
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)}
    (hρ : ρ ∈ admOrdersSuffixBeforeFull V k J) :
    (restrictSuffixOrder hJ hρ).toFinsetOrder.toList =
      ρ.toFinsetOrder.toList.take (suffixPackets V (k + 1) J).card := by
  have hMsub : suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J ⊆ V.powersetCard (k + 2) :=
    Finset.union_subset suffixPackets_subset fullPackets_subset
  have hM := union_suffix_full_isRealizable hJ
  have htc := take_card_eq_of_isPrefixOf ρ.toFinsetOrder Finset.subset_union_left
    (mem_admOrdersSuffixBeforeFull_iff_isPrefixOf.mp hρ)
  let fo_take : FinsetOrder (suffixPackets V (k + 1) J) :=
    ⟨ρ.toFinsetOrder.toList.take (suffixPackets V (k + 1) J).card,
      ρ.toFinsetOrder.nodup.sublist (List.take_sublist _ _),
      fun x ↦ by rw [← List.mem_toFinset, ← htc.1]⟩
  change (restrictSuffixPath hJ hρ).toFinsetOrder.toList = fo_take.toList
  refine congrArg FinsetOrder.toList (finsetOrder_eq_of_take_toFinset_eq fun j hj ↦ ?_)
  rw [(restrictSuffixPath hJ hρ).take_toFinset_eq_invSetQ hj]
  change invSetQ ((admOrderOnEquivPathToSet V (k + 1) _ hMsub hM ρ).chain ⟨j, _⟩) =
    ((ρ.toFinsetOrder.toList.take (suffixPackets V (k + 1) J).card).take j).toFinset
  rw [← (admOrderOnEquivPathToSet V (k + 1) _ hMsub hM ρ).take_toFinset_eq_invSetQ
    (hj.trans (Finset.card_le_card Finset.subset_union_left)),
    admOrderOnEquivPathToSet_toFinsetOrder hMsub hM ρ, List.take_take, min_eq_left hj]

/-- Restrict `ρ ∈ admOrdersSuffixBeforeFull V k J` to its trailing `J_F`-segment. -/
noncomputable def restrictFullOrder
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)}
    (hρ : ρ ∈ admOrdersSuffixBeforeFull V k J) : FinsetOrder (fullPackets V (k + 1) J) :=
  have htc := take_card_eq_of_isPrefixOf ρ.toFinsetOrder Finset.subset_union_left
    (mem_admOrdersSuffixBeforeFull_iff_isPrefixOf.mp hρ)
  have hsplit : ρ.toFinsetOrder.toList =
      ρ.toFinsetOrder.toList.take (suffixPackets V (k + 1) J).card ++
        ρ.toFinsetOrder.toList.drop (suffixPackets V (k + 1) J).card :=
    (List.take_append_drop _ _).symm
  have hnd := List.nodup_append.mp (hsplit ▸ ρ.toFinsetOrder.nodup)
  { toList := ρ.toFinsetOrder.toList.drop (suffixPackets V (k + 1) J).card
    nodup := hnd.2.1
    mem_toList_iff := fun x ↦
      ⟨fun hx ↦
        have hmem := (ρ.toFinsetOrder.mem_toList_iff x).mp (hsplit ▸ List.mem_append_right _ hx)
        (Finset.mem_union.mp hmem).resolve_left
          fun hxs ↦ hnd.2.2 x (List.mem_toFinset.mp (htc.1 ▸ hxs)) x hx rfl,
       fun hxF ↦ (List.mem_append.mp (hsplit ▸ (ρ.toFinsetOrder.mem_toList_iff x).mpr
          (Finset.mem_union_right _ hxF))).resolve_left fun hxt ↦
          Finset.disjoint_left.mp (disjoint_full_suffix V (k + 1) J) hxF
            (htc.1 ▸ List.mem_toFinset.mpr hxt)⟩ }

@[simp] theorem restrictFullOrder_toList
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)}
    (hρ : ρ ∈ admOrdersSuffixBeforeFull V k J) :
    (restrictFullOrder hρ).toList =
      ρ.toFinsetOrder.toList.drop (suffixPackets V (k + 1) J).card := by rfl

/-- For every `ρ ∈ admOrdersSuffixBeforeFull V k J`, its `J_F`-tail lies in `maxChainFullOrders`. -/
theorem restrictFullOrder_mem_maxChainFullOrders [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)}
    (hρ : ρ ∈ admOrdersSuffixBeforeFull V k J) :
    restrictFullOrder hρ ∈ maxChainFullOrders V k J hJsub hJ := by
  rw [mem_maxChainFullOrders_iff]
  let Js := suffixPackets V (k + 1) J; let JF := fullPackets V (k + 1) J
  have hMsub : Js ∪ JF ⊆ V.powersetCard (k + 2) :=
    Finset.union_subset suffixPackets_subset fullPackets_subset
  have hM := union_suffix_full_isRealizable hJ
  let γ := admOrderOnEquivPathToSet V (k + 1) (Js ∪ JF) hMsub hM ρ
  have hγ_fo : γ.toFinsetOrder = ρ.toFinsetOrder :=
    admOrderOnEquivPathToSet_toFinsetOrder hMsub hM ρ
  have htc := take_card_eq_of_isPrefixOf ρ.toFinsetOrder Finset.subset_union_left
    (mem_admOrdersSuffixBeforeFull_iff_isPrefixOf.mp hρ)
  have hcard_union : (Js ∪ JF).card = Js.card + JF.card :=
    Finset.card_union_of_disjoint (disjoint_full_suffix V (k + 1) J).symm
  have hU_eq : ∀ j (hj : j ≤ JF.card), invSetQ (γ.chain ⟨Js.card + j, by omega⟩) =
      ((restrictFullOrder hρ).toList.take j).toFinset ∪ Js := fun j hj ↦ by
    rw [← γ.take_toFinset_eq_invSetQ (by omega), hγ_fo]
    conv_lhs => rw [← List.take_append_drop Js.card ρ.toFinsetOrder.toList]
    have htl : (ρ.toFinsetOrder.toList.take Js.card).length = Js.card := by
      rw [List.length_take, min_eq_left htc.2]
    rw [List.take_append, List.take_of_length_le (htl.le.trans (Nat.le_add_right _ _)), htl,
      Nat.add_sub_cancel_left, List.toFinset_append, ← htc.1, Finset.union_comm]; rfl
  let K : Fin (JF.card + 1) → PathIntervalSet V k J := fun j ↦
    have heq := hU_eq j.1 (Nat.le_of_lt_succ j.2)
    ⟨⟨invSetQ (γ.chain ⟨Js.card + j.1, by omega⟩), invSetQ_subset _,
        invSetQ_isRealizable (by omega) _⟩, heq ▸ Finset.subset_union_right,
      heq ▸ Finset.union_subset
        (fun x hx ↦ Finset.mem_union_right _ (((restrictFullOrder hρ).mem_toList_iff x).mp
          (List.mem_of_mem_take (List.mem_toFinset.mp hx)))) Finset.subset_union_left⟩
  let e := pathZieglerOrderIso V k J hJsub hJ
  have hK_inv : ∀ j : Fin (JF.card + 1),
      pathInvSetQ (e.symm (K j)) = ((restrictFullOrder hρ).toList.take j.1).toFinset ∪ Js :=
    fun j ↦ (pathInvSetQ_pathZieglerOrderIso_symm hJsub hJ _).trans
      (hU_eq j.1 (Nat.le_of_lt_succ j.2))
  let c : PathBruhatMaxChain V k J hJsub hJ :=
    { chain := fun j ↦ e.symm (K j)
      start_eq := pathBruhatOrder_inj ((hK_inv 0).trans (by simp [rMinPath_invSet, Js]))
      end_eq := pathBruhatOrder_inj ((hK_inv ⟨JF.card, Nat.lt_succ_self _⟩).trans (by
        rw [rMaxPath_invSet, List.take_of_length_le (restrictFullOrder hρ).length_toList.le,
          Finset.union_comm]
        congr 1; ext x; exact List.mem_toFinset.trans ((restrictFullOrder hρ).mem_toList_iff x)))
      step_cov := fun i ↦ by
        refine (orderIso_covBy_iff e.symm).mpr (covBy_pathIntervalSet_iff.mpr ?_)
        have hi_lt : Js.card + i.1 < (Js ∪ JF).card := by
          rw [hcard_union]; exact Nat.add_lt_add_left i.2 _
        obtain ⟨X, hup⟩ := covBy_iff_upwardFlip.mp (γ.step_cov ⟨Js.card + i.1, hi_lt⟩)
        obtain ⟨hXv, hnot, hins⟩ := upwardFlip_invSetQ (by omega) hup
        exact singleStepCov_iff.mpr ⟨X, hXv, hnot, by simpa [K, Nat.add_assoc] using hins⟩ }
  refine ⟨c, finsetOrder_eq_of_take_toFinset_eq fun j hj ↦ ?_⟩
  have hunion : (c.toFullOrder.toList.take j).toFinset ∪ Js =
      ((restrictFullOrder hρ).toList.take j).toFinset ∪ Js :=
    (c.take_toFullOrder_union_suffix hj).trans (hK_inv ⟨j, Nat.lt_succ_of_le hj⟩)
  have hd1 : Disjoint (c.toFullOrder.toList.take j).toFinset Js :=
    (disjoint_full_suffix V (k + 1) J).mono_left fun x hx ↦
      (c.toFullOrder.mem_toList_iff x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hd2 : Disjoint ((restrictFullOrder hρ).toList.take j).toFinset Js :=
    (disjoint_full_suffix V (k + 1) J).mono_left fun x hx ↦
      ((restrictFullOrder hρ).mem_toList_iff x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  calc (c.toFullOrder.toList.take j).toFinset
      = ((c.toFullOrder.toList.take j).toFinset ∪ Js) \ Js :=
        (Finset.union_sdiff_cancel_right hd1).symm
    _ = (((restrictFullOrder hρ).toList.take j).toFinset ∪ Js) \ Js := by rw [hunion]
    _ = ((restrictFullOrder hρ).toList.take j).toFinset := Finset.union_sdiff_cancel_right hd2

/-- Converse decomposition: every `ρ ∈ admOrdersSuffixBeforeFull V k J` equals the extension of
its `J_F`-restriction by its `J_s`-restriction. -/
theorem eq_extendFullOrder_of_mem_admOrdersSuffixBeforeFull [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)}
    (hρ : ρ ∈ admOrdersSuffixBeforeFull V k J) :
    ρ = extendFullOrder (restrictSuffixOrder hJ hρ)
      (restrictFullOrder_mem_maxChainFullOrders hJsub hJ hρ) := by
  apply AdmOrderOn.ext; apply FinsetOrder.ext
  rw [extendFullOrder_toList, restrictSuffixOrder_toList, restrictFullOrder_toList,
    List.take_append_drop]

/-- Every `ρ ∈ admOrdersSuffixBeforeFull V k J` lies in `extendedFullOrders hJsub hJ ρ_s` for an
admissible `J_s`-order `ρ_s`. -/
theorem exists_extendFullOrder_of_mem_admOrdersSuffixBeforeFull [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    {ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)}
    (hρ : ρ ∈ admOrdersSuffixBeforeFull V k J) :
    ∃ (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
      (ρ_F : FinsetOrder (fullPackets V (k + 1) J))
      (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ),
      ρ = extendFullOrder ρ_s hρF ∧ ρ ∈ extendedFullOrders hJsub hJ ρ_s :=
  ⟨restrictSuffixOrder hJ hρ, restrictFullOrder hρ,
    restrictFullOrder_mem_maxChainFullOrders hJsub hJ hρ,
    eq_extendFullOrder_of_mem_admOrdersSuffixBeforeFull hJsub hJ hρ,
    mem_extendedFullOrders_iff.mpr ⟨restrictFullOrder hρ,
      restrictFullOrder_mem_maxChainFullOrders hJsub hJ hρ,
      eq_extendFullOrder_of_mem_admOrdersSuffixBeforeFull hJsub hJ hρ⟩⟩

end OrderExtension

/-! ### Choice Independence & the Third Bruhat Order (`GenBruhat.tex:50-107`) -/

section ThirdBruhatSection

variable {α : Type*} [LinearOrder α] {V : Finset α} {k : ℕ} {J : Finset (Finset α)}

/-- Extending `ρ_F ∈ maxChainFullOrders` by any two admissible `J_s`-orders yields elementary
equivalent `(J_s ∪ J_F)`-orders. -/
theorem elemEquivOn_extendFullOrder [NeZero k]
    {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    (ρ_s ρ'_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    {ρ_F : FinsetOrder (fullPackets V (k + 1) J)} (hρF : ρ_F ∈ maxChainFullOrders V k J hJsub hJ) :
    ElemEquivOn (extendFullOrder ρ_s hρF) (extendFullOrder ρ'_s hρF) := by
  induction elemEquivOn_admOrderOn_suffixPackets hJ ρ_s ρ'_s with
  | refl => exact elemEquivOn_refl _
  | tail _ hs ih =>
    obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := hs
    refine elemEquivOn_trans ih
      (Relation.ReflTransGen.single ⟨pre, suf ++ ρ_F.toList, a, b, ?_, ?_, hns⟩)
    · rw [extendFullOrder_toList, h1, List.append_assoc]
    · rw [extendFullOrder_toList, h2, List.append_assoc]

/-- Choice independence in `SecondBruhatOrder V (k + 2) (J_s ∪ J_F)` (`DGH:lem:choice`). -/
theorem quotient_image_extendedFullOrders_eq [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (ρ_s ρ'_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    Quotient.mk (admOrderOnSetoid V (k + 2) _) '' extendedFullOrders hJsub hJ ρ_s =
      Quotient.mk (admOrderOnSetoid V (k + 2) _) '' extendedFullOrders hJsub hJ ρ'_s := by
  have fwd : ∀ σ₁ σ₂ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J),
      Quotient.mk (admOrderOnSetoid V (k + 2) _) '' extendedFullOrders hJsub hJ σ₁ ⊆
        Quotient.mk (admOrderOnSetoid V (k + 2) _) '' extendedFullOrders hJsub hJ σ₂ := by
    rintro σ₁ σ₂ _ ⟨_, ⟨ρ_F, hρF, rfl⟩, rfl⟩
    exact ⟨extendFullOrder σ₂ hρF, ⟨ρ_F, hρF, rfl⟩,
      Quotient.sound (elemEquivOn_extendFullOrder σ₂ σ₁ hρF)⟩
  exact Set.Subset.antisymm (fwd ρ_s ρ'_s) (fwd ρ'_s ρ_s)

/-- Choice independence transported to `PathBruhatOrder V (k + 1) (J_s ∪ J_F)`. -/
theorem pathQuotient_image_extendedFullOrders_eq [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (ρ_s ρ'_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    let iso := secondBruhatOrderIsoPathBruhatOrder V (k + 1)
      (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)
      (Finset.union_subset suffixPackets_subset fullPackets_subset)
      (union_suffix_full_isRealizable hJ)
    iso '' (Quotient.mk (admOrderOnSetoid V (k + 2) _) '' extendedFullOrders hJsub hJ ρ_s) =
    iso '' (Quotient.mk (admOrderOnSetoid V (k + 2) _) '' extendedFullOrders hJsub hJ ρ'_s) := by
  intro iso
  exact congrArg
    (fun S : Set (SecondBruhatOrder V (k + 2) _) ↦ (iso : SecondBruhatOrder V (k + 2) _ → _) '' S)
    (quotient_image_extendedFullOrders_eq hJsub hJ ρ_s ρ'_s)

/-- Corollary `DGH:cor:choice`: `π(𝒪^{ρ_s}_{S ∪ F}) = π(𝒜_{S ≤ F})`. -/
theorem quotient_image_extendedFullOrders_eq_admOrders [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    Quotient.mk (admOrderOnSetoid V (k + 2) _) '' extendedFullOrders hJsub hJ ρ_s =
      Quotient.mk (admOrderOnSetoid V (k + 2) _) '' admOrdersSuffixBeforeFull V k J := by
  refine Set.Subset.antisymm
    (Set.image_mono (extendedFullOrders_subset_admOrdersSuffixBeforeFull hJsub hJ ρ_s)) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  obtain ⟨ρ'_s, _, _, _, hmem⟩ :=
    exists_extendFullOrder_of_mem_admOrdersSuffixBeforeFull hJsub hJ hρ
  rw [quotient_image_extendedFullOrders_eq hJsub hJ ρ_s ρ'_s]; exact ⟨ρ, hmem, rfl⟩

/-- Saturated paths from `∅` to `J_s ∪ J_F` in `HigherBruhatOrder V (k + 1)` ordering `J_s`
before `J_F`. -/
noncomputable def pathsSuffixBeforeFull (V : Finset α) (k : ℕ) (J : Finset (Finset α)) :
    Set (PathToSet V (k + 1) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)) :=
  { γ | ∀ s ∈ suffixPackets V (k + 1) J, ∀ f ∈ fullPackets V (k + 1) J, γ.lt s f }

@[simp] theorem mem_pathsSuffixBeforeFull_iff
    {γ : PathToSet V (k + 1) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)} :
    γ ∈ pathsSuffixBeforeFull V k J ↔
      ∀ s ∈ suffixPackets V (k + 1) J, ∀ f ∈ fullPackets V (k + 1) J, γ.lt s f := by rfl

/-- Path-model form of `DGH:cor:choice` inside `PathBruhatOrder V (k + 1) (J_s ∪ J_F)`. -/
theorem pathQuotient_image_extendedFullOrders_eq_pathsSuffixBeforeFull [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    let iso := secondBruhatOrderIsoPathBruhatOrder V (k + 1)
      (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)
      (Finset.union_subset suffixPackets_subset fullPackets_subset)
      (union_suffix_full_isRealizable hJ)
    iso '' (Quotient.mk (admOrderOnSetoid V (k + 2) _) '' extendedFullOrders hJsub hJ ρ_s) =
    Quotient.mk (pathElemEquivSetoid V (k + 1) _) '' pathsSuffixBeforeFull V k J := by
  intro iso
  have hMsub : suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J ⊆ V.powersetCard (k + 2) :=
    Finset.union_subset suffixPackets_subset fullPackets_subset
  have hM := union_suffix_full_isRealizable hJ
  let e := admOrderOnEquivPathToSet V (k + 1) _ hMsub hM
  have hiso_mk : ∀ ρ : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J),
      iso (Quotient.mk (admOrderOnSetoid V (k + 2) _) ρ) =
        Quotient.mk (pathElemEquivSetoid V (k + 1) _) (e ρ) := fun ρ ↦
    pathBruhatOrder_inj ((pathInvSetQ_secondBruhatOrderIsoPathBruhatOrder (k := k + 1) hMsub hM
      _).trans ((invSetOnQ_mk ρ).trans ((pathInvSet_admOrderOnEquivPathToSet (k := k + 1) hMsub hM
        ρ).symm.trans (pathInvSetQ_mk (e ρ)).symm)))
  refine (congrArg
    (fun S : Set (SecondBruhatOrder V (k + 2) _) ↦ (iso : SecondBruhatOrder V (k + 2) _ → _) '' S)
    (quotient_image_extendedFullOrders_eq_admOrders hJsub hJ ρ_s)).trans ?_
  ext q; constructor
  · rintro ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩; rw [hiso_mk]
    refine ⟨e ρ, mem_pathsSuffixBeforeFull_iff.mpr fun s hs f hf ↦ ?_, rfl⟩
    rw [PathToSet.lt_def, admOrderOnEquivPathToSet_toFinsetOrder]; exact hρ s hs f hf
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨Quotient.mk _ (pathToSet_toAdmOrderOn γ),
      ⟨pathToSet_toAdmOrderOn γ, mem_pathsSuffixBeforeFull_iff.mp hγ, rfl⟩, ?_⟩
    rw [hiso_mk, ← admOrderOnEquivPathToSet_symm_apply hMsub hM γ, Equiv.apply_symm_apply]

/-- The third higher Bruhat order `B_3(J)` (`DGH:def:J1Higher`), defined as the subposet
`π(𝒜_{S ≤ F})` of `SecondBruhatOrder V (k + 2) (J_s ∪ J_F)`. -/
@[expose] noncomputable def ThirdBruhatOrder (V : Finset α) (k : ℕ)
    (J : Finset (Finset α)) : Type _ :=
  { r : SecondBruhatOrder V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) //
    r ∈ Quotient.mk (admOrderOnSetoid V (k + 2) _) '' admOrdersSuffixBeforeFull V k J }

@[ext] theorem ThirdBruhatOrder.ext {x y : ThirdBruhatOrder V k J} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

noncomputable instance instPartialOrderThirdBruhatOrder :
    PartialOrder (ThirdBruhatOrder V k J) := Subtype.partialOrder _

@[simp] theorem le_thirdBruhatOrder_iff {x y : ThirdBruhatOrder V k J} :
    x ≤ y ↔ x.1 ≤ y.1 := by rfl

theorem lt_thirdBruhatOrder_iff {x y : ThirdBruhatOrder V k J} :
    x < y ↔ x.1 < y.1 := by rfl

/-- Path-quotient realization of `B_3(J)` inside `PathBruhatOrder V (k + 1) (J_s ∪ J_F)`. -/
@[expose] noncomputable def ThirdPathBruhatOrder (V : Finset α) (k : ℕ)
    (J : Finset (Finset α)) : Type _ :=
  { q : PathBruhatOrder V (k + 1) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) //
    q ∈ Quotient.mk (pathElemEquivSetoid V (k + 1) _) '' pathsSuffixBeforeFull V k J }

@[ext] theorem ThirdPathBruhatOrder.ext {x y : ThirdPathBruhatOrder V k J} (h : x.1 = y.1) :
    x = y := Subtype.ext h

noncomputable instance instPartialOrderThirdPathBruhatOrder :
    PartialOrder (ThirdPathBruhatOrder V k J) := Subtype.partialOrder _

@[simp] theorem le_thirdPathBruhatOrder_iff {x y : ThirdPathBruhatOrder V k J} :
    x ≤ y ↔ x.1 ≤ y.1 := by rfl

/-- Canonical poset isomorphism between `ThirdBruhatOrder V k J` and
`ThirdPathBruhatOrder V k J`. -/
noncomputable def thirdBruhatOrderIsoPath (V : Finset α) (k : ℕ) [NeZero k]
    (J : Finset (Finset α)) (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    ThirdBruhatOrder V k J ≃o ThirdPathBruhatOrder V k J :=
  have hMsub : suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J ⊆ V.powersetCard (k + 2) :=
    Finset.union_subset suffixPackets_subset fullPackets_subset
  let iso := secondBruhatOrderIsoPathBruhatOrder V (k + 1)
    (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) hMsub (union_suffix_full_isRealizable hJ)
  let ρ_s := (nonempty_admOrderOn_of_isRealizable (by omega : 1 ≤ k + 2) suffixPackets_subset
    (suffixPackets_isRealizable hJ)).some
  have himg := (congrArg
    (fun S : Set (SecondBruhatOrder V (k + 2) _) ↦ (iso : SecondBruhatOrder V (k + 2) _ → _) '' S)
    (quotient_image_extendedFullOrders_eq_admOrders hJsub hJ ρ_s)).symm.trans
    (pathQuotient_image_extendedFullOrders_eq_pathsSuffixBeforeFull hJsub hJ ρ_s)
  { toFun := fun x ↦ ⟨iso x.1, (Set.ext_iff.mp himg (iso x.1)).mp ⟨x.1, x.2, rfl⟩⟩
    invFun := fun y ↦ ⟨iso.symm y.1, by
      obtain ⟨_, hr, heq⟩ := (Set.ext_iff.mp himg y.1).mpr y.2; rwa [← heq, iso.symm_apply_apply]⟩
    left_inv := fun x ↦ Subtype.ext (iso.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (iso.apply_symm_apply y.1)
    map_rel_iff' := iso.le_iff_le }

private lemma bruhatSetFrom_step_identities (V : Finset α) (k : ℕ) (J : Finset (Finset α)) :
    lowerBruhatSetFrom V (k + 1) J (k + 2) = suffixPackets V (k + 1) J ∧
      upperBruhatSetFrom V (k + 1) J (k + 2) =
        suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J ∧
      upperBruhatSetFrom V (k + 1) J (k + 3) =
        suffixPackets V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) ∪
          fullPackets V (k + 2) (fullPackets V (k + 1) J) := by
  have hL : lowerBruhatSetFrom V (k + 1) J (k + 2) = suffixPackets V (k + 1) J := by
    rw [show k + 2 = (k + 1) + 1 by omega, lowerBruhatSetFrom_succ V J (le_refl _),
      upperBruhatSetFrom_base]
  have hM : upperBruhatSetFrom V (k + 1) J (k + 2) =
      suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J := by
    rw [show k + 2 = (k + 1) + 1 by omega, upperBruhatSetFrom_succ V J (le_refl _),
      upperBruhatSetFrom_base, lowerBruhatSetFrom_base, Finset.sdiff_empty]
  refine ⟨hL, hM, ?_⟩
  rw [show k + 3 = (k + 2) + 1 by omega, upperBruhatSetFrom_succ V J (by omega), hM, hL,
    Finset.union_sdiff_cancel_left (disjoint_full_suffix V (k + 1) J).symm]

/-- Exact inversion-set characterization of `B_3(J)` (`DGH:eq:maxinv`): `r ∈ π(𝒜_{S ≤ F})` iff
`invSetOnQ r ⊆ (J_s ∪ J_F)_s ∪ (J_F)_F`. -/
theorem mem_thirdBruhatImage_iff_invSetOnQ_subset (hJ : IsRealizable V (k + 1) J)
    {r : SecondBruhatOrder V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)} :
    r ∈ Quotient.mk (admOrderOnSetoid V (k + 2) _) '' admOrdersSuffixBeforeFull V k J ↔
      invSetOnQ r ⊆ suffixPackets V (k + 2)
        (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) ∪
          fullPackets V (k + 2) (fullPackets V (k + 1) J) := by
  obtain ⟨hL_from, hM_from, hM3_from⟩ := bruhatSetFrom_step_identities V k J
  let L := suffixPackets V (k + 1) J; let JF := fullPackets V (k + 1) J; let M := L ∪ JF
  have hMsub : M ⊆ V.powersetCard (k + 2) :=
    Finset.union_subset suffixPackets_subset fullPackets_subset
  have hL : IsRealizable V (k + 2) L := suffixPackets_isRealizable hJ
  have hM : IsRealizable V (k + 2) M := union_suffix_full_isRealizable hJ
  have hML : M \ L = JF := Finset.union_sdiff_cancel_left (disjoint_full_suffix V (k + 1) J).symm
  constructor
  · rintro ⟨ρ, hρ, rfl⟩ X hXinv; rw [invSetOnQ_mk] at hXinv
    rcases Finset.mem_union.mp (invSetOn_subset_union_full ρ hXinv) with hMs | hMF
    · exact Finset.mem_union_left _ hMs
    · have hpart := fullPackets_upperBruhatSetFrom_eq_union (V := V) (k₀ := k + 1) (J := J)
        (i := k + 2) (by omega) (hL_from.symm ▸ hL)
      rw [hM_from, hL_from, hML] at hpart
      rcases Finset.mem_union.mp (hpart ▸ hMF) with hMpLp | hJFF
      · exfalso; have hLp := (Finset.mem_inter.mp hMpLp).2
        obtain ⟨u, hu⟩ := (mem_prefixPackets.mp hLp).2.1; rw [Finset.mem_inter] at hu
        obtain ⟨v, hv⟩ := (mem_prefixPackets.mp hLp).2.2.1; rw [Finset.mem_sdiff] at hv
        have hvJF := (Finset.mem_union.mp ((mem_fullPackets.mp hMF).2 hv.1)).resolve_left hv.2
        have huv : lexLt u v := (lexLt_trichotomous u v).elim id fun h ↦ h.elim
          (fun e ↦ absurd (e ▸ hu.2) hv.2)
          (fun h ↦ absurd ((mem_prefixPackets.mp hLp).2.2.2 hv.1 hu.1 h hu.2) hv.2)
        exact ρ.lt_asymm (hρ u hu.2 v hvJF) ((mem_invSetOn_full_iff hMF).mp hXinv hu.1 hv.1 huv)
      · exact Finset.mem_union_right _ hJFF
  · intro hsub
    have hUreal : IsRealizable V (k + 3) (invSetOnQ r) := Quotient.inductionOn r fun ρ₀ ↦ by
      rw [invSetOnQ_mk]; exact invSetOn_isRealizable (by omega) hM ρ₀
    obtain ⟨σ, hσ⟩ := invSet_surj (by omega : 1 ≤ k + 2) (invSetOnQ_subset r) hUreal
    have hsL_sub : suffixPackets V (k + 2) L ⊆ suffixPackets V (k + 2) M := by
      have hs := suffixPackets_lowerBruhatSetFrom_subset (V := V) (k₀ := k + 1) (J := J)
        (i := k + 2) (by omega) (hM_from.symm ▸ hM)
      rwa [hL_from, lowerBruhatSetFrom_succ V J (by omega), hM_from] at hs
    have hdisjLp : Disjoint (prefixPackets V (k + 2) L) (invSet σ) := by
      have hd := disjoint_prefixPackets_lowerBruhatSetFrom_succ V J (k₀ := k + 1) (i := k + 2)
        (by omega)
      rw [hL_from, show (k + 2) + 1 = k + 3 by omega, hM3_from] at hd
      exact hd.mono_right (hσ ▸ hsub)
    obtain ⟨σ', heq, hprefL, hprefM⟩ := exists_elemEquiv_two_prefixes (by omega : 1 ≤ k + 2)
      (Finset.subset_union_left : L ⊆ M) hMsub hL hM σ
      (hσ ▸ hsL_sub.trans (suffixPackets_subset_invSetOnQ r))
      (hσ ▸ suffixPackets_subset_invSetOnQ r) hdisjLp (hσ ▸ disjoint_prefixPackets_invSetOnQ r)
    let ρ := admOrderRestrictPrefix σ' hMsub hprefM
    have hρ_mem : ρ ∈ admOrdersSuffixBeforeFull V k J := fun s hs f hf ↦
      (lt_admOrderRestrictPrefix_iff σ' hMsub hprefM).mpr
        ⟨Finset.mem_union_left _ hs, Finset.mem_union_right _ hf,
          hprefL hs (hMsub (Finset.mem_union_right _ hf))
            (Finset.disjoint_left.mp (disjoint_full_suffix V (k + 1) J) hf)⟩
    refine ⟨ρ, hρ_mem, invSetOnQ_injective (by omega : 1 ≤ k + 2) hMsub hM ?_⟩
    rw [invSetOnQ_mk, invSetOn_admOrderRestrictPrefix (by omega) σ' hMsub hprefM,
      ← invSet_eq_of_elemEquiv heq, hσ]
    exact Finset.inter_eq_left.mpr (invSetOnQ_subset_union_full r)

/-- Upper bound `(J_s ∪ J_F)_s ∪ (J_F)_F` on the inversion set of every element of `B_3(J)`. -/
theorem thirdBruhatOrder_invSetOnQ_subset (hJ : IsRealizable V (k + 1) J)
    (x : ThirdBruhatOrder V k J) :
    invSetOnQ x.1 ⊆ suffixPackets V (k + 2)
      (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) ∪
        fullPackets V (k + 2) (fullPackets V (k + 1) J) :=
  (mem_thirdBruhatImage_iff_invSetOnQ_subset hJ).mp x.2

/-- Downward closedness of `π(𝒜_{S ≤ F})` inside `SecondBruhatOrder V (k + 2) (J_s ∪ J_F)`. -/
theorem mem_thirdBruhatImage_of_le (hJ : IsRealizable V (k + 1) J)
    {r₁ r₂ : SecondBruhatOrder V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)}
    (hle : r₁ ≤ r₂)
    (hr₂ : r₂ ∈ Quotient.mk (admOrderOnSetoid V (k + 2) _) '' admOrdersSuffixBeforeFull V k J) :
    r₁ ∈ Quotient.mk (admOrderOnSetoid V (k + 2) _) '' admOrdersSuffixBeforeFull V k J :=
  (mem_thirdBruhatImage_iff_invSetOnQ_subset hJ).mpr
    ((invSetOnQ_subset_of_le (by omega : 1 ≤ k + 2) hle).trans
      ((mem_thirdBruhatImage_iff_invSetOnQ_subset hJ).mp hr₂))

/-- Order-convexity of `ThirdBruhatOrder V k J` in `SecondBruhatOrder V (k + 2) (J_s ∪ J_F)`. -/
theorem thirdBruhatImage_ordConnected (hJ : IsRealizable V (k + 1) J) :
    ∀ ⦃r₁ r₂ r₃ : SecondBruhatOrder V (k + 2)
        (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)⦄,
      r₁ ≤ r₂ → r₂ ≤ r₃ →
      r₁ ∈ Quotient.mk (admOrderOnSetoid V (k + 2) _) '' admOrdersSuffixBeforeFull V k J →
      r₃ ∈ Quotient.mk (admOrderOnSetoid V (k + 2) _) '' admOrdersSuffixBeforeFull V k J →
      r₂ ∈ Quotient.mk (admOrderOnSetoid V (k + 2) _) '' admOrdersSuffixBeforeFull V k J :=
  fun _ _ _ _ h23 _ hr₃ ↦ mem_thirdBruhatImage_of_le hJ h23 hr₃

/-- Covering in `ThirdBruhatOrder V k J` agrees with ambient covering. -/
theorem covBy_thirdBruhatOrder_iff (hJ : IsRealizable V (k + 1) J)
    {x y : ThirdBruhatOrder V k J} : x ⋖ y ↔ x.1 ⋖ y.1 := by
  have hMsub : suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J ⊆ V.powersetCard (k + 2) :=
    Finset.union_subset suffixPackets_subset fullPackets_subset
  let ez := secondBruhatZieglerOrderIso V (k + 1) _ hMsub (union_suffix_full_isRealizable hJ)
  refine ⟨fun hcov ↦ ?_, fun ⟨hlt, hm⟩ ↦ ⟨hlt, fun _ h1 h2 ↦ hm h1 h2⟩⟩
  have hlt : ez x.1 < ez y.1 := ez.lt_iff_lt.mpr hcov.1
  have hlt1 : (ez x.1).1 < (ez y.1).1 := lt_of_le_of_ne hlt.le fun heq ↦ hlt.ne (Subtype.ext heq)
  rcases Relation.ReflTransGen.cases_head hlt1.le with heq | ⟨W, hstep, hrest⟩
  · exact absurd heq hlt1.ne
  · let WK : PathIntervalSet V (k + 1) _ :=
      ⟨W, (ez x.1).2.1.trans hstep.1, (subset_of_singleStepLE hrest).trans (ez y.1).2.2⟩
    let z := ez.symm WK
    have hxz : x.1 ⋖ z := by
      rw [← orderIso_covBy_iff ez, ez.apply_symm_apply, covBy_pathIntervalSet_iff]; exact hstep
    have hzy : z ≤ y.1 := by rw [← ez.le_iff_le, ez.apply_symm_apply]; exact hrest
    let z3 : ThirdBruhatOrder V k J := ⟨z, mem_thirdBruhatImage_of_le hJ hzy y.2⟩
    have hzy_eq : z3 = y := by
      by_contra hne
      exact hcov.2 (show x < z3 from hxz.1) (lt_of_le_of_ne (a := z3) (b := y) hzy hne)
    exact (congrArg Subtype.val hzy_eq) ▸ hxz

/-- Covering in `ThirdBruhatOrder V k J` adds a single packet from `(J_F)_F` to `invSetOnQ`. -/
theorem covBy_thirdBruhatOrder_invSet_iff (hJ : IsRealizable V (k + 1) J)
    {x y : ThirdBruhatOrder V k J} :
    x ⋖ y ↔ ∃ X ∈ fullPackets V (k + 2) (fullPackets V (k + 1) J),
      X ∉ invSetOnQ x.1 ∧ invSetOnQ y.1 = insert X (invSetOnQ x.1) := by
  rw [covBy_thirdBruhatOrder_iff hJ, covBy_secondBruhatOrder_iff
    (Finset.union_subset suffixPackets_subset fullPackets_subset)
    (union_suffix_full_isRealizable hJ)]
  refine ⟨fun ⟨X, _, hnot, hins⟩ ↦ ⟨X, ?_, hnot, hins⟩, fun ⟨X, hXJF, hnot, hins⟩ ↦
    ⟨X, fullPackets_subset_of_subset Finset.subset_union_right hXJF, hnot, hins⟩⟩
  exact (Finset.mem_union.mp (thirdBruhatOrder_invSetOnQ_subset hJ y
    (hins ▸ Finset.mem_insert_self X _))).resolve_left
    fun hs ↦ hnot (suffixPackets_subset_invSetOnQ x.1 hs)

/-- Ranked poset structure of `ThirdBruhatOrder V k J` with rank `(invSetOnQ ·.1).card`. -/
theorem thirdBruhatOrder_ranked (hJ : IsRealizable V (k + 1) J) :
    (∀ x y : ThirdBruhatOrder V k J, x ≤ y → (invSetOnQ x.1).card ≤ (invSetOnQ y.1).card) ∧
    (∀ x y : ThirdBruhatOrder V k J, x < y → (invSetOnQ x.1).card < (invSetOnQ y.1).card) ∧
    (∀ x y : ThirdBruhatOrder V k J, x ⋖ y → (invSetOnQ y.1).card = (invSetOnQ x.1).card + 1) := by
  have hMsub : suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J ⊆ V.powersetCard (k + 2) :=
    Finset.union_subset suffixPackets_subset fullPackets_subset
  refine ⟨fun x y h ↦ Finset.card_le_card (invSetOnQ_subset_of_le (by omega) h),
    fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · have hsub := invSetOnQ_subset_of_le (by omega) h.le; by_contra hge
    exact h.ne (Subtype.ext (invSetOnQ_injective (by omega) hMsub
      (union_suffix_full_isRealizable hJ) (Finset.eq_of_subset_of_card_le hsub (by omega))))
  · obtain ⟨_, _, hnot, hins⟩ := (covBy_thirdBruhatOrder_invSet_iff hJ).mp h
    rw [hins, Finset.card_insert_of_notMem hnot]

/-- Unique minimum element of `ThirdBruhatOrder V k J`, with underlying class `rMinOn` and
inversion set `(J_s ∪ J_F)_s` (`GenBruhat.tex:82`). -/
noncomputable def rMinThird (V : Finset α) (k : ℕ) (J : Finset (Finset α))
    (hJ : IsRealizable V (k + 1) J) : ThirdBruhatOrder V k J :=
  ⟨rMinOn V (k + 1) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)
      (Finset.union_subset suffixPackets_subset fullPackets_subset)
      (union_suffix_full_isRealizable hJ),
    (mem_thirdBruhatImage_iff_invSetOnQ_subset hJ).mpr (by
      rw [rMinOn_invSet]; exact Finset.subset_union_left)⟩

@[simp] theorem rMinThird_val (hJ : IsRealizable V (k + 1) J) :
    (rMinThird V k J hJ).1 = rMinOn V (k + 1)
      (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)
      (Finset.union_subset suffixPackets_subset fullPackets_subset)
      (union_suffix_full_isRealizable hJ) := by rfl

theorem rMinThird_invSet (hJ : IsRealizable V (k + 1) J) :
    invSetOnQ (rMinThird V k J hJ).1 =
      suffixPackets V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) := by simp

theorem rMinThird_le (hJ : IsRealizable V (k + 1) J) (x : ThirdBruhatOrder V k J) :
    rMinThird V k J hJ ≤ x := rMinOn_le _ _ x.1

theorem eq_rMinThird_of_le (hJ : IsRealizable V (k + 1) J) {x : ThirdBruhatOrder V k J}
    (hx : x ≤ rMinThird V k J hJ) : x = rMinThird V k J hJ := le_antisymm hx (rMinThird_le hJ x)

/-- The ambient maximum `rMaxOn` lies in `B_3(J)` iff `(J_s ∪ J_F)_F ∩ (J_s)_p = ∅`
(`GenBruhat.tex:86`). -/
theorem rMaxOn_mem_thirdBruhatImage_iff (hJ : IsRealizable V (k + 1) J) :
    rMaxOn V (k + 1) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J)
        (Finset.union_subset suffixPackets_subset fullPackets_subset)
        (union_suffix_full_isRealizable hJ) ∈
      Quotient.mk (admOrderOnSetoid V (k + 2) _) '' admOrdersSuffixBeforeFull V k J ↔
      fullPackets V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) ∩
        prefixPackets V (k + 2) (suffixPackets V (k + 1) J) = ∅ := by
  obtain ⟨hL_from, hM_from, hM3_from⟩ := bruhatSetFrom_step_identities V k J
  have hd : Disjoint (prefixPackets V (k + 2) (suffixPackets V (k + 1) J))
      (suffixPackets V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) ∪
        fullPackets V (k + 2) (fullPackets V (k + 1) J)) := by
    have h := disjoint_prefixPackets_lowerBruhatSetFrom_succ V J (k₀ := k + 1) (i := k + 2)
      (by omega)
    rwa [hL_from, show (k + 2) + 1 = k + 3 by omega, hM3_from] at h
  have hpart := fullPackets_upperBruhatSetFrom_eq_union (V := V) (k₀ := k + 1) (J := J)
    (i := k + 2) (by omega) (hL_from.symm ▸ suffixPackets_isRealizable hJ)
  rw [hM_from, hL_from,
    Finset.union_sdiff_cancel_left (disjoint_full_suffix V (k + 1) J).symm] at hpart
  rw [mem_thirdBruhatImage_iff_invSetOnQ_subset hJ, rMaxOn_invSet]
  refine ⟨fun hsub ↦ Finset.eq_empty_iff_forall_notMem.mpr fun X hX ↦ ?_, fun hemp ↦ ?_⟩
  · rw [Finset.mem_inter] at hX
    exact Finset.disjoint_left.mp hd hX.2 (hsub (Finset.mem_union_right _ hX.1))
  · refine Finset.union_subset Finset.subset_union_left ?_
    rw [hpart, hemp, Finset.empty_union]; exact Finset.subset_union_right

/-! ### Commutative Construction Flowchart (`GenBruhat.tex:88-107`) -/

/-- Canonical construction map from `PathBruhatMaxChain V k J hJsub hJ` to `ThirdBruhatOrder V k J`
via an admissible `J_s`-order `ρ_s`. -/
noncomputable def flowchartMap [NeZero k]
    {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    (c : PathBruhatMaxChain V k J hJsub hJ) : ThirdBruhatOrder V k J :=
  let hmem := mem_maxChainFullOrders_iff.mpr ⟨c, rfl⟩
  ⟨Quotient.mk (admOrderOnSetoid V (k + 2) _) (extendFullOrder ρ_s hmem),
    ⟨extendFullOrder ρ_s hmem, extendFullOrder_mem_admOrdersSuffixBeforeFull ρ_s hmem, rfl⟩⟩

@[simp] theorem flowchartMap_val [NeZero k]
    {hJsub : J ⊆ V.powersetCard (k + 1)} {hJ : IsRealizable V (k + 1) J}
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J))
    (c : PathBruhatMaxChain V k J hJsub hJ) :
    (flowchartMap ρ_s c).1 = Quotient.mk (admOrderOnSetoid V (k + 2) _)
      (extendFullOrder ρ_s (mem_maxChainFullOrders_iff.mpr ⟨c, rfl⟩)) := by rfl

/-- `flowchartMap ρ_s` is independent of the choice of admissible `J_s`-order `ρ_s`. -/
theorem flowchartMap_indep [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (ρ_s ρ'_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    flowchartMap (hJsub := hJsub) (hJ := hJ) ρ_s =
      flowchartMap (hJsub := hJsub) (hJ := hJ) ρ'_s := by
  funext c; exact Subtype.ext (Quotient.sound
    (elemEquivOn_extendFullOrder ρ_s ρ'_s (mem_maxChainFullOrders_iff.mpr ⟨c, rfl⟩)))

/-- `flowchartMap ρ_s` is surjective onto `ThirdBruhatOrder V k J`. -/
theorem flowchartMap_surjective [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    Function.Surjective (flowchartMap (hJsub := hJsub) (hJ := hJ) ρ_s) := by
  intro x
  have hx : x.1 ∈
      Quotient.mk (admOrderOnSetoid V (k + 2) _) '' extendedFullOrders hJsub hJ ρ_s := by
    rw [quotient_image_extendedFullOrders_eq_admOrders hJsub hJ ρ_s]; exact x.2
  obtain ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hmk⟩ := hx; exact ⟨c, Subtype.ext hmk⟩

/-- Explicit four-stage factorization of `flowchartMap ρ_s` (`GenBruhat.tex:88-107`). -/
theorem flowchart_commutes [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (ρ_s : AdmOrderOn V (k + 2) (suffixPackets V (k + 1) J)) :
    let step1 : PathBruhatMaxChain V k J hJsub hJ → maxChainFullOrders V k J hJsub hJ :=
      fun c ↦ ⟨c.toFullOrder, mem_maxChainFullOrders_iff.mpr ⟨c, rfl⟩⟩
    let step2 : maxChainFullOrders V k J hJsub hJ → extendedFullOrders hJsub hJ ρ_s :=
      fun f ↦ ⟨extendFullOrder ρ_s f.2, mem_extendedFullOrders_iff.mpr ⟨f.1, f.2, rfl⟩⟩
    let step3 : extendedFullOrders hJsub hJ ρ_s → ThirdBruhatOrder V k J :=
      fun e ↦ ⟨Quotient.mk _ e.1, e.1,
        extendedFullOrders_subset_admOrdersSuffixBeforeFull hJsub hJ ρ_s e.2, rfl⟩
    Function.Bijective step1 ∧ Function.Bijective step2 ∧ Function.Surjective step3 ∧
      (step3 ∘ step2 ∘ step1) = flowchartMap (hJsub := hJsub) (hJ := hJ) ρ_s := by
  intro step1 step2 step3
  have hbij1 : Function.Bijective step1 :=
    ⟨fun _ _ h ↦ PathBruhatMaxChain.toFullOrder_injective (congrArg Subtype.val h),
     fun ⟨_, h⟩ ↦ let ⟨c, hc⟩ := mem_maxChainFullOrders_iff.mp h; ⟨c, Subtype.ext hc⟩⟩
  have hbij2 : Function.Bijective step2 :=
    ⟨fun _ _ h ↦ Subtype.ext (FinsetOrder.ext
        (by simpa [step2, extendFullOrder_toList] using
          congrArg (fun x : extendedFullOrders hJsub hJ ρ_s ↦ x.1.toFinsetOrder.toList) h)),
     fun ⟨_, h⟩ ↦ let ⟨ρ_F, hρF, heq⟩ := mem_extendedFullOrders_iff.mp h
       ⟨⟨ρ_F, hρF⟩, Subtype.ext heq.symm⟩⟩
  refine ⟨hbij1, hbij2, fun x ↦ ?_, rfl⟩
  obtain ⟨c, rfl⟩ := flowchartMap_surjective hJsub hJ ρ_s x; exact ⟨step2 (step1 c), rfl⟩

end ThirdBruhatSection

end Papers.arxiv_2105_15181
