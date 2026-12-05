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

public import Papers.arxiv_2105_15181.PathFlips

/-!
# Second Higher Bruhat Order and Ziegler Isomorphism (`arXiv:2105.15181v1`)

Formalization of the main §3 theorems from Daniel Hothem, *Extending Higher Bruhat Orders to
non-longest words in $S_n$* (`arXiv:2105.15181v1`,
`AdmOrders.tex`):

* `DGH:thm:AdmPathCorr`: `admOrderOnEquivPathToSet`, `elemEquivOn_iff_pathElemEquiv`, and
  `secondBruhatOrderIsoPathBruhatOrder`
* `DGH:cor:Lifting`: `exists_higherBruhatOrder_invSetQ_eq` and
  `exists_higherBruhatOrder_invSetQ_eq_on`
* `DGH:thm:PathZEquiv`: `PathIntervalSet`, `pathBruhatOrder_inj`, `pathZieglerOrderIso`, and
  `secondBruhatZieglerOrderIso`
* `DGH:lem:ExtLem`: `exists_pathFromSet_invSet_concat_eq`
* `DGH:thm:PathSnk` & `DGH:def:JBruhatOrd`: `rMinPath`, `rMaxPath`, `rMinOn`, `rMaxOn`, and
  `secondBruhat_source_sink`

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_15181

open HigherBruhat

section SecondBruhatCore

variable {α : Type*} [LinearOrder α]

/-! ### Bijection Between Admissible `J`-Orders and Paths (`DGH:thm:AdmPathCorr`) -/

section AdmPathCorrSection

variable {V : Finset α} {k : ℕ} {J : Finset (Finset α)}

private lemma lt_iff_of_sharePacket_on' (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (ρ₁ ρ₂ : AdmOrderOn V (k + 1) J)
    (hinv : invSetOn ρ₁ = invSetOn ρ₂) :
    ∀ ⦃a b : Finset α⦄, a ∈ J → b ∈ J → SharePacket a b (k + 1) → (ρ₁.lt a b ↔ ρ₂.lt a b) := by
  intro a b haJ hbJ ⟨X, hXc, haX, hbX⟩
  by_cases hab : a = b
  · subst hab; simp [ρ₁.lt_irrefl, ρ₂.lt_irrefl]
  have hXv := mem_powersetCard_of_packet_ne hXc (hJsub haJ) (hJsub hbJ) hab haX hbX
  rcases packet_mem_cases hJ hXv with hXp | hXs | hXF | hX0
  · rcases lexLt_trichotomous a b with h | rfl | h
    · exact ⟨fun _ ↦ ρ₂.admissible.2.1 X hXp haX haJ hbX hbJ h,
        fun _ ↦ ρ₁.admissible.2.1 X hXp haX haJ hbX hbJ h⟩
    · exact absurd rfl hab
    · exact iff_of_false (ρ₁.lt_asymm (ρ₁.admissible.2.1 X hXp hbX hbJ haX haJ h))
        (ρ₂.lt_asymm (ρ₂.admissible.2.1 X hXp hbX hbJ haX haJ h))
  · rcases lexLt_trichotomous b a with h | rfl | h
    · exact ⟨fun _ ↦ ρ₂.admissible.1 X hXs hbX hbJ haX haJ h,
        fun _ ↦ ρ₁.admissible.1 X hXs hbX hbJ haX haJ h⟩
    · exact absurd rfl hab
    · exact iff_of_false (ρ₁.lt_asymm (ρ₁.admissible.1 X hXs haX haJ hbX hbJ h))
        (ρ₂.lt_asymm (ρ₂.admissible.1 X hXs haX haJ hbX hbJ h))
  · have hlt_f : ∀ ρ : AdmOrderOn V (k + 1) J,
        ρ.lt a b ↔ if X ∈ invSetOn ρ then lexLt b a else lexLt a b := fun ρ ↦ by
      by_cases hmem : X ∈ invSetOn ρ <;> simp only [hmem, ↓reduceIte]
      · have ha' := (mem_invSetOn_full_iff hXF).mp hmem
        rcases lexLt_trichotomous b a with h | rfl | h
        · exact iff_of_true (ha' hbX haX h) h
        · exact absurd rfl hab
        · exact iff_of_false (ρ.lt_asymm (ha' haX hbX h)) (lexLt_asymm h)
      · have hl' := (not_mem_invSetOn_full_iff (by omega : 1 ≤ k + 1) hXF).mp hmem
        rcases lexLt_trichotomous a b with h | rfl | h
        · exact iff_of_true (hl' haX hbX h) h
        · exact absurd rfl hab
        · exact iff_of_false (ρ.lt_asymm (hl' hbX haX h)) (lexLt_asymm h)
    rw [hlt_f ρ₁, hlt_f ρ₂]
    by_cases h1 : X ∈ invSetOn ρ₁
    · have h2 : X ∈ invSetOn ρ₂ := hinv ▸ h1; simp [h1, h2]
    · have h2 : X ∉ invSetOn ρ₂ := hinv ▸ h1; simp [h1, h2]
  · exact absurd haJ (Finset.disjoint_left.mp (mem_emptyPackets.mp hX0).2 haX)

private lemma swapPrefixStep (hJsub : J ⊆ V.powersetCard (k + 1)) (σ : AdmOrder V (k + 1))
    (hpref : σ.toFinsetOrder.IsPrefixOf J) {f₂ : FinsetOrder J}
    (hst : SwapStep (k + 1) (admOrderRestrictPrefix σ hJsub hpref).toFinsetOrder f₂) :
    ∃ σ' : AdmOrder V (k + 1), ∃ hpref' : σ'.toFinsetOrder.IsPrefixOf J,
      ElemEquivOne σ σ' ∧ (admOrderRestrictPrefix σ' hJsub hpref').toFinsetOrder = f₂ := by
  obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := swapStep_iff.mp hst
  let tail := σ.toFinsetOrder.toList.drop J.card
  have htake : σ.toFinsetOrder.toList.take J.card = pre ++ [a, b] ++ suf := by
    simpa [admOrderRestrictPrefix_toList] using h1
  have hsplit_σ : σ.toFinsetOrder.toList = pre ++ [a, b] ++ (suf ++ tail) := by
    conv_lhs => rw [← List.take_append_drop J.card σ.toFinsetOrder.toList]
    rw [htake, List.append_assoc, List.append_assoc]
  let σ' := σ.swapAdj hsplit_σ hns
  have hbJ : b ∈ J := ((admOrderRestrictPrefix σ hJsub hpref).toFinsetOrder.mem_toList_iff b).mp
    (by rw [h1]; simp)
  have hpref' : σ'.toFinsetOrder.IsPrefixOf J := by
    intro u v hu hvS hvn
    change (σ.toFinsetOrder.swapAdj hsplit_σ).lt u v
    rw [σ.toFinsetOrder.lt_swapAdj_iff hsplit_σ]
    exact Or.inl ⟨hpref hu hvS hvn, fun ⟨_, hvb⟩ ↦ hvn (hvb ▸ hbJ)⟩
  have hlen : (pre ++ [b, a] ++ suf).length = J.card := by
    have hl := (admOrderRestrictPrefix σ hJsub hpref).toFinsetOrder.length_toList
    rw [h1] at hl
    simpa [List.length_append] using hl
  have hlist' : σ'.toFinsetOrder.toList = (pre ++ [b, a] ++ suf) ++ tail := by
    change pre ++ [b, a] ++ (suf ++ tail) = _
    simp only [List.append_assoc]
  refine ⟨σ', hpref', ⟨pre, suf ++ tail, a, b, hsplit_σ, rfl, hns⟩, FinsetOrder.ext ?_⟩
  rw [admOrderRestrictPrefix_toList, hlist', List.take_left' hlen, ← h2]

private lemma exists_admOrder_prefix_of_swapEquiv (hJsub : J ⊆ V.powersetCard (k + 1))
    {f₁ f₂ : FinsetOrder J} (h : SwapEquiv (k + 1) f₁ f₂) :
    ∀ σ : AdmOrder V (k + 1), ∀ hpref : σ.toFinsetOrder.IsPrefixOf J,
      (admOrderRestrictPrefix σ hJsub hpref).toFinsetOrder = f₁ →
      ∃ σ' : AdmOrder V (k + 1), ∃ hpref' : σ'.toFinsetOrder.IsPrefixOf J,
        ElemEquiv σ σ' ∧ (admOrderRestrictPrefix σ' hJsub hpref').toFinsetOrder = f₂ := by
  induction h with
  | refl => intro σ hpref h1; exact ⟨σ, hpref, elemEquiv_refl σ, h1⟩
  | @tail _ _ _ hbc ih =>
    intro σ hpref h1
    obtain ⟨σ₁, hpref₁, heq₁, hf₁⟩ := ih σ hpref h1
    have hbc' : SwapStep (k + 1) (admOrderRestrictPrefix σ₁ hJsub hpref₁).toFinsetOrder _ :=
      hf₁ ▸ hbc
    obtain ⟨σ₂, hpref₂, hstep, hf₂⟩ := swapPrefixStep hJsub σ₁ hpref₁ hbc'
    exact ⟨σ₂, hpref₂, elemEquiv_trans heq₁ (Relation.ReflTransGen.single hstep), hf₂⟩

private lemma exists_pathToSet_of_swapEquiv [NeZero k] {γ₁ : PathToSet V k J}
    {f₂ : FinsetOrder J} (h : SwapEquiv (k + 1) γ₁.toFinsetOrder f₂) :
    ∃ γ₂ : PathToSet V k J, PathElemEquiv γ₁ γ₂ ∧ γ₂.toFinsetOrder = f₂ := by
  suffices key : ∀ {f₁ f₂ : FinsetOrder J}, SwapEquiv (k + 1) f₁ f₂ →
      ∀ γ : PathToSet V k J, γ.toFinsetOrder = f₁ →
      ∃ γ₂ : PathToSet V k J, PathElemEquiv γ γ₂ ∧ γ₂.toFinsetOrder = f₂ from
    key h γ₁ rfl
  intro f₁ f₂ hsw
  induction hsw with
  | refl => intro γ h1; exact ⟨γ, pathElemEquiv_refl γ, h1⟩
  | @tail _ c _ hbc ih =>
    intro γ h1
    obtain ⟨γb, heq, hgb⟩ := ih γ h1
    obtain ⟨σb, hprefb, htakeb, _⟩ := pathToSet_extend_admOrder γb
    have hresb : (admOrderRestrictPrefix σb γb.subset hprefb).toFinsetOrder = _ :=
      (FinsetOrder.ext ((admOrderRestrictPrefix_toList σb γb.subset hprefb).trans htakeb)).trans
        hgb
    obtain ⟨σc, hprefc, _, hfc⟩ := swapPrefixStep γb.subset σb hprefb (hresb ▸ hbc)
    let γc := admOrderPrefixToPath σc γb.subset hprefc
    have hγc : γc.toFinsetOrder = c :=
      (FinsetOrder.ext ((admOrderPrefixToPath_toList σc γb.subset hprefc).trans
        (admOrderRestrictPrefix_toList σc γb.subset hprefc).symm)).trans hfc
    obtain ⟨pre, suf, a, b, hb1, hc1, hns⟩ := swapStep_iff.mp hbc
    have he1 : PathElemEquivOne γb γc :=
      ⟨pre, suf, a, b, (congrArg FinsetOrder.toList hgb).trans hb1,
        (congrArg FinsetOrder.toList hγc).trans hc1, hns⟩
    exact ⟨γc, pathElemEquiv_trans heq (Relation.ReflTransGen.single he1), hγc⟩

private lemma exists_admOrder_prefix_restrict_eq [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (ρ : AdmOrderOn V (k + 1) J) :
    ∃ γ : PathToSet V k J, γ.toFinsetOrder = ρ.toFinsetOrder := by
  have hreal := invSetOn_isRealizable (by omega : 1 ≤ k + 1) hJ ρ
  obtain ⟨σ₀, hσ₀⟩ := invSet_surj (by omega : 1 ≤ k + 1) (invSetOn_subset ρ) hreal
  obtain ⟨σ₁, heq₁, hpref₁⟩ := exists_elemEquiv_prefix (by omega : 1 ≤ k + 1) hJsub hJ σ₀
    (hσ₀ ▸ suffixPackets_subset_invSetOn ρ) (hσ₀ ▸ disjoint_prefixPackets_invSetOn ρ)
  have hinv₁ : invSet σ₁ = invSetOn ρ := (invSet_eq_of_elemEquiv heq₁).symm.trans hσ₀
  have hinv_res : invSetOn (admOrderRestrictPrefix σ₁ hJsub hpref₁) = invSetOn ρ := by
    rw [invSetOn_admOrderRestrictPrefix (by omega : 1 ≤ k + 1) σ₁ hJsub hpref₁, hinv₁]
    exact Finset.inter_eq_left.mpr (invSetOn_subset_union_full ρ)
  have hsw : SwapEquiv (k + 1) (admOrderRestrictPrefix σ₁ hJsub hpref₁).toFinsetOrder
      ρ.toFinsetOrder :=
    swapEquiv_of_sharePacket (lt_iff_of_sharePacket_on' hJsub hJ _ ρ hinv_res)
  obtain ⟨σ₂, hpref₂, _, hres₂⟩ := exists_admOrder_prefix_of_swapEquiv hJsub hsw σ₁ hpref₁ rfl
  refine ⟨admOrderPrefixToPath σ₂ hJsub hpref₂, FinsetOrder.ext ?_⟩
  rw [admOrderPrefixToPath_toList, ← admOrderRestrictPrefix_toList σ₂ hJsub hpref₂, hres₂]

/-- Canonical bijection `A_J(V, k + 1) ≃ A_k(∅ → J)` between admissible `J`-orders and
saturated paths from `∅` to `J` (`DGH:thm:AdmPathCorr`). -/
noncomputable def admOrderOnEquivPathToSet (V : Finset α) (k : ℕ) [NeZero k]
    (J : Finset (Finset α)) (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) : AdmOrderOn V (k + 1) J ≃ PathToSet V k J where
  toFun ρ := (exists_admOrder_prefix_restrict_eq hJsub hJ ρ).choose
  invFun := pathToSet_toAdmOrderOn
  left_inv ρ := AdmOrderOn.ext ((exists_admOrder_prefix_restrict_eq hJsub hJ ρ).choose_spec)
  right_inv γ := PathToSet.toFinsetOrder_injective
    (exists_admOrder_prefix_restrict_eq hJsub hJ (pathToSet_toAdmOrderOn γ)).choose_spec

theorem admOrderOnEquivPathToSet_toFinsetOrder [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (ρ : AdmOrderOn V (k + 1) J) :
    (admOrderOnEquivPathToSet V k J hJsub hJ ρ).toFinsetOrder = ρ.toFinsetOrder :=
  (exists_admOrder_prefix_restrict_eq hJsub hJ ρ).choose_spec

@[simp] theorem admOrderOnEquivPathToSet_symm_apply [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) (γ : PathToSet V k J) :
    (admOrderOnEquivPathToSet V k J hJsub hJ).symm γ = pathToSet_toAdmOrderOn γ := by
  dsimp only [admOrderOnEquivPathToSet]; rfl

@[simp] theorem pathInvSet_admOrderOnEquivPathToSet [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (ρ : AdmOrderOn V (k + 1) J) :
    pathInvSet (admOrderOnEquivPathToSet V k J hJsub hJ ρ) = invSetOn ρ := by
  rw [← invSetOn_pathToSet_toAdmOrderOn, ← admOrderOnEquivPathToSet_symm_apply hJsub hJ,
    Equiv.symm_apply_apply]

theorem admOrderOnEquivPathToSet_packetFlipOn [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (ρ : AdmOrderOn V (k + 1) J) {X : Finset α}
    (hX : X ∈ flippablePacketsOn ρ) :
    admOrderOnEquivPathToSet V k J hJsub hJ (packetFlipOn ρ hX) =
      packetFlipPath (admOrderOnEquivPathToSet V k J hJsub hJ ρ)
        ((mem_flippablePacketsPath (X := X)).mpr (by
          have hx := mem_flippablePacketsOn.mp hX
          simpa [admOrderOnEquivPathToSet_toFinsetOrder] using hx)) := by
  apply PathToSet.toFinsetOrder_injective
  refine finsetOrder_eq_of_lt_iff fun a b ↦ ?_
  rw [admOrderOnEquivPathToSet_toFinsetOrder, packetFlipPath_toFinsetOrder,
    packetFlipOn_toFinsetOrder, lt_flipIntervalOrder_iff, lt_flipIntervalOrder_iff]
  simp only [admOrderOnEquivPathToSet_toFinsetOrder]

private theorem pathElemEquiv_of_elemEquivOn [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) {ρ₁ ρ₂ : AdmOrderOn V (k + 1) J}
    (h : ElemEquivOn ρ₁ ρ₂) :
    PathElemEquiv (admOrderOnEquivPathToSet V k J hJsub hJ ρ₁)
      (admOrderOnEquivPathToSet V k J hJsub hJ ρ₂) := by
  induction h with
  | refl => exact pathElemEquiv_refl _
  | tail _ hs ih =>
    obtain ⟨pre, suf, a, b, h1, h2, hns⟩ := hs
    refine pathElemEquiv_trans ih (Relation.ReflTransGen.single ⟨pre, suf, a, b, ?_, ?_, hns⟩)
    · rw [admOrderOnEquivPathToSet_toFinsetOrder]; exact h1
    · rw [admOrderOnEquivPathToSet_toFinsetOrder]; exact h2

theorem elemEquivOn_iff_pathElemEquiv [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) {ρ₁ ρ₂ : AdmOrderOn V (k + 1) J} :
    ElemEquivOn ρ₁ ρ₂ ↔
      PathElemEquiv (admOrderOnEquivPathToSet V k J hJsub hJ ρ₁)
        (admOrderOnEquivPathToSet V k J hJsub hJ ρ₂) := by
  refine ⟨pathElemEquiv_of_elemEquivOn hJsub hJ, fun h ↦ ?_⟩
  have heq := elemEquivOn_of_pathElemEquiv h
  rwa [← admOrderOnEquivPathToSet_symm_apply hJsub hJ,
    ← admOrderOnEquivPathToSet_symm_apply hJsub hJ,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at heq

/-- Poset isomorphism `SecondBruhatOrder V (k + 1) J ≃o PathBruhatOrder V k J` induced by
`admOrderOnEquivPathToSet` (`DGH:thm:AdmPathCorr`). -/
noncomputable def secondBruhatOrderIsoPathBruhatOrder (V : Finset α) (k : ℕ) [NeZero k]
    (J : Finset (Finset α)) (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) :
    SecondBruhatOrder V (k + 1) J ≃o PathBruhatOrder V k J :=
  let e := admOrderOnEquivPathToSet V k J hJsub hJ
  let toFun : SecondBruhatOrder V (k + 1) J → PathBruhatOrder V k J :=
    Quotient.lift (fun ρ ↦ Quotient.mk (pathElemEquivSetoid V k J) (e ρ))
      (fun _ _ h ↦ Quotient.sound (pathElemEquiv_of_elemEquivOn hJsub hJ h))
  let invFun : PathBruhatOrder V k J → SecondBruhatOrder V (k + 1) J :=
    Quotient.lift (fun γ ↦ Quotient.mk (admOrderOnSetoid V (k + 1) J) (e.symm γ))
      (fun _ _ h ↦ Quotient.sound (elemEquivOn_of_pathElemEquiv h))
  { toFun := toFun
    invFun := invFun
    left_inv r := by
      induction r using Quotient.inductionOn with | h ρ =>
        refine Quotient.sound ?_
        change ElemEquivOn (e.symm (e ρ)) ρ
        rw [Equiv.symm_apply_apply]
        exact elemEquivOn_refl ρ
    right_inv q := by
      induction q using Quotient.inductionOn with | h γ =>
        refine Quotient.sound ?_
        change PathElemEquiv (e (e.symm γ)) γ
        rw [Equiv.apply_symm_apply]
        exact pathElemEquiv_refl γ
    map_rel_iff' := fun {r₁ r₂} ↦ by
      have fwd : ∀ {a b : SecondBruhatOrder V (k + 1) J}, a ≤ b → toFun a ≤ toFun b := by
        intro a b hab
        rw [le_admOrderOnQ_iff] at hab
        rw [le_pathBruhatOrder_iff]
        induction hab with
        | refl => exact pathManinSchechtmanLE_refl _
        | @tail x y _ hxy ih =>
          obtain ⟨X, ρ, hX, rfl, hnot, rfl⟩ := hxy
          refine pathManinSchechtmanLE_trans ih (Relation.ReflTransGen.single ⟨X, ?_⟩)
          have hXp : X ∈ flippablePacketsPath (e ρ) := mem_flippablePacketsPath.mpr (by
            simpa [e, admOrderOnEquivPathToSet_toFinsetOrder] using mem_flippablePacketsOn.mp hX)
          refine ⟨e ρ, hXp, rfl, ?_, ?_⟩
          · rwa [pathInvSet_admOrderOnEquivPathToSet]
          · change Quotient.mk _ (e (packetFlipOn ρ hX)) = _
            rw [admOrderOnEquivPathToSet_packetFlipOn hJsub hJ ρ hX]
      have bwd : ∀ {a b : PathBruhatOrder V k J}, a ≤ b → invFun a ≤ invFun b := by
        intro a b hab
        rw [le_pathBruhatOrder_iff] at hab
        rw [le_admOrderOnQ_iff]
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hxy ih =>
          obtain ⟨X, γ, hX, rfl, hnot, rfl⟩ := hxy
          refine Relation.ReflTransGen.trans ih (Relation.ReflTransGen.single ⟨X, ?_⟩)
          have hXo : X ∈ flippablePacketsOn (pathToSet_toAdmOrderOn γ) :=
            mem_flippablePacketsOn.mpr (mem_flippablePacketsPath.mp hX)
          refine ⟨pathToSet_toAdmOrderOn γ, hXo, rfl, ?_, ?_⟩
          · rwa [invSetOn_pathToSet_toAdmOrderOn]
          · change Quotient.mk _ (pathToSet_toAdmOrderOn (packetFlipPath γ hX)) = _
            rw [pathToSet_toAdmOrderOn_packetFlipPath]
      refine ⟨fun h ↦ ?_, fwd⟩
      change toFun r₁ ≤ toFun r₂ at h
      have h' := bwd h
      have hl : ∀ s, invFun (toFun s) = s := fun s ↦ by
        induction s using Quotient.inductionOn with | h ρ =>
          refine Quotient.sound ?_
          change ElemEquivOn (e.symm (e ρ)) ρ
          rw [Equiv.symm_apply_apply]
          exact elemEquivOn_refl ρ
      rwa [hl r₁, hl r₂] at h' }

@[simp] theorem pathInvSetQ_secondBruhatOrderIsoPathBruhatOrder [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (r : SecondBruhatOrder V (k + 1) J) :
    pathInvSetQ (secondBruhatOrderIsoPathBruhatOrder V k J hJsub hJ r) = invSetOnQ r := by
  induction r using Quotient.inductionOn with | h ρ =>
    change pathInvSetQ (Quotient.mk _ (admOrderOnEquivPathToSet V k J hJsub hJ ρ)) = _
    rw [pathInvSetQ_mk, invSetOnQ_mk, pathInvSet_admOrderOnEquivPathToSet]

@[simp] theorem invSetOnQ_secondBruhatOrderIsoPathBruhatOrder_symm [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (q : PathBruhatOrder V k J) :
    invSetOnQ ((secondBruhatOrderIsoPathBruhatOrder V k J hJsub hJ).symm q) = pathInvSetQ q := by
  induction q using Quotient.inductionOn with | h γ =>
    change invSetOnQ (Quotient.mk _ (pathToSet_toAdmOrderOn γ)) = _
    rw [invSetOnQ_mk, pathInvSetQ_mk, invSetOn_pathToSet_toAdmOrderOn]

end AdmPathCorrSection

/-! ### Realizability and Lifting to Higher Bruhat Orders (`DGH:cor:Lifting`) -/

section LiftingSection

variable {V : Finset α} {J : Finset (Finset α)}

/-- Inversion set of any saturated path `γ : PathToSet V k J` is realizable. -/
theorem pathInvSet_isRealizable {k : ℕ} [NeZero k] (γ : PathToSet V k J) :
    IsRealizable V (k + 2) (pathInvSet γ) := by
  rw [← invSetOn_pathToSet_toAdmOrderOn]
  exact invSetOn_isRealizable (by omega : 1 ≤ k + 1) γ.isRealizable _

/-- Inversion set of any path equivalence class `r : PathBruhatOrder V k J` is realizable. -/
theorem pathInvSetQ_isRealizable {k : ℕ} [NeZero k] (r : PathBruhatOrder V k J) :
    IsRealizable V (k + 2) (pathInvSetQ r) := by
  induction r using Quotient.inductionOn with | h γ =>
    rw [pathInvSetQ_mk]; exact pathInvSet_isRealizable γ

/-- Every `r : SecondBruhatOrder V m J` (`1 ≤ m`, `J` realizable) lifts to `HigherBruhatOrder V m`
with the same inversion set (`DGH:cor:Lifting`). -/
theorem exists_higherBruhatOrder_invSetQ_eq_on {m : ℕ} (hm : 1 ≤ m) (hJ : IsRealizable V m J)
    (r : SecondBruhatOrder V m J) :
    ∃ r' : HigherBruhatOrder V m, invSetQ r' = invSetOnQ r := by
  induction r using Quotient.inductionOn with | h ρ =>
    rw [invSetOnQ_mk]
    obtain ⟨σ, hσ⟩ := invSet_surj hm (invSetOn_subset ρ) (invSetOn_isRealizable hm hJ ρ)
    exact ⟨Quotient.mk (higherBruhatOrderSetoid V m) σ, (invSetQ_mk σ).trans hσ⟩

/-- Every `r : PathBruhatOrder V k J` lifts to `r' : HigherBruhatOrder V (k + 1)` with
`invSetQ r' = pathInvSetQ r` (`DGH:cor:Lifting`). -/
theorem exists_higherBruhatOrder_invSetQ_eq {k : ℕ} [NeZero k] (r : PathBruhatOrder V k J) :
    ∃ r' : HigherBruhatOrder V (k + 1), invSetQ r' = pathInvSetQ r := by
  obtain ⟨σ, hσ⟩ := invSet_surj (by omega : 1 ≤ k + 1) (pathInvSetQ_subset r)
    (pathInvSetQ_isRealizable r)
  exact ⟨Quotient.mk (higherBruhatOrderSetoid V (k + 1)) σ, (invSetQ_mk σ).trans hσ⟩

end LiftingSection

/-! ### Generalizing Ziegler's Isomorphism (`DGH:thm:PathZEquiv`) and Extension Lemma
(`DGH:lem:ExtLem`) -/

section PathZieglerSection

/-- The interval `[J_s, J_s ∪ J_F]` of realizable `(k + 2)`-sets inside `RealizableSet V (k + 2)`,
ordered by induced single-step inclusion. -/
@[expose] def PathIntervalSet (V : Finset α) (k : ℕ) (J : Finset (Finset α)) : Type _ :=
  { U : RealizableSet V (k + 2) //
    suffixPackets V (k + 1) J ⊆ U.1 ∧
      U.1 ⊆ suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J }

instance instPartialOrderPathIntervalSet {V : Finset α} {k : ℕ} {J : Finset (Finset α)} :
    PartialOrder (PathIntervalSet V k J) :=
  Subtype.partialOrder _

@[simp] theorem le_pathIntervalSet_iff {V : Finset α} {k : ℕ} {J : Finset (Finset α)}
    {U₁ U₂ : PathIntervalSet V k J} : U₁ ≤ U₂ ↔ U₁.1 ≤ U₂.1 := Iff.rfl

variable {V : Finset α} {k : ℕ} {J : Finset (Finset α)}

/-- Injectivity of `pathInvSetQ` on `PathBruhatOrder V k J` (`DGH:thm:PathZEquiv`). -/
theorem pathBruhatOrder_inj [NeZero k] :
    Function.Injective (pathInvSetQ (V := V) (k := k) (J := J)) := by
  intro r₁ r₂ heq
  induction r₁ using Quotient.inductionOn with | h γ₁ =>
    induction r₂ using Quotient.inductionOn with | h γ₂ =>
      rw [pathInvSetQ_mk, pathInvSetQ_mk] at heq
      obtain ⟨τ⟩ := exists_pathFromSet_of_isRealizable γ₁.subset γ₁.isRealizable
      have hconcat : invSet (maxChainAdmOrder (γ₁.concat τ)) =
          invSet (maxChainAdmOrder (γ₂.concat τ)) := by
        rw [invSet_concat, invSet_concat, heq]
      obtain ⟨_, _, hagree₁⟩ := pathToSet_extend_admOrder_of γ₁ τ
      obtain ⟨_, _, hagree₂⟩ := pathToSet_extend_admOrder_of γ₂ τ
      have hsh : ∀ ⦃a b : Finset α⦄, a ∈ J → b ∈ J → SharePacket a b (k + 1) →
          (γ₁.toFinsetOrder.lt a b ↔ γ₂.toFinsetOrder.lt a b) := by
        intro a b haJ hbJ ⟨X, hXc, haX, hbX⟩
        by_cases hab : a = b
        · subst hab; simp [γ₁.toFinsetOrder.lt_irrefl, γ₂.toFinsetOrder.lt_irrefl]
        have hXv := mem_powersetCard_of_packet_ne hXc (γ₁.subset haJ) (γ₁.subset hbJ) hab haX hbX
        rw [← hagree₁ haJ hbJ, ← hagree₂ haJ hbJ]
        by_cases hmem : X ∈ invSet (maxChainAdmOrder (γ₁.concat τ))
        · have hmem₂ : X ∈ invSet (maxChainAdmOrder (γ₂.concat τ)) := hconcat ▸ hmem
          rcases lexLt_trichotomous a b with h | rfl | h
          · exact iff_of_false
              ((maxChainAdmOrder (γ₁.concat τ)).lt_asymm
                ((mem_invSet_iff_forall (by omega) hXv).mp hmem haX hbX h))
              ((maxChainAdmOrder (γ₂.concat τ)).lt_asymm
                ((mem_invSet_iff_forall (by omega) hXv).mp hmem₂ haX hbX h))
          · exact absurd rfl hab
          · exact iff_of_true ((mem_invSet_iff_forall (by omega) hXv).mp hmem hbX haX h)
              ((mem_invSet_iff_forall (by omega) hXv).mp hmem₂ hbX haX h)
        · have hnot₂ : X ∉ invSet (maxChainAdmOrder (γ₂.concat τ)) := hconcat ▸ hmem
          rcases lexLt_trichotomous a b with h | rfl | h
          · exact iff_of_true ((not_mem_invSet_iff_forall hXv).mp hmem haX hbX h)
              ((not_mem_invSet_iff_forall hXv).mp hnot₂ haX hbX h)
          · exact absurd rfl hab
          · exact iff_of_false
              ((maxChainAdmOrder (γ₁.concat τ)).lt_asymm
                ((not_mem_invSet_iff_forall hXv).mp hmem hbX haX h))
              ((maxChainAdmOrder (γ₂.concat τ)).lt_asymm
                ((not_mem_invSet_iff_forall hXv).mp hnot₂ hbX haX h))
      obtain ⟨γ₂', heqv, hfo⟩ := exists_pathToSet_of_swapEquiv (swapEquiv_of_sharePacket hsh)
      have hγ : γ₂' = γ₂ := PathToSet.toFinsetOrder_injective hfo
      exact Quotient.sound (hγ ▸ heqv)

private lemma singleStep_flip_path [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) {U₁ U₂ : PathIntervalSet V k J}
    (hcov : SingleStepCov U₁.1 U₂.1) (r₁ : PathBruhatOrder V k J)
    (hr₁ : pathInvSetQ r₁ = U₁.1.1) :
    ∃ (X : Finset α) (r₂ : PathBruhatOrder V k J),
      PathUpwardFlip r₁ X r₂ ∧ pathInvSetQ r₂ = U₂.1.1 := by
  classical
  obtain ⟨X, hX, hXnot, hU2⟩ := singleStepCov_iff.mp hcov
  have hXF : X ∈ fullPackets V (k + 1) J :=
    (Finset.mem_union.mp (U₂.2.2 (hU2 ▸ Finset.mem_insert_self X U₁.1.1))).resolve_left
      fun hs ↦ hXnot (U₁.2.1 hs)
  let R₁ := (zieglerOrderIso (V := V) (k := k + 1)).symm U₁.1
  have hR1 : invSetQ R₁ = U₁.1.1 := by
    rw [← zieglerOrderIso_apply]
    exact congrArg Subtype.val (zieglerOrderIso.apply_symm_apply U₁.1)
  have hU2real : IsRealizable V (k + 2) (insert X (invSetQ R₁)) := by
    rw [hR1, ← hU2]; exact U₂.1.2.2
  obtain ⟨_, σ₀, hfl₀, hQ₁, hnot₀, _⟩ :=
    singleStep_flip (by omega : 1 ≤ k + 1) R₁ hX (hR1.symm ▸ hXnot) hU2real
  have hinv₀ : invSet σ₀ = U₁.1.1 := by
    rw [← invSetQ_mk σ₀, hQ₁, hR1]
  let tier : Finset α → ℕ := fun u ↦ if u ∈ J then 0 else 1
  let rOrd : Finset α → Finset α → Prop := fun u v ↦
    tier u < tier v ∨ (tier u = tier v ∧ σ₀.lt u v)
  let fo : FinsetOrder (V.powersetCard (k + 1)) :=
    FinsetOrder.ofStrictTotalOn (V.powersetCard (k + 1)) rOrd
      (fun a _ h ↦ h.elim (lt_irrefl _) (fun ⟨_, hl⟩ ↦ σ₀.lt_irrefl a hl))
      (fun a _ b _ c _ hab hbc ↦ by
        rcases hab with h1 | ⟨he1, h1⟩ <;> rcases hbc with h2 | ⟨he2, h2⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl (he2 ▸ h1)
        · exact Or.inl (he1 ▸ h2)
        · exact Or.inr ⟨he1.trans he2, σ₀.lt_trans h1 h2⟩)
      (fun a ha b hb hne ↦ by
        rcases lt_trichotomy (tier a) (tier b) with h | he | h
        · exact Or.inl (Or.inl h)
        · rcases σ₀.lt_trichotomous ha hb with hl | rfl | hl
          · exact Or.inl (Or.inr ⟨he, hl⟩)
          · exact absurd rfl hne
          · exact Or.inr (Or.inr ⟨he.symm, hl⟩)
        · exact Or.inr (Or.inl h))
  have hfo_iff : ∀ {u v}, u ∈ V.powersetCard (k + 1) → v ∈ V.powersetCard (k + 1) →
      (fo.lt u v ↔ rOrd u v) := fun hu hv ↦ by
    dsimp only [fo]; rw [FinsetOrder.lt_ofStrictTotalOn_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, hv, h⟩⟩
  have hadm : IsAdmissible V (k + 1) fo := fun Y hY ↦ by
    rcases packet_mem_cases hJ hY with hYp | hYs | hYF | hY0
    · left; intro u v hu hv huv
      have hYnot : Y ∉ invSet σ₀ := by
        rw [hinv₀]; intro hmem
        exact (Finset.mem_union.mp (U₁.2.2 hmem)).elim
          (fun hs ↦ Finset.disjoint_left.mp (disjoint_prefix_suffix V (k + 1) J) hYp hs)
          (fun hF ↦ Finset.disjoint_left.mp (disjoint_full_prefix V (k + 1) J) hF hYp)
      have hσ := (not_mem_invSet_iff_forall hY).mp hYnot hu hv huv
      rw [hfo_iff (packet_subset_powersetCard hY hu) (packet_subset_powersetCard hY hv)]
      by_cases huJ : u ∈ J <;> by_cases hvJ : v ∈ J
      · exact Or.inr ⟨by simp [tier, huJ, hvJ], hσ⟩
      · exact Or.inl (by simp [tier, huJ, hvJ])
      · exact absurd ((mem_prefixPackets.mp hYp).2.2.2 hu hv huv hvJ) huJ
      · exact Or.inr ⟨by simp [tier, huJ, hvJ], hσ⟩
    · right; intro u v hu hv huv
      have hσ := (mem_invSet_iff_forall (by omega : 1 ≤ k + 1) hY).mp
        (hinv₀.symm ▸ U₁.2.1 hYs) hu hv huv
      rw [hfo_iff (packet_subset_powersetCard hY hv) (packet_subset_powersetCard hY hu)]
      by_cases huJ : u ∈ J <;> by_cases hvJ : v ∈ J
      · exact Or.inr ⟨by simp [tier, huJ, hvJ], hσ⟩
      · exact absurd ((mem_suffixPackets.mp hYs).2.2.2 hu hv huv huJ) hvJ
      · exact Or.inl (by simp [tier, huJ, hvJ])
      · exact Or.inr ⟨by simp [tier, huJ, hvJ], hσ⟩
    · have ht_zero : ∀ {u}, u ∈ packet Y (k + 1) → tier u = 0 := fun hu ↦ by
        have hmem := (mem_fullPackets.mp hYF).2 hu
        dsimp only [tier]; split_ifs; rfl
      exact (σ₀.admissible Y hY).elim
        (fun h ↦ Or.inl fun u v hu hv huv ↦ (hfo_iff (packet_subset_powersetCard hY hu)
          (packet_subset_powersetCard hY hv)).mpr (Or.inr
            ⟨(ht_zero hu).trans (ht_zero hv).symm, h hu hv huv⟩))
        (fun h ↦ Or.inr fun u v hu hv huv ↦ (hfo_iff (packet_subset_powersetCard hY hv)
          (packet_subset_powersetCard hY hu)).mpr (Or.inr
            ⟨(ht_zero hv).trans (ht_zero hu).symm, h hu hv huv⟩))
    · have ht_one : ∀ {u}, u ∈ packet Y (k + 1) → tier u = 1 := fun hu ↦ by
        have hn := Finset.disjoint_left.mp (mem_emptyPackets.mp hY0).2 hu
        dsimp only [tier]; split_ifs; rfl
      exact (σ₀.admissible Y hY).elim
        (fun h ↦ Or.inl fun u v hu hv huv ↦ (hfo_iff (packet_subset_powersetCard hY hu)
          (packet_subset_powersetCard hY hv)).mpr (Or.inr
            ⟨(ht_one hu).trans (ht_one hv).symm, h hu hv huv⟩))
        (fun h ↦ Or.inr fun u v hu hv huv ↦ (hfo_iff (packet_subset_powersetCard hY hv)
          (packet_subset_powersetCard hY hu)).mpr (Or.inr
            ⟨(ht_one hv).trans (ht_one hu).symm, h hu hv huv⟩))
  let σ : AdmOrder V (k + 1) := ⟨fo, hadm⟩
  have hpref : σ.toFinsetOrder.IsPrefixOf J := fun a b ha hb hbn ↦
    (hfo_iff (hJsub ha) hb).mpr (Or.inl (by simp [tier, ha, hbn]))
  have hinv_σ : invSet σ = invSet σ₀ := by
    ext Y; by_cases hYv : Y ∈ V.powersetCard (k + 2)
    · rw [mem_invSet_iff_forall (by omega : 1 ≤ k + 1) hYv,
        mem_invSet_iff_forall (by omega : 1 ≤ k + 1) hYv]
      obtain ⟨a, b, ha, hb, hab⟩ := exists_lexLt_in_packet (by omega : 1 ≤ k + 1) hYv
      rcases packet_mem_cases hJ hYv with hYp | hYs | hYF | hY0
      · have hn1 : ¬ ∀ ⦃u v⦄, u ∈ packet Y (k + 1) → v ∈ packet Y (k + 1) → lexLt u v →
            σ.lt v u := fun h ↦ σ.lt_asymm (not_mem_invSet_of_isPrefixOf_prefix
            (by omega) hpref hYp |> fun hn ↦ (not_mem_invSet_iff_forall hYv).mp hn ha hb hab)
            (h ha hb hab)
        have hn2 : ¬ ∀ ⦃u v⦄, u ∈ packet Y (k + 1) → v ∈ packet Y (k + 1) → lexLt u v →
            σ₀.lt v u := fun h ↦ by
          have hmem : Y ∈ invSet σ₀ := (mem_invSet_iff_forall (by omega) hYv).mpr h
          rw [hinv₀] at hmem
          exact (Finset.mem_union.mp (U₁.2.2 hmem)).elim
            (Finset.disjoint_left.mp (disjoint_prefix_suffix V (k + 1) J) hYp)
            (fun hF ↦ Finset.disjoint_left.mp (disjoint_full_prefix V (k + 1) J) hF hYp)
        exact iff_of_false hn1 hn2
      · have hy1 : ∀ ⦃u v⦄, u ∈ packet Y (k + 1) → v ∈ packet Y (k + 1) → lexLt u v →
            σ.lt v u := (mem_invSet_iff_forall (by omega) hYv).mp
            (mem_invSet_of_isPrefixOf_suffix hpref hYs)
        have hy2 : ∀ ⦃u v⦄, u ∈ packet Y (k + 1) → v ∈ packet Y (k + 1) → lexLt u v →
            σ₀.lt v u := (mem_invSet_iff_forall (by omega) hYv).mp (hinv₀.symm ▸ U₁.2.1 hYs)
        exact iff_of_true hy1 hy2
      · have hagree : ∀ ⦃u v⦄, u ∈ packet Y (k + 1) → v ∈ packet Y (k + 1) →
            (σ.lt u v ↔ σ₀.lt u v) := fun {u v} hu hv ↦ by
          change fo.lt u v ↔ σ₀.lt u v
          rw [hfo_iff (packet_subset_powersetCard hYv hu) (packet_subset_powersetCard hYv hv)]
          dsimp only [rOrd, tier]
          simp [(mem_fullPackets.mp hYF).2 hu, (mem_fullPackets.mp hYF).2 hv]
        exact ⟨fun h _ _ hu hv huv ↦ (hagree hv hu).mp (h hu hv huv),
          fun h _ _ hu hv huv ↦ (hagree hv hu).mpr (h hu hv huv)⟩
      · have hagree : ∀ ⦃u v⦄, u ∈ packet Y (k + 1) → v ∈ packet Y (k + 1) →
            (σ.lt u v ↔ σ₀.lt u v) := fun {u v} hu hv ↦ by
          change fo.lt u v ↔ σ₀.lt u v
          rw [hfo_iff (packet_subset_powersetCard hYv hu) (packet_subset_powersetCard hYv hv)]
          dsimp only [rOrd, tier]
          simp [Finset.disjoint_left.mp (mem_emptyPackets.mp hY0).2 hu,
            Finset.disjoint_left.mp (mem_emptyPackets.mp hY0).2 hv]
        exact ⟨fun h _ _ hu hv huv ↦ (hagree hv hu).mp (h hu hv huv),
          fun h _ _ hu hv huv ↦ (hagree hv hu).mpr (h hu hv huv)⟩
    · exact iff_of_false (fun h ↦ hYv (invSet_subset _ h)) (fun h ↦ hYv (invSet_subset _ h))
  let γ := admOrderPrefixToPath σ hJsub hpref
  have hγ_lt : ∀ ⦃u v⦄, u ∈ J → v ∈ J → (γ.toFinsetOrder.lt u v ↔ σ₀.lt u v) :=
    fun {u v} hu hv ↦ by
      rw [lt_admOrderPrefixToPath_iff σ hJsub hpref]
      change (u ∈ J ∧ v ∈ J ∧ fo.lt u v) ↔ σ₀.lt u v
      rw [hfo_iff (hJsub hu) (hJsub hv)]
      dsimp only [rOrd, tier]; simp [hu, hv]
  have hXγ : X ∈ flippablePacketsPath γ := by
    refine mem_flippablePacketsPath.mpr ⟨hXF, fun a b c ha hc hab hbc ↦ ?_⟩
    have hbJ : b ∈ J := hab.mem_right
    exact (mem_flippablePackets.mp hfl₀).2 ha hc
      ((hγ_lt ((mem_fullPackets.mp hXF).2 ha) hbJ).mp hab)
      ((hγ_lt hbJ ((mem_fullPackets.mp hXF).2 hc)).mp hbc)
  have hinv_γ : pathInvSet γ = U₁.1.1 := by
    rw [← invSetOn_pathToSet_toAdmOrderOn]
    have hres : pathToSet_toAdmOrderOn γ = admOrderRestrictPrefix σ hJsub hpref :=
      AdmOrderOn.ext (FinsetOrder.ext
        ((admOrderPrefixToPath_toList σ hJsub hpref).trans
          (admOrderRestrictPrefix_toList σ hJsub hpref).symm))
    rw [hres, invSetOn_admOrderRestrictPrefix (by omega) σ hJsub hpref, hinv_σ, hinv₀]
    exact Finset.inter_eq_left.mpr U₁.2.2
  have hr₁' : Quotient.mk (pathElemEquivSetoid V k J) γ = r₁ :=
    pathBruhatOrder_inj (by rw [pathInvSetQ_mk, hinv_γ, hr₁])
  let r₂ := Quotient.mk (pathElemEquivSetoid V k J) (packetFlipPath γ hXγ)
  refine ⟨X, r₂, ⟨γ, hXγ, hr₁', hinv_γ.symm ▸ hXnot, rfl⟩, ?_⟩
  rw [pathInvSetQ_mk, invSet_packetFlipPath_of_notMem γ hXγ (hinv_γ.symm ▸ hXnot), hinv_γ, hU2]

/-- Generalized Ziegler isomorphism (`DGH:thm:PathZEquiv`): `PathBruhatOrder V k J` is order
isomorphic via `r ↦ pathInvSetQ r` to the interval `[J_s, J_s ∪ J_F]` in
`RealizableSet V (k + 2)`. -/
noncomputable def pathZieglerOrderIso (V : Finset α) (k : ℕ) [NeZero k]
    (J : Finset (Finset α)) (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) :
    PathBruhatOrder V k J ≃o PathIntervalSet V k J :=
  let toFun : PathBruhatOrder V k J → PathIntervalSet V k J := fun r ↦
    ⟨⟨pathInvSetQ r, pathInvSetQ_subset r, pathInvSetQ_isRealizable r⟩,
      suffixPackets_subset_pathInvSetQ r, pathInvSetQ_subset_union_full r⟩
  let invFun : PathIntervalSet V k J → PathBruhatOrder V k J := fun U ↦
    let σ₀ := (invSet_surj (by omega : 1 ≤ k + 1) U.1.2.1 U.1.2.2).choose
    have hσ₀ : invSet σ₀ = U.1.1 :=
      (invSet_surj (by omega : 1 ≤ k + 1) U.1.2.1 U.1.2.2).choose_spec
    have hdisj : Disjoint (prefixPackets V (k + 1) J) (invSet σ₀) := by
      rw [hσ₀]
      exact Finset.disjoint_of_subset_right U.2.2
        (Finset.disjoint_union_right.mpr
          ⟨disjoint_prefix_suffix V (k + 1) J, (disjoint_full_prefix V (k + 1) J).symm⟩)
    let h := exists_elemEquiv_prefix (by omega : 1 ≤ k + 1) hJsub hJ σ₀
      (hσ₀.symm ▸ U.2.1) hdisj
    Quotient.mk (pathElemEquivSetoid V k J) (admOrderPrefixToPath h.choose hJsub h.choose_spec.2)
  have hinv_inv : ∀ U : PathIntervalSet V k J, pathInvSetQ (invFun U) = U.1.1 := fun U ↦ by
    dsimp only [invFun]; rw [pathInvSetQ_mk]
    let σ₀ := (invSet_surj (by omega : 1 ≤ k + 1) U.1.2.1 U.1.2.2).choose
    have hσ₀ : invSet σ₀ = U.1.1 :=
      (invSet_surj (by omega : 1 ≤ k + 1) U.1.2.1 U.1.2.2).choose_spec
    have hdisj : Disjoint (prefixPackets V (k + 1) J) (invSet σ₀) := by
      rw [hσ₀]
      exact Finset.disjoint_of_subset_right U.2.2
        (Finset.disjoint_union_right.mpr
          ⟨disjoint_prefix_suffix V (k + 1) J, (disjoint_full_prefix V (k + 1) J).symm⟩)
    let h := exists_elemEquiv_prefix (by omega : 1 ≤ k + 1) hJsub hJ σ₀
      (hσ₀.symm ▸ U.2.1) hdisj
    let σ := h.choose
    have hpref := h.choose_spec.2
    have hinv_σ : invSet σ = U.1.1 := (invSet_eq_of_elemEquiv h.choose_spec.1).symm.trans hσ₀
    have hres : pathToSet_toAdmOrderOn (admOrderPrefixToPath σ hJsub hpref) =
        admOrderRestrictPrefix σ hJsub hpref :=
      AdmOrderOn.ext (FinsetOrder.ext
        ((admOrderPrefixToPath_toList σ hJsub hpref).trans
          (admOrderRestrictPrefix_toList σ hJsub hpref).symm))
    rw [← invSetOn_pathToSet_toAdmOrderOn, hres,
      invSetOn_admOrderRestrictPrefix (by omega) σ hJsub hpref, hinv_σ]
    exact Finset.inter_eq_left.mpr U.2.2
  { toFun := toFun
    invFun := invFun
    left_inv r := pathBruhatOrder_inj (hinv_inv (toFun r))
    right_inv U := Subtype.ext (Subtype.ext (hinv_inv U))
    map_rel_iff' := fun {r₁ r₂} ↦ by
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · change SingleStepLE (toFun r₁).1 (toFun r₂).1 at hle
        suffices h : ∀ {C : RealizableSet V (k + 2)}, SingleStepLE (toFun r₁).1 C →
            C.1 ⊆ (toFun r₂).1.1 →
            ∃ rC : PathBruhatOrder V k J, pathInvSetQ rC = C.1 ∧ r₁ ≤ rC by
          obtain ⟨rC, hrC, hle'⟩ := h hle Finset.Subset.rfl
          exact (pathBruhatOrder_inj hrC) ▸ hle'
        intro C hss
        induction hss with
        | refl => intro _; exact ⟨r₁, rfl, le_rfl⟩
        | @tail B C hAB hBC ih =>
          intro hCU
          have hBU : B.1 ⊆ (toFun r₂).1.1 := hBC.1.trans hCU
          obtain ⟨rB, hrB, hr1B⟩ := ih hBU
          let BU : PathIntervalSet V k J := ⟨B, (toFun r₁).2.1.trans (subset_of_singleStepLE hAB),
            hBU.trans (toFun r₂).2.2⟩
          let CU : PathIntervalSet V k J := ⟨C, (toFun r₁).2.1.trans
            ((subset_of_singleStepLE hAB).trans hBC.1), hCU.trans (toFun r₂).2.2⟩
          obtain ⟨X, rC, hflip, hrC⟩ :=
            singleStep_flip_path hJsub hJ (U₁ := BU) (U₂ := CU) hBC rB hrB
          exact ⟨rC, hrC, hr1B.trans (Relation.ReflTransGen.single ⟨X, hflip⟩)⟩
      · rw [le_pathBruhatOrder_iff] at hle
        change SingleStepLE (toFun r₁).1 (toFun r₂).1
        induction hle with
        | refl => exact singleStepLE_refl _
        | @tail a b _ hab ih =>
          obtain ⟨X, hflip⟩ := hab
          obtain ⟨hXF, hnot, heq⟩ := pathUpwardFlip_invSetQ hflip
          exact ih.trans (Relation.ReflTransGen.single
            (singleStepCov_iff.mpr ⟨X, fullPackets_subset hXF, hnot, heq⟩)) }

@[simp] theorem pathZieglerOrderIso_apply [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (r : PathBruhatOrder V k J) :
    (pathZieglerOrderIso V k J hJsub hJ r).1.1 = pathInvSetQ r := by
  dsimp only [pathZieglerOrderIso]; rfl

@[simp] theorem pathInvSetQ_pathZieglerOrderIso_symm [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (U : PathIntervalSet V k J) :
    pathInvSetQ ((pathZieglerOrderIso V k J hJsub hJ).symm U) = U.1.1 := by
  rw [← pathZieglerOrderIso_apply hJsub hJ]
  exact congrArg (fun x : PathIntervalSet V k J ↦ x.1.1)
    ((pathZieglerOrderIso V k J hJsub hJ).apply_symm_apply U)

/-- Order isomorphism between `SecondBruhatOrder V (k + 1) J` and `PathIntervalSet V k J`. -/
noncomputable def secondBruhatZieglerOrderIso (V : Finset α) (k : ℕ) [NeZero k]
    (J : Finset (Finset α)) (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) :
    SecondBruhatOrder V (k + 1) J ≃o PathIntervalSet V k J :=
  (secondBruhatOrderIsoPathBruhatOrder V k J hJsub hJ).trans
    (pathZieglerOrderIso V k J hJsub hJ)

@[simp] theorem secondBruhatZieglerOrderIso_apply [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (r : SecondBruhatOrder V (k + 1) J) :
    (secondBruhatZieglerOrderIso V k J hJsub hJ r).1.1 = invSetOnQ r := by
  dsimp only [secondBruhatZieglerOrderIso, OrderIso.trans_apply]
  rw [pathZieglerOrderIso_apply, pathInvSetQ_secondBruhatOrderIsoPathBruhatOrder]

@[simp] theorem invSetOnQ_secondBruhatZieglerOrderIso_symm [NeZero k]
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (U : PathIntervalSet V k J) :
    invSetOnQ ((secondBruhatZieglerOrderIso V k J hJsub hJ).symm U) = U.1.1 := by
  rw [← secondBruhatZieglerOrderIso_apply hJsub hJ]
  exact congrArg (fun x : PathIntervalSet V k J ↦ x.1.1)
    ((secondBruhatZieglerOrderIso V k J hJsub hJ).apply_symm_apply U)

/-- Every saturated path `γ : PathToSet V k J` extends to a maximal chain `γ.concat τ` with
`invSet (maxChainAdmOrder (γ.concat τ)) = pathInvSet γ` (`DGH:lem:ExtLem`). -/
theorem exists_pathFromSet_invSet_concat_eq [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (γ : PathToSet V k J) :
    ∃ τ : PathFromSet V k J, invSet (maxChainAdmOrder (γ.concat τ)) = pathInvSet γ := by
  have hreal : IsRealizable V (k + 2) (pathInvSet γ) := by
    rw [← invSetOn_pathToSet_toAdmOrderOn]
    exact invSetOn_isRealizable (by omega : 1 ≤ k + 1) hJ _
  obtain ⟨σ₀, hσ₀⟩ := invSet_surj (by omega : 1 ≤ k + 1) (pathInvSet_subset γ) hreal
  obtain ⟨σ, heq, hpref⟩ := exists_elemEquiv_prefix (by omega : 1 ≤ k + 1) hJsub hJ σ₀
    (hσ₀ ▸ suffixPackets_subset_pathInvSet γ) (hσ₀ ▸ disjoint_prefixPackets_pathInvSet γ)
  have hinv_σ : invSet σ = pathInvSet γ := (invSet_eq_of_elemEquiv heq).symm.trans hσ₀
  let J' := V.powersetCard (k + 1) \ J
  have hpref_rev : σ.rev.toFinsetOrder.IsPrefixOf J' := fun a b ha hb hbn ↦ by
    have hbJ : b ∈ J := by
      by_contra hnb; exact hbn (Finset.mem_sdiff.mpr ⟨hb, hnb⟩)
    exact σ.lt_rev_iff.mpr (hpref hbJ (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2)
  let γ_rev := admOrderPrefixToPath σ.rev Finset.sdiff_subset hpref_rev
  have hrev_rMin : rRev (rMin V k) = rMax V k :=
    invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k))
      (by rw [invSetQ_rRev (Nat.pos_of_ne_zero (NeZero.ne k)), invSetQ_rMin,
        invSetQ_rMax V (Nat.pos_of_ne_zero (NeZero.ne k)), Finset.sdiff_empty])
  let τ : PathFromSet V k J :=
    { chain := fun i ↦ rRev (γ_rev.chain i.rev)
      start_inv := by
        rw [show (0 : Fin (J'.card + 1)).rev = ⟨J'.card, Nat.lt_succ_self _⟩ from
            Fin.ext (by simp),
          invSetQ_rRev (Nat.pos_of_ne_zero (NeZero.ne k)), γ_rev.end_inv]
        exact Finset.sdiff_sdiff_eq_self hJsub
      end_eq := by
        rw [show (⟨J'.card, Nat.lt_succ_self _⟩ : Fin (J'.card + 1)).rev = 0 from
            Fin.ext (by simp),
          γ_rev.start_eq, hrev_rMin]
      step_cov := fun i ↦ by
        rw [Fin.rev_castSucc, Fin.rev_succ]
        exact rRev_covBy_iff.mp (γ_rev.step_cov i.rev) }
  have htr : τ.transpose = γ_rev := by
    ext1; funext i
    change rRev (rRev (γ_rev.chain i.rev.rev)) = γ_rev.chain i
    rw [rRev_rRev, Fin.rev_rev]
  refine ⟨τ, ?_⟩
  rw [invSet_concat γ τ]
  suffices hemp : emptyPackets V (k + 1) J ∩ pathFromInvSet τ = ∅ by
    rw [hemp, Finset.union_empty]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro X hm
  obtain ⟨hX0, hXτ⟩ := Finset.mem_inter.mp hm
  have hXF' : X ∈ fullPackets V (k + 1) J' := by
    dsimp only [J']; rw [fullPackets_sdiff]; exact hX0
  have hXv : X ∈ V.powersetCard (k + 2) := (mem_emptyPackets.mp hX0).1
  have hXnot_σ : X ∉ invSet σ := by
    rw [hinv_σ]; exact fun hmem ↦ (Finset.mem_union.mp (pathInvSet_subset_union_full γ hmem)).elim
      (Finset.disjoint_left.mp (disjoint_empty_suffix V (k + 1) J) hX0)
      (Finset.disjoint_left.mp (disjoint_full_empty V (k + 1) J).symm hX0)
  have hXγ : X ∈ pathInvSet τ.transpose := by
    rw [htr]; refine mem_pathInvSet.mpr (Or.inl ⟨hXF', fun a b ha hb hab ↦ ?_⟩)
    rw [lt_admOrderPrefixToPath_iff σ.rev Finset.sdiff_subset hpref_rev]
    exact ⟨(mem_fullPackets.mp hXF').2 hb, (mem_fullPackets.mp hXF').2 ha,
      σ.lt_rev_iff.mpr ((not_mem_invSet_iff_forall hXv).mp hXnot_σ ha hb hab)⟩
  exact (mem_pathFromInvSet.mp hXτ).2 hXγ

end PathZieglerSection

/-! ### Source and Sink Elements of `PathBruhatOrder` and `SecondBruhatOrder`
(`DGH:thm:PathSnk`, `DGH:def:JBruhatOrd`) -/

section SourceSinkSection

variable {V : Finset α} {k : ℕ} {J : Finset (Finset α)}

/-- Minimum endpoint `J_s` in `PathIntervalSet V k J` when `J` is realizable. -/
@[expose] noncomputable def suffixPathIntervalSet (hJ : IsRealizable V (k + 1) J) :
    PathIntervalSet V k J :=
  ⟨⟨suffixPackets V (k + 1) J, suffixPackets_subset, suffixPackets_isRealizable hJ⟩,
    Finset.Subset.rfl, Finset.subset_union_left⟩

/-- Maximum endpoint `J_s ∪ J_F` in `PathIntervalSet V k J` when `J` is realizable. -/
@[expose] noncomputable def unionSuffixFullPathIntervalSet (hJ : IsRealizable V (k + 1) J) :
    PathIntervalSet V k J :=
  ⟨⟨suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J,
    Finset.union_subset suffixPackets_subset fullPackets_subset,
    union_suffix_full_isRealizable hJ⟩,
    Finset.subset_union_left, Finset.Subset.rfl⟩

@[simp] theorem coe_suffixPathIntervalSet (hJ : IsRealizable V (k + 1) J) :
    (suffixPathIntervalSet hJ).1.1 = suffixPackets V (k + 1) J := rfl

@[simp] theorem coe_unionSuffixFullPathIntervalSet (hJ : IsRealizable V (k + 1) J) :
    (unionSuffixFullPathIntervalSet hJ).1.1 =
      suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J := rfl

private lemma disjoint_prefixPackets_suffixPackets_of_subset {m : ℕ} {A B : Finset (Finset α)}
    (hAB : A ⊆ B) : Disjoint (prefixPackets V m A) (suffixPackets V m B) := by
  rw [Finset.disjoint_left]; intro X hAp hBs
  have hXne : X.Nonempty := Finset.card_pos.mp
    (by rw [(Finset.mem_powersetCard.mp (mem_prefixPackets.mp hAp).1).2]; omega)
  exact packet_erase_notMem_of_suffix hBs hXne (hAB (packet_erase_mem_of_prefix hAp hXne))

private lemma disjoint_prefixPackets_suffixPackets_of_subset_right {m : ℕ}
    {A B : Finset (Finset α)} (hAB : A ⊆ B) :
    Disjoint (prefixPackets V m B) (suffixPackets V m A) := by
  rw [Finset.disjoint_left]; intro X hBp hAs
  have hXne : X.Nonempty := Finset.card_pos.mp
    (by rw [(Finset.mem_powersetCard.mp (mem_prefixPackets.mp hBp).1).2]; omega)
  exact packet_erase_notMem_of_prefix hBp hXne (hAB (packet_erase_mem_of_suffix hAs hXne))

private lemma suffixPackets_suffix_subset (K : PathIntervalSet V k J) :
    suffixPackets V (k + 2) (suffixPackets V (k + 1) J) ⊆ suffixPackets V (k + 2) K.1.1 := by
  intro X hXs
  rcases Finset.mem_union.mp (suffixPackets_subset_of_subset_right K.1.2.2 K.2.1 hXs) with
      hKs | hKF
  · exact hKs
  · exfalso
    have hX := (mem_fullPackets.mp hKF).1
    have hPsub : packet X (k + 2) ⊆ fullPackets V (k + 1) J ∪ suffixPackets V (k + 1) J :=
      ((mem_fullPackets.mp hKF).2.trans K.2.2).trans (Finset.union_comm _ _).subset
    have hFn : (packet X (k + 2) ∩ fullPackets V (k + 1) J).Nonempty := by
      obtain ⟨v, hv⟩ := (mem_suffixPackets.mp hXs).2.2.1; rw [Finset.mem_sdiff] at hv
      exact ⟨v, Finset.mem_inter.mpr
        ⟨hv.1, (Finset.mem_union.mp (K.2.2 ((mem_fullPackets.mp hKF).2 hv.1))).resolve_left hv.2⟩⟩
    exact (forbidden_four_segmentations hX).1 ⟨hPsub, hFn, (mem_suffixPackets.mp hXs).2.1,
      fun u hu v hv ↦ by
        rw [Finset.mem_inter] at hu hv
        rcases lexLt_trichotomous u v with h | rfl | h
        · exact h
        · exact absurd hu.2 (Finset.disjoint_left.mp (disjoint_full_suffix V (k + 1) J).symm hv.2)
        · exact absurd hu.2 (Finset.disjoint_left.mp (disjoint_full_suffix V (k + 1) J).symm
            ((mem_suffixPackets.mp hXs).2.2.2 hv.1 hu.1 h hv.2))⟩

private lemma union_suffix_full_suffix_subset (hJ : IsRealizable V (k + 1) J)
    (K : PathIntervalSet V k J) :
    suffixPackets V (k + 2) (suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J) ⊆
      suffixPackets V (k + 2) K.1.1 := by
  intro X hXs
  rcases Finset.mem_union.mp (suffixPackets_subset_of_subset K.1.2.2 K.2.2 hXs) with hKs | hK0
  · exact hKs
  · exfalso
    have hX := (mem_suffixPackets.mp hXs).1
    have hdisj_s : Disjoint (packet X (k + 2)) (suffixPackets V (k + 1) J) :=
      (mem_emptyPackets.mp hK0).2.mono_right K.2.1
    have hFn : (packet X (k + 2) ∩ fullPackets V (k + 1) J).Nonempty := by
      obtain ⟨u, hu⟩ := (mem_suffixPackets.mp hXs).2.1; rw [Finset.mem_inter] at hu
      exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, (Finset.mem_union.mp hu.2).resolve_left
        (Finset.disjoint_left.mp hdisj_s hu.1)⟩⟩
    have hdisj_0 : Disjoint (packet X (k + 2)) (emptyPackets V (k + 1) J) :=
      (disjoint_fullPackets_emptyPackets hX).resolve_left
        (Finset.not_disjoint_iff.mpr ⟨hFn.choose,
          (Finset.mem_inter.mp hFn.choose_spec).1, (Finset.mem_inter.mp hFn.choose_spec).2⟩)
    have hPsub : packet X (k + 2) ⊆ prefixPackets V (k + 1) J ∪ fullPackets V (k + 1) J := by
      intro w hw
      rcases packet_mem_cases hJ (packet_subset_powersetCard hX hw) with hp | hs | hF | h0
      · exact Finset.mem_union_left _ hp
      · exact absurd hs (Finset.disjoint_left.mp hdisj_s hw)
      · exact Finset.mem_union_right _ hF
      · exact absurd h0 (Finset.disjoint_left.mp hdisj_0 hw)
    have hpn : (packet X (k + 2) ∩ prefixPackets V (k + 1) J).Nonempty := by
      obtain ⟨v, hv⟩ := (mem_suffixPackets.mp hXs).2.2.1; rw [Finset.mem_sdiff] at hv
      refine ⟨v, Finset.mem_inter.mpr ⟨hv.1, ?_⟩⟩
      exact (Finset.mem_union.mp (hPsub hv.1)).resolve_right fun hF ↦
        hv.2 (Finset.mem_union_right _ hF)
    exact (forbidden_four_segmentations hX).2.1 ⟨hPsub, hpn, hFn, fun u hu v hv ↦ by
      rw [Finset.mem_inter] at hu hv
      rcases lexLt_trichotomous u v with h | rfl | h
      · exact h
      · exact absurd hu.2 (Finset.disjoint_left.mp (disjoint_full_prefix V (k + 1) J) hv.2)
      · exact absurd ((mem_suffixPackets.mp hXs).2.2.2 hv.1 hu.1 h
            (Finset.mem_union_right _ hv.2))
          (fun hm ↦ (Finset.mem_union.mp hm).elim
            (Finset.disjoint_left.mp (disjoint_prefix_suffix V (k + 1) J) hu.2)
            (fun hF ↦ Finset.disjoint_left.mp (disjoint_full_prefix V (k + 1) J) hF hu.2))⟩

/-- `J_s` is the minimum element of `PathIntervalSet V k J`. -/
theorem suffixPathIntervalSet_le (hJ : IsRealizable V (k + 1) J) (K : PathIntervalSet V k J) :
    suffixPathIntervalSet hJ ≤ K := by
  rw [le_pathIntervalSet_iff, le_realizableSet_iff]
  refine (singleStepLE_iff_suffixPackets_subset (by omega : 1 ≤ k + 2)
    suffixPackets_subset K.1.2.1 (suffixPackets_isRealizable hJ) K.1.2.2 K.2.1).mpr ?_
  obtain ⟨ρ, hρ⟩ := invSet_surj (by omega : 1 ≤ k + 2) suffixPackets_subset
    (suffixPackets_isRealizable K.1.2.2)
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ]; exact Finset.union_subset (suffixPackets_suffix_subset K) Finset.Subset.rfl
  · rw [hρ]; exact Finset.disjoint_union_left.mpr
      ⟨disjoint_prefixPackets_suffixPackets_of_subset K.2.1, disjoint_prefix_suffix _ _ _⟩

/-- `J_s ∪ J_F` is the maximum element of `PathIntervalSet V k J`. -/
theorem le_unionSuffixFullPathIntervalSet (hJ : IsRealizable V (k + 1) J)
    (K : PathIntervalSet V k J) : K ≤ unionSuffixFullPathIntervalSet hJ := by
  rw [le_pathIntervalSet_iff, le_realizableSet_iff]
  refine (singleStepLE_iff_suffixPackets_subset (by omega : 1 ≤ k + 2)
    K.1.2.1 (Finset.union_subset suffixPackets_subset fullPackets_subset)
    K.1.2.2 (union_suffix_full_isRealizable hJ) K.2.2).mpr ?_
  obtain ⟨ρ, hρ⟩ := invSet_surj (by omega : 1 ≤ k + 2) suffixPackets_subset
    (suffixPackets_isRealizable K.1.2.2)
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ]; exact Finset.union_subset Finset.Subset.rfl (union_suffix_full_suffix_subset hJ K)
  · rw [hρ]; exact Finset.disjoint_union_left.mpr
      ⟨disjoint_prefix_suffix _ _ _, disjoint_prefixPackets_suffixPackets_of_subset_right K.2.2⟩

/-- Unique minimal element `r_min` in `PathBruhatOrder V k J` with inversion set `J_s`. -/
noncomputable def rMinPath (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    PathBruhatOrder V k J :=
  (pathZieglerOrderIso V k J hJsub hJ).symm (suffixPathIntervalSet hJ)

/-- Unique maximal element `r_max` in `PathBruhatOrder V k J` with inversion set `J_s ∪ J_F`. -/
noncomputable def rMaxPath (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    PathBruhatOrder V k J :=
  (pathZieglerOrderIso V k J hJsub hJ).symm (unionSuffixFullPathIntervalSet hJ)

@[simp] theorem rMinPath_invSet [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) :
    pathInvSetQ (rMinPath V k J hJsub hJ) = suffixPackets V (k + 1) J :=
  pathInvSetQ_pathZieglerOrderIso_symm hJsub hJ (suffixPathIntervalSet hJ)

@[simp] theorem rMaxPath_invSet [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) :
    pathInvSetQ (rMaxPath V k J hJsub hJ) =
      suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J :=
  pathInvSetQ_pathZieglerOrderIso_symm hJsub hJ (unionSuffixFullPathIntervalSet hJ)

theorem rMinPath_le [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (r : PathBruhatOrder V k J) :
    rMinPath V k J hJsub hJ ≤ r := by
  rw [← (pathZieglerOrderIso V k J hJsub hJ).le_iff_le]
  simpa [rMinPath] using suffixPathIntervalSet_le hJ (pathZieglerOrderIso V k J hJsub hJ r)

theorem le_rMaxPath [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) (r : PathBruhatOrder V k J) :
    r ≤ rMaxPath V k J hJsub hJ := by
  rw [← (pathZieglerOrderIso V k J hJsub hJ).le_iff_le]
  simpa [rMaxPath] using
    le_unionSuffixFullPathIntervalSet hJ (pathZieglerOrderIso V k J hJsub hJ r)

/-- Unique minimal element in `SecondBruhatOrder V (k + 1) J` with inversion set `J_s`. -/
noncomputable def rMinOn (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    SecondBruhatOrder V (k + 1) J :=
  (secondBruhatZieglerOrderIso V k J hJsub hJ).symm (suffixPathIntervalSet hJ)

/-- Unique maximal element in `SecondBruhatOrder V (k + 1) J` with inversion set `J_s ∪ J_F`. -/
noncomputable def rMaxOn (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    SecondBruhatOrder V (k + 1) J :=
  (secondBruhatZieglerOrderIso V k J hJsub hJ).symm (unionSuffixFullPathIntervalSet hJ)

@[simp] theorem rMinOn_invSet [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) :
    invSetOnQ (rMinOn V k J hJsub hJ) = suffixPackets V (k + 1) J :=
  invSetOnQ_secondBruhatZieglerOrderIso_symm hJsub hJ (suffixPathIntervalSet hJ)

@[simp] theorem rMaxOn_invSet [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1))
    (hJ : IsRealizable V (k + 1) J) :
    invSetOnQ (rMaxOn V k J hJsub hJ) =
      suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J :=
  invSetOnQ_secondBruhatZieglerOrderIso_symm hJsub hJ (unionSuffixFullPathIntervalSet hJ)

theorem rMinOn_le [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (r : SecondBruhatOrder V (k + 1) J) : rMinOn V k J hJsub hJ ≤ r := by
  rw [← (secondBruhatZieglerOrderIso V k J hJsub hJ).le_iff_le]
  simpa [rMinOn] using suffixPathIntervalSet_le hJ (secondBruhatZieglerOrderIso V k J hJsub hJ r)

theorem le_rMaxOn [NeZero k] (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J)
    (r : SecondBruhatOrder V (k + 1) J) : r ≤ rMaxOn V k J hJsub hJ := by
  rw [← (secondBruhatZieglerOrderIso V k J hJsub hJ).le_iff_le]
  simpa [rMaxOn] using
    le_unionSuffixFullPathIntervalSet hJ (secondBruhatZieglerOrderIso V k J hJsub hJ r)

/-- Source-and-sink theorem for the second higher Bruhat order (`DGH:thm:PathSnk`,
`DGH:def:JBruhatOrd`): both `PathBruhatOrder V k J` and `SecondBruhatOrder V (k + 1) J` have
unique minimum elements with inversion set `J_s` and unique maximum elements with inversion set
`J_s ∪ J_F`. -/
theorem secondBruhat_source_sink (V : Finset α) (k : ℕ) [NeZero k] (J : Finset (Finset α))
    (hJsub : J ⊆ V.powersetCard (k + 1)) (hJ : IsRealizable V (k + 1) J) :
    (∃ rMin : PathBruhatOrder V k J,
      pathInvSetQ rMin = suffixPackets V (k + 1) J ∧
      (∀ r : PathBruhatOrder V k J, rMin ≤ r) ∧
      (∀ r : PathBruhatOrder V k J, r ≤ rMin → r = rMin)) ∧
    (∃ rMax : PathBruhatOrder V k J,
      pathInvSetQ rMax = suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J ∧
      (∀ r : PathBruhatOrder V k J, r ≤ rMax) ∧
      (∀ r : PathBruhatOrder V k J, rMax ≤ r → r = rMax)) ∧
    (∃ rMin : SecondBruhatOrder V (k + 1) J,
      invSetOnQ rMin = suffixPackets V (k + 1) J ∧
      (∀ r : SecondBruhatOrder V (k + 1) J, rMin ≤ r) ∧
      (∀ r : SecondBruhatOrder V (k + 1) J, r ≤ rMin → r = rMin)) ∧
    (∃ rMax : SecondBruhatOrder V (k + 1) J,
      invSetOnQ rMax = suffixPackets V (k + 1) J ∪ fullPackets V (k + 1) J ∧
      (∀ r : SecondBruhatOrder V (k + 1) J, r ≤ rMax) ∧
      (∀ r : SecondBruhatOrder V (k + 1) J, rMax ≤ r → r = rMax)) :=
  ⟨⟨rMinPath V k J hJsub hJ, rMinPath_invSet hJsub hJ, rMinPath_le hJsub hJ,
      fun _ h ↦ le_antisymm h (rMinPath_le hJsub hJ _)⟩,
   ⟨rMaxPath V k J hJsub hJ, rMaxPath_invSet hJsub hJ, le_rMaxPath hJsub hJ,
      fun _ h ↦ le_antisymm (le_rMaxPath hJsub hJ _) h⟩,
   ⟨rMinOn V k J hJsub hJ, rMinOn_invSet hJsub hJ, rMinOn_le hJsub hJ,
      fun _ h ↦ le_antisymm h (rMinOn_le hJsub hJ _)⟩,
   ⟨rMaxOn V k J hJsub hJ, rMaxOn_invSet hJsub hJ, le_rMaxOn hJsub hJ,
      fun _ h ↦ le_antisymm (le_rMaxOn hJsub hJ _) h⟩⟩

end SourceSinkSection

end SecondBruhatCore

end Papers.arxiv_2105_15181
