module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Machine-Assisted
   Proof of G\"odel's Incompleteness Theorems for the Theory of Hereditarily Finite Sets",
   arXiv:2104.14260, https://arxiv.org/abs/2104.14260, DOI:
   https://doi.org/10.1017/S1755020314000112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14260.Calculus

/-!
# First-Order Completeness and Elementary Set Equivalences for HF

Constructs a countable Henkin term model for any consistent set of formulas in Paulson's `HFThm`
calculus, proving Gödel's first-order completeness theorem (`HFThm.complete`,
`HFThm.complete_of_set`), internal set-theoretic extensionality (`HFThm.extensionality`), and the
five elementary set-theoretic equivalences used in the mutual induction for the second
incompleteness theorem.

## Main declarations

* `Papers.arxiv_2104_14260.HFThm.complete`, `Papers.arxiv_2104_14260.HFThm.complete_of_set`:
  Gödel's first-order completeness theorem via countable Henkin term-model construction.
* `Papers.arxiv_2104_14260.HFThm.extensionality`: internal extensionality
  `H ⊢ t = u ↔ t ⊆ u ∧ u ⊆ t`.
* `Papers.arxiv_2104_14260.HFThm.mem_zero_iff_fls`,
  `Papers.arxiv_2104_14260.HFThm.mem_eats_iff_or_eq`,
  `Papers.arxiv_2104_14260.HFThm.zero_subset_iff_tru`,
  `Papers.arxiv_2104_14260.HFThm.eats_subset_iff_and`,
  `Papers.arxiv_2104_14260.HFThm.eq_iff_subset_and_subset`: the five elementary set-theoretic
  equivalences.

## Source correspondence

* `logic-paper.tex`:
  - Section 3 (``, lines 365–370): `HFThm.extensionality`.
  - Section 7 (``, lines 708–716): `HFThm.mem_zero_iff_fls`,
    `HFThm.mem_eats_iff_or_eq`, `HFThm.zero_subset_iff_tru`, `HFThm.eats_subset_iff_and`,
    `HFThm.eq_iff_subset_and_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

namespace HFThm

/-! ### Part V: Gödel's First-Order Completeness Theorem for HF -/

section Completeness

private def evenVar (k : ℕ) : HFName := HFName.ofNat (2 * k)
private def oddVar (k : ℕ) : HFName := HFName.ofNat (2 * k + 1)

private def isConsistent (exAx : HFFormula) (T : Set HFFormula) : Prop :=
  ¬ HFThm exAx T .fls

private lemma isConsistent_iff_finset {exAx : HFFormula} {T : Set HFFormula} :
    isConsistent exAx T ↔ ∀ Γ : Finset HFFormula, (↑Γ : Set HFFormula) ⊆ T →
      ¬ HFThm exAx (↑Γ : Set HFFormula) .fls := by
  refine ⟨fun h Γ hΓ d ↦ h (d.mono hΓ), fun h d ↦ ?_⟩
  obtain ⟨Γ, hΓ, dΓ⟩ := exists_finset_subset d
  exact h Γ hΓ dΓ

private def allList (vs : List HFName) (A : HFFormula) : HFFormula :=
  vs.foldr HFFormula.all A

private lemma hfthm_allList {exAx : HFFormula} {H : Set HFFormula} {A : HFFormula}
    (h : HFThm exAx H A) (hiH : ∀ C ∈ H, C.IsGround) (vs : List HFName) :
    HFThm exAx H (allList vs A) := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    exact all_intro v ih fun C hC ↦ by
      rw [(HFFormula.isGround_iff C).1 (hiH C hC)]
      exact Finset.notMem_empty v

private noncomputable def univClosure (A : HFFormula) : HFFormula :=
  allList A.supp.toList A

private lemma hfthm_of_extra_provable {exAx₁ exAx₂ : HFFormula}
    (hex : HFThm exAx₂ ∅ exAx₁) {H : Set HFFormula} {B : HFFormula}
    (d : HFThm exAx₁ H B) : HFThm exAx₂ H B := by
  induction d with
  | hyp hA => exact .hyp hA
  | extra _ => exact hex.mono (Set.empty_subset _)
  | bool _ hA => exact .bool _ hA
  | eq _ hA => exact .eq _ hA
  | spec _ hA => exact .spec _ hA
  | hf _ hA => exact .hf _ hA
  | ind _ hA => exact .ind _ hA
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | exists_intro i _ hiB hiH ih => exact .exists_intro i ih hiB hiH

private lemma shiftEven_consistent {exAx : HFFormula} {S : Set HFFormula}
    (hS : isConsistent exAx S) :
    isConsistent exAx (renameFormula (fun k ↦ evenVar k.idx) '' S) := by
  intro d
  obtain ⟨Γ, hΓ, dΓ⟩ := exists_finset_subset d
  have horig : ∀ F : {x // x ∈ Γ}, ∃ A ∈ S,
      renameFormula (fun k ↦ evenVar k.idx) A = F.1 :=
    fun F ↦ hΓ (Finset.mem_coe.2 F.2)
  let orig : {x // x ∈ Γ} → HFFormula := fun F ↦ Classical.choose (horig F)
  have horig_mem : ∀ F : {x // x ∈ Γ}, orig F ∈ S :=
    fun F ↦ (Classical.choose_spec (horig F)).1
  have horig_eq : ∀ F : {x // x ∈ Γ},
      renameFormula (fun k ↦ evenVar k.idx) (orig F) = F.1 :=
    fun F ↦ (Classical.choose_spec (horig F)).2
  let M := (Γ.attach.sup fun F ↦ (orig F).supp.sup HFName.idx) +
    exAx.supp.sup HFName.idx + 1
  let ρ' : HFName → HFName := fun u ↦
    if u.idx % 2 = 0 then
      if u.idx / 2 < M then HFName.ofNat (u.idx / 2)
      else HFName.ofNat (M + 2 * (u.idx / 2 - M))
    else HFName.ofNat (M + 2 * (u.idx / 2) + 1)
  have hρ'_inj : Function.Injective ρ' := by
    intro a b hab
    have hidx := congrArg HFName.idx hab
    dsimp only [ρ'] at hidx
    split_ifs at hidx <;> simp only [HFName.idx_ofNat] at hidx <;> ext <;> omega
  have hρ'_lt : ∀ {k : HFName}, k.idx < M → ρ' (evenVar k.idx) = k := by
    intro k hk; dsimp only [ρ', evenVar]
    have hdiv : 2 * k.idx / 2 = k.idx := by omega
    have hmod : 2 * k.idx % 2 = 0 := by omega
    simp [HFName.idx_ofNat, hmod, hdiv, hk]
  have d' := HFThm.rename ρ' hρ'_inj dΓ
  rw [renameFormula_fls] at d'
  have d'' := hfthm_of_extra_provable (empty_rename ρ' (.extra ∅)) d'
  refine hS (d''.mono ?_)
  rintro _ ⟨F, hF, rfl⟩
  have hFΓ : F ∈ Γ := Finset.mem_coe.1 hF
  have heq0 : renameFormula (fun k ↦ evenVar k.idx) (orig ⟨F, hFΓ⟩) = F := by
    simpa using horig_eq ⟨F, hFΓ⟩
  have hcancel : renameFormula ρ' F = orig ⟨F, hFΓ⟩ := by
    conv_lhs => rw [← heq0, renameFormula_comp]
    refine renameFormula_eq_self_of_fixed fun k hk ↦ hρ'_lt ?_
    have hle₁ : k.idx ≤ (orig ⟨F, hFΓ⟩).supp.sup HFName.idx := Finset.le_sup hk
    have hle₂ : (orig ⟨F, hFΓ⟩).supp.sup HFName.idx ≤
        Γ.attach.sup (fun G ↦ (orig G).supp.sup HFName.idx) :=
      Finset.le_sup (f := fun G : {x // x ∈ Γ} ↦ (orig G).supp.sup HFName.idx)
        (Finset.mem_attach _ ⟨F, hFΓ⟩)
    dsimp only [M]; omega
  rw [hcancel]
  exact horig_mem ⟨F, hFΓ⟩

private def isEvenOnly (T : Set HFFormula) : Prop :=
  ∀ F ∈ T, ∀ x ∈ F.supp, x.idx % 2 = 0

private def enumEx (n : ℕ) : HFName × HFFormula :=
  (Encodable.decode₂ (HFName × HFFormula) n).getD (HFName.ofNat 0, .fls)

private lemma enumEx_surjective : Function.Surjective enumEx :=
  fun p ↦ ⟨Encodable.encode p, by simp [enumEx]⟩

private def enumFm (n : ℕ) : HFFormula :=
  (Encodable.decode₂ HFFormula n).getD .fls

private lemma enumFm_surjective : Function.Surjective enumFm :=
  fun A ↦ ⟨Encodable.encode A, by simp [enumFm]⟩

private noncomputable def henkinChain (T₀ : Set HFFormula) : ℕ → Set HFFormula × Finset ℕ
  | 0 => (T₀, ∅)
  | n + 1 =>
    let (S, used) := henkinChain T₀ n
    let (i, φ) := enumEx n
    let used₀ := used ∪ (φ.supp ∪ {i}).image (fun x ↦ x.idx / 2)
    let m := used₀.sup id + 1
    let c := oddVar m
    (insert ((HFFormula.ex i φ).imp (φ.subst i (.var c))) S, insert m used₀)

private lemma henkinChain_mono (T₀ : Set HFFormula) {m n : ℕ} (hmn : m ≤ n) :
    (henkinChain T₀ m).1 ⊆ (henkinChain T₀ n).1 := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (Set.subset_insert _ _)

private lemma henkinChain_properties {exAx : HFFormula} {T₀ : Set HFFormula}
    (hT₀ : isConsistent exAx T₀) (heven : isEvenOnly T₀) (n : ℕ) :
    isConsistent exAx (henkinChain T₀ n).1 ∧
    ∀ F ∈ (henkinChain T₀ n).1, ∀ x ∈ F.supp, x.idx % 2 = 1 →
      ∃ m ∈ (henkinChain T₀ n).2, x = oddVar m := by
  induction n with
  | zero =>
    refine ⟨hT₀, fun F hF x hx hodd ↦ ?_⟩
    have hev := heven F hF x hx; omega
  | succ n ih =>
    obtain ⟨hcons, hbound⟩ := ih
    dsimp only [henkinChain]
    set S := (henkinChain T₀ n).1
    set used := (henkinChain T₀ n).2
    set i := (enumEx n).1
    set φ := (enumEx n).2
    set used₀ := used ∪ (φ.supp ∪ {i}).image (fun x ↦ x.idx / 2)
    set m := used₀.sup id + 1
    set c := oddVar m
    have hc_not_φ : c ∉ φ.supp := fun h ↦ by
      have hm : c.idx / 2 ∈ used₀ := Finset.mem_union_right _
        (Finset.mem_image.2 ⟨c, Finset.mem_union_left _ h, rfl⟩)
      have hle : c.idx / 2 ≤ used₀.sup id := Finset.le_sup (f := id) hm
      simp only [c, oddVar, HFName.idx_ofNat, m] at hle; omega
    have hc_not_S : ∀ F ∈ S, c ∉ F.supp := fun F hF hcF ↦ by
      obtain ⟨k, hk, heq⟩ := hbound F hF c hcF (by simp [c, oddVar])
      have hk₀ : k ∈ used₀ := Finset.mem_union_left _ hk
      have hle : k ≤ used₀.sup id := Finset.le_sup (f := id) hk₀
      have hidx := congrArg HFName.idx heq
      simp only [c, oddVar, HFName.idx_ofNat, m] at hidx; omega
    refine ⟨fun d ↦ ?_, fun F hF x hx hodd ↦ ?_⟩
    · have h1 : HFThm exAx S ((HFFormula.ex i φ).imp (φ.subst i (.var c))).neg := neg_intro d
      have hex : HFThm exAx S (HFFormula.ex i φ) := by
        refine by_contra ?_
        have himp : HFThm exAx (insert (HFFormula.ex i φ).neg S)
            ((HFFormula.ex i φ).imp (φ.subst i (.var c))) :=
          deduction ((efq _ _ _).mp' (neg_elim
            (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            (.hyp (Set.mem_insert _ _))))
        exact neg_elim (h1.mono (Set.subset_insert _ _)) himp
      have hnot_subst : HFThm exAx S (φ.subst i (.var c)).neg := by
        refine neg_intro ?_
        have himp : HFThm exAx (insert (φ.subst i (.var c)) S)
            ((HFFormula.ex i φ).imp (φ.subst i (.var c))) :=
          imp_of_right (HFFormula.ex i φ) (.hyp (Set.mem_insert _ _))
        exact neg_elim (h1.mono (Set.subset_insert _ _)) himp
      have hnot_φ_c : HFThm exAx S ((φ.subst i (.var c)).neg) := hnot_subst
      have hex_fls_c : HFThm exAx S ((HFFormula.ex c (φ.subst i (.var c))).imp .fls) := by
        refine .exists_intro c ?_ (by simp) hc_not_S
        exact deduction (neg_elim (hnot_φ_c.mono (Set.subset_insert _ _))
          (.hyp (Set.mem_insert _ _)))
      have hex_eq : HFFormula.ex i φ = HFFormula.ex c (φ.subst i (.var c)) :=
        HFFormula.ex_eq_ex_of_notMem hc_not_φ
      rw [← hex_eq] at hex_fls_c
      exact hcons (hex_fls_c.mp' hex)
    · rcases Set.mem_insert_iff.1 hF with rfl | hFS
      · by_cases hxc : x = c
        · exact ⟨m, Finset.mem_insert_self _ _, hxc⟩
        · have hx_φi : x ∈ φ.supp ∪ {i} := by
            simp only [HFFormula.imp_def, HFFormula.supp_disj, HFFormula.supp_neg,
              HFFormula.supp_ex, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hx
            rcases hx with ⟨hxφ, _⟩ | hxsub
            · exact Finset.mem_union_left _ hxφ
            · have hsub := Finset.mem_of_subset (HFFormula.supp_subst_subset φ i (.var c)) hxsub
              simp only [HFTerm.supp_var, Finset.mem_union, Finset.mem_sdiff,
                Finset.mem_singleton] at hsub
              rcases hsub with ⟨hxφ, _⟩ | hxc'
              · exact Finset.mem_union_left _ hxφ
              · exact False.elim (hxc hxc')
          refine ⟨x.idx / 2, Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨x, hx_φi, rfl⟩)), ?_⟩
          ext; simp only [oddVar, HFName.idx_ofNat]; omega
      · obtain ⟨k, hk, heq⟩ := hbound F hFS x hx hodd
        exact ⟨k, Finset.mem_insert_of_mem (Finset.mem_union_left _ hk), heq⟩

private noncomputable def henkinLimit (T₀ : Set HFFormula) : Set HFFormula :=
  ⋃ n : ℕ, (henkinChain T₀ n).1

private lemma henkinLimit_consistent {exAx : HFFormula} {T₀ : Set HFFormula}
    (hT₀ : isConsistent exAx T₀) (heven : isEvenOnly T₀) :
    isConsistent exAx (henkinLimit T₀) := by
  rw [isConsistent_iff_finset]; intro Γ hΓ dΓ
  have hchain : ∀ Γ₀ : Finset HFFormula, (↑Γ₀ : Set HFFormula) ⊆ henkinLimit T₀ →
      ∃ n : ℕ, (↑Γ₀ : Set HFFormula) ⊆ (henkinChain T₀ n).1 := by
    intro Γ₀; induction Γ₀ using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a s _ ih =>
      intro hsub
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 (hsub (Finset.mem_coe.2 (Finset.mem_insert_self a s)))
      obtain ⟨n₂, hn₂⟩ :=
        ih (Set.Subset.trans (Finset.coe_subset.2 (Finset.subset_insert a s)) hsub)
      refine ⟨max n₁ n₂, ?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset (henkinChain_mono T₀ (Nat.le_max_left n₁ n₂) hn₁)
        (hn₂.trans (henkinChain_mono T₀ (Nat.le_max_right n₁ n₂)))
  obtain ⟨n, hn⟩ := hchain Γ hΓ
  exact (henkinChain_properties hT₀ heven n).1 (dΓ.mono hn)

private lemma henkinLimit_witness (T₀ : Set HFFormula) (i : HFName) (φ : HFFormula) :
    ∃ c : HFName, ((HFFormula.ex i φ).imp (φ.subst i (.var c))) ∈ henkinLimit T₀ := by
  obtain ⟨n, hn⟩ := enumEx_surjective (i, φ)
  set used := (henkinChain T₀ n).2
  set used₀ := used ∪ (φ.supp ∪ {i}).image (fun x ↦ x.idx / 2)
  refine ⟨oddVar (used₀.sup id + 1), Set.mem_iUnion.2 ⟨n + 1, ?_⟩⟩
  dsimp only [henkinChain]; rw [hn]
  exact Set.mem_insert _ _

private noncomputable def lindenbaumChain (exAx : HFFormula) (T₁ : Set HFFormula) :
    ℕ → Set HFFormula
  | 0 => T₁
  | n + 1 =>
    let S := lindenbaumChain exAx T₁ n
    let ψ := enumFm n
    let _ := Classical.propDecidable (isConsistent exAx (insert ψ S))
    if isConsistent exAx (insert ψ S) then insert ψ S else insert ψ.neg S

private lemma lindenbaumChain_mono (exAx : HFFormula) (T₁ : Set HFFormula) {m n : ℕ}
    (hmn : m ≤ n) : lindenbaumChain exAx T₁ m ⊆ lindenbaumChain exAx T₁ n := by
  classical
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    refine ih.trans ?_
    dsimp only [lindenbaumChain]
    split_ifs <;> exact Set.subset_insert _ _

private lemma lindenbaumChain_consistent {exAx : HFFormula} {T₁ : Set HFFormula}
    (hT₁ : isConsistent exAx T₁) (n : ℕ) :
    isConsistent exAx (lindenbaumChain exAx T₁ n) := by
  classical
  induction n with
  | zero => exact hT₁
  | succ n ih =>
    dsimp only [lindenbaumChain]
    split_ifs with hψ
    · exact hψ
    · intro dneg
      have hnot : HFThm exAx (insert (enumFm n) (lindenbaumChain exAx T₁ n)) .fls :=
        Classical.not_not.1 hψ
      exact ih (neg_elim (neg_intro dneg) (neg_intro hnot))

private noncomputable def lindenbaumLimit (exAx : HFFormula) (T₁ : Set HFFormula) :
    Set HFFormula :=
  ⋃ n : ℕ, lindenbaumChain exAx T₁ n

private lemma lindenbaumLimit_consistent {exAx : HFFormula} {T₁ : Set HFFormula}
    (hT₁ : isConsistent exAx T₁) : isConsistent exAx (lindenbaumLimit exAx T₁) := by
  rw [isConsistent_iff_finset]; intro Γ hΓ dΓ
  have hchain : ∀ Γ₀ : Finset HFFormula, (↑Γ₀ : Set HFFormula) ⊆ lindenbaumLimit exAx T₁ →
      ∃ n : ℕ, (↑Γ₀ : Set HFFormula) ⊆ lindenbaumChain exAx T₁ n := by
    intro Γ₀; induction Γ₀ using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a s _ ih =>
      intro hsub
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 (hsub (Finset.mem_coe.2 (Finset.mem_insert_self a s)))
      obtain ⟨n₂, hn₂⟩ :=
        ih (Set.Subset.trans (Finset.coe_subset.2 (Finset.subset_insert a s)) hsub)
      refine ⟨max n₁ n₂, ?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset (lindenbaumChain_mono exAx T₁ (Nat.le_max_left n₁ n₂) hn₁)
        (hn₂.trans (lindenbaumChain_mono exAx T₁ (Nat.le_max_right n₁ n₂)))
  obtain ⟨n, hn⟩ := hchain Γ hΓ
  exact lindenbaumChain_consistent hT₁ n (dΓ.mono hn)

private lemma lindenbaumLimit_complete (exAx : HFFormula) (T₁ : Set HFFormula) (ψ : HFFormula) :
    ψ ∈ lindenbaumLimit exAx T₁ ∨ ψ.neg ∈ lindenbaumLimit exAx T₁ := by
  classical
  obtain ⟨n, hn⟩ := enumFm_surjective ψ
  refine (Classical.em (isConsistent exAx (insert ψ (lindenbaumChain exAx T₁ n)))).imp
    (fun h ↦ Set.mem_iUnion.2 ⟨n + 1, ?_⟩) (fun h ↦ Set.mem_iUnion.2 ⟨n + 1, ?_⟩)
  · simp [lindenbaumChain, hn, h]
  · simp [lindenbaumChain, hn, h]

private lemma lindenbaumLimit_deduct_closed {exAx : HFFormula} {T₁ : Set HFFormula}
    (hT₁ : isConsistent exAx T₁) {ψ : HFFormula}
    (h : HFThm exAx (lindenbaumLimit exAx T₁) ψ) : ψ ∈ lindenbaumLimit exAx T₁ := by
  rcases lindenbaumLimit_complete exAx T₁ ψ with hmem | hnmem
  · exact hmem
  · exact False.elim (lindenbaumLimit_consistent hT₁ (neg_elim (.hyp hnmem) h))

private def termSetoid {exAx : HFFormula} {T₁ : Set HFFormula}
    (hT₁ : isConsistent exAx T₁) : Setoid HFTerm where
  r t₁ t₂ := HFFormula.eq t₁ t₂ ∈ lindenbaumLimit exAx T₁
  iseqv := {
    refl := fun t ↦ lindenbaumLimit_deduct_closed hT₁ (eq_refl exAx _ t)
    symm := fun h ↦ lindenbaumLimit_deduct_closed hT₁ (eq_symm (.hyp h))
    trans := fun h₁₂ h₂₃ ↦ lindenbaumLimit_deduct_closed hT₁ (eq_trans (.hyp h₁₂) (.hyp h₂₃))
  }

private abbrev HenkinCarrier {exAx : HFFormula} {T₁ : Set HFFormula}
    (hT₁ : isConsistent exAx T₁) : Type :=
  Quotient (termSetoid hT₁)

@[instance_reducible]
private def henkinStructure {exAx : HFFormula} {T₁ : Set HFFormula}
    (hT₁ : isConsistent exAx T₁) : HFStructure (HenkinCarrier hT₁) where
  zero := Quotient.mk (termSetoid hT₁) .zero
  eats := Quotient.lift₂ (fun t₁ t₂ ↦ Quotient.mk (termSetoid hT₁) (t₁.eats t₂))
    (fun _ _ _ _ ht hu ↦ Quotient.sound
      (lindenbaumLimit_deduct_closed hT₁ (eq_eats_congr (.hyp ht) (.hyp hu))))
  mem := Quotient.lift₂ (fun t₁ t₂ ↦ HFFormula.mem t₁ t₂ ∈ lindenbaumLimit exAx T₁)
    (fun _ _ _ _ ht hu ↦ propext
      ⟨fun h ↦ lindenbaumLimit_deduct_closed hT₁ (eq_mem_congr (.hyp ht) (.hyp hu) (.hyp h)),
       fun h ↦ lindenbaumLimit_deduct_closed hT₁
         (eq_mem_congr (eq_symm (.hyp ht)) (eq_symm (.hyp hu)) (.hyp h))⟩)

private def henkinEnv {exAx : HFFormula} {T₁ : Set HFFormula}
    (hT₁ : isConsistent exAx T₁) (i : HFName) : HenkinCarrier hT₁ :=
  Quotient.mk (termSetoid hT₁) (.var i)

private lemma evalIn_henkin_term {exAx : HFFormula} {T₁ : Set HFFormula}
    (hT₁ : isConsistent exAx T₁) (t : HFTerm) :
    let _ := henkinStructure hT₁
    t.evalIn (HenkinCarrier hT₁) (henkinEnv hT₁) = Quotient.mk (termSetoid hT₁) t := by
  let _ := henkinStructure hT₁
  induction t with
  | zero => simp only [HFTerm.evalIn_zero]; rfl
  | var _ => simp only [HFTerm.evalIn_var]; rfl
  | eats t₁ t₂ ih₁ ih₂ =>
    simp only [HFTerm.evalIn_eats, ih₁, ih₂]; rfl

private lemma depth_abst (φ : DBFormula) (i : HFName) (d : ℕ) :
    (φ.abst i d).depth = φ.depth := by
  induction φ generalizing d <;> simp [*]

private lemma depth_substFVar (φ : DBFormula) (i : HFName) (t : HFTerm) :
    (φ.substFVar i t).depth = φ.depth := by
  induction φ <;> simp [*]

private lemma depth_toDB_subst (A : HFFormula) (i : HFName) (t : HFTerm) :
    (A.subst i t).toDB.depth = A.toDB.depth := by
  rw [HFFormula.toDB_subst]
  exact depth_substFVar A.toDB i t

private lemma henkin_truth_lemma {exAx : HFFormula} {T₀ : Set HFFormula}
    (hT₀ : isConsistent exAx T₀) (heven : isEvenOnly T₀) (φ : HFFormula) :
    let hT₁ := henkinLimit_consistent hT₀ heven
    let _ := henkinStructure hT₁
    φ.evalIn (HenkinCarrier hT₁) (henkinEnv hT₁) ↔ φ ∈ lindenbaumLimit exAx (henkinLimit T₀) := by
  let hT₁ := henkinLimit_consistent hT₀ heven
  let _ := henkinStructure hT₁
  let Tω := lindenbaumLimit exAx (henkinLimit T₀)
  change φ.evalIn (HenkinCarrier hT₁) (henkinEnv hT₁) ↔ φ ∈ Tω
  induction hdepth : φ.toDB.depth using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
    subst hdepth
    induction φ using HFFormula.induction_on_fresh (avoid := ∅) with
    | hmem t₁ t₂ =>
      simp only [HFFormula.evalIn_mem, evalIn_henkin_term hT₁]; rfl
    | heq t₁ t₂ =>
      simp only [HFFormula.evalIn_eq, evalIn_henkin_term hT₁]
      exact Quotient.eq (r := termSetoid hT₁)
    | hdisj A B _ _ =>
      have ihA := ih A.toDB.depth
        (by simp [HFFormula.toDB_disj, Nat.lt_succ_of_le (le_max_left _ _)]) A rfl
      have ihB := ih B.toDB.depth
        (by simp [HFFormula.toDB_disj, Nat.lt_succ_of_le (le_max_right _ _)]) B rfl
      simp only [HFFormula.evalIn_disj, ihA, ihB]
      refine ⟨fun h ↦ h.elim (fun hA ↦ lindenbaumLimit_deduct_closed hT₁ (disj_inl (.hyp hA)))
        (fun hB ↦ lindenbaumLimit_deduct_closed hT₁ (disj_inr (.hyp hB))), fun hAB ↦ ?_⟩
      rcases lindenbaumLimit_complete exAx (henkinLimit T₀) A with hA | hnA
      · exact Or.inl hA
      · refine Or.inr (lindenbaumLimit_deduct_closed hT₁ ?_)
        exact disj_elim (.hyp hAB)
          (deduction ((efq _ _ B).mp' (neg_elim
            ((HFThm.hyp hnA).mono (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _)))))
          (imp_self _ _ B)
    | hneg A _ =>
      have ihA := ih A.toDB.depth (by simp [HFFormula.toDB_neg]) A rfl
      simp only [HFFormula.evalIn_neg, ihA]
      refine ⟨fun hnA ↦ (lindenbaumLimit_complete exAx (henkinLimit T₀) A).resolve_left hnA,
        fun hnA hA ↦ ?_⟩
      exact lindenbaumLimit_consistent hT₁ (neg_elim (.hyp hnA) (.hyp hA))
    | hex i A _ _ =>
      have ihSub : ∀ t : HFTerm,
          (A.subst i t).evalIn (HenkinCarrier hT₁) (henkinEnv hT₁) ↔ A.subst i t ∈ Tω :=
        fun t ↦ ih (A.subst i t).toDB.depth
          (by
            rw [depth_toDB_subst]
            simp [HFFormula.toDB_ex, depth_abst])
          (A.subst i t) rfl
      simp only [HFFormula.evalIn_ex]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha⟩
        obtain ⟨t, rfl⟩ := Quotient.exists_rep a
        have hsub_eval : (A.subst i t).evalIn (HenkinCarrier hT₁) (henkinEnv hT₁) := by
          rw [HFFormula.evalIn_subst, evalIn_henkin_term hT₁]; exact ha
        have hsub_mem : A.subst i t ∈ Tω := (ihSub t).1 hsub_eval
        exact lindenbaumLimit_deduct_closed hT₁
          ((HFThm.spec Tω (mem_specialAxioms_iff.2 ⟨A, i, t, rfl⟩)).mp' (.hyp hsub_mem))
      · intro hex
        obtain ⟨c, hwit⟩ := henkinLimit_witness T₀ i A
        have hwit_Tω : ((HFFormula.ex i A).imp (A.subst i (.var c))) ∈ Tω :=
          Set.mem_iUnion.2 ⟨0, hwit⟩
        have hsub_mem : A.subst i (.var c) ∈ Tω :=
          lindenbaumLimit_deduct_closed hT₁ ((HFThm.hyp hwit_Tω).mp' (.hyp hex))
        exact ⟨Quotient.mk (termSetoid hT₁) (.var c), by
          have hev := (ihSub (.var c)).2 hsub_mem
          rwa [HFFormula.evalIn_subst, evalIn_henkin_term hT₁] at hev⟩

private lemma henkin_isHFModel {exAx : HFFormula} {T₀ : Set HFFormula}
    (hT₀ : isConsistent exAx T₀) (heven : isEvenOnly T₀) :
    let hT₁ := henkinLimit_consistent hT₀ heven
    let _ := henkinStructure hT₁
    IsHFModel (HenkinCarrier hT₁) := by
  classical
  let hT₁ := henkinLimit_consistent hT₀ heven
  let _ := henkinStructure hT₁
  let Tω := lindenbaumLimit exAx (henkinLimit T₀)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : hf1Axiom ∈ Tω :=
      lindenbaumLimit_deduct_closed hT₁ (.hf Tω (mem_hfAxioms_iff.2 (Or.inl rfl)))
    have hev1 := (henkin_truth_lemma hT₀ heven hf1Axiom).2 h1
    rw [hf1Axiom_def] at hev1
    simp only [HFFormula.evalIn_all, HFFormula.evalIn_iff, HFFormula.evalIn_eq,
      HFTerm.evalIn_var, HFTerm.evalIn_zero, HFFormula.evalIn_neg, HFFormula.evalIn_mem,
      Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte] at hev1
    exact hev1
  · have h2 : hf2Axiom ∈ Tω :=
      lindenbaumLimit_deduct_closed hT₁ (.hf Tω (mem_hfAxioms_iff.2 (Or.inr rfl)))
    have hev2 := (henkin_truth_lemma hT₀ heven hf2Axiom).2 h2
    rw [hf2Axiom_def] at hev2
    simp only [HFFormula.evalIn_all, HFFormula.evalIn_iff, HFFormula.evalIn_eq,
      HFTerm.evalIn_var, HFTerm.evalIn_eats, HFFormula.evalIn_disj, HFFormula.evalIn_mem,
      Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte] at hev2
    exact hev2
  · intro A i e h0 hstep x
    have hrep_ex : ∀ v : HFName, ∃ t : HFTerm, Quotient.mk (termSetoid hT₁) t = e v :=
      fun v ↦ Quotient.exists_rep (e v)
    let rep : HFName → HFTerm := fun v ↦ Classical.choose (hrep_ex v)
    have hrep : ∀ v : HFName, Quotient.mk (termSetoid hT₁) (rep v) = e v :=
      fun v ↦ Classical.choose_spec (hrep_ex v)
    let avoid : Finset HFName :=
      A.supp ∪ {i} ∪ (A.supp \ {i}).biUnion (fun v ↦ (rep v).supp)
    let N : ℕ := avoid.sup HFName.idx + 1
    let w : HFName → HFName := fun v ↦ HFName.ofNat (N + v.idx)
    have hw_not_avoid : ∀ v : HFName, w v ∉ avoid := fun v hav ↦ by
      have hle : (w v).idx ≤ avoid.sup HFName.idx := Finset.le_sup hav
      simp only [w, HFName.idx_ofNat, N] at hle; omega
    let e₁ : HFName → HenkinCarrier hT₁ :=
      fun k ↦ if N ≤ k.idx then e (HFName.ofNat (k.idx - N)) else e k
    have he₁_w : ∀ v : HFName, e₁ (w v) = e v := fun v ↦ by
      dsimp only [e₁, w]
      simp only [HFName.idx_ofNat, le_add_iff_nonneg_right, zero_le, ↓reduceIte,
        Nat.add_sub_cancel_left, HFName.ofNat_idx]
    have he₁_avoid : ∀ k ∈ avoid, e₁ k = e k := fun k hk ↦ by
      have hlt : k.idx < N := Nat.lt_succ_of_le (Finset.le_sup hk)
      simp [e₁, show ¬ N ≤ k.idx by omega]
    have hstep1 : ∀ l : List HFName, (∀ v ∈ l, v ∈ A.supp \ {i}) →
        ∃ A₁ : HFFormula,
          A₁.supp ⊆ (A.supp \ l.toFinset) ∪ l.toFinset.image w ∧
          ∀ a : HenkinCarrier hT₁,
            A₁.evalIn (HenkinCarrier hT₁) (Function.update e₁ i a) ↔
            A.evalIn (HenkinCarrier hT₁) (Function.update e i a) := by
      intro l; induction l with
      | nil =>
        intro _
        refine ⟨A, by simp, fun a ↦ HFFormula.evalIn_congr (HenkinCarrier hT₁) fun k hk ↦ ?_⟩
        by_cases hki : k = i
        · subst hki; simp
        · simp [Function.update_of_ne hki,
            he₁_avoid k (Finset.mem_union_left _ (Finset.mem_union_left _ hk))]
      | cons v l ih =>
        intro hl
        obtain ⟨A', hsupp', hev'⟩ := ih fun u hu ↦ hl u (List.mem_cons_of_mem v hu)
        have hv_mem := hl v List.mem_cons_self
        have hvi : v ≠ i := Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hv_mem).2
        have hv_avoid : v ∈ avoid :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.1 hv_mem).1)
        have hwv_ne_i : w v ≠ i :=
          fun h ↦ hw_not_avoid v (h ▸ Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton_self i)))
        refine ⟨A'.subst v (.var (w v)), ?_, fun a ↦ ?_⟩
        · refine (HFFormula.supp_subst_subset A' v (.var (w v))).trans fun k hk ↦ ?_
          simp only [HFTerm.supp_var, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
            List.toFinset_cons, Finset.mem_insert, Finset.mem_image] at hk ⊢
          rcases hk with ⟨hkA', hkv⟩ | hkw
          · have hk' := hsupp' hkA'
            simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
              Finset.mem_image] at hk'
            rcases hk' with ⟨hkA, hkl⟩ | ⟨u, hul, rfl⟩
            · exact Or.inl ⟨hkA, fun hord ↦
                hord.elim (fun h ↦ hkv h) (fun h ↦ hkl (List.mem_toFinset.1 h))⟩
            · exact Or.inr ⟨u, Or.inr ((List.mem_toFinset).2 hul), rfl⟩
          · exact Or.inr ⟨v, Or.inl rfl, hkw.symm⟩
        · have hval : (Function.update e₁ i a) (w v) = (Function.update e₁ i a) v := by
            rw [Function.update_of_ne hwv_ne_i, Function.update_of_ne hvi, he₁_w v,
              he₁_avoid v hv_avoid]
          rw [HFFormula.evalIn_subst, HFTerm.evalIn_var, hval, Function.update_eq_self, hev' a]
    obtain ⟨A₁, hA₁_supp, hA₁_ev⟩ :=
      hstep1 (A.supp \ {i}).toList (fun _ h ↦ Finset.mem_toList.1 h)
    have hA₁_supp' : A₁.supp ⊆ {i} ∪ (A.supp \ {i}).image w := by
      refine hA₁_supp.trans fun k hk ↦ ?_
      simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList,
        Finset.mem_singleton, Finset.mem_image] at hk ⊢
      rcases hk with ⟨hkA, hknot⟩ | ⟨u, hu, rfl⟩
      · by_cases hki : k = i
        · exact Or.inl hki
        · exact False.elim (hknot ⟨hkA, hki⟩)
      · exact Or.inr ⟨u, hu, rfl⟩
    let rep' : HFName → HFTerm := fun v ↦ (rep v).subst i (.var (w i))
    let e₂ : HFName → HenkinCarrier hT₁ :=
      fun k ↦ if k = w i then henkinEnv hT₁ i else if N ≤ k.idx then e₁ k else henkinEnv hT₁ k
    have hw_inj : Function.Injective w := fun a b h ↦ by
      have hi := congrArg HFName.idx h; simp only [w, HFName.idx_ofNat] at hi; ext; omega
    have he₂_w_of_ne : ∀ {v : HFName}, v ≠ i → e₂ (w v) = e v := fun {v} hvi ↦ by
      have hne : w v ≠ w i := fun h ↦ hvi (hw_inj h)
      have hle : N ≤ (w v).idx := by simp [w, N]
      simp [e₂, hne, hle, he₁_w]
    have hstep2 : ∀ l : List HFName, (∀ v ∈ l, v ∈ A.supp \ {i}) →
        ∃ B : HFFormula,
          B.supp ⊆ {i} ∪ ((A.supp \ {i}) \ l.toFinset).image w ∪ ({w i} ∪ (avoid \ {i})) ∧
          ∀ a : HenkinCarrier hT₁,
            B.evalIn (HenkinCarrier hT₁) (Function.update e₂ i a) ↔
            A₁.evalIn (HenkinCarrier hT₁) (Function.update e₁ i a) := by
      intro l; induction l with
      | nil =>
        intro _
        refine ⟨A₁, hA₁_supp'.trans ?_,
          fun a ↦ HFFormula.evalIn_congr (HenkinCarrier hT₁) fun k hk ↦ ?_⟩
        · intro k hk
          simp only [List.toFinset_nil, Finset.sdiff_empty, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_image] at hk ⊢
          rcases hk with hki | hw
          · exact Or.inl (Or.inl hki)
          · exact Or.inl (Or.inr hw)
        · by_cases hki : k = i
          · subst hki; simp
          · rcases Finset.mem_union.1 (hA₁_supp' hk) with hki' | hw
            · exact False.elim (hki (Finset.mem_singleton.1 hki'))
            · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
              have hvi : v ≠ i := Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hv).2
              rw [Function.update_of_ne hki, Function.update_of_ne hki, he₂_w_of_ne hvi, he₁_w]
      | cons v l ih =>
        intro hl
        obtain ⟨B', hsupp', hev'⟩ := ih fun u hu ↦ hl u (List.mem_cons_of_mem v hu)
        have hv_mem := hl v List.mem_cons_self
        have hvi : v ≠ i := Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hv_mem).2
        have hwv_not_avoid := hw_not_avoid v
        have hwv_ne_i : w v ≠ i :=
          fun h ↦ hwv_not_avoid (h ▸ Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton_self i)))
        refine ⟨B'.subst (w v) (rep' v), ?_, fun a ↦ ?_⟩
        · refine (HFFormula.supp_subst_subset B' (w v) (rep' v)).trans fun k hk ↦ ?_
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
            List.toFinset_cons, Finset.mem_insert, Finset.mem_image] at hk ⊢
          rcases hk with ⟨hkB', hkwv⟩ | hkrep'
          · have hk' := hsupp' hkB'
            simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
              Finset.mem_singleton, Finset.mem_image] at hk'
            rcases hk' with (hki | ⟨u, ⟨⟨huA, hui⟩, hul⟩, rfl⟩) | (hkwi | ⟨hkav, hki⟩)
            · exact Or.inl (Or.inl hki)
            · by_cases huv : u = v
              · subst huv; exact False.elim (hkwv rfl)
              · exact Or.inl (Or.inr ⟨u,
                  ⟨⟨huA, hui⟩, fun hord ↦ hord.elim huv fun h ↦ hul (List.mem_toFinset.1 h)⟩, rfl⟩)
            · exact Or.inr (Or.inl hkwi)
            · exact Or.inr (Or.inr ⟨hkav, hki⟩)
          · have hksub := Finset.mem_of_subset
              (HFTerm.supp_subst_subset (rep v) i (.var (w i))) hkrep'
            simp only [HFTerm.supp_var, Finset.mem_union, Finset.mem_sdiff,
              Finset.mem_singleton] at hksub
            rcases hksub with ⟨hkrep, hki⟩ | hkwi
            · have hkav : k ∈ avoid :=
                Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv_mem, hkrep⟩)
              exact Or.inr (Or.inr ⟨hkav, hki⟩)
            · exact Or.inr (Or.inl hkwi)
        · rw [HFFormula.evalIn_subst]
          have hrep'_val :
              (rep' v).evalIn (HenkinCarrier hT₁) (Function.update e₂ i a) =
                (Function.update e₂ i a) (w v) := by
            rw [Function.update_of_ne hwv_ne_i, he₂_w_of_ne hvi, ← hrep v,
              ← evalIn_henkin_term hT₁]
            dsimp only [rep']
            have hwi_ne_i : w i ≠ i := fun h ↦ by
              have him : w i ∈ avoid := by
                rw [h]
                exact Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_singleton_self i))
              exact hw_not_avoid i him
            rw [HFTerm.evalIn_subst, HFTerm.evalIn_var, Function.update_of_ne hwi_ne_i]
            refine HFTerm.evalIn_congr (HenkinCarrier hT₁) fun u hu ↦ ?_
            by_cases hui : u = i
            · subst hui
              simp only [Function.update_self, e₂, ↓reduceIte]
            · have huav : u ∈ avoid :=
                Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv_mem, hu⟩)
              have hlt : u.idx < N := Nat.lt_succ_of_le (Finset.le_sup huav)
              have hu_ne_wi : u ≠ w i := fun h ↦ by
                have hidx := congrArg HFName.idx h; simp only [w, HFName.idx_ofNat] at hidx; omega
              simp [Function.update_of_ne hui, e₂, hu_ne_wi, show ¬ N ≤ u.idx by omega]
          rw [hrep'_val, Function.update_eq_self, hev' a]
    obtain ⟨B, hB_supp, hB_ev⟩ :=
      hstep2 (A.supp \ {i}).toList (fun _ h ↦ Finset.mem_toList.1 h)
    let vx := HFName.fresh (B.supp ∪ {i, w i})
    let vy := HFName.fresh (B.supp ∪ {i, w i, vx})
    have hvx_raw := HFName.fresh_notMem (B.supp ∪ {i, w i})
    have hvx : vx ∉ B.supp ∧ vx ≠ i ∧ vx ≠ w i :=
      ⟨fun h ↦ hvx_raw (Finset.mem_union_left _ h),
       fun h ↦ hvx_raw (Finset.mem_union_right _ (Finset.mem_insert.2 (Or.inl h))),
       fun h ↦ hvx_raw (Finset.mem_union_right _
         (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))))⟩
    have hvy_raw := HFName.fresh_notMem (B.supp ∪ {i, w i, vx})
    have hvy : vy ∉ B.supp ∧ vy ≠ i ∧ vy ≠ w i ∧ vy ≠ vx :=
      ⟨fun h ↦ hvy_raw (Finset.mem_union_left _ h),
       fun h ↦ hvy_raw (Finset.mem_union_right _ (Finset.mem_insert.2 (Or.inl h))),
       fun h ↦ hvy_raw (Finset.mem_union_right _
         (Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inl h))))),
       fun h ↦ hvy_raw (Finset.mem_union_right _
         (Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))))))⟩
    let env₂ := Function.update (henkinEnv hT₁) (w i) (henkinEnv hT₁ i)
    have hwi_ne_i : w i ≠ i := fun h ↦ by
      have him : w i ∈ avoid := by
        rw [h]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self i))
      exact hw_not_avoid i him
    have hB_henkin : ∀ a : HenkinCarrier hT₁,
        B.evalIn (HenkinCarrier hT₁) (Function.update env₂ i a) ↔
        A.evalIn (HenkinCarrier hT₁) (Function.update e i a) := by
      intro a
      refine (HFFormula.evalIn_congr (HenkinCarrier hT₁) fun k hk ↦ ?_).trans
        ((hB_ev a).trans (hA₁_ev a))
      by_cases hki : k = i
      · subst hki; simp
      · have hkb := hB_supp hk
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, List.mem_toFinset,
          Finset.mem_toList, Finset.mem_singleton] at hkb
        rcases hkb with (hki' | ⟨v, hv, _⟩) | (hkwi | ⟨hkav, _⟩)
        · exact False.elim (hki hki')
        · exact False.elim (hv.2 hv.1)
        · subst hkwi
          rw [Function.update_of_ne hki, Function.update_of_ne hki]
          simp [env₂, e₂]
        · have hlt : k.idx < N := Nat.lt_succ_of_le (Finset.le_sup hkav)
          have hk_ne_wi : k ≠ w i := fun h ↦ by
            have hidx := congrArg HFName.idx h; simp only [w, HFName.idx_ofNat] at hidx; omega
          simp [Function.update_of_ne hki, env₂, e₂, hk_ne_wi, show ¬ N ≤ k.idx by omega]
    let indF : HFFormula :=
      ((B.subst i .zero).conj (.all vx (.all vy ((B.subst i (.var vx)).imp
        ((B.subst i (.var vy)).imp (B.subst i (.eats (.var vx) (.var vy)))))))).imp (.all i B)
    have hindF_all_mem : HFFormula.all (w i) indF ∈ Tω :=
      lindenbaumLimit_deduct_closed hT₁
        ((all_intro (w i) (.ind ∅ (mem_inductionAxioms_iff.2
          ⟨B, i, vx, vy, hvx.1, hvx.2.1, hvy.1, hvy.2.1, hvy.2.2.2, rfl⟩))
          (fun _ hC ↦ False.elim (Set.notMem_empty _ hC))).mono (Set.empty_subset _))
    have hindF_all_ev := (henkin_truth_lemma hT₀ heven (HFFormula.all (w i) indF)).2 hindF_all_mem
    have hindF_ev := (HFFormula.evalIn_all (HenkinCarrier hT₁) (henkinEnv hT₁) (w i) indF).1
      hindF_all_ev (henkinEnv hT₁ i)
    simp only [indF, HFFormula.evalIn_imp, HFFormula.evalIn_conj, HFFormula.evalIn_subst,
      HFTerm.evalIn_zero, HFFormula.evalIn_all, HFTerm.evalIn_var, HFTerm.evalIn_eats] at hindF_ev
    refine (hB_henkin x).1 (hindF_ev ⟨(hB_henkin _).2 h0, fun a b ha hb ↦ ?_⟩ x)
    have hcongr (z : HenkinCarrier hT₁) :
        B.evalIn (HenkinCarrier hT₁)
          (Function.update (Function.update (Function.update env₂ vx a) vy b) i z) ↔
        B.evalIn (HenkinCarrier hT₁) (Function.update env₂ i z) :=
      HFFormula.evalIn_congr (HenkinCarrier hT₁) fun k hk ↦ by
        by_cases hki : k = i
        · subst hki; simp
        · simp [Function.update_of_ne hki,
            Function.update_of_ne (show k ≠ vx from fun h ↦ hvx.1 (h ▸ hk)),
            Function.update_of_ne (show k ≠ vy from fun h ↦ hvy.1 (h ▸ hk))]
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hvy.2.2.2)] at ha hb ⊢
    exact (hcongr _).2 ((hB_henkin _).2
      (hstep a b ((hB_henkin a).1 ((hcongr a).1 ha)) ((hB_henkin b).1 ((hcongr b).1 hb))))

/-- First-order completeness for any theory `H : Set HFFormula`. -/
theorem complete_of_set {extraAxiom : HFFormula} {H : Set HFFormula} {A : HFFormula}
    (hvalid : ∀ (M : Type) [HFStructure M] [IsHFModel M],
      (∀ e : HFName → M, extraAxiom.evalIn M e) →
      ∀ e : HFName → M, (∀ C ∈ H, C.evalIn M e) → A.evalIn M e) :
    HFThm extraAxiom H A := by
  by_contra hnA
  have hcons : isConsistent extraAxiom (insert A.neg H) := fun d ↦ hnA (by_contra d)
  let T₀ : Set HFFormula := renameFormula (fun k ↦ evenVar k.idx) '' insert A.neg H
  have hT₀ : isConsistent extraAxiom T₀ := shiftEven_consistent hcons
  have heven : isEvenOnly T₀ := by
    rintro _ ⟨F, _, rfl⟩ x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 (renameFormula_supp_subset _ F hx)
    simp [evenVar]
  let hT₁ := henkinLimit_consistent hT₀ heven
  let _ := henkinStructure hT₁
  have _ : IsHFModel (HenkinCarrier hT₁) := henkin_isHFModel hT₀ heven
  have hextra : ∀ e : HFName → HenkinCarrier hT₁, extraAxiom.evalIn (HenkinCarrier hT₁) e := by
    intro e
    have hcl_empty : HFThm extraAxiom (∅ : Set HFFormula) (univClosure extraAxiom) :=
      hfthm_allList (.extra ∅) (fun _ h ↦ False.elim (Set.notMem_empty _ h))
        extraAxiom.supp.toList
    have hcl : univClosure extraAxiom ∈ lindenbaumLimit extraAxiom (henkinLimit T₀) :=
      lindenbaumLimit_deduct_closed hT₁ (hcl_empty.mono (Set.empty_subset _))
    have hev := (henkin_truth_lemma hT₀ heven (univClosure extraAxiom)).2 hcl
    dsimp only [univClosure] at hev
    have hgen : ∀ (vs : List HFName) (B : HFFormula) (e₀ : HFName → HenkinCarrier hT₁),
        (allList vs B).evalIn (HenkinCarrier hT₁) e₀ →
        ∀ e' : HFName → HenkinCarrier hT₁,
          (∀ k ∈ B.supp, k ∉ vs → e' k = e₀ k) → B.evalIn (HenkinCarrier hT₁) e' := by
      intro vs; induction vs with
      | nil =>
        intro B e₀ hB e' he'
        exact (HFFormula.evalIn_congr (HenkinCarrier hT₁) fun k hk ↦ he' k hk (by simp)).2 hB
      | cons v vs ih =>
        intro B e₀ hB e' he'
        simp only [allList, List.foldr_cons, HFFormula.evalIn_all] at hB
        refine ih B (Function.update e₀ v (e' v)) (hB (e' v)) e' fun k hkB hkvs ↦ ?_
        by_cases hkv' : k = v
        · subst hkv'; simp
        · simp [Function.update_of_ne hkv', he' k hkB (by simp [hkvs, hkv'])]
    exact hgen extraAxiom.supp.toList extraAxiom (henkinEnv hT₁) hev e fun k hk hnot ↦
      False.elim (hnot (Finset.mem_toList.2 hk))
  let e₀ : HFName → HenkinCarrier hT₁ := henkinEnv hT₁ ∘ fun k ↦ evenVar k.idx
  have hH : ∀ C ∈ H, C.evalIn (HenkinCarrier hT₁) e₀ := by
    intro C hC
    have hmem : renameFormula (fun k ↦ evenVar k.idx) C ∈
        lindenbaumLimit extraAxiom (henkinLimit T₀) :=
      Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨0, ⟨C, Set.mem_insert_of_mem _ hC, rfl⟩⟩⟩
    exact (renameFormula_evalIn _ (henkinEnv hT₁) C).1
      ((henkin_truth_lemma hT₀ heven _).2 hmem)
  have hA_ev := hvalid (HenkinCarrier hT₁) hextra e₀ hH
  have hnA_mem : (renameFormula (fun k ↦ evenVar k.idx) A).neg ∈
      lindenbaumLimit extraAxiom (henkinLimit T₀) := by
    rw [← renameFormula_neg]
    exact Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨0, ⟨A.neg, Set.mem_insert _ _, rfl⟩⟩⟩
  have hnA_ev := (henkin_truth_lemma hT₀ heven _).2 hnA_mem
  rw [HFFormula.evalIn_neg, renameFormula_evalIn] at hnA_ev
  exact hnA_ev hA_ev

/-- Gödel's first-order completeness theorem for `HFThm`: if `A` holds in every `IsHFModel M`
validating `extraAxiom`, then `∅ ⊢ A`. -/
theorem complete {extraAxiom A : HFFormula}
    (hvalid : ∀ (M : Type) [HFStructure M] [IsHFModel M],
      (∀ e : HFName → M, extraAxiom.evalIn M e) → ∀ e : HFName → M, A.evalIn M e) :
    HFThm extraAxiom ∅ A :=
  complete_of_set fun M _ _ hextra e _ ↦ hvalid M hextra e

end Completeness

/-! ### Part VI: Extensionality and Elementary Set Equivalences in `HFThm` -/

section ElementarySetTheory

variable {extraAxiom : HFFormula}

/-- Internal set-theoretic extensionality in `HFThm` (`Extensionality` in `logic-paper.tex`
line 368): `H ⊢ t = u ↔ t ⊆ u ∧ u ⊆ t`. -/
theorem extensionality (H : Set HFFormula) (t u : HFTerm) :
    HFThm extraAxiom H
      ((HFFormula.eq t u).iff ((HFFormula.subset t u).conj (HFFormula.subset u t))) := by
  refine (complete fun M _ _ _ e ↦ ?_).mono (Set.empty_subset H)
  simp only [HFFormula.evalIn_iff, HFFormula.evalIn_eq, HFFormula.evalIn_conj,
    HFFormula.evalIn_subset, ← subsetIn_def]
  exact eq_iff_subsetIn_and_subsetIn (M := M)

/-- Elementary set equivalence `H ⊢ z ∈ 0 ↔ ⊥` (`logic-paper.tex` line 711). -/
theorem mem_zero_iff_fls (H : Set HFFormula) (z : HFTerm) :
    HFThm extraAxiom H ((HFFormula.mem z .zero).iff .fls) := by
  refine (complete fun M _ _ _ e ↦ ?_).mono (Set.empty_subset H)
  simp

/-- Elementary set equivalence `H ⊢ z ∈ x ◁ y ↔ z ∈ x ∨ z = y` (`logic-paper.tex` line 712). -/
theorem mem_eats_iff_or_eq (H : Set HFFormula) (z x y : HFTerm) :
    HFThm extraAxiom H
      ((HFFormula.mem z (x.eats y)).iff ((HFFormula.mem z x).disj (HFFormula.eq z y))) := by
  refine (complete fun M _ _ _ e ↦ ?_).mono (Set.empty_subset H)
  simp

/-- Elementary set equivalence `H ⊢ 0 ⊆ z ↔ ⊤` (`logic-paper.tex` line 713). -/
theorem zero_subset_iff_tru (H : Set HFFormula) (z : HFTerm) :
    HFThm extraAxiom H ((HFFormula.subset HFTerm.zero z).iff .tru) := by
  refine (complete fun M _ _ _ e ↦ ?_).mono (Set.empty_subset H)
  simp

/-- Elementary set equivalence `H ⊢ x ◁ y ⊆ z ↔ x ⊆ z ∧ y ∈ z` (`logic-paper.tex` line 714). -/
theorem eats_subset_iff_and (H : Set HFFormula) (x y z : HFTerm) :
    HFThm extraAxiom H
      ((HFFormula.subset (x.eats y) z).iff
        ((HFFormula.subset x z).conj (HFFormula.mem y z))) := by
  refine (complete fun M _ _ _ e ↦ ?_).mono (Set.empty_subset H)
  simp only [HFFormula.evalIn_iff, HFFormula.evalIn_subset, HFFormula.evalIn_conj,
    HFFormula.evalIn_mem, HFTerm.evalIn_eats, ← subsetIn_def]
  exact eats_subsetIn_iff (M := M)

/-- Elementary set equivalence `H ⊢ x = y ↔ x ⊆ y ∧ y ⊆ x` (`logic-paper.tex` line 715). -/
theorem eq_iff_subset_and_subset (H : Set HFFormula) (x y : HFTerm) :
    HFThm extraAxiom H
      ((HFFormula.eq x y).iff ((HFFormula.subset x y).conj (HFFormula.subset y x))) :=
  extensionality H x y

end ElementarySetTheory

end HFThm

end Papers.arxiv_2104_14260
