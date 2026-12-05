module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08262.TensorMethods

/-!
# Induced Matchings and Asymptotic Matching Bound (Lemma 33)

This module formalizes Section 3.2 (L1840-1871) of Christandl, Fawzi, Ta, and Zuiddam
(`arXiv:2111.08262v1`): tuple matchings, induced matchings, the induced matching number
`Q_{\mathrm{IM}}(\Phi)`, tensor-support products and powers, the asymptotic induced matching
number `\tilde{Q}_{\mathrm{IM}}(\Phi)` and its Fekete limit, the combinatorial-restriction
characterization (`Q_{\mathrm{IM}}(\Phi_H) \le Q(A_H)`), and Lemma 33
(`\Theta(H) \le \tilde{Q}_{\mathrm{IM}}(\Phi_H) \le \tilde{Q}(A_H)`). Table 1 small-power
values appear in `TableCapSet`, `TableCornerOneTwo`, and `TableCornerThree`.

## Main declarations

* `Papers.arxiv_2111_08262.IsTupleMatching`, `Papers.arxiv_2111_08262.IsInducedMatching`,
  `Papers.arxiv_2111_08262.inducedMatchingNum`: matchings, induced matchings, and
  `Q_{\mathrm{IM}}`.
* `Papers.arxiv_2111_08262.supportProd`, `Papers.arxiv_2111_08262.supportPow`,
  `Papers.arxiv_2111_08262.asympInducedMatchingNum`,
  `Papers.arxiv_2111_08262.tendsto_inducedMatchingNum_supportPow_rpow`: support powers,
  supermultiplicativity, and Fekete's limit.
* `Papers.arxiv_2111_08262.exists_isInducedMatching_card_eq_iff_monomial_matrices`,
  `Papers.arxiv_2111_08262.inducedMatchingNum_le_arraySubrank`,
  `Papers.arxiv_2111_08262.shannonCapacity_le_asympInducedMatchingNum_and_le_asympSubrank`:
  combinatorial-restriction characterization and Lemma 33 (`\label{matching_bound}`).

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 3.2 (L1840-1871).
-/

public section

namespace Papers.arxiv_2111_08262

open Filter Topology

/-! ### Matchings, induced matchings, and `Q_{\mathrm{IM}}(\Phi)` -/

/-- A subset `D ⊆ Φ` of `k`-tuples is a matching if any two distinct elements of `D` differ in
every coordinate (L1845). -/
def IsTupleMatching {k : ℕ} {V : Type*} (Φ D : Set (Fin k → V)) : Prop :=
  D ⊆ Φ ∧ ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∀ i : Fin k, a i ≠ b i

lemma isTupleMatching_def {k : ℕ} {V : Type*} (Φ D : Set (Fin k → V)) :
    IsTupleMatching Φ D =
      (D ⊆ Φ ∧ ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∀ i : Fin k, a i ≠ b i) := by rfl

@[simp]
lemma isTupleMatching_iff {k : ℕ} {V : Type*} {Φ D : Set (Fin k → V)} :
    IsTupleMatching Φ D ↔ D ⊆ Φ ∧ ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∀ i : Fin k, a i ≠ b i := by rfl

/-- A matching `D ⊆ Φ` is an induced matching if `Φ ∩ (D_0 × ... × D_{k-1}) = D`, where
`D_i` is the `i`-th coordinate projection of `D` (L1846-1847). -/
def IsInducedMatching {k : ℕ} {V : Type*} (Φ D : Set (Fin k → V)) : Prop :=
  IsTupleMatching Φ D ∧ Φ ∩ Set.pi Set.univ (fun i ↦ (fun a : Fin k → V ↦ a i) '' D) = D

lemma isInducedMatching_def {k : ℕ} {V : Type*} (Φ D : Set (Fin k → V)) :
    IsInducedMatching Φ D =
      (IsTupleMatching Φ D ∧
        Φ ∩ Set.pi Set.univ (fun i ↦ (fun a : Fin k → V ↦ a i) '' D) = D) := by rfl

@[simp]
lemma isInducedMatching_iff {k : ℕ} {V : Type*} {Φ D : Set (Fin k → V)} :
    IsInducedMatching Φ D ↔
      IsTupleMatching Φ D ∧
        Φ ∩ Set.pi Set.univ (fun i ↦ (fun a : Fin k → V ↦ a i) '' D) = D := by rfl

lemma isInducedMatching_empty {k : ℕ} (hk : 1 ≤ k) {V : Type*} (Φ : Set (Fin k → V)) :
    IsInducedMatching Φ ∅ := by
  refine ⟨⟨Set.empty_subset _, fun _ ha ↦ False.elim ha⟩, ?_⟩
  ext e; simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.image_empty,
    Set.mem_empty_iff_false, forall_const]
  exact ⟨fun h ↦ h.2 ⟨0, hk⟩, False.elim⟩

lemma isInducedMatching_singleton {k : ℕ} {V : Type*} {Φ : Set (Fin k → V)} {a : Fin k → V}
    (ha : a ∈ Φ) : IsInducedMatching Φ {a} := by
  refine ⟨⟨Set.singleton_subset_iff.mpr ha, fun _ h1 _ h2 hne _ ↦
    False.elim (hne (h1.trans h2.symm))⟩, ?_⟩
  ext e; simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.image_singleton,
    Set.mem_singleton_iff, forall_const]
  exact ⟨fun ⟨_, he⟩ ↦ funext he, by rintro rfl; exact ⟨ha, fun _ ↦ rfl⟩⟩

lemma IsInducedMatching.subset {k : ℕ} (hk : 1 ≤ k) {V : Type*} {Φ D D' : Set (Fin k → V)}
    (hD : IsInducedMatching Φ D) (hsub : D' ⊆ D) : IsInducedMatching Φ D' := by
  rcases hD with ⟨⟨hDΦ, hmatch⟩, hind⟩
  refine ⟨⟨hsub.trans hDΦ, fun a ha b hb ↦ hmatch a (hsub ha) b (hsub hb)⟩,
    Set.Subset.antisymm ?_ fun e heD' ↦ ⟨hDΦ (hsub heD'), fun i _ ↦ ⟨e, heD', rfl⟩⟩⟩
  rintro e ⟨heΦ, he_pi⟩
  have heD : e ∈ D := hind ▸ ⟨heΦ, fun i _ ↦ by
    obtain ⟨a, ha, hai⟩ := he_pi i trivial; exact ⟨a, hsub ha, hai⟩⟩
  obtain ⟨a, haD', ha_eq⟩ := he_pi ⟨0, hk⟩ trivial
  exact by_cases (fun h : a = e ↦ h ▸ haD') fun h ↦
    False.elim (hmatch a (hsub haD') e heD h ⟨0, hk⟩ ha_eq)

/-- Indexed-lists characterization of finite induced matchings (`1 ≤ k`, cf. L548-551, L1846). -/
theorem exists_finset_card_eq_and_isInducedMatching_iff_lists {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} {Φ : Set (Fin k → V)} {s : ℕ} :
    (∃ D : Finset (Fin k → V), D.card = s ∧ IsInducedMatching Φ (D : Set (Fin k → V))) ↔
      ∃ I : Fin k → Fin s → V, (∀ i : Fin k, Function.Injective (I i)) ∧
        ∀ f : Fin k → Fin s, (fun i ↦ I i (f i)) ∈ Φ ↔ ∃ t : Fin s, ∀ i : Fin k, f i = t := by
  classical
  constructor
  · rintro ⟨D, hcard, ⟨hDΦ, hmatch⟩, hind⟩
    let eD : Fin s ≃ D := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let I : Fin k → Fin s → V := fun i t ↦ (eD t).1 i
    have hI : ∀ i : Fin k, Function.Injective (I i) := fun i t₁ t₂ heq ↦ by_contra fun hne ↦
      hmatch _ (eD t₁).2 _ (eD t₂).2 (fun h ↦ hne (eD.injective (Subtype.ext h))) i heq
    refine ⟨I, hI, fun f ↦ ⟨fun hfΦ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩⟩
    · have hfD : (fun i ↦ I i (f i)) ∈ (D : Set (Fin k → V)) :=
        hind ▸ ⟨hfΦ, fun i _ ↦ ⟨(eD (f i)).1, (eD (f i)).2, rfl⟩⟩
      obtain ⟨t, ht⟩ := eD.surjective ⟨_, hfD⟩
      exact ⟨t, fun i ↦ hI i (by simpa [I] using (congr_fun (congr_arg Subtype.val ht) i).symm)⟩
    · exact (funext fun i ↦ by rw [ht i] : (fun i ↦ I i (f i)) = (eD t).1) ▸ hDΦ (eD t).2
  · rintro ⟨I, hI, hΦ⟩
    let g : Fin s → (Fin k → V) := fun t i ↦ I i t
    have hg : Function.Injective g := fun t₁ t₂ heq ↦ hI ⟨0, hk⟩ (congr_fun heq ⟨0, hk⟩)
    refine ⟨Finset.univ.image g, (Finset.card_image_of_injective _ hg).trans (Fintype.card_fin s),
      ⟨⟨?_, ?_⟩, Set.Subset.antisymm ?_ ?_⟩⟩
    · rintro e he; simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range] at he; rcases he with ⟨t, rfl⟩; exact (hΦ (fun _ ↦ t)).mpr ⟨t, fun _ ↦ rfl⟩
    · intro a ha b hb hne i heq
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; exact hne (congr_arg g (hI i heq))
    · rintro e ⟨heΦ, he_pi⟩
      choose f hf_mem hf_eq using fun i : Fin k ↦ he_pi i trivial
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hf_mem
      choose idx hidx using hf_mem
      have he_eq : e = fun i ↦ I i (idx i) :=
        funext fun i ↦ (hf_eq i).symm.trans (congr_fun (hidx i) i).symm
      obtain ⟨t, ht⟩ := (hΦ idx).mp (he_eq ▸ heΦ)
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨t, funext fun i ↦ by dsimp only [g]; rw [← ht i, ← congr_fun he_eq i]⟩
    · intro e he; simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range] at he; rcases he with ⟨t, rfl⟩
      exact ⟨(hΦ (fun _ ↦ t)).mpr ⟨t, fun _ ↦ rfl⟩, fun i _ ↦ ⟨g t, by simp, rfl⟩⟩

/-- The induced matching number `Q_{\mathrm{IM}}(\Phi)` of a support set `Φ ⊆ V^k` (L1848). -/
noncomputable def inducedMatchingNum {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) : ℕ :=
  sSup {s : ℕ | ∃ D : Finset (Fin k → V), D.card = s ∧ IsInducedMatching Φ (D : Set (Fin k → V))}

lemma inducedMatchingNum_def {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) :
    inducedMatchingNum Φ =
      sSup {s : ℕ | ∃ D : Finset (Fin k → V),
        D.card = s ∧ IsInducedMatching Φ (D : Set (Fin k → V))} := by rfl

private lemma finset_isInducedMatching_card_le {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {Φ : Set (Fin k → V)} {D : Finset (Fin k → V)}
    (hD : IsInducedMatching Φ (D : Set (Fin k → V))) : D.card ≤ Fintype.card V := by
  classical
  have hinj : Set.InjOn (fun a : Fin k → V ↦ a ⟨0, hk⟩) (D : Set (Fin k → V)) :=
    fun a ha b hb heq ↦ by_contradiction fun hne ↦ hD.1.2 a ha b hb hne ⟨0, hk⟩ heq
  exact (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_univ _

/-- Every finite induced matching in `Φ` has cardinality at most `inducedMatchingNum Φ`. -/
theorem card_le_inducedMatchingNum {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    {Φ : Set (Fin k → V)} {D : Finset (Fin k → V)}
    (hD : IsInducedMatching Φ (D : Set (Fin k → V))) : D.card ≤ inducedMatchingNum Φ := by
  cases nonempty_fintype V
  exact le_csSup ⟨Fintype.card V, fun _ ⟨T, hc, hT⟩ ↦ hc ▸ finset_isInducedMatching_card_le hk hT⟩
    ⟨D, rfl, hD⟩

/-- For `1 ≤ k`, `inducedMatchingNum Φ ≤ Fintype.card V`. -/
theorem inducedMatchingNum_le_card {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (Φ : Set (Fin k → V)) : inducedMatchingNum Φ ≤ Fintype.card V := by
  rw [inducedMatchingNum_def]
  by_cases hne :
      {s : ℕ | ∃ D : Finset (Fin k → V), D.card = s ∧ IsInducedMatching Φ (D : Set _)}.Nonempty
  · exact csSup_le hne fun _ ⟨D, hc, hD⟩ ↦ hc ▸ finset_isInducedMatching_card_le hk hD
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- For `1 ≤ k`, a finite support `Φ` attains `inducedMatchingNum Φ` on some `Finset`. -/
theorem exists_isInducedMatching_card_eq_inducedMatchingNum {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    [Finite V] (Φ : Set (Fin k → V)) :
    ∃ D : Finset (Fin k → V),
      D.card = inducedMatchingNum Φ ∧ IsInducedMatching Φ (D : Set (Fin k → V)) := by
  cases nonempty_fintype V; rw [inducedMatchingNum_def]
  exact Nat.sSup_mem
    (s := {s : ℕ | ∃ D : Finset (Fin k → V),
      D.card = s ∧ IsInducedMatching Φ (D : Set (Fin k → V))})
    ⟨0, ∅, Finset.card_empty, by rw [Finset.coe_empty]; exact isInducedMatching_empty hk Φ⟩
    ⟨Fintype.card V, fun _ ⟨T, hc, hT⟩ ↦ hc ▸ finset_isInducedMatching_card_le hk hT⟩

theorem le_inducedMatchingNum_iff {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    {Φ : Set (Fin k → V)} {s : ℕ} :
    s ≤ inducedMatchingNum Φ ↔
      ∃ D : Finset (Fin k → V), D.card = s ∧ IsInducedMatching Φ (D : Set (Fin k → V)) := by
  constructor
  · intro hs
    obtain ⟨D, hDcard, hD⟩ := exists_isInducedMatching_card_eq_inducedMatchingNum hk Φ
    obtain ⟨D', hsub, hD'card⟩ := Finset.exists_subset_card_eq (hDcard.symm ▸ hs)
    exact ⟨D', hD'card, hD.subset hk hsub⟩
  · rintro ⟨D, rfl, hD⟩; exact card_le_inducedMatchingNum hk hD

theorem le_inducedMatchingNum_iff_lists {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    {Φ : Set (Fin k → V)} {s : ℕ} :
    s ≤ inducedMatchingNum Φ ↔
      ∃ I : Fin k → Fin s → V, (∀ i : Fin k, Function.Injective (I i)) ∧
        ∀ f : Fin k → Fin s, (fun i ↦ I i (f i)) ∈ Φ ↔ ∃ t : Fin s, ∀ i : Fin k, f i = t :=
  (le_inducedMatchingNum_iff hk).trans (exists_finset_card_eq_and_isInducedMatching_iff_lists hk)

private lemma isInducedMatching_map_equiv {k : ℕ} {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    {Φ₁ : Set (Fin k → V₁)} {Φ₂ : Set (Fin k → V₂)}
    (he_mem : ∀ x : Fin k → V₁, (fun i ↦ e (x i)) ∈ Φ₂ ↔ x ∈ Φ₁)
    {D : Finset (Fin k → V₁)} (hD : IsInducedMatching Φ₁ (D : Set (Fin k → V₁))) :
    IsInducedMatching Φ₂
      ((D.map (Equiv.piCongrRight fun _ ↦ e).toEmbedding : Finset _) : Set _) := by
  let E : (Fin k → V₁) ≃ (Fin k → V₂) := Equiv.piCongrRight fun _ ↦ e
  rcases hD with ⟨⟨hsub, hm⟩, hind⟩
  simp only [isInducedMatching_iff, isTupleMatching_iff, Finset.coe_map, Equiv.coe_toEmbedding]
  refine ⟨⟨by rintro _ ⟨a, ha, rfl⟩; exact (he_mem a).mpr (hsub ha), by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne i heq
    exact hm a ha b hb (fun h ↦ hne (congr_arg E h)) i (e.injective heq)⟩, ?_⟩
  ext y; constructor
  · rintro ⟨hy, hy_pi⟩
    have hE_eq : (fun i ↦ e ((E.symm y) i)) = y := funext fun i ↦ e.apply_symm_apply (y i)
    exact ⟨E.symm y, hind ▸ ⟨(he_mem (E.symm y)).mp (hE_eq.symm ▸ hy), fun i _ ↦ by
      obtain ⟨_, ⟨a, ha, rfl⟩, hai⟩ := hy_pi i trivial
      exact ⟨a, ha, e.injective (by simpa [E] using hai)⟩⟩, hE_eq⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨(he_mem a).mpr (hsub ha), fun i _ ↦ ⟨E a, ⟨a, ha, rfl⟩, rfl⟩⟩

private theorem inducedMatchingNum_equiv_eq {k : ℕ} {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    {Φ₁ : Set (Fin k → V₁)} {Φ₂ : Set (Fin k → V₂)}
    (he_mem : ∀ x : Fin k → V₁, (fun i ↦ e (x i)) ∈ Φ₂ ↔ x ∈ Φ₁) :
    inducedMatchingNum Φ₁ = inducedMatchingNum Φ₂ := by
  let E : (Fin k → V₁) ≃ (Fin k → V₂) := Equiv.piCongrRight fun _ ↦ e
  have he_symm : ∀ x : Fin k → V₂, (fun i ↦ e.symm (x i)) ∈ Φ₁ ↔ x ∈ Φ₂ := fun x ↦ by
    have h := (he_mem (E.symm x)).symm
    rwa [show (fun i ↦ e ((E.symm x) i)) = x from funext fun i ↦ e.apply_symm_apply (x i)] at h
  have hset : {s : ℕ | ∃ D : Finset (Fin k → V₁), D.card = s ∧ IsInducedMatching Φ₁ (D : Set _)} =
      {s : ℕ | ∃ D : Finset (Fin k → V₂), D.card = s ∧ IsInducedMatching Φ₂ (D : Set _)} := by
    ext s; exact ⟨fun ⟨D, hDc, hD⟩ ↦ ⟨D.map E.toEmbedding, (Finset.card_map _).trans hDc,
        isInducedMatching_map_equiv e he_mem hD⟩,
      fun ⟨D, hDc, hD⟩ ↦ ⟨D.map E.symm.toEmbedding, (Finset.card_map _).trans hDc,
        isInducedMatching_map_equiv e.symm he_symm hD⟩⟩
  simp only [inducedMatchingNum_def, hset]

/-- Invariance of `inducedMatchingNum` under hypergraph isomorphism. -/
theorem DirectedHypergraph.Iso.inducedMatchingNum_eq {k : ℕ} {V₁ V₂ : Type*}
    {G : DirectedHypergraph k V₁} {H : DirectedHypergraph k V₂} (φ : G.Iso H) :
    inducedMatchingNum G.adjSupport = inducedMatchingNum H.adjSupport :=
  inducedMatchingNum_equiv_eq φ.toEquiv fun x ↦ by
    simp only [DirectedHypergraph.mem_adjSupport_iff]
    constructor
    · rintro (h | ⟨v, hv⟩)
      · exact Or.inl ((φ.mem_edges_iff x).mp h)
      · exact Or.inr ⟨φ.toEquiv.symm v, funext fun i ↦ φ.toEquiv.eq_symm_apply.mpr (congr_fun hv i)⟩
    · rintro (h | ⟨v, hv⟩)
      · exact Or.inl ((φ.mem_edges_iff x).mpr h)
      · exact Or.inr ⟨φ.toEquiv v, funext fun i ↦ by simp [congr_fun hv i]⟩

/-- Every independent set of `H` induces a diagonal induced matching in `H.adjSupport`, so
`H.indepNum ≤ inducedMatchingNum H.adjSupport` (`1 ≤ k`, L1869). -/
theorem indepNum_le_inducedMatchingNum {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (H : DirectedHypergraph k V) : H.indepNum ≤ inducedMatchingNum H.adjSupport := by
  classical
  obtain ⟨S, hScard, hS⟩ := H.exists_isIndepSet_card_eq_indepNum hk
  rw [DirectedHypergraph.isIndepSet_iff] at hS
  let diag : V → (Fin k → V) := fun v _ ↦ v
  have hdiag_inj : Function.Injective diag := fun v w hvw ↦ congr_fun hvw ⟨0, hk⟩
  let D : Finset (Fin k → V) := S.image diag
  have hD : IsInducedMatching H.adjSupport (D : Set (Fin k → V)) := by
    refine ⟨⟨?_, ?_⟩, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inr ⟨v, rfl⟩)
    · intro a ha b hb hne i heq
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      exact hne (congr_arg diag heq)
    · rintro e ⟨he_supp, he_pi⟩
      have he_mem : ∀ i : Fin k, e i ∈ (S : Set V) := fun i ↦ by
        obtain ⟨a, ha, hai⟩ := he_pi i trivial
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha); exact hai ▸ hvS
      rw [DirectedHypergraph.mem_adjSupport_iff] at he_supp
      rcases he_supp with he_edge | ⟨v, rfl⟩
      · obtain ⟨i, hi⟩ := hS e he_edge; exact False.elim (hi (he_mem i))
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, he_mem ⟨0, hk⟩, rfl⟩)
    · intro x hx; obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨(DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inr ⟨v, rfl⟩),
        fun _ _ ↦ ⟨diag v, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hvS, rfl⟩), rfl⟩⟩
  exact ((Finset.card_image_of_injective S hdiag_inj).trans hScard) ▸
    card_le_inducedMatchingNum hk hD

/-! ### Support products, support powers, and `\tilde{Q}_{\mathrm{IM}}(\Phi)` -/

/-- Product `Φ₁ × Φ₂ ⊆ (V₁ × V₂)^k` of two support sets (L1851). -/
def supportProd {k : ℕ} {V₁ V₂ : Type*} (Φ₁ : Set (Fin k → V₁)) (Φ₂ : Set (Fin k → V₂)) :
    Set (Fin k → V₁ × V₂) :=
  {e | (Prod.fst ∘ e) ∈ Φ₁ ∧ (Prod.snd ∘ e) ∈ Φ₂}

lemma supportProd_def {k : ℕ} {V₁ V₂ : Type*} (Φ₁ : Set (Fin k → V₁)) (Φ₂ : Set (Fin k → V₂)) :
    supportProd Φ₁ Φ₂ = {e | (Prod.fst ∘ e) ∈ Φ₁ ∧ (Prod.snd ∘ e) ∈ Φ₂} := by rfl

@[simp]
lemma mem_supportProd_iff {k : ℕ} {V₁ V₂ : Type*} {Φ₁ : Set (Fin k → V₁)}
    {Φ₂ : Set (Fin k → V₂)} {e : Fin k → V₁ × V₂} :
    e ∈ supportProd Φ₁ Φ₂ ↔ (Prod.fst ∘ e) ∈ Φ₁ ∧ (Prod.snd ∘ e) ∈ Φ₂ := by rfl

theorem supportProd_adjSupport_eq {k : ℕ} {V₁ V₂ : Type*} (G : DirectedHypergraph k V₁)
    (H : DirectedHypergraph k V₂) :
    supportProd G.adjSupport H.adjSupport = (G.strongProd H).adjSupport := by
  ext e; exact (DirectedHypergraph.mem_strongProd_adjSupport_iff).symm

/-- `n`-fold support power `\Phi^{\times n}` (L1851). -/
def supportPow {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) (n : ℕ) :
    Set (Fin k → Fin n → V) :=
  {x | ∀ j : Fin n, (fun i ↦ x i j) ∈ Φ}

lemma supportPow_def {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) (n : ℕ) :
    supportPow Φ n = {x | ∀ j : Fin n, (fun i ↦ x i j) ∈ Φ} := by rfl

@[simp]
lemma mem_supportPow_iff {k : ℕ} {V : Type*} {Φ : Set (Fin k → V)} {n : ℕ}
    {x : Fin k → Fin n → V} :
    x ∈ supportPow Φ n ↔ ∀ j : Fin n, (fun i ↦ x i j) ∈ Φ := by rfl

theorem supportPow_adjSupport_eq {k : ℕ} (hk : 1 ≤ k) {V : Type*} (H : DirectedHypergraph k V)
    (n : ℕ) :
    supportPow H.adjSupport n = (H.strongPow n).adjSupport := by
  ext x; exact (DirectedHypergraph.mem_strongPow_adjSupport_iff hk).symm

theorem IsInducedMatching.supportProd {k : ℕ} {V₁ V₂ : Type*} {Φ₁ D₁ : Set (Fin k → V₁)}
    {Φ₂ D₂ : Set (Fin k → V₂)} (h₁ : IsInducedMatching Φ₁ D₁) (h₂ : IsInducedMatching Φ₂ D₂) :
    IsInducedMatching (Papers.arxiv_2111_08262.supportProd Φ₁ Φ₂)
      (Papers.arxiv_2111_08262.supportProd D₁ D₂) := by
  rcases h₁ with ⟨⟨hD₁, hm₁⟩, hind₁⟩; rcases h₂ with ⟨⟨hD₂, hm₂⟩, hind₂⟩
  refine ⟨⟨fun e ⟨he₁, he₂⟩ ↦ ⟨hD₁ he₁, hD₂ he₂⟩, ?_⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro a ⟨ha₁, ha₂⟩ b ⟨hb₁, hb₂⟩ hne i heq
    by_cases h1 : (Prod.fst ∘ a) = (Prod.fst ∘ b)
    · exact hm₂ _ ha₂ _ hb₂ (fun h2 ↦ hne (funext fun j ↦
        Prod.ext (congr_fun h1 j) (congr_fun h2 j))) i (congr_arg Prod.snd heq)
    · exact hm₁ _ ha₁ _ hb₁ h1 i (congr_arg Prod.fst heq)
  · rintro e ⟨⟨heΦ₁, heΦ₂⟩, he_pi⟩
    refine ⟨hind₁ ▸ ⟨heΦ₁, fun i _ ↦ ?_⟩, hind₂ ▸ ⟨heΦ₂, fun i _ ↦ ?_⟩⟩
    · obtain ⟨a, ha, hai⟩ := he_pi i trivial; exact ⟨Prod.fst ∘ a, ha.1, congr_arg Prod.fst hai⟩
    · obtain ⟨a, ha, hai⟩ := he_pi i trivial; exact ⟨Prod.snd ∘ a, ha.2, congr_arg Prod.snd hai⟩
  · rintro e ⟨he₁, he₂⟩; exact ⟨⟨hD₁ he₁, hD₂ he₂⟩, fun i _ ↦ ⟨e, ⟨he₁, he₂⟩, rfl⟩⟩

theorem inducedMatchingNum_mul_le_supportProd {k : ℕ} (hk : 1 ≤ k) {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] (Φ₁ : Set (Fin k → V₁)) (Φ₂ : Set (Fin k → V₂)) :
    inducedMatchingNum Φ₁ * inducedMatchingNum Φ₂ ≤ inducedMatchingNum (supportProd Φ₁ Φ₂) := by
  classical
  obtain ⟨D₁, hD₁card, hD₁⟩ := exists_isInducedMatching_card_eq_inducedMatchingNum hk Φ₁
  obtain ⟨D₂, hD₂card, hD₂⟩ := exists_isInducedMatching_card_eq_inducedMatchingNum hk Φ₂
  let pair : (Fin k → V₁) × (Fin k → V₂) → (Fin k → V₁ × V₂) := fun ab i ↦ (ab.1 i, ab.2 i)
  have hpair_inj : Function.Injective pair := fun _ _ h ↦
    Prod.ext (funext fun i ↦ congr_arg Prod.fst (congr_fun h i))
      (funext fun i ↦ congr_arg Prod.snd (congr_fun h i))
  let D : Finset (Fin k → V₁ × V₂) := (D₁ ×ˢ D₂).image pair
  have hD_coe : (D : Set (Fin k → V₁ × V₂)) = supportProd (D₁ : Set _) (D₂ : Set _) := by
    ext e; simp only [D, Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
      Finset.mem_coe, mem_supportProd_iff]
    exact ⟨fun ⟨_, ⟨ha, hb⟩, h⟩ ↦ h ▸ ⟨ha, hb⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(Prod.fst ∘ e, Prod.snd ∘ e), ⟨h1, h2⟩, rfl⟩⟩
  exact ((Finset.card_image_of_injective _ hpair_inj).trans
      (Finset.card_product D₁ D₂)).trans (by rw [hD₁card, hD₂card]) ▸
    card_le_inducedMatchingNum hk (hD_coe ▸ hD₁.supportProd hD₂)

@[simp]
theorem inducedMatchingNum_supportPow_one {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) :
    inducedMatchingNum (supportPow Φ 1) = inducedMatchingNum Φ :=
  (inducedMatchingNum_equiv_eq (Equiv.funUnique (Fin 1) V).symm fun _ ↦ by simp).symm

/-- Supermultiplicativity of `inducedMatchingNum` across support powers (L1851). -/
theorem inducedMatchingNum_supportPow_mul_le {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (Φ : Set (Fin k → V)) (m n : ℕ) :
    inducedMatchingNum (supportPow Φ m) * inducedMatchingNum (supportPow Φ n) ≤
      inducedMatchingNum (supportPow Φ (m + n)) := by
  refine (inducedMatchingNum_mul_le_supportProd hk _ _).trans_eq
    (inducedMatchingNum_equiv_eq (Fin.appendEquiv m n) fun x ↦ ?_)
  simp only [mem_supportPow_iff, mem_supportProd_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ by simpa [Fin.appendEquiv] using h (Fin.castAdd n j),
      fun j ↦ by simpa [Fin.appendEquiv] using h (Fin.natAdd m j)⟩,
    fun ⟨h1, h2⟩ j ↦ ?_⟩
  induction j using Fin.addCases with
  | left a => simpa [Fin.appendEquiv] using h1 a
  | right b => simpa [Fin.appendEquiv] using h2 b

/-- The asymptotic induced matching number `\tilde{Q}_{\mathrm{IM}}(\Phi)` (L1851). -/
noncomputable def asympInducedMatchingNum {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) : ℝ :=
  ⨆ n : {n : ℕ // 1 ≤ n}, (inducedMatchingNum (supportPow Φ n.1) : ℝ) ^ (1 / (n.1 : ℝ))

lemma asympInducedMatchingNum_def {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) :
    asympInducedMatchingNum Φ =
      ⨆ n : {n : ℕ // 1 ≤ n}, (inducedMatchingNum (supportPow Φ n.1) : ℝ) ^ (1 / (n.1 : ℝ)) := by
  rfl

theorem asympInducedMatchingNum_nonneg {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) :
    0 ≤ asympInducedMatchingNum Φ :=
  Real.iSup_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma rpow_inducedMatchingNum_le_card {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (Φ : Set (Fin k → V)) {n : ℕ} (hn : 1 ≤ n) :
    (inducedMatchingNum (supportPow Φ n) : ℝ) ^ (1 / (n : ℝ)) ≤ (Fintype.card V : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : (inducedMatchingNum (supportPow Φ n) : ℝ) ≤ (Fintype.card V : ℝ) ^ n := by
    exact_mod_cast (inducedMatchingNum_le_card hk (supportPow Φ n)).trans (by simp)
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)).trans_eq (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hn0.ne', Real.rpow_one])

private lemma bddAbove_inducedMatchingNum_rpow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (Φ : Set (Fin k → V)) :
    BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
      (inducedMatchingNum (supportPow Φ n.1) : ℝ) ^ (1 / (n.1 : ℝ))) := by
  cases nonempty_fintype V
  exact ⟨_, by rintro _ ⟨⟨n, hn⟩, rfl⟩; exact rpow_inducedMatchingNum_le_card hk Φ hn⟩

theorem asympInducedMatchingNum_le_card {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (Φ : Set (Fin k → V)) : asympInducedMatchingNum Φ ≤ (Fintype.card V : ℝ) :=
  ciSup_le (ι := {n : ℕ // 1 ≤ n}) fun ⟨_, hn⟩ ↦ rpow_inducedMatchingNum_le_card hk Φ hn

theorem rpow_inducedMatchingNum_supportPow_le_asympInducedMatchingNum {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [Finite V] (Φ : Set (Fin k → V)) {n : ℕ} (hn : 1 ≤ n) :
    (inducedMatchingNum (supportPow Φ n) : ℝ) ^ (1 / (n : ℝ)) ≤ asympInducedMatchingNum Φ := by
  cases nonempty_fintype V
  exact le_ciSup (bddAbove_inducedMatchingNum_rpow hk Φ) ⟨n, hn⟩

/-- Fekete's lemma for the asymptotic induced matching number (L1851):
`Q_{\mathrm{IM}}(\Phi^{\times n})^{1/n} \to \tilde{Q}_{\mathrm{IM}}(\Phi)` as `n \to \infty`. -/
theorem tendsto_inducedMatchingNum_supportPow_rpow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    (Φ : Set (Fin k → V)) :
    Tendsto (fun n : ℕ ↦ (inducedMatchingNum (supportPow Φ n) : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (asympInducedMatchingNum Φ)) := by
  cases nonempty_fintype V
  refine tendsto_rpow_iSup_of_supermul (B := Fintype.card V) ?_
    (fun m n _ _ ↦ inducedMatchingNum_supportPow_mul_le hk Φ m n)
    (fun n _ ↦ (inducedMatchingNum_le_card hk (supportPow Φ n)).trans (by simp))
  intro hz n hn; rw [inducedMatchingNum_supportPow_one] at hz
  have hΦ_empty : Φ = ∅ := by_contra fun hne ↦ by
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h1 : 1 ≤ inducedMatchingNum Φ := by
      simpa using card_le_inducedMatchingNum hk (D := {a})
        (by simpa using isInducedMatching_singleton ha)
    omega
  have hpow_empty : supportPow Φ n = ∅ := by
    ext x; simp only [mem_supportPow_iff, hΦ_empty, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨⟨0, hn⟩, fun h ↦ h⟩
  rw [hpow_empty, inducedMatchingNum_def]
  have hset0 : {s : ℕ | ∃ D : Finset (Fin k → Fin n → V),
      D.card = s ∧ IsInducedMatching (∅ : Set (Fin k → Fin n → V)) (D : Set _)} = {0} := by
    ext s; refine ⟨?_, fun h ↦ h ▸ ⟨∅, Finset.card_empty, by
      rw [Finset.coe_empty]; exact isInducedMatching_empty hk _⟩⟩
    rintro ⟨D, rfl, hD⟩; simp [Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hD.1.1)]
  rw [hset0, csSup_singleton]

/-! ### Combinatorial restriction characterization and Lemma 33 (`\label{matching_bound}`) -/

/-- Combinatorial restriction characterization (L1855): `Φ = \supp(f)` contains an induced
matching of size `s` iff `\langle s \rangle` restricts from `f` via matrices having at most one
nonzero entry in each row and in each column. -/
theorem exists_isInducedMatching_card_eq_iff_monomial_matrices {K : Type*} [Field K] {k : ℕ}
    (hk : 1 ≤ k) {V : Type*} [Fintype V] (f : (Fin k → V) → K) (s : ℕ) :
    (∃ D : Finset (Fin k → V),
        D.card = s ∧ IsInducedMatching (Function.support f) (D : Set (Fin k → V))) ↔
      ∃ M : ∀ _ : Fin k, Matrix (Fin s) V K,
        (∀ i a b₁ b₂, M i a b₁ ≠ 0 → M i a b₂ ≠ 0 → b₁ = b₂) ∧
        (∀ i b a₁ a₂, M i a₁ b ≠ 0 → M i a₂ b ≠ 0 → a₁ = a₂) ∧
        (∀ x : Fin k → Fin s,
          unitArray K k s x = ∑ y : Fin k → V, (∏ i : Fin k, M i (x i) (y i)) * f y) := by
  classical
  rw [exists_finset_card_eq_and_isInducedMatching_iff_lists hk]; let k0 : Fin k := ⟨0, hk⟩
  constructor
  · rintro ⟨I, hI, hf⟩; let c : Fin s → K := fun t ↦ f (fun i ↦ I i t)
    have hc : ∀ t : Fin s, c t ≠ 0 := fun t ↦ (hf (fun _ ↦ t)).mpr ⟨t, fun _ ↦ rfl⟩
    let M : ∀ _ : Fin k, Matrix (Fin s) V K := fun i ↦
      Matrix.of fun a v ↦ if v = I i a then (if i = k0 then (c a)⁻¹ else 1) else 0
    refine ⟨M, fun i a b₁ b₂ h1 h2 ↦ ?_, fun i b a₁ a₂ h1 h2 ↦ ?_, fun x ↦ ?_⟩
    · have hb₁ : b₁ = I i a := by by_contra hne; simp [M, hne] at h1
      have hb₂ : b₂ = I i a := by by_contra hne; simp [M, hne] at h2
      exact hb₁.trans hb₂.symm
    · have ha₁ : b = I i a₁ := by by_contra hne; simp [M, hne] at h1
      have ha₂ : b = I i a₂ := by by_contra hne; simp [M, hne] at h2
      exact hI i (ha₁.symm.trans ha₂)
    · let y₀ : Fin k → V := fun i ↦ I i (x i); rw [Finset.sum_eq_single y₀]
      · have hprod : (∏ i : Fin k, M i (x i) (y₀ i)) = (c (x k0))⁻¹ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0),
            show M k0 (x k0) (y₀ k0) = (c (x k0))⁻¹ by simp [M, y₀],
            Finset.prod_eq_one fun i hi ↦ by simp [M, y₀, (Finset.mem_erase.mp hi).1], mul_one]
        rw [hprod]; by_cases hx : ∃ t : Fin s, x = fun _ ↦ t
        · obtain ⟨t, rfl⟩ := hx; rw [unitArray_const]; exact (inv_mul_cancel₀ (hc t)).symm
        · rw [unitArray_of_not_const K hx]
          have hnot : (fun i ↦ I i (x i)) ∉ Function.support f := by
            rw [hf]; rintro ⟨t, ht⟩; exact hx ⟨t, funext ht⟩
          rw [Function.mem_support, not_not] at hnot; dsimp only [y₀]; rw [hnot, mul_zero]
      · intro y _ hy; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [M, y₀, hi₀]), zero_mul]
      · exact fun hy₀ ↦ False.elim (hy₀ (Finset.mem_univ y₀))
  · rintro ⟨M, hrow, hcol, hunit⟩
    by_cases hs : s = 0
    · subst hs
      exact ⟨fun _ ↦ Fin.elim0, fun _ t ↦ Fin.elim0 t, fun f ↦ False.elim (Fin.elim0 (f k0))⟩
    · have hex : ∀ a : Fin s, ∃ y : Fin k → V,
          (∀ i : Fin k, M i a (y i) ≠ 0) ∧ f y ≠ 0 := fun a ↦ by
        have h1 : (1 : K) = ∑ y : Fin k → V, (∏ i : Fin k, M i a (y i)) * f y := by
          simpa using hunit (fun _ ↦ a)
        obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
        exact ⟨y, fun i ↦ Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hy)
          i (Finset.mem_univ _), right_ne_zero_of_mul hy⟩
      choose Y hYM _ using hex; let I : Fin k → Fin s → V := fun i a ↦ Y a i
      refine ⟨I, fun i a₁ a₂ heq ↦ hcol i (I i a₁) a₁ a₂ (hYM a₁ i) (heq ▸ hYM a₂ i), fun g ↦ ?_⟩
      let y₀ : Fin k → V := fun i ↦ I i (g i)
      have hsum : (∑ y : Fin k → V, (∏ i : Fin k, M i (g i) (y i)) * f y) =
          (∏ i : Fin k, M i (g i) (y₀ i)) * f y₀ := by
        refine Finset.sum_eq_single y₀ (fun y _ hy ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by_contra fun hne ↦ hi₀ (hrow i₀ (g i₀) (y i₀) (y₀ i₀) hne (hYM (g i₀) i₀))), zero_mul]
      have hprod_ne : (∏ i : Fin k, M i (g i) (y₀ i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hYM (g i) i
      have hunit_g := (hunit g).trans hsum
      refine ⟨fun hy₀_supp ↦ by_contra fun hnot ↦ (hunit_g ▸ mul_ne_zero hprod_ne hy₀_supp)
          (unitArray_of_not_const K fun ⟨t, ht⟩ ↦ hnot ⟨t, fun i ↦ congr_fun ht i⟩),
        fun ⟨t, ht⟩ ↦ ?_⟩
      rw [show unitArray K k s g = 1 from by rw [funext ht]; exact unitArray_const K k t]
        at hunit_g
      exact right_ne_zero_of_mul (hunit_g ▸ one_ne_zero)

/-- `inducedMatchingNum (Function.support f) ≤ arraySubrank K f` (`2 ≤ k`, L1855). -/
theorem inducedMatchingNum_le_arraySubrank {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Finite V] (f : (Fin k → V) → K) :
    inducedMatchingNum (Function.support f) ≤ arraySubrank K f := by
  cases nonempty_fintype V
  obtain ⟨D, hDcard, hD⟩ :=
    exists_isInducedMatching_card_eq_inducedMatchingNum (by omega : 1 ≤ k) (Function.support f)
  obtain ⟨M, _, _, hunit⟩ := (exists_isInducedMatching_card_eq_iff_monomial_matrices
    (by omega : 1 ≤ k) f _).mp ⟨D, hDcard, hD⟩
  rw [le_arraySubrank_iff hk, coordRestrictsTo_iff_exists_matrix]; exact ⟨M, hunit⟩

/-- Specializing to a hypergraph adjacency tensor (`2 ≤ k`, L1855):
`inducedMatchingNum H.adjSupport ≤ arraySubrank K (H.adjTensor K)`. -/
theorem inducedMatchingNum_adjSupport_le_arraySubrank {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Finite V] (H : DirectedHypergraph k V) :
    inducedMatchingNum H.adjSupport ≤ arraySubrank K (H.adjTensor K) := by
  simpa [DirectedHypergraph.support_adjTensor] using
    inducedMatchingNum_le_arraySubrank hk (H.adjTensor K)

/-- Lemma 33 (`\label{matching_bound}`, L1860-1870): for any directed `k`-uniform hypergraph `H`
(`2 ≤ k`) on a finite vertex type and any field `K`,
`\Theta(H) \le \tilde{Q}_{\mathrm{IM}}(\Phi_H) \le \tilde{Q}(A_H)`. -/
theorem shannonCapacity_le_asympInducedMatchingNum_and_le_asympSubrank (K : Type*) [Field K]
    {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Finite V] (H : DirectedHypergraph k V) :
    H.shannonCapacity ≤ asympInducedMatchingNum H.adjSupport ∧
      asympInducedMatchingNum H.adjSupport ≤ asympSubrank K (H.adjTensor K) := by
  have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
  refine ⟨?_, ?_⟩
  · rw [DirectedHypergraph.shannonCapacity_def]; refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
    have hle : ((H.strongPow n).indepNum : ℝ) ≤
        (inducedMatchingNum (supportPow H.adjSupport n) : ℝ) := by
      exact_mod_cast (indepNum_le_inducedMatchingNum (by omega : 1 ≤ k) (H.strongPow n)).trans_eq
        (congr_arg inducedMatchingNum (supportPow_adjSupport_eq (by omega : 1 ≤ k) H n).symm)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)).trans
      (rpow_inducedMatchingNum_supportPow_le_asympInducedMatchingNum (by omega : 1 ≤ k) _ hn)
  · rw [asympInducedMatchingNum_def]; refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
    have hle : (inducedMatchingNum (supportPow H.adjSupport n) : ℝ) ≤
        (arraySubrank K (tensorPow (H.adjTensor K) n) : ℝ) := by
      rw [supportPow_adjSupport_eq (by omega : 1 ≤ k) H n,
        ← DirectedHypergraph.strongPow_adjTensor K (by omega : 1 ≤ k) H n]
      exact_mod_cast inducedMatchingNum_adjSupport_le_arraySubrank hk (H.strongPow n)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)).trans
      (rpow_arraySubrank_tensorPow_le_asympSubrank K hk (H.adjTensor K) hn)

end Papers.arxiv_2111_08262
