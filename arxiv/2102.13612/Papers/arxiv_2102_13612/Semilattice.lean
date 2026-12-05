module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aria Beaupré, Anthony Dickson, David Milan,
   Christin Sum, "On the inverse hull of a Markov shift", arXiv:2102.13612,
   https://arxiv.org/abs/2102.13612. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13612.NormalForm

/-!
# The Semilattice of the Inverse Hull of a Markov Shift (§3, Propositions 3.4–3.7)

This module formalizes Propositions 3.4–3.7 (lines 222–281) of Beaupré, Dickson, Milan, and Sum,
*On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):

1. **Proposition 3.4** (``, lines 222–228) & semilattice observations
   (lines 247–250): decomposition of $\mathcal{O}^{\uparrow} - \mathcal{O}$ and
   $\mathcal{O}^{\downarrow}$ (`idempotentUpset_markovRangeIdempotents_sdiff_eq`,
   `idempotentDownset_markovRangeIdempotents_eq`), comparability with $\mathcal{O}$
   (`comparable_markovRangeIdempotents_of_mem_idempotents`), and multiplicative closure of
   $(\mathcal{O}^{\uparrow} - \mathcal{O}) \cup \{0\}$ and $\mathcal{O}^{\uparrow} \cup \{0\}$.
2. **Proposition 3.5** (lines 251–260): uniqueness in $\mathcal{O}^{\uparrow} - \mathcal{O}$ from
   $\mathcal{O} \cap \alpha^{\downarrow}$
   (`eq_of_markovRangeIdempotents_inter_principalDownset_eq`).
3. **Proposition 3.6** (``, lines 264–269): $\mathcal{D}$-class uniqueness in
   $\mathcal{O}^{\uparrow} - \mathcal{O}$ and unique $\mathcal{D}$-representative for each
   $e \in \mathcal{O}$ (`eq_of_greenD_of_mem_upset_sdiff_markovRangeIdempotents`,
   `existsUnique_mem_upset_sdiff_greenD_markovRangeIdempotent`).
4. **Proposition 3.7** (lines 271–280): combinatoriality of $H(S_T)$
   (`isCombinatorial_markovInverseHull`).
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

variable {A : Type*} {T : Matrix A A ℕ}

/-! ### 5. Proposition 3.4: Structure of $\mathcal{O}^{\uparrow} - \mathcal{O}$ and
$\mathcal{O}^{\downarrow}$ -/

theorem coe_markovRangeIdempotent (hrow : HasNoZeroRows T) (a : A) :
    (markovRangeIdempotent hrow a : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ) =
      leftPartialId {y : NonzeroElem (MarkovSemigroup T) |
        ∃ x ∈ markovLanguage T,
          (MarkovSemigroup.languageEquivNonzero.symm y : List A) = a :: x} := by
  rw [markovRangeIdempotent_def, markovLetterTheta_def, markovTheta_mul_star_self]; rfl

theorem ne_zero_of_mem_markovRangeIdempotents (hrow : HasNoZeroRows T)
    {e : MarkovInverseHull T} (he : e ∈ markovRangeIdempotents hrow) : e ≠ 0 := by
  rcases (mem_markovRangeIdempotents_iff hrow).mp he with ⟨a, rfl⟩
  exact markovRangeIdempotent_ne_zero hrow a

theorem markovRangeIdempotent_inj (hrow : HasNoZeroRows T) {a b : A} :
    markovRangeIdempotent hrow a = markovRangeIdempotent hrow b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hcoe := congrArg (fun e : MarkovInverseHull T ↦
    (e : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ)) h
  rw [coe_markovRangeIdempotent, coe_markovRangeIdempotent, leftPartialId_inj] at hcoe
  obtain ⟨c, hc⟩ := hasNoZeroRows_iff.mp hrow a
  have hac : [a, c] ∈ markovLanguage T := (pair_mem_markovLanguage_iff hrow).mpr hc
  have hmem : MarkovSemigroup.languageEquivNonzero ⟨[a, c], hac⟩ ∈
      {y : NonzeroElem (MarkovSemigroup T) |
        ∃ x ∈ markovLanguage T,
          (MarkovSemigroup.languageEquivNonzero.symm y : List A) = a :: x} := by
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    exact ⟨[c], singleton_mem_markovLanguage hrow c, rfl⟩
  rw [hcoe, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hmem
  rcases hmem with ⟨x, _, hx⟩; exact (List.cons.inj hx).1

theorem markovRangeIdempotent_mul_markovRangeIdempotent_of_ne (hrow : HasNoZeroRows T)
    {a b : A} (hab : a ≠ b) :
    markovRangeIdempotent hrow a * markovRangeIdempotent hrow b = 0 := by
  apply Subtype.ext
  rw [InverseSubsemigroup.coe_mul, coe_markovRangeIdempotent, coe_markovRangeIdempotent,
    leftPartialId_mul_leftPartialId, coe_zero_zeroInverseHull, ← leftPartialId_empty,
    leftPartialId_inj, Set.eq_empty_iff_forall_notMem]
  rintro y ⟨⟨x₁, _, hx₁⟩, ⟨x₂, _, hx₂⟩⟩; exact hab (List.cons.inj (hx₁.symm.trans hx₂)).1

/-- The set $\mathcal{O} = \{\theta_a \theta_a^{-1} : a \in A\}$ consists of mutually orthogonal
idempotents (Section 3, line 220). -/
theorem isMutuallyOrthogonal_markovRangeIdempotents (hrow : HasNoZeroRows T) :
    IsMutuallyOrthogonal (markovRangeIdempotents hrow) := by
  rw [isMutuallyOrthogonal_iff]; intro e he f hf hne
  rcases (mem_markovRangeIdempotents_iff hrow).mp he with ⟨a, rfl⟩
  rcases (mem_markovRangeIdempotents_iff hrow).mp hf with ⟨b, rfl⟩
  exact markovRangeIdempotent_mul_markovRangeIdempotent_of_ne hrow fun hab ↦ hne (hab ▸ rfl)

private lemma cons_mem_markovLanguage_iff_pair_head (hrow : HasNoZeroRows T) (c : A)
    {w : List A} (hw : w ∈ markovLanguage T) :
    (c :: w) ∈ markovLanguage T ↔
      [c, w.head (ne_nil_of_mem_markovLanguage hw)] ∈ markovLanguage T := by
  have hw_ne : w ≠ [] := ne_nil_of_mem_markovLanguage hw
  rw [show c :: w = [c] ++ w from rfl,
    append_mem_markovLanguage_iff hrow (List.cons_ne_nil c []) hw_ne,
    pair_mem_markovLanguage_iff hrow]; simp [singleton_mem_markovLanguage hrow c, hw]

/-- For $a \in A$ and nonempty $xs \in A^+$, $\theta_a \theta_a^{-1} \le
\mathrm{markovDomainProd}\ hrow\ xs$ if and only if $[c, a] \in L_T$ for all $c \in xs$
(and in that case the inequality is automatically strict: $\theta_a \theta_a^{-1} <
\mathrm{markovDomainProd}\ hrow\ xs$, lines 235–239 and 254). -/
theorem naturalLE_markovRangeIdempotent_markovDomainProd_iff (hrow : HasNoZeroRows T)
    (a : A) {xs : List A} (hxs : xs ≠ []) :
    NaturalLE (markovRangeIdempotent hrow a) (markovDomainProd hrow xs) ↔
      ∀ c ∈ xs, [c, a] ∈ markovLanguage T := by
  rw [InverseSubsemigroup.naturalLE_subtype_iff, coe_markovRangeIdempotent,
    coe_markovDomainProd_of_ne_nil hrow hxs, naturalLE_leftPartialId_iff]
  refine ⟨fun hsub c hc ↦ ?_, fun hall y hy ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hasNoZeroRows_iff.mp hrow a
    have hab : [a, b] ∈ markovLanguage T := (pair_mem_markovLanguage_iff hrow).mpr hb
    have hy : MarkovSemigroup.languageEquivNonzero ⟨[a, b], hab⟩ ∈
        {y : NonzeroElem (MarkovSemigroup T) | ∃ x ∈ markovLanguage T,
          (MarkovSemigroup.languageEquivNonzero.symm y : List A) = a :: x} := by
      rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      exact ⟨[b], singleton_mem_markovLanguage hrow b, rfl⟩
    have hmem := hsub hy; rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hmem
    have hcab := hmem c hc; rwa [cons_mem_markovLanguage_iff_pair_head hrow c hab] at hcab
  · rcases hy with ⟨x, _, hyx⟩; intro c hc
    have hy_mem := languageEquivNonzero_symm_mem y
    rw [cons_mem_markovLanguage_iff_pair_head hrow c hy_mem]
    have hhead : (MarkovSemigroup.languageEquivNonzero.symm y : List A).head
        (ne_nil_of_mem_markovLanguage hy_mem) = a := by simp [hyx]
    rw [hhead]; exact hall c hc

theorem naturalLT_markovRangeIdempotent_markovDomainProd_of_naturalLE (hrow : HasNoZeroRows T)
    (a : A) {xs : List A} (hxs : xs ≠ [])
    (hle : NaturalLE (markovRangeIdempotent hrow a) (markovDomainProd hrow xs)) :
    NaturalLT (markovRangeIdempotent hrow a) (markovDomainProd hrow xs) := by
  rw [naturalLT_iff]; refine ⟨hle, fun hEq ↦ ?_⟩
  have hall := (naturalLE_markovRangeIdempotent_markovDomainProd_iff hrow a hxs).mp hle
  have hcoe := congrArg (fun e : MarkovInverseHull T ↦
    (e : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ)) hEq
  rw [coe_markovRangeIdempotent, coe_markovDomainProd_of_ne_nil hrow hxs,
    leftPartialId_inj] at hcoe
  have ha_mem : [a] ∈ markovLanguage T := singleton_mem_markovLanguage hrow a
  have hy₀ : MarkovSemigroup.languageEquivNonzero ⟨[a], ha_mem⟩ ∈
      {y : NonzeroElem (MarkovSemigroup T) | ∀ c ∈ xs,
        (c :: (MarkovSemigroup.languageEquivNonzero.symm y : List A)) ∈ markovLanguage T} := by
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]; exact hall
  rw [← hcoe, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hy₀
  rcases hy₀ with ⟨x, hx, hax⟩
  exact ne_nil_of_mem_markovLanguage hx (List.cons.inj hax).2.symm

private lemma eq_nil_of_markovNormalForm_mem_upset_sdiff (hrow : HasNoZeroRows T)
    {s : List A} (hs : s ∈ markovLanguageWithOne T) {xs : List A}
    (hmem : markovNormalForm hrow s hs xs s hs ∈
      idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow) :
    s = [] := by
  by_contra hs0
  have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
  rw [(isMutuallyOrthogonal_markovRangeIdempotents hrow).mem_upset_sdiff_iff
    (markovRangeIdempotents_subset_idempotents hrow)
    (fun _ he ↦ ne_zero_of_mem_markovRangeIdempotents hrow he)] at hmem
  rcases hmem with ⟨_, e, he, hlt⟩
  rcases (mem_markovRangeIdempotents_iff hrow).mp he with ⟨a, rfl⟩
  have hle_conj : NaturalLE (markovNormalForm hrow s hs xs s hs)
      (markovTheta s hs' * star (markovTheta s hs')) := by
    rw [markovNormalForm_of_mem_of_mem hrow hs' hs xs hs' hs]
    exact naturalLE_conj_star_right (markovTheta s hs') (markovDomainProd_mem_idempotents hrow xs)
  have hlt' := hlt.trans_le hle_conj
  have hsub : {y : NonzeroElem (MarkovSemigroup T) |
      ∃ x ∈ markovLanguage T,
        (MarkovSemigroup.languageEquivNonzero.symm y : List A) = a :: x} ⊆
    {y : NonzeroElem (MarkovSemigroup T) |
      ∃ x ∈ markovLanguage T,
        (MarkovSemigroup.languageEquivNonzero.symm y : List A) = s ++ x} := by
    rw [← naturalLE_leftPartialId_iff, ← coe_markovRangeIdempotent hrow a,
      ← markovTheta_mul_star_self hs', ← InverseSubsemigroup.naturalLE_subtype_iff]
    exact hlt'.naturalLE
  obtain ⟨b, hb⟩ := hasNoZeroRows_iff.mp hrow a
  have hab : [a, b] ∈ markovLanguage T := (pair_mem_markovLanguage_iff hrow).mpr hb
  have hy : MarkovSemigroup.languageEquivNonzero ⟨[a, b], hab⟩ ∈
      {y : NonzeroElem (MarkovSemigroup T) |
        ∃ x ∈ markovLanguage T,
          (MarkovSemigroup.languageEquivNonzero.symm y : List A) = a :: x} := by
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    exact ⟨[b], singleton_mem_markovLanguage hrow b, rfl⟩
  have hmem' := hsub hy; rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hmem'
  rcases hmem' with ⟨w, hw, hsw⟩
  have hsa : s = [a] := by
    rcases s with _ | ⟨c, _ | ⟨d, s'⟩⟩
    · exact (hs0 rfl).elim
    · rw [List.singleton_append] at hsw; exact congrArg (· :: []) (List.cons.inj hsw).1.symm
    · simp only [List.cons_append] at hsw
      have hnil : s' ++ w = [] := (List.cons.inj (List.cons.inj hsw).2).2.symm
      exact (ne_nil_of_mem_markovLanguage hw (List.append_eq_nil_iff.mp hnil).2).elim
  subst hsa; apply hlt'.ne; rw [markovRangeIdempotent_def, markovLetterTheta_def]

/-- **Proposition 3.4, first assertion (``, line 223)**:
$\mathcal{O}^{\uparrow} - \mathcal{O} =
\{\theta_{x_1}^{-1} \theta_{x_1} \cdots \theta_{x_n}^{-1} \theta_{x_n} : x_i \in A\} - \{0\}$. -/
theorem idempotentUpset_markovRangeIdempotents_sdiff_eq (hrow : HasNoZeroRows T) :
    idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow =
      {τ : MarkovInverseHull T | ∃ xs : List A, xs ≠ [] ∧ markovDomainProd hrow xs = τ} \ {0} := by
  ext τ; refine ⟨fun hτ ↦ ?_, fun hτ ↦ ?_⟩
  · rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hτ_up := mem_idempotentUpset_iff.mp hτ.1
    have hτ_ne : τ ≠ 0 := by
      rintro rfl; rcases hτ_up.2 with ⟨e, he, hle⟩
      exact ne_zero_of_mem_markovRangeIdempotents hrow he (naturalLE_zero_right_iff.mp hle)
    obtain ⟨s, hs, xs, hxs, hEq⟩ :=
      exists_idempotent_markovNormalForm_of_ne_zero hrow hτ_up.1 hτ_ne
    have hs0 : s = [] := eq_nil_of_markovNormalForm_mem_upset_sdiff hrow hs (hEq ▸ hτ)
    subst hs0; rw [markovNormalForm_nil_nil] at hEq; exact ⟨⟨xs, hxs, hEq.symm⟩, hτ_ne⟩
  · rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hτ
    rcases hτ with ⟨⟨xs, hxs, rfl⟩, hne⟩
    rw [(isMutuallyOrthogonal_markovRangeIdempotents hrow).mem_upset_sdiff_iff
      (markovRangeIdempotents_subset_idempotents hrow)
      (fun _ he ↦ ne_zero_of_mem_markovRangeIdempotents hrow he)]
    refine ⟨markovDomainProd_mem_idempotents hrow xs, ?_⟩
    have hdom_ne : (markovDomainProd hrow xs :
        (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom.Nonempty := by
      rw [← ne_zero_iff_dom_unop_nonempty, ← coe_zero_zeroInverseHull, Ne, ← Subtype.ext_iff]
      exact hne
    rcases hdom_ne with ⟨x, hx⟩
    rw [dom_unop_markovDomainProd_of_ne_nil hrow hxs, Set.mem_ofPred_eq] at hx
    let w : List A := (MarkovSemigroup.languageEquivNonzero.symm x : List A)
    have hw : w ∈ markovLanguage T := languageEquivNonzero_symm_mem x
    let a : A := w.head (ne_nil_of_mem_markovLanguage hw)
    have hle : NaturalLE (markovRangeIdempotent hrow a) (markovDomainProd hrow xs) := by
      rw [naturalLE_markovRangeIdempotent_markovDomainProd_iff hrow a hxs]
      intro c hc; exact (cons_mem_markovLanguage_iff_pair_head hrow c hw).mp (hx c hc)
    exact ⟨markovRangeIdempotent hrow a, (mem_markovRangeIdempotents_iff hrow).mpr ⟨a, rfl⟩,
      naturalLT_markovRangeIdempotent_markovDomainProd_of_naturalLE hrow a hxs hle⟩

theorem mem_idempotentUpset_markovRangeIdempotents_sdiff_iff (hrow : HasNoZeroRows T)
    {τ : MarkovInverseHull T} :
    τ ∈ idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow ↔
      τ ≠ 0 ∧ ∃ xs : List A, xs ≠ [] ∧ markovDomainProd hrow xs = τ := by
  rw [idempotentUpset_markovRangeIdempotents_sdiff_eq hrow, Set.mem_sdiff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, and_comm]

theorem markovNormalForm_self_mem_idempotentDownset (hrow : HasNoZeroRows T)
    {s : List A} (hs : s ∈ markovLanguage T) (xs : List A) :
    markovNormalForm hrow s (subset_markovLanguageWithOne T hs) xs s
      (subset_markovLanguageWithOne T hs) ∈
        idempotentDownset (markovRangeIdempotents hrow) := by
  rw [mem_idempotentDownset_iff]
  refine ⟨markovNormalForm_self_mem_idempotents hrow s (subset_markovLanguageWithOne T hs) xs, ?_⟩
  have hs_ne : s ≠ [] := ne_nil_of_mem_markovLanguage hs
  let a : A := s.head hs_ne
  refine ⟨markovRangeIdempotent hrow a, (mem_markovRangeIdempotents_iff hrow).mpr ⟨a, rfl⟩, ?_⟩
  have hle1 : NaturalLE
      (markovNormalForm hrow s (subset_markovLanguageWithOne T hs) xs s
        (subset_markovLanguageWithOne T hs))
      (markovTheta s hs * star (markovTheta s hs)) := by
    rw [markovNormalForm_of_mem_of_mem hrow hs (subset_markovLanguageWithOne T hs) xs hs
      (subset_markovLanguageWithOne T hs)]
    exact naturalLE_conj_star_right (markovTheta s hs) (markovDomainProd_mem_idempotents hrow xs)
  refine hle1.trans ?_
  rw [InverseSubsemigroup.naturalLE_subtype_iff, markovTheta_mul_star_self hs,
    coe_markovRangeIdempotent hrow a, naturalLE_leftPartialId_iff]
  rintro y ⟨u, hu, hyu⟩
  have hy_mem := languageEquivNonzero_symm_mem y
  rcases List.exists_cons_of_ne_nil hs_ne with ⟨b, s', hs_eq⟩
  have hb : b = a := by simp [a, hs_eq]
  subst hb; rw [hs_eq, List.cons_append] at hyu
  have hs'u_ne : s' ++ u ≠ [] :=
    List.append_ne_nil_of_right_ne_nil s' (ne_nil_of_mem_markovLanguage hu)
  have hmem : [a] ++ (s' ++ u) ∈ markovLanguage T := by
    rw [List.singleton_append, ← hyu]; exact hy_mem
  exact ⟨s' ++ u, right_mem_markovLanguage_of_append hs'u_ne hmem, hyu⟩

/-- **Proposition 3.4, second assertion (``, lines 225–226)**:
for a nonempty alphabet $A$,
$\mathcal{O}^{\downarrow} = \{\theta_s \theta_{x_1}^{-1} \theta_{x_1} \cdots
\theta_{x_n}^{-1} \theta_{x_n} \theta_s^{-1} : x_i \in A,\, s \neq 1\} \cup \{0\}$. -/
theorem idempotentDownset_markovRangeIdempotents_eq [Nonempty A] (hrow : HasNoZeroRows T) :
    idempotentDownset (markovRangeIdempotents hrow) =
      {τ : MarkovInverseHull T |
        ∃ (s : List A) (hs : s ∈ markovLanguage T) (xs : List A),
          xs ≠ [] ∧ markovNormalForm hrow s (subset_markovLanguageWithOne T hs) xs s
            (subset_markovLanguageWithOne T hs) = τ} ∪ {0} := by
  ext τ; rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hτ ↦ ?_, fun hτ ↦ ?_⟩
  · by_cases hτ0 : τ = 0
    · exact Or.inr hτ0
    · have hτ_down := mem_idempotentDownset_iff.mp hτ
      obtain ⟨s, hs, xs, hxs, hEq⟩ :=
        exists_idempotent_markovNormalForm_of_ne_zero hrow hτ_down.1 hτ0
      by_cases hs0 : s = []
      · subst hs0; rw [markovNormalForm_nil_nil] at hEq
        have hup : τ ∈ idempotentUpset (markovRangeIdempotents hrow) \
            markovRangeIdempotents hrow :=
          (mem_idempotentUpset_markovRangeIdempotents_sdiff_iff hrow).mpr ⟨hτ0, xs, hxs, hEq.symm⟩
        have hdisj := (isMutuallyOrthogonal_markovRangeIdempotents
          hrow).disjoint_upset_sdiff_downset
          (markovRangeIdempotents_subset_idempotents hrow)
          (fun _ he ↦ ne_zero_of_mem_markovRangeIdempotents hrow he)
        exact (Set.disjoint_left.mp hdisj hup hτ).elim
      · exact Or.inl ⟨s, mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0, xs, hxs, hEq.symm⟩
  · rcases hτ with ⟨s, hs, xs, _, rfl⟩ | rfl
    · exact markovNormalForm_self_mem_idempotentDownset hrow hs xs
    · obtain ⟨a⟩ := ‹Nonempty A›
      exact mem_idempotentDownset_iff.mpr ⟨zero_mem_idempotents,
        markovRangeIdempotent hrow a, (mem_markovRangeIdempotents_iff hrow).mpr ⟨a, rfl⟩,
        naturalLE_zero_left _⟩

/-- **First observation following Proposition 3.4 (nonzero case, line 247)**:
every nonzero idempotent of $H(S_T)$ is comparable to some element of $\mathcal{O}$. -/
theorem comparable_markovRangeIdempotents_of_mem_idempotents_of_ne_zero (hrow : HasNoZeroRows T)
    {τ : MarkovInverseHull T} (hτ_idem : τ ∈ idempotents (MarkovInverseHull T)) (hτ : τ ≠ 0) :
    ∃ e ∈ markovRangeIdempotents hrow, NaturalLE τ e ∨ NaturalLE e τ := by
  obtain ⟨s, hs, xs, hxs, hEq⟩ :=
    exists_idempotent_markovNormalForm_of_ne_zero hrow hτ_idem hτ
  by_cases hs0 : s = []
  · subst hs0; rw [markovNormalForm_nil_nil] at hEq
    have hup : τ ∈ idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow :=
      (mem_idempotentUpset_markovRangeIdempotents_sdiff_iff hrow).mpr ⟨hτ, xs, hxs, hEq.symm⟩
    rcases (mem_idempotentUpset_iff.mp hup.1).2 with ⟨e, he, hle⟩; exact ⟨e, he, Or.inr hle⟩
  · have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
    have hdown : τ ∈ idempotentDownset (markovRangeIdempotents hrow) :=
      hEq ▸ markovNormalForm_self_mem_idempotentDownset hrow hs' xs
    rcases (mem_idempotentDownset_iff.mp hdown).2 with ⟨e, he, hle⟩; exact ⟨e, he, Or.inl hle⟩

/-- **First observation following Proposition 3.4 (line 247)**:
for a nonempty alphabet $A$, every idempotent of $H(S_T)$ is comparable to some element of
$\mathcal{O}$. -/
theorem comparable_markovRangeIdempotents_of_mem_idempotents [Nonempty A]
    (hrow : HasNoZeroRows T) {τ : MarkovInverseHull T}
    (hτ_idem : τ ∈ idempotents (MarkovInverseHull T)) :
    ∃ e ∈ markovRangeIdempotents hrow, NaturalLE τ e ∨ NaturalLE e τ := by
  by_cases hτ : τ = 0
  · subst hτ; obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨markovRangeIdempotent hrow a, (mem_markovRangeIdempotents_iff hrow).mpr ⟨a, rfl⟩,
      Or.inl (naturalLE_zero_left _)⟩
  · exact comparable_markovRangeIdempotents_of_mem_idempotents_of_ne_zero hrow hτ_idem hτ

/-- **Second observation following Proposition 3.4 (line 247)**:
$(\mathcal{O}^{\uparrow} - \mathcal{O}) \cup \{0\}$ is closed under multiplication. -/
theorem mul_mem_insert_zero_upset_sdiff_markovRangeIdempotents (hrow : HasNoZeroRows T)
    {α β : MarkovInverseHull T}
    (hα : α ∈ insert (0 : MarkovInverseHull T)
      (idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow))
    (hβ : β ∈ insert (0 : MarkovInverseHull T)
      (idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow)) :
    α * β ∈ insert (0 : MarkovInverseHull T)
      (idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow) := by
  rcases hα with rfl | hα
  · rw [zero_mul]; exact Set.mem_insert 0 _
  · rcases hβ with rfl | hβ
    · rw [mul_zero]; exact Set.mem_insert 0 _
    · rw [mem_idempotentUpset_markovRangeIdempotents_sdiff_iff hrow] at hα hβ
      rcases hα with ⟨_, xs, hxs, rfl⟩; rcases hβ with ⟨_, ys, hys, rfl⟩
      rw [← markovDomainProd_append hrow hxs hys]
      by_cases h0 : markovDomainProd hrow (xs ++ ys) = 0
      · rw [h0]; exact Set.mem_insert 0 _
      · refine Or.inr ((mem_idempotentUpset_markovRangeIdempotents_sdiff_iff hrow).mpr
          ⟨h0, xs ++ ys, List.append_ne_nil_of_left_ne_nil hxs ys, rfl⟩)

private lemma markovDomainProd_mul_markovRangeIdempotent_mem_insert_zero
    (hrow : HasNoZeroRows T) {xs : List A} (hxs : xs ≠ []) (a : A) :
    markovDomainProd hrow xs * markovRangeIdempotent hrow a ∈
      insert (0 : MarkovInverseHull T) (idempotentUpset (markovRangeIdempotents hrow)) := by
  have ha : [a] ∈ markovLanguage T := singleton_mem_markovLanguage hrow a
  have hEq : markovRangeIdempotent hrow a = markovTheta [a] ha * star (markovTheta [a] ha) := by
    rw [markovRangeIdempotent_def, markovLetterTheta_def]
  rw [hEq, ← mul_assoc]
  by_cases hall : ∀ c ∈ xs, (c :: [a]) ∈ markovLanguage T
  · rw [markovDomainProd_mul_markovTheta_of_forall_mem hrow hxs ha hall, ← hEq]
    exact Or.inr (subset_idempotentUpset (markovRangeIdempotents_subset_idempotents hrow)
      ((mem_markovRangeIdempotents_iff hrow).mpr ⟨a, rfl⟩))
  · push Not at hall
    rw [markovDomainProd_mul_markovTheta_of_exists_notMem hrow hxs ha hall, zero_mul]
    exact Set.mem_insert 0 _

/-- **Third observation following Proposition 3.4 (line 247)**:
$\mathcal{O}^{\uparrow} \cup \{0\}$ is closed under multiplication. -/
theorem mul_mem_insert_zero_upset_markovRangeIdempotents (hrow : HasNoZeroRows T)
    {α β : MarkovInverseHull T}
    (hα : α ∈ insert (0 : MarkovInverseHull T) (idempotentUpset (markovRangeIdempotents hrow)))
    (hβ : β ∈ insert (0 : MarkovInverseHull T) (idempotentUpset (markovRangeIdempotents hrow))) :
    α * β ∈ insert (0 : MarkovInverseHull T) (idempotentUpset (markovRangeIdempotents hrow)) := by
  rcases hα with rfl | hα; · rw [zero_mul]; exact Set.mem_insert 0 _
  rcases hβ with rfl | hβ; · rw [mul_zero]; exact Set.mem_insert 0 _
  by_cases hαO : α ∈ markovRangeIdempotents hrow
  · rcases (mem_markovRangeIdempotents_iff hrow).mp hαO with ⟨a, rfl⟩
    by_cases hβO : β ∈ markovRangeIdempotents hrow
    · rcases (mem_markovRangeIdempotents_iff hrow).mp hβO with ⟨b, rfl⟩
      by_cases hab : a = b
      · subst hab; rw [mem_idempotents_iff.mp (markovRangeIdempotent_mem_idempotents hrow a)]
        exact Or.inr hα
      · rw [markovRangeIdempotent_mul_markovRangeIdempotent_of_ne hrow hab]
        exact Set.mem_insert 0 _
    · have hβ' : β ∈ idempotentUpset (markovRangeIdempotents hrow) \
          markovRangeIdempotents hrow := ⟨hβ, hβO⟩
      rcases (mem_idempotentUpset_markovRangeIdempotents_sdiff_iff hrow).mp hβ' with
        ⟨_, ys, hys, rfl⟩
      rw [InverseSemigroup.comm_of_idempotent
        (mem_idempotents_iff.mp (markovRangeIdempotent_mem_idempotents hrow a))
        (mem_idempotents_iff.mp (markovDomainProd_mem_idempotents hrow ys))]
      exact markovDomainProd_mul_markovRangeIdempotent_mem_insert_zero hrow hys a
  · by_cases hβO : β ∈ markovRangeIdempotents hrow
    · rcases (mem_markovRangeIdempotents_iff hrow).mp hβO with ⟨b, rfl⟩
      have hα' : α ∈ idempotentUpset (markovRangeIdempotents hrow) \
          markovRangeIdempotents hrow := ⟨hα, hαO⟩
      rcases (mem_idempotentUpset_markovRangeIdempotents_sdiff_iff hrow).mp hα' with
        ⟨_, xs, hxs, rfl⟩
      exact markovDomainProd_mul_markovRangeIdempotent_mem_insert_zero hrow hxs b
    · rcases mul_mem_insert_zero_upset_sdiff_markovRangeIdempotents hrow
        (Or.inr ⟨hα, hαO⟩) (Or.inr ⟨hβ, hβO⟩) with h0 | ⟨hup, _⟩
      · exact Or.inl h0
      · exact Or.inr hup

/-! ### 6. Proposition 3.5: Uniqueness in $\mathcal{O}^{\uparrow} - \mathcal{O}$ from
$\mathcal{O} \cap \alpha^{\downarrow}$ -/

private lemma mem_dom_unop_iff_markovRangeIdempotent_head_mem_inter_principalDownset
    (hrow : HasNoZeroRows T) {α : MarkovInverseHull T}
    (hα : α ∈ idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow)
    (y : NonzeroElem (MarkovSemigroup T)) :
    y ∈ (α : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom ↔
      markovRangeIdempotent hrow
        ((MarkovSemigroup.languageEquivNonzero.symm y : List A).head
          (languageEquivNonzero_symm_ne_nil y)) ∈
        markovRangeIdempotents hrow ∩ principalDownset α := by
  rcases (mem_idempotentUpset_markovRangeIdempotents_sdiff_iff hrow).mp hα with ⟨_, xs, hxs, rfl⟩
  let yw : List A := (MarkovSemigroup.languageEquivNonzero.symm y : List A)
  have hyw : yw ∈ markovLanguage T := languageEquivNonzero_symm_mem y
  let a : A := yw.head (ne_nil_of_mem_markovLanguage hyw)
  rw [dom_unop_markovDomainProd_of_ne_nil hrow hxs, Set.mem_ofPred_eq, Set.mem_inter_iff,
    mem_principalDownset_iff, naturalLE_markovRangeIdempotent_markovDomainProd_iff hrow a hxs]
  have hmemO : markovRangeIdempotent hrow a ∈ markovRangeIdempotents hrow :=
    (mem_markovRangeIdempotents_iff hrow).mpr ⟨a, rfl⟩
  have hidem : markovRangeIdempotent hrow a ∈ idempotents (MarkovInverseHull T) :=
    markovRangeIdempotent_mem_idempotents hrow a
  refine ⟨fun h ↦ ⟨hmemO, hidem, fun c hc ↦ ?_⟩, fun ⟨_, _, h⟩ c hc ↦ ?_⟩
  · exact (cons_mem_markovLanguage_iff_pair_head hrow c hyw).mp (h c hc)
  · exact (cons_mem_markovLanguage_iff_pair_head hrow c hyw).mpr (h c hc)

/-- **Proposition 3.5 (lines 251–260)**:
for $\alpha, \beta \in \mathcal{O}^{\uparrow} - \mathcal{O}$, if
$\mathcal{O} \cap \alpha^{\downarrow} = \mathcal{O} \cap \beta^{\downarrow}$, then
$\alpha = \beta$. -/
theorem eq_of_markovRangeIdempotents_inter_principalDownset_eq (hrow : HasNoZeroRows T)
    {α β : MarkovInverseHull T}
    (hα : α ∈ idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow)
    (hβ : β ∈ idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow)
    (hinter : markovRangeIdempotents hrow ∩ principalDownset α =
      markovRangeIdempotents hrow ∩ principalDownset β) :
    α = β := by
  have hα_idem : (α : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ) ∈
      idempotents (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ :=
    (InverseSubsemigroup.mem_idempotents_subtype_iff _).mp (mem_idempotentUpset_iff.mp hα.1).1
  have hβ_idem : (β : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ) ∈
      idempotents (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ :=
    (InverseSubsemigroup.mem_idempotents_subtype_iff _).mp (mem_idempotentUpset_iff.mp hβ.1).1
  rw [mem_idempotents_op_iff_eq_leftPartialId] at hα_idem hβ_idem
  apply Subtype.ext; rw [hα_idem, hβ_idem, leftPartialId_inj]; ext y
  rw [mem_dom_unop_iff_markovRangeIdempotent_head_mem_inter_principalDownset hrow hα y, hinter,
    ← mem_dom_unop_iff_markovRangeIdempotent_head_mem_inter_principalDownset hrow hβ y]

/-! ### 7. Proposition 3.6: $\mathcal{D}$-Classes of $\mathcal{O}$ and
$\mathcal{O}^{\uparrow} - \mathcal{O}$ -/

/-- **Proposition 3.6, first assertion (``, lines 264–267)**:
for $\alpha, \beta \in \mathcal{O}^{\uparrow} - \mathcal{O}$, if
$\alpha \mathrel{\mathcal{D}} \beta$, then $\alpha = \beta$. -/
theorem eq_of_greenD_of_mem_upset_sdiff_markovRangeIdempotents (hrow : HasNoZeroRows T)
    {α β : MarkovInverseHull T}
    (hα : α ∈ idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow)
    (hβ : β ∈ idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow)
    (hD : GreenD α β) : α = β := by
  have hα_idem : IsIdempotentElem α :=
    mem_idempotents_iff_isIdempotentElem.mp (mem_idempotentUpset_iff.mp hα.1).1
  have hβ_idem : IsIdempotentElem β :=
    mem_idempotents_iff_isIdempotentElem.mp (mem_idempotentUpset_iff.mp hβ.1).1
  obtain ⟨γ, hR, hL⟩ := (greenD_idempotents_iff hα_idem hβ_idem).mp hD
  have hγ_ne : γ ≠ 0 := by
    rintro rfl; rw [zero_mul] at hR
    exact ((mem_idempotentUpset_markovRangeIdempotents_sdiff_iff hrow).mp hα).1 hR.symm
  obtain ⟨s, hs, xs, hxs, w, hw, rfl⟩ := exists_markovNormalForm_of_ne_zero hrow hγ_ne
  rw [markovNormalForm_mul_star_self hrow s hs hxs w hw] at hR
  rw [star_markovNormalForm_mul_self hrow s hs hxs w hw] at hL
  have hs0 : s = [] := eq_nil_of_markovNormalForm_mem_upset_sdiff hrow hs (hR.symm ▸ hα)
  have hw0 : w = [] := eq_nil_of_markovNormalForm_mem_upset_sdiff hrow hw (hL.symm ▸ hβ)
  subst hs0 hw0; rw [wordLastList_nil, List.nil_append, markovNormalForm_nil_nil] at hR hL
  exact hR.symm.trans hL

theorem markovDomainIdempotent_mem_upset_sdiff (hrow : HasNoZeroRows T) (a : A) :
    markovDomainIdempotent hrow a ∈
      idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow := by
  rw [mem_idempotentUpset_markovRangeIdempotents_sdiff_iff hrow]
  exact ⟨markovDomainIdempotent_ne_zero hrow a, [a], List.cons_ne_nil a [],
    markovDomainProd_singleton hrow a⟩

theorem greenD_markovRangeIdempotent_markovDomainIdempotent (hrow : HasNoZeroRows T) (a : A) :
    GreenD (markovRangeIdempotent hrow a) (markovDomainIdempotent hrow a) := by
  rw [greenD_idempotents_iff
    (mem_idempotents_iff_isIdempotentElem.mp (markovRangeIdempotent_mem_idempotents hrow a))
    (mem_idempotents_iff_isIdempotentElem.mp (markovDomainIdempotent_mem_idempotents hrow a))]
  exact ⟨markovLetterTheta hrow a, (markovRangeIdempotent_def hrow a).symm,
    (markovDomainIdempotent_def hrow a).symm⟩

/-- **Proposition 3.6, second assertion (``, lines 264–269)**:
for each $e \in \mathcal{O}$, there exists a unique $\alpha \in \mathcal{O}^{\uparrow} -
\mathcal{O}$ such that $e \mathrel{\mathcal{D}} \alpha$. -/
theorem existsUnique_mem_upset_sdiff_greenD_markovRangeIdempotent (hrow : HasNoZeroRows T)
    {e : MarkovInverseHull T} (he : e ∈ markovRangeIdempotents hrow) :
    ∃! α : MarkovInverseHull T,
      α ∈ idempotentUpset (markovRangeIdempotents hrow) \ markovRangeIdempotents hrow ∧
      GreenD e α := by
  rcases (mem_markovRangeIdempotents_iff hrow).mp he with ⟨a, rfl⟩
  refine ⟨markovDomainIdempotent hrow a,
    ⟨markovDomainIdempotent_mem_upset_sdiff hrow a,
      greenD_markovRangeIdempotent_markovDomainIdempotent hrow a⟩,
    fun α ⟨hα, hD⟩ ↦ eq_of_greenD_of_mem_upset_sdiff_markovRangeIdempotents hrow hα
      (markovDomainIdempotent_mem_upset_sdiff hrow a)
      (hD.symm.trans (greenD_markovRangeIdempotent_markovDomainIdempotent hrow a))⟩

/-! ### 8. Proposition 3.7: Combinatoriality of $H(S_T)$ -/

private lemma append_singleton_head_mem_markovLanguage (hrow : HasNoZeroRows T)
    {s : List A} (hs : s ∈ markovLanguageWithOne T) {u : List A} (hu : u ∈ markovLanguage T)
    (hsu : s ++ u ∈ markovLanguage T) :
    s ++ [u.head (ne_nil_of_mem_markovLanguage hu)] ∈ markovLanguage T := by
  have hu_ne : u ≠ [] := ne_nil_of_mem_markovLanguage hu; let a : A := u.head hu_ne
  by_cases hs0 : s = []; · subst hs0; exact singleton_mem_markovLanguage hrow a
  have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
  have hT : T (s.getLast hs0) a = 1 := ((append_mem_markovLanguage_iff hrow hs0 hu_ne).mp hsu).2.2
  exact (append_mem_markovLanguage_iff hrow hs0 (List.cons_ne_nil a [])).mpr
    ⟨hs', singleton_mem_markovLanguage hrow a, hT⟩

/-- **Proposition 3.7 (Combinatoriality of $H(S_T)$, lines 271–280)**:
under `HasNoZeroRows T`, the inverse hull $H(S_T)$ is combinatorial. -/
theorem isCombinatorial_markovInverseHull (hrow : HasNoZeroRows T) :
    IsCombinatorial (MarkovInverseHull T) := by
  rw [isCombinatorial_iff_forall_star_mul_self_eq]; intro γ hEq
  by_cases hγ : γ = 0; · subst hγ; exact zero_mem_idempotents
  obtain ⟨s, hs, xs, hxs, w, hw, rfl⟩ := exists_markovNormalForm_of_ne_zero hrow hγ
  have hdom_ne : (markovNormalForm hrow s hs xs w hw :
      (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom.Nonempty := by
    rw [← ne_zero_iff_dom_unop_nonempty, ← coe_zero_zeroInverseHull, Ne, ← Subtype.ext_iff]
    exact hγ
  rcases hdom_ne with ⟨x₀, hx₀⟩
  rw [dom_unop_markovNormalForm hrow s hs hxs w hw, Set.mem_ofPred_eq] at hx₀
  rcases hx₀ with ⟨u₀, hu₀, hxu₀, hsu₀, hxs_u₀⟩
  have hwu₀ : w ++ u₀ ∈ markovLanguage T := hxu₀ ▸ languageEquivNonzero_symm_mem x₀
  let a : A := u₀.head (ne_nil_of_mem_markovLanguage hu₀)
  have ha_mem : [a] ∈ markovLanguage T := singleton_mem_markovLanguage hrow a
  have hwa_mem := append_singleton_head_mem_markovLanguage hrow hw hu₀ hwu₀
  have hsa_mem := append_singleton_head_mem_markovLanguage hrow hs hu₀ hsu₀
  have hxs_a : ∀ c ∈ xs, (c :: [a]) ∈ markovLanguage T := fun c hc ↦
    (cons_mem_markovLanguage_iff_pair_head hrow c hu₀).mp (hxs_u₀ c hc)
  have hxs_sLast_a : ∀ c ∈ wordLastList s ++ xs, (c :: [a]) ∈ markovLanguage T := by
    intro c hc; rcases List.mem_append.mp hc with hc | hc
    · exact (append_mem_markovLanguage_iff_wordLastList hrow hs ha_mem).mp hsa_mem c hc
    · exact hxs_a c hc
  have hxs_wLast_a : ∀ c ∈ wordLastList w ++ xs, (c :: [a]) ∈ markovLanguage T := by
    intro c hc; rcases List.mem_append.mp hc with hc | hc
    · exact (append_mem_markovLanguage_iff_wordLastList hrow hw ha_mem).mp hwa_mem c hc
    · exact hxs_a c hc
  have hxs_s : wordLastList s ++ xs ≠ [] := List.append_ne_nil_of_right_ne_nil _ hxs
  have hxs_w : wordLastList w ++ xs ≠ [] := List.append_ne_nil_of_right_ne_nil _ hxs
  have hdom_eq : (markovNormalForm hrow w hw (wordLastList s ++ xs) w hw :
      (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom =
    (markovNormalForm hrow s hs (wordLastList w ++ xs) s hs :
      (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom := by
    rw [← star_markovNormalForm_mul_self hrow s hs hxs w hw,
      ← markovNormalForm_mul_star_self hrow s hs hxs w hw, hEq]
  have hwa_in : MarkovSemigroup.languageEquivNonzero ⟨w ++ [a], hwa_mem⟩ ∈
      (markovNormalForm hrow w hw (wordLastList s ++ xs) w hw :
        (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom := by
    rw [dom_unop_markovNormalForm hrow w hw hxs_s w hw, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply]; exact ⟨[a], ha_mem, rfl, hwa_mem, hxs_sLast_a⟩
  rw [hdom_eq, dom_unop_markovNormalForm hrow s hs hxs_w s hs, Set.mem_ofPred_eq,
    Equiv.symm_apply_apply] at hwa_in; rcases hwa_in with ⟨v₁, hv₁, hwa_eq, _, _⟩
  have hsa_in : MarkovSemigroup.languageEquivNonzero ⟨s ++ [a], hsa_mem⟩ ∈
      (markovNormalForm hrow s hs (wordLastList w ++ xs) s hs :
        (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom := by
    rw [dom_unop_markovNormalForm hrow s hs hxs_w s hs, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply]; exact ⟨[a], ha_mem, rfl, hsa_mem, hxs_wLast_a⟩
  rw [← hdom_eq, dom_unop_markovNormalForm hrow w hw hxs_s w hw, Set.mem_ofPred_eq,
    Equiv.symm_apply_apply] at hsa_in; rcases hsa_in with ⟨u₁, hu₁, hsa_eq, _, _⟩
  have hv₁_pos : 0 < v₁.length := List.length_pos_of_ne_nil (ne_nil_of_mem_markovLanguage hv₁)
  have hu₁_pos : 0 < u₁.length := List.length_pos_of_ne_nil (ne_nil_of_mem_markovLanguage hu₁)
  have hlen1 := congrArg List.length hwa_eq; have hlen2 := congrArg List.length hsa_eq
  simp only [List.length_append, List.length_singleton] at hlen1 hlen2
  have hlen_eq : s.length = w.length := by omega
  have hsw : s = w := (List.append_inj hwa_eq.symm hlen_eq).1
  subst hsw; exact markovNormalForm_self_mem_idempotents hrow s hs xs

end Papers.arxiv_2102_13612
