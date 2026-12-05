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

public import Papers.arxiv_2102_13612.Isomorphism

/-!
# Finite-Alphabet Theorem 4.10 and Infinite-Alphabet Counterexample (`Markov.tex:144, 499`)

This module formalizes the finite-alphabet version of Theorem 4.10 and constructs an explicit
infinite-alphabet counterexample (under standard Lean axioms) for Beaupré, Dickson, Milan, and
Sum, *On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):

- Under the Section 3 standing assumption that $A$ is finite (`Markov.tex:144`), Theorem 4.10
  (`nonempty_mulEquiv_finite_markovInverseHull_iff`) additionally requires $\mathcal{O}$ to be
  finite.
- The inverse hull of the full shift on $\mathbb{N}$ (`natFullMatrix`) satisfies (1)–(3) of
  Theorem 4.10, yet its maximum idempotent has infinitely many nonzero coatoms, whereas in
  `MarkovInverseHull T` for any finite alphabet $A$ with `HasNoZeroRows T`, every nonzero
  coatom of a maximum idempotent belongs to the finite set
  `idempotentUpset (markovRangeIdempotents hrow)` (`infiniteAlphabetCounterexample`).
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

/-! ### Finite-Alphabet Theorem 4.10 and Infinite-Alphabet Counterexample -/

section FiniteAlphabetCharacterization

universe u

/-- **Finite-alphabet version of Theorem 4.10 (`Markov.tex:144, 499`)**: An inverse semigroup with
zero $H$ is isomorphic to the inverse hull of a Markov subshift over a *finite* nonempty alphabet
$A$ with a $0$-$1$ transition matrix $T$ having no zero rows if and only if $H$ is combinatorial
and admits a *finite* set $\mathcal{O}$ of nonzero idempotents satisfying (O1)–(O5) whose language
generates $H$. -/
theorem nonempty_mulEquiv_finite_markovInverseHull_iff {H : Type u} [InverseSemigroupWithZero H] :
    (∃ (A : Type u) (_ : Nonempty A) (_ : Finite A) (T : Matrix A A ℕ),
      T.IsZeroOne ∧ HasNoZeroRows T ∧ Nonempty (H ≃* MarkovInverseHull T)) ↔
    IsCombinatorial H ∧
      ∃ O : Set H, O.Finite ∧ IsMarkovIdempotentSet O ∧ GeneratesWithZero (hullLanguage O) := by
  refine ⟨fun ⟨A, _, _, T, _, hrow, ⟨f⟩⟩ ↦ ?_, fun ⟨hcomb, O, hfin, hO, hgen⟩ ↦ ?_⟩
  · have hfinO : (markovRangeIdempotents hrow).Finite := by
      rw [markovRangeIdempotents_def]; exact Set.finite_range _
    refine ⟨isCombinatorial_of_mulEquiv f (isCombinatorial_markovInverseHull hrow),
      f ⁻¹' markovRangeIdempotents hrow, hfinO.preimage f.injective.injOn,
      isMarkovIdempotentSet_preimage_of_mulEquiv f
        (isMarkovIdempotentSet_markovRangeIdempotents hrow),
      ?_⟩
    rw [map_hullLanguage_eq]
    exact generatesWithZero_preimage_of_mulEquiv f
      (generatesWithZero_hullLanguage_markovRangeIdempotents hrow)
  · obtain ⟨e, he⟩ := hO.nonempty
    rw [eq_mul_star_image_hullAlphabet hcomb hO hgen] at he; rcases he with ⟨a, ha, _⟩
    have hfinA : Finite (hullAlphabet O) := by
      have hset : (hullAlphabet O).Finite := by
        have hsub : hullAlphabet O ⊆ (fun x : H ↦ x * star x) ⁻¹' O :=
          fun x hx ↦ (mem_hullAlphabet_iff.mp hx).2
        have hfin_img : ((fun x : H ↦ x * star x) '' hullAlphabet O).Finite :=
          hfin.subset (Set.image_subset_iff.mpr hsub)
        exact Set.Finite.of_finite_image hfin_img
          (fun _ hx _ hy h ↦ mul_star_injOn_hullAlphabet hcomb hO hx hy h)
      exact hset.to_subtype
    exact ⟨hullAlphabet O, ⟨⟨a, ha⟩⟩, hfinA, recoveredMatrix O, isZeroOne_recoveredMatrix O,
      hasNoZeroRows_recoveredMatrix hcomb hO hgen,
      ⟨hullToMarkovInverseHullMulEquiv hcomb hO hgen⟩⟩

/-- The all-ones transition matrix on $\mathbb{N}$. -/
def natFullMatrix : Matrix ℕ ℕ ℕ := fun _ _ ↦ 1

theorem hasNoZeroRows_natFullMatrix : HasNoZeroRows natFullMatrix := by
  rw [hasNoZeroRows_iff]; exact fun _ ↦ ⟨0, rfl⟩

private lemma mem_markovLanguage_natFullMatrix_iff {w : List ℕ} :
    w ∈ markovLanguage natFullMatrix ↔ w ≠ [] := by
  rw [mem_markovLanguage_iff_isChain hasNoZeroRows_natFullMatrix]
  refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, ?_⟩⟩
  induction w with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · exact List.IsChain.singleton a
    · exact List.IsChain.cons_cons rfl (ih (List.cons_ne_nil b t))

private lemma dom_markovDomainIdempotent_natFullMatrix (a : ℕ) :
    (markovDomainIdempotent hasNoZeroRows_natFullMatrix a :
      (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ).unop.dom = Set.univ := by
  rw [markovDomainIdempotent_def, markovLetterTheta_def, star_markovTheta_mul_self]
  rw [dom_unop_leftPartialId]
  ext x; simp [mem_markovLanguage_natFullMatrix_iff]

private lemma markovDomainIdempotent_natFullMatrix_eq (a b : ℕ) :
    markovDomainIdempotent hasNoZeroRows_natFullMatrix a =
      markovDomainIdempotent hasNoZeroRows_natFullMatrix b := by
  have ha := (InverseSubsemigroup.mem_idempotents_subtype_iff _).mp
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_natFullMatrix a)
  have hb := (InverseSubsemigroup.mem_idempotents_subtype_iff _).mp
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_natFullMatrix b)
  rw [mem_idempotents_op_iff_eq_leftPartialId] at ha hb
  apply Subtype.ext
  rw [ha, hb, dom_markovDomainIdempotent_natFullMatrix a,
    dom_markovDomainIdempotent_natFullMatrix b]

private lemma markovDomainProd_natFullMatrix_eq {xs : List ℕ} (hxs : xs ≠ []) :
    markovDomainProd hasNoZeroRows_natFullMatrix xs =
      markovDomainIdempotent hasNoZeroRows_natFullMatrix 0 := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · rw [markovDomainProd_singleton, markovDomainIdempotent_natFullMatrix_eq a 0]
    · rw [markovDomainProd_cons_of_ne_nil hasNoZeroRows_natFullMatrix a (List.cons_ne_nil b t),
        ih (List.cons_ne_nil b t), markovDomainIdempotent_natFullMatrix_eq a 0,
        mem_idempotents_iff.mp
          (markovDomainIdempotent_mem_idempotents hasNoZeroRows_natFullMatrix 0)]

private lemma le_top_natFullMatrix {e : MarkovInverseHull natFullMatrix}
    (he : e ∈ idempotents (MarkovInverseHull natFullMatrix)) :
    NaturalLE e (markovDomainIdempotent hasNoZeroRows_natFullMatrix 0) := by
  have h1 := (InverseSubsemigroup.mem_idempotents_subtype_iff _).mp he
  have h2 := (InverseSubsemigroup.mem_idempotents_subtype_iff _).mp
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_natFullMatrix 0)
  rw [mem_idempotents_op_iff_eq_leftPartialId] at h1 h2
  rw [naturalLE_idempotent_iff_eq_mul he]; apply Subtype.ext
  change (e : (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ) =
    (markovDomainIdempotent hasNoZeroRows_natFullMatrix 0 : _) * (e : _)
  rw [h1, h2, dom_markovDomainIdempotent_natFullMatrix 0, leftPartialId_mul_leftPartialId,
    Set.univ_inter]

private lemma dom_markovRangeIdempotent_natFullMatrix (n : ℕ) :
    (markovRangeIdempotent hasNoZeroRows_natFullMatrix n :
      (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ).unop.dom =
      {x : NonzeroElem (MarkovSemigroup natFullMatrix) |
        ∃ u : List ℕ, u ≠ [] ∧
          (MarkovSemigroup.languageEquivNonzero.symm x : List ℕ) = n :: u} := by
  rw [markovRangeIdempotent_def, markovLetterTheta_def, markovTheta_mul_star_self]
  rw [dom_unop_leftPartialId]
  ext x; simp [mem_markovLanguage_natFullMatrix_iff]

private lemma isCoatom_markovRangeIdempotent_natFullMatrix (n : ℕ) :
    NaturalLT (markovRangeIdempotent hasNoZeroRows_natFullMatrix n)
      (markovDomainIdempotent hasNoZeroRows_natFullMatrix 0) ∧
    ∀ τ ∈ idempotents (MarkovInverseHull natFullMatrix),
      NaturalLE (markovRangeIdempotent hasNoZeroRows_natFullMatrix n) τ →
      τ = markovRangeIdempotent hasNoZeroRows_natFullMatrix n ∨
        τ = markovDomainIdempotent hasNoZeroRows_natFullMatrix 0 := by
  refine ⟨naturalLT_iff.mpr
    ⟨le_top_natFullMatrix (markovRangeIdempotent_mem_idempotents _ n), fun hEq ↦ ?_⟩,
    fun τ hτ hle ↦ ?_⟩
  · have hdom := congrArg
      (fun γ : MarkovInverseHull natFullMatrix ↦
        (γ : (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ).unop.dom) hEq
    rw [dom_markovRangeIdempotent_natFullMatrix, dom_markovDomainIdempotent_natFullMatrix] at hdom
    have hmem : MarkovSemigroup.languageEquivNonzero ⟨[n],
        mem_markovLanguage_natFullMatrix_iff.mpr (List.cons_ne_nil n [])⟩ ∈
      {x : NonzeroElem (MarkovSemigroup natFullMatrix) |
        ∃ u : List ℕ, u ≠ [] ∧
          (MarkovSemigroup.languageEquivNonzero.symm x : List ℕ) = n :: u} := by
      rw [hdom]; trivial
    rcases hmem with ⟨u, hu, heq⟩
    rw [Equiv.symm_apply_apply] at heq
    exact hu (List.cons.inj heq).2.symm
  · have hτ_ne : τ ≠ 0 := fun h0 ↦
      ne_zero_of_mem_markovRangeIdempotents hasNoZeroRows_natFullMatrix
        ((mem_markovRangeIdempotents_iff hasNoZeroRows_natFullMatrix).mpr ⟨n, rfl⟩)
        (naturalLE_zero_right_iff.mp (h0 ▸ hle))
    obtain ⟨s, hs, xs, hxs, rfl⟩ :=
      exists_idempotent_markovNormalForm_of_ne_zero hasNoZeroRows_natFullMatrix hτ hτ_ne
    by_cases hs0 : s = []
    · subst hs0; right
      rw [markovNormalForm_nil_nil, markovDomainProd_natFullMatrix_eq hxs]
    · left
      have hsL : s ∈ markovLanguage natFullMatrix :=
        (mem_markovLanguageWithOne_iff.mp hs).resolve_left hs0
      have hτ_eq : markovNormalForm hasNoZeroRows_natFullMatrix s hs xs s hs =
          markovTheta s hsL * star (markovTheta s hsL) := by
        rw [markovNormalForm_of_mem_of_mem hasNoZeroRows_natFullMatrix hsL hs xs hsL hs,
          markovDomainProd_natFullMatrix_eq hxs, ← markovDomainIdempotent_natFullMatrix_eq
            (s.getLast hs0) 0, ← star_markovTheta_mul_self_eq_markovDomainIdempotent_getLast
            hasNoZeroRows_natFullMatrix hsL, ← mul_assoc, InverseSemigroup.mul_star_mul_self]
      rw [hτ_eq] at hle ⊢
      let es : MarkovInverseHull natFullMatrix := markovTheta s hsL * star (markovTheta s hsL)
      have hsub : (markovRangeIdempotent hasNoZeroRows_natFullMatrix n :
          (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ).unop.dom ⊆
        (es : (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ).unop.dom := by
        have h1 := (InverseSubsemigroup.mem_idempotents_subtype_iff _).mp
          (markovRangeIdempotent_mem_idempotents hasNoZeroRows_natFullMatrix n)
        have h2 := (InverseSubsemigroup.mem_idempotents_subtype_iff _).mp
          (mul_star_self_mem_idempotents (markovTheta s hsL))
        rw [mem_idempotents_op_iff_eq_leftPartialId] at h1 h2
        have hmul := (naturalLE_idempotent_iff_eq_mul
          (markovRangeIdempotent_mem_idempotents hasNoZeroRows_natFullMatrix n)).mp hle
        have hval := congrArg Subtype.val hmul
        change (markovRangeIdempotent hasNoZeroRows_natFullMatrix n :
            (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ) =
          (es : (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ) *
            (markovRangeIdempotent hasNoZeroRows_natFullMatrix n : _) at hval
        rw [h1, h2, leftPartialId_mul_leftPartialId, leftPartialId_inj] at hval
        intro x hx; exact (hval ▸ hx).1
      have hdom_s : (es :
          (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ).unop.dom =
        {x : NonzeroElem (MarkovSemigroup natFullMatrix) |
          ∃ u : List ℕ, u ≠ [] ∧
            (MarkovSemigroup.languageEquivNonzero.symm x : List ℕ) = s ++ u} := by
        dsimp only [es]
        rw [markovTheta_mul_star_self, dom_unop_leftPartialId]
        ext x; simp [mem_markovLanguage_natFullMatrix_iff]
      rw [dom_markovRangeIdempotent_natFullMatrix, hdom_s] at hsub
      have h0 : ∃ u : List ℕ, u ≠ [] ∧ [n, 0] = s ++ u := by
        have hmem := hsub (a := MarkovSemigroup.languageEquivNonzero ⟨[n, 0],
          mem_markovLanguage_natFullMatrix_iff.mpr (List.cons_ne_nil _ _)⟩)
          ⟨[0], List.cons_ne_nil _ _, by rw [Equiv.symm_apply_apply]⟩
        simpa [Equiv.symm_apply_apply] using hmem
      have h1 : ∃ u : List ℕ, u ≠ [] ∧ [n, 1] = s ++ u := by
        have hmem := hsub (a := MarkovSemigroup.languageEquivNonzero ⟨[n, 1],
          mem_markovLanguage_natFullMatrix_iff.mpr (List.cons_ne_nil _ _)⟩)
          ⟨[1], List.cons_ne_nil _ _, by rw [Equiv.symm_apply_apply]⟩
        simpa [Equiv.symm_apply_apply] using hmem
      rcases h0 with ⟨u₀, hu₀, hs₀⟩; rcases h1 with ⟨u₁, hu₁, hs₁⟩
      have hlen : s.length = 1 := by
        have hl0 := congrArg List.length hs₀; simp only [List.length_append, List.length_cons,
          List.length_nil] at hl0
        have hu0_pos : 0 < u₀.length := List.length_pos_of_ne_nil hu₀
        have hs_pos : 0 < s.length := List.length_pos_of_ne_nil hs0
        omega
      rcases s with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact (hs0 rfl).elim
      · have han : a = n := by simpa using (congrArg List.head? hs₀).symm
        subst han
        rw [markovRangeIdempotent_def, markovLetterTheta_def]
      · simp at hlen

private lemma finite_idempotentUpset_markovRangeIdempotents {A : Type*} [Finite A]
    {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) :
    (idempotentUpset (markovRangeIdempotents hrow)).Finite := by
  have hO_fin : (markovRangeIdempotents hrow).Finite := by
    rw [markovRangeIdempotents_def]; exact Set.finite_range _
  have hsdiff_fin : (idempotentUpset (markovRangeIdempotents hrow) \
      markovRangeIdempotents hrow).Finite := by
    let F : MarkovInverseHull T → Set (markovRangeIdempotents hrow) :=
      fun α ↦ {e : markovRangeIdempotents hrow | e.1 ∈ principalDownset α}
    have hfin_pow : (Set.univ : Set (Set (markovRangeIdempotents hrow))).Finite := by
      have : Finite (markovRangeIdempotents hrow) := hO_fin.to_subtype
      exact Set.finite_univ
    refine Set.Finite.of_finite_image (f := F) (hfin_pow.subset (Set.subset_univ _)) ?_
    intro α hα β hβ hF
    refine eq_of_markovRangeIdempotents_inter_principalDownset_eq hrow hα hβ ?_
    ext e; simp only [Set.mem_inter_iff]
    refine ⟨fun ⟨heO, heα⟩ ↦ ⟨heO, ?_⟩, fun ⟨heO, heβ⟩ ↦ ⟨heO, ?_⟩⟩
    · have hmem : (⟨e, heO⟩ : markovRangeIdempotents hrow) ∈ F α := heα
      rw [hF] at hmem; exact hmem
    · have hmem : (⟨e, heO⟩ : markovRangeIdempotents hrow) ∈ F β := heβ
      rw [← hF] at hmem; exact hmem
  exact (hsdiff_fin.union hO_fin).subset fun x hx ↦ by
    by_cases hxO : x ∈ markovRangeIdempotents hrow
    · exact Or.inr hxO
    · exact Or.inl ⟨hx, hxO⟩

/-- **Infinite-alphabet counterexample (`Markov.tex:144, 499`)**: The inverse hull of the full shift
on $\mathbb{N}$ is combinatorial and satisfies (O1)–(O5) and generation, yet it is not isomorphic
to `MarkovInverseHull T` for any finite alphabet $A$ and matrix $T$ with no zero rows. -/
theorem infiniteAlphabetCounterexample :
    IsCombinatorial (MarkovInverseHull natFullMatrix) ∧
    (∃ O : Set (MarkovInverseHull natFullMatrix),
      IsMarkovIdempotentSet O ∧ GeneratesWithZero (hullLanguage O)) ∧
    ∀ (A : Type u) [Finite A] (T : Matrix A A ℕ), HasNoZeroRows T →
      ¬ Nonempty (MarkovInverseHull natFullMatrix ≃* MarkovInverseHull T) := by
  refine ⟨isCombinatorial_markovInverseHull hasNoZeroRows_natFullMatrix,
    ⟨markovRangeIdempotents hasNoZeroRows_natFullMatrix,
      isMarkovIdempotentSet_markovRangeIdempotents hasNoZeroRows_natFullMatrix,
      generatesWithZero_hullLanguage_markovRangeIdempotents hasNoZeroRows_natFullMatrix⟩,
    fun A _ T hrow ⟨f⟩ ↦ ?_⟩
  let m : MarkovInverseHull T := f (markovDomainIdempotent hasNoZeroRows_natFullMatrix 0)
  have hm_top : ∀ e ∈ idempotents (MarkovInverseHull T), NaturalLE e m := fun e he ↦ by
    have hpre : f.symm e ∈ idempotents (MarkovInverseHull natFullMatrix) :=
      (map_mem_idempotents_iff f).mp (by simpa using he)
    have hle := le_top_natFullMatrix hpre
    simpa [m] using (map_naturalLE_iff f).mpr hle
  have hmem_up : ∀ n : ℕ,
      f (markovRangeIdempotent hasNoZeroRows_natFullMatrix n) ∈
        idempotentUpset (markovRangeIdempotents hrow) := fun n ↦ by
    let c := f (markovRangeIdempotent hasNoZeroRows_natFullMatrix n)
    have hc_idem : c ∈ idempotents (MarkovInverseHull T) :=
      (map_mem_idempotents_iff f).mpr (markovRangeIdempotent_mem_idempotents _ n)
    have hc_ne : c ≠ 0 := fun h0 ↦
      ne_zero_of_mem_markovRangeIdempotents hasNoZeroRows_natFullMatrix
        ((mem_markovRangeIdempotents_iff _).mpr ⟨n, rfl⟩)
        (f.injective (h0.trans (map_zero_of_mulEquiv f).symm))
    obtain ⟨e, heO, hcmp⟩ :=
      comparable_markovRangeIdempotents_of_mem_idempotents_of_ne_zero hrow hc_idem hc_ne
    rcases hcmp with hce | hec
    · have hco := isCoatom_markovRangeIdempotent_natFullMatrix n
      have hpre_e : f.symm e ∈ idempotents (MarkovInverseHull natFullMatrix) :=
        (map_mem_idempotents_iff f).mp
          (by simpa using markovRangeIdempotents_subset_idempotents hrow heO)
      have hle_pre : NaturalLE (markovRangeIdempotent hasNoZeroRows_natFullMatrix n) (f.symm e) :=
        (map_naturalLE_iff f).mp (by simpa [c] using hce)
      rcases hco.2 (f.symm e) hpre_e hle_pre with heq | heq
      · have hce_eq : f (markovRangeIdempotent hasNoZeroRows_natFullMatrix n) = e := by
          have := congrArg f heq; simpa using this.symm
        exact hce_eq ▸ subset_idempotentUpset (markovRangeIdempotents_subset_idempotents hrow) heO
      · have hem : e = m := by have := congrArg f heq; simpa [m] using this
        rcases (mem_markovRangeIdempotents_iff hrow).mp heO with ⟨a, rfl⟩
        have hdom_le : NaturalLE (markovDomainIdempotent hrow a) (markovRangeIdempotent hrow a) :=
          hem ▸ hm_top _ (markovDomainIdempotent_mem_idempotents hrow a)
        have hdown :
            markovDomainIdempotent hrow a ∈ idempotentDownset (markovRangeIdempotents hrow) :=
          mem_idempotentDownset_iff.mpr ⟨markovDomainIdempotent_mem_idempotents hrow a,
            markovRangeIdempotent hrow a, (mem_markovRangeIdempotents_iff hrow).mpr ⟨a, rfl⟩,
            hdom_le⟩
        have hdisj :=
          (isMutuallyOrthogonal_markovRangeIdempotents hrow).disjoint_upset_sdiff_downset
            (markovRangeIdempotents_subset_idempotents hrow)
            (fun _ h ↦ ne_zero_of_mem_markovRangeIdempotents hrow h)
        exact (Set.disjoint_left.mp hdisj
          (markovDomainIdempotent_mem_upset_sdiff hrow a) hdown).elim
    · exact mem_idempotentUpset_iff.mpr ⟨hc_idem, e, heO, hec⟩
  have hinj :
      Function.Injective (fun n : ℕ ↦ f (markovRangeIdempotent hasNoZeroRows_natFullMatrix n)) :=
    fun i j hEq ↦ by
      have hdom := congrArg
        (fun γ : MarkovInverseHull natFullMatrix ↦
          (γ : (PartialPerm (NonzeroElem (MarkovSemigroup natFullMatrix)))ᵐᵒᵖ).unop.dom)
        (f.injective hEq)
      rw [dom_markovRangeIdempotent_natFullMatrix, dom_markovRangeIdempotent_natFullMatrix] at hdom
      have hmem : MarkovSemigroup.languageEquivNonzero ⟨[i, 0],
          mem_markovLanguage_natFullMatrix_iff.mpr (List.cons_ne_nil _ _)⟩ ∈
        {x : NonzeroElem (MarkovSemigroup natFullMatrix) |
          ∃ u : List ℕ, u ≠ [] ∧
            (MarkovSemigroup.languageEquivNonzero.symm x : List ℕ) = j :: u} := by
        rw [← hdom]; exact ⟨[0], List.cons_ne_nil _ _, by rw [Equiv.symm_apply_apply]⟩
      rcases hmem with ⟨u, _, hu⟩
      rw [Equiv.symm_apply_apply] at hu
      exact (List.cons.inj hu).1
  have hfin_nat :
      (Set.range (fun n : ℕ ↦ f (markovRangeIdempotent hasNoZeroRows_natFullMatrix n))).Finite :=
    (finite_idempotentUpset_markovRangeIdempotents hrow).subset (Set.range_subset_iff.mpr hmem_up)
  exact Set.infinite_range_of_injective hinj hfin_nat

end FiniteAlphabetCharacterization

end Papers.arxiv_2102_13612
