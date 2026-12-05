module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Comments on Sen's restricted
   preferences and rational choice", arXiv:2106.07646 (v1), https://arxiv.org/abs/2106.07646.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.MajorityTournament.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Guilbaud Voting Systems and Pairwise Collective Preferences

This module formalizes the framework of Guilbaud voting systems from Labib Haddad, *"Comments on
Sen's restricted preferences and rational choice"* (`arXiv:2106.07646v1`), Section "On Guilbaud's
voting systems", using canonical `Set`, `LinearOrder`, `Ultrafilter`, and `Digraph` carriers.

## Main declarations

- `Papers.arxiv_2106_07646.IsGuilbaudFamily`: self-duality (`C1`: $K \in \mathcal{E} \iff
  K^c \notin \mathcal{E}$) and monotonicity (`C2`: $K \in \mathcal{E} \land K \subseteq L
  \implies L \in \mathcal{E}$) for a family `E : Set (Set A)` of efficient coalitions.
- `Papers.arxiv_2106_07646.majorityFamily`,
  `Papers.arxiv_2106_07646.castingVoteMajorityFamily`,
  `Papers.arxiv_2106_07646.dictatorFamily`: odd-assembly majority, general finite majority with a
  casting vote (handling even-sized assemblies), and dictatorship families, plus ultrafilter
  realizability (`isGuilbaudFamily_ultrafilter`).
- `Papers.arxiv_2106_07646.prefDigraph`,
  `Papers.arxiv_2106_07646.collectivePref`: strict preference digraphs and pairwise collective
  aggregation under a voting family, proving `isTournament_collectivePref` and bridging odd
  majority aggregation to `Digraph.majorityAdj`.

## Source correspondence

- `main.tex`, Section "On Guilbaud's voting systems" (lines 110–140,
  250): `IsGuilbaudFamily`, `majorityFamily`, `castingVoteMajorityFamily`, `dictatorFamily`,
  `collectivePref`, `isTournament_collectivePref`.

## Formalization Notes

None in this section.
-/

namespace Papers.arxiv_2106_07646

public section

open Set

/-! ### 1. Guilbaud Voting Families (Conditions C1 and C2) -/

section GuilbaudFamilies

variable {A : Type*}

/-- A family `E : Set (Set A)` of efficient coalitions on an assembly `A` is a **Guilbaud voting
family** if it satisfies:
- `C1`: a coalition `K` is efficient if and only if its opposing coalition `Kᶜ` is not;
- `C2`: any coalition containing an efficient coalition is efficient. -/
def IsGuilbaudFamily (E : Set (Set A)) : Prop :=
  (∀ K : Set A, K ∈ E ↔ Kᶜ ∉ E) ∧ (∀ ⦃K L : Set A⦄, K ⊆ L → K ∈ E → L ∈ E)

/-- Definitional unfolding of `IsGuilbaudFamily`. -/
lemma isGuilbaudFamily_def (E : Set (Set A)) :
    IsGuilbaudFamily E =
      ((∀ K : Set A, K ∈ E ↔ Kᶜ ∉ E) ∧ (∀ ⦃K L : Set A⦄, K ⊆ L → K ∈ E → L ∈ E)) := by
  rfl

/-- Equivalence characterization of `IsGuilbaudFamily`. -/
@[simp, grind =]
theorem isGuilbaudFamily_iff {E : Set (Set A)} :
    IsGuilbaudFamily E ↔
      (∀ K : Set A, K ∈ E ↔ Kᶜ ∉ E) ∧ (∀ ⦃K L : Set A⦄, K ⊆ L → K ∈ E → L ∈ E) := by
  exact Iff.rfl

/-- Condition `C1`: a coalition is efficient iff its opposing coalition is not. -/
theorem IsGuilbaudFamily.compl_mem_iff_notMem {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    (K : Set A) : K ∈ E ↔ Kᶜ ∉ E :=
  hE.1 K

/-- Contrapositive form of `C1`: `Kᶜ ∈ E` iff `K ∉ E`. -/
theorem IsGuilbaudFamily.compl_mem_iff {E : Set (Set A)} (hE : IsGuilbaudFamily E) (K : Set A) :
    Kᶜ ∈ E ↔ K ∉ E := by
  have h := hE.compl_mem_iff_notMem Kᶜ
  rw [compl_compl] at h
  exact h

/-- Condition `C2`: monotonicity of efficient coalitions under superset inclusion. -/
theorem IsGuilbaudFamily.mem_of_subset {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    ⦃K L : Set A⦄ (hKL : K ⊆ L) (hK : K ∈ E) : L ∈ E :=
  hE.2 hKL hK

/-- Dichotomous decision property: for any complementary split `(K, Kᶜ)`, exactly one coalition is
efficient and outweighs the other. -/
theorem IsGuilbaudFamily.dichotomy {E : Set (Set A)} (hE : IsGuilbaudFamily E) (K : Set A) :
    (K ∈ E ∧ Kᶜ ∉ E) ∨ (Kᶜ ∈ E ∧ K ∉ E) := by
  by_cases hK : K ∈ E
  · exact .inl ⟨hK, (hE.compl_mem_iff_notMem K).mp hK⟩
  · exact .inr ⟨(hE.compl_mem_iff K).mpr hK, hK⟩

/-- In any Guilbaud voting family, the empty coalition is never efficient. -/
theorem IsGuilbaudFamily.empty_notMem {E : Set (Set A)} (hE : IsGuilbaudFamily E) :
    (∅ : Set A) ∉ E := by
  intro h0
  have huniv : (univ : Set A) ∈ E := hE.mem_of_subset (empty_subset univ) h0
  rw [← compl_empty] at huniv
  exact (hE.compl_mem_iff_notMem ∅).mp h0 huniv

/-- In any Guilbaud voting family, the entire assembly `Set.univ` is efficient. -/
theorem IsGuilbaudFamily.univ_mem {E : Set (Set A)} (hE : IsGuilbaudFamily E) :
    (univ : Set A) ∈ E := by
  rw [← compl_empty, hE.compl_mem_iff]
  exact hE.empty_notMem

/-- Any assembly admitting a Guilbaud voting family is nonempty. -/
theorem IsGuilbaudFamily.nonempty {E : Set (Set A)} (hE : IsGuilbaudFamily E) : Nonempty A := by
  by_contra hA
  have : IsEmpty A := not_nonempty_iff.mp hA
  have huniv : (univ : Set A) = ∅ := eq_empty_of_isEmpty univ
  exact hE.empty_notMem (huniv ▸ hE.univ_mem)

/-- Any two efficient coalitions in a Guilbaud voting family have nonempty intersection. -/
theorem IsGuilbaudFamily.inter_nonempty {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    {K L : Set A} (hK : K ∈ E) (hL : L ∈ E) : (K ∩ L).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hemp
  have hKc : Lᶜ ∈ E := hE.mem_of_subset hemp.subset_compl_right hK
  exact (hE.compl_mem_iff L).mp hKc hL

/-- Disjointness from an efficient coalition forces non-efficiency. -/
theorem IsGuilbaudFamily.notMem_of_disjoint {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    {K L : Set A} (hd : Disjoint K L) (hK : K ∈ E) : L ∉ E :=
  fun hL ↦ (hE.inter_nonempty hK hL).ne_empty hd.inter_eq

end GuilbaudFamilies

/-! ### 2. Majority, Casting-Vote Majority, Dictatorship, and Ultrafilters -/

section StandardExamples

/-- The strict majority family on a finite assembly `A`, consisting of coalitions strictly
larger than half of `A`. -/
noncomputable def majorityFamily (A : Type*) [Fintype A] : Set (Set A) :=
  {K : Set A | Fintype.card A < 2 * K.ncard}

/-- Definitional unfolding of `majorityFamily`. -/
lemma majorityFamily_def (A : Type*) [Fintype A] :
    majorityFamily A = {K : Set A | Fintype.card A < 2 * K.ncard} := by
  rfl

/-- Membership characterization for `majorityFamily`. -/
@[simp, grind =]
theorem mem_majorityFamily_iff {A : Type*} [Fintype A] {K : Set A} :
    K ∈ majorityFamily A ↔ Fintype.card A < 2 * K.ncard := by
  exact Iff.rfl

private lemma ncard_add_ncard_compl_eq {A : Type*} [Fintype A] (K : Set A) :
    K.ncard + Kᶜ.ncard = Fintype.card A := by
  rw [ncard_add_ncard_compl K (toFinite K), Nat.card_eq_fintype_card]

/-- Strict majority on a finite assembly of odd cardinality is a Guilbaud voting family. -/
theorem isGuilbaudFamily_majority_of_odd {A : Type*} [Fintype A] (hodd : Odd (Fintype.card A)) :
    IsGuilbaudFamily (majorityFamily A) := by
  refine ⟨fun K ↦ ?_, fun K L hKL hK ↦ ?_⟩
  · have hsum : K.ncard + Kᶜ.ncard = Fintype.card A := ncard_add_ncard_compl_eq K
    rcases hodd with ⟨m, hm⟩
    simp only [mem_majorityFamily_iff]
    omega
  · simp only [mem_majorityFamily_iff] at hK ⊢
    exact hK.trans_le (Nat.mul_le_mul_left 2 (ncard_le_ncard hKL (toFinite L)))

/-- Without a tie-breaking rule, strict majority fails `C1` on every nonempty finite assembly of
even cardinality. -/
theorem not_isGuilbaudFamily_majority_of_even {A : Type*} [Fintype A] (hne : Nonempty A)
    (heven : Even (Fintype.card A)) : ¬ IsGuilbaudFamily (majorityFamily A) := by
  classical
  intro hG
  rcases heven with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    have hcard : 0 < Fintype.card A := Fintype.card_pos
    omega
  have hm_le : m ≤ (Finset.univ : Finset A).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hm_le
  have hncard : (S : Set A).ncard = m := by
    rw [ncard_coe_finset, hScard]
  have hsum : (S : Set A).ncard + (S : Set A)ᶜ.ncard = Fintype.card A :=
    ncard_add_ncard_compl_eq (S : Set A)
  have hS_not : (S : Set A) ∉ majorityFamily A := by
    simp only [mem_majorityFamily_iff]
    omega
  have hSc_not : (S : Set A)ᶜ ∉ majorityFamily A := by
    simp only [mem_majorityFamily_iff]
    omega
  exact hS_not ((hG.compl_mem_iff_notMem (S : Set A)).mpr hSc_not)

/-- Majority with a casting vote by a distinguished voter `a₀ : A`: a coalition is efficient if
it has strictly more than half the assembly, or exactly half the assembly and contains `a₀`. -/
noncomputable def castingVoteMajorityFamily {A : Type*} [Fintype A] (a₀ : A) : Set (Set A) :=
  {K : Set A | Fintype.card A < 2 * K.ncard ∨ (2 * K.ncard = Fintype.card A ∧ a₀ ∈ K)}

/-- Definitional unfolding of `castingVoteMajorityFamily`. -/
lemma castingVoteMajorityFamily_def {A : Type*} [Fintype A] (a₀ : A) :
    castingVoteMajorityFamily a₀ =
      {K : Set A | Fintype.card A < 2 * K.ncard ∨ (2 * K.ncard = Fintype.card A ∧ a₀ ∈ K)} := by
  rfl

/-- Membership characterization for `castingVoteMajorityFamily`. -/
@[simp, grind =]
theorem mem_castingVoteMajorityFamily_iff {A : Type*} [Fintype A] {a₀ : A} {K : Set A} :
    K ∈ castingVoteMajorityFamily a₀ ↔
      Fintype.card A < 2 * K.ncard ∨ (2 * K.ncard = Fintype.card A ∧ a₀ ∈ K) := by
  exact Iff.rfl

/-- Majority with a casting vote `a₀ : A` is a Guilbaud voting family on any finite assembly
(odd or even). -/
theorem isGuilbaudFamily_castingVoteMajority {A : Type*} [Fintype A] (a₀ : A) :
    IsGuilbaudFamily (castingVoteMajorityFamily a₀) := by
  refine ⟨fun K ↦ ?_, fun K L hKL hK ↦ ?_⟩
  · have hsum : K.ncard + Kᶜ.ncard = Fintype.card A := ncard_add_ncard_compl_eq K
    simp only [mem_castingVoteMajorityFamily_iff, mem_compl_iff]
    by_cases ha : a₀ ∈ K
    · constructor
      · rintro (hgt | ⟨_, _⟩) (hcgt | ⟨_, hac⟩)
        · omega
        · exact hac ha
        · omega
        · exact hac ha
      · intro hnot
        have hlt : ¬ (Fintype.card A < 2 * Kᶜ.ncard) := fun hc ↦ hnot (.inl hc)
        rcases lt_or_eq_of_le (show 2 * Kᶜ.ncard ≤ Fintype.card A by omega) with h | heq
        · exact .inl (by omega)
        · exact .inr ⟨by omega, ha⟩
    · constructor
      · rintro (hgt | ⟨_, ha'⟩) (hcgt | ⟨_, _⟩)
        · omega
        · omega
        · exact absurd ha' ha
        · exact absurd ha' ha
      · intro hnot
        have hlt : ¬ (Fintype.card A < 2 * Kᶜ.ncard) := fun hc ↦ hnot (.inl hc)
        have hne : 2 * Kᶜ.ncard ≠ Fintype.card A := fun heq ↦ hnot (.inr ⟨heq, ha⟩)
        exact .inl (by omega)
  · simp only [mem_castingVoteMajorityFamily_iff] at hK ⊢
    have hle : K.ncard ≤ L.ncard := ncard_le_ncard hKL (toFinite L)
    rcases hK with hgt | ⟨heq, ha⟩
    · exact .inl (hgt.trans_le (Nat.mul_le_mul_left 2 hle))
    · rcases eq_or_lt_of_le hle with hcard_eq | hcard_lt
      · exact .inr ⟨by omega, hKL ha⟩
      · exact .inl (by omega)

/-- On an odd finite assembly, casting-vote majority coincides with strict majority. -/
theorem castingVoteMajorityFamily_eq_majorityFamily_of_odd {A : Type*} [Fintype A]
    (hodd : Odd (Fintype.card A)) (a₀ : A) :
    castingVoteMajorityFamily a₀ = majorityFamily A := by
  ext K
  rcases hodd with ⟨m, hm⟩
  simp only [mem_castingVoteMajorityFamily_iff, mem_majorityFamily_iff]
  constructor
  · rintro (hgt | ⟨heq, _⟩)
    · exact hgt
    · omega
  · exact Or.inl

/-- The dictatorship voting family determined by voter `a₀ : A`: a coalition is efficient if
and only if `a₀` belongs to it. -/
def dictatorFamily {A : Type*} (a₀ : A) : Set (Set A) :=
  {K : Set A | a₀ ∈ K}

/-- Definitional unfolding of `dictatorFamily`. -/
lemma dictatorFamily_def {A : Type*} (a₀ : A) :
    dictatorFamily a₀ = {K : Set A | a₀ ∈ K} := by
  rfl

/-- Membership characterization for `dictatorFamily`. -/
@[simp, grind =]
theorem mem_dictatorFamily_iff {A : Type*} {a₀ : A} {K : Set A} :
    K ∈ dictatorFamily a₀ ↔ a₀ ∈ K := by
  exact Iff.rfl

/-- Every dictatorship is a Guilbaud voting family on any assembly `A`. -/
theorem isGuilbaudFamily_dictator {A : Type*} (a₀ : A) :
    IsGuilbaudFamily (dictatorFamily a₀) :=
  ⟨fun K ↦ by simp, fun _ _ hKL hK ↦ hKL hK⟩

/-- Every ultrafilter `u : Ultrafilter A` induces a Guilbaud voting family `{K : Set A | K ∈ u}`
on `A`. -/
theorem isGuilbaudFamily_ultrafilter {A : Type*} (u : Ultrafilter A) :
    IsGuilbaudFamily {K : Set A | K ∈ u} := by
  refine ⟨fun K ↦ ?_, fun K L hKL hK ↦ ?_⟩
  · have h := u.compl_mem_iff_notMem (s := Kᶜ)
    rw [compl_compl] at h
    simpa only [mem_ofPred_eq] using h
  · exact Filter.mem_of_superset hK hKL

end StandardExamples

/-! ### 3. Preference Digraphs and Pairwise Collective Aggregation -/

section CollectivePreference

variable {A C : Type*}

/-- The strict preference digraph associated to a linear order `l : LinearOrder C`, placing a
directed arc `u → v` whenever `u` is strictly preferred to `v` (`v < u` under `l`). -/
def prefDigraph (l : LinearOrder C) : Digraph C :=
  (Digraph.ofLinearOrder l).reverse

/-- Definitional unfolding of `prefDigraph`. -/
lemma prefDigraph_def (l : LinearOrder C) :
    prefDigraph l = (Digraph.ofLinearOrder l).reverse := by
  rfl

/-- Adjacency characterization for `prefDigraph`: `u → v` iff `v < u` under `l`. -/
@[simp, grind =]
theorem prefDigraph_adj (l : LinearOrder C) (u v : C) :
    (prefDigraph l).Adj u v ↔ @LT.lt C l.toLT v u := by
  simp [prefDigraph]

/-- Every `prefDigraph l` is a tournament on `C`. -/
theorem isTournament_prefDigraph (l : LinearOrder C) : (prefDigraph l).IsTournament := by
  rw [prefDigraph_def, Digraph.isTournament_reverse_iff]
  exact Digraph.isTournament_ofLinearOrder l

/-- Every `prefDigraph l` is transitive. -/
theorem isTrans_prefDigraph (l : LinearOrder C) : IsTrans C (prefDigraph l).Adj :=
  ⟨fun _ _ _ huv hvw ↦
    (prefDigraph_adj l _ _).mpr <|
      @lt_trans C l.toPreorder _ _ _ ((prefDigraph_adj l _ _).mp hvw)
        ((prefDigraph_adj l _ _).mp huv)⟩

/-- Distinct linear orders produce distinct preference digraphs. -/
theorem prefDigraph_injective : Function.Injective (prefDigraph (C := C)) := by
  intro l₁ l₂ h
  refine LinearOrder.ext_lt fun x y ↦ ?_
  have hadj : (prefDigraph l₁).Adj y x ↔ (prefDigraph l₂).Adj y x := by rw [h]
  simpa only [prefDigraph_adj] using hadj

/-- The collective pairwise preference digraph on candidates `C` induced by a coalition family
`E : Set (Set A)` and voter rankings `prof : A → LinearOrder C`: `u → v` holds iff the coalition
of voters strictly preferring `u` over `v` is efficient in `E`. -/
def collectivePref (E : Set (Set A)) (prof : A → LinearOrder C) : Digraph C where
  Adj u v := {m : A | @LT.lt C (prof m).toLT v u} ∈ E

/-- Definitional unfolding of `collectivePref`. -/
lemma collectivePref_def (E : Set (Set A)) (prof : A → LinearOrder C) :
    collectivePref E prof =
      ⟨fun u v ↦ {m : A | @LT.lt C (prof m).toLT v u} ∈ E⟩ := by
  rfl

/-- Adjacency characterization for `collectivePref`. -/
@[simp, grind =]
theorem collectivePref_adj (E : Set (Set A)) (prof : A → LinearOrder C) (u v : C) :
    (collectivePref E prof).Adj u v ↔ {m : A | @LT.lt C (prof m).toLT v u} ∈ E := by
  exact Iff.rfl

/-- For any Guilbaud voting family `E` and any profile assignment `prof`, the collective pairwise
preference digraph `collectivePref E prof` is a tournament on `C`. -/
theorem isTournament_collectivePref {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    (prof : A → LinearOrder C) : (collectivePref E prof).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun u ↦ ?_, fun u v hne ↦ ?_⟩
  · simp only [collectivePref_adj]
    have hemp : {m : A | @LT.lt C (prof m).toLT u u} = ∅ := by
      ext m
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact @lt_irrefl C (prof m).toPreorder u
    rw [hemp]
    exact hE.empty_notMem
  · simp only [collectivePref_adj]
    have hcomp :
        {m : A | @LT.lt C (prof m).toLT u v} =
          ({m : A | @LT.lt C (prof m).toLT v u} : Set A)ᶜ := by
      ext m
      simp only [mem_ofPred_eq, mem_compl_iff]
      exact ⟨fun huv hvu ↦ @lt_asymm C (prof m).toPreorder u v huv hvu,
        fun hn ↦ (@lt_or_gt_of_ne C (prof m) u v hne).resolve_right hn⟩
    rw [hcomp]
    exact hE.compl_mem_iff_notMem _

/-- Under dictatorship by `a₀`, the collective preference digraph equals `prefDigraph (prof a₀)`. -/
theorem collectivePref_dictator (a₀ : A) (prof : A → LinearOrder C) :
    collectivePref (dictatorFamily a₀) prof = prefDigraph (prof a₀) := by
  ext u v
  simp

section
open PaperLib

/-- For an odd number `2 * k - 1` (`1 ≤ k`) of voters, pairwise collective aggregation under
`majorityFamily` coincides with `Digraph.majorityAdj prof k`. -/
theorem collectivePref_majority_eq_majorityAdj {k : ℕ} (hk : 1 ≤ k)
    (prof : Fin (2 * k - 1) → LinearOrder C) :
    collectivePref (majorityFamily (Fin (2 * k - 1))) prof = Digraph.majorityAdj prof k := by
  ext u v
  simp only [collectivePref_adj, mem_majorityFamily_iff, Fintype.card_fin,
    Digraph.majorityAdj_adj]
  have hcard :
      ({m : Fin (2 * k - 1) | @LT.lt C (prof m).toLT v u}).ncard =
        Nat.card {j : Fin (2 * k - 1) // @LT.lt C (prof j).toLT v u} :=
    ncard_def {m : Fin (2 * k - 1) | @LT.lt C (prof m).toLT v u}
  rw [hcard]
  omega

end

/-- Transporting candidates along an equivalence `e : C₁ ≃ C₂` commutes with `prefDigraph`. -/
theorem prefDigraph_lift {C₁ C₂ : Type*} (e : C₁ ≃ C₂) (l : LinearOrder C₁) (x y : C₂) :
    (prefDigraph (@LinearOrder.lift' C₂ C₁ l e.symm e.symm.injective)).Adj x y ↔
      (prefDigraph l).Adj (e.symm x) (e.symm y) := by
  simp [prefDigraph_adj]
  rfl

/-- Transporting candidates along an equivalence `e : C₁ ≃ C₂` commutes with `collectivePref`. -/
theorem collectivePref_lift {C₁ C₂ : Type*} (E : Set (Set A)) (e : C₁ ≃ C₂)
    (prof : A → LinearOrder C₁) (x y : C₂) :
    (collectivePref E (fun m ↦
      @LinearOrder.lift' C₂ C₁ (prof m) e.symm e.symm.injective)).Adj x y ↔
      (collectivePref E prof).Adj (e.symm x) (e.symm y) := by
  simp only [collectivePref_adj]
  rfl

end CollectivePreference

end

end Papers.arxiv_2106_07646
