module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan van Hulst, "Kernels and Small
   Quasi-Kernels in Digraphs", arXiv:2110.00789, https://arxiv.org/abs/2110.00789. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00789.Defs

/-!
# Kernels and Small Quasi-Kernels in Source-Free Digraphs

This module formalizes Lemmas 1–3 and Theorem 1 of Allan van Hulst, *"Kernels and Small
Quasi-Kernels in Digraphs"* (`arXiv:2110.00789`, `small_qkernel.tex`), together with concrete
examples illustrating kernels larger than `|V(D)| / 2`, external private out-neighbors, and a
machine-checked counterexample to the extra existential assumption in the inductive step of
Theorem 1 (`small_qkernel.tex`, lines 216–217).

## Main declarations

- `Papers.arxiv_2110_00789.IsOutKernel.isInwardDominated`:
  every kernel of `D` is an inward-dominated quasi-kernel (``).
- `Papers.arxiv_2110_00789.HasEpon.mono`,
  `Papers.arxiv_2110_00789.nonEponSet_subset_of_subset`:
  inclusion monotonicity of external private out-neighbors (``).
- `Papers.arxiv_2110_00789.ncard_le_of_total_injective_rel`,
  `Papers.arxiv_2110_00789.ncard_le_half_of_forall_hasEpon`:
  if every vertex in `S` has an external private out-neighbor with regard to `S`, then
  `|S| ≤ |V(D)| / 2` (``).
- `Papers.arxiv_2110_00789.exists_isOutQuasiKernel_ncard_le_of_isInwardDominated`,
  `Papers.arxiv_2110_00789.exists_isOutQuasiKernel_ncard_le_of_exists_isOutKernel`,
  `Papers.arxiv_2110_00789.exists_isOutQuasiKernel_ncard_le_real_of_exists_isOutKernel`:
  every finite source-free digraph having a kernel possesses a quasi-kernel of size at most
  `|V(D)| / 2` (``).
- `Papers.arxiv_2110_00789.cycTournamentFinThree_no_kernel`,
  `Papers.arxiv_2110_00789.noEponExample_witness`,
  `Papers.arxiv_2110_00789.withEponExample_witness`,
  `Papers.arxiv_2110_00789.errata_nonEponSet_all_have_epon_in_self`:
  domain-authentic witnesses and counterexample to the extra inductive-step assumption.

## Source correspondence

- `small_qkernel.tex` (`arXiv:2110.00789`):
  - Lemma 1 (``, lines 132–143): `IsOutKernel.isInwardDominated`.
  - Lemma 2 (``, lines 145–157): `HasEpon.mono`.
  - Lemma 3 (``, lines 159–188):
    `ncard_le_of_total_injective_rel`, `ncard_le_half_of_forall_hasEpon`,
    `ncard_le_half_real_of_forall_hasEpon`.
  - Theorem 1 (``, lines 194–268):
    `exists_isOutQuasiKernel_ncard_le_of_isInwardDominated`,
    `exists_isOutQuasiKernel_ncard_le_of_exists_isOutKernel`,
    `exists_isOutQuasiKernel_ncard_le_real_of_exists_isOutKernel`.
  - Examples & Figure 1 (``, lines 25, 51–54, 65–73, 105–107):
    `cycTournamentFinThree_no_kernel`, `noEponExample_witness`, `withEponExample_witness`.

## Formalization Notes

See `README.md#formalization-notes` and `errata_nonEponSet_all_have_epon_in_self` for the
proof-step discrepancy in the inductive step of Theorem 1 (`small_qkernel.tex`, lines 216–217).
-/

@[expose] public section

namespace Papers.arxiv_2110_00789

section SupportingLemmas
variable {V : Type*}

/-- **Lemma 1 (``)**: If `K ⊆ V` is a kernel of `D`, then `K` is an
inward-dominated quasi-kernel of `D`. -/
theorem IsOutKernel.isInwardDominated {D : Digraph V} {K : Set V} (hK : IsOutKernel D K) :
    IsInwardDominated D K := by
  rw [isInwardDominated_iff]
  refine ⟨hK.isOutQuasiKernel, fun w _ v hv hvw ↦ ?_⟩
  exact (isOutKernel_iff_sdiff.mp hK).2 v hv

/-- **Lemma 2 (``)**: If `u` has an external private out-neighbor with
regard to `T` and `S ⊆ T` with `u ∈ S`, then `u` has an external private out-neighbor with
regard to `S`. -/
theorem HasEpon.mono {D : Digraph V} {S T : Set V} {u : V} (huT : HasEpon D T u)
    (hST : S ⊆ T) (huS : u ∈ S) : HasEpon D S u := by
  obtain ⟨v, hv⟩ := huT
  rw [isEpon_iff] at hv
  refine ⟨v, isEpon_iff.mpr ⟨huS, fun hvS ↦ hv.2.1 (hST hvS), hv.2.2.1, fun w hwS hwv ↦ ?_⟩⟩
  exact hv.2.2.2 w (hST hwS) hwv

/-- Contrapositive of `HasEpon.mono`: for `S ⊆ T`, any vertex in `S` lacking an external private
out-neighbor with regard to `S` also lacks one with regard to `T`. -/
theorem nonEponSet_subset_of_subset {D : Digraph V} {S T : Set V} (hST : S ⊆ T) :
    S ∩ nonEponSet D S ⊆ nonEponSet D T := by
  intro v hv
  rw [Set.mem_inter_iff, mem_nonEponSet_iff] at hv
  rw [mem_nonEponSet_iff]
  exact ⟨hST hv.1, fun hvT ↦ hv.2.2 (hvT.mono hST hv.1)⟩

/-- General cardinality bound for binary total injective relations (`` step 1):
if `R ⊆ X × Y` is total on `X` (`∀ x ∈ X, ∃ y ∈ Y, R x y`) and right-unique/injective
(`∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, R x y → R x' y → x = x'`), and `Y` is finite, then
`X.ncard ≤ Y.ncard`. -/
theorem ncard_le_of_total_injective_rel {α β : Type*} (R : α → β → Prop)
    (X : Set α) (Y : Set β) (hY : Y.Finite)
    (htot : ∀ x ∈ X, ∃ y ∈ Y, R x y)
    (hinj : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, R x y → R x' y → x = x') :
    X.ncard ≤ Y.ncard := by
  classical
  let f : X → Y := fun x ↦
    ⟨(htot x.1 x.2).choose, (htot x.1 x.2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro x x' hfx
    have hspec : R x.1 (f x).1 := (htot x.1 x.2).choose_spec.2
    have hspec' : R x'.1 (f x').1 := (htot x'.1 x'.2).choose_spec.2
    have heqY : (f x).1 = (f x').1 := congrArg Subtype.val hfx
    exact Subtype.ext (hinj x.1 x.2 x'.1 x'.2 (f x).1 (f x).2 hspec (heqY ▸ hspec'))
  have hX : X.Finite := by
    have : Finite Y := hY.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf)
  rw [← Nat.card_coe_set_eq X, ← Nat.card_coe_set_eq Y]
  have : Finite X := hX.to_subtype
  have : Finite Y := hY.to_subtype
  exact Nat.card_le_card_of_injective f hf

/-- **Lemma 3 (``)**: If every vertex in `S ⊆ V` has an external private
out-neighbor with regard to `S`, then `S.ncard ≤ Nat.card V / 2` (equivalently
`2 * S.ncard ≤ Nat.card V`). -/
theorem ncard_le_half_of_forall_hasEpon [Finite V] {D : Digraph V} {S : Set V}
    (hS : ∀ u ∈ S, HasEpon D S u) :
    S.ncard ≤ Nat.card V / 2 := by
  let T : Set V := {v : V | ∃ u ∈ S, IsEpon D S u v}
  have hTS : T ⊆ Sᶜ := by
    rintro v ⟨u, _, huv⟩
    exact huv.notMem_right
  have hle_T : S.ncard ≤ T.ncard := by
    refine ncard_le_of_total_injective_rel (IsEpon D S) S T (Set.toFinite T) ?_ ?_
    · intro u hu
      obtain ⟨v, huv⟩ := hS u hu
      exact ⟨v, ⟨u, hu, huv⟩, huv⟩
    · intro u _ u' _ v _ huv hu'v
      exact huv.unique_in_neighbor hu'v.mem_left hu'v.adj
  have hle_compl : T.ncard ≤ Sᶜ.ncard := Set.ncard_le_ncard hTS (Set.toFinite Sᶜ)
  have hsum : S.ncard + Sᶜ.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite S) (Set.toFinite Sᶜ),
      Set.union_compl_self, Set.ncard_univ]
  rw [Nat.le_div_iff_mul_le (by decide)]
  omega

/-- Real-valued form of Lemma 3 (``): if every vertex in `S ⊆ V` has an
external private out-neighbor with regard to `S`, then `(S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`. -/
theorem ncard_le_half_real_of_forall_hasEpon [Finite V] {D : Digraph V} {S : Set V}
    (hS : ∀ u ∈ S, HasEpon D S u) :
    (S.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 :=
  (nat_le_div_two_iff_real_le_div_two S.ncard (Nat.card V)).mp
    (ncard_le_half_of_forall_hasEpon hS)

end SupportingLemmas

section MainTheorem
variable {V : Type*}

/-- Helper for the inductive step: if `u ∈ nonEponSet D K` and `D.Adj u v` with `v ∉ K`, then
there exists an alternative vertex `w ∈ K` with `w ≠ u` and `D.Adj w v`. -/
private lemma exists_ne_adj_of_mem_nonEponSet {D : Digraph V} {K : Set V} {u : V}
    (hu : u ∈ nonEponSet D K) {v : V} (hvK : v ∉ K) (huv : D.Adj u v) :
    ∃ w ∈ K, w ≠ u ∧ D.Adj w v := by
  rw [mem_nonEponSet_iff] at hu
  by_contra hno
  push Not at hno
  refine hu.2 ⟨v, isEpon_iff.mpr ⟨hu.1, hvK, huv, fun w hwK hwv ↦ ?_⟩⟩
  by_contra hne
  exact hno w hwK (Ne.symm hne) hwv

/-- Inductive step premise (1) (``): for any `u ∈ nonEponSet D K`, removing `u`
from `K` strictly decreases `(nonEponSet D K).ncard`. -/
theorem nonEponSet_sdiff_singleton_ssubset {D : Digraph V} {K : Set V} {u : V}
    (hu : u ∈ nonEponSet D K) :
    nonEponSet D (K \ {u}) ⊂ nonEponSet D K := by
  rw [Set.ssubset_iff_of_subset]
  · refine ⟨u, hu, fun hu' ↦ ?_⟩
    exact (nonEponSet_subset D (K \ {u}) hu').2 rfl
  · intro v hv
    exact nonEponSet_subset_of_subset Set.sdiff_subset ⟨nonEponSet_subset D (K \ {u}) hv, hv⟩

/-- Inductive step premise (2) (``): if `D` is source-free, `K` is an
inward-dominated quasi-kernel of `D`, and `u ∈ nonEponSet D K`, then `K \ {u}` is a quasi-kernel
of `D`. -/
theorem IsInwardDominated.isOutQuasiKernel_sdiff_singleton {D : Digraph V}
    (hsrc : D.IsSourceFree) {K : Set V} (hK : IsInwardDominated D K) {u : V}
    (hu : u ∈ nonEponSet D K) :
    IsOutQuasiKernel D (K \ {u}) := by
  have huK : u ∈ K := nonEponSet_subset D K hu
  have hQK : IsOutQuasiKernel D K := hK.isOutQuasiKernel
  rw [isOutQuasiKernel_iff] at hQK ⊢
  refine ⟨hQK.1.mono Set.sdiff_subset, fun v ↦ ?_⟩
  by_cases hvu : v = u
  · subst hvu
    obtain ⟨u', hu'v⟩ := (Digraph.isSourceFree_iff.mp hsrc) v
    have hu'K : u' ∉ K := fun hu'mem ↦ hQK.1 hu'mem huK hu'v
    obtain ⟨w, hwK, hwu'⟩ := hK.exists_adj_of_adj huK hu'K hu'v
    by_cases hwu : w = v
    · subst hwu
      obtain ⟨w', hw'K, hw'ne, hw'u'⟩ := exists_ne_adj_of_mem_nonEponSet hu hu'K hwu'
      exact .inr (.inr ⟨w', ⟨hw'K, hw'ne⟩, u', hw'u', hu'v⟩)
    · exact .inr (.inr ⟨w, ⟨hwK, hwu⟩, u', hwu', hu'v⟩)
  · rcases hQK.2 v with hvK | ⟨w, hwK, hwv⟩ | ⟨x, hxK, w, hxw, hwv⟩
    · exact .inl ⟨hvK, hvu⟩
    · by_cases hvK : v ∈ K
      · exact .inl ⟨hvK, hvu⟩
      · by_cases hwu : w = u
        · subst hwu
          obtain ⟨w', hw'K, hw'ne, hw'v⟩ := exists_ne_adj_of_mem_nonEponSet hu hvK hwv
          exact .inr (.inl ⟨w', ⟨hw'K, hw'ne⟩, hw'v⟩)
        · exact .inr (.inl ⟨w, ⟨hwK, hwu⟩, hwv⟩)
    · by_cases hwu : w = u
      · subst hwu
        exact (hQK.1 hxK huK hxw).elim
      · by_cases hwK : w ∈ K
        · exact .inr (.inl ⟨w, ⟨hwK, hwu⟩, hwv⟩)
        · by_cases hxu : x = u
          · subst hxu
            obtain ⟨x', hx'K, hx'ne, hx'w⟩ := exists_ne_adj_of_mem_nonEponSet hu hwK hxw
            exact .inr (.inr ⟨x', ⟨hx'K, hx'ne⟩, w, hx'w, hwv⟩)
          · exact .inr (.inr ⟨x, ⟨hxK, hxu⟩, w, hxw, hwv⟩)

/-- Inductive step premise (3) (``): if `D` is source-free, `K` is an
inward-dominated quasi-kernel of `D`, and `u ∈ nonEponSet D K`, then `K \ {u}` is inward
dominated in `D`. -/
theorem IsInwardDominated.isInwardDominated_sdiff_singleton {D : Digraph V}
    (hsrc : D.IsSourceFree) {K : Set V} (hK : IsInwardDominated D K) {u : V}
    (hu : u ∈ nonEponSet D K) :
    IsInwardDominated D (K \ {u}) := by
  have huK : u ∈ K := nonEponSet_subset D K hu
  have hQK : IsOutQuasiKernel D K := hK.isOutQuasiKernel
  rw [isInwardDominated_iff]
  refine ⟨hK.isOutQuasiKernel_sdiff_singleton hsrc hu, fun v hv w hw hwv ↦ ?_⟩
  have hwu : w ≠ u := by
    rintro rfl
    exact hQK.1 huK hv.1 hwv
  have hwK : w ∉ K := fun hwmem ↦ hw ⟨hwmem, hwu⟩
  obtain ⟨x, hxK, hxw⟩ := hK.exists_adj_of_adj hv.1 hwK hwv
  by_cases hxu : x = u
  · subst hxu
    obtain ⟨y, hyK, hyne, hyw⟩ := exists_ne_adj_of_mem_nonEponSet hu hwK hxw
    exact ⟨y, ⟨hyK, hyne⟩, hyw⟩
  · exact ⟨x, ⟨hxK, hxu⟩, hxw⟩

/-- Inductive claim of Theorem 1 (``, lines 202–211): in any finite source-free
digraph `D`, every inward-dominated quasi-kernel `K` yields a quasi-kernel `Q` of size at most
`Nat.card V / 2`. -/
theorem exists_isOutQuasiKernel_ncard_le_of_isInwardDominated [Finite V] {D : Digraph V}
    (hsrc : D.IsSourceFree) {K : Set V} (hK : IsInwardDominated D K) :
    ∃ Q : Set V, IsOutQuasiKernel D Q ∧ Q.ncard ≤ Nat.card V / 2 := by
  induction hn : (nonEponSet D K).ncard using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    by_cases hzero : n = 0
    · subst hzero
      have hem : nonEponSet D K = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite (nonEponSet D K))).mp hn
      refine ⟨K, hK.isOutQuasiKernel, ncard_le_half_of_forall_hasEpon (D := D) fun u huK ↦ ?_⟩
      by_contra hno
      have hu : u ∈ nonEponSet D K := (mem_nonEponSet_iff).mpr ⟨huK, hno⟩
      rw [hem] at hu
      exact hu
    · have hpos : 0 < (nonEponSet D K).ncard := hn ▸ Nat.pos_of_ne_zero hzero
      obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite (nonEponSet D K))).mp hpos
      have hss : nonEponSet D (K \ {u}) ⊂ nonEponSet D K :=
        nonEponSet_sdiff_singleton_ssubset hu
      have hlt : (nonEponSet D (K \ {u})).ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard hss (Set.toFinite (nonEponSet D K))
      exact ih (nonEponSet D (K \ {u})).ncard hlt
        (hK.isInwardDominated_sdiff_singleton hsrc hu) rfl

/-- **Theorem 1 (``)**: If a finite source-free digraph `D` has a kernel, then
`D` has a quasi-kernel of size at most `|V(D)| / 2` (in natural-number floor division). This
generalizes the paper statement by dropping the standing looplessness assumption outside `K`. -/
theorem exists_isOutQuasiKernel_ncard_le_of_exists_isOutKernel [Finite V] {D : Digraph V}
    (hsrc : D.IsSourceFree) (hker : ∃ K : Set V, IsOutKernel D K) :
    ∃ Q : Set V, IsOutQuasiKernel D Q ∧ Q.ncard ≤ Nat.card V / 2 :=
  let ⟨_, hK⟩ := hker
  exists_isOutQuasiKernel_ncard_le_of_isInwardDominated hsrc hK.isInwardDominated

/-- **Theorem 1 (``, real-division form)**: If a finite source-free digraph `D`
has a kernel, then `D` has a quasi-kernel `Q` satisfying `(Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2`.
-/
theorem exists_isOutQuasiKernel_ncard_le_real_of_exists_isOutKernel [Finite V] {D : Digraph V}
    (hsrc : D.IsSourceFree) (hker : ∃ K : Set V, IsOutKernel D K) :
    ∃ Q : Set V, IsOutQuasiKernel D Q ∧ (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  obtain ⟨Q, hQ, hcard⟩ := exists_isOutQuasiKernel_ncard_le_of_exists_isOutKernel hsrc hker
  exact ⟨Q, hQ, (nat_le_div_two_iff_real_le_div_two Q.ncard (Nat.card V)).mp hcard⟩

end MainTheorem

section ExamplesAndErrataCounterexample

/-- The cyclic `3`-tournament `Digraph.cycTournamentFinThree` is source-free. -/
theorem cycTournamentFinThree_isSourceFree : Digraph.cycTournamentFinThree.IsSourceFree := by
  rw [Digraph.isSourceFree_iff]
  intro v
  fin_cases v
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

/-- The cyclic `3`-tournament `Digraph.cycTournamentFinThree` is a finite loopless source-free
digraph that admits no out-kernel (`small_qkernel.tex`, lines 24–25 and 51–52). -/
theorem cycTournamentFinThree_no_kernel :
    Digraph.cycTournamentFinThree.IsLoopless ∧
      Digraph.cycTournamentFinThree.IsSourceFree ∧
      ¬ ∃ K : Set (Fin 3), IsOutKernel Digraph.cycTournamentFinThree K := by
  refine ⟨Digraph.isTournament_cycTournamentFinThree.isLoopless,
    cycTournamentFinThree_isSourceFree, ?_⟩
  rintro ⟨K, hK⟩
  rw [isOutKernel_iff_reverse_isKernelSet] at hK
  have hrev : Digraph.cycTournamentFinThree.reverse.IsTournament := by
    rw [Digraph.isTournament_reverse_iff]
    exact Digraph.isTournament_cycTournamentFinThree
  obtain ⟨q, -, hq⟩ := hrev.isKernelSet_iff_exists_singleton.mp hK
  rw [Digraph.isSink_iff] at hq
  fin_cases q
  · exact hq 2 (by decide : Digraph.cycTournamentFinThree.Adj 2 0)
  · exact hq 0 (by decide : Digraph.cycTournamentFinThree.Adj 0 1)
  · exact hq 1 (by decide : Digraph.cycTournamentFinThree.Adj 1 2)

/-- Five-vertex source-free digraph (``, left) whose unique kernel `{0, 1, 2}`
has size `3 > 5 / 2` and no external private out-neighbors, while `{0, 2}` is a quasi-kernel of
size `2 ≤ 5 / 2`. -/
def noEponExampleDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨
    (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨
    (u = 3 ∧ v = 4)

/-- Decidable adjacency instance for `noEponExampleDigraph`. -/
instance instDecidableRelNoEponExampleDigraphAdj : DecidableRel noEponExampleDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨
     (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨
     (u = 3 ∧ v = 4)))

/-- Verification of `noEponExampleDigraph` (``, left): it is loopless and
source-free, has a kernel `{0, 1, 2}` with no external private out-neighbors, admits no kernel of
size at most `5 / 2`, and admits the quasi-kernel `{0, 2}` of size `2 ≤ 5 / 2`. -/
theorem noEponExample_witness :
    noEponExampleDigraph.IsLoopless ∧
      noEponExampleDigraph.IsSourceFree ∧
      IsOutKernel noEponExampleDigraph ({0, 1, 2} : Set (Fin 5)) ∧
      (∀ u ∈ ({0, 1, 2} : Set (Fin 5)),
        ¬ HasEpon noEponExampleDigraph ({0, 1, 2} : Set (Fin 5)) u) ∧
      (∀ K : Set (Fin 5), IsOutKernel noEponExampleDigraph K → Nat.card (Fin 5) / 2 < K.ncard) ∧
      (IsOutQuasiKernel noEponExampleDigraph ({0, 2} : Set (Fin 5)) ∧
        ({0, 2} : Set (Fin 5)).ncard ≤ Nat.card (Fin 5) / 2) := by
  have hloop : noEponExampleDigraph.IsLoopless := by
    intro v hv
    fin_cases v <;> simp [noEponExampleDigraph] at hv
  have hsrc : noEponExampleDigraph.IsSourceFree := by
    rw [Digraph.isSourceFree_iff]
    intro v
    fin_cases v
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  have hker : IsOutKernel noEponExampleDigraph ({0, 1, 2} : Set (Fin 5)) := by
    rw [isOutKernel_iff]
    refine ⟨fun u hu v hv huv ↦ ?_, fun v ↦ ?_⟩
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp [noEponExampleDigraph] at huv
    · fin_cases v
      · exact .inl (.inl rfl)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr rfl))
      · exact .inr ⟨0, .inl rfl, by decide⟩
      · exact .inr ⟨2, .inr (.inr rfl), by decide⟩
  have hnoepon : ∀ u ∈ ({0, 1, 2} : Set (Fin 5)),
      ¬ HasEpon noEponExampleDigraph ({0, 1, 2} : Set (Fin 5)) u := by
    rintro u (rfl | rfl | rfl) ⟨v, hv⟩ <;>
      · rw [isEpon_iff] at hv
        fin_cases v <;> simp [noEponExampleDigraph] at hv
  have hmin : ∀ K : Set (Fin 5), IsOutKernel noEponExampleDigraph K →
      Nat.card (Fin 5) / 2 < K.ncard := by
    intro K hK
    rw [isOutKernel_iff] at hK
    have h4 : (4 : Fin 5) ∉ K := by
      intro h4
      have h0 : (0 : Fin 5) ∉ K := fun h0 ↦ hK.1 h4 h0 (by decide)
      have h1 : (1 : Fin 5) ∉ K := fun h1 ↦ hK.1 h4 h1 (by decide)
      have h3 : (3 : Fin 5) ∉ K := fun h3 ↦ hK.1 h3 h4 (by decide)
      rcases hK.2 3 with h3' | ⟨u, hu, hu3⟩
      · exact h3 h3'
      · fin_cases u <;> simp [noEponExampleDigraph] at hu3
        · exact h0 hu
        · exact h1 hu
    have h3 : (3 : Fin 5) ∉ K := by
      intro h3
      have h1 : (1 : Fin 5) ∉ K := fun h1 ↦ hK.1 h1 h3 (by decide)
      rcases hK.2 1 with h1' | ⟨u, hu, hu1⟩
      · exact h1 h1'
      · fin_cases u <;> simp [noEponExampleDigraph] at hu1
        exact h4 hu
    have hsub : ({0, 1, 2} : Set (Fin 5)) ⊆ K := by
      rintro x (rfl | rfl | rfl)
      · rcases hK.2 0 with h0 | ⟨u, hu, hu0⟩
        · exact h0
        · fin_cases u <;> simp [noEponExampleDigraph] at hu0
          · exact (h3 hu).elim
          · exact (h4 hu).elim
      · rcases hK.2 1 with h1 | ⟨u, hu, hu1⟩
        · exact h1
        · fin_cases u <;> simp [noEponExampleDigraph] at hu1
          exact (h4 hu).elim
      · rcases hK.2 2 with h2 | ⟨u, hu, hu2⟩
        · exact h2
        · fin_cases u <;> simp [noEponExampleDigraph] at hu2
          exact (h4 hu).elim
    have hcard3 : ({0, 1, 2} : Set (Fin 5)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
        Set.ncard_pair (by decide)]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite K)
    rw [hcard3] at hle
    rw [Nat.card_fin]
    omega
  have hqk : IsOutQuasiKernel noEponExampleDigraph ({0, 2} : Set (Fin 5)) ∧
      ({0, 2} : Set (Fin 5)).ncard ≤ Nat.card (Fin 5) / 2 := by
    refine ⟨isOutQuasiKernel_iff.mpr ⟨fun u hu v hv huv ↦ ?_, fun v ↦ ?_⟩, ?_⟩
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp [noEponExampleDigraph] at huv
    · fin_cases v
      · exact .inl (.inl rfl)
      · exact .inr (.inr ⟨2, .inr rfl, 4, by decide, by decide⟩)
      · exact .inl (.inr rfl)
      · exact .inr (.inl ⟨0, .inl rfl, by decide⟩)
      · exact .inr (.inl ⟨2, .inr rfl, by decide⟩)
    · rw [Set.ncard_pair (by decide), Nat.card_fin]
  exact ⟨hloop, hsrc, hker, hnoepon, hmin, hqk⟩

/-- Seven-vertex source-free digraph (``, right) whose kernels all have size
`4 > 7 / 2` while admitting an external private out-neighbor (`5` is an EPON of `6` with regard to
`{0, 1, 2, 6}`), and admitting the quasi-kernel `{0, 2, 6}` of size `3 ≤ 7 / 2`. -/
def withEponExampleDigraph : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨
    (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)

/-- Decidable adjacency instance for `withEponExampleDigraph`. -/
instance instDecidableRelWithEponExampleDigraphAdj : DecidableRel withEponExampleDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨
     (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨
     (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)))

/-- Verification of `withEponExampleDigraph` (``, right): it is loopless and
source-free, has kernel `{0, 1, 2, 6}` with EPON `5` of `6`, has no kernel of size at most `7 / 2`,
and admits the quasi-kernel `{0, 2, 6}` of size `3 ≤ 7 / 2`. -/
theorem withEponExample_witness :
    withEponExampleDigraph.IsLoopless ∧
      withEponExampleDigraph.IsSourceFree ∧
      IsOutKernel withEponExampleDigraph ({0, 1, 2, 6} : Set (Fin 7)) ∧
      IsEpon withEponExampleDigraph ({0, 1, 2, 6} : Set (Fin 7)) 6 5 ∧
      (∀ K : Set (Fin 7), IsOutKernel withEponExampleDigraph K → Nat.card (Fin 7) / 2 < K.ncard) ∧
      (IsOutQuasiKernel withEponExampleDigraph ({0, 2, 6} : Set (Fin 7)) ∧
        ({0, 2, 6} : Set (Fin 7)).ncard ≤ Nat.card (Fin 7) / 2) := by
  have hloop : withEponExampleDigraph.IsLoopless := by
    intro v hv
    fin_cases v <;> simp [withEponExampleDigraph] at hv
  have hsrc : withEponExampleDigraph.IsSourceFree := by
    rw [Digraph.isSourceFree_iff]
    intro v
    fin_cases v
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨5, by decide⟩
  have hker : IsOutKernel withEponExampleDigraph ({0, 1, 2, 6} : Set (Fin 7)) := by
    rw [isOutKernel_iff]
    refine ⟨fun u hu v hv huv ↦ ?_, fun v ↦ ?_⟩
    · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        simp [withEponExampleDigraph] at huv
    · fin_cases v
      · exact .inl (.inl rfl)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr (.inl rfl)))
      · exact .inr ⟨0, .inl rfl, by decide⟩
      · exact .inr ⟨2, .inr (.inr (.inl rfl)), by decide⟩
      · exact .inr ⟨6, .inr (.inr (.inr rfl)), by decide⟩
      · exact .inl (.inr (.inr (.inr rfl)))
  have hepon : IsEpon withEponExampleDigraph ({0, 1, 2, 6} : Set (Fin 7)) 6 5 := by
    rw [isEpon_iff]
    refine ⟨.inr (.inr (.inr rfl)), by decide, by decide, fun w hw hw5 ↦ ?_⟩
    rcases hw with rfl | rfl | rfl | rfl
    · simp [withEponExampleDigraph] at hw5
    · simp [withEponExampleDigraph] at hw5
    · simp [withEponExampleDigraph] at hw5
    · rfl
  have hmin : ∀ K : Set (Fin 7), IsOutKernel withEponExampleDigraph K →
      Nat.card (Fin 7) / 2 < K.ncard := by
    intro K hK
    rw [isOutKernel_iff] at hK
    have h4 : (4 : Fin 7) ∉ K := by
      intro h4
      have h0 : (0 : Fin 7) ∉ K := fun h0 ↦ hK.1 h4 h0 (by decide)
      have h1 : (1 : Fin 7) ∉ K := fun h1 ↦ hK.1 h4 h1 (by decide)
      have h3 : (3 : Fin 7) ∉ K := fun h3 ↦ hK.1 h3 h4 (by decide)
      rcases hK.2 3 with h3' | ⟨u, hu, hu3⟩
      · exact h3 h3'
      · fin_cases u <;> simp [withEponExampleDigraph] at hu3
        · exact h0 hu
        · exact h1 hu
    have h3 : (3 : Fin 7) ∉ K := by
      intro h3
      have h1 : (1 : Fin 7) ∉ K := fun h1 ↦ hK.1 h1 h3 (by decide)
      rcases hK.2 1 with h1' | ⟨u, hu, hu1⟩
      · exact h1 h1'
      · fin_cases u <;> simp [withEponExampleDigraph] at hu1
        exact h4 hu
    have h0 : (0 : Fin 7) ∈ K := by
      rcases hK.2 0 with h0 | ⟨u, hu, hu0⟩
      · exact h0
      · fin_cases u <;> simp [withEponExampleDigraph] at hu0
        · exact (h3 hu).elim
        · exact (h4 hu).elim
    have h1 : (1 : Fin 7) ∈ K := by
      rcases hK.2 1 with h1 | ⟨u, hu, hu1⟩
      · exact h1
      · fin_cases u <;> simp [withEponExampleDigraph] at hu1
        exact (h4 hu).elim
    have h2 : (2 : Fin 7) ∈ K := by
      rcases hK.2 2 with h2 | ⟨u, hu, hu2⟩
      · exact h2
      · fin_cases u <;> simp [withEponExampleDigraph] at hu2
        exact (h4 hu).elim
    have h56 : (5 : Fin 7) ∈ K ∨ (6 : Fin 7) ∈ K := by
      rcases hK.2 5 with h5 | ⟨u, hu, hu5⟩
      · exact .inl h5
      · fin_cases u <;> simp [withEponExampleDigraph] at hu5
        exact .inr hu
    rw [Nat.card_fin]
    rcases h56 with h5 | h6
    · have hsub : ({0, 1, 2, 5} : Set (Fin 7)) ⊆ K := by
        rintro x (rfl | rfl | rfl | rfl) <;> assumption
      have hcard4 : ({0, 1, 2, 5} : Set (Fin 7)).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
          Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
          Set.ncard_pair (by decide)]
      have hle := Set.ncard_le_ncard hsub (Set.toFinite K)
      omega
    · have hsub : ({0, 1, 2, 6} : Set (Fin 7)) ⊆ K := by
        rintro x (rfl | rfl | rfl | rfl) <;> assumption
      have hcard4 : ({0, 1, 2, 6} : Set (Fin 7)).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
          Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
          Set.ncard_pair (by decide)]
      have hle := Set.ncard_le_ncard hsub (Set.toFinite K)
      omega
  have hqk : IsOutQuasiKernel withEponExampleDigraph ({0, 2, 6} : Set (Fin 7)) ∧
      ({0, 2, 6} : Set (Fin 7)).ncard ≤ Nat.card (Fin 7) / 2 := by
    refine ⟨isOutQuasiKernel_iff.mpr ⟨fun u hu v hv huv ↦ ?_, fun v ↦ ?_⟩, ?_⟩
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp [withEponExampleDigraph] at huv
    · fin_cases v
      · exact .inl (.inl rfl)
      · exact .inr (.inr ⟨2, .inr (.inl rfl), 4, by decide, by decide⟩)
      · exact .inl (.inr (.inl rfl))
      · exact .inr (.inl ⟨0, .inl rfl, by decide⟩)
      · exact .inr (.inl ⟨2, .inr (.inl rfl), by decide⟩)
      · exact .inr (.inl ⟨6, .inr (.inr rfl), by decide⟩)
      · exact .inl (.inr (.inr rfl))
    · rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
        Set.ncard_pair (by decide), Nat.card_fin]
  exact ⟨hloop, hsrc, hker, hepon, hmin, hqk⟩

/-- Seven-vertex finite loopless source-free digraph refuting the existential assumption in the
inductive step of Theorem 1 (`small_qkernel.tex`, lines 216–217): with kernel `K = {0, 1, 2}`
(so `IsInwardDominated D K`), the non-EPON subset `S = nonEponSet D K = {0, 1}` is nonempty
(`S.ncard = 2 > 0`), yet every vertex `u ∈ S` has an EPON with regard to `S` (`4` for `0` and
`5` for `1`). -/
def errataCounterexampleDigraph : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨
    (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 5) ∨
    (u = 2 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨ (u = 2 ∧ v = 6) ∨
    (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨ (u = 5 ∧ v = 2)

/-- Decidable adjacency instance for `errataCounterexampleDigraph`. -/
instance instDecidableRelErrataCounterexampleDigraphAdj :
    DecidableRel errataCounterexampleDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨
     (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 5) ∨
     (u = 2 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨ (u = 2 ∧ v = 6) ∨
     (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨ (u = 5 ∧ v = 2)))

/-- Machine-checked counterexample to the extra inductive-step existential assumption in
`small_qkernel.tex` (lines 216–217): `errataCounterexampleDigraph` is finite, loopless, and
source-free, and `K = {0, 1, 2}` is a kernel (and hence an inward-dominated quasi-kernel) whose
non-EPON subset `S = nonEponSet D K = {0, 1}` satisfies `0 < S.ncard`, yet
`¬ ∃ u ∈ S, ¬ HasEpon D S u`. -/
theorem errata_nonEponSet_all_have_epon_in_self :
    errataCounterexampleDigraph.IsLoopless ∧
      errataCounterexampleDigraph.IsSourceFree ∧
      IsOutKernel errataCounterexampleDigraph ({0, 1, 2} : Set (Fin 7)) ∧
      IsInwardDominated errataCounterexampleDigraph ({0, 1, 2} : Set (Fin 7)) ∧
      nonEponSet errataCounterexampleDigraph ({0, 1, 2} : Set (Fin 7)) = ({0, 1} : Set (Fin 7)) ∧
      0 < (nonEponSet errataCounterexampleDigraph ({0, 1, 2} : Set (Fin 7))).ncard ∧
      ¬ ∃ u ∈ nonEponSet errataCounterexampleDigraph ({0, 1, 2} : Set (Fin 7)),
        ¬ HasEpon errataCounterexampleDigraph
          (nonEponSet errataCounterexampleDigraph ({0, 1, 2} : Set (Fin 7))) u := by
  let D := errataCounterexampleDigraph
  let K : Set (Fin 7) := {0, 1, 2}
  have hloop : D.IsLoopless := by
    intro v hv
    fin_cases v <;> simp [D, errataCounterexampleDigraph] at hv
  have hsrc : D.IsSourceFree := by
    rw [Digraph.isSourceFree_iff]
    intro v
    fin_cases v
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hker : IsOutKernel D K := by
    rw [isOutKernel_iff]
    refine ⟨fun u hu v hv huv ↦ ?_, fun v ↦ ?_⟩
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp [D, errataCounterexampleDigraph] at huv
    · fin_cases v
      · exact .inl (.inl rfl)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr rfl))
      · exact .inr ⟨0, .inl rfl, by decide⟩
      · exact .inr ⟨0, .inl rfl, by decide⟩
      · exact .inr ⟨1, .inr (.inl rfl), by decide⟩
      · exact .inr ⟨2, .inr (.inr rfl), by decide⟩
  have hindom : IsInwardDominated D K := hker.isInwardDominated
  have hS : nonEponSet D K = ({0, 1} : Set (Fin 7)) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu
      rw [mem_nonEponSet_iff] at hu
      rcases hu.1 with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
      · exfalso
        refine hu.2 ⟨6, isEpon_iff.mpr ⟨.inr (.inr rfl), by decide, by decide, fun w hw hw6 ↦ ?_⟩⟩
        rcases hw with rfl | rfl | rfl
        · simp [D, errataCounterexampleDigraph] at hw6
        · simp [D, errataCounterexampleDigraph] at hw6
        · rfl
    · rintro u (rfl | rfl)
      · refine mem_nonEponSet_iff.mpr ⟨.inl rfl, fun ⟨v, hv⟩ ↦ ?_⟩
        rw [isEpon_iff] at hv
        fin_cases v <;> simp [D, K, errataCounterexampleDigraph] at hv
      · refine mem_nonEponSet_iff.mpr ⟨.inr (.inl rfl), fun ⟨v, hv⟩ ↦ ?_⟩
        rw [isEpon_iff] at hv
        fin_cases v <;> simp [D, K, errataCounterexampleDigraph] at hv
  have hpos : 0 < (nonEponSet D K).ncard := by
    rw [hS, Set.ncard_pair (by decide)]
    decide
  have hno : ¬ ∃ u ∈ nonEponSet D K, ¬ HasEpon D (nonEponSet D K) u := by
    rw [hS]
    rintro ⟨u, hu, hnot⟩
    rcases hu with rfl | rfl
    · refine hnot ⟨4, isEpon_iff.mpr ⟨.inl rfl, by decide, by decide, fun w hw hw4 ↦ ?_⟩⟩
      rcases hw with rfl | rfl
      · rfl
      · simp [D, errataCounterexampleDigraph] at hw4
    · refine hnot ⟨5, isEpon_iff.mpr ⟨.inr rfl, by decide, by decide, fun w hw hw5 ↦ ?_⟩⟩
      rcases hw with rfl | rfl
      · simp [D, errataCounterexampleDigraph] at hw5
      · rfl
  exact ⟨hloop, hsrc, hker, hindom, hS, hpos, hno⟩

end ExamplesAndErrataCounterexample

end Papers.arxiv_2110_00789
