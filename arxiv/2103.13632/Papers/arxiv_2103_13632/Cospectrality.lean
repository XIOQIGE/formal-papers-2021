module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_13632.Spectral
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Spectral Symmetry, Bipartiteness, and Cospectrality Criteria

This module formalizes the second half of Section 2 of Monu Kadyan and Bikash Bhattacharjya,
*Switching equivalence of Hermitian adjacency matrices of mixed graphs* (`arXiv:2103.13632`),
establishing the spectral-symmetry bipartiteness criterion under nonzero cycle real-gain sums,
the Figure 2 cospectral mixed bowtie graphs with distinct triangle gains, and the sufficient
conditions characterizing when cospectral matrices in $\mathcal{H}_V(\Gamma)$ share all cycle
real gains.

## Main declarations

- `Papers.arxiv_2103_13632.cyclesOfLength`: the finite set $\mathcal{C}_k(G)$ of undirected
  `k`-cycles of `G`.
- `Papers.arxiv_2103_13632.charpolyCoeff_eq_zero_of_odd_of_spectrumMultiset_symm`: odd
  characteristic polynomial coefficients vanish when eigenvalues are symmetric about zero.
- `Papers.arxiv_2103_13632.isBipartite_of_spectrumMultiset_symm_of_odd`,
  `Papers.arxiv_2103_13632.isBipartite_of_spectrumMultiset_symm`: sufficient cycle-gain sum
  condition ensuring bipartiteness when eigenvalues are symmetric about zero, together with
  intended-domain non-vacuity (`isBipartite_witness_cycleGraph_four`) and sharpness
  (`sum_cyclesOfLength_c3MixedMatrix_three`) witnesses.
- `Papers.arxiv_2103_13632.isCospectral_of_forall_realGain_eq`,
  `Papers.arxiv_2103_13632.bowtiePhiMatrix`, `Papers.arxiv_2103_13632.bowtieGammaMatrix`,
  `Papers.arxiv_2103_13632.isCospectral_bowtiePhi_bowtieGamma`,
  `Papers.arxiv_2103_13632.realGain_bowtiePhi_ne_bowtieGamma`: cospectrality from equal cycle
  real gains, and the Figure 2 cospectral mixed bowtie counterexample to the converse.
- `Papers.arxiv_2103_13632.isCospectral_iff_forall_realGain_eq_of_le`,
  `Papers.arxiv_2103_13632.isCospectral_iff_forall_realGain_eq_of_isBalanced`,
  `Papers.arxiv_2103_13632.isCospectral_iff_isBalanced_of_isBalanced`,
  `Papers.arxiv_2103_13632.isCospectral_iff_forall_realGain_eq_of_const_on_length`:
  sufficient conditions characterizing when cospectral matrices in $\mathcal{H}_V(\Gamma)$ have
  equal real gains on every cycle.

## Source correspondence

- Theorem 2.11 (`main.tex:262-264`):
  `isBipartite_of_spectrumMultiset_symm_of_odd`, `isBipartite_of_spectrumMultiset_symm`.
- Observation and Figure 2 (`main.tex:266-363`):
  `isCospectral_of_forall_realGain_eq`, `bowtiePhiMatrix`, `bowtieGammaMatrix`,
  `isCospectral_bowtiePhi_bowtieGamma`, `realGain_bowtiePhi_ne_bowtieGamma`.
- Theorem 2.12 (`main.tex:368-387`): `isCospectral_iff_forall_realGain_eq_of_le`.
- Corollary 2.13 (`main.tex:389-393`):
  `isCospectral_iff_forall_realGain_eq_of_isBalanced`,
  `isCospectral_iff_isBalanced_of_isBalanced`.
- Theorem 2.14 (`main.tex:397-399`):
  `isCospectral_iff_forall_realGain_eq_of_const_on_length`.

## Formalization notes

In `main.tex:262-264` (`arXiv:2103.13632`, Theorem 2.11), the hypothesis
$\sum_{C \in \mathcal{C}_k(G_A)} \Re_A(C) \neq 0$ is quantified over cycle lengths `k` where
$\mathcal{C}_k(G_A)$ is nonempty; guarding `k` by `(cyclesOfLength (matrixGraph A) k).Nonempty`
(and in `isBipartite_of_spectrumMultiset_symm_of_odd` further restricting to odd `k`) weakens the
hypothesis and avoids empty-sum vacuity for lengths with no `k`-cycles in $G_A$ (inhabited on
`cycleGraph 4` via `isBipartite_witness_cycleGraph_four`).
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph

open Complex Matrix Polynomial
open scoped Finset

section BridgeHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma forall_realCycleGain_rel_of_forall_realGain_rel {G : SimpleGraph V}
    {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {R : ℝ → ℝ → Prop}
    (h : ∀ (u : V) (w : G.Walk u u), w.IsCycle → R (realGain A w) (realGain B w)) :
    ∀ c : Equiv.Perm V, IsGraphDicycle G c →
      R (realCycleGain A s(c, c⁻¹)) (realCycleGain B s(c, c⁻¹)) := by
  intro c hc
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by linarith [hc.three_le_card_support] : 0 < #c.support)
  obtain ⟨w, hw, _, hgain⟩ := dicycle_to_walk hc hu
  rw [realCycleGain_pair_inv hA, realCycleGain_pair_inv hB, ← hgain A, ← hgain B]
  exact h u w hw

private lemma forall_realGain_eq_of_forall_realCycleGain_eq {G : SimpleGraph V}
    {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ c : Equiv.Perm V, IsGraphDicycle G c →
      realCycleGain A s(c, c⁻¹) = realCycleGain B s(c, c⁻¹)) :
    ∀ (u : V) (w : G.Walk u u), w.IsCycle → realGain A w = realGain B w := by
  intro u w hw
  obtain ⟨c, hc, _, hgain⟩ := walk_to_dicycle hw
  have hc_eq := h c hc
  rw [realCycleGain_pair_inv hA, realCycleGain_pair_inv hB, hgain A, hgain B] at hc_eq
  exact hc_eq

end BridgeHelpers

section SpectralSymmetryAndBipartiteness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set $\mathcal{C}_k(G)$ of all undirected cycles `s(c, c⁻¹)` of length `k` in `G`. -/
@[expose] noncomputable def cyclesOfLength (G : SimpleGraph V) (k : ℕ) :
    Finset (Sym2 (Equiv.Perm V)) :=
  (@Finset.filter _ (fun c : Equiv.Perm V ↦ IsGraphDicycle G c ∧ #c.support = k)
    (Classical.decPred _) Finset.univ).image (fun c ↦ s(c, c⁻¹))

theorem cyclesOfLength_def (G : SimpleGraph V) (k : ℕ) :
    cyclesOfLength G k =
      (@Finset.filter _ (fun c : Equiv.Perm V ↦ IsGraphDicycle G c ∧ #c.support = k)
        (Classical.decPred _) Finset.univ).image (fun c ↦ s(c, c⁻¹)) := rfl

@[simp, grind =]
theorem mem_cyclesOfLength_iff {G : SimpleGraph V} {k : ℕ} {C : Sym2 (Equiv.Perm V)} :
    C ∈ cyclesOfLength G k ↔
      ∃ c, IsGraphDicycle G c ∧ #c.support = k ∧ C = s(c, c⁻¹) := by
  classical
  simp only [cyclesOfLength_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, ⟨hc, hlen⟩, hEq⟩ ↦ ⟨c, hc, hlen, hEq.symm⟩,
    fun ⟨c, hc, hlen, hEq⟩ ↦ ⟨c, ⟨hc, hlen⟩, hEq.symm⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma exists_loop_split_of_not_isPath {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : ¬ p.IsPath) :
    ∃ (x : V) (p₁ : G.Walk u x) (p₂ : G.Walk x x) (p₃ : G.Walk x v),
      ¬ p₂.Nil ∧ p = p₁.append (p₂.append p₃) := by
  induction p with
  | nil => exact (hp SimpleGraph.Walk.IsPath.nil).elim
  | @cons a b c hab q ih =>
    by_cases hq : q.IsPath
    · have ha_mem : a ∈ q.support := by
        by_contra ha_not; exact hp (SimpleGraph.Walk.IsPath.cons hq ha_not)
      obtain ⟨q₁, q₂, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp ha_mem
      exact ⟨a, .nil, SimpleGraph.Walk.cons hab q₁, q₂, by simp, rfl⟩
    · obtain ⟨x, p₁, p₂, p₃, hp₂, rfl⟩ := ih hq
      exact ⟨x, SimpleGraph.Walk.cons hab p₁, p₂, p₃, hp₂, rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma exists_odd_isCycle_of_not_isBipartite {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length := by
  classical
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at hnb
  push Not at hnb
  have hex : ∃ n : ℕ, ∃ (u : V) (w : G.Walk u u), w.length = n ∧ Odd w.length := by
    obtain ⟨u, w, hne⟩ := hnb; exact ⟨w.length, u, w, rfl, hne⟩
  let n₀ := Nat.find hex
  obtain ⟨u, w, hlen, hodd⟩ := Nat.find_spec hex
  have hmin : ∀ {x : V} (w' : G.Walk x x), Odd w'.length → n₀ ≤ w'.length :=
    fun {x} w' hw' ↦ Nat.find_min' hex ⟨x, w', rfl, hw'⟩
  cases w with
  | nil => simp at hodd
  | @cons _ b _ hab p =>
    refine ⟨u, Walk.cons hab p, ?_, hodd⟩
    have hp : p.IsPath := by
      by_contra hnot
      obtain ⟨x, p₁, p₂, p₃, hp₂, rfl⟩ := exists_loop_split_of_not_isPath p hnot
      let w' : G.Walk u u := Walk.cons hab (p₁.append p₃)
      have hp₂_pos : 0 < p₂.length := Walk.not_nil_iff_lt_length.mp hp₂
      have hw'_pos : 0 < w'.length := by simp [w']
      have hsum : (Walk.cons hab (p₁.append (p₂.append p₃))).length =
          w'.length + p₂.length := by simp only [w', Walk.length_cons, Walk.length_append]; omega
      have hodd_sum : Odd (w'.length + p₂.length) := by
        rw [← hsum, hlen]
        exact hlen ▸ hodd
      by_cases hodd' : Odd w'.length
      · have := hmin w' hodd'; omega
      · have hodd₂ : Odd p₂.length := by
          rcases hodd_sum with ⟨m, hm⟩
          rcases Nat.not_odd_iff_even.mp hodd' with ⟨k, hk⟩
          exact ⟨m - k, by omega⟩
        have := hmin p₂ hodd₂; omega
    have hlen3 : 3 ≤ (Walk.cons hab p).length := by
      have hp_pos : 0 < p.length := by
        cases p with
        | nil => exact absurd rfl hab.ne
        | cons _ _ => simp
      simp only [Walk.length_cons] at hodd ⊢; rcases hodd with ⟨m, hm⟩; omega
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]; exact ⟨by simpa using hp, hlen3⟩

/-- If the eigenvalue multiset of a Hermitian matrix `A` is symmetric about zero, then every
odd-indexed characteristic polynomial coefficient `charpolyCoeff A k` vanishes. -/
theorem charpolyCoeff_eq_zero_of_odd_of_spectrumMultiset_symm {A : Matrix V V ℂ}
    (hA : A.IsHermitian)
    (hsymm : (spectrumMultiset hA).map (fun x ↦ -x) = spectrumMultiset hA)
    {k : ℕ} (hk : Odd k) : charpolyCoeff A k = 0 := by
  by_cases hle : k ≤ Fintype.card V
  · have hcomp : A.charpoly.comp (-X) = C ((-1 : ℂ) ^ Fintype.card V) * A.charpoly := by
      have hprod : A.charpoly =
          ((spectrumMultiset hA).map (fun x : ℝ ↦ X - C (x : ℂ))).prod := by
        rw [hA.charpoly_eq, spectrumMultiset_def, Multiset.map_map]; rfl
      have hcomp1 : A.charpoly.comp (-X) = ∏ i : V, (-(X + C (hA.eigenvalues i : ℂ))) := by
        rw [hA.charpoly_eq, Polynomial.prod_comp]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [sub_eq_add_neg]; ring
      have hcomp2 : (∏ i : V, (-(X + C (hA.eigenvalues i : ℂ)))) =
          C ((-1 : ℂ) ^ Fintype.card V) * ∏ i : V, (X - C ((-(hA.eigenvalues i) : ℝ) : ℂ)) := by
        have hneg : ∀ i : V, -(X + C (hA.eigenvalues i : ℂ)) =
            (-1 : ℂ[X]) * (X - C ((-(hA.eigenvalues i) : ℝ) : ℂ)) := fun i ↦ by
          simp [sub_eq_add_neg]
        simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; simp
      have hprod_neg : ∏ i : V, (X - C ((-(hA.eigenvalues i) : ℝ) : ℂ)) = A.charpoly := by
        have h1 : ∏ i : V, (X - C ((-(hA.eigenvalues i) : ℝ) : ℂ)) =
            (((spectrumMultiset hA).map (fun x ↦ -x)).map
              (fun x : ℝ ↦ X - C (x : ℂ))).prod := by
          rw [spectrumMultiset_def, Multiset.map_map, Multiset.map_map]; rfl
        rw [h1, hsymm, ← hprod]
      rw [hcomp1, hcomp2, hprod_neg]
    have hcoeff_comp : ∀ (p : ℂ[X]) (m : ℕ),
        (p.comp (-X)).coeff m = (-1 : ℂ) ^ m * p.coeff m := by
      intro p m; conv_lhs => rw [p.as_sum_range]
      rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff, Finset.sum_congr rfl (fun i _ ↦ by
        rw [Polynomial.monomial_comp, show C (p.coeff i) * (-X) ^ i =
          C ((-1 : ℂ) ^ i * p.coeff i) * X ^ i from by
          rw [show (-X : ℂ[X]) = C (-1 : ℂ) * X by simp, mul_pow, ← map_pow]
          ring_nf; simp [mul_comm],
          Polynomial.coeff_C_mul_X_pow])]
      simp only [Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hm
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hEq := congrArg (fun p : ℂ[X] ↦ p.coeff (Fintype.card V - k)) hcomp
    rw [hcoeff_comp, Polynomial.coeff_C_mul, ← charpolyCoeff_of_le A hle] at hEq
    have hpow : (-1 : ℂ) ^ Fintype.card V = -((-1 : ℂ) ^ (Fintype.card V - k)) := by
      nth_rw 1 [← Nat.sub_add_cancel hle]; rw [pow_add, hk.neg_one_pow, mul_neg_one]
    rw [hpow, neg_mul, ← mul_neg] at hEq
    have hneg := mul_left_cancel₀
      (pow_ne_zero (Fintype.card V - k) (by norm_num : (-1 : ℂ) ≠ 0)) hEq
    have htwo : (2 : ℂ) * charpolyCoeff A k = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  · exact charpolyCoeff_of_gt A (Nat.lt_of_not_le hle)

private lemma isElementarySubgraph_singleCycle {G : SimpleGraph V} {k : ℕ} {c : Equiv.Perm V}
    (hc : IsGraphDicycle G c) (hlen : #c.support = k) :
    IsElementarySubgraph G k ⟨∅, {s(c, c⁻¹)}⟩ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ hC ↦ ⟨c, hc, Finset.mem_singleton.mp hC⟩,
    fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ h₁ _ h₂ hne ↦
      (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim,
    fun _ h ↦ (Finset.notMem_empty _ h).elim,
    by simpa [ElementarySubgraph.verts_def, cycleSupport_pair_inv] using hlen⟩

private lemma eq_singleCycle_of_cycleSupport_eq_verts {G : SimpleGraph V} {l : ℕ}
    {H : ElementarySubgraph V} (hH : IsElementarySubgraph G l H)
    {C : Sym2 (Equiv.Perm V)} (hC : C ∈ H.cycles) (hEq : cycleSupport C = H.verts) :
    H = ⟨∅, {C}⟩ := by
  have hedges : H.edges = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    have hnd := G.not_isDiag_of_mem_edgeSet (hH.1 e he)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [Sym2.card_toFinset_of_not_isDiag e hnd]; decide : 0 < #e.toFinset)
    have huC : u ∈ cycleSupport C := by
      rw [hEq, ElementarySubgraph.verts_def]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, hu⟩)
    exact Finset.disjoint_left.mp (hH.2.2.2.2.1 he hC) hu huC
  have hcycles : H.cycles = {C} := by
    ext C'; rw [Finset.mem_singleton]
    refine ⟨fun hC' ↦ ?_, fun hCeq ↦ hCeq ▸ hC⟩
    by_contra hne
    obtain ⟨c', hc', rfl⟩ := hH.2.1 C' hC'
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by linarith [hc'.three_le_card_support] : 0 < #c'.support)
    have hu' : u ∈ cycleSupport s(c', c'⁻¹) := by rwa [cycleSupport_pair_inv]
    have huC : u ∈ cycleSupport C := by
      rw [hEq, ElementarySubgraph.verts_def]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s(c', c'⁻¹), hC', hu'⟩)
    exact Finset.disjoint_left.mp (hH.2.2.2.1 hC' hC hne) hu' huC
  exact ElementarySubgraph.ext hedges hcycles

private lemma card_verts_elementarySubgraph {G : SimpleGraph V} {l : ℕ}
    {H : ElementarySubgraph V} (hH : IsElementarySubgraph G l H) :
    l = 2 * #H.edges + ∑ C ∈ H.cycles, #(cycleSupport C) := by
  rw [← hH.2.2.2.2.2, ElementarySubgraph.verts_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_biUnion (fun _ he₁ _ he₂ hne ↦ hH.2.2.1 he₁ he₂ hne),
      Finset.card_biUnion (fun _ hC₁ _ hC₂ hne ↦ hH.2.2.2.1 hC₁ hC₂ hne)]
    congr 1
    have htwo : ∑ e ∈ H.edges, #e.toFinset = ∑ _e ∈ H.edges, 2 := Finset.sum_congr rfl fun e he ↦
      Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hH.1 e he))
    rw [htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  · exact Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hu1
      obtain ⟨C, hC, huC⟩ := Finset.mem_biUnion.mp hu2
      exact Finset.disjoint_left.mp (hH.2.2.2.2.1 he hC) hue huC

private lemma elementarySubgraph_eq_single_of_odd_min {G : SimpleGraph V} {g : ℕ}
    (hodd : Odd g) (hmin : ∀ c, IsGraphDicycle G c → Odd #c.support → g ≤ #c.support)
    {H : ElementarySubgraph V} (hH : IsElementarySubgraph G g H) :
    ∃ C ∈ cyclesOfLength G g, H = ⟨∅, {C}⟩ := by
  have hsum := card_verts_elementarySubgraph hH
  have hex : ∃ C ∈ H.cycles, Odd #(cycleSupport C) := by
    by_contra hall; push Not at hall
    have hev_sum : Even (∑ C ∈ H.cycles, #(cycleSupport C)) := by
      have : ∀ S : Finset (Sym2 (Equiv.Perm V)),
          (∀ C ∈ S, Even #(cycleSupport C)) → Even (∑ C ∈ S, #(cycleSupport C)) := by
        intro S hS; induction S using Finset.induction_on with
        | empty => simp
        | @insert x S hx ih =>
          rw [Finset.sum_insert hx]
          exact (hS x (Finset.mem_insert_self x S)).add
            (ih fun C hC ↦ hS C (Finset.mem_insert_of_mem hC))
      exact this H.cycles fun C hC ↦ hall C hC
    exact (Nat.not_even_iff_odd.mpr hodd) (hsum ▸ (even_two_mul #H.edges).add hev_sum)
  obtain ⟨C, hC, hCodd⟩ := hex
  obtain ⟨c, hc, rfl⟩ := hH.2.1 C hC
  rw [cycleSupport_pair_inv] at hCodd
  have hsub : cycleSupport s(c, c⁻¹) ⊆ H.verts := by
    rw [ElementarySubgraph.verts_def]
    exact Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem cycleSupport hC)
  have hEq : cycleSupport s(c, c⁻¹) = H.verts :=
    Finset.eq_of_subset_of_card_le hsub
      (hH.2.2.2.2.2.le.trans (by rw [cycleSupport_pair_inv]; exact hmin c hc hCodd))
  exact ⟨s(c, c⁻¹), mem_cyclesOfLength_iff.mpr
    ⟨c, hc, by rw [← cycleSupport_pair_inv, hEq, hH.2.2.2.2.2], rfl⟩,
    eq_singleCycle_of_cycleSupport_eq_verts hH hC hEq⟩

/-- **Spectral-symmetry bipartiteness criterion (odd-cycle version)**: if `A ∈ ℋ_V(Γ)` has
eigenvalues symmetric about zero and every nonempty odd-length cycle set $\mathcal{C}_k(G_A)$ has
nonzero real-gain sum, then `matrixGraph A` is bipartite. -/
theorem isBipartite_of_spectrumMultiset_symm_of_odd {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A)
    (hsymm : (spectrumMultiset hA.isHermitian).map (fun x ↦ -x) =
      spectrumMultiset hA.isHermitian)
    (hodd : ∀ k, Odd k → (cyclesOfLength (matrixGraph A) k).Nonempty →
      ∑ C ∈ cyclesOfLength (matrixGraph A) k, realCycleGain A C ≠ 0) :
    (matrixGraph A).IsBipartite := by
  classical
  by_contra hnb
  have hex : ∃ k : ℕ, Odd k ∧ (cyclesOfLength (matrixGraph A) k).Nonempty := by
    obtain ⟨u, w, hw, hw_odd⟩ := exists_odd_isCycle_of_not_isBipartite hnb
    obtain ⟨c, hc, hlen, _⟩ := walk_to_dicycle hw
    exact ⟨w.length, hw_odd, ⟨s(c, c⁻¹), mem_cyclesOfLength_iff.mpr ⟨c, hc, hlen, rfl⟩⟩⟩
  let g := Nat.find hex
  obtain ⟨hg_odd, hg_ne⟩ := Nat.find_spec hex
  have hg_min : ∀ c, IsGraphDicycle (matrixGraph A) c → Odd #c.support → g ≤ #c.support :=
    fun c hc hcodd ↦ Nat.find_min' hex
      ⟨hcodd, ⟨s(c, c⁻¹), mem_cyclesOfLength_iff.mpr ⟨c, hc, rfl, rfl⟩⟩⟩
  have hcoeff_zero : charpolyCoeff A g = 0 :=
    charpolyCoeff_eq_zero_of_odd_of_spectrumMultiset_symm hA.isHermitian hsymm hg_odd
  have hcoeff_sum : charpolyCoeff A g =
      (-2 : ℂ) * ((∑ C ∈ cyclesOfLength (matrixGraph A) g, realCycleGain A C : ℝ) : ℂ) := by
    rw [charpolyCoeff_eq_sum_elementarySubgraphs hA g]
    have hbij :
        ∑ H ∈ elementarySubgraphs (matrixGraph A) g,
            (-1 : ℂ) ^ H.compCount * (2 : ℂ) ^ H.cycleCount *
              ∏ C ∈ H.cycles, ((realCycleGain A C : ℝ) : ℂ) =
          ∑ C ∈ cyclesOfLength (matrixGraph A) g, (-2 : ℂ) * ((realCycleGain A C : ℝ) : ℂ) := by
      symm
      refine Finset.sum_nbij (fun C : Sym2 (Equiv.Perm V) ↦ (⟨∅, {C}⟩ : ElementarySubgraph V))
        (fun C hC ↦ by
          obtain ⟨c, hc, hlen, rfl⟩ := mem_cyclesOfLength_iff.mp hC
          exact mem_elementarySubgraphs_iff.mpr (isElementarySubgraph_singleCycle hc hlen))
        (fun _ _ _ _ hEq ↦ Finset.singleton_injective (congrArg ElementarySubgraph.cycles hEq))
        (fun H hH ↦ by
          obtain ⟨C, hC, hHEq⟩ := elementarySubgraph_eq_single_of_odd_min hg_odd hg_min
            (mem_elementarySubgraphs_iff.mp hH)
          exact ⟨C, Finset.mem_coe.mpr hC, hHEq.symm⟩)
        (fun C _ ↦ by
          simp [ElementarySubgraph.compCount_def, ElementarySubgraph.cycleCount_def])
    rw [hbij, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hcoeff_zero] at hcoeff_sum
  exact hodd g hg_odd hg_ne (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp hcoeff_sum.symm).resolve_left (by norm_num)))

/-- **Spectral-symmetry bipartiteness criterion**: if `A ∈ ℋ_V(Γ)` has eigenvalues symmetric about
zero and `∑_{C ∈ C_k(G_A)} ℜ_A(C) ≠ 0` for every `k` with `C_k(G_A)` nonempty, then
`matrixGraph A` is bipartite. -/
theorem isBipartite_of_spectrumMultiset_symm {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A)
    (hsymm : (spectrumMultiset hA.isHermitian).map (fun x ↦ -x) =
      spectrumMultiset hA.isHermitian)
    (hcycles : ∀ k, (cyclesOfLength (matrixGraph A) k).Nonempty →
      ∑ C ∈ cyclesOfLength (matrixGraph A) k, realCycleGain A C ≠ 0) :
    (matrixGraph A).IsBipartite :=
  isBipartite_of_spectrumMultiset_symm_of_odd hA hsymm fun k _ hne ↦ hcycles k hne

/-- Intended-domain non-vacuity witness: the adjacency matrix of `cycleGraph 4` belongs to
$\mathcal{H}_4(\{1\})$, has eigenvalues symmetric about zero, has nonempty cycle set of length `4`
with nonzero cycle-gain sum for every nonempty `cyclesOfLength`, and is bipartite. -/
theorem isBipartite_witness_cycleGraph_four :
    let A : Matrix (Fin 4) (Fin 4) ℂ := (cycleGraph 4).adjMatrix ℂ
    ∃ hA : InHermitianGainSet (⊥ : Subgroup Circle) A,
      matrixGraph A = cycleGraph 4 ∧ (cyclesOfLength (matrixGraph A) 4).Nonempty ∧
      (∀ k, (cyclesOfLength (matrixGraph A) k).Nonempty →
        ∑ C ∈ cyclesOfLength (matrixGraph A) k, realCycleGain A C ≠ 0) ∧
      ((spectrumMultiset hA.isHermitian).map (fun x ↦ -x) = spectrumMultiset hA.isHermitian) ∧
      (matrixGraph A).IsBipartite := by
  intro A
  have hA : InHermitianGainSet (⊥ : Subgroup Circle) A := by
    refine inHermitianGainSet_iff.mpr ⟨?_, fun v ↦ by simp [A], fun u v ↦ ?_⟩
    · ext u v
      simp [A, Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
    · simp only [A, SimpleGraph.adjMatrix_apply]; split_ifs
      · right; exact ⟨1, rfl⟩
      · left; rfl
  have hG : matrixGraph A = cycleGraph 4 := by
    ext u v; rw [hA.matrixGraph_adj_iff]
    simp only [A, SimpleGraph.adjMatrix_apply]; split_ifs with h <;> simp [h]
  have hne4 : (cyclesOfLength (matrixGraph A) 4).Nonempty := by
    have hcyc4 : IsGraphDicycle (matrixGraph A) (finRotate 4) :=
      ⟨isCycle_finRotate, by simp [support_finRotate], fun u _ ↦ by
        rw [hG]; fin_cases u <;> decide⟩
    exact ⟨s(finRotate 4, (finRotate 4)⁻¹), mem_cyclesOfLength_iff.mpr
      ⟨finRotate 4, hcyc4, by simp [support_finRotate], rfl⟩⟩
  have hbip : (matrixGraph A).IsBipartite := by
    rw [hG]
    refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 4 ↦ (⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
      fun {u v} huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  refine ⟨hA, hG, hne4, fun k hne ↦ ?_, spectrumMultiset_symm_of_isBipartite hA hbip, hbip⟩
  have hpos : ∀ C ∈ cyclesOfLength (matrixGraph A) k, realCycleGain A C = 1 := fun C hC ↦ by
    obtain ⟨c, hc, -, rfl⟩ := mem_cyclesOfLength_iff.mp hC
    rw [realCycleGain_pair_inv hA.isHermitian]
    have h1 : dicycleGain A c = 1 := by
      rw [dicycleGain_def]
      exact Finset.prod_eq_one fun u hu ↦ by
        have hadj := (hG ▸ hc.adj_apply hu); simp [A, SimpleGraph.adjMatrix_apply, hadj]
    simp [h1]
  rw [Finset.sum_congr rfl hpos, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero hne)

/-- Sharpness witness using Figure 1 (`c3MixedMatrix`): although `c3MixedMatrix` has eigenvalues
symmetric about zero, its `3`-cycles have real-gain sum `0`. -/
theorem sum_cyclesOfLength_c3MixedMatrix_three :
    ∑ C ∈ cyclesOfLength (matrixGraph c3MixedMatrix) 3, realCycleGain c3MixedMatrix C = 0 := by
  refine Finset.sum_eq_zero fun C hC ↦ ?_
  obtain ⟨c, hc, hlen, rfl⟩ := mem_cyclesOfLength_iff.mp hC
  rw [realCycleGain_pair_inv c3MixedMatrix_isHermitian]
  have hsupp : c.support = Finset.univ := Finset.eq_univ_of_card c.support (by simpa using hlen)
  have hu0 : (0 : Fin 3) ∈ c.support := hsupp ▸ Finset.mem_univ 0
  have hc0 : c 0 ≠ 0 := Equiv.Perm.mem_support.mp hu0
  have hc1 : c 1 ≠ 1 := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ 1)
  have hc2 : c 2 ≠ 2 := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ 2)
  have hcc0 : c (c 0) ≠ 0 := hc.apply_apply_ne_self hu0
  have hfr0 : (finRotate 3 : Equiv.Perm (Fin 3)) 0 = 1 := rfl
  have hfr1 : (finRotate 3 : Equiv.Perm (Fin 3)) 1 = 2 := rfl
  have hfr2 : (finRotate 3 : Equiv.Perm (Fin 3)) 2 = 0 := rfl
  have hgain_rot : dicycleGain c3MixedMatrix (finRotate 3) = Complex.I := by
    rw [dicycleGain_def, support_finRotate, Fin.prod_univ_three, hfr0, hfr1, hfr2]
    simp [c3MixedMatrix_def]
  have hrot : c = finRotate 3 ∨ c = (finRotate 3)⁻¹ := by
    match h0 : c 0 with
    | 0 => exact absurd h0 hc0
    | 1 =>
      left
      have h1 : c 1 = 2 := by
        match h1' : c 1 with
        | 0 => exact absurd (h0 ▸ h1') hcc0
        | 1 => exact absurd h1' hc1
        | 2 => rfl
      have h2 : c 2 = 0 := by
        match h2' : c 2 with
        | 0 => rfl
        | 1 => exfalso; exact (by decide : (2 : Fin 3) ≠ 0) (c.injective (h2'.trans h0.symm))
        | 2 => exact absurd h2' hc2
      ext i; fin_cases i
      · exact congrArg Fin.val (h0.trans hfr0.symm)
      · exact congrArg Fin.val (h1.trans hfr1.symm)
      · exact congrArg Fin.val (h2.trans hfr2.symm)
    | 2 =>
      right
      have h2 : c 2 = 1 := by
        match h2' : c 2 with
        | 0 => exact absurd (h0 ▸ h2') hcc0
        | 1 => rfl
        | 2 => exact absurd h2' hc2
      have h1 : c 1 = 0 := by
        match h1' : c 1 with
        | 0 => rfl
        | 1 => exact absurd h1' hc1
        | 2 => exfalso; exact (by decide : (1 : Fin 3) ≠ 0) (c.injective (h1'.trans h0.symm))
      ext i; fin_cases i
      · exact congrArg Fin.val (h0.trans (Equiv.Perm.inv_eq_iff_eq.mpr hfr2.symm).symm)
      · exact congrArg Fin.val (h1.trans (Equiv.Perm.inv_eq_iff_eq.mpr hfr0.symm).symm)
      · exact congrArg Fin.val (h2.trans (Equiv.Perm.inv_eq_iff_eq.mpr hfr1.symm).symm)
  rcases hrot with rfl | rfl
  · rw [hgain_rot, Complex.I_re]
  · rw [dicycleGain_inv_of_isHermitian c3MixedMatrix_isHermitian, Complex.star_def,
      Complex.conj_re, hgain_rot, Complex.I_re]

end SpectralSymmetryAndBipartiteness

section ObservationAndFigureTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If two Hermitian gain matrices `A, B ∈ ℋ_V(Γ)` share the same underlying graph `G` and assign
the same real gain to every cycle of `G`, then `A` and `B` are cospectral. -/
theorem isCospectral_of_forall_realGain_eq {Γ : Subgroup Circle} {G : SimpleGraph V}
    {A B : Matrix V V ℂ} (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G)
    (hre : ∀ (u : V) (c : G.Walk u u), c.IsCycle → realGain A c = realGain B c) :
    IsCospectral A B := by
  rw [isCospectral_iff, charpoly_eq_iff_charpolyCoeff_eq]
  intro k
  rw [charpolyCoeff_eq_sum_elementarySubgraphs hA k, charpolyCoeff_eq_sum_elementarySubgraphs hB k,
    hGA, hGB]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hH' := mem_elementarySubgraphs_iff.mp hH
  congr 1; refine Finset.prod_congr rfl fun C hC ↦ ?_
  obtain ⟨c, hc, rfl⟩ := hH'.2.1 C hC
  exact congrArg Complex.ofReal
    (forall_realCycleGain_rel_of_forall_realGain_rel hA.isHermitian hB.isHermitian hre c hc)

/-- Hermitian adjacency matrix of the Figure 2 mixed bowtie graph $G^\phi$ on `Fin 5`
(vertices `1..5` indexed by `0..4`), with directed edges `0 → 1`, `1 → 2`, `1 → 3`, `4 → 3`
and undirected edges `0 — 2`, `1 — 4`. -/
@[expose] def bowtiePhiMatrix : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 | 1, 2 | 1, 3 | 4, 3 => I
    | 1, 0 | 2, 1 | 3, 1 | 3, 4 => -I
    | 0, 2 | 2, 0 | 1, 4 | 4, 1 => 1
    | _, _ => 0

theorem bowtiePhiMatrix_def :
    bowtiePhiMatrix = Matrix.of fun (i j : Fin 5) ↦ match i.1, j.1 with
      | 0, 1 | 1, 2 | 1, 3 | 4, 3 => I
      | 1, 0 | 2, 1 | 3, 1 | 3, 4 => -I
      | 0, 2 | 2, 0 | 1, 4 | 4, 1 => 1
      | _, _ => 0 := rfl

/-- Hermitian adjacency matrix of the Figure 2 mixed bowtie graph $G^\gamma$ on `Fin 5`
(vertices `1..5` indexed by `0..4`), with directed edges `0 → 1`, `1 → 3` and undirected edges
`0 — 2`, `1 — 2`, `1 — 4`, `3 — 4`. -/
@[expose] def bowtieGammaMatrix : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 | 1, 3 => I
    | 1, 0 | 3, 1 => -I
    | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 1, 4 | 4, 1 | 3, 4 | 4, 3 => 1
    | _, _ => 0

theorem bowtieGammaMatrix_def :
    bowtieGammaMatrix = Matrix.of fun (i j : Fin 5) ↦ match i.1, j.1 with
      | 0, 1 | 1, 3 => I
      | 1, 0 | 3, 1 => -I
      | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 1, 4 | 4, 1 | 3, 4 | 4, 3 => 1
      | _, _ => 0 := rfl

private lemma bowtie_inHermitianGainSet_aux (M : Matrix (Fin 5) (Fin 5) ℂ)
    (hherm : M.IsHermitian) (hdiag : ∀ v, M v v = 0)
    (hent : ∀ u v, M u v = 0 ∨ M u v = 1 ∨ M u v = Complex.I ∨ M u v = -Complex.I) :
    InHermitianGainSet (⊤ : Subgroup Circle) M := by
  refine inHermitianGainSet_iff.mpr ⟨hherm, hdiag, fun u v ↦ ?_⟩
  rcases hent u v with h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨⟨1, Subgroup.mem_top _⟩, h.symm⟩
  · exact Or.inr ⟨⟨⟨Complex.I, by simp [Submonoid.unitSphere]⟩, Subgroup.mem_top _⟩, h.symm⟩
  · exact Or.inr ⟨⟨⟨-Complex.I, by simp [Submonoid.unitSphere]⟩, Subgroup.mem_top _⟩, h.symm⟩

/-- `bowtiePhiMatrix` belongs to $\mathcal{H}_5(S^1)$. -/
theorem bowtiePhiMatrix_inHermitianGainSet :
    InHermitianGainSet (⊤ : Subgroup Circle) bowtiePhiMatrix := by
  refine bowtie_inHermitianGainSet_aux bowtiePhiMatrix ?_
    (fun v ↦ by fin_cases v <;> simp [bowtiePhiMatrix]) (fun u v ↦ ?_)
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bowtiePhiMatrix]
  · fin_cases u <;> fin_cases v <;> simp [bowtiePhiMatrix]

/-- `bowtieGammaMatrix` belongs to $\mathcal{H}_5(S^1)$. -/
theorem bowtieGammaMatrix_inHermitianGainSet :
    InHermitianGainSet (⊤ : Subgroup Circle) bowtieGammaMatrix := by
  refine bowtie_inHermitianGainSet_aux bowtieGammaMatrix ?_
    (fun v ↦ by fin_cases v <;> simp [bowtieGammaMatrix]) (fun u v ↦ ?_)
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bowtieGammaMatrix]
  · fin_cases u <;> fin_cases v <;> simp [bowtieGammaMatrix]

/-- `bowtiePhiMatrix` and `bowtieGammaMatrix` have the same underlying simple graph. -/
theorem matrixGraph_bowtiePhiMatrix_eq_bowtieGammaMatrix :
    matrixGraph bowtiePhiMatrix = matrixGraph bowtieGammaMatrix := by
  ext u v
  rw [bowtiePhiMatrix_inHermitianGainSet.matrixGraph_adj_iff,
    bowtieGammaMatrix_inHermitianGainSet.matrixGraph_adj_iff]
  fin_cases u <;> fin_cases v <;>
    simp [bowtiePhiMatrix_def, bowtieGammaMatrix_def, Complex.I_ne_zero]

/-- The characteristic polynomial of `bowtiePhiMatrix` is $X^5 - 6X^3 + 5X$. -/
theorem charpoly_bowtiePhiMatrix :
    bowtiePhiMatrix.charpoly = X ^ 5 - 6 * X ^ 3 + 5 * X := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
    Matrix.det_succ_row _ (Fin.last 3)]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Matrix.charmatrix_apply, bowtiePhiMatrix, Matrix.of_apply,
    Matrix.diagonal_apply, Fin.isValue]
  norm_num [Fin.succAbove, Fin.last]
  have hI2 : C (Complex.I : ℂ) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hI4 : C (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  ring_nf
  simp only [hI2, hI4]
  ring

/-- The characteristic polynomial of `bowtieGammaMatrix` is $X^5 - 6X^3 + 5X$. -/
theorem charpoly_bowtieGammaMatrix :
    bowtieGammaMatrix.charpoly = X ^ 5 - 6 * X ^ 3 + 5 * X := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
    Matrix.det_succ_row _ (Fin.last 3)]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, Matrix.charmatrix_apply, bowtieGammaMatrix, Matrix.of_apply,
    Matrix.diagonal_apply, Fin.isValue]
  norm_num [Fin.succAbove, Fin.last]
  have hI2 : C (Complex.I : ℂ) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  ring_nf
  simp only [hI2]
  ring

/-- The two Figure 2 mixed bowtie matrices `bowtiePhiMatrix` and `bowtieGammaMatrix` are
cospectral. -/
theorem isCospectral_bowtiePhi_bowtieGamma :
    IsCospectral bowtiePhiMatrix bowtieGammaMatrix := by
  rw [isCospectral_iff, charpoly_bowtiePhiMatrix, charpoly_bowtieGammaMatrix]

/-- The `3`-cycle `0 → 1 → 2 → 0` (`123` in 1-based vertex labels) in the Figure 2 bowtie graph. -/
def bowtieTriangle : (matrixGraph bowtiePhiMatrix).Walk (0 : Fin 5) 0 :=
  have h01 : (matrixGraph bowtiePhiMatrix).Adj 0 1 :=
    bowtiePhiMatrix_inHermitianGainSet.matrixGraph_adj_iff.mpr
      (by simp [bowtiePhiMatrix_def, Complex.I_ne_zero])
  have h12 : (matrixGraph bowtiePhiMatrix).Adj 1 2 :=
    bowtiePhiMatrix_inHermitianGainSet.matrixGraph_adj_iff.mpr
      (by simp [bowtiePhiMatrix_def, Complex.I_ne_zero])
  have h20 : (matrixGraph bowtiePhiMatrix).Adj 2 0 :=
    bowtiePhiMatrix_inHermitianGainSet.matrixGraph_adj_iff.mpr (by simp [bowtiePhiMatrix_def])
  Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))

/-- `bowtieTriangle` is a cycle in `matrixGraph bowtiePhiMatrix`. -/
theorem bowtieTriangle_isCycle : bowtieTriangle.IsCycle := by
  rw [bowtieTriangle, Walk.cons_isCycle_iff]
  refine ⟨?_, by decide⟩
  simp [Walk.isPath_def]

/-- Along `bowtieTriangle`, `bowtiePhiMatrix` has gain `-1` (real gain `-1`), whereas
`bowtieGammaMatrix` has gain `I` (real gain `0`). -/
theorem realGain_bowtiePhi_ne_bowtieGamma :
    let wΓ : (matrixGraph bowtieGammaMatrix).Walk (0 : Fin 5) 0 :=
      bowtieTriangle.mapLe matrixGraph_bowtiePhiMatrix_eq_bowtieGammaMatrix.le
    walkGain bowtiePhiMatrix bowtieTriangle = -1 ∧
      walkGain bowtieGammaMatrix wΓ = Complex.I ∧
      realGain bowtiePhiMatrix bowtieTriangle ≠ realGain bowtieGammaMatrix wΓ := by
  intro wΓ
  have hphi : walkGain bowtiePhiMatrix bowtieTriangle = -1 := by
    rw [bowtieTriangle, walkGain_cons, walkGain_cons, walkGain_cons, walkGain_nil]
    simp [bowtiePhiMatrix_def]
  have hgam : walkGain bowtieGammaMatrix wΓ = Complex.I := by
    rw [show wΓ = bowtieTriangle.mapLe matrixGraph_bowtiePhiMatrix_eq_bowtieGammaMatrix.le from rfl,
      walkGain_mapLe, bowtieTriangle, walkGain_cons, walkGain_cons, walkGain_cons, walkGain_nil]
    simp [bowtieGammaMatrix_def]
  refine ⟨hphi, hgam, ?_⟩
  rw [realGain_def, realGain_def, hphi, hgam]; norm_num

end ObservationAndFigureTwo

section CospectralityCharacterizations

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_cyclesOfLength_realCycleGain_eq_of_lt {Γ : Subgroup Circle}
    {G : SimpleGraph V} {A B : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G)
    (hcos : IsCospectral A B) (l : ℕ)
    (ih : ∀ m < l, ∀ C ∈ cyclesOfLength G m, realCycleGain A C = realCycleGain B C) :
    ∑ C ∈ cyclesOfLength G l, realCycleGain A C =
      ∑ C ∈ cyclesOfLength G l, realCycleGain B C := by
  classical
  by_cases hl : l < 3
  · have hEmpty : cyclesOfLength G l = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun C hC ↦ by
      obtain ⟨c, hc, hlen, -⟩ := mem_cyclesOfLength_iff.mp hC; linarith [hc.three_le_card_support]
    simp [hEmpty]
  · have hcoeff : charpolyCoeff A l = charpolyCoeff B l :=
      (charpoly_eq_iff_charpolyCoeff_eq A B).mp (isCospectral_iff.mp hcos) l
    rw [charpolyCoeff_eq_sum_elementarySubgraphs hA l,
      charpolyCoeff_eq_sum_elementarySubgraphs hB l, hGA, hGB] at hcoeff
    let isSingle : ElementarySubgraph V → Prop := fun H ↦ H.edges = ∅ ∧ H.cycleCount = 1
    rw [← Finset.sum_filter_add_sum_filter_not (elementarySubgraphs G l) isSingle,
      ← Finset.sum_filter_add_sum_filter_not (elementarySubgraphs G l) isSingle] at hcoeff
    have hother :
        ∑ H ∈ (elementarySubgraphs G l).filter (fun H ↦ ¬ isSingle H),
            (-1 : ℂ) ^ H.compCount * (2 : ℂ) ^ H.cycleCount *
              ∏ C ∈ H.cycles, ((realCycleGain A C : ℝ) : ℂ) =
          ∑ H ∈ (elementarySubgraphs G l).filter (fun H ↦ ¬ isSingle H),
            (-1 : ℂ) ^ H.compCount * (2 : ℂ) ^ H.cycleCount *
              ∏ C ∈ H.cycles, ((realCycleGain B C : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      obtain ⟨hHm, hnot⟩ := Finset.mem_filter.mp hH
      have hH' := mem_elementarySubgraphs_iff.mp hHm; congr 1
      refine Finset.prod_congr rfl fun C hC ↦ ?_
      obtain ⟨c, hc, rfl⟩ := hH'.2.1 C hC
      have hsub : cycleSupport s(c, c⁻¹) ⊆ H.verts := by
        rw [ElementarySubgraph.verts_def]
        exact Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem cycleSupport hC)
      have hlt : #c.support < l := by
        have hle : #c.support ≤ l := by
          rw [← cycleSupport_pair_inv, ← hH'.2.2.2.2.2]; exact Finset.card_le_card hsub
        refine lt_of_le_of_ne hle fun hEq_len ↦ hnot ?_
        have hEq_verts : cycleSupport s(c, c⁻¹) = H.verts :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [cycleSupport_pair_inv, hEq_len, hH'.2.2.2.2.2])
        simp [isSingle, eq_singleCycle_of_cycleSupport_eq_verts hH' hC hEq_verts,
          ElementarySubgraph.cycleCount_def]
      exact congrArg Complex.ofReal
        (ih #c.support hlt s(c, c⁻¹) (mem_cyclesOfLength_iff.mpr ⟨c, hc, rfl, rfl⟩))
    have hsingleEq :
        ∑ H ∈ (elementarySubgraphs G l).filter isSingle,
            (-1 : ℂ) ^ H.compCount * (2 : ℂ) ^ H.cycleCount *
              ∏ C ∈ H.cycles, ((realCycleGain A C : ℝ) : ℂ) =
          ∑ H ∈ (elementarySubgraphs G l).filter isSingle,
            (-1 : ℂ) ^ H.compCount * (2 : ℂ) ^ H.cycleCount *
              ∏ C ∈ H.cycles, ((realCycleGain B C : ℝ) : ℂ) := by
      linear_combination hcoeff - hother
    have hsingleSum : ∀ M : Matrix V V ℂ,
        ∑ H ∈ (elementarySubgraphs G l).filter isSingle,
            (-1 : ℂ) ^ H.compCount * (2 : ℂ) ^ H.cycleCount *
              ∏ C ∈ H.cycles, ((realCycleGain M C : ℝ) : ℂ) =
          (-2 : ℂ) * ((∑ C ∈ cyclesOfLength G l, realCycleGain M C : ℝ) : ℂ) := by
      intro M; push_cast; rw [Finset.mul_sum]; symm
      refine Finset.sum_nbij (fun C : Sym2 (Equiv.Perm V) ↦ (⟨∅, {C}⟩ : ElementarySubgraph V))
        (fun C hC ↦ by
          obtain ⟨c, hc, hlen, rfl⟩ := mem_cyclesOfLength_iff.mp hC
          exact Finset.mem_filter.mpr ⟨mem_elementarySubgraphs_iff.mpr
            (isElementarySubgraph_singleCycle hc hlen),
            by simp [isSingle, ElementarySubgraph.cycleCount_def]⟩)
        (fun _ _ _ _ hEq ↦ Finset.singleton_injective (congrArg ElementarySubgraph.cycles hEq))
        (fun H hH ↦ by
          obtain ⟨hHm, hs⟩ := Finset.mem_filter.mp hH
          have hH' := mem_elementarySubgraphs_iff.mp hHm
          obtain ⟨hsE, hsC⟩ := hs
          rw [ElementarySubgraph.cycleCount_def] at hsC
          obtain ⟨C, hCs⟩ := Finset.card_eq_one.mp hsC
          have hC : C ∈ H.cycles := by rw [hCs]; exact Finset.mem_singleton_self C
          obtain ⟨c, hc, rfl⟩ := hH'.2.1 C hC
          have hlen : #c.support = l := by
            have hv : H.verts = cycleSupport s(c, c⁻¹) := by
              simp [ElementarySubgraph.verts_def, hsE, hCs]
            rw [← cycleSupport_pair_inv, ← hv, hH'.2.2.2.2.2]
          exact ⟨s(c, c⁻¹), Finset.mem_coe.mpr (mem_cyclesOfLength_iff.mpr ⟨c, hc, hlen, rfl⟩),
            (ElementarySubgraph.ext hsE hCs).symm⟩)
        (fun C _ ↦ by
          simp [ElementarySubgraph.compCount_def, ElementarySubgraph.cycleCount_def])
    rw [hsingleSum A, hsingleSum B] at hsingleEq
    exact Complex.ofReal_inj.mp (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) hsingleEq)

/-- **Cospectrality characterization under cycle real-gain domination**: if `A, B ∈ ℋ_V(Γ)` have
the same graph `G` and `realGain A c ≤ realGain B c` for every cycle `c` in `G`, then `A` and
`B` are cospectral if and only if `realGain A c = realGain B c` for every cycle `c` in `G`. -/
theorem isCospectral_iff_forall_realGain_eq_of_le {Γ : Subgroup Circle} {G : SimpleGraph V}
    {A B : Matrix V V ℂ} (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G)
    (hle : ∀ (u : V) (c : G.Walk u u), c.IsCycle → realGain A c ≤ realGain B c) :
    IsCospectral A B ↔ ∀ (u : V) (c : G.Walk u u), c.IsCycle → realGain A c = realGain B c := by
  refine ⟨fun hcos ↦ ?_, isCospectral_of_forall_realGain_eq hA hB hGA hGB⟩
  have hcle := forall_realCycleGain_rel_of_forall_realGain_rel hA.isHermitian hB.isHermitian hle
  suffices hall : ∀ l : ℕ, ∀ C ∈ cyclesOfLength G l, realCycleGain A C = realCycleGain B C from
    forall_realGain_eq_of_forall_realCycleGain_eq hA.isHermitian hB.isHermitian fun c hc ↦
      hall #c.support s(c, c⁻¹) (mem_cyclesOfLength_iff.mpr ⟨c, hc, rfl, rfl⟩)
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    have hsum := sum_cyclesOfLength_realCycleGain_eq_of_lt hA hB hGA hGB hcos l ih
    intro C hC
    refine (Finset.sum_eq_sum_iff_of_le (fun C' hC' ↦ ?_)).mp hsum C hC
    obtain ⟨c, hc, -, rfl⟩ := mem_cyclesOfLength_iff.mp hC'
    exact hcle c hc

/-- **Cospectrality characterization when one matrix is balanced**: if `A, B ∈ ℋ_V(Γ)` have the
same graph `G` and `A` is balanced, then `A` and `B` are cospectral if and only if
`realGain A c = realGain B c` for every cycle `c` in `G`. -/
theorem isCospectral_iff_forall_realGain_eq_of_isBalanced {Γ : Subgroup Circle} {G : SimpleGraph V}
    {A B : Matrix V V ℂ} (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G) (hbal : IsBalanced A) :
    IsCospectral A B ↔ ∀ (u : V) (c : G.Walk u u), c.IsCycle → realGain A c = realGain B c := by
  have hle : ∀ (u : V) (c : G.Walk u u), c.IsCycle → realGain B c ≤ realGain A c := by
    intro u c hc
    have hcB := realGain_le_one hB (c.mapLe hGB.symm.le)
    have hA1 := (isBalanced_iff.mp hbal) u (c.mapLe hGA.symm.le) (hc.map Function.injective_id)
    have h1 : realGain A c = 1 := by simp [realGain_def, ← walkGain_mapLe A hGA.symm.le c, hA1]
    have h2 : realGain B c = realGain B (c.mapLe hGB.symm.le) := by
      simp [realGain_def, walkGain_mapLe]
    linarith
  have hiff := isCospectral_iff_forall_realGain_eq_of_le hB hA hGB hGA hle
  simp only [isCospectral_iff, eq_comm] at hiff ⊢
  exact hiff

/-- If `A, B ∈ ℋ_V(Γ)` have the same graph `G` and `A` is balanced, then `A` and `B` are
cospectral if and only if `B` is balanced. -/
theorem isCospectral_iff_isBalanced_of_isBalanced {Γ : Subgroup Circle} {G : SimpleGraph V}
    {A B : Matrix V V ℂ} (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G) (hbal : IsBalanced A) :
    IsCospectral A B ↔ IsBalanced B := by
  rw [isCospectral_iff_forall_realGain_eq_of_isBalanced hA hB hGA hGB hbal, isBalanced_iff]
  refine ⟨fun h u c hc ↦ ?_, fun h u c hc ↦ ?_⟩
  · have hre := h u (c.mapLe hGB.le) (hc.map Function.injective_id)
    have hA1 : realGain A (c.mapLe hGB.le) = 1 := by
      have hwg := (isBalanced_iff.mp hbal) u _ (hc.map Function.injective_id :
        ((c.mapLe (hGB.le.trans hGA.symm.le))).IsCycle)
      simpa [realGain_def, walkGain_mapLe] using congrArg Complex.re hwg
    have hB1 : realGain B c = 1 := by
      simpa [realGain_def, walkGain_mapLe] using (hA1.symm.trans hre).symm
    exact (realGain_eq_one_iff (norm_walkGain_eq_one hB c)).mp hB1
  · have hB1 := h u (c.mapLe hGB.symm.le) (hc.map Function.injective_id)
    have hA1 := (isBalanced_iff.mp hbal) u (c.mapLe hGA.symm.le) (hc.map Function.injective_id)
    simp [realGain_def, ← walkGain_mapLe A hGA.symm.le c, ← walkGain_mapLe B hGB.symm.le c,
      hA1, hB1]

/-- **Cospectrality characterization for length-uniform cycle real gains**: if `A, B ∈ ℋ_V(Γ)`
have the same graph `G` and both `realGain A` and `realGain B` depend only on cycle length, then
`A` and `B` are cospectral if and only if `realGain A c = realGain B c` for every cycle `c` in
`G`. -/
theorem isCospectral_iff_forall_realGain_eq_of_const_on_length {Γ : Subgroup Circle}
    {G : SimpleGraph V} {A B : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hGA : matrixGraph A = G) (hGB : matrixGraph B = G)
    (hconstA : ∀ ⦃u₁ u₂ : V⦄ (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → c₂.IsCycle → c₁.length = c₂.length → realGain A c₁ = realGain A c₂)
    (hconstB : ∀ ⦃u₁ u₂ : V⦄ (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → c₂.IsCycle → c₁.length = c₂.length → realGain B c₁ = realGain B c₂) :
    IsCospectral A B ↔ ∀ (u : V) (c : G.Walk u u), c.IsCycle → realGain A c = realGain B c := by
  refine ⟨fun hcos ↦ ?_, isCospectral_of_forall_realGain_eq hA hB hGA hGB⟩
  have hconst_c : ∀ {M : Matrix V V ℂ} (hM : M.IsHermitian),
      (∀ ⦃u₁ u₂ : V⦄ (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
        c₁.IsCycle → c₂.IsCycle → c₁.length = c₂.length → realGain M c₁ = realGain M c₂) →
      ∀ {c₁ c₂ : Equiv.Perm V}, IsGraphDicycle G c₁ → IsGraphDicycle G c₂ →
        #c₁.support = #c₂.support → realCycleGain M s(c₁, c₁⁻¹) = realCycleGain M s(c₂, c₂⁻¹) := by
    intro M hM hconst c₁ c₂ hc₁ hc₂ hlen
    obtain ⟨u₁, hu₁⟩ :=
      Finset.card_pos.mp (by linarith [hc₁.three_le_card_support] : 0 < #c₁.support)
    obtain ⟨u₂, hu₂⟩ :=
      Finset.card_pos.mp (by linarith [hc₂.three_le_card_support] : 0 < #c₂.support)
    obtain ⟨w₁, hw₁, hl₁, hg₁⟩ := dicycle_to_walk hc₁ hu₁
    obtain ⟨w₂, hw₂, hl₂, hg₂⟩ := dicycle_to_walk hc₂ hu₂
    rw [realCycleGain_pair_inv hM, realCycleGain_pair_inv hM, ← hg₁ M, ← hg₂ M]
    exact hconst w₁ w₂ hw₁ hw₂ (hl₁.trans (hlen.trans hl₂.symm))
  suffices hall : ∀ l : ℕ, ∀ C ∈ cyclesOfLength G l, realCycleGain A C = realCycleGain B C from
    forall_realGain_eq_of_forall_realCycleGain_eq hA.isHermitian hB.isHermitian fun c hc ↦
      hall #c.support s(c, c⁻¹) (mem_cyclesOfLength_iff.mpr ⟨c, hc, rfl, rfl⟩)
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    have hsum := sum_cyclesOfLength_realCycleGain_eq_of_lt hA hB hGA hGB hcos l ih
    intro C hC
    obtain ⟨c₀, hc₀, hlen₀, rfl⟩ := mem_cyclesOfLength_iff.mp hC
    have hAconst : ∀ C' ∈ cyclesOfLength G l, realCycleGain A C' = realCycleGain A s(c₀, c₀⁻¹) := by
      intro C' hC'; obtain ⟨c', hc', hlen', rfl⟩ := mem_cyclesOfLength_iff.mp hC'
      exact hconst_c hA.isHermitian hconstA hc' hc₀ (hlen'.trans hlen₀.symm)
    have hBconst : ∀ C' ∈ cyclesOfLength G l, realCycleGain B C' = realCycleGain B s(c₀, c₀⁻¹) := by
      intro C' hC'; obtain ⟨c', hc', hlen', rfl⟩ := mem_cyclesOfLength_iff.mp hC'
      exact hconst_c hB.isHermitian hconstB hc' hc₀ (hlen'.trans hlen₀.symm)
    rw [Finset.sum_congr rfl hAconst, Finset.sum_congr rfl hBconst, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero
      ⟨s(c₀, c₀⁻¹), mem_cyclesOfLength_iff.mpr ⟨c₀, hc₀, hlen₀, rfl⟩⟩)) hsum

end CospectralityCharacterizations

attribute [nolint defsWithUnderscore] bowtieGammaMatrix bowtiePhiMatrix bowtieTriangle
  cyclesOfLength

end Papers.arxiv_2103_13632

