module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.TreesTk
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Witnesses and Structural Corollaries for $\mathbb{T}_k$ (Section 5.1)

Concrete non-vacuity witnesses for `IsInTkFamily`, `TkPruningSeq`, `TkDistPruningSeq`, and
`truncatedMetricDim_of_isInTkFamily`: `isInTkFamily_star4` / `truncatedMetricDim_star4` /
`distPruneSingletonWitness` (`K_{1,3}`), `tkPruneStep_eq_empty_of_isInTkFamily_one` (`k = 1`
collapse), and `twoStepTkWitness` (30-vertex tree `T30 ∈ 𝕋_2`, 2-stage pruning `30 → 2 → 0`).

## Source correspondence
* `arxiv.tex` (`arXiv:2106.14314v1`), Section 5.1.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

section Star2And4Witness

private lemma starGraph_deg {n : ℕ} [NeZero n] (v : Fin n) :
    ((starGraph (0 : Fin n)).neighborSet v).ncard = if v = 0 then n - 1 else 1 := by
  rw [← coe_neighborFinset, Set.ncard_coe_finset, ← SimpleGraph.degree]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [degree_starGraph_center]
  · simp [degree_starGraph_of_ne_center hv, hv]

private lemma star2_dist_ne {u v : Fin 2} (huv : u ≠ v) : (starGraph (0 : Fin 2)).dist u v = 1 :=
  dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨huv, by fin_cases u <;> fin_cases v <;> simp_all⟩)

private lemma star2_tkPruneStep_eq_empty (k : ℕ) {R : Finset (Fin 2)}
    (hR : IsMinResolving (starGraph (0 : Fin 2)) R) :
    tkPruneStep (starGraph (0 : Fin 2)) k R = ∅ := by
  ext v; simp only [Set.mem_empty_iff_false, iff_false, mem_tkPruneStep_iff, not_exists, not_and]
  intro u huv heq; obtain ⟨r, hr⟩ := ((isMinResolving_def _ R).mp hR).1; have h0 := heq r hr
  rcases eq_or_ne v r with rfl | hvr
  · rw [truncatedDist_self, truncatedDist_def, star2_dist_ne huv] at h0; omega
  · have hur : u = r := by fin_cases u <;> fin_cases v <;> fin_cases r <;> simp_all
    subst hur; rw [truncatedDist_self, truncatedDist_def, star2_dist_ne hvr] at h0; omega

private lemma isInTkFamily_star2 (k : ℕ) : IsInTkFamily (starGraph (0 : Fin 2)) k := by
  rw [isInTkFamily_iff]; right
  refine ⟨isTree_starGraph 0, fun v ↦ by rw [starGraph_deg]; split_ifs <;> omega,
    fun R hR v ↦ .inl fun u huv ↦ by
      by_contra hn; push Not at hn
      exact (star2_tkPruneStep_eq_empty k hR ▸
        mem_tkPruneStep_iff.mpr ⟨u, huv, hn⟩ : v ∈ (∅ : Set (Fin 2))),
    fun R hR ↦ by
      have : IsEmpty (tkPruneStep (starGraph (0 : Fin 2)) k R) := by
        rw [star2_tkPruneStep_eq_empty k hR]; infer_instance
      exact isInTkFamily_empty _ k⟩

private lemma star2_minResolving_zero : IsMinResolving (starGraph (0 : Fin 2)) {0} := by
  have hgen :
      (starGraph (0 : Fin 2)).IsMetricGenerator (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
    rw [(connected_starGraph 0).isMetricGenerator_iff_dist]; intro x y hxy; refine ⟨0, by simp, ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [dist_self, star2_dist_ne hxy]; decide
    · have hy : y = 0 := by fin_cases x <;> fin_cases y <;> simp_all
      subst hy; rw [dist_self, SimpleGraph.dist_comm, star2_dist_ne hx]; decide
  have h1 : 1 ≤ nonemptyMetricDim (starGraph (0 : Fin 2)) := by
    rw [nonemptyMetricDim_eq_metricDim]; exact one_le_metricDim_of_nontrivial _
  have hle1 : nonemptyMetricDim (starGraph (0 : Fin 2)) ≤ 1 :=
    (nonemptyMetricDim_le_of_isMetricGenerator (by simp) hgen).trans_eq (Finset.card_singleton 0)
  rw [isMinResolving_def]; refine ⟨by simp, hgen, ?_⟩; rw [Finset.card_singleton]; omega

private lemma star4_dist_leaf {r x : Fin 4} (hr : r ≠ 0) :
    (starGraph (0 : Fin 4)).dist r x = if x = r then 0 else if x = 0 then 1 else 2 := by
  rcases eq_or_ne x r with rfl | hxr; · simp
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hxr, dist_eq_one_iff_adj.mpr (starGraph_center_adj' hr.symm)]
  · simp only [hxr, hx0, ite_false]; apply le_antisymm
    · exact dist_le (Walk.cons (starGraph_center_adj' hr.symm)
        (Walk.cons (starGraph_center_adj hx0.symm) .nil))
    · by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (starGraph 0).dist r x ≤ 1) with
        h0 | h1
      · exact hxr ((connected_starGraph (0 : Fin 4)).dist_eq_zero_iff.mp h0).symm
      · rcases (starGraph_adj.mp (dist_eq_one_iff_adj.mp h1)).2 with rfl | rfl <;> contradiction

private lemma star4_dist_le_two (x y : Fin 4) : (starGraph (0 : Fin 4)).dist x y ≤ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne y 0 with rfl | hy; · simp
    rw [SimpleGraph.dist_comm, star4_dist_leaf hy]; split_ifs <;> omega
  · rw [star4_dist_leaf hx]; split_ifs <;> omega

private lemma star4_isMinResolving_card_two {R : Finset (Fin 4)}
    (hR : IsMinResolving (starGraph (0 : Fin 4)) R) :
    R.card = 2 ∧ ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ R = {a, b} := by
  have hT := isTree_starGraph (0 : Fin 4)
  have hnodeg2 : ∀ v : Fin 4, ((starGraph (0 : Fin 4)).neighborSet v).ncard ≠ 2 := fun v ↦ by
    rw [starGraph_deg]; split_ifs <;> omega
  obtain ⟨f, hf, hR_eq⟩ := (minimal_resolving_eq_of_no_deg_two hT hnodeg2 (by decide) R).mp hR
  have h0_ext : (0 : Fin 4) ∈ extMajorFinset (starGraph (0 : Fin 4)) := by
    rw [mem_extMajorFinset_iff, isExteriorMajor_def]
    refine ⟨by rw [starGraph_deg]; simp, 1,
      by rw [isLeaf_iff_ncard_neighborSet_eq_one, starGraph_deg]; simp,
      Walk.cons (starGraph_center_adj (by decide)) .nil, Walk.IsPath.cons .nil (by simp),
      fun z hz hz0 ↦ ?_⟩
    rcases (by simpa using hz : z = 0 ∨ z = 1) with rfl | rfl
    exacts [absurd rfl hz0, by rw [starGraph_deg]; decide]
  have h_ext_eq : extMajorFinset (starGraph (0 : Fin 4)) = {0} := by
    ext v; simp only [Finset.mem_singleton]
    refine ⟨fun hv ↦ by_contra fun hv0 ↦ ?_, fun hv ↦ hv ▸ h0_ext⟩
    have h3 := ((isExteriorMajor_def _ v).mp (mem_extMajorFinset_iff.mp hv)).1
    rw [starGraph_deg] at h3; simp [hv0] at h3
  have h_assoc : assocLeaves (starGraph (0 : Fin 4)) 0 = {1, 2, 3} := by
    ext l; rw [mem_assocLeaves_iff_adj_of_no_deg_two hT hnodeg2 (by rw [starGraph_deg]; simp),
      starGraph_adj, isLeaf_iff_ncard_neighborSet_eq_one, starGraph_deg]; fin_cases l <;> simp
  rw [h_ext_eq, Finset.singleton_biUnion, h_assoc] at hR_eq
  rcases Finset.mem_insert.mp (h_assoc ▸ hf 0 h0_ext) with h1 | h23
  · rw [hR_eq, h1]; exact ⟨by decide, 2, 3, by decide⟩
  · rcases Finset.mem_insert.mp h23 with h2 | h3
    · rw [hR_eq, h2]; exact ⟨by decide, 1, 3, by decide⟩
    · rw [hR_eq, Finset.mem_singleton.mp h3]; exact ⟨by decide, 1, 2, by decide⟩

private lemma star4_tkPruneStep_eq_empty {k : ℕ} (hk : 1 ≤ k) {R : Finset (Fin 4)}
    (hR : IsMinResolving (starGraph (0 : Fin 4)) R) :
    tkPruneStep (starGraph (0 : Fin 4)) k R = ∅ := by
  ext v; simp only [Set.mem_empty_iff_false, iff_false, mem_tkPruneStep_iff, not_exists, not_and]
  intro u huv heq
  obtain ⟨r, hr, hne⟩ := ((connected_starGraph 0).isMetricGenerator_iff_dist _).mp
    ((isMinResolving_def _ R).mp hR).2.1 huv.symm
  have htd : ∀ x : Fin 4, truncatedDist (starGraph (0 : Fin 4)) k x r =
      (starGraph (0 : Fin 4)).dist x r := fun x ↦ by
    rw [truncatedDist_def, min_eq_left]; have := star4_dist_le_two x r; omega
  have hrv := heq r hr; rw [htd v, htd u,
    SimpleGraph.dist_comm (u := v) (v := r), SimpleGraph.dist_comm (u := u) (v := r)] at hrv
  exact hne hrv

private def star4_zero_iso {R : Finset (Fin 4)} {c : Fin 4} (hc : c ≠ 0)
    (hS : tkPruneStep (starGraph (0 : Fin 4)) 0 R = {0, c}) :
    starGraph (0 : Fin 2) ≃g (starGraph (0 : Fin 4)).induce
      (tkPruneStep (starGraph (0 : Fin 4)) 0 R) where
  toFun | 0 => ⟨0, hS ▸ Set.mem_insert 0 _⟩ | 1 => ⟨c, hS ▸ Set.mem_insert_of_mem _ rfl⟩
  invFun x := if x.1 = 0 then 0 else 1
  left_inv i := by fin_cases i <;> simp [hc]
  right_inv x := by
    rcases (hS ▸ x.2 : x.1 ∈ ({0, c} : Set (Fin 4))) with h0 | h1
    · ext; simp [h0]
    · have h1' : x.1 = c := h1; ext; simp [h1', hc]
  map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> simp [starGraph_adj, hc, hc.symm]

/-- The 4-vertex star graph `K_{1,3}` belongs to `𝕋_k` for every `k : ℕ`. -/
theorem isInTkFamily_star4 (k : ℕ) : IsInTkFamily (starGraph (0 : Fin 4)) k := by
  rw [isInTkFamily_iff]; right
  have hnodeg2 : ∀ v : Fin 4, ((starGraph (0 : Fin 4)).neighborSet v).ncard ≠ 2 := fun v ↦ by
    rw [starGraph_deg]; split_ifs <;> omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨isTree_starGraph 0, hnodeg2, fun R hR v ↦ ?_, fun R hR ↦ ?_⟩
    · by_cases hv : v ∈ R
      · refine .inl fun u huv ↦ ⟨v, hv, ?_⟩
        have := (connected_starGraph 0).pos_dist_of_ne huv
        rw [truncatedDist_self, truncatedDist_def]; omega
      · refine .inr fun r hr ↦ ?_
        have := (connected_starGraph 0).pos_dist_of_ne (fun h : v = r ↦ hv (h ▸ hr))
        rw [truncatedDist_def]; omega
    · obtain ⟨_, a, b, ha, hb, hab, rfl⟩ := star4_isMinResolving_card_two hR
      let c : Fin 4 := if a ≠ 1 ∧ b ≠ 1 then 1 else if a ≠ 2 ∧ b ≠ 2 then 2 else 3
      have ⟨hc0, hac, hbc⟩ : c ≠ 0 ∧ a ≠ c ∧ b ≠ c := by
        dsimp only [c]; fin_cases a <;> fin_cases b <;> simp_all
      have hS_eq : tkPruneStep (starGraph (0 : Fin 4)) 0 {a, b} = {0, c} := by
        ext v; simp only [mem_tkPruneStep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        have htd : ∀ x y : Fin 4,
            truncatedDist (starGraph (0 : Fin 4)) 0 x y = if x = y then 0 else 1 := fun x y ↦ by
          rcases eq_or_ne x y with rfl | h; · simp
          have := (connected_starGraph 0).pos_dist_of_ne h; rw [truncatedDist_def]; simp [h]; omega
        refine ⟨?_, ?_⟩
        · rintro ⟨u, huv, heq⟩
          have hvR : v ∉ ({a, b} : Finset (Fin 4)) := fun h ↦
            not_mem_tkPruneStep_of_mem (connected_starGraph 0) h
              (mem_tkPruneStep_iff.mpr ⟨u, huv, heq⟩)
          dsimp only [c]; fin_cases a <;> fin_cases b <;> fin_cases v <;> simp_all
        · rintro (rfl | rfl) <;>
            refine ⟨_, by first | exact hc0 | exact hc0.symm, fun r hr ↦ ?_⟩ <;>
          · rcases Finset.mem_insert.mp hr with rfl | hr2
            · simp [htd, ha.symm, hac.symm]
            · rw [Finset.mem_singleton.mp hr2]; simp [htd, hb.symm, hbc.symm]
      exact (isInTkFamily_iso (star4_zero_iso hc0 hS_eq) 0).mpr (isInTkFamily_star2 0)
  · refine ⟨isTree_starGraph 0, hnodeg2, fun R hR v ↦ .inl fun u huv ↦ ?_, fun R hR ↦ ?_⟩
    · by_contra hn; push Not at hn
      exact (star4_tkPruneStep_eq_empty hk hR ▸
        mem_tkPruneStep_iff.mpr ⟨u, huv, hn⟩ : v ∈ (∅ : Set (Fin 4)))
    · have : IsEmpty (tkPruneStep (starGraph (0 : Fin 4)) k R) := by
        rw [star4_tkPruneStep_eq_empty hk hR]; infer_instance
      exact isInTkFamily_empty _ k

/-- For `1 ≤ k`, the `k`-truncated metric dimension of `K_{1,3}` is `2`. -/
theorem truncatedMetricDim_star4 {k : ℕ} (hk : 1 ≤ k) :
    truncatedMetricDim (starGraph (0 : Fin 4)) k = 2 := by
  obtain ⟨R, hRcard, hRne, hRgen⟩ :=
    exists_finset_card_eq_nonemptyMetricDim (starGraph (0 : Fin 4))
  have hR : IsMinResolving (starGraph (0 : Fin 4)) R :=
    (isMinResolving_def _ R).mpr ⟨hRne, hRgen, hRcard⟩
  rw [(truncatedMetricDim_tk_succ hk (isInTkFamily_star4 k) hR).1
    (star4_tkPruneStep_eq_empty hk hR)]
  exact (star4_isMinResolving_card_two hR).1

/-- Explicit 1-step `TkDistPruningSeq` witness on `starGraph (0 : Fin 4)` at `k = 1` whose
remaining subtree `tkDistPruneStep` is a singleton `{3}`, exercising the
`0 < seq.distSeqLen ∧ seq.distFinalCard = 1` branch of
`truncatedMetricDim_of_isInTkFamily_distPrune` non-vacuously. -/
theorem distPruneSingletonWitness :
    ∃ seq : TkDistPruningSeq 1 (starGraph (0 : Fin 4)),
      seq.distSeqLen = 1 ∧ seq.distFinalCard = 1 ∧
      seq.distSumBefore = 2 ∧ seq.distSumAll = 3 := by
  let G := starGraph (0 : Fin 4)
  let R₀ : Finset (Fin 4) := {1, 2}
  have hd_inj : ∀ u v : Fin 4, (if u = 1 then (0 : ℕ) else if u = 0 then 1 else 2) =
      (if v = 1 then 0 else if v = 0 then 1 else 2) → (if u = 2 then (0 : ℕ) else
      if u = 0 then 1 else 2) = (if v = 2 then 0 else if v = 0 then 1 else 2) → u = v := by
    decide
  have h_12_res : G.IsMetricGenerator (R₀ : Set (Fin 4)) := by
    rw [(connected_starGraph 0).isMetricGenerator_iff_dist]; intro u v huv
    by_cases h1 : G.dist 1 u ≠ G.dist 1 v
    · exact ⟨1, by simp [R₀], h1⟩
    · refine ⟨2, by simp [R₀], fun h2 ↦ huv (hd_inj u v ?_ ?_)⟩
      · simpa [G, star4_dist_leaf (by decide : (1 : Fin 4) ≠ 0)] using h1
      · simpa [G, star4_dist_leaf (by decide : (2 : Fin 4) ≠ 0)] using h2
  have hR₀ : IsMinResolving G R₀ := by
    obtain ⟨R', hR'c, hR'ne, hR'g⟩ := exists_finset_card_eq_nonemptyMetricDim G
    have hdim : nonemptyMetricDim G = 2 := hR'c.symm.trans
      (star4_isMinResolving_card_two ((isMinResolving_def G R').mpr ⟨hR'ne, hR'g, hR'c⟩)).1
    exact (isMinResolving_def G R₀).mpr ⟨by simp [R₀], h_12_res, by rw [hdim]; decide⟩
  have hS_eq : tkDistPruneStep G 1 R₀ = {3} := by
    ext v; simp only [mem_tkDistPruneStep_iff, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun hv r hr ↦ ?_⟩
    · have h1 := (truncatedDist_eq_succ_iff _ 1 _ _).mp (hv 1 (by simp [R₀]))
      have h2 := (truncatedDist_eq_succ_iff _ 1 _ _).mp (hv 2 (by simp [R₀]))
      dsimp only [G] at h1 h2
      rw [SimpleGraph.dist_comm, star4_dist_leaf (by decide)] at h1 h2
      fin_cases v <;> simp_all
    · subst hv; rcases Finset.mem_insert.mp hr with rfl | hr2
      · rw [truncatedDist_eq_succ_iff, SimpleGraph.dist_comm, star4_dist_leaf (by decide)]; decide
      · rw [Finset.mem_singleton.mp hr2, truncatedDist_eq_succ_iff, SimpleGraph.dist_comm,
          star4_dist_leaf (by decide)]; decide
  have hSne : (tkDistPruneStep G 1 R₀).Nonempty := ⟨3, hS_eq ▸ Set.mem_singleton 3⟩
  have hsubS : Subsingleton (tkDistPruneStep G 1 R₀) :=
    ⟨fun a b ↦ Subtype.ext (((hS_eq ▸ a.2 : a.1 ∈ ({3} : Set (Fin 4))) : a.1 = 3).trans
      ((hS_eq ▸ b.2 : b.1 ∈ ({3} : Set (Fin 4))) : b.1 = 3).symm)⟩
  let R₁ : Finset (tkDistPruneStep G 1 R₀) := {⟨3, hS_eq ▸ Set.mem_singleton 3⟩}
  have hR₁ : IsMinResolving (G.induce (tkDistPruneStep G 1 R₀)) R₁ := by
    have : Nonempty (tkDistPruneStep G 1 R₀) := hSne.to_subtype
    rw [isMinResolving_def]; refine ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩
    · rw [SimpleGraph.Connected.isMetricGenerator_iff_dist
        ⟨fun a b ↦ ⟨by rw [Subsingleton.elim a b]⟩⟩]
      intro u v huv; exact absurd (Subsingleton.elim u v) huv
    · rw [Finset.card_singleton, nonemptyMetricDim_subsingleton]
  let seq : TkDistPruningSeq 1 G :=
    .step R₀ hR₀ hSne (not_subsingleton_iff_nontrivial.mpr ⟨0, 1, by decide⟩)
      (.stop R₁ hR₁ (.inr hsubS))
  refine ⟨seq, rfl, ?_, rfl, rfl⟩
  change Nat.card (tkDistPruneStep G 1 R₀) = 1
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsubS, hSne.to_subtype⟩

end Star2And4Witness

section TkOneCollapse

/-- For `k = 1`, any tree `T ∈ 𝕋_1` and minimal non-truncated resolving set `R` satisfy
`tkPruneStep T 1 R = ∅`. -/
theorem tkPruneStep_eq_empty_of_isInTkFamily_one {V : Type*} [Finite V] {T : SimpleGraph V}
    (hTk : IsInTkFamily T 1) {R : Finset V} (hR : IsMinResolving T R) :
    tkPruneStep T 1 R = ∅ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases (isInTkFamily_iff T 1).mp hTk with he | ⟨hT, hnodeg2, hc3, hc4⟩
  · exact Set.eq_empty_iff_forall_notMem.mpr fun v _ ↦ he.false v
  by_contra hne
  have hSne : (tkPruneStep T 1 R).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  let S := tkPruneStep T 1 R
  have hSnt : S.Nontrivial := nontrivial_tkPruneStep hSne
  have : Nonempty S := hSne.to_subtype
  have hTS : (T.induce S).IsTree :=
    ((isInTkFamily_iff (T.induce S) 1).mp (hc4 R hR)).elim
      (fun heS ↦ False.elim (heS.false (Classical.arbitrary S))) fun h ↦ h.1
  have hV3 : 3 ≤ Fintype.card V := by
    obtain ⟨r, hr⟩ := ((isMinResolving_def T R).mp hR).1
    have := Fintype.card_subtype_lt (not_mem_tkPruneStep_of_mem hT.connected (k := 1) hr)
    have h2 : 2 ≤ Fintype.card {x // x ∈ tkPruneStep T 1 R} := by
      rw [← Nat.card_eq_fintype_card]; exact ((truncatedMetricDim_tk_succ le_rfl hTk hR).2 hSne).1
    omega
  have hne_ext := nonempty_extMajorFinset_of_no_deg_two hT hnodeg2 hV3
  obtain ⟨x, hx_ext, _⟩ := exists_extMajor_two_le_card_assocLeaves hT hne_ext
  obtain ⟨f, hf, hR_eq⟩ := (minimal_resolving_eq_of_no_deg_two hT hnodeg2 hV3 R).mp hR
  let l₂ := f x; have hl₂_mem : l₂ ∈ assocLeaves T x := hf x hx_ext
  have hx3 := ((isExteriorMajor_def T x).mp (mem_extMajorFinset_iff.mp hx_ext)).1
  obtain ⟨hadj_l, hl_leaf⟩ := (mem_assocLeaves_iff_adj_of_no_deg_two hT hnodeg2 hx3).mp hl₂_mem
  obtain ⟨r₀, hr₀_erase⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hl₂_mem]; omega : 0 < ((assocLeaves T x).erase l₂).card)
  have hr₀_R : r₀ ∈ R := hR_eq ▸ Finset.mem_biUnion.mpr ⟨x, hx_ext, hr₀_erase⟩
  obtain ⟨hadj_r, _⟩ := (mem_assocLeaves_iff_adj_of_no_deg_two hT hnodeg2 hx3).mp
    (Finset.mem_erase.mp hr₀_erase).2
  have hl₂_not_R : l₂ ∉ R := fun h ↦ by
    rw [hR_eq, Finset.mem_biUnion] at h; rcases h with ⟨x', hx', hl_er⟩
    rcases eq_or_ne x' x with rfl | hne_xx'
    · exact (Finset.mem_erase.mp hl_er).1 rfl
    · exact (Finset.disjoint_left.mp (pairwiseDisjoint_assocLeaves hT hne_ext hx' hx_ext hne_xx')
        (Finset.mem_erase.mp hl_er).2) hl₂_mem
  have hS_sub : S ⊆ tkDistPruneStep T 1 R := tkPruneStep_subset_tkDistPruneStep (hc3 R hR)
  have hx_not_S : x ∉ S := fun hxS ↦ by
    have hk := mem_tkDistPruneStep_iff.mp (hS_sub hxS) r₀ hr₀_R
    rw [truncatedDist_eq_succ_iff, dist_eq_one_iff_adj.mpr hadj_r] at hk; omega
  have hl₂_in_S : l₂ ∈ S := by
    obtain ⟨s, hs⟩ := hSne; by_cases hsl : s = l₂; · exact hsl ▸ hs
    rcases hc3 R hR l₂ with huniq | hconst
    · exfalso; obtain ⟨r, hr, hne_r⟩ := huniq s hsl
      have hsr := mem_tkDistPruneStep_iff.mp (hS_sub hs) r hr
      have h1 : T.dist l₂ r = T.dist x r + 1 := by
        rw [T.dist_comm (u := l₂) (v := r), T.dist_comm (u := x) (v := r)]
        exact dist_eq_add_one_of_adj_isLeaf hT hadj_l hl_leaf (fun h ↦ hl₂_not_R (h ▸ hr))
      have hr_ne_x : r ≠ x := fun h ↦ by
        subst h; rw [hR_eq, Finset.mem_biUnion] at hr; rcases hr with ⟨_, _, hry⟩
        have hly := isLeaf_iff_ncard_neighborSet_eq_one.mp
          (mem_assocLeaves_iff.mp (Finset.mem_erase.mp hry).2).1
        omega
      have := hT.connected.pos_dist_of_ne hr_ne_x.symm
      exact hne_r (((truncatedDist_eq_succ_iff _ 1 _ _).mpr (by omega)).trans hsr.symm)
    · exact mem_tkPruneStep_iff.mpr ⟨s, hsl, fun r hr ↦ (hconst r hr).trans
        (mem_tkDistPruneStep_iff.mp (hS_sub hs) r hr).symm⟩
  obtain ⟨s', hs', hs'_ne⟩ := hSnt.exists_ne l₂
  obtain ⟨p⟩ := hTS.connected ⟨l₂, hl₂_in_S⟩ ⟨s', hs'⟩
  cases p with
  | nil => exact hs'_ne rfl
  | @cons _ w _ hlw _ =>
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (isLeaf_iff_ncard_neighborSet_eq_one.mp hl_leaf)
    have h1 : x = z := Set.mem_singleton_iff.mp (hz ▸ (mem_neighborSet T l₂ x).mpr hadj_l.symm)
    have h2 : w.1 = z := Set.mem_singleton_iff.mp (hz ▸ (mem_neighborSet T l₂ w.1).mpr hlw)
    exact hx_not_S ((h2.trans h1.symm) ▸ w.2)

end TkOneCollapse

section TwoStepWitness

/-- 30-vertex tree `T30`: two adjacent central vertices `V30.u 0 ~ V30.u 1`, each branching to
`V30.w i j`, `V30.b i j m`, and two leaves `V30.l i j m q`, giving `T30 ∈ 𝕋_2` with pruning
`30 → 2 → 0`. -/
inductive V30 : Type
  | u (i : Fin 2) | w (i j : Fin 2) | b (i j m : Fin 2) | l (i j m q : Fin 2)
  deriving DecidableEq

instance : Nonempty V30 := ⟨.u 0⟩

instance : Fintype V30 :=
  Fintype.ofEquiv
    (Fin 2 ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2 × Fin 2 × Fin 2))
    { toFun := fun x ↦
        match x with
        | .inl i => .u i | .inr (.inl (i, j)) => .w i j
        | .inr (.inr (.inl (i, j, m))) => .b i j m
        | .inr (.inr (.inr (i, j, m, q))) => .l i j m q
      invFun := fun x ↦
        match x with
        | .u i => .inl i | .w i j => .inr (.inl (i, j))
        | .b i j m => .inr (.inr (.inl (i, j, m)))
        | .l i j m q => .inr (.inr (.inr (i, j, m, q)))
      left_inv := by rintro (i | ⟨i, j⟩ | ⟨i, j, m⟩ | ⟨i, j, m, q⟩) <;> rfl
      right_inv := by rintro (i | ⟨i, j⟩ | ⟨i, j, m⟩ | ⟨i, j, m, q⟩) <;> rfl }

private def adj30 : V30 → V30 → Prop
  | .u i, .u i' => i ≠ i'
  | .u i, .w i' _ => i = i' | .w i' _, .u i => i = i'
  | .w i j, .b i' j' _ => i = i' ∧ j = j' | .b i' j' _, .w i j => i = i' ∧ j = j'
  | .b i j m, .l i' j' m' _ => i = i' ∧ j = j' ∧ m = m'
  | .l i' j' m' _, .b i j m => i = i' ∧ j = j' ∧ m = m'
  | _, _ => False

private instance : DecidableRel adj30 := fun a b ↦ by
  rcases a with i | ⟨i, j⟩ | ⟨i, j, m⟩ | ⟨i, j, m, q⟩ <;> rcases b with i' | ⟨i', j'⟩ |
    ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩ <;> dsimp only [adj30] <;> infer_instance

/-- The 30-vertex symmetric binary-branched tree graph `T30`. -/
def T30 : SimpleGraph V30 where
  Adj := adj30
  symm := ⟨fun a b h ↦ by
    rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;>
      dsimp only [adj30] at h ⊢ <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun a h ↦ by
    rcases a with _ | _ | _ | _ <;> dsimp only [adj30] at h; exact h rfl⟩

private instance : DecidableRel T30.Adj := inferInstanceAs (DecidableRel adj30)
private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
private lemma fin2_add_one_ne (x : Fin 2) : x + 1 ≠ x := by fin_cases x <;> decide
private lemma fin2_ne_eq {a b c : Fin 2} (hac : a ≠ c) (hbc : b ≠ c) : a = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma T30_adj_u (i : Fin 2) (y : V30) :
    T30.Adj (.u i) y ↔ y = .u (i + 1) ∨ y = .w i 0 ∨ y = .w i 1 := by
  rcases y with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩
  · simp only [T30, adj30, V30.u.injEq, reduceCtorEq, or_false]
    fin_cases i <;> fin_cases i' <;> decide
  · simp only [T30, adj30, V30.w.injEq, reduceCtorEq, false_or]
    exact ⟨fun h ↦ by subst h; rcases fin2_eq j' with rfl | rfl <;> simp,
      fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.symm⟩
  all_goals simp [T30, adj30]

private lemma T30_adj_w (i j : Fin 2) (y : V30) :
    T30.Adj (.w i j) y ↔ y = .u i ∨ y = .b i j 0 ∨ y = .b i j 1 := by
  rcases y with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩
  · simp only [T30, adj30, V30.u.injEq, reduceCtorEq, or_false, eq_comm]
  · simp [T30, adj30]
  · simp only [T30, adj30, V30.b.injEq, reduceCtorEq, false_or]
    exact ⟨fun ⟨h1, h2⟩ ↦ by subst h1 h2; rcases fin2_eq m' with rfl | rfl <;> simp,
      fun h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1.symm, h2.symm⟩⟩
  · simp [T30, adj30]

private lemma T30_adj_b (i j m : Fin 2) (y : V30) :
    T30.Adj (.b i j m) y ↔ y = .w i j ∨ y = .l i j m 0 ∨ y = .l i j m 1 := by
  rcases y with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩
  · simp [T30, adj30]
  · simp only [T30, adj30, V30.w.injEq, reduceCtorEq, or_false]
  · simp [T30, adj30]
  · simp only [T30, adj30, V30.l.injEq, reduceCtorEq, false_or]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; rcases fin2_eq q' with rfl | rfl <;> simp,
      fun h ↦ by
        rcases h with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;> exact ⟨h1.symm, h2.symm, h3.symm⟩⟩

private lemma T30_adj_l (i j m q : Fin 2) (y : V30) :
    T30.Adj (.l i j m q) y ↔ y = .b i j m := by
  rcases y with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩ <;> simp [T30, adj30]

private lemma T30_degree (v : V30) :
    T30.degree v = match v with | .l _ _ _ _ => 1 | _ => 3 := by
  rw [SimpleGraph.degree]; rcases v with i | ⟨i, j⟩ | ⟨i, j, m⟩ | ⟨i, j, m, q⟩
  · rw [show T30.neighborFinset (.u i) = {.u (i + 1), .w i 0, .w i 1} by ext; simp [T30_adj_u],
      Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  · rw [show T30.neighborFinset (.w i j) = {.u i, .b i j 0, .b i j 1} by ext; simp [T30_adj_w],
      Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  · rw [show T30.neighborFinset (.b i j m) = {.w i j, .l i j m 0, .l i j m 1} by
        ext; simp [T30_adj_b],
      Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  · rw [show T30.neighborFinset (.l i j m q) = {.b i j m} by ext; simp [T30_adj_l],
      Finset.card_singleton]

private lemma T30_ncard_neighborSet (v : V30) : (T30.neighborSet v).ncard = T30.degree v := by
  rw [SimpleGraph.degree, ← Set.ncard_coe_finset (T30.neighborFinset v), coe_neighborFinset]

private lemma T30_reach_u0 (v : V30) : T30.Reachable v (.u 0) := by
  have hu : ∀ i : Fin 2, T30.Reachable (.u i) (.u 0) := fun i ↦ by
    rcases fin2_eq i with rfl | rfl
    exacts [.refl _, Adj.reachable ((T30_adj_u 1 (.u 0)).mpr (.inl rfl))]
  rcases v with i | ⟨i, j⟩ | ⟨i, j, m⟩ | ⟨i, j, m, q⟩
  · exact hu i
  · exact (Adj.reachable ((T30_adj_w i j (.u i)).mpr (.inl rfl))).trans (hu i)
  · exact (Adj.reachable ((T30_adj_b i j m (.w i j)).mpr (.inl rfl))).trans
      ((Adj.reachable ((T30_adj_w i j (.u i)).mpr (.inl rfl))).trans (hu i))
  · exact (Adj.reachable ((T30_adj_l i j m q (.b i j m)).mpr rfl)).trans
      ((Adj.reachable ((T30_adj_b i j m (.w i j)).mpr (.inl rfl))).trans
      ((Adj.reachable ((T30_adj_w i j (.u i)).mpr (.inl rfl))).trans (hu i)))

private def v30Equiv :
    (Fin 2 ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2 × Fin 2 × Fin 2)) ≃
      V30 where
  toFun := fun x ↦ match x with
    | .inl i => .u i | .inr (.inl (i, j)) => .w i j
    | .inr (.inr (.inl (i, j, m))) => .b i j m | .inr (.inr (.inr (i, j, m, q))) => .l i j m q
  invFun := fun x ↦ match x with
    | .u i => .inl i | .w i j => .inr (.inl (i, j))
    | .b i j m => .inr (.inr (.inl (i, j, m))) | .l i j m q => .inr (.inr (.inr (i, j, m, q)))
  left_inv := by rintro (i | ⟨i, j⟩ | ⟨i, j, m⟩ | ⟨i, j, m, q⟩) <;> rfl
  right_inv := by rintro (i | ⟨i, j⟩ | ⟨i, j, m⟩ | ⟨i, j, m, q⟩) <;> rfl

private lemma T30_card_V30 : Fintype.card V30 = 30 := by
  rw [Fintype.card_congr v30Equiv.symm]; simp [Fintype.card_sum, Fintype.card_prod]

private lemma T30_isTree : T30.IsTree := by
  refine isTree_iff_connected_and_card.mpr
    ⟨⟨fun a b ↦ (T30_reach_u0 a).trans (T30_reach_u0 b).symm⟩, ?_⟩
  have hsum : ∑ v : V30, T30.degree v = 58 := by
    rw [← Equiv.sum_comp v30Equiv]; simp only [Fintype.sum_sum_type]
    change (∑ i : Fin 2, T30.degree (.u i)) + ((∑ p : Fin 2 × Fin 2, T30.degree (.w p.1 p.2)) +
      ((∑ p : Fin 2 × Fin 2 × Fin 2, T30.degree (.b p.1 p.2.1 p.2.2)) +
        (∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2, T30.degree (.l p.1 p.2.1 p.2.2.1 p.2.2.2)))) = 58
    simp [T30_degree, Fintype.card_prod]
  have hedges := (sum_degrees_eq_twice_card_edges T30).symm.trans hsum
  simp only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, T30_card_V30] at *; omega

private lemma T30_nodeg2 (v : V30) : (T30.neighborSet v).ncard ≠ 2 := by
  rw [T30_ncard_neighborSet, T30_degree]; rcases v with _ | _ | _ | _ <;> simp

private lemma T30_isLeaf_iff (v : V30) : T30.IsLeaf v ↔ ∃ i j m q, v = .l i j m q := by
  rw [SimpleGraph.isLeaf_iff_degree_eq_one, T30_degree]; rcases v with _ | _ | _ | _ <;> simp

private lemma T30_extMajor_iff (v : V30) :
    v ∈ extMajorFinset T30 ↔ ∃ i j m, v = .b i j m := by
  rw [mem_extMajorFinset_iff, isExteriorMajor_def]; constructor
  · rintro ⟨hv3, u, hu_leaf, p, hp, hdeg⟩
    rcases (T30_isLeaf_iff u).mp hu_leaf with ⟨i, j, m, q, rfl⟩
    cases p with
    | nil => rw [T30_ncard_neighborSet, T30_degree] at hv3; simp at hv3
    | @cons _ w _ hvw p' => cases p' with
      | nil => rw [T30.adj_comm, T30_adj_l] at hvw; exact ⟨i, j, m, hvw⟩
      | @cons _ z _ hwz _ =>
        exfalso; have hw_deg : (T30.neighborSet w).ncard ≤ 2 := hdeg w (by simp) hvw.ne.symm
        rcases w with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩
        case l =>
          have hnd := hp.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (by simp [((T30_adj_l _ _ _ _ _).mp hvw.symm).trans
            ((T30_adj_l _ _ _ _ _).mp hwz).symm])
        all_goals rw [T30_ncard_neighborSet, T30_degree] at hw_deg; dsimp only at hw_deg; omega
  · rintro ⟨i, j, m, rfl⟩
    refine ⟨by rw [T30_ncard_neighborSet, T30_degree], .l i j m 0,
      (T30_isLeaf_iff _).mpr ⟨i, j, m, 0, rfl⟩,
      Walk.cons ((T30_adj_b i j m (.l i j m 0)).mpr (.inr (.inl rfl))) .nil,
      Walk.IsPath.cons .nil (by simp), fun z hz hzv ↦ ?_⟩
    rcases (by simpa using hz : z = .b i j m ∨ z = .l i j m 0) with rfl | rfl
    · exact absurd rfl hzv
    · rw [T30_ncard_neighborSet, T30_degree]; dsimp only; omega

private lemma T30_assocLeaves_eq (i j m : Fin 2) :
    assocLeaves T30 (.b i j m) = {.l i j m 0, .l i j m 1} := by
  ext l; rw [mem_assocLeaves_iff_adj_of_no_deg_two T30_isTree T30_nodeg2
    (by rw [T30_ncard_neighborSet, T30_degree]), T30_adj_b, T30_isLeaf_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]; refine ⟨?_, ?_⟩
  · rintro ⟨(rfl | rfl | rfl), ⟨_, _, _, _, h⟩⟩; exacts [by simp at h, .inl rfl, .inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨.inr (.inl rfl), i, j, m, 0, rfl⟩, ⟨.inr (.inr rfl), i, j, m, 1, rfl⟩]

private lemma T30_minResolving_iff (R : Finset V30) :
    IsMinResolving T30 R ↔ ∃ g : Fin 2 → Fin 2 → Fin 2 → Fin 2,
      ∀ x : V30, x ∈ R ↔ ∃ i j m : Fin 2, x = .l i j m (g i j m) := by
  have hV3 : 3 ≤ Fintype.card V30 := by rw [T30_card_V30]; omega
  rw [minimal_resolving_eq_of_no_deg_two T30_isTree T30_nodeg2 hV3 R]; constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i j m ↦ if f (.b i j m) = .l i j m 0 then 1 else 0, fun x ↦ ?_⟩
    rw [Finset.mem_biUnion]; constructor
    · rintro ⟨v, hv, hx⟩; rcases (T30_extMajor_iff v).mp hv with ⟨i, j, m, rfl⟩
      have hfv := hf (.b i j m) hv; rw [T30_assocLeaves_eq] at hfv hx; rw [Finset.mem_erase] at hx
      refine ⟨i, j, m, ?_⟩; dsimp only
      rcases Finset.mem_insert.mp hx.2 with h0 | h1 <;> rcases Finset.mem_insert.mp hfv with h | h
      · exact absurd (h0.trans h.symm) hx.1
      · rw [Finset.mem_singleton.mp h]; simp [h0]
      · simp [h, Finset.mem_singleton.mp h1]
      · exact absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h).symm) hx.1
    · rintro ⟨i, j, m, rfl⟩
      refine ⟨.b i j m, (T30_extMajor_iff _).mpr ⟨i, j, m, rfl⟩, ?_⟩
      rw [T30_assocLeaves_eq, Finset.mem_erase]; dsimp only
      split_ifs with h <;> simp [h, Ne.symm]
  · rintro ⟨g, hg⟩
    refine ⟨fun | .b i j m => .l i j m (g i j m + 1) | v => v, fun v hv ↦ ?_, ?_⟩
    · rcases (T30_extMajor_iff v).mp hv with ⟨i, j, m, rfl⟩; rw [T30_assocLeaves_eq]
      rcases fin2_eq (g i j m + 1) with h | h <;> simp [h]
    · ext x; rw [hg, Finset.mem_biUnion]; constructor
      · rintro ⟨i, j, m, rfl⟩
        refine ⟨.b i j m, (T30_extMajor_iff _).mpr ⟨i, j, m, rfl⟩, ?_⟩
        rw [T30_assocLeaves_eq, Finset.mem_erase]
        refine ⟨fun heq ↦ fin2_add_one_ne _ (V30.l.inj heq).2.2.2.symm, ?_⟩
        rcases fin2_eq (g i j m) with h | h <;> simp [h]
      · rintro ⟨v, hv, hx⟩; rcases (T30_extMajor_iff v).mp hv with ⟨i, j, m, rfl⟩
        rw [T30_assocLeaves_eq, Finset.mem_erase] at hx; refine ⟨i, j, m, ?_⟩
        rcases Finset.mem_insert.mp hx.2 with h0 | h1 <;>
          rcases fin2_eq (g i j m) with h | h <;> simp_all

private lemma T30_dist_eq_two {x z : V30} (hne : x ≠ z) (hnoadj : ¬ T30.Adj x z)
    {y : V30} (h1 : T30.Adj x y) (h2 : T30.Adj y z) : T30.dist x z = 2 := by
  have hle : T30.dist x z ≤ 2 := dist_le (Walk.cons h1 (Walk.cons h2 .nil))
  have hge : 2 ≤ T30.dist x z := by
    by_contra hlt; obtain ⟨p, hp⟩ := T30_isTree.connected.exists_walk_length_eq_dist x z
    cases p with
    | nil => exact hne rfl
    | @cons _ w _ hxw q => cases q with | nil => exact hnoadj hxw | cons _ _ => simp at hp; omega
  omega

private lemma T30_trunc2_of_not_le_two {v : V30} {i j m q : Fin 2}
    (h1 : v ≠ .b i j m) (h2 : v ≠ .w i j) (h3 : ∀ q', v ≠ .l i j m q') :
    truncatedDist T30 2 v (.l i j m q) = 3 := by
  refine (truncatedDist_eq_succ_iff T30 2 _ _).mpr ?_
  by_contra hlt; obtain ⟨p, hp⟩ := T30_isTree.connected.exists_walk_length_eq_dist v (.l i j m q)
  cases p with
  | nil => exact h3 q rfl
  | @cons _ y _ hay r => cases r with
    | nil => rw [T30.adj_comm, T30_adj_l] at hay; exact h1 hay
    | @cons _ z _ hyz s => cases s with
      | nil =>
        rw [T30.adj_comm, T30_adj_l] at hyz; subst hyz; rw [T30.adj_comm, T30_adj_b] at hay
        rcases hay with rfl | rfl | rfl; exacts [h2 rfl, h3 0 rfl, h3 1 rfl]
      | cons _ _ => simp at hp; omega

private lemma T30_trunc2_leaf (v : V30) (i j m q : Fin 2) :
    truncatedDist T30 2 v (.l i j m q) =
      match v with
      | .u _ => 3 | .w i' j' => if i' = i ∧ j' = j then 2 else 3
      | .b i' j' m' => if i' = i ∧ j' = j ∧ m' = m then 1 else 3
      | .l i' j' m' q' =>
          if i' = i ∧ j' = j ∧ m' = m then (if q' = q then 0 else 2) else 3 := by
  rcases v with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩ <;> dsimp only
  · exact T30_trunc2_of_not_le_two (by simp) (by simp) (by simp)
  · split_ifs with hij
    · rcases hij with ⟨rfl, rfl⟩
      have hdist := T30_dist_eq_two (by simp) (by simp [T30, adj30])
        ((T30_adj_w i' j' (.b i' j' m)).mpr (by rcases fin2_eq m with rfl | rfl <;> simp))
        ((T30_adj_b i' j' m (.l i' j' m q)).mpr (by rcases fin2_eq q with rfl | rfl <;> simp))
      rw [truncatedDist_def, hdist]; decide
    · exact T30_trunc2_of_not_le_two (by simp)
        (fun h ↦ hij (by cases h; exact ⟨rfl, rfl⟩)) (by simp)
  · split_ifs with him
    · rcases him with ⟨rfl, rfl, rfl⟩
      have hadj : T30.Adj (.b i' j' m') (.l i' j' m' q) :=
        (T30_adj_b i' j' m' _).mpr (by rcases fin2_eq q with rfl | rfl <;> simp)
      rw [truncatedDist_def, dist_eq_one_iff_adj.mpr hadj]; rfl
    · exact T30_trunc2_of_not_le_two (fun h ↦ him (by cases h; exact ⟨rfl, rfl, rfl⟩))
        (by simp) (by simp)
  · split_ifs with him hqq
    · rcases him with ⟨rfl, rfl, rfl⟩; subst hqq; exact truncatedDist_self _ _ _
    · rcases him with ⟨rfl, rfl, rfl⟩
      have hdist := T30_dist_eq_two (fun h ↦ hqq (V30.l.inj h).2.2.2) (by simp [T30, adj30])
        ((T30_adj_l i' j' m' q' (.b i' j' m')).mpr rfl)
        ((T30_adj_b i' j' m' (.l i' j' m' q)).mpr (by rcases fin2_eq q with rfl | rfl <;> simp))
      rw [truncatedDist_def, hdist]; decide
    · exact T30_trunc2_of_not_le_two (by simp) (by simp)
        (fun _ h ↦ him (by cases h; exact ⟨rfl, rfl, rfl⟩))

private lemma T30_hc3_and_prune {R : Finset V30} (hR : IsMinResolving T30 R) :
    (∀ v : V30, (∀ u : V30, u ≠ v → ∃ r ∈ R, truncatedDist T30 2 v r ≠ truncatedDist T30 2 u r) ∨
      (∀ r ∈ R, truncatedDist T30 2 v r = 3)) ∧
    tkPruneStep T30 2 R = {.u 0, .u 1} := by
  obtain ⟨g, hg⟩ := (T30_minResolving_iff R).mp hR
  have huniq_w : ∀ i j : Fin 2, ∀ u : V30, u ≠ .w i j →
      ∃ r ∈ R, truncatedDist T30 2 (.w i j) r ≠ truncatedDist T30 2 u r := by
    intro i j u huv; by_cases hsp : ∃ q' : Fin 2, u = .l i j 0 q'
    · rcases hsp with ⟨q', rfl⟩; refine ⟨.l i j 1 (g i j 1), (hg _).mpr ⟨i, j, 1, rfl⟩, ?_⟩
      rw [T30_trunc2_leaf, T30_trunc2_leaf]; simp
    · refine ⟨.l i j 0 (g i j 0), (hg _).mpr ⟨i, j, 0, rfl⟩, ?_⟩
      rw [show truncatedDist T30 2 (.w i j) (.l i j 0 (g i j 0)) = 2 by
        rw [T30_trunc2_leaf]; simp, T30_trunc2_leaf]
      rcases u with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩ <;> dsimp only
      · omega
      · split_ifs with h <;> first | omega | exact absurd (by rw [h.1, h.2]) huv
      · split_ifs <;> omega
      · split_ifs with h1 h2 <;>
          first | omega | (exfalso; apply hsp; exact ⟨q', by rw [h1.1, h1.2.1, h1.2.2]⟩)
  have huniq_b : ∀ i j m : Fin 2, ∀ u : V30, u ≠ .b i j m →
      ∃ r ∈ R, truncatedDist T30 2 (.b i j m) r ≠ truncatedDist T30 2 u r := by
    intro i j m u huv; refine ⟨.l i j m (g i j m), (hg _).mpr ⟨i, j, m, rfl⟩, ?_⟩
    rw [show truncatedDist T30 2 (.b i j m) (.l i j m (g i j m)) = 1 by
      rw [T30_trunc2_leaf]; simp, T30_trunc2_leaf]
    rcases u with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩ <;> dsimp only
    case b => split_ifs with h <;> first | omega | exact absurd (by rw [h.1, h.2.1, h.2.2]) huv
    all_goals (try split_ifs) <;> omega
  have huniq_l : ∀ i j m q : Fin 2, ∀ u : V30, u ≠ .l i j m q →
      ∃ r ∈ R, truncatedDist T30 2 (.l i j m q) r ≠ truncatedDist T30 2 u r := by
    intro i j m q u huv; by_cases hqg : q = g i j m
    · subst hqg; refine ⟨.l i j m (g i j m), (hg _).mpr ⟨i, j, m, rfl⟩, ?_⟩
      rw [truncatedDist_self, T30_trunc2_leaf]
      rcases u with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩ <;> dsimp only
      case l => split_ifs with h1 h2 <;>
        first | omega | exact absurd (by rw [h1.1, h1.2.1, h1.2.2, h2]) huv
      all_goals (try split_ifs) <;> omega
    · by_cases huw : u = .w i j
      · subst huw; refine ⟨.l i j (m + 1) (g i j (m + 1)), (hg _).mpr ⟨i, j, m + 1, rfl⟩, ?_⟩
        rw [T30_trunc2_leaf, T30_trunc2_leaf]; dsimp only; simp [(fin2_add_one_ne m).symm]
      · refine ⟨.l i j m (g i j m), (hg _).mpr ⟨i, j, m, rfl⟩, ?_⟩
        rw [show truncatedDist T30 2 (.l i j m q) (.l i j m (g i j m)) = 2 by
          rw [T30_trunc2_leaf]; simp [hqg], T30_trunc2_leaf]
        rcases u with i' | ⟨i', j'⟩ | ⟨i', j', m'⟩ | ⟨i', j', m', q'⟩ <;> dsimp only
        · omega
        · split_ifs with h1 <;> first | omega | exact absurd (by rw [h1.1, h1.2]) huw
        · split_ifs <;> omega
        · split_ifs with h1 h2 <;>
            first | omega | exact absurd (by rw [h1.1, h1.2.1, h1.2.2, fin2_ne_eq hqg h2]) huv
  have hu_all : ∀ i : Fin 2, ∀ r ∈ R, truncatedDist T30 2 (.u i) r = 3 := fun i r hr ↦ by
    rcases (hg r).mp hr with ⟨i', j', m', rfl⟩; rw [T30_trunc2_leaf]
  refine ⟨fun v ↦ ?_, Set.Subset.antisymm ?_ ?_⟩
  · rcases v with i | ⟨i, j⟩ | ⟨i, j, m⟩ | ⟨i, j, m, q⟩
    exacts [.inr (hu_all i), .inl (huniq_w i j), .inl (huniq_b i j m), .inl (huniq_l i j m q)]
  · intro v hv; rcases v with i | ⟨i, j⟩ | ⟨i, j, m⟩ | ⟨i, j, m, q⟩
    · fin_cases i <;> simp
    all_goals obtain ⟨u, huv, heq⟩ := mem_tkPruneStep_iff.mp hv
    · obtain ⟨r, hr, hne⟩ := huniq_w i j u huv; exact absurd (heq r hr) hne
    · obtain ⟨r, hr, hne⟩ := huniq_b i j m u huv; exact absurd (heq r hr) hne
    · obtain ⟨r, hr, hne⟩ := huniq_l i j m q u huv; exact absurd (heq r hr) hne
  · intro v hv
    refine tkDistPruneStep_subset_tkPruneStep ⟨.u 0, mem_tkDistPruneStep_iff.mpr (hu_all 0),
      .u 1, mem_tkDistPruneStep_iff.mpr (hu_all 1), by simp⟩ ?_
    rcases hv with rfl | rfl <;> exact mem_tkDistPruneStep_iff.mpr (hu_all _)

private def T30_induce_u_iso {R : Finset V30} (hS : tkPruneStep T30 2 R = {.u 0, .u 1}) :
    starGraph (0 : Fin 2) ≃g T30.induce (tkPruneStep T30 2 R) where
  toFun i := ⟨.u i, hS ▸ by fin_cases i <;> simp⟩
  invFun x := if x.1 = .u 0 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv x := by
    rcases (hS ▸ x.2 : x.1 ∈ ({.u 0, .u 1} : Set V30)) with h0 | h1
    · ext; simp [h0]
    · have h1' : x.1 = .u 1 := h1; ext; simp [h1']
  map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> simp [starGraph_adj, T30_adj_u]

/-- `T30` belongs to `𝕋_2`. -/
theorem isInTkFamily_T30 : IsInTkFamily T30 2 := by
  rw [isInTkFamily_iff]; right
  refine ⟨T30_isTree, T30_nodeg2, fun R hR ↦ (T30_hc3_and_prune hR).1, fun R hR ↦ ?_⟩
  exact (isInTkFamily_iso (T30_induce_u_iso (T30_hc3_and_prune hR).2) 2).mpr (isInTkFamily_star2 2)

/-- Non-vacuous 2-stage (`seqLen = 1`, `finalCard = 2`) `TkPruningSeq` witness on `T30` at `k = 2`
with `|R₀| = 8`, remaining subtree `K₂ ∈ 𝕋_2`, `|R₁| = 1`, and `truncatedMetricDim T30 2 = 9`. -/
theorem twoStepTkWitness :
    IsInTkFamily T30 2 ∧
    (∃ seq : TkPruningSeq 2 T30,
      seq.seqLen = 1 ∧ seq.finalCard = 2 ∧ seq.sumBefore = 8 ∧ seq.sumAll = 9) ∧
    truncatedMetricDim T30 2 = 9 := by
  let R₀ : Finset V30 := Finset.univ.image fun p : Fin 2 × Fin 2 × Fin 2 ↦ .l p.1 p.2.1 p.2.2 0
  have hR₀ : IsMinResolving T30 R₀ := by
    rw [T30_minResolving_iff]; refine ⟨fun _ _ _ ↦ 0, fun x ↦ ?_⟩
    simp only [R₀, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨i, j, m, h⟩ ↦ ⟨i, j, m, h.symm⟩, fun ⟨i, j, m, h⟩ ↦ ⟨i, j, m, h.symm⟩⟩
  have hR₀_card : R₀.card = 8 := by
    rw [Finset.card_image_of_injective _ fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦
      by rcases V30.l.inj h with ⟨rfl, rfl, rfl, _⟩; rfl]
    simp [Fintype.card_prod]
  have hS_eq : tkPruneStep T30 2 R₀ = {.u 0, .u 1} := (T30_hc3_and_prune hR₀).2
  let e := T30_induce_u_iso hS_eq
  let R₁ : Finset (tkPruneStep T30 2 R₀) := ({0} : Finset (Fin 2)).map e.toEquiv.toEmbedding
  have hR₁ : IsMinResolving (T30.induce (tkPruneStep T30 2 R₀)) R₁ :=
    (isMinResolving_iso_iff e {0}).mpr star2_minResolving_zero
  have hempty1 : tkPruneStep (T30.induce (tkPruneStep T30 2 R₀)) 2 R₁ = ∅ := by
    rw [← image_tkPruneStep_iso e 2 {0}, star2_tkPruneStep_eq_empty 2 star2_minResolving_zero,
      Set.image_empty]
  let seq : TkPruningSeq 2 T30 :=
    .step R₀ hR₀ ⟨V30.u 0, hS_eq ▸ Set.mem_insert (V30.u 0) _⟩ (.stop R₁ hR₁ hempty1)
  have hfc : seq.finalCard = 2 := by
    change Nat.card (tkPruneStep T30 2 R₀) = 2
    rw [← Nat.card_eq_of_bijective _ e.toEquiv.bijective,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdim := truncatedMetricDim_of_isInTkFamily (by decide) isInTkFamily_T30 seq
  have hsa : seq.sumAll = 9 := by
    change R₀.card + R₁.card = 9; rw [hR₀_card, show R₁.card = 1 by simp [R₁]]
  have hsb : seq.sumBefore = 8 := by change R₀.card + 0 = 8; exact hR₀_card
  refine ⟨isInTkFamily_T30, ⟨seq, rfl, hfc, hsb, hsa⟩, ?_⟩
  rw [hdim, ite_eq_right_iff.mpr (by omega), hsa]

end TwoStepWitness
end Papers.arxiv_2106_14314
