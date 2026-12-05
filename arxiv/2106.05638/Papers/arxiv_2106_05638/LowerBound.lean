module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2106_05638.Chips
import Papers.arxiv_2106_05638.Entropy
import Papers.arxiv_2106_05638.Geometry
import Papers.arxiv_2106_05638.LowerBoundAdv
import Papers.arxiv_2106_05638.LowerBoundKD

/-!
# Order-Oblivious Comparison-Based Lower Bound (Section 3)

Formalizes Theorem `thm:lower_bound` (`main.tex:253-340`) and Corollary `cor:simple_lower_bound`
(`main.tex:343-348`) of arXiv:2106.05638 using the kd-tree adversary argument, the amortized
free-capacity imbalance potential, and Lemmas `lemma:force`, `lemma:shield`, and `lemma:chips`.

## Main results

- `theorem_lower_bound_participating` (`thm:lower_bound`, Part 1):
  `∃ c > 0, ∀ S, IsGeneralPosition S → c * n * (H(S) + 1) ≤ optParticipating S`.
- `theorem_lower_bound_pairs` (`thm:lower_bound`, Part 2):
  `∃ c > 0, ∀ S, IsGeneralPosition S → c * (n * (H(S) + 1) + h) ≤ optPairs S`.
- `cor_simple_lower_bound` (`cor:simple_lower_bound`):
  `∃ c > 0, ∀ S, IsGeneralPosition S → c * |participatingPoints S| * log₂ |S| ≤ optParticipating S`.
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib

/-! ### Initial state, post-processing to a permutation, and `≤ 4` floating chips -/

private theorem exists_initState {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    (hredPts : (tree .red).pts = S.filter (fun p ↦ p.color = .red))
    (hbluePts : (tree .blue).pts = S.filter (fun p ↦ p.color = .blue))
    {σ₀ : Fin n → ColoredPoint} (hperm₀ : IsPermutationOf σ₀ S) :
    ∃ st₀ : AdvState n,
      AdvInv tree (fun i ↦ (σ₀ i).color) st₀ ∧
      energy tree (fun i ↦ (σ₀ i).color) st₀ = 0 := by
  classical
  let col : Fin n → Color := fun i ↦ (σ₀ i).color
  let fix0 : Fin n → Option ColoredPoint := fun i ↦
    match tree (col i) with
    | .leaf _ _ => some (σ₀ i)
    | .node _ _ _ _ _ => none
  let st₀ : AdvState n := ⟨fun _ ↦ [], fix0⟩
  have hcnt_nil : ∀ c : Color, countSub col st₀ c [] = (tree c).pts.card := by
    intro c
    rw [countSub_eq_card]
    have hbij : (Finset.univ.filter (fun i : Fin n ↦ col i = c ∧ [] <+: st₀.pos i)).card =
        (S.filter (fun p ↦ p.color = c)).card := by
      refine Finset.card_bij (fun i _ ↦ σ₀ i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨hperm₀.mem i, (Finset.mem_filter.mp hi).2.1⟩
      · intro i₁ _ i₂ _ heq; exact hperm₀.1 heq
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        obtain ⟨i, rfl⟩ := Set.mem_range.mp (hperm₀.2.symm ▸ Finset.mem_coe.mpr hp'.1)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2, List.nil_prefix⟩, rfl⟩
    cases c
    · rw [hbij, hredPts]
    · rw [hbij, hbluePts]
  have hcnt_cons : ∀ c d ds, countSub col st₀ c (d :: ds) = 0 := by
    intro c d ds
    rw [countSub_eq_card]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    exact List.cons_ne_nil d ds (List.prefix_nil.mp h.2)
  have hinv₀ : AdvInv tree col st₀ := by
    refine ⟨fun i ↦ by simp [st₀], ?_, ?_, ?_, ?_⟩
    · intro i B P hsub
      simp only [st₀, KDTree.sub_nil, Option.some.injEq] at hsub
      refine ⟨σ₀ i, ?_, by simp [st₀, fix0, hsub]⟩
      have hpts : (tree (col i)).pts = P := by rw [hsub]; rfl
      rw [← hpts]
      cases hc : col i
      · rw [hredPts]; exact Finset.mem_filter.mpr ⟨hperm₀.mem i, hc⟩
      · rw [hbluePts]; exact Finset.mem_filter.mpr ⟨hperm₀.mem i, hc⟩
    · intro i B ax s l r hsub
      simp only [st₀, KDTree.sub_nil, Option.some.injEq] at hsub
      simp [st₀, fix0, hsub]
    · intro i j p h1 h2
      dsimp only [st₀, fix0] at h1 h2
      cases hti : tree (col i) <;> cases htj : tree (col j) <;>
        simp [hti, htj] at h1 h2
      exact hperm₀.1 (h1.trans h2.symm)
    · intro c u _
      cases u with
      | nil => simp [ptsCard_eq_of_sub_some (KDTree.sub_nil (tree c)), hcnt_nil c]
      | cons d ds => rw [hcnt_cons]; exact Nat.zero_le _
  have he₀ : energy tree col st₀ = 0 := by
    have hd0 : totalDepth st₀ = 0 := by simp [totalDepth_eq_sum, st₀]
    have hterm0 : ∀ c : Color, ∀ u ∈ (tree c).interiorPaths.toFinset,
        nodeTerm tree col st₀ c u = 0 := by
      intro c u hu
      rcases ((tree c).mem_interiorPaths_iff u).mp (List.mem_toFinset.mp hu) with
        ⟨B, ax, s, l, r, hsub⟩
      have hwfN := (KDTree.wellFormed_sub (hwf c) hsub).1
      have h2 : 2 ≤ (l.pts ∪ r.pts).card := hwfN.2.2.2.2.2.2.1
      have hlcard : l.pts.card = (l.pts ∪ r.pts).card / 2 := hwfN.2.2.2.2.2.2.2.2.1
      have hrcard : r.pts.card = (l.pts ∪ r.pts).card - (l.pts ∪ r.pts).card / 2 :=
        hwfN.2.2.2.2.2.2.2.2.2.1
      have hne_nil : ∀ d : Bool, countSub col st₀ c (u ++ [d]) = 0 := by
        intro d
        cases hEq : u ++ [d] with
        | nil => exact absurd hEq (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil d []))
        | cons b bs => exact hcnt_cons c b bs
      have hfL : freeCap tree col st₀ c (u ++ [false]) = l.pts.card := by
        rw [freeCap_eq_sub, hne_nil false, ptsCard_eq_of_sub_some (sub_child_some hsub false)]; simp
      have hfR : freeCap tree col st₀ c (u ++ [true]) = r.pts.card := by
        rw [freeCap_eq_sub, hne_nil true, ptsCard_eq_of_sub_some (sub_child_some hsub true)]; simp
      rw [nodeTerm_eq, pairTerm_eq, hfL, hfR]
      omega
    rw [energy_eq_sum, hd0, Finset.sum_eq_zero (hterm0 .red), Finset.sum_eq_zero (hterm0 .blue)]
    omega
  exact ⟨st₀, hinv₀, he₀⟩

/-- Post-processing: greedily pushes all remaining floating indices to leaves to obtain a full
bijection `σ : Fin n → ColoredPoint` onto `S` conforming to `st_end`. -/
private theorem exists_postProcess {S : Finset ColoredPoint} {n : ℕ}
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    (hn : n = S.card) {col : Fin n → Color}
    (st_end : AdvState n) (hinv_end : AdvInv tree col st_end) :
    ∃ (st_post : AdvState n) (σ : Fin n → ColoredPoint),
      AdvInv tree col st_post ∧
      AdvLe st_end st_post ∧
      IsPermutationOf σ S ∧
      ConformsToState tree col st_post σ ∧
      (∀ i : Fin n, ∃ B P, (tree (col i)).sub (st_post.pos i) = some (.leaf B P) ∧
        st_post.fixed i = some (σ i) ∧ σ i ∈ P) := by
  classical
  let H : ℕ := max (tree .red).height (tree .blue).height
  have hH_ge : ∀ (st : AdvState n) (k : Fin n), AdvInv tree col st → (st.pos k).length ≤ H := by
    intro st k hinv
    cases hsub : (tree (col k)).sub (st.pos k) with
    | none => have := hinv.1 k; rw [hsub] at this; exact absurd this (by decide)
    | some subT =>
      have h1 := sub_length_le_height hsub
      cases hc : col k
      · rw [hc] at h1; exact le_trans h1 (le_max_left _ _)
      · rw [hc] at h1; exact le_trans h1 (le_max_right _ _)
  have hfix_all : ∀ m (st : AdvState n), AdvInv tree col st →
      (∑ i : Fin n, (H - (st.pos i).length)) ≤ m →
      ∃ st_post : AdvState n, AdvInv tree col st_post ∧ AdvLe st st_post ∧
        ∀ i : Fin n, ∃ B P, (tree (col i)).sub (st_post.pos i) = some (.leaf B P) := by
    intro m
    induction m with
    | zero =>
      intro st hinv hm
      refine ⟨st, hinv, advLe_refl st, fun i ↦ ?_⟩
      cases hsub : (tree (col i)).sub (st.pos i) with
      | none => have := hinv.1 i; rw [hsub] at this; exact absurd this (by decide)
      | some subT =>
        cases subT with
        | leaf B P => exact ⟨B, P, rfl⟩
        | node B ax s l r =>
          have h1 := sub_length_le_height (sub_child_some hsub false)
          have h2 : (st.pos i).length + 1 ≤ H := by
            cases hc : col i
            · rw [hc, List.length_append, List.length_singleton] at h1
              exact le_trans h1 (le_max_left _ _)
            · rw [hc, List.length_append, List.length_singleton] at h1
              exact le_trans h1 (le_max_right _ _)
          have h3 : H - (st.pos i).length ≤ ∑ k : Fin n, (H - (st.pos k).length) :=
            Finset.single_le_sum (f := fun k : Fin n ↦ H - (st.pos k).length)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
    | succ m ih =>
      intro st hinv hm
      by_cases hex : ∃ i : Fin n, ∃ B ax s l r,
          (tree (col i)).sub (st.pos i) = some (.node B ax s l r)
      · rcases hex with ⟨i, B, ax, s, l, r, hsub⟩
        have htot := exists_free_child_of_interior hwf hinv hsub
        have hdir : ∃ dir : Bool, 0 < freeCap tree col st (col i) (st.pos i ++ [dir]) := by
          by_cases h : 0 < freeCap tree col st (col i) (st.pos i ++ [false])
          · exact ⟨false, h⟩
          · exact ⟨true, by omega⟩
        rcases hdir with ⟨dir, hfree⟩
        obtain ⟨st₁, hpos₁, hinv₁, hle₁, _, _, _⟩ := exists_pushIndex hwf hinv hsub dir hfree
        have hsum_lt : (∑ k : Fin n, (H - (st₁.pos k).length)) <
            ∑ k : Fin n, (H - (st.pos k).length) := by
          refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, ?_⟩
          · intro k _
            have hlk := (hle₁ k).1.length_le
            omega
          · have hHi₁ := hH_ge st₁ i hinv₁
            rw [hpos₁, Function.update_self, List.length_append, List.length_singleton] at hHi₁ ⊢
            omega
        obtain ⟨st_post, hinv_p, hle_p, hleaf_p⟩ := ih st₁ hinv₁ (by omega)
        exact ⟨st_post, hinv_p, advLe_trans hle₁ hle_p, hleaf_p⟩
      · refine ⟨st, hinv, advLe_refl st, fun i ↦ ?_⟩
        cases hsub : (tree (col i)).sub (st.pos i) with
        | none => have := hinv.1 i; rw [hsub] at this; exact absurd this (by decide)
        | some subT =>
          cases subT with
          | leaf B P => exact ⟨B, P, rfl⟩
          | node B ax s l r => exact absurd ⟨i, B, ax, s, l, r, hsub⟩ hex
  obtain ⟨st_post, hinv_p, hle_p, hleaf_p⟩ :=
    hfix_all (∑ i : Fin n, (H - (st_end.pos i).length)) st_end hinv_end le_rfl
  let defaultPt : ColoredPoint := ⟨0, 0, .red⟩
  let σ : Fin n → ColoredPoint := fun i ↦ (st_post.fixed i).getD defaultPt
  have hσ_spec : ∀ i : Fin n, ∃ B P,
      (tree (col i)).sub (st_post.pos i) = some (.leaf B P) ∧
      st_post.fixed i = some (σ i) ∧ σ i ∈ P := by
    intro i
    obtain ⟨B, P, hsub⟩ := hleaf_p i
    obtain ⟨p, hpP, hfp⟩ := hinv_p.2.1 i B P hsub
    have hσi : σ i = p := by simp [σ, hfp]
    exact ⟨B, P, hsub, by rwa [hσi], by rwa [hσi]⟩
  have hσ_inj : Function.Injective σ := by
    intro i j heq
    obtain ⟨_, _, _, hfi, _⟩ := hσ_spec i
    obtain ⟨_, _, _, hfj, _⟩ := hσ_spec j
    rw [heq] at hfi
    exact hinv_p.2.2.2.1 i j (σ j) hfi hfj
  have hσ_mem : ∀ i : Fin n, σ i ∈ S ∧ (σ i).color = col i := by
    intro i
    obtain ⟨B, P, hsub, _, hmem⟩ := hσ_spec i
    have hwfP := (KDTree.wellFormed_sub (hwf (col i)) hsub).1
    have h := (KDTree.pts_eq_filter hwfP (σ i)).mp hmem
    exact ⟨h.1, h.2.1⟩
  have hperm : IsPermutationOf σ S := by
    refine ⟨hσ_inj, ?_⟩
    have hsubS : Finset.univ.image σ ⊆ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact (hσ_mem i).1
    have hcard_eq : (Finset.univ.image σ).card = S.card := by
      rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_fin, hn]
    have hfin_eq : Finset.univ.image σ = S := Finset.eq_of_subset_of_card_le hsubS hcard_eq.ge
    ext p
    simp only [Set.mem_range, Finset.mem_coe, ← hfin_eq, Finset.mem_image, Finset.mem_univ,
      true_and]
  have hconf : ConformsToState tree col st_post σ := by
    refine ⟨fun i ↦ (hσ_mem i).2, fun i p hp ↦ ?_, fun i subT hsub ↦ ?_⟩
    · obtain ⟨_, _, _, hfi, _⟩ := hσ_spec i
      rw [hp] at hfi; injection hfi with h; exact h.symm
    · obtain ⟨B, P, hleaf, _, hmem⟩ := hσ_spec i
      rw [hleaf] at hsub; injection hsub with hEq; subst hEq
      exact (KDTree.box_valid (KDTree.wellFormed_sub (hwf (col i)) hleaf).1).2.2 (σ i) hmem
  exact ⟨st_post, σ, hinv_p, hle_p, hperm, hconf, hσ_spec⟩

/-- Every root-to-leaf path in `T_red` or `T_blue` contains at most `4` floating indices at
`st_end` (`main.tex:329`). -/
private theorem floating_on_path_le_four {S : Finset ColoredPoint} (hgp : IsGeneralPosition S)
    {n : ℕ} (hn : n = S.card)
    {tree : Color → KDTree} (hwf : ∀ c, (tree c).WellFormed S c 0)
    {col : Fin n → Color} {A : CompAlg (fun m ↦ Finset (Fin m))}
    (hA : A.IsCorrectParticipating)
    {st_end : AdvState n} (hinv_end : AdvInv tree col st_end)
    {out : Finset (Fin n)}
    (heval_all : ∀ τ : Fin n → ColoredPoint, ConformsToState tree col st_end τ → A.eval τ = out)
    {σ : Fin n → ColoredPoint} (hperm : IsPermutationOf σ S)
    (hconf_σ : ConformsToState tree col st_end σ)
    (c : Color) (L : List Bool) (_hL : L ∈ (tree c).leafPaths) :
    (Finset.univ.filter (fun i : Fin n ↦
      col i = c ∧ st_end.fixed i = none ∧ st_end.pos i <+: L)).card ≤ 4 := by
  classical
  let F := Finset.univ.filter (fun i : Fin n ↦
    col i = c ∧ st_end.fixed i = none ∧ st_end.pos i <+: L)
  by_contra hgt
  have h5 : 5 ≤ F.card := by dsimp only [F]; omega
  -- Extract 5 distinct indices from `F`.
  obtain ⟨G, hGF, hGcard⟩ := Finset.exists_subset_card_eq h5
  have hGequiv : Nonempty (Fin 5 ≃ G) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [hGcard])).symm⟩
  obtain ⟨e⟩ := hGequiv
  let idx : Fin 5 → Fin n := fun k ↦ (e k).1
  have hidx_inj : Function.Injective idx := fun a b h ↦ e.injective (Subtype.ext h)
  have hidx_F : ∀ k : Fin 5, idx k ∈ F := fun k ↦ hGF (e k).2
  -- Pick `k0` with maximal depth `|(st_end.pos (idx k)).length|`.
  obtain ⟨k0, _, hk0_max⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin 5 ↦ (st_end.pos (idx k)).length) ⟨0, Finset.mem_univ 0⟩
  let uMax := st_end.pos (idx k0)
  have huMax_col : col (idx k0) = c := (Finset.mem_filter.mp (hidx_F k0)).2.1
  have huMax_none : st_end.fixed (idx k0) = none := (Finset.mem_filter.mp (hidx_F k0)).2.2.1
  -- Since `idx k0` is floating, `uMax` is an interior node of `tree c`.
  have huMax_node : ∃ B ax s l r, (tree c).sub uMax = some (.node B ax s l r) := by
    cases hsub : (tree c).sub uMax with
    | none =>
      have := hinv_end.1 (idx k0)
      rw [huMax_col, hsub] at this; exact absurd this (by decide)
    | some subT =>
      cases subT with
      | leaf B P =>
        obtain ⟨p, _, hfp⟩ := hinv_end.2.1 (idx k0) B P (by rw [huMax_col]; exact hsub)
        have hbad := huMax_none.symm.trans hfp; cases hbad
      | node B ax s l r => exact ⟨B, ax, s, l, r, rfl⟩
  rcases huMax_node with ⟨B, ax, s, l, r, hsubB⟩
  have hwfB := (KDTree.wellFormed_sub (hwf c) hsubB).1
  have hBnd : B.IsNonDegenerate := hwfB.1
  have hBbd : B.NoBoundaryPoints S := hwfB.2.1
  have hBnotSafe : ¬IsSafe S B := by
    intro hsafe
    refine hwfB.2.2.2.2.2.1 ⟨B, hBbd, fun p hp ↦ ?_, hsafe⟩
    exact ((KDTree.pts_eq_filter hwfB p).mp hp).2.2
  -- For every `k : Fin 5`, `st_end.pos (idx k)` is a prefix of `uMax`.
  have hsubbox_all : ∀ k : Fin 5, ∀ subK,
      (tree (col (idx k))).sub (st_end.pos (idx k)) = some subK → B.Subbox subK.box := by
    intro k subK hsubK
    have hkF := (Finset.mem_filter.mp (hidx_F k)).2
    have hcolK : col (idx k) = c := hkF.1
    rw [hcolK] at hsubK
    have hprefK : st_end.pos (idx k) <+: L := hkF.2.2
    have hprefM : uMax <+: L := (Finset.mem_filter.mp (hidx_F k0)).2.2.2
    have hlenK : (st_end.pos (idx k)).length ≤ uMax.length := hk0_max k (Finset.mem_univ k)
    have hprefKM : st_end.pos (idx k) <+: uMax := by
      rcases hprefK with ⟨tK, htK⟩
      rcases hprefM with ⟨tM, htM⟩
      have h1 : st_end.pos (idx k) = L.take (st_end.pos (idx k)).length := by
        rw [← htK, List.take_left]
      have h2 : uMax = L.take uMax.length := by
        rw [← htM, List.take_left]
      rw [h1, h2]
      exact List.take_prefix_take_left hlenK
    rcases hprefKM with ⟨tail, htail⟩
    have hsubTail : subK.sub tail = some (.node B ax s l r) := by
      have := sub_append (v := tail) hsubK
      rw [htail, hsubB] at this
      exact this.symm
    have hwfK := (KDTree.wellFormed_sub (hwf c) hsubK).1
    exact (KDTree.wellFormed_sub hwfK hsubTail).2
  -- Case split on whether `idx 0 ∈ out`.
  by_cases hmem0 : idx 0 ∈ out
  · -- Case B (`idx 0 ∈ out`): shield `σ (idx 0)` using the 5 floating indices in `B`!
    let p5 : Fin 5 → ColoredPoint := fun k ↦ σ (idx k)
    have hp5S : ∀ k, p5 k ∈ S := fun k ↦ hperm.mem (idx k)
    have hp5Col : ∀ k, (p5 k).color = c := fun k ↦
      (hconf_σ.1 (idx k)).trans (Finset.mem_filter.mp (hidx_F k)).2.1
    have hp5Inj : Function.Injective p5 := hperm.1.comp hidx_inj
    obtain ⟨q5, S', hqCol, hqInt, hqInj, hS'card, hS'mem, hgp', hnotPart⟩ :=
      lemma_shield hgp hp5S hp5Col hp5Inj hBnd
    let σ' : Fin n → ColoredPoint := fun j ↦
      if h : ∃ k : Fin 5, idx k = j then q5 (Classical.choose h) else σ j
    have hσ'_idx : ∀ k : Fin 5, σ' (idx k) = q5 k := by
      intro k
      have hex : ∃ k' : Fin 5, idx k' = idx k := ⟨k, rfl⟩
      simp only [σ', hex, ↓reduceDIte]
      have hEq : Classical.choose hex = k := hidx_inj (Classical.choose_spec hex)
      rw [hEq]
    have hσ'_other : ∀ j : Fin n, (∀ k : Fin 5, idx k ≠ j) → σ' j = σ j := by
      intro j hj
      have hno : ¬∃ k : Fin 5, idx k = j := fun ⟨k, hk⟩ ↦ hj k hk
      simp only [σ', hno, ↓reduceDIte]
    have hconf' : ConformsToState tree col st_end σ' := by
      refine ⟨fun j ↦ ?_, fun j p hp ↦ ?_, fun j subT hsub ↦ ?_⟩
      · by_cases h : ∃ k : Fin 5, idx k = j
        · rcases h with ⟨k, rfl⟩
          rw [hσ'_idx k, hqCol k]; exact hconf_σ.1 (idx k)
        · push Not at h; rw [hσ'_other j h]; exact hconf_σ.1 j
      · have hno : ∀ k : Fin 5, idx k ≠ j := by
          intro k hkj
          subst hkj
          have hnone := (Finset.mem_filter.mp (hidx_F k)).2.2.1
          have hbad := hp.symm.trans hnone; cases hbad
        rw [hσ'_other j hno]
        exact hconf_σ.2.1 j p hp
      · by_cases h : ∃ k : Fin 5, idx k = j
        · rcases h with ⟨k, rfl⟩
          rw [hσ'_idx k]
          have hsb := hsubbox_all k subT hsub
          have hint := hqInt k
          exact ⟨lt_of_le_of_lt hsb.1 hint.1, lt_of_lt_of_le hint.2.1 hsb.2.1,
            lt_of_le_of_lt hsb.2.2.1 hint.2.2.1, lt_of_lt_of_le hint.2.2.2 hsb.2.2.2⟩
        · push Not at h; rw [hσ'_other j h]; exact hconf_σ.2.2 j subT hsub
    have hσ'_perm : IsPermutationOf σ' S' := by
      have hmemS' : ∀ j : Fin n, σ' j ∈ S' := by
        intro j
        by_cases h : ∃ k : Fin 5, idx k = j
        · rcases h with ⟨k, rfl⟩
          rw [hσ'_idx k]; exact (hS'mem (q5 k)).mpr (Or.inl ⟨k, rfl⟩)
        · push Not at h
          rw [hσ'_other j h]
          exact (hS'mem (σ j)).mpr (Or.inr ⟨hperm.mem j, fun k hk ↦ h k (hperm.1 hk.symm)⟩)
      have hsurj : ∀ r ∈ S', ∃ j : Fin n, σ' j = r := by
        intro r hr
        rcases (hS'mem r).mp hr with ⟨k, rfl⟩ | ⟨hrS, hrne⟩
        · exact ⟨idx k, hσ'_idx k⟩
        · obtain ⟨j, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hrS)
          have hno : ∀ k : Fin 5, idx k ≠ j := fun k hk ↦ hrne k (congrArg σ hk.symm)
          exact ⟨j, hσ'_other j hno⟩
      have hcardEq : S'.card = n := hS'card.trans hn.symm
      have hinj : Function.Injective σ' := by
        have hEq : Finset.univ.image σ' = S' := by
          ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hmemS' j, hsurj r⟩
        have hle : (Finset.univ : Finset (Fin n)).card ≤ (Finset.univ.image σ').card := by
          rw [hEq, hcardEq, Finset.card_fin]
        intro a b hab
        exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le hle)
          (Finset.mem_univ a) (Finset.mem_univ b) hab
      refine ⟨hinj, ?_⟩
      ext r; simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hmemS' j, hsurj r⟩
    have hev' : A.eval σ' = out := heval_all σ' hconf'
    have hpart0 : ParticipatesIn S' (σ' (idx 0)) :=
      (hA σ' S' hgp' hσ'_perm (idx 0)).mp (hev'.symm ▸ hmem0)
    rw [hσ'_idx 0] at hpart0
    exact hnotPart hpart0
  · -- Case A (`idx 0 ∉ out`): force `σ (idx 0)` to participate inside `B`!
    obtain ⟨p', S', hp'Col, hp'Int, hS'card, hS'mem, hgp', hpart'⟩ :=
      lemma_force hgp (hperm.mem (idx 0)) hBnd hBbd hBnotSafe
    let σ' : Fin n → ColoredPoint := Function.update σ (idx 0) p'
    have hconf' : ConformsToState tree col st_end σ' := by
      refine ⟨fun j ↦ ?_, fun j p hp ↦ ?_, fun j subT hsub ↦ ?_⟩
      · by_cases hj : j = idx 0
        · subst hj; simp [σ', hp'Col, hconf_σ.1]
        · simp [σ', Function.update_of_ne hj, hconf_σ.1]
      · have hj : j ≠ idx 0 := by
          rintro rfl
          have hnone := (Finset.mem_filter.mp (hidx_F 0)).2.2.1
          have hbad := hp.symm.trans hnone; cases hbad
        dsimp only [σ']; rw [Function.update_of_ne hj]; exact hconf_σ.2.1 j p hp
      · by_cases hj : j = idx 0
        · subst hj
          dsimp only [σ']; rw [Function.update_self]
          have hsb := hsubbox_all 0 subT hsub
          exact ⟨lt_of_le_of_lt hsb.1 hp'Int.1, lt_of_lt_of_le hp'Int.2.1 hsb.2.1,
            lt_of_le_of_lt hsb.2.2.1 hp'Int.2.2.1, lt_of_lt_of_le hp'Int.2.2.2 hsb.2.2.2⟩
        · dsimp only [σ']; rw [Function.update_of_ne hj]; exact hconf_σ.2.2 j subT hsub
    have hσ'_perm : IsPermutationOf σ' S' := by
      have hmemS' : ∀ j : Fin n, σ' j ∈ S' := by
        intro j
        by_cases hj : j = idx 0
        · subst hj; dsimp only [σ']; rw [Function.update_self]
          exact (hS'mem p').mpr (Or.inl rfl)
        · dsimp only [σ']; rw [Function.update_of_ne hj]
          exact (hS'mem (σ j)).mpr (Or.inr ⟨hperm.mem j, hperm.1.ne hj⟩)
      have hsurj : ∀ r ∈ S', ∃ j : Fin n, σ' j = r := by
        intro r hr
        rcases (hS'mem r).mp hr with rfl | ⟨hrS, hrne⟩
        · exact ⟨idx 0, Function.update_self _ _ _⟩
        · obtain ⟨j, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hrS)
          have hj : j ≠ idx 0 := fun h ↦ hrne (congrArg σ h)
          exact ⟨j, Function.update_of_ne hj _ _⟩
      have hcardEq : S'.card = n := hS'card.trans hn.symm
      have hinj : Function.Injective σ' := by
        have hEq : Finset.univ.image σ' = S' := by
          ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hmemS' j, hsurj r⟩
        have hle : (Finset.univ : Finset (Fin n)).card ≤ (Finset.univ.image σ').card := by
          rw [hEq, hcardEq, Finset.card_fin]
        intro a b hab
        exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le hle)
          (Finset.mem_univ a) (Finset.mem_univ b) hab
      refine ⟨hinj, ?_⟩
      ext r; simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hmemS' j, hsurj r⟩
    have hev' : A.eval σ' = out := heval_all σ' hconf'
    have hmem0' : idx 0 ∈ A.eval σ' :=
      (hA σ' S' hgp' hσ'_perm (idx 0)).mpr (by simpa [σ'] using hpart')
    rw [hev'] at hmem0'
    exact hmem0 hmem0'

/-! ### Main lower bound theorems (`thm:lower_bound` and `cor:simple_lower_bound`) -/

/-- **Theorem `thm:lower_bound` (Part 1, `main.tex:253-340`)**: In the order-oblivious
comparison-based model, reporting participating points requires `Ω(n (H(S) + 1))` operations
(with explicit constant `1 / 14`). -/
theorem theorem_lower_bound_participating :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ColoredPoint, IsGeneralPosition S →
      c * (S.card : ℝ) * (structuralEntropy S + 1) ≤ (optParticipating S : ℝ) := by
  classical
  refine ⟨1 / 14, by norm_num, fun S hgp ↦ ?_⟩
  by_cases hSempty : S = ∅
  · subst hSempty; simp
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
  have hbound_all : ∀ A : CompAlg (fun m ↦ Finset (Fin m)), A.IsCorrectParticipating →
      (1 / 14 : ℝ) * (S.card : ℝ) * (structuralEntropy S + 1) ≤
        (A.maxRuntimeParticipating S : ℝ) := by
    intro A hA
    obtain ⟨T_red, hwfR, hredPts⟩ := exists_kdTree hgp .red
    obtain ⟨T_blue, hwfB, hbluePts⟩ := exists_kdTree hgp .blue
    let tree : Color → KDTree := fun c ↦ match c with | .red => T_red | .blue => T_blue
    have hwf : ∀ c, (tree c).WellFormed S c 0 := by intro c; cases c <;> assumption
    obtain ⟨σ₀, hperm₀⟩ := exists_isPermutationOf S
    let col : Fin S.card → Color := fun i ↦ (σ₀ i).color
    obtain ⟨st₀, hinv₀, he₀⟩ := exists_initState hwf hredPts hbluePts hperm₀
    obtain ⟨out, st_end, hinv_end, _, hrun⟩ := exists_runAdv hwf (A S.card col) st₀ hinv₀
    obtain ⟨st_post, σ, hinv_p, hle_p, hperm, hconf_p, hσ_spec⟩ :=
      exists_postProcess hwf rfl st_end hinv_end
    have hconf_end : ConformsToState tree col st_end σ :=
      conformsToState_of_advLe hwf hinv_p hle_p hconf_p
    have heval_all : ∀ τ : Fin S.card → ColoredPoint,
        ConformsToState tree col st_end τ → A.eval τ = out := by
      intro τ hconfτ
      have hcolEq : (fun i ↦ (τ i).color) = col := funext hconfτ.1
      change (A S.card (fun i ↦ (τ i).color)).eval (compOracle τ) = out
      rw [hcolEq]
      exact (hrun τ hconfτ).1
    have hE_le : energy tree col st_end ≤ 8 * (A.cmpCount σ : ℤ) := by
      have hcolEq : (fun i ↦ (σ i).color) = col := funext hconf_end.1
      have h := (hrun σ hconf_end).2
      rw [he₀, zero_add] at h
      simpa [CompAlg.cmpCount_eq, hcolEq] using h
    have hD_end_le : totalDepth st_end ≤ 8 * (A.cmpCount σ : ℤ) + 2 * (S.card : ℤ) := by
      have h1 := totalDepth_le_energy_add_two_n (col := col) hwf hredPts hbluePts rfl st_end
      omega
    -- Apply `lemma_chips` to floating indices of each color.
    have hchips_color : ∀ c : Color,
        (∑ i ∈ Finset.univ.filter (fun i : Fin S.card ↦ col i = c),
          ((st_post.pos i).length - (st_end.pos i).length)) ≤
          4 * ((tree c).numNodes - 1) := by
      intro c
      let chipsC := Finset.univ.filter (fun i : Fin S.card ↦ col i = c ∧ st_end.fixed i = none)
      have hsum_eq :
          (∑ i ∈ Finset.univ.filter (fun i : Fin S.card ↦ col i = c),
            ((st_post.pos i).length - (st_end.pos i).length)) =
          ∑ i ∈ chipsC, ((boolPathToNat (st_post.pos i)).length -
            (boolPathToNat (st_end.pos i)).length) := by
        have hsub : chipsC ⊆ Finset.univ.filter (fun i : Fin S.card ↦ col i = c) :=
          fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [boolPathToNat_length, boolPathToNat_length]
        · intro i hi hnot
          have hcol_i : (σ₀ i).color = c := (Finset.mem_filter.mp hi).2
          have hnot_none : st_end.fixed i ≠ none := fun hn ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_i, hn⟩)
          -- Fixed index sits at a leaf in `st_end`, so `st_post.pos i = st_end.pos i`!
          cases hsubE : (tree c).sub (st_end.pos i) with
          | none =>
            have := hinv_end.1 i; dsimp only at this
            rw [hcol_i, hsubE] at this; exact absurd this (by decide)
          | some subT =>
            cases subT with
            | node B ax s l r =>
              exact absurd
                (hinv_end.2.2.1 i B ax s l r (by dsimp only; rw [hcol_i]; exact hsubE))
                hnot_none
            | leaf B P =>
              rcases (hle_p i).1 with ⟨tail, htail⟩
              cases tail with
              | nil => simp [← htail]
              | cons d ds =>
                have hnone := sub_append hsubE (v := d :: ds)
                rw [htail] at hnone
                have hsome := hinv_p.1 i; dsimp only at hsome
                rw [hcol_i, hnone] at hsome
                simp at hsome
      rw [hsum_eq, ← (tree c).numNodes_toRootedTree]
      refine lemma_chips (tree c).toRootedTree 4 chipsC
        (fun i ↦ boolPathToNat (st_end.pos i)) (fun i ↦ boolPathToNat (st_post.pos i)) ?_ ?_
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        have hcol_i : (σ₀ i).color = c := hi'.1
        obtain ⟨B, P, hleafP, _, _⟩ := hσ_spec i
        rw [hcol_i] at hleafP
        have hv : ((tree c).toRootedTree).ValidPos (boolPathToNat (st_end.pos i)) := by
          rw [RootedTree.validPos_iff, KDTree.sub_toRootedTree]
          have hsome := hinv_end.1 i; dsimp only at hsome
          rw [hcol_i] at hsome
          cases h : (tree c).sub (st_end.pos i) <;> simp [h] at hsome ⊢
        have hl : ((tree c).toRootedTree).IsLeaf (boolPathToNat (st_post.pos i)) := by
          rw [RootedTree.isLeaf_iff, KDTree.sub_toRootedTree, hleafP]; rfl
        exact ⟨hv, hl, (boolPathToNat_prefix_iff _ _).mpr (hle_p i).1⟩
      · intro Lnat hLnat
        -- Recover binary path `L` corresponding to `Lnat`.
        have hrec : ∀ (U : KDTree) (p : List ℕ), U.toRootedTree.IsLeaf p →
            ∃ u ∈ U.leafPaths, boolPathToNat u = p := by
          intro U
          induction U with
          | leaf _ _ =>
            intro p hp
            cases p with
            | nil => exact ⟨[], by simp, rfl⟩
            | cons k ps => simp [RootedTree.isLeaf_iff] at hp
          | node _ _ _ l r ihl ihr =>
            intro p hp
            cases p with
            | nil => simp [RootedTree.isLeaf_iff] at hp
            | cons k ps =>
              cases k with
              | zero =>
                simp only [KDTree.toRootedTree_node, RootedTree.isLeaf_iff, RootedTree.subtree_cons]
                  at hp
                obtain ⟨u, hu, hbu⟩ := ihl ps hp
                exact ⟨false :: u, by simp [hu], by simp [hbu]⟩
              | succ k' =>
                cases k' with
                | zero =>
                  simp only [KDTree.toRootedTree_node, RootedTree.isLeaf_iff,
                    RootedTree.subtree_cons] at hp
                  obtain ⟨u, hu, hbu⟩ := ihr ps hp
                  exact ⟨true :: u, by simp [hu], by simp [hbu]⟩
                | succ k'' =>
                  simp [RootedTree.isLeaf_iff] at hp
        obtain ⟨L, hL, rfl⟩ := hrec (tree c) Lnat hLnat
        have hEq : chipsC.filter (fun i ↦ boolPathToNat (st_end.pos i) <+: boolPathToNat L) =
            Finset.univ.filter (fun i : Fin S.card ↦
              col i = c ∧ st_end.fixed i = none ∧ st_end.pos i <+: L) := by
          ext i
          simp [chipsC, boolPathToNat_prefix_iff, and_assoc]
        rw [hEq]
        exact floating_on_path_le_four hgp rfl hwf hA hinv_end heval_all hperm hconf_end c L hL
    have hnodes_le : ∀ c : Color, (tree c).numNodes - 1 ≤ 2 * (tree c).pts.card := by
      intro c
      by_cases hne : (tree c).pts.Nonempty
      · have := (tree c).numNodes_add_one_le_two_mul_card (hwf c) hne; omega
      · have he : (tree c).pts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        cases hT : tree c with
        | leaf _ _ => simp
        | node B ax s l r =>
          have hwfT := hwf c
          rw [hT] at hwfT
          have h2 : 2 ≤ (l.pts ∪ r.pts).card := hwfT.2.2.2.2.2.2.1
          have : (tree c).pts = l.pts ∪ r.pts := by rw [hT]; rfl
          rw [he] at this
          have := congrArg Finset.card this
          simp at this; omega
    have hD_diff : totalDepth st_post - totalDepth st_end ≤ 8 * (S.card : ℤ) := by
      have hnat_diff :
          (∑ i : Fin S.card, ((st_post.pos i).length - (st_end.pos i).length)) ≤ 8 * S.card := by
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin S.card ↦ col i = .red))
            (Finset.univ.filter (fun i : Fin S.card ↦ col i = .blue)) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have c1 := (Finset.mem_filter.mp h1).2
          have c2 := (Finset.mem_filter.mp h2).2
          rw [c1] at c2; exact Color.noConfusion c2
        have hunion : Finset.univ.filter (fun i : Fin S.card ↦ col i = .red) ∪
            Finset.univ.filter (fun i : Fin S.card ↦ col i = .blue) = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases col i <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hsum_split : (∑ i : Fin S.card, ((st_post.pos i).length - (st_end.pos i).length)) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin S.card ↦ col i = .red),
              ((st_post.pos i).length - (st_end.pos i).length)) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin S.card ↦ col i = .blue),
              ((st_post.pos i).length - (st_end.pos i).length)) := by
          rw [← Finset.sum_union hdisj, hunion]
        have hcards : (tree .red).pts.card + (tree .blue).pts.card = S.card := by
          have hd : Disjoint (S.filter (fun p ↦ p.color = .red))
              (S.filter (fun p ↦ p.color = .blue)) := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            have c1 := (Finset.mem_filter.mp h1).2
            have c2 := (Finset.mem_filter.mp h2).2
            rw [c1] at c2; exact Color.noConfusion c2
          have hu : S.filter (fun p ↦ p.color = .red) ∪ S.filter (fun p ↦ p.color = .blue) = S := by
            ext p; simp only [Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
              cases hc : p.color <;> [exact Or.inl ⟨h, rfl⟩; exact Or.inr ⟨h, rfl⟩]⟩
          rw [hredPts, hbluePts, ← Finset.card_union_of_disjoint hd, hu]
        have hR := hchips_color .red
        have hB := hchips_color .blue
        have hnR := hnodes_le .red
        have hnB := hnodes_le .blue
        omega
      have hcast : totalDepth st_post - totalDepth st_end =
          ((∑ i : Fin S.card, ((st_post.pos i).length - (st_end.pos i).length) : ℕ) : ℤ) := by
        rw [totalDepth_eq_sum, totalDepth_eq_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle := (hle_p i).1.length_le
        omega
      rw [hcast]
      exact_mod_cast hnat_diff
    -- Connect `totalDepth st_post` to `structuralEntropy S` via `kdTree_depth_entropy_bound`.
    let depthOf (p : ColoredPoint) : ℕ :=
      if h : ∃ i : Fin S.card, σ i = p then (st_post.pos (Classical.choose h)).length else 0
    have hdepth_σ : ∀ i : Fin S.card, depthOf (σ i) = (st_post.pos i).length := by
      intro i
      have hex : ∃ j : Fin S.card, σ j = σ i := ⟨i, rfl⟩
      simp only [depthOf, hex, ↓reduceDIte]
      rw [hperm.1 (Classical.choose_spec hex)]
    have hdepth_spec : ∀ p ∈ S,
        (p.color = .red → ∃ u ∈ T_red.leafPaths, ∃ B P,
          T_red.sub u = some (.leaf B P) ∧ p ∈ P ∧ depthOf p = u.length) ∧
        (p.color = .blue → ∃ u ∈ T_blue.leafPaths, ∃ B P,
          T_blue.sub u = some (.leaf B P) ∧ p ∈ P ∧ depthOf p = u.length) := by
      intro p hpS
      obtain ⟨i, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hpS)
      obtain ⟨B, P, hsub, _, hpP⟩ := hσ_spec i
      have hcol_i : (σ i).color = (σ₀ i).color := hconf_p.1 i
      constructor
      · intro hred
        have hci : (σ₀ i).color = .red := hcol_i.symm.trans hred
        rw [hci] at hsub
        exact ⟨st_post.pos i, (T_red.mem_leafPaths_iff _).mpr ⟨B, P, hsub⟩,
          B, P, hsub, hpP, hdepth_σ i⟩
      · intro hblue
        have hci : (σ₀ i).color = .blue := hcol_i.symm.trans hblue
        rw [hci] at hsub
        exact ⟨st_post.pos i, (T_blue.mem_leafPaths_iff _).mpr ⟨B, P, hsub⟩,
          B, P, hsub, hpP, hdepth_σ i⟩
    have hEnt := kdTree_depth_entropy_bound hwfR hwfB hredPts hbluePts depthOf hdepth_spec
    have hsum_depth : (∑ p ∈ S, (depthOf p : ℝ)) = (totalDepth st_post : ℝ) := by
      have hEq : (∑ p ∈ S, (depthOf p : ℝ)) = ∑ i : Fin S.card, (depthOf (σ i) : ℝ) := by
        symm
        refine Finset.sum_bij (fun i _ ↦ σ i) (fun i _ ↦ hperm.mem i)
          (fun _ _ _ _ h ↦ hperm.1 h) ?_ (fun _ _ ↦ rfl)
        intro p hp
        obtain ⟨i, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hp)
        exact ⟨i, Finset.mem_univ i, rfl⟩
      rw [hEq, totalDepth_eq_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hdepth_σ i]
    have hDpost_le : (totalDepth st_post : ℝ) ≤ 8 * (A.cmpCount σ : ℝ) + 10 * (S.card : ℝ) := by
      have hint : totalDepth st_post ≤ 8 * (A.cmpCount σ : ℤ) + 10 * (S.card : ℤ) := by omega
      exact_mod_cast hint
    have hrt_ge : (S.card : ℝ) + (A.cmpCount σ : ℝ) ≤ (A.maxRuntimeParticipating S : ℝ) := by
      have h1 : A.cmpCount σ ≤ A.steps σ := A.cmpCount_le_steps σ
      have h2 : A.runtimeParticipating σ ≤ A.maxRuntimeParticipating S :=
        A.runtimeParticipating_le_maxRuntime hperm
      have hnat : S.card + A.cmpCount σ ≤ A.maxRuntimeParticipating S := by
        rw [CompAlg.runtimeParticipating_eq] at h2; omega
      exact_mod_cast hnat
    rw [hsum_depth] at hEnt
    linarith
  -- Conclude via `le_optParticipating` and `Nat.ceil_le`.
  have hceil : Nat.ceil ((1 / 14 : ℝ) * (S.card : ℝ) * (structuralEntropy S + 1)) ≤
      optParticipating S :=
    le_optParticipating exists_correct_participating_alg fun A hA ↦
      Nat.ceil_le.mpr (hbound_all A hA)
  exact Nat.ceil_le.mp hceil

/-- **Theorem `thm:lower_bound` (Part 2, `main.tex:254`)**: Reporting visible red-blue pairs in the
order-oblivious comparison-based model requires `Ω(n (H(S) + 1) + h)` operations where
`h = |visibleRedBluePairs S|`. -/
theorem theorem_lower_bound_pairs :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ColoredPoint, IsGeneralPosition S →
      c * ((S.card : ℝ) * (structuralEntropy S + 1) + ((visibleRedBluePairs S).card : ℝ)) ≤
        (optPairs S : ℝ) := by
  obtain ⟨c, hc, hpart⟩ := theorem_lower_bound_participating
  refine ⟨min c 1, lt_min hc zero_lt_one, fun S hgp ↦ ?_⟩
  have h1 := hpart S hgp
  have h2 : (optParticipating S : ℝ) + ((visibleRedBluePairs S).card : ℝ) ≤ (optPairs S : ℝ) := by
    exact_mod_cast optParticipating_add_pairs_le_optPairs hgp
  have hnonneg1 : 0 ≤ (S.card : ℝ) * (structuralEntropy S + 1) := by
    have h0 : 0 ≤ structuralEntropy S := structuralEntropy_nonneg S
    positivity
  have hnonneg2 : (0 : ℝ) ≤ ((visibleRedBluePairs S).card : ℝ) := Nat.cast_nonneg _
  have hm1 : min c 1 * ((S.card : ℝ) * (structuralEntropy S + 1)) ≤
      c * ((S.card : ℝ) * (structuralEntropy S + 1)) :=
    mul_le_mul_of_nonneg_right (min_le_left c 1) hnonneg1
  have hm2 : min c 1 * ((visibleRedBluePairs S).card : ℝ) ≤ ((visibleRedBluePairs S).card : ℝ) :=
    by nlinarith [min_le_right c 1]
  linarith

/-- **Corollary `cor:simple_lower_bound`** (`main.tex:343-348`): In the order-oblivious
comparison-based model, reporting participating points requires `Ω(h log₂ n)` operations where
`h = |participatingPoints S|` and `n = |S|`. -/
theorem cor_simple_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ColoredPoint, IsGeneralPosition S →
      c * ((participatingPoints S).card : ℝ) * Real.logb 2 (S.card : ℝ) ≤
        (optParticipating S : ℝ) := by
  obtain ⟨c, hc, hpart⟩ := theorem_lower_bound_participating
  refine ⟨c, hc, fun S hgp ↦ ?_⟩
  have h1 := h_log_n_le_n_structuralEntropy hgp
  have h2 := hpart S hgp
  have h3 : (S.card : ℝ) * structuralEntropy S ≤ (S.card : ℝ) * (structuralEntropy S + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have h4 := mul_le_mul_of_nonneg_left (le_trans h1 h3) hc.le
  linarith

end Papers.arxiv_2106_05638
