module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Aliaj, Michael Molloy, "Adaptable
   and conflict colouring multigraphs with no cycles of length three or four", arXiv:2107.04253
   (v1), https://arxiv.org/abs/2107.04253, DOI: https://doi.org/10.1002/jgt.22956. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04253.Procedure

import Papers.arxiv_2107_04253.Counterexamples

/-!
# Main Conflict and Adaptable Choosability Theorems (`arXiv:2107.04253v1`)

Combines the Wasteful Colouring Procedure (`Procedure.lean`), stopping-step existence
(`Analysis.lean`), parallel-constraint deduplication, and Reed's Conflict Local Lemma
(`ConflictColoring.lean`) to prove the main theorems of Jurgen Aliaj and Michael Molloy
(`arXiv:2107.04253v1`) under standard Lean axioms, together with joint intended-domain
non-vacuity witnesses on regular girth-$\ge 5$ parallel-edge multigraphs.

## Main declarations

- **Reed's Conflict Local Lemma (``)**: `reed_local_lemma`.
- **Conflict coloring bound (``)**: `conflict_theorem_of_deltaThreshold`,
  `conflict_theorem`, `conflict_theorem_of_maxDegree_eq`.
- **Explicit corollary at $\varepsilon = 45$ (``)**: `clean_theorem`,
  `clean_theorem_of_maxDegree_eq`.
- **Adaptable choosability & chromatic bounds (``)**:
  `adaptable_theorem_of_maxDegree_le`, `adaptable_theorem`.
- **Joint intended-domain non-vacuity witnesses**: `conflict_theorem_nonvacuity_witness`,
  `clean_theorem_nonvacuity_witness`, `adaptable_theorem_nonvacuity_witness`.

## Source correspondence

- `arXiv:2107.04253v1`, Lemma 3.1 (``): `reed_local_lemma`.
- `arXiv:2107.04253v1`, Theorem 1.5 (``):
  `conflict_theorem_of_deltaThreshold`, `conflict_theorem`, `conflict_theorem_of_maxDegree_eq`.
- `arXiv:2107.04253v1`, Corollary 1.6 (``):
  `clean_theorem`, `clean_theorem_of_maxDegree_eq`.
- `arXiv:2107.04253v1`, Theorem 1.1 (``):
  `adaptable_theorem_of_maxDegree_le`, `adaptable_theorem`.

## Source notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

open Set Finset Graph
open scoped Graph

universe u v

/-! ### 1. Completion of a Partial Conflict Coloring via Reed's Local Lemma -/

section Completion

private lemma complete_partialConflictColoring_of_reed
    {α β : Type*} {G : Graph α β} [G.Loopless] [Finite V(G)] [Finite E(G)]
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (hnodup : NoDuplicateConstraints o τ)
    {Linit : V(G) → Finset ℕ} {S : PartialListColoring V(G)}
    (hSc : IsPartialConflictColoring o τ Linit S) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hL : ∀ v : V(G), S.color v = none → ℓ ≤ (S.lists v).card)
    (ht : ∀ v : V(G), S.color v = none → ∀ c ∈ S.lists v, tTotal S o τ v c ≤ ℓ / 8) :
    ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ Linit σ := by
  classical
  let E_uncol : Set β := {e : β | ∃ he : e ∈ E(G),
    S.color (o.tail ⟨e, he⟩) = none ∧ S.color (o.head ⟨e, he⟩) = none}
  let H : Graph α β := G.restrict E_uncol
  let hHG : H ≤ G := Graph.restrict_le
  have hH_loop : H.Loopless := ⟨fun e x hx ↦ G.not_isLoopAt e x (hx.mono hHG)⟩
  have hH_finV : Finite V(H) := inferInstanceAs (Finite V(G))
  have hH_finE : Finite E(H) := Set.Finite.to_subtype ((Set.toFinite E(G)).subset hHG.edgeSet_mono)
  let _ := Fintype.ofFinite E(H)
  let oH : H.Orientation := o.restrict hHG
  let τH : E(H) → ℕ × ℕ := fun e ↦ τ ⟨e.1, hHG.edgeSet_mono e.2⟩
  have hH_nodup : NoDuplicateConstraints oH τH := hnodup.restrict hHG
  have hH_uncol : ∀ e : E(H), S.color (oH.tail e) = none ∧ S.color (oH.head e) = none := by
    intro e
    obtain ⟨he, htail, hhead⟩ := (e.2 : e.1 ∈ E(G) ∩ E_uncol).2
    have ht_eq : oH.tail e = o.tail ⟨e.1, he⟩ :=
      Subtype.ext ((Orientation.coe_restrict_tail o hHG e).trans rfl)
    have hh_eq : oH.head e = o.head ⟨e.1, he⟩ :=
      Subtype.ext ((Orientation.coe_restrict_head o hHG e).trans rfl)
    exact ⟨ht_eq ▸ htail, hh_eq ▸ hhead⟩
  let LH : V(H) → Finset ℕ := fun w ↦ if S.color w = none then S.lists w else Finset.range ℓ
  have hLH_card : ∀ w : V(H), ℓ ≤ (LH w).card := fun w ↦ by
    dsimp only [LH]; split_ifs with hw
    · exact hL w hw
    · rw [Finset.card_range]
  have hLH_deg : ∀ w c, c ∈ LH w →
      ({e : E(H) |
        (oH.tail e = w ∧ (τH e).1 = c ∧ (τH e).2 ∈ LH (oH.head e)) ∨
        (oH.head e = w ∧ (τH e).2 = c ∧ (τH e).1 ∈ LH (oH.tail e))} : Set E(H)).ncard ≤
        ℓ / 8 := by
    intro w c hc
    by_cases hw : S.color w = none
    · have hcS : c ∈ S.lists w := by simpa [LH, hw] using hc
      let BadE : Finset E(H) := Finset.univ.filter fun e : E(H) ↦
        (oH.tail e = w ∧ (τH e).1 = c ∧ (τH e).2 ∈ LH (oH.head e)) ∨
        (oH.head e = w ∧ (τH e).2 = c ∧ (τH e).1 ∈ LH (oH.tail e))
      let BadEu (u : V(G)) : Finset E(H) := Finset.univ.filter fun e : E(H) ↦
        (oH.tail e = w ∧ oH.head e = u ∧ (τH e).1 = c ∧ (τH e).2 ∈ S.lists u) ∨
        (oH.tail e = u ∧ oH.head e = w ∧ (τH e).2 = c ∧ (τH e).1 ∈ S.lists u)
      have hsub : BadE ⊆ (uncolNeighbors G S w).biUnion BadEu := by
        intro e he
        simp only [BadE, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hu_uncol := hH_uncol e
        rcases he with ⟨ht, h1, h2⟩ | ⟨hh, h2, h1⟩
        · have hu_none : S.color (oH.head e) = none := hu_uncol.2
          have hadj : G.Adj w.1 (oH.head e).1 := by
            rw [← ht]
            exact ((oH.isLink e).mono hHG).adj
          refine Finset.mem_biUnion.mpr ⟨oH.head e, mem_uncolNeighbors.mpr ⟨hadj, hu_none⟩, ?_⟩
          simp only [BadEu, Finset.mem_filter, Finset.mem_univ, true_and]
          exact .inl ⟨ht, h1, by simpa [LH, hu_none] using h2⟩
        · have hu_none : S.color (oH.tail e) = none := hu_uncol.1
          have hadj : G.Adj w.1 (oH.tail e).1 := by
            rw [← hh]
            exact ((oH.isLink e).mono hHG).symm.adj
          refine Finset.mem_biUnion.mpr ⟨oH.tail e, mem_uncolNeighbors.mpr ⟨hadj, hu_none⟩, ?_⟩
          simp only [BadEu, Finset.mem_filter, Finset.mem_univ, true_and]
          exact .inr ⟨hh, h2, by simpa [LH, hu_none] using h1⟩
      have hBadEu_le : ∀ u ∈ uncolNeighbors G S w, (BadEu u).card ≤ tParam S o τ w u c := by
        intro u hu
        obtain ⟨hadj, hu_none⟩ := mem_uncolNeighbors.mp hu
        rw [← Set.ncard_coe_finset]
        have hcoe_eq : (↑(BadEu u) : Set E(H)) =
            {e : E(H) | (oH.tail e = w ∧ oH.head e = u ∧ (τH e).1 = c ∧ (τH e).2 ∈ S.lists u) ∨
              (oH.tail e = u ∧ oH.head e = w ∧ (τH e).2 = c ∧ (τH e).1 ∈ S.lists u)} := by
          ext e; simp [BadEu]
        rw [hcoe_eq, Orientation.ncard_conflictEdges_eq_ncard_pairs oH τH hH_nodup w u c
          (S.lists u), tParam_eq_ncard S o τ w u c hadj hu_none]
        refine Set.ncard_le_ncard (fun c' ⟨hc'L, e, he⟩ ↦ ⟨hc'L, ?_⟩)
          ((S.lists u).finite_toSet.subset fun _ h ↦ h.1)
        let eG : E(G) := ⟨e.1, hHG.edgeSet_mono e.2⟩
        have hte : oH.tail e = o.tail eG :=
          Subtype.ext ((Orientation.coe_restrict_tail o hHG e).trans rfl)
        have hhe : oH.head e = o.head eG :=
          Subtype.ext ((Orientation.coe_restrict_head o hHG e).trans rfl)
        refine ⟨eG, ?_⟩
        rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact .inl ⟨hte ▸ h1, hhe ▸ h2, h3⟩
        · exact .inr ⟨hte ▸ h1, hhe ▸ h2, h3⟩
      have hcard_eq : ({e : E(H) |
          (oH.tail e = w ∧ (τH e).1 = c ∧ (τH e).2 ∈ LH (oH.head e)) ∨
          (oH.head e = w ∧ (τH e).2 = c ∧ (τH e).1 ∈ LH (oH.tail e))} : Set E(H)).ncard =
          BadE.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [BadE]
      calc ({e : E(H) |
            (oH.tail e = w ∧ (τH e).1 = c ∧ (τH e).2 ∈ LH (oH.head e)) ∨
            (oH.head e = w ∧ (τH e).2 = c ∧ (τH e).1 ∈ LH (oH.tail e))} : Set E(H)).ncard
          = BadE.card := hcard_eq
        _ ≤ ((uncolNeighbors G S w).biUnion BadEu).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ uncolNeighbors G S w, (BadEu u).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ uncolNeighbors G S w, tParam S o τ w u c := Finset.sum_le_sum hBadEu_le
        _ = tTotal S o τ w c := (tTotal_eq_sum_uncolNeighbors S o τ w c).symm
        _ ≤ ℓ / 8 := ht w hw c hcS
    · have hemp : ({e : E(H) |
          (oH.tail e = w ∧ (τH e).1 = c ∧ (τH e).2 ∈ LH (oH.head e)) ∨
          (oH.head e = w ∧ (τH e).2 = c ∧ (τH e).1 ∈ LH (oH.tail e))} : Set E(H)) = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨ht', _⟩ | ⟨hh', _⟩)
        · exact hw (ht' ▸ (hH_uncol e).1)
        · exact hw (hh' ▸ (hH_uncol e).2)
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  obtain ⟨σH, hσH_L, hσH_p⟩ :=
    Orientation.exists_isConflictListColoring_of_pair_le_div_eight oH τH LH hℓ hLH_card hLH_deg
  let σ : V(G) → ℕ := fun w ↦ match S.color w with
    | some c => c
    | none => σH w
  refine ⟨σ, fun w ↦ ?_, fun e heq ↦ ?_⟩
  · cases hw : S.color w with
    | some c => simpa [σ, hw] using hSc.mem_of_color_eq_some hw
    | none =>
      have hmem : σH w ∈ S.lists w := by simpa [LH, hw] using hσH_L w
      simpa [σ, hw] using hSc.lists_subset_of_color_eq_none hw hmem
  · cases ht : S.color (o.tail e) with
    | some c₁ =>
      cases hh : S.color (o.head e) with
      | some c₂ => exact hSc.ne_of_color_some_some e ht hh (by simpa [σ, ht, hh] using heq)
      | none =>
        have hmem : σH (o.head e) ∈ S.lists (o.head e) := by
          simpa [LH, hh] using hσH_L (o.head e)
        exact hSc.ne_of_color_some_none e ht hh hmem (by simpa [σ, ht, hh] using heq)
    | none =>
      cases hh : S.color (o.head e) with
      | some c₂ =>
        have hmem : σH (o.tail e) ∈ S.lists (o.tail e) := by
          simpa [LH, ht] using hσH_L (o.tail e)
        exact hSc.ne_of_color_none_some e ht hh hmem (by simpa [σ, ht, hh] using heq)
      | none =>
        let eH : E(H) := ⟨e.1, e.2, ⟨e.2, ht, hh⟩⟩
        have hte : oH.tail eH = o.tail e :=
          Subtype.ext ((Orientation.coe_restrict_tail o hHG eH).trans rfl)
        have hhe : oH.head eH = o.head e :=
          Subtype.ext ((Orientation.coe_restrict_head o hHG eH).trans rfl)
        apply hσH_p eH
        dsimp only [τH]
        rw [hte, hhe]
        simpa [σ, ht, hh] using heq

/-- Reed's Conflict Local Lemma (``): if `0 < ℓ`, `ℓ ≤ #(L v)` for every `v`,
and for every `v` and `c ∈ L v` at most `ℓ / 8` incident edges forbid `c` at `v` alongside a
color in the neighbor's list, then `(G, o, τ)` admits a proper conflict `L`-list coloring. -/
theorem reed_local_lemma {α β : Type*} {G : Graph α β} [G.Loopless] [Finite V(G)]
    [Finite E(G)] (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (L : V(G) → Finset ℕ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hL : ∀ v, ℓ ≤ #(L v))
    (hdeg : ∀ v c, c ∈ L v →
      ({e : E(G) |
        (o.tail e = v ∧ (τ e).1 = c ∧ (τ e).2 ∈ L (o.head e)) ∨
        (o.head e = v ∧ (τ e).2 = c ∧ (τ e).1 ∈ L (o.tail e))} : Set E(G)).ncard ≤
        ℓ / 8) :
    ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ :=
  o.exists_isConflictListColoring_of_pair_le_div_eight τ L hℓ hL hdeg

end Completion

/-! ### 2. Main Conflict and Adaptable Choosability Theorems -/

section MainTheorems

private lemma log_lt_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x < 2 * Real.sqrt x := by
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.sq_sqrt hx.le, Real.log_pow, Real.sq_sqrt hx.le]; ring
  linarith [(Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)).trans_lt (sub_one_lt _)]

private lemma sqrt_div_log_atTop :
    Filter.Tendsto (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
    ⟨max 3 (Nat.ceil ((2 * max B 0 ^ 2) ^ 2)), fun d hd ↦ ?_⟩
  have hd3 : 3 ≤ d := (le_max_left 3 _).trans hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hsq : 2 * max B 0 ^ 2 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * max B 0 ^ 2)]
    exact Real.sqrt_le_sqrt
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hd))
  refine (le_max_left B 0).trans ((Real.le_sqrt (le_max_right B 0)
    (div_nonneg hd_pos.le hlog_pos.le)).mpr ?_)
  rw [le_div_iff₀ hlog_pos]
  nlinarith [log_lt_two_mul_sqrt hd_pos, Real.mul_self_sqrt hd_pos.le, sq_nonneg (max B 0)]

/-- Explicit-threshold conflict list coloring bound: for any `ε > 0`, `Δ > deltaThreshold ε`,
and finite loopless multigraph `G` with `G.maxDegree ≤ Δ`, no cycles of length `3` or `4`,
orientation `o`, edge labeling `τ` of conflict degree
`o.conflictDegree τ ≤ Δ ^ ((1 / 4) * ε ^ 2 / (ε + 5) ^ 2)`, and lists `L` of size at least
`(2√2 + ε) √(Δ / ln Δ)`, `(G, o, τ)` admits a proper conflict `L`-list coloring. -/
theorem conflict_theorem_of_deltaThreshold {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) {V : Type u} {E : Type v} (G : Graph V E)
    [G.Loopless] [Finite V(G)] [Finite E(G)] (hcyc : G.NoCycleOfLengthThreeOrFour)
    (hdeg : G.maxDegree ≤ Δ) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (hD : (o.conflictDegree τ : ℝ) ≤ (Δ : ℝ) ^ ((1 / 4 : ℝ) * ε ^ 2 / (ε + 5) ^ 2))
    (L : V(G) → Finset ℕ)
    (hL : ∀ v : V(G),
      (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) ≤ ((L v).card : ℝ)) :
    ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := by
  obtain ⟨E₀, _, hD', hdeg', hcyc', hnodup', hlift⟩ := Orientation.exists_restrict_dedup o τ
  let G' := G.restrict E₀
  let hle : G' ≤ G := Graph.restrict_le
  let o' := o.restrict hle
  let τ' : E(G') → ℕ × ℕ := fun e ↦ τ ⟨e.1, hle.edgeSet_mono e.2⟩
  have hG'_loop : G'.Loopless := ⟨fun e x hx ↦ G.not_isLoopAt e x (hx.mono hle)⟩
  have hG'_finV : Finite V(G') := inferInstanceAs (Finite V(G))
  have hG'_finE : Finite E(G') :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset hle.edgeSet_mono)
  have hD'_bd : (o'.conflictDegree τ' : ℝ) ≤ dBound ε Δ := by
    rw [dBound_def]
    exact (by exact_mod_cast hD' : (o'.conflictDegree τ' : ℝ) ≤ (o.conflictDegree τ : ℝ)).trans hD
  obtain ⟨iAst, _, hprev, hstop, hL1, _⟩ := exists_stopping_step_of_deltaThreshold hε hΔ
  obtain ⟨S, hSc, hSP⟩ := exists_partialConflictColoring_satisfiesPropertyP
    (hcyc' hcyc) hε hΔ (hdeg'.trans hdeg) hD'_bd L hL
    fun j hj ↦ ⟨(hprev j hj).1.le, (hprev j hj).2.1.le, (hprev j hj).2.2⟩
  let ℓ : ℕ := Nat.ceil (LSeq ε Δ iAst)
  have hℓ_pos : 0 < ℓ := Nat.ceil_pos.mpr (by linarith)
  have hL_uncol : ∀ w : V(G'), S.color w = none → ℓ ≤ (S.lists w).card :=
    fun w hw ↦ Nat.ceil_le.mpr (hSP.le_card_lists hw)
  have ht_uncol : ∀ w : V(G'), S.color w = none → ∀ c ∈ S.lists w, tTotal S o' τ' w c ≤ ℓ / 8 := by
    intro w hw c hc
    have htR : (tTotal S o' τ' w c : ℝ) < (ℓ : ℝ) / 8 := calc
      (tTotal S o' τ' w c : ℝ) ≤ TSeq ε Δ iAst := hSP.tTotal_le hw hc
      _ < (1 / 8 : ℝ) * LSeq ε Δ iAst := hstop
      _ ≤ (1 / 8 : ℝ) * (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
      _ = (ℓ : ℝ) / 8 := by ring
    have h8_real : ((8 * tTotal S o' τ' w c : ℕ) : ℝ) < (ℓ : ℝ) := by push_cast; linarith
    have h8_nat : 8 * tTotal S o' τ' w c < ℓ := by exact_mod_cast h8_real
    omega
  obtain ⟨σ, hσ⟩ := complete_partialConflictColoring_of_reed hnodup' hSc hℓ_pos hL_uncol ht_uncol
  exact ⟨σ, hlift L σ hσ⟩

/-- Asymptotic conflict list coloring bound: for every `ε > 0`, there exists `Δ₀ : ℕ` such that
every finite loopless multigraph `G` with no cycles of length `3` or `4` and `G.maxDegree ≤ Δ` for
some `Δ > Δ₀`, every orientation `o`, edge labeling `τ` with
`o.conflictDegree τ ≤ Δ ^ ((1 / 4) * ε ^ 2 / (ε + 5) ^ 2)`, and lists `L` of size at least
`(2√2 + ε) √(Δ / ln Δ)` admit a proper conflict `L`-list coloring. -/
theorem conflict_theorem :
    ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ < Δ →
      ∀ {V : Type u} {E : Type v} (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)],
        G.NoCycleOfLengthThreeOrFour → G.maxDegree ≤ Δ →
        ∀ (o : G.Orientation) (τ : E(G) → ℕ × ℕ),
          (o.conflictDegree τ : ℝ) ≤ (Δ : ℝ) ^ ((1 / 4 : ℝ) * ε ^ 2 / (ε + 5) ^ 2) →
          ∀ L : V(G) → Finset ℕ,
            (∀ v : V(G),
              (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) ≤
                ((L v).card : ℝ)) →
            ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ :=
  fun ε hε ↦ ⟨deltaThreshold ε, fun {_} hΔ {_ _} G _ _ _ hcyc hdeg o τ hD L hL ↦
    conflict_theorem_of_deltaThreshold hε hΔ G hcyc hdeg o τ hD L hL⟩

/-- Exact-maximum-degree conflict list coloring bound for `Δ = G.maxDegree > Δ₀`. -/
theorem conflict_theorem_of_maxDegree_eq :
    ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ,
      ∀ {V : Type u} {E : Type v} (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)],
        G.NoCycleOfLengthThreeOrFour → Δ₀ < G.maxDegree →
        ∀ (o : G.Orientation) (τ : E(G) → ℕ × ℕ),
          (o.conflictDegree τ : ℝ) ≤
            (G.maxDegree : ℝ) ^ ((1 / 4 : ℝ) * ε ^ 2 / (ε + 5) ^ 2) →
          ∀ L : V(G) → Finset ℕ,
            (∀ v : V(G),
              (2 * Real.sqrt 2 + ε) *
                Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) ≤
                ((L v).card : ℝ)) →
            ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ :=
  fun ε hε ↦ ⟨deltaThreshold ε, fun G _ _ _ hcyc hΔ o τ hD L hL ↦
    conflict_theorem_of_deltaThreshold hε hΔ G hcyc le_rfl o τ hD L hL⟩

/-- Explicit specialization at `ε = 45`: there exists `Δ₀ : ℕ` such that for any `Δ > Δ₀`, any
finite loopless multigraph `G` with no cycles of length `3` or `4` and `G.maxDegree ≤ Δ`, any
orientation `o`, any edge labeling `τ` with `o.conflictDegree τ ≤ Δ ^ (1/5)`, and any lists `L`
of size at least `50 √(Δ / ln Δ)`, `(G, o, τ)` admits a proper conflict `L`-list coloring. -/
theorem clean_theorem :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ < Δ →
      ∀ {V : Type u} {E : Type v} (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)],
        G.NoCycleOfLengthThreeOrFour → G.maxDegree ≤ Δ →
        ∀ (o : G.Orientation) (τ : E(G) → ℕ × ℕ),
          (o.conflictDegree τ : ℝ) ≤ (Δ : ℝ) ^ (1 / 5 : ℝ) →
          ∀ L : V(G) → Finset ℕ,
            (∀ v : V(G), 50 * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) ≤ ((L v).card : ℝ)) →
            ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := by
  refine ⟨deltaThreshold 45, fun {Δ} hΔ {V E} G _ _ _ hcyc hdeg o τ hD L hL ↦ ?_⟩
  have h2 := two_le_of_deltaThreshold_lt (by norm_num : (0 : ℝ) < 45) hΔ
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hexp : (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) * 45 ^ 2 / (45 + 5) ^ 2 := by norm_num
  have hD' : (o.conflictDegree τ : ℝ) ≤ (Δ : ℝ) ^ ((1 / 4 : ℝ) * 45 ^ 2 / (45 + 5) ^ 2) :=
    hD.trans (Real.rpow_le_rpow_of_exponent_le hΔ1 hexp)
  have hsqrt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hL' : ∀ v : V(G),
      (2 * Real.sqrt 2 + 45) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) ≤ ((L v).card : ℝ) :=
    fun v ↦ (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans (hL v)
  exact conflict_theorem_of_deltaThreshold (by norm_num : (0 : ℝ) < 45) hΔ G hcyc hdeg o τ hD'
    L hL'

/-- Exact-maximum-degree specialization at `ε = 45` with `Δ = G.maxDegree`. -/
theorem clean_theorem_of_maxDegree_eq :
    ∃ Δ₀ : ℕ,
      ∀ {V : Type u} {E : Type v} (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)],
        G.NoCycleOfLengthThreeOrFour → Δ₀ < G.maxDegree →
        ∀ (o : G.Orientation) (τ : E(G) → ℕ × ℕ),
          (o.conflictDegree τ : ℝ) ≤ (G.maxDegree : ℝ) ^ (1 / 5 : ℝ) →
          ∀ L : V(G) → Finset ℕ,
            (∀ v : V(G),
              50 * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) ≤
                ((L v).card : ℝ)) →
            ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := by
  obtain ⟨Δ₀, hΔ₀⟩ := clean_theorem
  exact ⟨Δ₀, fun G _ _ _ hcyc hΔ o τ hD L hL ↦ hΔ₀ hΔ G hcyc le_rfl o τ hD L hL⟩

/-- Bounded-max-degree adaptable coloring bound: for any `ε > 0`, there exists `Δ₀ : ℕ` such
that every finite loopless multigraph `G` with no cycles of length `3` or `4` and
`G.maxDegree ≤ Δ` (`Δ > Δ₀`) is `⌊(2√2 + ε) √(Δ / ln Δ)⌋`-adaptable list colorable and satisfies
`χ_a(G) ≤ ch_a(G) ≤ (2√2 + ε) √(Δ / ln Δ)`. -/
theorem adaptable_theorem_of_maxDegree_le :
    ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ < Δ →
      ∀ {V : Type u} {E : Type v} (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)],
        G.NoCycleOfLengthThreeOrFour → G.maxDegree ≤ Δ →
        G.IsAdaptableListColorable
          (Nat.floor ((2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)))) ∧
        G.adaptableChoosability < ⊤ ∧
        ((G.adaptableChoosability.toNat : ℝ) ≤
          (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ))) ∧
        G.adaptableChromaticNumber < ⊤ ∧
        ((G.adaptableChromaticNumber.toNat : ℝ) ≤
          (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ))) := by
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((sqrt_div_log_atTop.const_mul_atTop (half_pos hε)).eventually_ge_atTop (1 : ℝ))
  let Δ₀ : ℕ := max (deltaThreshold (ε / 2)) N
  refine ⟨Δ₀, fun {Δ} hΔ {V E} G _ _ _ hcyc hdeg ↦ ?_⟩
  have hΔ_th : deltaThreshold (ε / 2) < Δ := lt_of_le_of_lt (le_max_left _ _) hΔ
  have hΔ_N : N ≤ Δ := (le_max_right _ _).trans hΔ.le
  have h2 := two_le_of_deltaThreshold_lt (half_pos hε) hΔ_th
  let k : ℕ := Nat.floor ((2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)))
  have hsqrt_gap : 1 ≤ (ε / 2) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) := hN Δ hΔ_N
  have hk_ge : (2 * Real.sqrt 2 + ε / 2) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) ≤ (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one
      ((2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)))
    dsimp only [k]
    linarith
  have hk_colorable : G.IsAdaptableListColorable k := by
    intro τ L hL
    obtain ⟨E₀, o', τ', _, hdeg', hcyc', hD', hbridge⟩ := exists_restrict_conflict_of_adaptable τ
    let G' := G.restrict E₀
    have hG'_loop : G'.Loopless := ⟨fun e x hx ↦ G.not_isLoopAt e x (hx.mono Graph.restrict_le)⟩
    have hG'_finV : Finite V(G') := inferInstanceAs (Finite V(G))
    have hG'_finE : Finite E(G') :=
      Set.Finite.to_subtype ((Set.toFinite E(G)).subset Graph.restrict_le.edgeSet_mono)
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
    have hexp_nn : 0 ≤ (1 / 4 : ℝ) * (ε / 2) ^ 2 / (ε / 2 + 5) ^ 2 := by positivity
    have hD'_bd : (o'.conflictDegree τ' : ℝ) ≤
        (Δ : ℝ) ^ ((1 / 4 : ℝ) * (ε / 2) ^ 2 / (ε / 2 + 5) ^ 2) := calc
      (o'.conflictDegree τ' : ℝ) ≤ 1 := by exact_mod_cast hD'
      _ ≤ (Δ : ℝ) ^ ((1 / 4 : ℝ) * (ε / 2) ^ 2 / (ε / 2 + 5) ^ 2) :=
          Real.one_le_rpow hΔ1 hexp_nn
    have hL' : ∀ v : V(G'),
        (2 * Real.sqrt 2 + ε / 2) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) ≤
          ((L v).card : ℝ) := fun v ↦ hk_ge.trans (by exact_mod_cast (hL v).ge)
    obtain ⟨σ, hσ⟩ := conflict_theorem_of_deltaThreshold (half_pos hε) hΔ_th G'
      (hcyc' hcyc) (hdeg'.trans hdeg) o' τ' hD'_bd L hL'
    exact ⟨σ, hbridge L σ hσ⟩
  have hch_le : G.adaptableChoosability ≤ (k : ℕ∞) :=
    adaptableChoosability_le_of_isAdaptableListColorable hk_colorable
  have hch_ne_top : G.adaptableChoosability ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top k) hch_le
  have hch_toNat : G.adaptableChoosability.toNat ≤ k := by
    exact_mod_cast (ENat.natCast_toNat hch_ne_top).symm ▸ hch_le
  have hchi_le : G.adaptableChromaticNumber ≤ G.adaptableChoosability :=
    G.adaptableChromaticNumber_le_adaptableChoosability
  have hchi_ne_top : G.adaptableChromaticNumber ≠ ⊤ := ne_top_of_le_ne_top hch_ne_top hchi_le
  have hchi_toNat : G.adaptableChromaticNumber.toNat ≤ k := by
    exact_mod_cast (ENat.natCast_toNat hchi_ne_top).symm ▸ (hchi_le.trans hch_le)
  have hk_le : (k : ℝ) ≤ (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) := by
    refine Nat.floor_le (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  exact ⟨hk_colorable, lt_top_iff_ne_top.mpr hch_ne_top,
    (by exact_mod_cast hch_toNat : (G.adaptableChoosability.toNat : ℝ) ≤ k).trans hk_le,
    lt_top_iff_ne_top.mpr hchi_ne_top,
    (by exact_mod_cast hchi_toNat : (G.adaptableChromaticNumber.toNat : ℝ) ≤ k).trans hk_le⟩

/-- Asymptotic adaptable coloring bound: for every `ε > 0`, there exists `Δ₀ : ℕ` such that
every finite loopless multigraph `G` with no cycles of length `3` or `4` and maximum degree
`Δ = G.maxDegree > Δ₀` is `⌊(2√2 + ε) √(Δ / ln Δ)⌋`-adaptable list colorable and satisfies
`χ_a(G) ≤ ch_a(G) ≤ (2√2 + ε) √(Δ / ln Δ)`. -/
theorem adaptable_theorem :
    ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ,
      ∀ {V : Type u} {E : Type v} (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)],
        G.NoCycleOfLengthThreeOrFour → Δ₀ < G.maxDegree →
        G.IsAdaptableListColorable
          (Nat.floor ((2 * Real.sqrt 2 + ε) *
            Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)))) ∧
        G.adaptableChoosability < ⊤ ∧
        ((G.adaptableChoosability.toNat : ℝ) ≤
          (2 * Real.sqrt 2 + ε) * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ))) ∧
        G.adaptableChromaticNumber < ⊤ ∧
        ((G.adaptableChromaticNumber.toNat : ℝ) ≤
          (2 * Real.sqrt 2 + ε) * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ))) :=
  fun ε hε ↦ let ⟨Δ₀, hΔ₀⟩ := adaptable_theorem_of_maxDegree_le.{u, v} ε hε
    ⟨Δ₀, fun G _ _ _ hcyc hΔ ↦ hΔ₀ hΔ G hcyc le_rfl⟩

end MainTheorems

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private lemma exists_blowup_witness (d : ℕ) (hd : 2 ≤ d) :
    ∃ (V E : Type) (G : Graph V E) (_ : G.Loopless) (_ : Finite V(G)) (_ : Finite E(G)),
      Nonempty V(G) ∧ Nonempty E(G) ∧ G.NoCycleOfLengthThreeOrFour ∧
      G.maxDegree = d * 4 ∧
      ∃ (o : G.Orientation) (τ : E(G) → ℕ × ℕ), o.conflictDegree τ = 2 := by
  classical
  obtain ⟨V, hfinV_type, hneV_type, H, hdecH, hreg, hcyc₀⟩ :=
    SimpleGraph.exists_isRegularOfDegree_noCycleOfLengthThreeOrFour.{0} d
  let _ := hfinV_type; let _ := hneV_type; let _ := hdecH
  obtain ⟨v₀⟩ := hneV_type
  let G₀ := Graph.ofSimpleGraph H
  have hG₀_simple : G₀.Simple :=
    { not_isLoopAt := fun _ x hx ↦ H.loopless.irrefl x (by simpa [hx.1] using hx.2)
      eq_of_isLink := fun _ _ _ _ he hf ↦ he.1.trans hf.1.symm }
  let o₀ : G₀.Orientation := Orientation.ofEdgeEnds G₀
  let τ₀ : E(G₀) → ℕ × ℕ := fun _ ↦ (0, 0)
  have hmaxG₀ : G₀.maxDegree = d := by
    rw [maxDegree_ofSimpleGraph]
    refine le_antisymm (H.maxDegree_le_of_forall_degree_le d fun v ↦
      le_of_eq (by convert hreg.degree_eq v)) ?_
    have hv₀ : H.degree v₀ = d := by convert hreg.degree_eq v₀
    exact hv₀ ▸ H.degree_le_maxDegree v₀
  have hdeg_pos : 0 < H.degree v₀ := by
    have hv₀ : H.degree v₀ = d := by convert hreg.degree_eq v₀
    omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (H.card_neighborFinset_eq_degree v₀ ▸ hdeg_pos)
  obtain ⟨b₀, hb₀⟩ := (Graph.ofSimpleGraph_adj_iff v₀ w₀).mpr ((H.mem_neighborFinset v₀ w₀).mp hw₀)
  let e₀ : E(G₀) := ⟨b₀, hb₀.edge_mem⟩
  have hcdG₀ : o₀.conflictDegree τ₀ = 1 := by
    refine le_antisymm (o₀.conflictDegree_le_one_of_simple τ₀) ?_
    refine le_trans ?_ (o₀.pairConflictDegree_le_conflictDegree τ₀ 0 (o₀.tail e₀) (o₀.head e₀))
    rw [Orientation.pairConflictDegree_def]
    exact (Set.ncard_singleton e₀).symm ▸ Set.ncard_le_ncard
      (Set.singleton_subset_iff.mpr (.inl ⟨rfl, rfl, rfl⟩)) (Set.toFinite _)
  let G := blowupGraph G₀ 2
  let o := blowupOrientation o₀ 2
  let τ := blowupLabeling τ₀ 2
  have hmaxG : G.maxDegree = d * 4 := by
    rw [blowupGraph_maxDegree G₀ 2, hmaxG₀]; norm_num
  have hcdG : o.conflictDegree τ = 2 := by
    rw [blowupOrientation_conflictDegree o₀ τ₀ (by decide : 1 ≤ 2), hcdG₀, one_mul]
  exact ⟨V, E(G₀) × Fin 2 × Fin 2, G, blowupGraph_loopless G₀ 2,
    blowupGraph_finite_vertexSet G₀ 2, blowupGraph_finite_edgeSet G₀ 2,
    ⟨⟨v₀, Set.mem_univ _⟩⟩, ⟨⟨(e₀, 0, 0), Set.mem_univ _⟩⟩,
    blowupGraph_noCycleOfLengthThreeOrFour (by decide : 1 ≤ 2) hcyc₀, hmaxG, o, τ, hcdG⟩

/-- Joint intended-domain non-vacuity witness for `conflict_theorem`: for every `ε > 0`, there
exists a finite nonempty loopless multigraph `G` with nonempty edge set, no cycles of length `3` or
`4`, `deltaThreshold ε < G.maxDegree`, an orientation `o`, and an edge labeling `τ` with
`2 ≤ o.conflictDegree τ ≤ G.maxDegree ^ ((1 / 4) * ε ^ 2 / (ε + 5) ^ 2)` (so `G` genuinely has
parallel edges) together with admissible color lists `L` and a proper conflict coloring `σ`. -/
theorem conflict_theorem_nonvacuity_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ (V E : Type) (G : Graph V E) (_ : G.Loopless) (_ : Finite V(G)) (_ : Finite E(G)),
      Nonempty V(G) ∧ Nonempty E(G) ∧ G.NoCycleOfLengthThreeOrFour ∧
      deltaThreshold ε < G.maxDegree ∧
      ∃ (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (L : V(G) → Finset ℕ),
        2 ≤ o.conflictDegree τ ∧
        (o.conflictDegree τ : ℝ) ≤ (G.maxDegree : ℝ) ^ ((1 / 4 : ℝ) * ε ^ 2 / (ε + 5) ^ 2) ∧
        (∀ v : V(G), (2 * Real.sqrt 2 + ε) *
          Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) ≤ ((L v).card : ℝ)) ∧
        ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := by
  let p : ℝ := (1 / 4 : ℝ) * ε ^ 2 / (ε + 5) ^ 2
  have hp : 0 < p := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hp).eventually_ge_atTop (2 : ℝ))
  let N : ℕ := Nat.ceil (max X 0)
  let d : ℕ := max (max 2 (deltaThreshold ε + 1)) N
  have hd2 : 2 ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  have hd_th : deltaThreshold ε < d :=
    Nat.lt_of_succ_le ((le_max_right _ _).trans (le_max_left _ _))
  have hd_N : N ≤ d := le_max_right _ _
  obtain ⟨V, E, G, hloop, hfinV, hfinE, hneV, hneE, hcyc, hmaxG, o, τ, hcdG⟩ :=
    exists_blowup_witness d hd2
  have hΔ_th : deltaThreshold ε < G.maxDegree := by rw [hmaxG]; omega
  have hD_le : (o.conflictDegree τ : ℝ) ≤ (G.maxDegree : ℝ) ^ p := by
    rw [hcdG]
    refine hX (G.maxDegree : ℝ) ?_
    have h4 : N ≤ G.maxDegree := by rw [hmaxG]; omega
    exact (le_max_left X 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast h4))
  let ℓ : ℕ := Nat.ceil ((2 * Real.sqrt 2 + ε) *
    Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)))
  let L : V(G) → Finset ℕ := fun _ ↦ Finset.range ℓ
  have hL : ∀ v : V(G), (2 * Real.sqrt 2 + ε) *
      Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) ≤ ((L v).card : ℝ) := by
    intro v; rw [Finset.card_range]; exact Nat.le_ceil _
  obtain ⟨σ, hσ⟩ := conflict_theorem_of_deltaThreshold hε hΔ_th G hcyc le_rfl o τ hD_le L hL
  exact ⟨V, E, G, hloop, hfinV, hfinE, hneV, hneE, hcyc, hΔ_th, o, τ, L, hcdG.symm.le, hD_le,
    hL, σ, hσ⟩

/-- Joint intended-domain non-vacuity witness for `clean_theorem`: constructs a concrete finite
nonempty loopless multigraph `G` with `2 ≤ o.conflictDegree τ ≤ G.maxDegree ^ (1 / 5)` and
admitting a proper conflict `L`-list coloring via `clean_theorem`. -/
theorem clean_theorem_nonvacuity_witness :
    ∃ (Δ₀ : ℕ) (V E : Type) (G : Graph V E) (_ : G.Loopless) (_ : Finite V(G)) (_ : Finite E(G)),
      Nonempty V(G) ∧ Nonempty E(G) ∧ G.NoCycleOfLengthThreeOrFour ∧
      Δ₀ < G.maxDegree ∧
      ∃ (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (L : V(G) → Finset ℕ),
        2 ≤ o.conflictDegree τ ∧
        (o.conflictDegree τ : ℝ) ≤ (G.maxDegree : ℝ) ^ (1 / 5 : ℝ) ∧
        (∀ v : V(G), 50 * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) ≤
          ((L v).card : ℝ)) ∧
        ∃ σ : V(G) → ℕ, o.IsConflictListColoring τ L σ := by
  obtain ⟨Δ₀, hΔ₀⟩ := clean_theorem.{0, 0}
  let d : ℕ := max 8 (Δ₀ + 1)
  have hd2 : 2 ≤ d := (by decide : 2 ≤ 8).trans (le_max_left _ _)
  obtain ⟨V, E, G, hloop, hfinV, hfinE, hneV, hneE, hcyc, hmaxG, o, τ, hcdG⟩ :=
    exists_blowup_witness d hd2
  have hΔ : Δ₀ < G.maxDegree := by
    have : Δ₀ + 1 ≤ d := le_max_right _ _
    rw [hmaxG]; omega
  have h32 : 32 ≤ G.maxDegree := by
    have : 8 ≤ d := le_max_left _ _
    rw [hmaxG]; omega
  have hD_le : (o.conflictDegree τ : ℝ) ≤ (G.maxDegree : ℝ) ^ (1 / 5 : ℝ) := by
    rw [hcdG]
    have hpow : (2 : ℝ) ^ 5 ≤ (G.maxDegree : ℝ) := by
      norm_num; exact_mod_cast h32
    have hrpow := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at hrpow
    simpa using hrpow
  let ℓ : ℕ := Nat.ceil (50 * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)))
  let L : V(G) → Finset ℕ := fun _ ↦ Finset.range ℓ
  have hL : ∀ v : V(G), 50 * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) ≤
      ((L v).card : ℝ) := by
    intro v; rw [Finset.card_range]; exact Nat.le_ceil _
  obtain ⟨σ, hσ⟩ := hΔ₀ hΔ G hcyc le_rfl o τ hD_le L hL
  exact ⟨Δ₀, V, E, G, hloop, hfinV, hfinE, hneV, hneE, hcyc, hΔ, o, τ, L, hcdG.symm.le, hD_le,
    hL, σ, hσ⟩

/-- Joint intended-domain non-vacuity witness for `adaptable_theorem`: for every `ε > 0`, there
exist `Δ₀ : ℕ` and a concrete finite nonempty loopless multigraph `G` with `Nonempty E(G)`, no
cycles of length `3` or `4`, and `Δ₀ < G.maxDegree` satisfying the adaptable choosability and
chromatic-number bounds of `adaptable_theorem`. -/
theorem adaptable_theorem_nonvacuity_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ (Δ₀ : ℕ) (V E : Type) (G : Graph V E) (_ : G.Loopless) (_ : Finite V(G)) (_ : Finite E(G)),
      Nonempty V(G) ∧ Nonempty E(G) ∧ G.NoCycleOfLengthThreeOrFour ∧
      Δ₀ < G.maxDegree ∧
      G.adaptableChoosability < ⊤ ∧
      ((G.adaptableChoosability.toNat : ℝ) ≤
        (2 * Real.sqrt 2 + ε) * Real.sqrt ((G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ))) := by
  obtain ⟨Δ₀, hΔ₀⟩ := adaptable_theorem.{0, 0} ε hε
  let d : ℕ := max 2 (Δ₀ + 1)
  have hd2 : 2 ≤ d := le_max_left _ _
  obtain ⟨V, E, G, hloop, hfinV, hfinE, hneV, hneE, hcyc, hmaxG, _, _, _⟩ :=
    exists_blowup_witness d hd2
  have hΔ : Δ₀ < G.maxDegree := by
    have : Δ₀ + 1 ≤ d := le_max_right _ _
    rw [hmaxG]; omega
  obtain ⟨_, htop, hch, _, _⟩ := hΔ₀ G hcyc hΔ
  exact ⟨Δ₀, V, E, G, hloop, hfinV, hfinE, hneV, hneE, hcyc, hΔ, htop, hch⟩

end NonVacuity

end Papers.arxiv_2107_04253
