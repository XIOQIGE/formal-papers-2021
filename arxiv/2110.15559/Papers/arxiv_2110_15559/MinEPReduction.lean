module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15559.MinEPPerfect

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Min-EP HRLQ Vertex-Cover Reduction Lemmas 2 & 3 (Section 3)

Proves **Lemma 2** (`lemma_yes_ep`, `main.tex:218-225`) and **Lemma 3** (`lemma_no_ep`,
`main.tex:227-234`) for the 0-1 Min-EP HRLQ reduction constructed in `MinEPReductionDefs.lean`
and analyzed in `MinEPPerfect.lean`.

## Main results

- `Papers.arxiv_2110_15559.lemma_yes_ep`: **Lemma 2** (`lem:yes-ep`).
- `Papers.arxiv_2110_15559.lemma_no_ep`: **Lemma 3** (`lem:no-ep`).
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching

private lemma idxOf_three_0 {α : Type*} [BEq α] [LawfulBEq α] {x y z : α} :
    [x, y, z].idxOf x = 0 := by simp

private lemma idxOf_three_1 {α : Type*} [BEq α] [LawfulBEq α] {x y z : α} (hxy : x ≠ y) :
    [x, y, z].idxOf y = 1 := by simp [hxy]

private lemma idxOf_three_2 {α : Type*} [BEq α] [LawfulBEq α] {x y z : α}
    (hxz : x ≠ z) (hyz : y ≠ z) :
    [x, y, z].idxOf z = 2 := by simp [hxz, hyz]

private lemma idxOf_two_0 {α : Type*} [BEq α] [LawfulBEq α] {x y : α} :
    [x, y].idxOf x = 0 := by simp

private lemma idxOf_two_1 {α : Type*} [BEq α] [LawfulBEq α] {x y : α} (hxy : x ≠ y) :
    [x, y].idxOf y = 1 := by simp [hxy]

private lemma epInstance_resRank_some' {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (r h : Fin (n + 2 * edges.length * epGadgetLen n)) :
    (epInstance hedges hK).resRank r (some h) =
      ((epRawInstance n edges K).resPrefs[r.1]'
        ((epRawInstance_isValid hedges hK).len_resPrefs ▸ r.2)).idxOf h.1 :=
  resRank_some_eq_raw (epRawInstance_isValid hedges hK) r h

private lemma epInstance_hospRank' {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (h r : Fin (n + 2 * edges.length * epGadgetLen n)) :
    (epInstance hedges hK).hospRank h r =
      ((epRawInstance n edges K).hospPrefs[h.1]'
        ((epRawInstance_isValid hedges hK).len_hospPrefs ▸ h.2)).idxOf r.1 :=
  hospRank_eq_raw (epRawInstance_isValid hedges hK) h r

/-! ### 5. Helper Lemmas on Vertex-Hospital Preference Ranks -/

private lemma hospRank_C_lt_S {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    {v c e b a : ℕ} (hv : v < n) (hc : c < K)
    (he : e < edges.length) (hb : b < 2) (ha : a < epGadgetLen n) :
    let I := epInstance hedges hK
    let l := epGadgetLen n
    I.hospRank ⟨v, by omega⟩ ⟨c, by omega⟩ <
      I.hospRank ⟨v, by omega⟩ ⟨epResS n l e b a, epResS_lt he hb ha⟩ := by
  dsimp only
  let l := epGadgetLen n
  rw [epInstance_hospRank' hedges hK, epInstance_hospRank' hedges hK]
  change ((epRawInstance n edges K).hospPrefs[v]'_).idxOf c <
    ((epRawInstance n edges K).hospPrefs[v]'_).idxOf (epResS n l e b a)
  simp only [epRawInstance_hospPrefs, getElem_epHospPrefs_V hv, epHospPrefV_eq_append]
  rw [List.append_assoc]
  have hc_mem : c ∈ List.range K := List.mem_range.2 hc
  have hS_not : epResS n l e b a ∉ List.range K := by
    rw [List.mem_range]; simp only [epResS_eq_add]; omega
  have h1 : (List.range K ++ (epIncidentS n edges l v ++ (List.range (n - K)).map (K +
    ·))).idxOf c <
      (List.range K).length := by
    rw [List.idxOf_append_of_mem hc_mem]
    exact List.idxOf_lt_length_of_mem hc_mem
  have h2 : (List.range K).length ≤
      (List.range K ++ (epIncidentS n edges l v ++ (List.range (n - K)).map (K + ·))).idxOf
        (epResS n l e b a) := by
    rw [List.idxOf_append_of_notMem hS_not]
    omega
  exact lt_of_lt_of_le h1 h2

private lemma hospRank_S_lt_F {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    {v f e b a : ℕ} (hv : v < n) (hf_lo : K ≤ f) (hf_hi : f < n)
    (he : e < edges.length) (hb : b < 2) (ha : a < epGadgetLen n)
    (hinc : epResS n (epGadgetLen n) e b a ∈ epIncidentS n edges (epGadgetLen n) v) :
    let I := epInstance hedges hK
    let l := epGadgetLen n
    I.hospRank ⟨v, by omega⟩ ⟨epResS n l e b a, epResS_lt he hb ha⟩ <
      I.hospRank ⟨v, by omega⟩ ⟨f, by omega⟩ := by
  dsimp only
  let l := epGadgetLen n
  rw [epInstance_hospRank' hedges hK, epInstance_hospRank' hedges hK]
  change ((epRawInstance n edges K).hospPrefs[v]'_).idxOf (epResS n l e b a) <
    ((epRawInstance n edges K).hospPrefs[v]'_).idxOf f
  simp only [epRawInstance_hospPrefs, getElem_epHospPrefs_V hv, epHospPrefV_eq_append]
  have hS_mem : epResS n l e b a ∈ List.range K ++ epIncidentS n edges l v :=
    List.mem_append_right _ hinc
  have hf_not : f ∉ List.range K ++ epIncidentS n edges l v := by
    rw [List.mem_append, not_or]
    refine ⟨by rw [List.mem_range]; omega, ?_⟩
    rw [mem_epIncidentS_iff]
    rintro ⟨_, _, _, _, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ <;> simp only [epResS_eq_add] at hEq <;> omega
  have h1 : ((List.range K ++ epIncidentS n edges l v) ++ (List.range (n - K)).map (K + ·)).idxOf
      (epResS n l e b a) < (List.range K ++ epIncidentS n edges l v).length := by
    rw [List.idxOf_append_of_mem hS_mem]
    exact List.idxOf_lt_length_of_mem hS_mem
  have h2 : (List.range K ++ epIncidentS n edges l v).length ≤
      ((List.range K ++ epIncidentS n edges l v) ++ (List.range (n - K)).map (K + ·)).idxOf f := by
    rw [List.idxOf_append_of_notMem hf_not]
    omega
  exact lt_of_lt_of_le h1 h2

private lemma card_fin_filter_lt {k N : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ x.1 < k).card = k := by
  have hEq : (Finset.univ.filter fun x : Fin N ↦ x.1 < k) =
      (Finset.range k).attach.map ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [Finset.mem_range] at hi; omega⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun hx ↦ ⟨x.1, hx, Fin.ext rfl⟩, fun ⟨_, hi, hEq⟩ ↦ hEq ▸ hi⟩
  rw [hEq, Finset.card_map, Finset.card_attach, Finset.card_range]

/-! ### 6. Lemma 2 (`lem:yes-ep`) and Lemma 3 (`lem:no-ep`) -/

/-- **Lemma 2 (`lem:yes-ep`, `main.tex:218-225`)**: If the graph `(n, edges)` has a vertex cover of
size at most `K` (`K ≤ n`), then `epInstance hedges hK` admits a feasible matching with at most
`n^2 + m` envy-pairs (and also at most `n^2 + m` blocking pairs, since every hospital is
fully-subscribed). -/
theorem lemma_yes_ep {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (hvc : ∃ Vc : Finset (Fin n), IsEdgeListCover edges Vc ∧ Vc.card ≤ K) :
    let I := epInstance hedges hK
    ∃ M, I.IsFeasibleMatching M ∧
      I.envyPairCount M ≤ n * n + edges.length ∧
      I.blockingPairCount M ≤ n * n + edges.length := by
  classical
  dsimp only
  let I := epInstance hedges hK
  let l := epGadgetLen n
  let m := edges.length
  let N := n + 2 * m * l
  have hl_pos : 0 < l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; omega
  have hv := epRawInstance_isValid hedges hK
  -- Pad the vertex cover to size exactly `K`.
  rcases hvc with ⟨Vc₀, hVc₀_cov, hVc₀_card⟩
  obtain ⟨Vc, hsub_Vc, -, hVc_card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ Vc₀) hVc₀_card (by simpa using hK)
  have hVc_cov : IsEdgeListCover edges Vc := by
    intro e he
    rcases hVc₀_cov e he with ⟨hu, hv', hmem⟩
    exact ⟨hu, hv', hmem.imp (@hsub_Vc _) (@hsub_Vc _)⟩
  -- Construct a bijection `σ : Fin n ≃ Fin n` mapping `0 .. K - 1` onto `Vc` and `K .. n - 1`
  -- onto `Vcᶜ`.
  have hcard_C : Fintype.card {x : Fin n // x.1 < K} = K := by
    rw [Fintype.card_subtype]
    exact card_fin_filter_lt hK
  have hcard_Vc : Fintype.card {v : Fin n // v ∈ Vc} = K := by
    rw [Fintype.card_coe, hVc_card]
  have hcard_F : Fintype.card {x : Fin n // ¬ x.1 < K} = n - K := by
    have := Fintype.card_subtype_compl (fun x : Fin n ↦ x.1 < K)
    rw [Fintype.card_fin, hcard_C] at this
    exact this
  have hcard_Vf : Fintype.card {v : Fin n // v ∉ Vc} = n - K := by
    have := Fintype.card_subtype_compl (fun v : Fin n ↦ v ∈ Vc)
    rw [Fintype.card_fin, hcard_Vc] at this
    exact this
  let eC : {x : Fin n // x.1 < K} ≃ {v : Fin n // v ∈ Vc} :=
    Fintype.equivOfCardEq (hcard_C.trans hcard_Vc.symm)
  let eF : {x : Fin n // ¬ x.1 < K} ≃ {v : Fin n // v ∉ Vc} :=
    Fintype.equivOfCardEq (hcard_F.trans hcard_Vf.symm)
  let σ : Fin n ≃ Fin n :=
    (Equiv.sumCompl (fun x : Fin n ↦ x.1 < K)).symm.trans
      ((Equiv.sumCongr eC eF).trans (Equiv.sumCompl (fun v : Fin n ↦ v ∈ Vc)))
  have hσ_mem : ∀ x : Fin n, σ x ∈ Vc ↔ x.1 < K := by
    intro x
    by_cases hx : x.1 < K
    · simp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hx, iff_true]
      rw [Equiv.sumCompl_symm_apply_of_pos (p := fun y : Fin n ↦ y.1 < K) hx]
      exact (eC ⟨x, hx⟩).2
    · simp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hx, iff_false]
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun y : Fin n ↦ y.1 < K) hx]
      exact (eF ⟨x, hx⟩).2
  -- Choice per edge `e`: `true` (use `M_1`) if `u ∈ Vc`, else `false` (use `M_0`).
  let useM1 : ℕ → Bool := fun e ↦
    if he : e < m then
      let u := (edges[e]'he).1
      have hu : u < n := by
        have := hedges.2 (edges[e]'he) (List.getElem_mem he); omega
      decide (⟨u, hu⟩ ∈ Vc)
    else false
  -- Construct the bijection `matchFun : Fin N → Fin N` for `M`.
  let matchVal : Fin N → Fin N := fun r ↦
    if hr : r.1 < n then
      ⟨(σ ⟨r.1, hr⟩).1, by omega⟩
    else
      let q := (r.1 - n) / l
      let a := (r.1 - n) % l
      let e := q / 2
      let b := q % 2
      have he : e < m := by
        have hq : q < 2 * m := (Nat.div_lt_iff_lt_mul hl_pos).2 (by omega)
        omega
      have hb : b < 2 := Nat.mod_lt _ (by omega)
      have ha : a < l := Nat.mod_lt _ hl_pos
      if useM1 e then
        ⟨epGadgetM1 n l e b a, epGadgetM1_lt he ha (by
          have hm_pos : 0 < edges.length := Nat.lt_of_le_of_lt (Nat.zero_le _) he
          have h2 := two_le_of_validUndirectedEdges_pos hedges hm_pos
          dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith)⟩
      else
        ⟨epGadgetM0 n l e b a, epGadgetM0_lt he ha⟩
  let M : ManyToOneMatching N N := ⟨fun r ↦ some (matchVal r)⟩
  have hM_CF : ∀ r (hr : r < n),
      M.hospital ⟨r, by omega⟩ = some ⟨(σ ⟨r, hr⟩).1, by omega⟩ := by
    intro r hr
    simp [M, matchVal, hr]
  have hM_S : ∀ e (he : e < m) b (hb : b < 2) a (ha : a < l),
      (M.hospital ⟨epResS n l e b a, epResS_lt he hb ha⟩).map Fin.val =
        some (if useM1 e then epGadgetM1 n l e b a else epGadgetM0 n l e b a) := by
    intro e he b hb a ha
    have hnot : ¬ epResS n l e b a < n := by simp only [epResS_eq_add]; omega
    have hsub : epResS n l e b a - n = (2 * e + b) * l + a := by simp only [epResS_eq_add]; omega
    have hq : (epResS n l e b a - n) / l = 2 * e + b := by
      rw [hsub, Nat.mul_comm (2 * e + b) l, Nat.mul_add_div hl_pos, Nat.div_eq_of_lt ha,
        Nat.add_zero]
    have ha' : (epResS n l e b a - n) % l = a := by
      rw [hsub, Nat.mul_comm (2 * e + b) l, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    have he' : (2 * e + b) / 2 = e := by omega
    have hb' : (2 * e + b) % 2 = b := by omega
    simp only [M, matchVal, hnot, ↓reduceDIte, hq, ha', he', hb', Option.map_some]
    split_ifs <;> rfl
  -- Prove `matchVal` is injective (hence bijective on `Fin N`).
  have hmatchVal_inj : Function.Injective matchVal := by
    intro r₁ r₂ hEq
    by_cases h1 : r₁.1 < n <;> by_cases h2 : r₂.1 < n
    · have hval : (σ ⟨r₁.1, h1⟩).1 = (σ ⟨r₂.1, h2⟩).1 := by
        simpa [matchVal, h1, h2] using congrArg Fin.val hEq
      have := σ.injective (Fin.ext hval)
      exact Fin.ext (congrArg (Fin.val (n := n)) this)
    · exfalso
      have hval := congrArg Fin.val hEq
      obtain ⟨e, b, a, he, hb, ha, hr2⟩ := decode_ge_n hl_pos (by omega) r₂.2
      have h2' := hM_S e he b hb a ha
      have h2'' : (matchVal r₂).1 =
        if useM1 e then epGadgetM1 n l e b a else epGadgetM0 n l e b a := by
        have hr2' : r₂ = ⟨epResS n l e b a, epResS_lt he hb ha⟩ := Fin.ext hr2
        rw [hr2']
        simpa [M] using h2'
      have h1v : (matchVal r₁).1 = (σ ⟨r₁.1, h1⟩).1 := by simp [matchVal, h1]
      rw [h1v] at hval
      have : n ≤ (matchVal r₂).1 := by
        rw [h2'']; split_ifs
        · exact epGadgetM1_ge_n n l e b a
        · exact epGadgetM0_ge_n n l e b a
      omega
    · exfalso
      have hval := congrArg Fin.val hEq
      obtain ⟨e, b, a, he, hb, ha, hr1⟩ := decode_ge_n hl_pos (by omega) r₁.2
      have h1' := hM_S e he b hb a ha
      have h1'' : (matchVal r₁).1 =
        if useM1 e then epGadgetM1 n l e b a else epGadgetM0 n l e b a := by
        have hr1' : r₁ = ⟨epResS n l e b a, epResS_lt he hb ha⟩ := Fin.ext hr1
        rw [hr1']
        simpa [M] using h1'
      have h2v : (matchVal r₂).1 = (σ ⟨r₂.1, h2⟩).1 := by simp [matchVal, h2]
      rw [h2v] at hval
      have : n ≤ (matchVal r₁).1 := by
        rw [h1'']; split_ifs
        · exact epGadgetM1_ge_n n l e b a
        · exact epGadgetM0_ge_n n l e b a
      omega
    · obtain ⟨e₁, b₁, a₁, he₁, hb₁, ha₁, hr1⟩ := decode_ge_n hl_pos (by omega) r₁.2
      obtain ⟨e₂, b₂, a₂, he₂, hb₂, ha₂, hr2⟩ := decode_ge_n hl_pos (by omega) r₂.2
      have h2n : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
      have hl5 : 5 ≤ l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith
      have hr1' : r₁ = ⟨epResS n l e₁ b₁ a₁, epResS_lt he₁ hb₁ ha₁⟩ := Fin.ext hr1
      have hr2' : r₂ = ⟨epResS n l e₂ b₂ a₂, epResS_lt he₂ hb₂ ha₂⟩ := Fin.ext hr2
      have hv1 : (matchVal r₁).1 =
        if useM1 e₁ then epGadgetM1 n l e₁ b₁ a₁ else epGadgetM0 n l e₁ b₁ a₁ := by
        rw [hr1']; simpa [M] using hM_S e₁ he₁ b₁ hb₁ a₁ ha₁
      have hv2 : (matchVal r₂).1 =
        if useM1 e₂ then epGadgetM1 n l e₂ b₂ a₂ else epGadgetM0 n l e₂ b₂ a₂ := by
        rw [hr2']; simpa [M] using hM_S e₂ he₂ b₂ hb₂ a₂ ha₂
      have hval : (matchVal r₁).1 = (matchVal r₂).1 := congrArg Fin.val hEq
      rw [hv1, hv2] at hval
      -- First show `e₁ = e₂`, then case-split on `useM1 e₁`!
      have get_e : ∀ e b a, b < 2 → a < l →
          ∃ b' < 2, ∃ a' < l,
            (if useM1 e then epGadgetM1 n l e b a else epGadgetM0 n l e b a) =
              epHospT n l e b' a' := by
        intro e b a _ ha
        split_ifs
        · exact epGadgetM1_eq_hospT ha (by omega)
        · exact epGadgetM0_eq_hospT ha
      obtain ⟨b₁', hb₁', a₁', ha₁', heq1⟩ := get_e e₁ b₁ a₁ hb₁ ha₁
      obtain ⟨b₂', hb₂', a₂', ha₂', heq2⟩ := get_e e₂ b₂ a₂ hb₂ ha₂
      have he_eq : e₁ = e₂ := (epResS_inj hb₁' hb₂' ha₁' ha₂' (heq1.symm.trans (hval.trans heq2))).1
      subst he_eq
      have hba : b₁ = b₂ ∧ a₁ = a₂ := by
        split_ifs at hval with hu
        · exact epGadgetM1_inj hl5 hb₁ hb₂ ha₁ ha₂ hval
        · exact epGadgetM0_inj hb₁ hb₂ ha₁ ha₂ hval
      exact Fin.ext (by rw [hr1, hr2, hba.1, hba.2])
  have hmatchVal_bij : Function.Bijective matchVal :=
    (Fintype.bijective_iff_injective_and_card matchVal).2 ⟨hmatchVal_inj, rfl⟩
  have hcard_one : ∀ h : Fin N, (M.residents h).card = 1 := by
    intro h
    obtain ⟨r, rfl⟩ := hmatchVal_bij.2 h
    have heq : M.residents (matchVal r) = {r} := by
      ext r'
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton, M, Option.some.injEq]
      exact ⟨fun h' ↦ hmatchVal_inj h', fun h' ↦ h' ▸ rfl⟩
    rw [heq, Finset.card_singleton]
  -- Prove individual rationality of `M`.
  have hir : I.IsIndividuallyRational M := by
    intro r h hMr
    have hacc : h.1 ∈ (epRawInstance n edges K).resPrefs[r.1]'(hv.len_resPrefs ▸ r.2) := by
      by_cases hrn : r.1 < n
      · simp only [epRawInstance_resPrefs, getElem_epResPrefs_lt hrn, List.mem_range]
        have hMr' := hM_CF r.1 hrn
        have hh_eq := Option.some.inj (hMr.symm.trans hMr')
        have := congrArg Fin.val hh_eq
        simp only at this
        omega
      · obtain ⟨e, b, a, he, hb, ha, hr_eq⟩ := decode_ge_n hl_pos (by omega) r.2
        have h2n : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
        have hl5 : 5 ≤ l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith
        have hh_val : h.1 = if useM1 e then epGadgetM1 n l e b a else epGadgetM0 n l e b a := by
          have hr' : r = ⟨epResS n l e b a, epResS_lt he hb ha⟩ := Fin.ext hr_eq
          have h1 := hM_S e he b hb a ha
          rw [← hr', hMr, Option.map_some] at h1
          exact Option.some.inj h1
        simp_rw [hr_eq, hh_val]
        simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he hb ha]
        by_cases hu : useM1 e = true
        · simp only [hu, ↓reduceIte]
          exact epGadgetM1_mem_pref n (epGadgetLen n) e (edges[e]'he).1 (edges[e]'he).2 b a hb
        · simp only [hu]
          exact epGadgetM0_mem_pref n (epGadgetLen n) e (edges[e]'he).1 (edges[e]'he).2 b a hb
            (by omega)
    have hmem_res : h ∈ I.resPref r := by
      rw [← (epRawInstance n edges K).map_val_resPref hv r] at hacc
      rcases List.mem_map.1 hacc with ⟨h', hh', hval⟩
      exact (Fin.ext hval) ▸ hh'
    exact ⟨hmem_res, (I.mem_resPref_iff r h).1 hmem_res⟩
  have hfeas : I.IsFeasibleMatching M := by
    rw [I.isFeasibleMatching_iff]
    refine ⟨hir, fun h ↦ ?_⟩
    have hlo : I.lower h = 1 := epInstance_lower hedges hK h
    have hhi : I.quota h = 1 := epInstance_quota hedges hK h
    rw [hcard_one h, hlo, hhi]
    exact ⟨le_rfl, le_rfl⟩
  have hfull : ∀ h, I.IsFullySubscribed M h := by
    intro h
    have hhi : I.quota h = 1 := epInstance_quota hedges hK h
    exact (hcard_one h).trans hhi.symm
  -- Now bound `I.envyPairCount M ≤ n * n + m` by partitioning envy-pairs into:
  -- (A) pairs `(r, h)` with `r < n` and `h < n` (at most `n * n` pairs!),
  -- (B) pairs `(r, h)` with `r ∈ S^e` and `h ∈ T^e` (at most 1 per edge `e` by `lemma_perfect`!),
  -- (C) pairs `(r, h)` with `r ∈ S^e` and `h ∈ V` (ZERO such envy-pairs!).
  have hstruct := epInstance_feasible_structure hedges hK hfeas
  -- For each edge `e`, show there is NO envy-pair between `S^e` and `V`!
  have hno_SV : ∀ e (he : e < m) b (hb : b < 2) a (ha : a < l) v (hv_lt : v < n),
      ¬ I.IsEnvyPair M ⟨epResS n l e b a, epResS_lt he hb ha⟩ ⟨v, by omega⟩ := by
    intro e he b hb a ha v hv_lt henv
    have h2n : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
    have hl5 : 5 ≤ l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith
    have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
    let r : Fin N := ⟨epResS n l e b a, epResS_lt he hb ha⟩
    let hv_fin : Fin N := ⟨v, by omega⟩
    -- Determine which endpoint `v` equals (`u` if `b=0`, `w` if `b=1`).
    have hacc_raw : v ∈ (epRawInstance n edges K).resPrefs[epResS n l e b a]'
        (hv.len_resPrefs ▸ epResS_lt he hb ha) := by
      rw [← (epRawInstance n edges K).map_val_resPref hv r]
      exact List.mem_map_of_mem henv.acceptable
    simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he hb ha] at hacc_raw
    -- Resident matched to `v` is `σ⁻¹ ⟨v, hv_lt⟩ < n`.
    let r_v : Fin N := ⟨(σ.symm ⟨v, hv_lt⟩).1, by omega⟩
    have hMv : M.hospital r_v = some hv_fin := by
      have := hM_CF (σ.symm ⟨v, hv_lt⟩).1 (σ.symm ⟨v, hv_lt⟩).2
      simpa [r_v, hv_fin] using this
    -- Extract the matched resident `r'` of `hv_fin` from `henv.2`; must equal `r_v`.
    rcases henv.2 with ⟨r', hr', hlt_hosp⟩
    have hr'_eq : r' = r_v := by
      by_contra hne
      have hsub : ({r', r_v} : Finset (Fin N)) ⊆ M.residents hv_fin := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hr'
        · exact ManyToOneMatching.mem_residents.2 hMv
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hcard_one hv_fin] at this
      omega
    rw [hr'_eq] at hlt_hosp
    -- Case split on `useM1 e`:
    by_cases hu : useM1 e = true
    · -- `M_1` on gadget `e`, so `u = (edges[e]).1 ∈ Vc`.
      have hu_Vc : ⟨(edges[e]'he).1, by omega⟩ ∈ Vc := by
        simpa [useM1, he] using hu
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · -- `b = 0`: `v = u ∈ Vc`, so `r_v ∈ C` (`r_v.1 < K`), hence `v` prefers `r_v` over `S`!
        have hv_eq : v = (edges[e]'he).1 := by
          simp only [↓reduceIte] at hacc_raw
          by_cases ha0 : a = 0
          · rw [ha0, epResPrefS0_zero] at hacc_raw
            simp only [List.mem_cons, List.not_mem_nil, or_false, epHospT_eq_add] at hacc_raw; omega
          · rw [epResPrefS0_ne_zero ha0] at hacc_raw
            simp only [List.mem_cons, List.not_mem_nil, or_false, epHospT_eq_add] at hacc_raw; omega
        have hrv_lt_K : r_v.1 < K := by
          have : σ (σ.symm ⟨v, hv_lt⟩) ∈ Vc := by
            simpa [hv_eq] using hu_Vc
          exact (hσ_mem _).1 this
        have hgt := hospRank_C_lt_S hedges hK hv_lt hrv_lt_K he (by omega) ha
        exact lt_asymm hlt_hosp hgt
      · -- `b = 1`: under `M_1`, `s_{1, a}` gets its 1st choice (rank 0), so cannot prefer `v`!
        have hMr_rk : I.resRank r (M.hospital r) = 0 := by
          have h1 := hM_S e he 1 (by omega) a ha
          simp only [hu, ↓reduceIte] at h1
          obtain ⟨h_r, hMr_eq⟩ := Option.isSome_iff_exists.1 (hstruct.2.1 r)
          rw [hMr_eq, Option.map_some, Option.some.injEq] at h1
          rw [hMr_eq, epInstance_resRank_some' hedges hK]
          change ((epRawInstance n edges K).resPrefs[epResS n l e 1 a]'_).idxOf h_r.1 = 0
          rw [h1]
          simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he (show 1 < 2 by omega) ha]
          simp only [one_ne_zero, ↓reduceIte]
          by_cases ha0 : a = 0
          · subst ha0; rw [epResPrefS1_zero, epGadgetM1_one_zero]; exact idxOf_three_0
          · rw [epResPrefS1_ne_zero ha0, epGadgetM1_one_ne_zero ha0]; exact idxOf_three_0
        have := henv.1
        rw [hMr_rk] at this
        omega
    · -- `M_0` on gadget `e`, so `u ∉ Vc`, hence by `hVc_cov`, `w = (edges[e]).2 ∈ Vc`!
      have hu_not_Vc : ⟨(edges[e]'he).1, by omega⟩ ∉ Vc := by
        simpa [useM1, he] using hu
      have hw_Vc : ⟨(edges[e]'he).2, by omega⟩ ∈ Vc := by
        rcases hVc_cov (edges[e]'he) (List.getElem_mem he) with ⟨_, _, h1 | h2⟩
        · exact absurd h1 hu_not_Vc
        · exact h2
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · -- `b = 0`: under `M_0`, `s_{0, a}` gets its 1st choice (rank 0), so cannot prefer `v`!
        have hMr_rk : I.resRank r (M.hospital r) = 0 := by
          have h1 := hM_S e he 0 (by omega) a ha
          simp only [hu, Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨h_r, hMr_eq⟩ := Option.isSome_iff_exists.1 (hstruct.2.1 r)
          rw [hMr_eq, Option.map_some, Option.some.injEq] at h1
          rw [hMr_eq, epInstance_resRank_some' hedges hK]
          change ((epRawInstance n edges K).resPrefs[epResS n l e 0 a]'_).idxOf h_r.1 = 0
          rw [h1]
          simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he (show 0 < 2 by omega) ha]
          simp only [↓reduceIte, epGadgetM0_zero]
          by_cases ha0 : a = 0
          · subst ha0; rw [epResPrefS0_zero]; exact idxOf_three_0
          · rw [epResPrefS0_ne_zero ha0]; exact idxOf_three_0
        have := henv.1
        rw [hMr_rk] at this
        omega
      · -- `b = 1`: `v = w ∈ Vc`, so `r_v ∈ C` (`r_v.1 < K`), hence `v` prefers `r_v` over `S`!
        have hv_eq : v = (edges[e]'he).2 := by
          simp only [one_ne_zero, ↓reduceIte] at hacc_raw
          by_cases ha0 : a = 0
          · rw [ha0, epResPrefS1_zero] at hacc_raw
            simp only [List.mem_cons, List.not_mem_nil, or_false, epHospT_eq_add] at hacc_raw; omega
          · rw [epResPrefS1_ne_zero ha0] at hacc_raw
            simp only [List.mem_cons, List.not_mem_nil, or_false, epHospT_eq_add] at hacc_raw; omega
        have hrv_lt_K : r_v.1 < K := by
          have : σ (σ.symm ⟨v, hv_lt⟩) ∈ Vc := by
            simpa [hv_eq] using hw_Vc
          exact (hσ_mem _).1 this
        have hgt := hospRank_C_lt_S hedges hK hv_lt hrv_lt_K he (by omega) ha
        exact lt_asymm hlt_hosp hgt
  -- Collect all envy-pairs inside `CF × V` plus at most one pair per edge `e`!
  let setCFV : Finset (Fin N × Fin N) :=
    (Finset.univ.filter fun r : Fin N ↦ r.1 < n) ×ˢ (Finset.univ.filter fun h : Fin N ↦ h.1 < n)
  let setST : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin m)).image fun e ↦
      if useM1 e.1 then
        (⟨epResS n l e.1 0 0, epResS_lt e.2 (by omega) hl_pos⟩,
         ⟨epHospT n l e.1 0 0, epResS_lt e.2 (by omega) hl_pos⟩)
      else
        (⟨epResS n l e.1 1 0, epResS_lt e.2 (by omega) hl_pos⟩,
         ⟨epHospT n l e.1 0 1, epResS_lt e.2 (by omega) (by
           have hm_pos : 0 < edges.length := Nat.lt_of_le_of_lt (Nat.zero_le _) e.2
           have h2 := two_le_of_validUndirectedEdges_pos hedges hm_pos
           dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith)⟩)
  have hsub_envy : I.envyPairs M ⊆ setCFV ∪ setST := by
    intro ⟨r, h⟩ hp
    rw [HRLQInstance.mem_envyPairs] at hp
    rw [Finset.mem_union]
    by_cases hrn : r.1 < n
    · -- `r ∈ C ∪ F`: acceptable hospitals are all `< n`.
      have hhn : h.1 < n := by
        have hacc_raw : h.1 ∈ (epRawInstance n edges K).resPrefs[r.1]'(hv.len_resPrefs ▸ r.2) := by
          rw [← (epRawInstance n edges K).map_val_resPref hv r]
          exact List.mem_map_of_mem hp.acceptable
        simp only [epRawInstance_resPrefs, getElem_epResPrefs_lt hrn, List.mem_range] at hacc_raw
        exact hacc_raw
      exact Or.inl (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hrn⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hhn⟩⟩)
    · -- `r ∈ S^e`: cannot have `h < n` by `hno_SV`; must have `h ∈ T^e` and match `lemma_perfect`!
      obtain ⟨e, b, a, he, hb, ha, hr_eq⟩ := decode_ge_n hl_pos (by omega) r.2
      by_cases hhn : h.1 < n
      · exfalso
        have hr_fin : r = ⟨epResS n l e b a, epResS_lt he hb ha⟩ := Fin.ext hr_eq
        have hh_fin : h = ⟨h.1, by omega⟩ := Fin.ext rfl
        rw [hr_fin] at hp
        exact hno_SV e he b hb a ha h.1 hhn hp
      · obtain ⟨e', b', a', he', hb', ha', hh_eq⟩ := decode_ge_n hl_pos (by omega) h.2
        have h2n : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
        have hl5 : 5 ≤ l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith
        have hacc_raw : h.1 ∈ (epRawInstance n edges K).resPrefs[r.1]'(hv.len_resPrefs ▸ r.2) := by
          rw [← (epRawInstance n edges K).map_val_resPref hv r]
          exact List.mem_map_of_mem hp.acceptable
        simp_rw [hr_eq, hh_eq] at hacc_raw
        simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he hb ha] at hacc_raw
        have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
        have he_eq : e' = e := by
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
          · simp only [↓reduceIte] at hacc_raw
            by_cases ha0 : a = 0
            · rw [ha0, epResPrefS0_zero] at hacc_raw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_raw
              rcases hacc_raw with h1 | h2 | h3
              · exact (epResS_inj hb' (by omega) ha' hl_pos h1).1
              · simp only [epResS_eq_add] at h2; omega
              · exact (epResS_inj hb' (by omega) ha' hl_pos h3).1
            · rw [epResPrefS0_ne_zero ha0] at hacc_raw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_raw
              rcases hacc_raw with h1 | h2 | h3
              · exact (epResS_inj hb' (by omega) ha' ha h1).1
              · simp only [epResS_eq_add] at h2; omega
              · exact (epResS_inj hb' (by omega) ha' (Nat.mod_lt _ hl_pos) h3).1
          · simp only [one_ne_zero, ↓reduceIte] at hacc_raw
            by_cases ha0 : a = 0
            · rw [ha0, epResPrefS1_zero] at hacc_raw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_raw
              rcases hacc_raw with h1 | h2 | h3
              · exact (epResS_inj hb' (by omega) ha' (by omega) h1).1
              · simp only [epResS_eq_add] at h2; omega
              · exact (epResS_inj hb' (by omega) ha' (by omega) h3).1
            · rw [epResPrefS1_ne_zero ha0] at hacc_raw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_raw
              rcases hacc_raw with h1 | h2 | h3
              · exact (epResS_inj hb' (by omega) ha' ha h1).1
              · simp only [epResS_eq_add] at h2; omega
              · exact (epResS_inj hb' (by omega) ha' (Nat.mod_lt _ hl_pos) h3).1
        subst he_eq
        have hr_fin : r = ⟨epResS n l e' b a, epResS_lt he' hb ha⟩ := Fin.ext hr_eq
        have hh_fin : h = ⟨epHospT n l e' b' a', epResS_lt he' hb' ha'⟩ := Fin.ext hh_eq
        rw [hr_fin, hh_fin] at hp
        have hlem := lemma_perfect hedges hK e' he' (hstruct.2.2.2 e' he')
        have hS00 := hM_S e' he' 0 (by omega) 0 hl_pos
        refine Or.inr (Finset.mem_image.2 ⟨⟨e', he'⟩, Finset.mem_univ _, ?_⟩)
        rcases hlem with ⟨hM0_eq, hM0_env⟩ | ⟨hM1_eq, hM1_env⟩
        · have hnot_u : useM1 e' = false := by
            by_contra hu
            have hu' : useM1 e' = true := Bool.eq_true_of_not_eq_false hu
            have h1 := hM0_eq 0 (by omega) 0 hl_pos
            rw [h1, Option.map_some, hu'] at hS00
            simp only [↓reduceIte, epGadgetM0_zero, epGadgetM1_zero_zero, Option.some.injEq] at hS00
            have := epResS_inj (by omega) (by omega) hl_pos hl_pos hS00
            omega
          obtain ⟨rfl, rfl, rfl, rfl⟩ := (hM0_env b hb a ha b' hb' a' ha').1 hp
          simp only [hnot_u, Bool.false_eq_true, ↓reduceIte, hr_fin, hh_fin]
        · have hu : useM1 e' = true := by
            by_contra hnu
            have hnu' : useM1 e' = false := Bool.eq_false_of_not_eq_true hnu
            have h1 := hM1_eq 0 (by omega) 0 hl_pos
            rw [h1, Option.map_some, hnu'] at hS00
            simp only [Bool.false_eq_true, ↓reduceIte, epGadgetM0_zero, epGadgetM1_zero_zero,
              Option.some.injEq] at hS00
            have := epResS_inj (by omega) (by omega) hl_pos hl_pos hS00
            omega
          obtain ⟨rfl, rfl, rfl, rfl⟩ := (hM1_env b hb a ha b' hb' a' ha').1 hp
          simp only [hu, ↓reduceIte, hr_fin, hh_fin]
  -- Compute cardinalities of `setCFV` and `setST`.
  have hcard_lt : (Finset.univ.filter fun x : Fin N ↦ x.1 < n).card = n :=
    card_fin_filter_lt (by omega)
  have hcard_CFV : setCFV.card = n * n := by
    rw [Finset.card_product, hcard_lt]
  have hcard_ST : setST.card ≤ m := by
    calc setST.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  have hbound : I.envyPairCount M ≤ n * n + m := by
    calc I.envyPairCount M = (I.envyPairs M).card := rfl
      _ ≤ (setCFV ∪ setST).card := Finset.card_le_card hsub_envy
      _ ≤ setCFV.card + setST.card := Finset.card_union_le _ _
      _ ≤ n * n + m := by omega
  refine ⟨M, hfeas, hbound, ?_⟩
  rw [I.blockingPairCount_eq_envyPairCount_of_fullySubscribed hfull]
  exact hbound

/-- **Lemma 3 (`lem:no-ep`, `main.tex:227-234`)**: If the graph `(n, edges)` has no vertex cover of
size at most `K` (`K ≤ n`), then every feasible matching of `epInstance hedges hK` has at least
`n^2 + m + 1` envy-pairs. -/
theorem lemma_no_ep {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (hno : ¬ ∃ Vc : Finset (Fin n), IsEdgeListCover edges Vc ∧ Vc.card ≤ K) :
    let I := epInstance hedges hK
    ∀ M, I.IsFeasibleMatching M → n * n + edges.length + 1 ≤ I.envyPairCount M := by
  classical
  dsimp only
  let I := epInstance hedges hK
  let l := epGadgetLen n
  let m := edges.length
  let N := n + 2 * m * l
  have hl_pos : 0 < l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; omega
  have hv := epRawInstance_isValid hedges hK
  intro M hM
  by_contra hlt
  push Not at hlt
  have hstruct := epInstance_feasible_structure hedges hK hM
  -- Define `Vc` as the set of vertices in `V` matched to residents in `C` (`< K`).
  let Vc : Finset (Fin n) := Finset.univ.filter fun v ↦
    ∃ c : Fin N, c.1 < K ∧ M.hospital c = some ⟨v.1, by omega⟩
  -- Show `Vc.card ≤ K` (in fact `= K`): every `v ∈ Vc` is matched to a unique `c < K`.
  have hVc_card : Vc.card ≤ K := by
    let Cset : Finset (Fin N) := Finset.univ.filter fun c ↦ c.1 < K
    have hsub : Vc ⊆ Cset.biUnion fun c ↦
        Finset.univ.filter fun v : Fin n ↦ M.hospital c = some ⟨v.1, by omega⟩ := by
      intro v hv_mem
      rcases (Finset.mem_filter.1 hv_mem).2 with ⟨c, hcK, hMc⟩
      exact Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcK⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hMc⟩⟩
    have hcard_C : Cset.card = K := card_fin_filter_lt (by omega)
    calc Vc.card
        ≤ (Cset.biUnion fun c ↦
            Finset.univ.filter fun v : Fin n ↦ M.hospital c = some ⟨v.1, by omega⟩).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ c ∈ Cset,
            (Finset.univ.filter fun v : Fin n ↦ M.hospital c = some ⟨v.1, by omega⟩).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ Cset, 1 := by
          refine Finset.sum_le_sum fun c _ ↦ Finset.card_le_one.2 fun v₁ hv₁ v₂ hv₂ ↦ ?_
          have h1 := (Finset.mem_filter.1 hv₁).2
          have h2 := (Finset.mem_filter.1 hv₂).2
          exact Fin.ext (congrArg (Fin.val (n := N)) (Option.some.inj (h1.symm.trans h2)))
      _ = K := by simp [hcard_C]
  -- Collect the `m` distinct envy-pairs in `S × T`, one per gadget `e` via `lemma_perfect`.
  have hex_ST : ∀ e : Fin m, ∃ p : Fin N × Fin N,
      p ∈ I.envyPairs M ∧ n ≤ p.2.1 ∧
      ∃ b < 2, ∃ a < l, p.1.1 = epResS n l e.1 b a := by
    intro e
    have hm_pos : 0 < edges.length := Nat.lt_of_le_of_lt (Nat.zero_le _) e.2
    have h2n : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges hm_pos
    have hl5 : 5 ≤ l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith
    rcases lemma_perfect hedges hK e.1 e.2 (hstruct.2.2.2 e.1 e.2) with
      ⟨_, hM0_env⟩ | ⟨_, hM1_env⟩
    · refine ⟨(⟨epResS n l e.1 1 0, epResS_lt e.2 (by omega) hl_pos⟩,
        ⟨epHospT n l e.1 0 1, epResS_lt e.2 (by omega) (by omega)⟩), ?_,
        by dsimp only; simp only [epHospT_eq_add]; omega, 1, by omega, 0, hl_pos, rfl⟩
      rw [HRLQInstance.mem_envyPairs]
      exact (hM0_env 1 (by omega) 0 hl_pos 0 (by omega) 1 (by omega)).2 ⟨rfl, rfl, rfl, rfl⟩
    · refine ⟨(⟨epResS n l e.1 0 0, epResS_lt e.2 (by omega) hl_pos⟩,
        ⟨epHospT n l e.1 0 0, epResS_lt e.2 (by omega) hl_pos⟩), ?_,
        by dsimp only; simp only [epHospT_eq_add]; omega, 0, by omega, 0, hl_pos, rfl⟩
      rw [HRLQInstance.mem_envyPairs]
      exact (hM1_env 0 (by omega) 0 hl_pos 0 (by omega) 0 hl_pos).2 ⟨rfl, rfl, rfl, rfl⟩
  let fST : Fin m → Fin N × Fin N := fun e ↦ (hex_ST e).choose
  let setST : Finset (Fin N × Fin N) := Finset.univ.image fST
  have hfST_inj : Function.Injective fST := by
    intro e₁ e₂ hEq
    obtain ⟨_, _, b₁, hb₁, a₁, ha₁, hp₁⟩ := (hex_ST e₁).choose_spec
    obtain ⟨_, _, b₂, hb₂, a₂, ha₂, hp₂⟩ := (hex_ST e₂).choose_spec
    have h1 : (fST e₁).1.1 = (fST e₂).1.1 := congrArg (fun p ↦ p.1.1) hEq
    rw [hp₁, hp₂] at h1
    exact Fin.ext (epResS_inj hb₁ hb₂ ha₁ ha₂ h1).1
  have hcard_ST : setST.card = m := by
    rw [Finset.card_image_of_injective _ hfST_inj, Finset.card_fin]
  have hsub_ST : setST ⊆ I.envyPairs M := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨e, _, rfl⟩
    exact (hex_ST e).choose_spec.1
  -- Show `Vc` covers every edge in `edges`, contradicting `hno`.
  have hVc_cov : IsEdgeListCover edges Vc := by
    intro edge hedge_mem
    obtain ⟨e, he, hedge_eq⟩ := List.mem_iff_getElem.1 hedge_mem
    have h2n : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
    have hl5 : 5 ≤ l := by dsimp only [l]; simp only [epGadgetLen_eq_sq_add_one]; nlinarith
    have hlt_edge := hedges.2 edge hedge_mem
    refine ⟨by omega, hlt_edge.2, ?_⟩
    -- Helper: if `s^e_{b, a}` gets its 3rd choice for all `a < l`, then its vertex endpoint `v`
    -- must be in `Vc`; otherwise all `l` pairs `(s^e_{b, a}, v)` are envy-pairs disjoint from
    -- `setST`!
    have hcover_end : ∀ (b : ℕ) (hb : b < 2) (v : ℕ) (hv_lt : v < n)
        (hv_end : v = if b = 0 then (edges[e]'he).1 else (edges[e]'he).2)
        (hrk2 : ∀ a (ha : a < l),
          I.resRank ⟨epResS n l e b a, epResS_lt he hb ha⟩
            (M.hospital ⟨epResS n l e b a, epResS_lt he hb ha⟩) = 2),
        (⟨v, hv_lt⟩ : Fin n) ∈ Vc := by
      intro b hb v hv_lt hv_end hrk2
      -- Find the unique resident `r_v` matched to hospital `v`.
      have hcard_v : (M.residents ⟨v, by omega⟩).card = 1 := hstruct.1 ⟨v, by omega⟩
      obtain ⟨r_v, hr_v⟩ := Finset.card_eq_one.1 hcard_v
      have hMr_v : M.hospital r_v = some ⟨v, by omega⟩ :=
        ManyToOneMatching.mem_residents.1 (hr_v ▸ Finset.mem_singleton_self r_v)
      have hrv_lt_n : r_v.1 < n := (hstruct.2.2.1 r_v ⟨v, by omega⟩ hMr_v).2 hv_lt
      by_cases hrv_K : r_v.1 < K
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, r_v, hrv_K, hMr_v⟩
      · exfalso
        -- `r_v ∈ F`: all `l = n^2 + 1` pairs `(s^e_{b, a}, v)` are envy-pairs!
        let setSV : Finset (Fin N × Fin N) :=
          (Finset.univ : Finset (Fin l)).image fun a ↦
            (⟨epResS n l e b a.1, epResS_lt he hb a.2⟩, ⟨v, by omega⟩)
        have hsub_SV : setSV ⊆ I.envyPairs M := by
          intro p hp
          rcases Finset.mem_image.1 hp with ⟨a, _, rfl⟩
          rw [HRLQInstance.mem_envyPairs]
          have hinc : epResS n l e b a.1 ∈ epIncidentS n edges l v := by
            rw [mem_epIncidentS_iff]
            rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
            · exact ⟨e, he, a.1, a.2, Or.inl ⟨hv_end.symm, rfl⟩⟩
            · exact ⟨e, he, a.1, a.2, Or.inr ⟨hv_end.symm, rfl⟩⟩
          refine ⟨?_, r_v, ManyToOneMatching.mem_residents.2 hMr_v,
            hospRank_S_lt_F hedges hK hv_lt (by omega) hrv_lt_n he hb a.2 hinc⟩
          rw [hrk2 a.1 a.2, epInstance_resRank_some' hedges hK]
          change ((epRawInstance n edges K).resPrefs[epResS n l e b a.1]'_).idxOf v < 2
          simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he hb a.2]
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
          · simp only [↓reduceIte] at hv_end
            simp only [↓reduceIte, hv_end]
            by_cases ha0 : a.1 = 0
            · rw [ha0, epResPrefS0_zero,
              idxOf_three_1 (by simp only [epHospT_eq_add]; omega)]; omega
            · rw [epResPrefS0_ne_zero ha0,
              idxOf_three_1 (by simp only [epHospT_eq_add]; omega)]; omega
          · simp only [one_ne_zero, ↓reduceIte] at hv_end
            simp only [one_ne_zero, ↓reduceIte, hv_end]
            by_cases ha0 : a.1 = 0
            · rw [ha0, epResPrefS1_zero,
              idxOf_three_1 (by simp only [epHospT_eq_add]; omega)]; omega
            · rw [epResPrefS1_ne_zero ha0,
              idxOf_three_1 (by simp only [epHospT_eq_add]; omega)]; omega
        have hdisj : Disjoint setSV setST := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.1 hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.1 hp2 with ⟨e', _, heq⟩
          have hge : n ≤ (fST e').2.1 := (hex_ST e').choose_spec.2.1
          rw [heq] at hge
          simp only at hge
          omega
        have hcard_SV : setSV.card = l := by
          rw [Finset.card_image_of_injective, Finset.card_fin]
          intro a₁ a₂ hEq
          have h1 := congrArg (fun p : Fin N × Fin N ↦ p.1.1) hEq
          simp only at h1
          exact Fin.ext (epResS_inj hb hb a₁.2 a₂.2 h1).2.2
        have htot : l + m ≤ I.envyPairCount M := by
          calc l + m = setSV.card + setST.card := by rw [hcard_SV, hcard_ST]
            _ = (setSV ∪ setST).card := (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ (I.envyPairs M).card := Finset.card_le_card (Finset.union_subset hsub_SV hsub_ST)
            _ = I.envyPairCount M := rfl
        dsimp only [I, l, m] at htot
        simp only [epGadgetLen_eq_sq_add_one] at htot
        omega
    -- Apply `lemma_perfect` to gadget `e`: either `M_0` (covers `edge.2`) or `M_1` (covers
    -- `edge.1`).
    have hedge' := hedges.2 (edges[e]'he) (List.getElem_mem he)
    rcases lemma_perfect hedges hK e he (hstruct.2.2.2 e he) with
      ⟨hM0_eq, _⟩ | ⟨hM1_eq, _⟩
    · refine Or.inr (hcover_end 1 (by omega) edge.2 hlt_edge.2 (by simp [hedge_eq]) ?_)
      intro a ha
      rw [hM0_eq 1 (by omega) a ha, epInstance_resRank_some' hedges hK]
      change ((epRawInstance n edges K).resPrefs[epResS n l e 1 a]'_).idxOf (epGadgetM0 n l e 1 a) =
        2
      simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he (show 1 < 2 by omega) ha]
      simp only [one_ne_zero, ↓reduceIte, epGadgetM0_one]
      by_cases ha0 : a = 0
      · subst ha0
        rw [epResPrefS1_zero, Nat.mod_eq_of_lt (show 1 < epGadgetLen n by omega)]
        exact idxOf_three_2 (by simp only [epHospT_eq_add]; nlinarith)
          (by simp only [epHospT_eq_add]; omega)
      · rw [epResPrefS1_ne_zero ha0]
        have hne : a ≠ (a + 1) % epGadgetLen n := by
          by_cases hal : a + 1 < epGadgetLen n
          · rw [Nat.mod_eq_of_lt hal]; omega
          · rw [show a + 1 = epGadgetLen n by omega, Nat.mod_self]; omega
        exact idxOf_three_2 (by simp only [epHospT_eq_add]; omega)
          (by simp only [epHospT_eq_add]; omega)
    · refine Or.inl (hcover_end 0 (by omega) edge.1 (by omega) (by simp [hedge_eq]) ?_)
      intro a ha
      rw [hM1_eq 0 (by omega) a ha, epInstance_resRank_some' hedges hK]
      change ((epRawInstance n edges K).resPrefs[epResS n l e 0 a]'_).idxOf (epGadgetM1 n l e 0 a) =
        2
      simp only [epRawInstance_resPrefs, l, getElem_epResPrefs_S he (show 0 < 2 by omega) ha]
      simp only [↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0
        rw [epResPrefS0_zero, epGadgetM1_zero_zero]
        exact idxOf_three_2 (by simp only [epHospT_eq_add]; nlinarith)
          (by simp only [epHospT_eq_add]; omega)
      · rw [epResPrefS0_ne_zero ha0, epGadgetM1_zero_ne_zero ha0]
        have hne : a ≠ (a + 1) % epGadgetLen n := by
          by_cases hal : a + 1 < epGadgetLen n
          · rw [Nat.mod_eq_of_lt hal]; omega
          · rw [show a + 1 = epGadgetLen n by omega, Nat.mod_self]; omega
        exact idxOf_three_2 (by simp only [epHospT_eq_add]; omega)
          (by simp only [epHospT_eq_add]; omega)
  exact hno ⟨Vc, hVc_cov, hVc_card⟩

end Papers.arxiv_2110_15559
