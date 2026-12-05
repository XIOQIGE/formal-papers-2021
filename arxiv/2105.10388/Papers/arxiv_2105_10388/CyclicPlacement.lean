module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.CyclicFactorPlacement

/-!
# Dale-Set Characterization of Realizing Cyclic Factor Placements

Characterization of cyclic factor placements `P : CyclicPlacement S n` whose induced cyclic
permutation `P.toCyclicPerm` realizes the target cyclic pinnacle set `insert (n + 1) S` under
standard Lean axioms (re-exporting `CyclicFactorPlacement`):

- Circularized 1-based words `Papers.arxiv_2105_10388.circWord` and block-isolation helper
  `Papers.arxiv_2105_10388.block_infix_prepend_blocks`.
- Upper inclusion `Papers.arxiv_2105_10388.CyclicPlacement.cyclicPinnacleSet_toCyclicPerm_subset`
  showing no gap element is a cyclic pinnacle of `P.toCyclicPerm`.
- Exact nonemptiness criterion
  `Papers.arxiv_2105_10388.CyclicPlacement.cyclicPinnacleSet_toCyclicPerm_eq_iff`:
  `cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) S` iff `(P.daleSet e).Nonempty` for every
  `e ∈ daleRankSet P.order`.

## Main declarations

- `Papers.arxiv_2105_10388.circWord`,
  `Papers.arxiv_2105_10388.mem_cyclicPinnacleSet_iff_of_circWord_eq`,
  `Papers.arxiv_2105_10388.block_infix_prepend_blocks`.
- `Papers.arxiv_2105_10388.CyclicPlacement.cyclicPinnacleSet_toCyclicPerm_subset`,
  `Papers.arxiv_2105_10388.CyclicPlacement.cyclicPinnacleSet_toCyclicPerm_eq_iff`.

## Source correspondence

`main.tex` (``):
- `` (Section 4, lines 1106–1136):
  `CyclicPlacement.cyclicPinnacleSet_toCyclicPerm_subset` and
  `CyclicPlacement.cyclicPinnacleSet_toCyclicPerm_eq_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

/-! ### Characterization of placements realizing `insert (n + 1) S` -/

section PlacementPinnacleCharacterization

private def permWord1 {m : ℕ} (ω : Equiv.Perm (Fin m)) : List ℕ :=
  ω.toWord.map (fun u ↦ u.val + 1)

private lemma length_permWord1 {m : ℕ} (ω : Equiv.Perm (Fin m)) :
    (permWord1 ω).length = m := by simp [permWord1]

private lemma getElem?_permWord1 {m : ℕ} (ω : Equiv.Perm (Fin m)) (i : ℕ) (hi : i < m) :
    (permWord1 ω)[i]? = some ((ω ⟨i, hi⟩).val + 1) := by
  rw [List.getElem?_eq_getElem (by simpa [length_permWord1] using hi)]; simp [permWord1]

private lemma nodup_permWord1 {m : ℕ} (ω : Equiv.Perm (Fin m)) : (permWord1 ω).Nodup :=
  ω.nodup_toWord.map fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)

private lemma permWord1_toExtPerm {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (P : CyclicPlacement S n) : permWord1 (P.toExtPerm hS) = P.fullWord := by
  refine List.ext_getElem (by rw [length_permWord1, P.length_fullWord hS]) fun i hi _ ↦ ?_
  rw [length_permWord1] at hi
  have hq := getElem?_permWord1 (P.toExtPerm hS) i hi
  rw [List.getElem?_eq_getElem (by simpa [length_permWord1] using hi), Option.some.injEq] at hq
  exact hq.trans (P.val_toExtPerm_add_one hS ⟨i, hi⟩)

/-- Circularized 1-based word of `ω : Equiv.Perm (Fin (n + 1))` obtained by prepending the last
entry and appending the first entry. -/
def circWord {n : ℕ} (ω : Equiv.Perm (Fin (n + 1))) : List ℕ :=
  [(ω (Fin.last n)).val + 1] ++ ω.toWord.map (fun u ↦ u.val + 1) ++ [(ω 0).val + 1]

private lemma circWord_eq_permWord1 {n : ℕ} (ω : Equiv.Perm (Fin (n + 1))) :
    circWord ω = [(ω (Fin.last n)).val + 1] ++ permWord1 ω ++ [(ω 0).val + 1] := rfl

private lemma length_circWord {n : ℕ} (ω : Equiv.Perm (Fin (n + 1))) :
    (circWord ω).length = n + 3 := by simp [circWord]

/-- Local cyclic-peak criterion on `circWord ω`: when `circWord ω = l₁ ++ [x, v, z] ++ l₂`,
`v` is a cyclic pinnacle of `CyclicPerm.mk ω` iff `x < v ∧ z < v`. -/
theorem mem_cyclicPinnacleSet_iff_of_circWord_eq {n : ℕ} (ω : Equiv.Perm (Fin (n + 1)))
    {l₁ l₂ : List ℕ} {x v z : ℕ} (hcirc : circWord ω = l₁ ++ [x, v, z] ++ l₂) :
    v ∈ cyclicPinnacleSet (CyclicPerm.mk ω) ↔ x < v ∧ z < v := by
  have hk_lt : l₁.length < n + 1 := by
    have hlen := congrArg List.length hcirc
    rw [length_circWord, List.length_append, List.length_append] at hlen
    simp only [List.length_cons, List.length_nil] at hlen; omega
  let i : Fin (n + 1) := ⟨l₁.length, hk_lt⟩
  have hx : (ω (cyclicPrev i)).val + 1 = x := Option.some.inj <| by
    have hp : (circWord ω)[i.val]? = some ((ω (cyclicPrev i)).val + 1) := by
      simp only [circWord_eq_permWord1, List.append_assoc]
      by_cases hi0 : i.val = 0
      · have hprev : cyclicPrev i = Fin.last n := by
          ext; simp [val_cyclicPrev, hi0, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
        simp [hi0, hprev]
      · have hprev : cyclicPrev i = ⟨i.val - 1, by omega⟩ := by
          ext; simp only [val_cyclicPrev]
          have heq : i.val + (n + 1) - 1 = (i.val - 1) + (n + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev, List.getElem?_append_right (by simp; omega), List.length_singleton,
          List.getElem?_append_left (by rw [length_permWord1]; omega)]
        exact getElem?_permWord1 ω (i.val - 1) (by omega)
    rw [← hp, hcirc]; simp [i, List.append_assoc]
  have hv : (ω i).val + 1 = v := Option.some.inj <| by
    have hc : (circWord ω)[i.val + 1]? = some ((ω i).val + 1) := by
      simp only [circWord_eq_permWord1, List.append_assoc]
      rw [List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel,
        List.getElem?_append_left (by rw [length_permWord1]; exact i.isLt)]
      exact getElem?_permWord1 ω i.val i.isLt
    rw [← hc, hcirc]; simp [i, List.append_assoc]
  have hz : (ω (cyclicNext i)).val + 1 = z := Option.some.inj <| by
    have hn' : (circWord ω)[i.val + 2]? = some ((ω (cyclicNext i)).val + 1) := by
      simp only [circWord_eq_permWord1, List.append_assoc]
      rw [List.getElem?_append_right (by simp), List.length_singleton]
      by_cases hlt : i.val + 1 < n + 1
      · have hnext : cyclicNext i = ⟨i.val + 1, hlt⟩ := by
          ext; simp [val_cyclicNext, Nat.mod_eq_of_lt hlt]
        have hidx : i.val + 2 - 1 = i.val + 1 := by omega
        rw [hidx, List.getElem?_append_left (by rw [length_permWord1]; exact hlt), hnext]
        exact getElem?_permWord1 ω (i.val + 1) hlt
      · have hi_eq : i.val = n := by omega
        have hnext : cyclicNext i = 0 := by ext; simp [val_cyclicNext, hi_eq]
        have hidx : i.val + 2 - 1 = n + 1 := by omega
        rw [hidx, hnext, List.getElem?_append_right (by rw [length_permWord1])]
        simp [length_permWord1]
    rw [← hn', hcirc]; simp [i, List.append_assoc]
  rw [mem_cyclicPinnacleSet_mk_iff]
  constructor
  · rintro ⟨j, hpeak, hjv⟩
    have hji : j = i := ω.injective (Fin.ext (Nat.add_right_cancel (hjv.trans hv.symm)))
    subst hji
    obtain ⟨h1, h2⟩ := (isCyclicPeakAt_iff ω i).mp hpeak
    have h1' : (ω (cyclicPrev i)).val < (ω i).val := h1
    have h2' : (ω (cyclicNext i)).val < (ω i).val := h2
    omega
  · rintro ⟨hlx, hlz⟩
    exact ⟨i, (isCyclicPeakAt_iff ω i).mpr ⟨Fin.lt_def.mpr (by omega),
      Fin.lt_def.mpr (by omega)⟩, hv⟩

private lemma prepend_take_flatMap_blocks {m : ℕ} (u : Fin (m + 1) → List ℕ)
    (p : Fin (m + 1) → ℕ) (k : Fin (m + 1)) :
    ∃ pre : List ℕ,
      [p (Fin.last m)] ++ ((List.finRange (m + 1)).take k.val).flatMap (fun a ↦ u a ++ [p a]) =
        pre ++ [p (cyclicPrev k)] := by
  rcases eq_or_ne k.val 0 with hk0 | hk_ne
  · have hprev : cyclicPrev k = Fin.last m := by
      ext; simp [val_cyclicPrev, hk0, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
    exact ⟨[], by simp [hk0, hprev]⟩
  · let prev : Fin (m + 1) := ⟨k.val - 1, by omega⟩
    have hprev : cyclicPrev k = prev := by
      ext; simp only [val_cyclicPrev, prev]
      have heq : k.val + (m + 1) - 1 = (k.val - 1) + (m + 1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have htake : (List.finRange (m + 1)).take k.val =
        (List.finRange (m + 1)).take prev.val ++ [prev] := by
      have hk_eq : k.val = prev.val + 1 := by dsimp [prev]; omega
      rw [hk_eq, List.take_add_one, List.getElem?_eq_getElem (by simp [prev.isLt]),
        List.getElem_finRange]
      rfl
    rw [htake, List.flatMap_append, List.flatMap_singleton, hprev]
    refine ⟨[p (Fin.last m)] ++
      ((List.finRange (m + 1)).take prev.val).flatMap (fun a ↦ u a ++ [p a]) ++ u prev, ?_⟩
    simp [List.append_assoc]

/-- Isolate a single block `[p (cyclicPrev a)] ++ u a ++ [p a]` inside `[p (Fin.last m)]`
prepended to the flatMap over `Fin (m + 1)`. -/
theorem block_infix_prepend_blocks {m : ℕ} (u : Fin (m + 1) → List ℕ)
    (p : Fin (m + 1) → ℕ) (a : Fin (m + 1)) :
    ∃ pre post : List ℕ,
      [p (Fin.last m)] ++ (List.finRange (m + 1)).flatMap (fun b ↦ u b ++ [p b]) =
        pre ++ ([p (cyclicPrev a)] ++ u a ++ [p a]) ++ post := by
  obtain ⟨pre, hpre⟩ := prepend_take_flatMap_blocks u p a
  have hsplit : List.finRange (m + 1) =
      (List.finRange (m + 1)).take a.val ++ [a] ++ (List.finRange (m + 1)).drop (a.val + 1) := by
    conv_lhs => rw [← List.take_append_drop a.val (List.finRange (m + 1))]
    rw [List.drop_eq_getElem_cons (by simp [a.isLt]), List.getElem_finRange]
    simp [List.append_assoc]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hassoc : [p (Fin.last m)] ++ (((List.finRange (m + 1)).take a.val).flatMap
      (fun b ↦ u b ++ [p b]) ++ (u a ++ [p a]) ++
      ((List.finRange (m + 1)).drop (a.val + 1)).flatMap (fun b ↦ u b ++ [p b])) =
      ([p (Fin.last m)] ++ ((List.finRange (m + 1)).take a.val).flatMap (fun b ↦ u b ++ [p b])) ++
        (u a ++ [p a]) ++
        ((List.finRange (m + 1)).drop (a.val + 1)).flatMap (fun b ↦ u b ++ [p b]) := by
    simp [List.append_assoc]
  rw [hassoc, hpre]
  exact ⟨pre, ((List.finRange (m + 1)).drop (a.val + 1)).flatMap (fun b ↦ u b ++ [p b]),
    by simp [List.append_assoc]⟩

private lemma pinnacle_infix_prepend_blocks {d : ℕ} (u : Fin (d + 1) → List ℕ)
    (p : Fin (d + 1) → ℕ) (j : Fin d) :
    ∃ pre post : List ℕ,
      [p (Fin.last d)] ++ (List.finRange (d + 1)).flatMap (fun b ↦ u b ++ [p b]) =
        pre ++ ([p (cyclicPrev j.castSucc)] ++ u j.castSucc ++ [p j.castSucc] ++
          u j.succ ++ [p j.succ]) ++ post := by
  obtain ⟨pre, hpre⟩ := prepend_take_flatMap_blocks u p j.castSucc
  have hsplit : List.finRange (d + 1) =
      (List.finRange (d + 1)).take j.val ++ [j.castSucc, j.succ] ++
        (List.finRange (d + 1)).drop (j.val + 2) := by
    conv_lhs => rw [← List.take_append_drop j.val (List.finRange (d + 1))]
    rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_getElem_cons (by simp)]
    simp only [List.getElem_finRange, List.append_assoc, List.cons_append, List.nil_append]; rfl
  rw [hsplit, List.flatMap_append, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_castSucc] at hpre ⊢
  refine ⟨pre, ((List.finRange (d + 1)).drop (j.val + 2)).flatMap (fun b ↦ u b ++ [p b]), ?_⟩
  have hassoc : [p (Fin.last d)] ++ (((List.finRange (d + 1)).take j.val).flatMap
      (fun b ↦ u b ++ [p b]) ++ (u j.castSucc ++ [p j.castSucc] ++ (u j.succ ++ [p j.succ])) ++
      ((List.finRange (d + 1)).drop (j.val + 2)).flatMap (fun b ↦ u b ++ [p b])) =
      ([p (Fin.last d)] ++ ((List.finRange (d + 1)).take j.val).flatMap (fun b ↦ u b ++ [p b])) ++
        (u j.castSucc ++ [p j.castSucc] ++ (u j.succ ++ [p j.succ])) ++
        ((List.finRange (d + 1)).drop (j.val + 2)).flatMap (fun b ↦ u b ++ [p b]) := by
    simp [List.append_assoc]
  rw [hassoc, hpre]; simp [List.append_assoc]

private lemma not_mem_cyclicPinnacleSet_of_mem_gapWord {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (P : CyclicPlacement S n) (a : Fin (S.card + 1))
    {v : ℕ} (hv : v ∈ P.gapWord (cyclicPrev a)) :
    v ∉ cyclicPinnacleSet P.toCyclicPerm := by
  rw [P.toCyclicPerm_of_subset hS]
  set ω := P.toExtPerm hS
  let p (b : Fin (S.card + 1)) : ℕ := pinnacleBoundary S n ((P.extOrder b).val + 1)
  have hcirc_pre : circWord ω =
      ([p (Fin.last S.card)] ++ (List.finRange (S.card + 1)).flatMap
        (fun b ↦ P.gapWord (cyclicPrev b) ++ [p b])) ++ [(ω 0).val + 1] := by
    simp [circWord_eq_permWord1, ω, P.toExtPerm_last hS, permWord1_toExtPerm hS P,
      CyclicPlacement.fullWord_def, p]
  obtain ⟨pre, post, hblk⟩ := block_infix_prepend_blocks (fun b ↦ P.gapWord (cyclicPrev b)) p a
  set L := p (cyclicPrev a)
  set R := p a
  set A := ((P.factorSet (P.extOrder (cyclicPrev a), .right)).sort (· ≤ ·)).reverse
  set B := (P.factorSet (P.extOrder a, .left)).sort (· ≤ ·)
  have hu : P.gapWord (cyclicPrev a) = A ++ B := by simp [CyclicPlacement.gapWord_def, A, B]
  rw [hu] at hv hblk
  rcases List.mem_append.mp hv with hvA | hvB
  · obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hvA
    let x := ([L] ++ A₁).getLast (by simp)
    let z := (A₂ ++ B ++ [R]).head (by simp)
    have hcirc : circWord ω =
        (pre ++ ([L] ++ A₁).dropLast) ++ [x, v, z] ++
          ((A₂ ++ B ++ [R]).tail ++ post ++ [(ω 0).val + 1]) := by
      rw [hcirc_pre, hblk, hA]
      have hLA : [L] ++ A₁ = ([L] ++ A₁).dropLast ++ [x] :=
        (List.dropLast_append_getLast (by simp)).symm
      have hAR : A₂ ++ B ++ [R] = z :: (A₂ ++ B ++ [R]).tail :=
        (List.cons_head_tail (by simp)).symm
      have hmid : [L] ++ (A₁ ++ v :: A₂ ++ B) ++ [R] =
          ([L] ++ A₁) ++ [v] ++ (A₂ ++ B ++ [R]) := by simp [List.append_assoc]
      rw [hmid, hLA, hAR]; simp [List.append_assoc]
    rw [mem_cyclicPinnacleSet_iff_of_circWord_eq ω hcirc]
    rintro ⟨hx_lt, _⟩
    cases A₁ using List.reverseRecOn with
    | nil =>
      have hv_mem : v ∈ P.factorSet (P.extOrder (cyclicPrev a), .right) := by
        have hm : v ∈ A := by rw [hA]; simp
        simpa [A] using hm
      exact lt_asymm (by simpa [x] using hx_lt) (P.factorSet_lt_boundary _ _ hv_mem)
    | append_singleton A₁' y =>
      have hpair : A.Pairwise (· > ·) := by
        have hlt :=
          (Finset.sortedLT_sort (P.factorSet (P.extOrder (cyclicPrev a), .right))).pairwise
        simpa [A, List.pairwise_reverse] using hlt
      rw [hA, List.pairwise_append] at hpair
      exact lt_asymm (by simpa [x] using hx_lt) (hpair.2.2 y (by simp) v (by simp))
  · obtain ⟨B₁, B₂, hB⟩ := List.append_of_mem hvB
    let x := ([L] ++ A ++ B₁).getLast (by simp)
    let z := (B₂ ++ [R]).head (by simp)
    have hcirc : circWord ω =
        (pre ++ ([L] ++ A ++ B₁).dropLast) ++ [x, v, z] ++
          ((B₂ ++ [R]).tail ++ post ++ [(ω 0).val + 1]) := by
      rw [hcirc_pre, hblk, hB]
      have hLB : [L] ++ A ++ B₁ = ([L] ++ A ++ B₁).dropLast ++ [x] :=
        (List.dropLast_append_getLast (by simp)).symm
      have hBR : B₂ ++ [R] = z :: (B₂ ++ [R]).tail := (List.cons_head_tail (by simp)).symm
      have hmid : [L] ++ (A ++ (B₁ ++ v :: B₂)) ++ [R] =
          ([L] ++ A ++ B₁) ++ [v] ++ (B₂ ++ [R]) := by simp [List.append_assoc]
      rw [hmid, hLB, hBR]; simp [List.append_assoc]
    rw [mem_cyclicPinnacleSet_iff_of_circWord_eq ω hcirc]
    rintro ⟨_, hz_lt⟩
    cases B₂ with
    | nil =>
      have hv_mem : v ∈ P.factorSet (P.extOrder a, .left) := by
        have hm : v ∈ B := by rw [hB]; simp
        simpa [B] using hm
      exact lt_asymm (by simpa [z] using hz_lt) (P.factorSet_lt_boundary _ _ hv_mem)
    | cons y B₂' =>
      have hpair : B.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
      rw [hB, List.pairwise_append] at hpair
      exact lt_asymm (by simpa [z] using hz_lt) ((List.pairwise_cons.mp hpair.2.1).1 y (by simp))

/-- For any placement `P : CyclicPlacement S n` with `S ⊆ Finset.Icc 1 n`, every cyclic pinnacle
of `P.toCyclicPerm` lies in `insert (n + 1) S`. -/
theorem CyclicPlacement.cyclicPinnacleSet_toCyclicPerm_subset {S : Finset ℕ} {n : ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (P : CyclicPlacement S n) :
    cyclicPinnacleSet P.toCyclicPerm ⊆ insert (n + 1) S := by
  intro v hv
  by_contra hv_notMem
  have hv_in_word : v ∈ P.fullWord := by
    rw [P.toCyclicPerm_of_subset hS, mem_cyclicPinnacleSet_mk_iff] at hv
    obtain ⟨i, _, rfl⟩ := hv
    rw [P.val_toExtPerm_add_one hS i]
    exact List.getElem_mem _
  rw [CyclicPlacement.fullWord_def, List.mem_flatMap] at hv_in_word
  obtain ⟨a, _, ha⟩ := hv_in_word
  rcases List.mem_append.mp ha with hgap | hpin
  · exact not_mem_cyclicPinnacleSet_of_mem_gapWord hS P a hgap hv
  · rw [List.mem_singleton] at hpin
    exact hv_notMem (hpin ▸ pinnacleBoundary_mem_insert _)

private lemma head_desc_asc_pin_lt_iff {A B : List ℕ} {pL pR : ℕ}
    (hA : ∀ x ∈ A, x < pL) (hB : ∀ y ∈ B, y < pR) (hB_pair : B.Pairwise (· ≤ ·)) :
    (A ++ B ++ [pR]).head (by simp) < pL ↔ pR < pL ∨ ∃ v ∈ A ++ B, v < pL := by
  cases A with
  | cons x A' =>
    have hx := hA x (by simp)
    simp only [List.cons_append, List.head_cons, hx, true_iff]
    exact Or.inr ⟨x, by simp, hx⟩
  | nil =>
    cases B with
    | nil => simp
    | cons y B' =>
      simp only [List.nil_append, List.cons_append, List.head_cons]
      rw [List.pairwise_cons] at hB_pair
      refine ⟨fun hy ↦ Or.inr ⟨y, by simp, hy⟩, ?_⟩
      rintro (hpR | ⟨v, hv, hv_lt⟩)
      · exact lt_trans (hB y (by simp)) hpR
      · rcases List.mem_cons.mp hv with rfl | hvB'
        · exact hv_lt
        · exact lt_of_le_of_lt (hB_pair.1 v hvB') hv_lt

private lemma head_gapWord_append_lt_iff {S : Finset ℕ} {n : ℕ} (hd : 1 ≤ S.card)
    (hS : S ⊆ Finset.Icc 1 n) (P : CyclicPlacement S n) (g : Fin (S.card + 1)) :
    ((P.gapWord g ++ [pinnacleBoundary S n ((P.extOrder (cyclicNext g)).val + 1)]).head
        (by simp) < pinnacleBoundary S n ((P.extOrder g).val + 1)) ↔
      (P.extOrder g < P.extOrder (cyclicNext g) →
        (P.daleSet (permDaleGap hd P.extOrder g)).Nonempty) := by
  set pL := pinnacleBoundary S n ((P.extOrder g).val + 1)
  set pR := pinnacleBoundary S n ((P.extOrder (cyclicNext g)).val + 1)
  set A := ((P.factorSet (P.extOrder g, .right)).sort (· ≤ ·)).reverse
  set B := (P.factorSet (P.extOrder (cyclicNext g), .left)).sort (· ≤ ·)
  have hiff := head_desc_asc_pin_lt_iff (A := A) (B := B) (pL := pL) (pR := pR)
    (fun x hx ↦ P.factorSet_lt_boundary _ _ (by simpa [A] using hx))
    (fun y hy ↦ P.factorSet_lt_boundary _ _ (by simpa [B] using hy))
    ((P.factorSet _).pairwise_sort (· ≤ ·))
  change ((A ++ B ++ [pR]).head (by simp) < pL) ↔ _
  rw [hiff]
  by_cases hlt : P.extOrder g < P.extOrder (cyclicNext g)
  · have hpL_lt_pR : pL < pR := pinnacleBoundary_succ_strictMono hS hlt
    have hrk : (permDaleGap hd P.extOrder g).rank.val = (P.extOrder g).val := by
      rw [permDaleGap_of_lt hd P.extOrder g hlt]
    simp only [not_lt_of_gt hpL_lt_pR, false_or, hlt, forall_true_left,
      P.daleSet_permDaleGap hd g, Finset.Nonempty, Finset.mem_filter, hrk, ← P.mem_gapWord_iff]
    rfl
  · have hne : P.extOrder g ≠ P.extOrder (cyclicNext g) := fun heq ↦
      cyclicNext_ne_self (by omega) g (P.extOrder.injective heq).symm
    have hpR_lt_pL : pR < pL :=
      pinnacleBoundary_succ_strictMono hS (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    simp [hpR_lt_pL, hlt]

private lemma getLast_prepend_gapWord_lt_iff {S : Finset ℕ} {n : ℕ} (hd : 1 ≤ S.card)
    (hS : S ⊆ Finset.Icc 1 n) (P : CyclicPlacement S n) (g : Fin (S.card + 1)) :
    (([pinnacleBoundary S n ((P.extOrder g).val + 1)] ++ P.gapWord g).getLast (by simp) <
        pinnacleBoundary S n ((P.extOrder (cyclicNext g)).val + 1)) ↔
      (P.extOrder (cyclicNext g) < P.extOrder g →
        (P.daleSet (permDaleGap hd P.extOrder g)).Nonempty) := by
  set pL := pinnacleBoundary S n ((P.extOrder g).val + 1)
  set pR := pinnacleBoundary S n ((P.extOrder (cyclicNext g)).val + 1)
  set A := ((P.factorSet (P.extOrder g, .right)).sort (· ≤ ·)).reverse
  set B := (P.factorSet (P.extOrder (cyclicNext g), .left)).sort (· ≤ ·)
  have hrev_head : ([pL] ++ (A ++ B)).getLast (by simp) =
      (B.reverse ++ A.reverse ++ [pL]).head (by simp) := by
    rw [← List.head_reverse (by simp)]; congr 1; simp [List.append_assoc]
  have hA_rev : A.reverse = (P.factorSet (P.extOrder g, .right)).sort (· ≤ ·) :=
    List.reverse_reverse _
  have hiff := head_desc_asc_pin_lt_iff (A := B.reverse) (B := A.reverse) (pL := pR) (pR := pL)
    (fun y hy ↦ P.factorSet_lt_boundary _ _ (by simpa [B] using hy))
    (fun x hx ↦ P.factorSet_lt_boundary _ _ (by simpa [A] using hx))
    (hA_rev ▸ (P.factorSet _).pairwise_sort (· ≤ ·))
  change (([pL] ++ (A ++ B)).getLast (by simp) < pR) ↔ _
  rw [hrev_head, hiff]
  have hmem_rev : ∀ v, v ∈ B.reverse ++ A.reverse ↔ v ∈ P.gapElemSet g := fun v ↦ by
    rw [List.mem_append, List.mem_reverse, List.mem_reverse, CyclicPlacement.gapElemSet_def,
      Finset.mem_union]
    have hA_mem : v ∈ A ↔ v ∈ P.factorSet (P.extOrder g, .right) := by simp [A]
    have hB_mem : v ∈ B ↔ v ∈ P.factorSet (P.extOrder (cyclicNext g), .left) := by simp [B]
    rw [hA_mem, hB_mem, or_comm]
  by_cases hgt : P.extOrder (cyclicNext g) < P.extOrder g
  · have hpR_lt_pL : pR < pL := pinnacleBoundary_succ_strictMono hS hgt
    have hrk : (permDaleGap hd P.extOrder g).rank.val = (P.extOrder (cyclicNext g)).val := by
      rw [permDaleGap_of_gt hd P.extOrder g hgt]
    simp only [not_lt_of_gt hpR_lt_pL, false_or, hgt, forall_true_left,
      P.daleSet_permDaleGap hd g, Finset.Nonempty, Finset.mem_filter, hrk, hmem_rev]
    rfl
  · have hne : P.extOrder g ≠ P.extOrder (cyclicNext g) := fun heq ↦
      cyclicNext_ne_self (by omega) g (P.extOrder.injective heq).symm
    have hpL_lt_pR : pL < pR :=
      pinnacleBoundary_succ_strictMono hS (lt_of_le_of_ne (le_of_not_gt hgt) hne)
    simp [hpL_lt_pR, hgt]

private lemma hj_peak_iff {S : Finset ℕ} {n : ℕ} (hd : 1 ≤ S.card)
    (hS : S ⊆ Finset.Icc 1 n) (P : CyclicPlacement S n) (j : Fin S.card) :
    pinnacleBoundary S n ((P.extOrder j.castSucc).val + 1) ∈ cyclicPinnacleSet P.toCyclicPerm ↔
      (P.extOrder j.castSucc < P.extOrder (cyclicPrev j.castSucc) →
        (P.daleSet (permDaleGap hd P.extOrder (cyclicPrev j.castSucc))).Nonempty) ∧
      (P.extOrder j.castSucc < P.extOrder (cyclicNext j.castSucc) →
        (P.daleSet (permDaleGap hd P.extOrder j.castSucc)).Nonempty) := by
  rw [P.toCyclicPerm_of_subset hS]
  set ω := P.toExtPerm hS
  let p (b : Fin (S.card + 1)) : ℕ := pinnacleBoundary S n ((P.extOrder b).val + 1)
  obtain ⟨pre, post, hpin⟩ :=
    pinnacle_infix_prepend_blocks (fun b ↦ P.gapWord (cyclicPrev b)) p j
  have hnext_j : cyclicNext j.castSucc = j.succ := by
    ext; simp [val_cyclicNext, Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)]
  have hprev_succ : cyclicPrev j.succ = j.castSucc := by rw [← hnext_j, cyclicPrev_cyclicNext]
  rw [hprev_succ] at hpin
  have hcirc_pre : circWord ω =
      ([p (Fin.last S.card)] ++ (List.finRange (S.card + 1)).flatMap
        (fun b ↦ P.gapWord (cyclicPrev b) ++ [p b])) ++ [(ω 0).val + 1] := by
    simp [circWord_eq_permWord1, ω, P.toExtPerm_last hS, permWord1_toExtPerm hS P,
      CyclicPlacement.fullWord_def, p]
  set L_list := [p (cyclicPrev j.castSucc)] ++ P.gapWord (cyclicPrev j.castSucc)
  set v := p j.castSucc
  set R_list := P.gapWord j.castSucc ++ [p j.succ]
  let x := L_list.getLast (by simp [L_list])
  let z := R_list.head (by simp [R_list])
  have hcirc : circWord ω =
      (pre ++ L_list.dropLast) ++ [x, v, z] ++ (R_list.tail ++ post ++ [(ω 0).val + 1]) := by
    rw [hcirc_pre, hpin]
    have hL : L_list = L_list.dropLast ++ [x] := (List.dropLast_append_getLast _).symm
    have hR : R_list = z :: R_list.tail := (List.cons_head_tail _).symm
    have hmid : [p (cyclicPrev j.castSucc)] ++ P.gapWord (cyclicPrev j.castSucc) ++
        [p j.castSucc] ++ P.gapWord j.castSucc ++ [p j.succ] =
        L_list ++ [v] ++ R_list := by simp [L_list, v, R_list, List.append_assoc]
    rw [hmid, hL, hR]; simp [List.append_assoc]
  rw [mem_cyclicPinnacleSet_iff_of_circWord_eq ω hcirc]
  have hleft := getLast_prepend_gapWord_lt_iff hd hS P (cyclicPrev j.castSucc)
  rw [cyclicNext_cyclicPrev] at hleft
  have hright := head_gapWord_append_lt_iff hd hS P j.castSucc
  have hz_eq : z = (P.gapWord j.castSucc ++
      [pinnacleBoundary S n ((P.extOrder (cyclicNext j.castSucc)).val + 1)]).head
      (by simp) := by simp [z, R_list, p, hnext_j]
  exact and_congr hleft (hz_eq ▸ hright)

/-- For `1 ≤ n`, `S ∈ admissiblePinnacleSets n`, and `P : CyclicPlacement S n`, the induced cyclic
permutation `P.toCyclicPerm` has cyclic pinnacle set `insert (n + 1) S` if and only if every dale
in `daleRankSet P.order` has a nonempty dale set. -/
theorem CyclicPlacement.cyclicPinnacleSet_toCyclicPerm_eq_iff {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) (P : CyclicPlacement S n) :
    cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) S ↔
      ∀ e ∈ daleRankSet P.order, (P.daleSet e).Nonempty := by
  have hS_sub : S ⊆ Finset.Icc 1 n := ((mem_admissiblePinnacleSets_iff_admissible hn).mp hS).2
  have hsub := P.cyclicPinnacleSet_toCyclicPerm_subset hS_sub
  have hn1_mem : n + 1 ∈ cyclicPinnacleSet P.toCyclicPerm :=
    max_mem_cyclicPinnacleSet (by omega) P.toCyclicPerm
  by_cases hd : 1 ≤ S.card
  · have hall_j_iff :
        (∀ s ∈ S, s ∈ cyclicPinnacleSet P.toCyclicPerm) ↔
          ∀ j : Fin S.card,
            pinnacleBoundary S n ((P.extOrder j.castSucc).val + 1) ∈
              cyclicPinnacleSet P.toCyclicPerm := by
      constructor
      · intro hs j
        have hne_last : P.extOrder j.castSucc ≠ Fin.last S.card := fun heq ↦
          Fin.castSucc_ne_last j (P.extOrder.injective (heq.trans P.extOrder_last.symm))
        rcases Finset.mem_insert.mp
            (pinnacleBoundary_mem_insert (S := S) (n := n) (P.extOrder j.castSucc))
          with heq_n1 | hmemS
        · have heq_b : pinnacleBoundary S n ((P.extOrder j.castSucc).val + 1) =
              pinnacleBoundary S n ((Fin.last S.card).val + 1) := by simpa using heq_n1
          exact absurd ((pinnacleBoundary_succ_strictMono hS_sub).injective heq_b) hne_last
        · exact hs _ hmemS
      · intro hj s hs
        obtain ⟨k, hk⟩ :=
          exists_fin_pinnacleBoundary_eq (S := S) (n := n) (Finset.mem_insert_of_mem hs)
        have ha_ne_last : P.extOrder.symm k ≠ Fin.last S.card := fun heq ↦ by
          have hk_eq : k = Fin.last S.card := by
            simpa [P.extOrder_last] using congrArg P.extOrder heq
          rw [hk_eq, Fin.val_last, pinnacleBoundary_card_add_one] at hk
          have := (Finset.mem_Icc.mp (hS_sub hs)).2; omega
        let j : Fin S.card := (P.extOrder.symm k).castPred ha_ne_last
        have hj_eq : j.castSucc = P.extOrder.symm k := Fin.castSucc_castPred _ _
        have hval := hj j
        rwa [hj_eq, P.extOrder.apply_symm_apply, hk] at hval
    have heq_iff :
        (cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) S) ↔
          ∀ s ∈ S, s ∈ cyclicPinnacleSet P.toCyclicPerm := by
      refine ⟨fun heq s hs ↦ heq ▸ Finset.mem_insert_of_mem hs, fun hall ↦ ?_⟩
      refine Finset.Subset.antisymm hsub fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hn1_mem
      · exact hall x hxS
    rw [heq_iff, hall_j_iff, ← P.mk_extOrder, daleRankSet_mk_of_pos hd]
    simp only [hj_peak_iff hd hS_sub P, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro hj g
      by_cases hlt : P.extOrder g < P.extOrder (cyclicNext g)
      · have hg_ne : g ≠ Fin.last S.card := fun heq ↦ by
          rw [heq, P.extOrder_last] at hlt; exact not_lt_of_ge (Fin.le_last _) hlt
        let j : Fin S.card := g.castPred hg_ne
        have hj_eq : j.castSucc = g := Fin.castSucc_castPred _ _
        have h2 := (hj j).2
        rw [hj_eq] at h2
        exact h2 hlt
      · have hne : P.extOrder g ≠ P.extOrder (cyclicNext g) := fun heq ↦
          cyclicNext_ne_self (by omega) g (P.extOrder.injective heq).symm
        have hgt : P.extOrder (cyclicNext g) < P.extOrder g :=
          lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        have hn_ne : cyclicNext g ≠ Fin.last S.card := fun heq ↦ by
          rw [heq, P.extOrder_last] at hgt; exact not_lt_of_ge (Fin.le_last _) hgt
        let j : Fin S.card := (cyclicNext g).castPred hn_ne
        have hj_eq : j.castSucc = cyclicNext g := Fin.castSucc_castPred _ _
        have h1 := (hj j).1
        rw [hj_eq, cyclicPrev_cyclicNext] at h1
        exact h1 hgt
    · intro hg j
      exact ⟨fun _ ↦ hg (cyclicPrev j.castSucc), fun _ ↦ hg j.castSucc⟩
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    have hlhs : cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) ∅ :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hn1_mem)
    exact ⟨fun _ e _ ↦ Fin.elim0 e.rank, fun _ ↦ hlhs⟩

end PlacementPinnacleCharacterization

end Papers.arxiv_2105_10388
