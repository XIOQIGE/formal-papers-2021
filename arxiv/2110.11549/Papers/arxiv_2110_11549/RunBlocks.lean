module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.FlaggedWeyl.Diagram
public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import PaperLib.Combinatorics.Matroid.Paving

/-!
# Run-Block Decomposition and Connectedness of Schubert Matroids

Canonical carrier embedding $\mathrm{SM}_n(S) = \mathrm{lowerSchubertMatroid}(S)$, block
indicator encodings `blocksLen`/`blocksSet`/`blocksSchubert`, the canonical run-sequence bijection
`runBlocks`, boundary-element connectedness and base polytope dimension, and the auxiliary step
sequences `uSeq`, `vSeq`, `blockEnd`, and `blockOnesPrefix`.

## Main declarations

- `schubertMatroid`, `schubertInd`: lower Schubert matroid $\mathrm{SM}_n(S)$ and its indicator
  vector $\mathbb{I}(S)$.
- `blocksLen`, `blocksMembership`, `blocksSet`, `blocksSchubert`, `IsValidRunSeq`, `runBlocks`:
  run-pair encoding `r(S) = [(r_1, r_2), ..., (r_{2m-1}, r_{2m})]` and inverse decomposition.
- `connected_lowerSchubertMatroid_of_zero_notMem_of_last_mem`,
  `basePolytopeDim_lowerSchubertMatroid_of_zero_notMem_of_last_mem`: connectedness and
  $(n - 1)$-dimensionality whenever `0 ∉ S` and `⟨n - 1, _⟩ ∈ S` (`n ≥ 2`).
- `uSeq`, `vSeq`, `blockEnd`, `blockOnesPrefix`: block step bounds `\eqref{uv}` and cumulative
  coordinate/rank prefixes `d_j` (`\eqref{eqt}`).

## Source correspondence

In `main.tex`:
- Section 1 (`main.tex:65-105`): `schubertMatroid`, `schubertInd`, `blocksSchubert`, `runBlocks`,
  `IsValidRunSeq`, `uSeq`, `vSeq`.
- Section 3 (`main.tex:519-525`): `blockEnd`, `blockOnesPrefix`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2110_11549

/-! ### 1. Schubert Matroids and Run-Block Encodings -/

section SchubertRunBlocks

/-- The Schubert matroid $\mathrm{SM}_n(S)$ on `Fin n` (for `S : Finset (Fin n)`), realized on
the canonical carrier `Matroid.lowerSchubertMatroid S`. -/
def schubertMatroid {n : ℕ} (S : Finset (Fin n)) : Matroid (Fin n) :=
  Matroid.lowerSchubertMatroid S

theorem schubertMatroid_def {n : ℕ} (S : Finset (Fin n)) :
    schubertMatroid S = Matroid.lowerSchubertMatroid S := by
  simp only [schubertMatroid]

@[simp, grind =]
theorem schubertMatroid_E {n : ℕ} (S : Finset (Fin n)) :
    (schubertMatroid S).E = Set.univ := by
  simp only [schubertMatroid, Matroid.lowerSchubertMatroid_ground]

@[simp, grind =]
theorem schubertMatroid_isBase_iff {n : ℕ} (S C : Finset (Fin n)) :
    (schubertMatroid S).IsBase (C : Set (Fin n)) ↔ C.GaleLe S := by
  simp only [schubertMatroid, Matroid.lowerSchubertMatroid_isBase_coe_iff]

@[simp, grind =]
theorem schubertMatroid_rank {n : ℕ} (S : Finset (Fin n)) :
    (schubertMatroid S).rank = S.card := by
  simp only [schubertMatroid, Matroid.lowerSchubertMatroid_rank]

/-- The indicator vector $\mathbb{I}(S) \in \{0, 1\}^n$ of `S : Finset (Fin n)`. -/
def schubertInd {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  if i ∈ S then 1 else 0

theorem schubertInd_def {n : ℕ} (S : Finset (Fin n)) :
    schubertInd S = fun i ↦ if i ∈ S then 1 else 0 := by
  funext i; simp only [schubertInd]

@[simp, grind =]
theorem schubertInd_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    schubertInd S i = if i ∈ S then 1 else 0 := by
  simp only [schubertInd]

/-- Total ground-set size of a run-pair list `L = [(a_1, b_1), ..., (a_m, b_m)]`. -/
def blocksLen : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest => (p.1 + p.2) + blocksLen rest

@[simp, grind =]
theorem blocksLen_nil : blocksLen [] = 0 := by
  simp only [blocksLen]

@[simp, grind =]
theorem blocksLen_cons (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    blocksLen (p :: L) = (p.1 + p.2) + blocksLen L := by
  simp only [blocksLen]

theorem blocksLen_def (L : List (ℕ × ℕ)) :
    blocksLen L = (L.map (fun p ↦ p.1 + p.2)).sum := by
  induction L with
  | nil => simp
  | cons p rest ih => simp [ih]

theorem blocksLen_append (L₁ L₂ : List (ℕ × ℕ)) :
    blocksLen (L₁ ++ L₂) = blocksLen L₁ + blocksLen L₂ := by
  induction L₁ with
  | nil => simp
  | cons p L₁ ih => simp [ih, Nat.add_assoc]

theorem blocksLen_replicate (n a b : ℕ) :
    blocksLen (List.replicate n (a, b)) = n * (a + b) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Membership predicate for `0`-indexed coordinate `k` in the `0^{a_j} 1^{b_j}` indicator word
determined by `L : List (ℕ × ℕ)`. -/
def blocksMembership : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | p :: rest, k =>
      if k < p.1 then false
      else if k < p.1 + p.2 then true
      else blocksMembership rest (k - (p.1 + p.2))

@[simp]
theorem blocksMembership_nil (k : ℕ) : blocksMembership [] k = false := by
  simp only [blocksMembership]

@[simp]
theorem blocksMembership_cons (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (k : ℕ) :
    blocksMembership (p :: rest) k =
      (if k < p.1 then false
       else if k < p.1 + p.2 then true
       else blocksMembership rest (k - (p.1 + p.2))) := by
  simp only [blocksMembership]

/-- The subset `S ⊆ Fin (blocksLen L)` determined by `L = [(a_1, b_1), ..., (a_m, b_m)]`. -/
def blocksSet (L : List (ℕ × ℕ)) : Finset (Fin (blocksLen L)) :=
  Finset.univ.filter fun i ↦ blocksMembership L i.1 = true

theorem blocksSet_def (L : List (ℕ × ℕ)) :
    blocksSet L = Finset.univ.filter fun i ↦ blocksMembership L i.1 = true := by
  simp only [blocksSet]

@[simp, grind =]
theorem mem_blocksSet_iff (L : List (ℕ × ℕ)) (i : Fin (blocksLen L)) :
    i ∈ blocksSet L ↔ blocksMembership L i.1 = true := by
  simp [blocksSet]

/-- The Schubert matroid corresponding to run sequence `L : List (ℕ × ℕ)`. -/
def blocksSchubert (L : List (ℕ × ℕ)) : Matroid (Fin (blocksLen L)) :=
  schubertMatroid (blocksSet L)

theorem blocksSchubert_def (L : List (ℕ × ℕ)) :
    blocksSchubert L = schubertMatroid (blocksSet L) := by
  simp only [blocksSchubert]

@[simp]
theorem blocksSchubert_eq (L : List (ℕ × ℕ)) :
    blocksSchubert L = Matroid.lowerSchubertMatroid (blocksSet L) := by
  simp only [blocksSchubert, schubertMatroid]

theorem blocksSet_single_card (a b : ℕ) :
    (blocksSet [(a, b)]).card = b := by
  have hsub : blocksSet [(a, b)] =
      Finset.univ.filter fun i : Fin (blocksLen [(a, b)]) ↦ a ≤ i.1 := by
    ext i
    simp only [mem_blocksSet_iff, blocksMembership_cons, blocksMembership_nil,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hi : i.1 < a + b := by simpa using i.isLt
    by_cases hlt : i.1 < a
    · simp [hlt, show ¬ (a ≤ i.1) by omega]
    · simp [hlt, hi, show a ≤ i.1 by omega]
  rw [hsub]
  let e : {i : Fin (blocksLen [(a, b)]) // a ≤ i.1} ≃ Fin b :=
    { toFun := fun i ↦ ⟨i.1.1 - a, by have := i.1.isLt; simp at this; omega⟩
      invFun := fun j ↦ ⟨⟨a + j.1, by simp [j.isLt]⟩, by simp⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by have := i.2; simp; omega))
      right_inv := fun j ↦ Fin.ext (by simp) }
  have hc : (Finset.univ.filter fun i : Fin (blocksLen [(a, b)]) ↦ a ≤ i.1).card =
      Fintype.card {i : Fin (blocksLen [(a, b)]) // a ≤ i.1} := by
    rw [← Fintype.card_subtype]
  rw [hc, Fintype.card_congr e, Fintype.card_fin]

private lemma blocksLen_pos_of_getLast (L : List (ℕ × ℕ))
    (hlast : ∀ q, L.getLast? = some q → 0 < q.2) (hne : L ≠ []) :
    0 < blocksLen L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons q qs ih =>
      cases qs with
      | nil =>
          have hq := hlast q (by simp)
          simp only [blocksLen_cons, blocksLen_nil, Nat.add_zero]
          omega
      | cons r rs =>
          have hpos := ih (fun z hz ↦ hlast z (by rw [List.getLast?_cons_cons]; exact hz))
            (List.cons_ne_nil r rs)
          simp only [blocksLen_cons] at hpos ⊢
          omega

theorem blocksSet_head_zero_notMem {p : ℕ × ℕ} {L : List (ℕ × ℕ)} (hp : 0 < p.1) :
    (⟨0, by simp [blocksLen_cons]; omega⟩ : Fin (blocksLen (p :: L))) ∉ blocksSet (p :: L) := by
  simp [mem_blocksSet_iff, blocksMembership_cons, hp]

theorem blocksSet_last_mem {p : ℕ × ℕ} {L : List (ℕ × ℕ)}
    (hlast : ∀ q, L.getLast? = some q → 0 < q.2) (hp : L = [] → 0 < p.2) :
    (⟨blocksLen (p :: L) - 1, Nat.sub_lt (by
      cases L with
      | nil => simp only [blocksLen_cons, blocksLen_nil, Nat.add_zero]; have := hp rfl; omega
      | cons q qs =>
          have hpos := blocksLen_pos_of_getLast (q :: qs) hlast (List.cons_ne_nil q qs)
          simp only [blocksLen_cons] at hpos ⊢; omega) Nat.one_pos⟩ : Fin (blocksLen (p :: L))) ∈
      blocksSet (p :: L) := by
  induction L generalizing p with
  | nil =>
      have hp2 := hp rfl
      simp only [mem_blocksSet_iff, blocksMembership_cons, blocksLen_cons, blocksLen_nil,
        Nat.add_zero]
      have hk1 : ¬ (p.1 + p.2 - 1 < p.1) := by omega
      have hk2 : p.1 + p.2 - 1 < p.1 + p.2 := by omega
      simp [hk1, hk2]
  | cons q qs ih =>
      have hq : ∀ r, qs.getLast? = some r → 0 < r.2 := fun r hr ↦ by
        cases qs with
        | nil => simp at hr
        | cons u us => exact hlast r (List.getLast?_cons_cons.trans hr)
      have hq_nil : qs = [] → 0 < q.2 := fun h ↦ by
        subst h
        exact hlast q List.getLast?_singleton
      have hsub := ih hq hq_nil
      have hpos := blocksLen_pos_of_getLast (q :: qs) hlast (List.cons_ne_nil q qs)
      simp only [mem_blocksSet_iff, blocksMembership_cons, blocksLen_cons] at hsub hpos ⊢
      have hk1 : ¬ (p.1 + p.2 + (q.1 + q.2 + blocksLen qs) - 1 < p.1) := by omega
      have hk2 : ¬ (p.1 + p.2 + (q.1 + q.2 + blocksLen qs) - 1 < p.1 + p.2) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk2)]
      have hidx : p.1 + p.2 + (q.1 + q.2 + blocksLen qs) - 1 - (p.1 + p.2) =
          q.1 + q.2 + blocksLen qs - 1 := by omega
      rwa [hidx]

/-- Exact validity predicate for run-pair lists `r(S) = [(r_1, r_2), ..., (r_{2m-1}, r_{2m})]`
satisfying `r_1 ≥ 0` and `r_i > 0` for `i ≥ 2`. -/
def IsValidRunSeq (L : List (ℕ × ℕ)) : Prop :=
  L ≠ [] ∧ (∀ p ∈ L, 0 < p.2) ∧ ∀ p ∈ L.tail, 0 < p.1

theorem isValidRunSeq_def (L : List (ℕ × ℕ)) :
    IsValidRunSeq L ↔ L ≠ [] ∧ (∀ p ∈ L, 0 < p.2) ∧ ∀ p ∈ L.tail, 0 < p.1 := Iff.rfl

private def countWhile (p : Bool) : List Bool → ℕ × List Bool
  | [] => (0, [])
  | b :: bs =>
      if b = p then
        let res := countWhile p bs
        (res.1 + 1, res.2)
      else (0, b :: bs)

private lemma countWhile_length (p : Bool) (bs : List Bool) :
    (countWhile p bs).2.length ≤ bs.length := by
  induction bs with
  | nil => simp [countWhile]
  | cons b bs ih =>
      simp only [countWhile]
      split_ifs
      · simp only [List.length_cons]; omega
      · simp

private lemma countWhile_length_lt_of_head_eq (p b : Bool) (bs : List Bool) (hbp : b = p) :
    (countWhile p (b :: bs)).2.length < (b :: bs).length := by
  simp only [countWhile, hbp, ↓reduceIte, List.length_cons]
  have := countWhile_length p bs
  omega

private lemma countWhile_spec (p : Bool) (bs : List Bool) :
    bs = List.replicate (countWhile p bs).1 p ++ (countWhile p bs).2 := by
  induction bs with
  | nil => simp [countWhile]
  | cons b bs ih =>
      simp only [countWhile]
      split_ifs with hbp
      · subst hbp
        rw [List.replicate_succ, List.cons_append]
        exact congrArg (b :: ·) ih
      · simp

private lemma countWhile_head_ne (p : Bool) (bs : List Bool) :
    ∀ h : (countWhile p bs).2 ≠ [], (countWhile p bs).2.head h ≠ p := by
  induction bs with
  | nil => simp [countWhile]
  | cons b bs ih =>
      simp only [countWhile]
      split_ifs with hbp
      · exact ih
      · intro _; exact hbp

private lemma countWhile_getLast_eq (p q : Bool) (bs : List Bool)
    (hbs : bs ≠ []) (hlast : bs.getLast hbs = q) (hpq : p ≠ q) :
    (countWhile p bs).2 ≠ [] ∧
      ∀ h2, (countWhile p bs).2.getLast h2 = q := by
  induction bs with
  | nil => exact absurd rfl hbs
  | cons b bs ih =>
      simp only [countWhile]
      split_ifs with hbp
      · cases bs with
        | nil =>
            simp only [List.getLast_singleton] at hlast
            exact absurd (hbp.symm.trans hlast) hpq
        | cons b' bs' =>
            have hne : b' :: bs' ≠ [] := List.cons_ne_nil _ _
            have hlast' : (b' :: bs').getLast hne = q := by
              simpa [List.getLast_cons hne] using hlast
            exact ih hne hlast'
      · refine ⟨List.cons_ne_nil _ _, fun h2 ↦ ?_⟩
        simpa using hlast

private def runBlocksOfBools : List Bool → List (ℕ × ℕ)
  | [] => []
  | b :: bs =>
      let z := countWhile false (b :: bs)
      let o := countWhile true z.2
      (z.1, o.1) :: runBlocksOfBools o.2
termination_by l => l.length
decreasing_by
  by_cases hbf : b = false
  · have h1 := countWhile_length_lt_of_head_eq false b bs hbf
    have h2 := countWhile_length true (countWhile false (b :: bs)).2
    omega
  · have hbt : b = true := by cases b <;> simp_all
    have hz : (countWhile false (b :: bs)).2 = b :: bs := by simp [countWhile, hbf]
    have h2 : (countWhile true (countWhile false (b :: bs)).2).2.length < (b :: bs).length := by
      rw [hz]; exact countWhile_length_lt_of_head_eq true b bs hbt
    exact h2

private lemma blocksLen_runBlocksOfBools (bs : List Bool) :
    blocksLen (runBlocksOfBools bs) = bs.length := by
  induction bs using runBlocksOfBools.induct with
  | case1 => simp [runBlocksOfBools]
  | case2 b bs z o ih =>
      dsimp only [z, o] at ih ⊢
      rw [runBlocksOfBools.eq_2, blocksLen_cons, ih]
      have hz := congrArg List.length (countWhile_spec false (b :: bs))
      have ho := congrArg List.length (countWhile_spec true (countWhile false (b :: bs)).2)
      simp only [List.length_append, List.length_replicate] at hz ho
      omega

private lemma blocksMembership_runBlocksOfBools (bs : List Bool) (k : ℕ) (hk : k < bs.length) :
    blocksMembership (runBlocksOfBools bs) k = bs[k] := by
  induction bs using runBlocksOfBools.induct generalizing k with
  | case1 => simp at hk
  | case2 b bs z o ih =>
      rw [runBlocksOfBools.eq_2, blocksMembership_cons]
      have hspec1 := countWhile_spec false (b :: bs)
      have hspec2 := countWhile_spec true z.2
      have hjoin : b :: bs =
          List.replicate z.1 false ++ (List.replicate o.1 true ++ o.2) := by
        conv_lhs => rw [hspec1, hspec2]
      have hzlen : (b :: bs).length = z.1 + (o.1 + o.2.length) := by
        simpa [List.length_append, List.length_replicate] using congrArg List.length hjoin
      by_cases hk1 : k < z.1
      · simp only [z, hk1, ↓reduceIte]
        have hget : (b :: bs)[k] =
            (List.replicate z.1 false ++ (List.replicate o.1 true ++ o.2))[k]'(by
              rw [← hjoin]; exact hk) := by congr 1
        rw [hget, List.getElem_append_left (by simp [hk1])]
        simp
      · by_cases hk2 : k < z.1 + o.1
        · simp only [z, o, hk1, ↓reduceIte, hk2]
          have hget : (b :: bs)[k] =
              (List.replicate z.1 false ++ (List.replicate o.1 true ++ o.2))[k]'(by
                rw [← hjoin]; exact hk) := by congr 1
          rw [hget, List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
          rw [List.getElem_append_left (by simp; omega)]
          simp
        · simp only [z, o, hk1, ↓reduceIte, hk2]
          have hko : k - (z.1 + o.1) < o.2.length := by omega
          rw [ih (k - (z.1 + o.1)) hko]
          have hget : (b :: bs)[k] =
              (List.replicate z.1 false ++ (List.replicate o.1 true ++ o.2))[k]'(by
                rw [← hjoin]; exact hk) := by congr 1
          rw [hget, List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
          rw [List.getElem_append_right (by simp; omega)]
          simp [Nat.sub_sub]

private lemma runBlocksOfBools_head_pos (bs : List Bool) (hbs : bs ≠ [])
    (hhd : bs.head hbs = false) (hne : runBlocksOfBools bs ≠ []) :
    0 < ((runBlocksOfBools bs).head hne).1 := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b bs =>
      simp only [List.head_cons] at hhd
      subst hhd
      have hhead : (runBlocksOfBools (false :: bs)).head hne =
          ((countWhile false (false :: bs)).1,
            (countWhile true (countWhile false (false :: bs)).2).1) := by
        simp [runBlocksOfBools.eq_2]
      rw [hhead]
      simp only [countWhile, ↓reduceIte]
      omega

private lemma isValidRunSeq_runBlocksOfBools_aux (bs : List Bool)
    (hbs : bs ≠ []) (hlast : bs.getLast hbs = true) :
    (runBlocksOfBools bs ≠ [] ∧ ∀ p ∈ runBlocksOfBools bs, 0 < p.2) ∧
      (∀ p ∈ (runBlocksOfBools bs).tail, 0 < p.1) := by
  induction bs using runBlocksOfBools.induct with
  | case1 => exact absurd rfl hbs
  | case2 b bs z o ih =>
      have hne_z := countWhile_getLast_eq false true (b :: bs) hbs hlast (by decide)
      have hz2_ne : z.2 ≠ [] := hne_z.1
      have hz2_last : z.2.getLast hz2_ne = true := hne_z.2 hz2_ne
      have hz2_hd : z.2.head hz2_ne = true := by
        have hhd := countWhile_head_ne false (b :: bs) hz2_ne
        cases hz2_h : z.2.head hz2_ne with
        | true => rfl
        | false => exact absurd hz2_h hhd
      have ho1_pos : 0 < o.1 := by
        cases hze : z.2 with
        | nil => exact absurd hze hz2_ne
        | cons c cs =>
            have hc : c = true := by
              have htmp : z.2.head hz2_ne = c := by simp [hze]
              rw [← htmp, hz2_hd]
            simp only [o, hze, countWhile, hc, ↓reduceIte]
            omega
      rw [runBlocksOfBools.eq_2]
      by_cases ho2 : o.2 = []
      · have hnil : runBlocksOfBools o.2 = [] := by simp [ho2, runBlocksOfBools]
        rw [hnil]
        refine ⟨⟨List.cons_ne_nil _ _, fun p hp ↦ ?_⟩, by simp⟩
        simp only [List.mem_singleton] at hp
        subst hp; exact ho1_pos
      · have ho2_last : o.2.getLast ho2 = true := by
          have hspec2 := countWhile_spec true z.2
          have h1 : z.2.getLast hz2_ne = (List.replicate o.1 true ++ o.2).getLast (by
            simp [ho2]) := by congr 1
          rw [List.getLast_append_of_ne_nil _ ho2] at h1
          exact h1.symm.trans hz2_last
        have ho2_hd_false : o.2.head ho2 = false := by
          have hhd := countWhile_head_ne true z.2 ho2
          cases ho2_h : o.2.head ho2 with
          | false => rfl
          | true => exact absurd ho2_h hhd
        obtain ⟨⟨hne_sub, hpos2_sub⟩, hpos1_tail⟩ := ih ho2 ho2_last
        have hhead_pos := runBlocksOfBools_head_pos o.2 ho2 ho2_hd_false hne_sub
        refine ⟨⟨List.cons_ne_nil _ _, fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ho1_pos
          · exact hpos2_sub p hp'
        · dsimp only [z, o] at hne_sub hhead_pos hpos1_tail hp
          obtain ⟨q, qs, hrs⟩ := List.exists_cons_of_ne_nil hne_sub
          simp only [hrs, List.head_cons, List.tail_cons] at hhead_pos hpos1_tail hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hhead_pos
          · exact hpos1_tail p hp'

/-- Canonical run-block decomposition `r(S)` of `S : Finset (Fin n)`. -/
def runBlocks {n : ℕ} (S : Finset (Fin n)) : List (ℕ × ℕ) :=
  runBlocksOfBools (List.ofFn fun i : Fin n ↦ decide (i ∈ S))

theorem blocksLen_runBlocks {n : ℕ} (S : Finset (Fin n)) :
    blocksLen (runBlocks S) = n := by
  simp only [runBlocks, blocksLen_runBlocksOfBools, List.length_ofFn]

theorem blocksSet_runBlocks {n : ℕ} (S : Finset (Fin n)) :
    (blocksSet (runBlocks S)).map (Fin.castOrderIso (blocksLen_runBlocks S)).toEmbedding = S := by
  ext i
  simp only [Finset.mem_map, RelIso.coe_toEmbedding, mem_blocksSet_iff, runBlocks]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj_lt : j.1 < (List.ofFn fun x : Fin n ↦ decide (x ∈ S)).length := by
      rw [List.length_ofFn]
      have h1 := j.isLt
      have h2 : blocksLen (runBlocksOfBools (List.ofFn fun x : Fin n ↦ decide (x ∈ S))) = n := by
        rw [blocksLen_runBlocksOfBools, List.length_ofFn]
      omega
    rw [blocksMembership_runBlocksOfBools _ j.1 hj_lt] at hj
    simp only [List.getElem_ofFn, decide_eq_true_eq] at hj
    exact hj
  · intro hi
    refine ⟨⟨i.1, by rw [blocksLen_runBlocksOfBools, List.length_ofFn]; exact i.isLt⟩,
      ?_, Fin.ext rfl⟩
    have hi_lt : i.1 < (List.ofFn fun x : Fin n ↦ decide (x ∈ S)).length := by
      rw [List.length_ofFn]; exact i.isLt
    rw [blocksMembership_runBlocksOfBools _ i.1 hi_lt]
    simp [hi]

theorem isValidRunSeq_runBlocks {n : ℕ} (hn : 0 < n) (S : Finset (Fin n))
    (hlast : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ∈ S) :
    IsValidRunSeq (runBlocks S) := by
  rw [isValidRunSeq_def, runBlocks]
  set bs : List Bool := List.ofFn fun i : Fin n ↦ decide (i ∈ S)
  have hbs : bs ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [bs] at this
    omega
  have hbl : bs.getLast hbs = true := by
    rw [List.getLast_eq_getElem]
    simp [bs, hlast]
  have haux := isValidRunSeq_runBlocksOfBools_aux bs hbs hbl
  exact ⟨haux.1.1, haux.1.2, haux.2⟩

private lemma galeLe_swap_down {n : ℕ} (S : Finset (Fin n)) {b e : Fin n}
    (hb : b ∈ S) (he : e ∉ S) (heb : e < b) :
    (insert e (S.erase b)).GaleLe S := by
  rw [Finset.galeLe_iff_card_filter_le]
  have he_not_er : e ∉ S.erase b := fun h ↦ he (Finset.mem_of_mem_erase h)
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem he_not_er, Finset.card_erase_of_mem hb]
    have := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  · have hfilt : (insert e (S.erase b)).filter (· ≤ x) =
        if e ≤ x then insert e ((S.erase b).filter (· ≤ x)) else (S.erase b).filter (· ≤ x) := by
      ext y
      by_cases hy : e ≤ x <;> simp [hy] <;> aesop
    rw [hfilt]
    by_cases hbx : b ≤ x
    · have hex : e ≤ x := heb.le.trans hbx
      simp only [hex, ↓reduceIte]
      have he_not_flt : e ∉ (S.erase b).filter (· ≤ x) := fun h ↦
        he_not_er (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem he_not_flt]
      have hsub : S.filter (· ≤ x) = insert b ((S.erase b).filter (· ≤ x)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hyS, hyx⟩
          by_cases hyb : y = b
          · exact Or.inl hyb
          · exact Or.inr ⟨⟨hyb, hyS⟩, hyx⟩
        · rintro (rfl | ⟨⟨_, hyS⟩, hyx⟩)
          · exact ⟨hb, hbx⟩
          · exact ⟨hyS, hyx⟩
      rw [hsub, Finset.card_insert_of_notMem
        (fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)]
    · have hsub : S.filter (· ≤ x) ⊆ (S.erase b).filter (· ≤ x) := fun y hy ↦ by
        obtain ⟨hyS, hyx⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun hyb ↦ hbx (hyb ▸ hyx), hyS⟩, hyx⟩
      split_ifs with hex
      · exact (Finset.card_le_card hsub).trans (Finset.card_le_card (Finset.subset_insert e _))
      · exact Finset.card_le_card hsub

/-- When `2 ≤ n`, `0 ∉ S`, and `⟨n - 1, _⟩ ∈ S`, the lower Schubert matroid
`Matroid.lowerSchubertMatroid S` is connected. -/
theorem connected_lowerSchubertMatroid_of_zero_notMem_of_last_mem {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n)} (h0 : (⟨0, by omega⟩ : Fin n) ∉ S)
    (hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S) :
    (Matroid.lowerSchubertMatroid S).Connected := by
  let zeroFin : Fin n := ⟨0, by omega⟩
  let lastFin : Fin n := ⟨n - 1, by omega⟩
  let M := Matroid.lowerSchubertMatroid S
  have hM_fin : M.Finite := ⟨Set.finite_univ⟩
  have hM_ne : M.Nonempty := ⟨⟨zeroFin, by simp [M]⟩⟩
  have hS_base : M.IsBase (S : Set (Fin n)) := Matroid.lowerSchubertMatroid_isBase_self S
  let G := (M.fundamentalGraph (S : Set (Fin n))).induce M.E
  have hadj_pair : ∀ {b e : Fin n}, b ∈ S → e ∉ S → e < b →
      G.Adj ⟨b, by simp [M]⟩ ⟨e, by simp [M]⟩ := by
    intro b e hb he heb
    have hsw_gale : (insert e (S.erase b)).GaleLe S := galeLe_swap_down S hb he heb
    have hsw_base : M.IsBase ((insert e (S.erase b) : Finset (Fin n)) : Set (Fin n)) :=
      (Matroid.lowerSchubertMatroid_isBase_coe_iff S _).mpr hsw_gale
    have heE : e ∈ M.E := by simp [M]
    have hCe := hS_base.fundCircuit_isCircuit heE (by simpa using he)
    have hbC : b ∈ M.fundCircuit e (S : Set (Fin n)) := by
      by_contra hbnC
      have hsub : M.fundCircuit e (S : Set (Fin n)) ⊆
          ((insert e (S.erase b) : Finset (Fin n)) : Set (Fin n)) := by
        intro z hz
        have hz1 := M.fundCircuit_subset_insert e (S : Set (Fin n)) hz
        rcases hz1 with rfl | hzS
        · simp
        · simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
            Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
          exact Or.inr ⟨hzS, fun hzb ↦ hbnC (hzb ▸ hz)⟩
      exact hCe.not_indep (hsw_base.indep.subset hsub)
    exact Or.inl ⟨by simpa using hb, ⟨heE, by simpa using he⟩, hbC⟩
  have h0lt_last : zeroFin < lastFin := by simp [zeroFin, lastFin, Fin.lt_def]; omega
  have h0' : zeroFin ∉ S := h0
  have hG_conn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨zeroFin, by simp [M]⟩, fun v ↦ ?_⟩
    by_cases hv : v.1 ∈ S
    · have h0ltv : zeroFin < v.1 := by
        refine lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by simp [zeroFin])) ?_
        intro h; exact h0' (h ▸ hv)
      exact (hadj_pair hv h0 h0ltv).symm.reachable
    · have hv_lt : v.1 < lastFin := by
        refine lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by simp [lastFin]; omega)) ?_
        intro h; exact hv (h ▸ hlast)
      have h1 := (hadj_pair hlast h0 h0lt_last).symm.reachable
      have h2 := (hadj_pair hlast hv hv_lt).reachable
      exact h1.trans h2
  exact (Matroid.connected_iff_fundamentalGraph_connected hS_base).mpr hG_conn

/-- Base polytope dimension `n - 1` when `2 ≤ n`, `0 ∉ S`, and `⟨n - 1, _⟩ ∈ S`. -/
theorem basePolytopeDim_lowerSchubertMatroid_of_zero_notMem_of_last_mem {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n)} (h0 : (⟨0, by omega⟩ : Fin n) ∉ S)
    (hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S) :
    (Matroid.lowerSchubertMatroid S).basePolytopeDim = n - 1 := by
  have : (Matroid.lowerSchubertMatroid S).Connected :=
    connected_lowerSchubertMatroid_of_zero_notMem_of_last_mem hn h0 hlast
  rw [Matroid.basePolytopeDim_eq_card_sub_one_of_connected,
    Matroid.lowerSchubertMatroid_ground, Set.ncard_univ, Nat.card_fin]

/-! ### 2. Run-Block Auxiliary Sequences `u`, `v`, and `d` -/

/-- The upper step bound `u_i = min(r_{2i-1}, ∑_{j > i} r_{2j})` (`0`-indexed). -/
def uSeq (L : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  min ((L[i]?.elim 0 Prod.fst)) ((L.drop (i + 1)).map Prod.snd).sum

theorem uSeq_def (L : List (ℕ × ℕ)) (i : ℕ) :
    uSeq L i = min ((L[i]?.elim 0 Prod.fst)) ((L.drop (i + 1)).map Prod.snd).sum := by
  simp only [uSeq]

/-- The lower step bound `v_i = min(r_{2i}, ∑_{j < i} r_{2j-1})` (`0`-indexed). -/
def vSeq (L : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  min ((L[i]?.elim 0 Prod.snd)) ((L.take i).map Prod.fst).sum

theorem vSeq_def (L : List (ℕ × ℕ)) (i : ℕ) :
    vSeq L i = min ((L[i]?.elim 0 Prod.snd)) ((L.take i).map Prod.fst).sum := by
  simp only [vSeq]

/-- Cumulative ground-set length `d_j = ∑_{k < j} (a_k + b_k)` (`d_0 = 0`, `d_m = n`). -/
def blockEnd (L : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  blocksLen (L.take j)

theorem blockEnd_def (L : List (ℕ × ℕ)) (j : ℕ) :
    blockEnd L j = blocksLen (L.take j) := by
  simp only [blockEnd]

@[simp]
theorem blockEnd_zero (L : List (ℕ × ℕ)) : blockEnd L 0 = 0 := by
  simp only [blockEnd, List.take_zero, blocksLen_nil]

theorem blockEnd_length (L : List (ℕ × ℕ)) : blockEnd L L.length = blocksLen L := by
  simp only [blockEnd_def, List.take_length]

theorem blockEnd_succ_of_lt (L : List (ℕ × ℕ)) {j : ℕ} (hj : j < L.length) :
    blockEnd L (j + 1) = blockEnd L j + L[j].1 + L[j].2 := by
  simp only [blockEnd_def, List.take_succ_eq_append_getElem hj, blocksLen_append,
    blocksLen_cons, blocksLen_nil, Nat.add_zero]
  omega

/-- Cumulative rank `∑_{k < j} b_k` through the first `j` run blocks. -/
def blockOnesPrefix (L : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  ((L.take j).map Prod.snd).sum

theorem blockOnesPrefix_def (L : List (ℕ × ℕ)) (j : ℕ) :
    blockOnesPrefix L j = ((L.take j).map Prod.snd).sum := by
  simp only [blockOnesPrefix]

@[simp]
theorem blockOnesPrefix_zero (L : List (ℕ × ℕ)) : blockOnesPrefix L 0 = 0 := by
  simp only [blockOnesPrefix, List.take_zero, List.map_nil, List.sum_nil]

theorem blockOnesPrefix_succ_of_lt (L : List (ℕ × ℕ)) {j : ℕ} (hj : j < L.length) :
    blockOnesPrefix L (j + 1) = blockOnesPrefix L j + L[j].2 := by
  simp only [blockOnesPrefix_def, List.take_succ_eq_append_getElem hj, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]

theorem blockOnesPrefix_length (L : List (ℕ × ℕ)) :
    blockOnesPrefix L L.length = (L.map Prod.snd).sum := by
  simp only [blockOnesPrefix_def, List.take_length]

end SchubertRunBlocks

end Papers.arxiv_2110_11549
