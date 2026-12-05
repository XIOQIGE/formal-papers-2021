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

public import Papers.arxiv_2105_10388.InterleavedPerms

/-!
# Right Canonical Permutations and Realization of Pinnacle Sets

Right canonical permutations `\mathcal{C}_n` on `Equiv.Perm (Fin n)` constructed via the
right-to-left greedy canonical algorithm `C1`–`C3` under standard Lean axioms:

- Right-to-left step and suffix construction (`Papers.arxiv_2105_10388.rightCanonicalStep`,
  `Papers.arxiv_2105_10388.rightCanonicalSuffix`,
  `Papers.arxiv_2105_10388.rightCanonicalPerm`) associating a permutation in `Equiv.Perm (Fin n)`
  with each `S ∈ admissiblePinnacleSets n` (`1 ≤ n`).
- Pinnacle realization and interleaving property
  (`Papers.arxiv_2105_10388.pinnacleSet_rightCanonicalPerm`,
  `Papers.arxiv_2105_10388.isInterleavedPerm_rightCanonicalPerm`):
  `pinnacleSet (rightCanonicalPerm hn S hS) = S` and every right canonical permutation is
  interleaved.
- Equivalence with `\mathcal{A}_n` and equinumerosity
  (`Papers.arxiv_2105_10388.IsRightCanonicalPerm`,
  `Papers.arxiv_2105_10388.rightCanonicalPerms`,
  `Papers.arxiv_2105_10388.admissiblePinnacleSetsEquivRightCanonicalPerms`,
  `Papers.arxiv_2105_10388.card_rightCanonicalPerms`):
  `(rightCanonicalPerms n).card = (admissiblePinnacleSets n).card` for every `n : ℕ`.

## Main declarations

- `Papers.arxiv_2105_10388.rightCanonicalStep`,
  `Papers.arxiv_2105_10388.rightCanonicalSuffix`,
  `Papers.arxiv_2105_10388.rightCanonicalPerm`,
  `Papers.arxiv_2105_10388.pinnacleSet_rightCanonicalPerm`,
  `Papers.arxiv_2105_10388.isInterleavedPerm_rightCanonicalPerm`.
- `Papers.arxiv_2105_10388.IsRightCanonicalPerm`,
  `Papers.arxiv_2105_10388.isRightCanonicalPerm_iff_of_one_le`,
  `Papers.arxiv_2105_10388.rightCanonicalPerm_eq_of_pinnacleSet_eq`,
  `Papers.arxiv_2105_10388.instDecidableIsRightCanonicalPerm`.
- `Papers.arxiv_2105_10388.rightCanonicalPerms`,
  `Papers.arxiv_2105_10388.admissiblePinnacleSetsEquivRightCanonicalPerms`,
  `Papers.arxiv_2105_10388.card_rightCanonicalPerms`.

## Source correspondence

`main.tex`:
- Section 2 (``, lines 709–786): rules `C1`–`C3` (`rightCanonicalStep`,
  `rightCanonicalSuffix`, `rightCanonicalPerm`), `` (`pinnacleSet_rightCanonicalPerm`,
  `rightCanonicalPerms`, `admissiblePinnacleSetsEquivRightCanonicalPerms`,
  `card_rightCanonicalPerms`), and inclusion `\mathcal{C}_n \subseteq \mathcal{I}_n`
  (`isInterleavedPerm_rightCanonicalPerm`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

section RightCanonicalPermutations

private lemma sup_id_eq_max' {F : Finset ℕ} (hF : F.Nonempty) : F.sup id = F.max' hF :=
  le_antisymm (Finset.sup_le fun x hx ↦ Finset.le_max' F x hx)
    (Finset.le_sup (f := id) (Finset.max'_mem F hF))

private lemma sdiff_cons_toFinset (F : Finset ℕ) (x : ℕ) (w : List ℕ) :
    F \ (x :: w).toFinset = (F \ w.toFinset).erase x := by
  ext y; simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
    not_or]; tauto

private lemma initSeg_erase_max {R F : Finset ℕ} (hR : R.Nonempty)
    (hseg : ∀ x ∈ R, ∀ y ∈ F, y ∉ R → x < y) :
    ∀ x ∈ R.erase (R.sup id), ∀ y ∈ F, y ∉ R.erase (R.sup id) → x < y := by
  rw [sup_id_eq_max' hR]; intro x hx y hyF hy_not
  obtain ⟨hne, hxR⟩ := Finset.mem_erase.mp hx
  exact if hyR : y ∈ R then
    (by_contra fun h ↦ hy_not (Finset.mem_erase.mpr ⟨h, hyR⟩) : y = R.max' hR) ▸
      lt_of_le_of_ne (Finset.le_max' R x hxR) hne
  else hseg x hxR y hyF hyR

/-- Single right-to-left greedy canonical step given the placed suffix `w : List ℕ`: after placing
the first `1` (odd `n`) or `2` (even `n`) rightmost entries from `[1, n] \ S`, places
`max (S \ w.toFinset)` whenever the previous entry lies outside `S` and is strictly smaller than
`max (S \ w.toFinset)`, and places `max ((Finset.Icc 1 n \ S) \ w.toFinset)` otherwise. -/
def rightCanonicalStep (n : ℕ) (S : Finset ℕ) (w : List ℕ) : ℕ :=
  if (if n % 2 = 0 then 2 ≤ w.length else 1 ≤ w.length) ∧
      w.headD 0 ∉ S ∧ w.headD 0 < (S \ w.toFinset).sup id then
    (S \ w.toFinset).sup id
  else ((Finset.Icc 1 n \ S) \ w.toFinset).sup id

/-- The suffix `[π_{n - k + 1}, …, π_n]` constructed after `k` right-to-left canonical steps. -/
def rightCanonicalSuffix (n : ℕ) (S : Finset ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => rightCanonicalStep n S (rightCanonicalSuffix n S k) :: rightCanonicalSuffix n S k

@[simp, grind =] theorem rightCanonicalSuffix_zero (n : ℕ) (S : Finset ℕ) :
    rightCanonicalSuffix n S 0 = [] := rfl

@[simp, grind =] theorem rightCanonicalSuffix_succ (n : ℕ) (S : Finset ℕ) (k : ℕ) :
    rightCanonicalSuffix n S (k + 1) =
      rightCanonicalStep n S (rightCanonicalSuffix n S k) :: rightCanonicalSuffix n S k := rfl

@[simp, grind =] theorem length_rightCanonicalSuffix (n : ℕ) (S : Finset ℕ) (k : ℕ) :
    (rightCanonicalSuffix n S k).length = k := by induction k <;> simp [*]

private lemma drop_rightCanonicalSuffix (n : ℕ) (S : Finset ℕ) :
    ∀ k r : ℕ, r ≤ k → (rightCanonicalSuffix n S k).drop r = rightCanonicalSuffix n S (k - r)
  | _, 0, _ => by simp
  | 0, _ + 1, hr => by omega
  | k + 1, r + 1, hr => by
    simp only [rightCanonicalSuffix_succ, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
    exact drop_rightCanonicalSuffix n S k r (by omega)

private lemma rightCanonicalSuffix_spec {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) :
    ∀ k ≤ n,
      let w := rightCanonicalSuffix n S k
      let Sb := Finset.Icc 1 n \ S
      let rS := S \ w.toFinset
      let rSb := Sb \ w.toFinset
      rS.card + rSb.card = n - k ∧ w.Nodup ∧ w.toFinset ⊆ Finset.Icc 1 n ∧
        (∀ x ∈ rS, ∀ y ∈ S, y ∉ rS → x < y) ∧ (∀ x ∈ rSb, ∀ y ∈ Sb, y ∉ rSb → x < y) ∧
        (k < (if n % 2 = 0 then 2 else 1) → rS.card = S.card ∧ rSb.card = Sb.card - k) ∧
        ((if n % 2 = 0 then 2 else 1) ≤ k → rS.card ≤ rSb.card) ∧
        (1 ≤ k →
          (w.headD 0 ∈ S → (if n % 2 = 0 then 2 else 1) < k ∧ rS.card + 1 ≤ rSb.card ∧
            (rightCanonicalSuffix n S (k - 1)).headD 0 ∉ S ∧
            (rightCanonicalSuffix n S (k - 1)).headD 0 < w.headD 0) ∧
          (w.headD 0 ∉ S → w.headD 0 ∈ Sb ∧ ∀ x ∈ Sb, x < w.headD 0 → x ∈ rSb)) := by
  obtain ⟨hadm, hsub⟩ := (mem_admissiblePinnacleSets_iff_admissible hn).mp hS
  have h2d := two_mul_card_add_one_le_of_mem_admissiblePinnacleSets hn hS
  set Sb := Finset.Icc 1 n \ S
  set k₀ := if n % 2 = 0 then 2 else 1 with hk₀_def
  have hk₀_b : 1 ≤ k₀ ∧ k₀ ≤ 2 ∧ 2 * S.card + k₀ ≤ n := by rw [hk₀_def]; split_ifs <;> omega
  have hSb_card : Sb.card = n - S.card := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc]; omega
  have hcons_ok : ∀ {x : ℕ} {u : List ℕ}, u.Nodup → u.toFinset ⊆ Finset.Icc 1 n →
      x ∉ u.toFinset → x ∈ Finset.Icc 1 n →
      (x :: u).Nodup ∧ (x :: u).toFinset ⊆ Finset.Icc 1 n := fun hu hs hnw hx ↦
    ⟨List.nodup_cons.mpr ⟨List.mem_toFinset.not.mp hnw, hu⟩, fun y hy ↦ by
      rw [List.toFinset_cons, Finset.mem_insert] at hy
      exact hy.elim (fun e ↦ e ▸ hx) fun h ↦ hs h⟩
  intro k hk; induction k with
  | zero =>
    dsimp only; simp only [rightCanonicalSuffix_zero, List.toFinset_nil, Finset.sdiff_empty]
    exact ⟨by omega, List.nodup_nil, by simp, fun _ _ _ hy hn ↦ absurd hy hn,
      fun _ _ _ hy hn ↦ absurd hy hn, fun _ ↦ ⟨trivial, by omega⟩, fun h ↦ by omega,
      fun h ↦ by omega⟩
  | succ k ih =>
    obtain ⟨hab, hnodup, hsub_w, hsegS, hsegSb, hinit, hle_ab, hhead⟩ := ih (by omega)
    dsimp only at hab hnodup hsub_w hsegS hsegSb hinit hle_ab hhead ⊢
    set w := rightCanonicalSuffix n S k
    set rS := S \ w.toFinset; set rSb := Sb \ w.toFinset
    have hlen : w.length = k := length_rightCanonicalSuffix n S k
    by_cases hcond : (if n % 2 = 0 then 2 ≤ w.length else 1 ≤ w.length) ∧
        w.headD 0 ∉ S ∧ w.headD 0 < rS.sup id
    · have hk_ge : k₀ ≤ k := by
        obtain ⟨h1, _⟩ := hcond; rw [hlen] at h1; rw [hk₀_def]; split_ifs at h1 ⊢ <;> omega
      have hab_le := hle_ab hk_ge
      have hrS_ne : rS.Nonempty := by_contra fun hem ↦ by
        have hlt := hcond.2.2; rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hlt; simp at hlt
      have hstep : rightCanonicalStep n S w = rS.sup id := by
        dsimp only [rightCanonicalStep]; exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
      have hx_rem : rS.sup id ∈ rS := sup_id_eq_max' hrS_ne ▸ Finset.max'_mem rS hrS_ne
      obtain ⟨hx_S, hx_nw⟩ := Finset.mem_sdiff.mp hx_rem
      have hnewS : S \ (rightCanonicalSuffix n S (k + 1)).toFinset = rS.erase (rS.sup id) := by
        rw [rightCanonicalSuffix_succ, hstep, sdiff_cons_toFinset]
      have hnewSb : Sb \ (rightCanonicalSuffix n S (k + 1)).toFinset = rSb := by
        rw [rightCanonicalSuffix_succ, hstep, sdiff_cons_toFinset]
        exact Finset.erase_eq_of_notMem fun hm ↦
          (Finset.mem_sdiff.mp (Finset.sdiff_subset hm)).2 hx_S
      have hcS := Finset.card_erase_of_mem hx_rem
      have hposS := Finset.card_pos.mpr ⟨_, hx_rem⟩
      obtain ⟨hnod₁, hsub₁⟩ := hcons_ok hnodup hsub_w hx_nw (hsub hx_S)
      rw [hnewS, hnewSb]
      refine ⟨by omega, by rwa [rightCanonicalSuffix_succ, hstep],
        by rwa [rightCanonicalSuffix_succ, hstep], initSeg_erase_max hrS_ne hsegS, hsegSb,
        fun _ ↦ by omega, fun _ ↦ by omega,
        fun _ ↦ ⟨fun _ ↦ ⟨by omega, by omega, hcond.2.1, ?_⟩, fun hns ↦ ?_⟩⟩
      · simp only [Nat.add_sub_cancel, rightCanonicalSuffix_succ, List.headD_cons]
        exact hstep.symm ▸ hcond.2.2
      · rw [rightCanonicalSuffix_succ, hstep] at hns; exact absurd hx_S hns
    · have hb_facts : 1 ≤ rSb.card ∧ (k₀ ≤ k + 1 → rS.card ≤ rSb.card - 1) := by
        by_cases hk_lt : k < k₀
        · obtain ⟨_, _⟩ := hinit hk_lt; exact ⟨by omega, fun _ ↦ by omega⟩
        · have hk_ge : k₀ ≤ k := by omega
          have hab_le := hle_ab hk_ge
          by_cases ha0 : rS.card = 0
          · exact ⟨by omega, fun _ ↦ by omega⟩
          · by_cases hwS : w.headD 0 ∈ S
            · obtain ⟨_, _, _⟩ := (hhead (by omega)).1 hwS; exact ⟨by omega, fun _ ↦ by omega⟩
            · obtain ⟨hw_Sb, hw_low⟩ := (hhead (by omega)).2 hwS
              have hlen_c : if n % 2 = 0 then 2 ≤ w.length else 1 ≤ w.length := by
                rw [hlen]; rw [hk₀_def] at hk_ge; split_ifs at hk_ge ⊢ <;> omega
              have hrS_ne : rS.Nonempty := Finset.card_pos.mp (by omega)
              set m := rS.max' hrS_ne
              have hm_mem : m ∈ rS := Finset.max'_mem rS hrS_ne
              have hm_S : m ∈ S := Finset.sdiff_subset hm_mem
              have hm_lt_prev : m < w.headD 0 := lt_of_le_of_ne
                (le_of_not_gt fun hlt ↦ hcond ⟨hlen_c, hwS, (sup_id_eq_max' hrS_ne).symm ▸ hlt⟩)
                fun e ↦ (Finset.mem_sdiff.mp hw_Sb).2 (e ▸ hm_S)
              have hfilt_eq : S.filter (· ≤ m) = rS := by
                ext x; simp only [Finset.mem_filter]
                exact ⟨fun ⟨hxS, hle⟩ ↦
                    by_contra fun hnr ↦ not_lt_of_ge hle (hsegS m hm_mem x hxS hnr),
                  fun hxr ↦ ⟨Finset.sdiff_subset hxr, Finset.le_max' rS x hxr⟩⟩
              have h2m : 2 * rS.card < m := by
                rw [← hfilt_eq]; exact isAdmissiblePinnacleSet_iff_forall_mem.mp hadm m hm_S
              have hm_le_n : m ≤ n := (Finset.mem_Icc.mp (hsub hm_S)).2
              have hIcc_sub : Finset.Icc 1 m ⊆ rS ∪ rSb := fun x hx ↦ by
                obtain ⟨hx1, hxm⟩ := Finset.mem_Icc.mp hx
                exact if hxS : x ∈ S then
                  Finset.mem_union_left _ (hfilt_eq ▸ Finset.mem_filter.mpr ⟨hxS, hxm⟩)
                else Finset.mem_union_right _ (hw_low x
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, by omega⟩, hxS⟩)
                  (lt_trans (lt_of_le_of_ne hxm fun e ↦ hxS (e ▸ hm_S)) hm_lt_prev))
              have hcard_u : m ≤ rS.card + rSb.card := by
                simpa using (Finset.card_le_card hIcc_sub).trans (Finset.card_union_le rS rSb)
              exact ⟨by omega, fun _ ↦ by omega⟩
      obtain ⟨hb1, hab_next⟩ := hb_facts
      have hrSb_ne : rSb.Nonempty := Finset.card_pos.mp hb1
      have hstep : rightCanonicalStep n S w = rSb.sup id := by
        dsimp only [rightCanonicalStep]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond
      have hx_rem : rSb.sup id ∈ rSb := sup_id_eq_max' hrSb_ne ▸ Finset.max'_mem rSb hrSb_ne
      obtain ⟨hx_Sb, hx_nw⟩ := Finset.mem_sdiff.mp hx_rem
      obtain ⟨hx_Icc, hx_nS⟩ := Finset.mem_sdiff.mp hx_Sb
      have hnewS : S \ (rightCanonicalSuffix n S (k + 1)).toFinset = rS := by
        rw [rightCanonicalSuffix_succ, hstep, sdiff_cons_toFinset]
        exact Finset.erase_eq_of_notMem fun hm ↦ hx_nS (Finset.sdiff_subset hm)
      have hnewSb : Sb \ (rightCanonicalSuffix n S (k + 1)).toFinset = rSb.erase (rSb.sup id) := by
        rw [rightCanonicalSuffix_succ, hstep, sdiff_cons_toFinset]
      have hcSb := Finset.card_erase_of_mem hx_rem
      obtain ⟨hnod₁, hsub₁⟩ := hcons_ok hnodup hsub_w hx_nw hx_Icc
      rw [hnewS, hnewSb]
      refine ⟨by omega, by rwa [rightCanonicalSuffix_succ, hstep],
        by rwa [rightCanonicalSuffix_succ, hstep], hsegS, initSeg_erase_max hrSb_ne hsegSb,
        fun hlt ↦ by obtain ⟨_, _⟩ := hinit (by omega); exact ⟨by omega, by omega⟩,
        fun hge ↦ by have := hab_next hge; omega,
        fun _ ↦ ⟨fun hs ↦ ?_, fun _ ↦ ⟨?_, fun x hxSb hlt ↦ ?_⟩⟩⟩
      · rw [rightCanonicalSuffix_succ, hstep] at hs; exact absurd hs hx_nS
      · rw [rightCanonicalSuffix_succ, hstep]; exact hx_Sb
      · rw [rightCanonicalSuffix_succ, hstep] at hlt
        exact Finset.mem_erase.mpr ⟨ne_of_lt hlt,
          by_contra fun hnr ↦ not_lt_of_ge (le_of_lt hlt) (hsegSb _ hx_rem x hxSb hnr)⟩

private lemma rightCanonicalSuffix_full_perm {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) :
    (rightCanonicalSuffix n S n).Nodup ∧
      (rightCanonicalSuffix n S n).toFinset = Finset.Icc 1 n := by
  obtain ⟨hab, hnodup, hsub_w, _⟩ := rightCanonicalSuffix_spec hn hS n le_rfl
  have hS0 : S \ (rightCanonicalSuffix n S n).toFinset = ∅ := Finset.card_eq_zero.mp (by omega)
  have hSb0 : (Finset.Icc 1 n \ S) \ (rightCanonicalSuffix n S n).toFinset = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  refine ⟨hnodup, le_antisymm hsub_w fun x hx ↦ by_contra fun hnw ↦ ?_⟩
  exact if hxS : x ∈ S then Finset.notMem_empty x (hS0 ▸ Finset.mem_sdiff.mpr ⟨hxS, hnw⟩)
    else Finset.notMem_empty x
      (hSb0 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxS⟩, hnw⟩)

/-- Construct the right canonical permutation `π : Equiv.Perm (Fin n)` associated with
`S ∈ admissiblePinnacleSets n` (`1 ≤ n`) via the right-to-left greedy canonical procedure. -/
def rightCanonicalPerm {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ∈ admissiblePinnacleSets n) : Equiv.Perm (Fin n) :=
  Equiv.Perm.ofWord
    ((List.finRange n).map fun j ↦
      ⟨(rightCanonicalSuffix n S n)[j.val]'(by simp) - 1, by
        have hmem : (rightCanonicalSuffix n S n)[j.val]'(by simp) ∈ Finset.Icc 1 n :=
          (rightCanonicalSuffix_full_perm hn hS).2 ▸ List.mem_toFinset.mpr (List.getElem_mem _)
        have hb := Finset.mem_Icc.mp hmem; omega⟩)
    (by
      obtain ⟨hnodup, hfull⟩ := rightCanonicalSuffix_full_perm hn hS
      have hg : Function.Injective (fun j : Fin n ↦
          (⟨(rightCanonicalSuffix n S n)[j.val]'(by simp) - 1, by
            have hmem : (rightCanonicalSuffix n S n)[j.val]'(by simp) ∈ Finset.Icc 1 n :=
              hfull ▸ List.mem_toFinset.mpr (List.getElem_mem _)
            have hb := Finset.mem_Icc.mp hmem; omega⟩ : Fin n)) := fun j₁ j₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv
        have hm1 : (rightCanonicalSuffix n S n)[j₁.val]'(by simp) ∈ Finset.Icc 1 n :=
          hfull ▸ List.mem_toFinset.mpr (List.getElem_mem _)
        have hm2 : (rightCanonicalSuffix n S n)[j₂.val]'(by simp) ∈ Finset.Icc 1 n :=
          hfull ▸ List.mem_toFinset.mpr (List.getElem_mem _)
        have hb1 := (Finset.mem_Icc.mp hm1).1; have hb2 := (Finset.mem_Icc.mp hm2).1
        exact Fin.ext (hnodup.getElem_inj_iff.mp (by omega))
      exact (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map hg)
        (List.nodup_finRange n)).mpr fun v ↦ by simp [(Finite.injective_iff_bijective.mp hg).2 v])

theorem rightCanonicalPerm_def {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ∈ admissiblePinnacleSets n) (j : Fin n) :
    ((rightCanonicalPerm hn S hS) j).val + 1 = (rightCanonicalSuffix n S n)[j.val]'(by simp) := by
  simp only [rightCanonicalPerm, Equiv.Perm.ofWord_apply, List.getElem_map, List.getElem_finRange,
    Fin.val_cast]
  have hmem : (rightCanonicalSuffix n S n)[j.val]'(by simp) ∈ Finset.Icc 1 n :=
    (rightCanonicalSuffix_full_perm hn hS).2 ▸ List.mem_toFinset.mpr (List.getElem_mem _)
  have hb := (Finset.mem_Icc.mp hmem).1; omega

private lemma getElem_eq_headD_rightCanonicalSuffix {n : ℕ} (S : Finset ℕ) (j : Fin n) :
    (rightCanonicalSuffix n S n)[j.val]'(by simp) =
      (rightCanonicalSuffix n S (n - j.val)).headD 0 := by
  have hdrop := drop_rightCanonicalSuffix n S n j.val (by omega)
  have hpos : 0 < (rightCanonicalSuffix n S (n - j.val)).length := by simp
  rcases hx : (rightCanonicalSuffix n S n).drop j.val with _ | ⟨c, _⟩
  · rw [hdrop] at hx; simp [hx] at hpos
  · have hg : ((rightCanonicalSuffix n S n).drop j.val)[0]'(by simp [hx]) = c := by simp [hx]
    rw [List.getElem_drop] at hg; rw [← hdrop, hx]; simpa using hg

private lemma rightCanonicalPerm_mono_same_side {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) {i j : Fin n} (hij : i < j) :
    (((rightCanonicalPerm hn S hS) i).val + 1 ∈ S →
      ((rightCanonicalPerm hn S hS) j).val + 1 ∈ S →
      rightCanonicalPerm hn S hS i < rightCanonicalPerm hn S hS j) ∧
    (((rightCanonicalPerm hn S hS) i).val + 1 ∉ S →
      ((rightCanonicalPerm hn S hS) j).val + 1 ∉ S →
      rightCanonicalPerm hn S hS i < rightCanonicalPerm hn S hS j) := by
  have hij' : i.val < j.val := hij; set k := n - 1 - i.val
  obtain ⟨_, _, _, hsegS, hsegSb, _⟩ := rightCanonicalSuffix_spec hn hS k (by omega)
  obtain ⟨hnodup, hfull⟩ := rightCanonicalSuffix_full_perm hn hS
  have hdrop : (rightCanonicalSuffix n S n).drop (i.val + 1) = rightCanonicalSuffix n S k := by
    simpa only [show n - (i.val + 1) = k by omega] using
      drop_rightCanonicalSuffix n S n (i.val + 1) (by omega)
  have hj_mem_w : (rightCanonicalSuffix n S n)[j.val]'(by simp) ∈
      (rightCanonicalSuffix n S k).toFinset := by
    rw [← hdrop, List.mem_toFinset]
    have hg : ((rightCanonicalSuffix n S n).drop (i.val + 1))[j.val - (i.val + 1)]'(by
        simp; omega) = (rightCanonicalSuffix n S n)[j.val]'(by simp) := by
      rw [List.getElem_drop]; congr 1; omega
    exact hg ▸ List.getElem_mem _
  have hi_not_w : (rightCanonicalSuffix n S n)[i.val]'(by simp) ∉
      (rightCanonicalSuffix n S k).toFinset := by
    rw [← hdrop, List.mem_toFinset]; intro hm
    obtain ⟨r, _, heq⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_drop] at heq; have := hnodup.getElem_inj_iff.mp heq; omega
  refine ⟨fun hiS hjS ↦ ?_, fun hiSb hjSb ↦ ?_⟩ <;>
    (rw [Fin.lt_def, ← Nat.add_lt_add_iff_right (k := 1),
       rightCanonicalPerm_def, rightCanonicalPerm_def]; rw [rightCanonicalPerm_def] at *)
  · exact hsegS _ (Finset.mem_sdiff.mpr ⟨hiS, hi_not_w⟩) _ hjS
      fun hm ↦ (Finset.mem_sdiff.mp hm).2 hj_mem_w
  · have hj_Icc : (rightCanonicalSuffix n S n)[j.val]'(by simp) ∈ Finset.Icc 1 n :=
      hfull ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    have hi_Icc : (rightCanonicalSuffix n S n)[i.val]'(by simp) ∈ Finset.Icc 1 n :=
      hfull ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    exact hsegSb _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_Icc, hiSb⟩, hi_not_w⟩) _
      (Finset.mem_sdiff.mpr ⟨hj_Icc, hjSb⟩) fun hm ↦ (Finset.mem_sdiff.mp hm).2 hj_mem_w

private lemma mem_S_step_of_rightCanonicalPerm {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) (j : Fin n)
    (hmem : ((rightCanonicalPerm hn S hS) j).val + 1 ∈ S) :
    ∃ (hj0 : 0 < j.val) (hj1 : j.val + 1 < n),
      ((rightCanonicalPerm hn S hS) ⟨j.val + 1, hj1⟩).val + 1 ∉ S ∧
      rightCanonicalPerm hn S hS ⟨j.val + 1, hj1⟩ < rightCanonicalPerm hn S hS j ∧
      ((rightCanonicalPerm hn S hS) ⟨j.val - 1, by omega⟩).val + 1 ∉ S := by
  have hmem0 := hmem
  rw [rightCanonicalPerm_def, getElem_eq_headD_rightCanonicalSuffix] at hmem
  set k := n - 1 - j.val
  have hk_succ : n - j.val = k + 1 := by omega
  rw [hk_succ] at hmem
  obtain ⟨hab₁, _, _, _, _, _, _, hhead₁⟩ := rightCanonicalSuffix_spec hn hS (k + 1) (by omega)
  obtain ⟨hk₀_lt, hab_le, hprev_nS, hprev_lt⟩ := (hhead₁ (by omega)).1 hmem
  have hj0 : 0 < j.val := by omega
  have hj1 : j.val + 1 < n := by split_ifs at hk₀_lt <;> omega
  have hright_eq : ((rightCanonicalPerm hn S hS) ⟨j.val + 1, hj1⟩).val + 1 =
      (rightCanonicalSuffix n S k).headD 0 := by
    rw [rightCanonicalPerm_def, getElem_eq_headD_rightCanonicalSuffix,
      show n - (⟨j.val + 1, hj1⟩ : Fin n).val = k by dsimp; omega]
  simp only [Nat.add_sub_cancel] at hprev_nS hprev_lt
  refine ⟨hj0, hj1, hright_eq.symm ▸ hprev_nS, ?_, fun hm_left ↦ ?_⟩
  · rw [Fin.lt_def, ← Nat.add_lt_add_iff_right (k := 1), hright_eq,
      rightCanonicalPerm_def, getElem_eq_headD_rightCanonicalSuffix, hk_succ]
    exact hprev_lt
  · rw [rightCanonicalPerm_def, getElem_eq_headD_rightCanonicalSuffix,
      show n - (⟨j.val - 1, by omega⟩ : Fin n).val = k + 2 by dsimp; omega] at hm_left
    have hprev2 := (((rightCanonicalSuffix_spec hn hS (k + 2) (by omega)).2.2.2.2.2.2.2
      (by omega)).1 hm_left).2.2.1
    exact hprev2 hmem

private lemma lt_succ_of_not_mem_rightCanonicalPerm {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) (j : Fin n) (hj1 : j.val + 1 < n)
    (hnot : ((rightCanonicalPerm hn S hS) j).val + 1 ∉ S) :
    rightCanonicalPerm hn S hS j < rightCanonicalPerm hn S hS ⟨j.val + 1, hj1⟩ := by
  by_cases hj1S : ((rightCanonicalPerm hn S hS) ⟨j.val + 1, hj1⟩).val + 1 ∈ S
  · obtain ⟨_, _, h2notS, h2lt1, _⟩ :=
      mem_S_step_of_rightCanonicalPerm hn hS ⟨j.val + 1, hj1⟩ hj1S
    exact lt_trans ((rightCanonicalPerm_mono_same_side hn hS
      (by rw [Fin.lt_def]; dsimp; omega)).2 hnot h2notS) h2lt1
  · exact (rightCanonicalPerm_mono_same_side hn hS
      (by rw [Fin.lt_def]; dsimp; omega)).2 hnot hj1S

private lemma isPeakAt_rightCanonicalPerm_iff {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) (j : Fin n) :
    (rightCanonicalPerm hn S hS).IsPeakAt j ↔ ((rightCanonicalPerm hn S hS) j).val + 1 ∈ S := by
  refine ⟨fun hp ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨_, h2, _, hlt2⟩ := (Equiv.Perm.isPeakAt_iff _ j).mp hp
    by_contra hnot; exact lt_asymm hlt2 (lt_succ_of_not_mem_rightCanonicalPerm hn hS j h2 hnot)
  · obtain ⟨hj0, hj1, _, hr, hleft_notS⟩ := mem_S_step_of_rightCanonicalPerm hn hS j hmem
    refine (Equiv.Perm.isPeakAt_iff _ j).mpr ⟨hj0, hj1, ?_, hr⟩
    have hl := lt_succ_of_not_mem_rightCanonicalPerm hn hS
      ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ (by dsimp; omega) hleft_notS
    rwa [show (⟨(⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin n).val + 1,
      by dsimp; omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)] at hl

/-- The right canonical permutation for `S ∈ admissiblePinnacleSets n` (`1 ≤ n`) has pinnacle set
equal to `S`. -/
@[simp, grind =] theorem pinnacleSet_rightCanonicalPerm {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ∈ admissiblePinnacleSets n) : pinnacleSet (rightCanonicalPerm hn S hS) = S := by
  ext x; rw [mem_pinnacleSet_iff]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ (isPeakAt_rightCanonicalPerm_iff hn hS j).mp hj, fun hxS ↦ ?_⟩
  have hxb := Finset.mem_Icc.mp (((mem_admissiblePinnacleSets_iff_admissible hn).mp hS).2 hxS)
  let j := (rightCanonicalPerm hn S hS).symm ⟨x - 1, by omega⟩
  have hjv : ((rightCanonicalPerm hn S hS) j).val + 1 = x := by simp [j]; omega
  exact ⟨j, (isPeakAt_rightCanonicalPerm_iff hn hS j).mpr (hjv.symm ▸ hxS), hjv⟩

/-- Every right canonical permutation `rightCanonicalPerm hn S hS` (`1 ≤ n`,
`S ∈ admissiblePinnacleSets n`) is an interleaved permutation. -/
theorem isInterleavedPerm_rightCanonicalPerm {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) : IsInterleavedPerm (rightCanonicalPerm hn S hS) := by
  set π := rightCanonicalPerm hn S hS
  have h0_val : (π ⟨0, hn⟩).val = 0 := by
    let r := π.symm ⟨0, hn⟩
    have hr_val : (π r).val = 0 := by simp [r]
    have h0_nS : (π ⟨0, hn⟩).val + 1 ∉ S := fun hm ↦
      Nat.lt_irrefl 0 (mem_S_step_of_rightCanonicalPerm hn hS ⟨0, hn⟩ hm).1
    have hr_nS : (π r).val + 1 ∉ S := fun hm ↦ by
      have := three_le_of_mem_of_isAdmissiblePinnacleSet
        ((mem_admissiblePinnacleSets_iff_admissible hn).mp hS).1 _ hm; omega
    by_cases hr0 : r.val = 0
    · rwa [← show r = ⟨0, hn⟩ from Fin.ext hr0]
    · have hlt := (rightCanonicalPerm_mono_same_side hn hS
        (Fin.lt_def.mpr (Nat.pos_of_ne_zero hr0))).2 h0_nS hr_nS
      rw [Fin.lt_def, hr_val] at hlt; simp at hlt
  have hstep2 : ∀ (j : ℕ) (hj2 : j + 2 ≤ 2 * ((n - 1) / 2)),
      π ⟨j, by omega⟩ < π ⟨j + 2, by omega⟩ := fun j hj2 ↦ by
    let i₀ : Fin n := ⟨j, by omega⟩; let i₁ : Fin n := ⟨j + 1, by omega⟩
    let i₂ : Fin n := ⟨j + 2, by omega⟩
    by_cases h0S : (π i₀).val + 1 ∈ S <;> by_cases h2S : (π i₂).val + 1 ∈ S
    · exact (rightCanonicalPerm_mono_same_side hn hS
        (by rw [Fin.lt_def]; dsimp [i₀, i₂]; omega)).1 h0S h2S
    · obtain ⟨_, _, h1notS, _, _⟩ := mem_S_step_of_rightCanonicalPerm hn hS i₀ h0S
      set k := n - 2 - j
      have hk_ge : (if n % 2 = 0 then 2 else 1) ≤ k := by split_ifs <;> omega
      have hstep_i1 : (π i₁).val + 1 = rightCanonicalStep n S (rightCanonicalSuffix n S k) := by
        rw [rightCanonicalPerm_def, getElem_eq_headD_rightCanonicalSuffix,
          show n - i₁.val = k + 1 by dsimp [i₁]; omega]; rfl
      have hw_head : (rightCanonicalSuffix n S k).headD 0 = (π i₂).val + 1 := by
        rw [rightCanonicalPerm_def, getElem_eq_headD_rightCanonicalSuffix,
          show n - i₂.val = k by dsimp [i₂]; omega]
      have hdrop : (rightCanonicalSuffix n S n).drop (j + 2) = rightCanonicalSuffix n S k := by
        simpa only [show n - (j + 2) = k by omega] using
          drop_rightCanonicalSuffix n S n (j + 2) (by omega)
      have hi0_mem : (π i₀).val + 1 ∈ S \ (rightCanonicalSuffix n S k).toFinset := by
        refine Finset.mem_sdiff.mpr ⟨h0S, ?_⟩
        rw [rightCanonicalPerm_def, ← hdrop, List.mem_toFinset]; intro hm
        obtain ⟨r, _, heq⟩ := List.mem_iff_getElem.mp hm; rw [List.getElem_drop] at heq
        have hinj := (rightCanonicalSuffix_full_perm hn hS).1.getElem_inj_iff.mp heq
        dsimp [i₀] at hinj; omega
      have hnot_lt : ¬ ((rightCanonicalSuffix n S k).headD 0 <
          (S \ (rightCanonicalSuffix n S k).toFinset).sup id) := fun hlt ↦ by
        have hc : (if n % 2 = 0 then 2 ≤ (rightCanonicalSuffix n S k).length
            else 1 ≤ (rightCanonicalSuffix n S k).length) ∧
            (rightCanonicalSuffix n S k).headD 0 ∉ S ∧
            (rightCanonicalSuffix n S k).headD 0 <
              (S \ (rightCanonicalSuffix n S k).toFinset).sup id :=
          ⟨by rw [length_rightCanonicalSuffix]; split_ifs at hk_ge ⊢ <;> omega, hw_head ▸ h2S, hlt⟩
        dsimp only [rightCanonicalStep] at hstep_i1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, sup_id_eq_max' ⟨_, hi0_mem⟩] at hstep_i1
        exact h1notS (hstep_i1 ▸ Finset.sdiff_subset (Finset.max'_mem _ ⟨_, hi0_mem⟩))
      have hle_val : (π i₀).val + 1 ≤ (π i₂).val + 1 :=
        (Finset.le_sup (f := id) hi0_mem).trans (hw_head ▸ le_of_not_gt hnot_lt)
      have hne_val : (π i₀).val + 1 ≠ (π i₂).val + 1 := fun heq ↦ h2S (heq ▸ h0S)
      dsimp only [i₀, i₂] at hle_val hne_val; rw [Fin.lt_def]; omega
    · exact lt_trans (lt_succ_of_not_mem_rightCanonicalPerm hn hS i₀ (by dsimp [i₀]; omega) h0S)
        ((Equiv.Perm.isPeakAt_iff π i₂).mp
          ((isPeakAt_rightCanonicalPerm_iff hn hS i₂).mpr h2S)).2.2.1
    · exact (rightCanonicalPerm_mono_same_side hn hS
        (by rw [Fin.lt_def]; dsimp [i₀, i₂]; omega)).2 h0S h2S
  have hchain : ∀ d k : ℕ, (hk : k + 2 * (d + 1) ≤ 2 * ((n - 1) / 2)) →
      π ⟨k, by omega⟩ < π ⟨k + 2 * (d + 1), by omega⟩ := fun d ↦ by
    induction d with
    | zero => exact hstep2
    | succ d ih => exact fun k hk ↦ lt_trans (ih k (by omega)) (hstep2 _ (by omega))
  have hpair : ∀ i j : Fin n, i < j → j.val ≤ 2 * ((n - 1) / 2) → i.val % 2 = j.val % 2 →
      π i < π j := fun i j hij hj_le hpar ↦ by
    have : i.val < j.val := hij; let d := (j.val - i.val) / 2 - 1
    rw [show j = ⟨i.val + 2 * (d + 1), by omega⟩ from Fin.ext (by dsimp [d]; omega)]
    exact hchain d i.val (by dsimp [d]; omega)
  rw [isInterleavedPerm_iff_strictMono]
  refine ⟨fun _ ↦ h0_val, fun i j hij hi hj ↦ hpair i j hij (by omega) (by omega),
    fun i j hij hi hj ↦ ?_⟩
  have : i.val < j.val := hij
  by_cases hj_le : j.val ≤ 2 * ((n - 1) / 2)
  · exact hpair i j hij hj_le (by omega)
  · have hneven : n % 2 = 0 ∧ j.val = n - 1 ∧ 2 ≤ n := ⟨by omega, by omega, by omega⟩
    have hj_notS : (π j).val + 1 ∉ S := fun hm ↦ by
      obtain ⟨_, hr, _⟩ := mem_S_step_of_rightCanonicalPerm hn hS j hm; omega
    have hn2_notS : (π ⟨n - 2, by omega⟩).val + 1 ∉ S := fun hm ↦ by
      rw [rightCanonicalPerm_def, getElem_eq_headD_rightCanonicalSuffix,
        show n - (n - 2) = 2 by omega] at hm
      have hk₀_lt := (((rightCanonicalSuffix_spec hn hS 2 (by omega)).2.2.2.2.2.2.2
        (by omega)).1 hm).1
      simp [hneven.1] at hk₀_lt
    have htail : π ⟨n - 2, by omega⟩ < π j :=
      (rightCanonicalPerm_mono_same_side hn hS (by rw [Fin.lt_def]; dsimp; omega)).2
        hn2_notS hj_notS
    exact if hi_eq : i.val = n - 2 then (show i = ⟨n - 2, by omega⟩ from Fin.ext hi_eq) ▸ htail
      else lt_trans (hpair i ⟨n - 2, by omega⟩ (by rw [Fin.lt_def]; dsimp; omega)
        (by dsimp; omega) (by dsimp; omega)) htail

/-- A permutation `π : Equiv.Perm (Fin n)` is right canonical if `n = 0` or `π` equals
`rightCanonicalPerm hn S hS` for some `S ∈ admissiblePinnacleSets n`. -/
def IsRightCanonicalPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  n = 0 ∨ ∃ (hn : 1 ≤ n) (S : Finset ℕ) (hS : S ∈ admissiblePinnacleSets n),
    rightCanonicalPerm hn S hS = π

theorem isRightCanonicalPerm_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsRightCanonicalPerm π ↔
      n = 0 ∨ ∃ (hn : 1 ≤ n) (S : Finset ℕ) (hS : S ∈ admissiblePinnacleSets n),
        rightCanonicalPerm hn S hS = π := Iff.rfl

/-- For `1 ≤ n`, `π : Equiv.Perm (Fin n)` is right canonical iff `π` equals the right canonical
permutation of `pinnacleSet π`. -/
theorem isRightCanonicalPerm_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    IsRightCanonicalPerm π ↔
      rightCanonicalPerm hn (pinnacleSet π) (mem_admissiblePinnacleSets_iff.mpr ⟨π, rfl⟩) = π := by
  rw [isRightCanonicalPerm_def]
  refine ⟨fun h ↦ h.elim (fun _ ↦ by omega) fun ⟨_, S, hS, hπ⟩ ↦ ?_,
    fun h ↦ Or.inr ⟨hn, pinnacleSet π, mem_admissiblePinnacleSets_iff.mpr ⟨π, rfl⟩, h⟩⟩
  subst hπ; generalize_proofs hmem; revert hmem
  rw [pinnacleSet_rightCanonicalPerm hn S hS]; intro _; rfl

/-- A right canonical permutation `π` (`1 ≤ n`) with `pinnacleSet π = S` equals
`rightCanonicalPerm hn S hS`. -/
theorem rightCanonicalPerm_eq_of_pinnacleSet_eq {n : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : IsRightCanonicalPerm π) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) (hpin : pinnacleSet π = S) :
    rightCanonicalPerm hn S hS = π := by
  subst hpin; exact (isRightCanonicalPerm_iff_of_one_le hn π).mp hπ

/-- Computable decidability of `IsRightCanonicalPerm`. -/
instance instDecidableIsRightCanonicalPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (IsRightCanonicalPerm π) :=
  if hn : 1 ≤ n then decidable_of_iff _ (isRightCanonicalPerm_iff_of_one_le hn π).symm
  else isTrue (Or.inl (by omega))

/-- The finset `\mathcal{C}_n` of right canonical permutations in `Equiv.Perm (Fin n)`. -/
def rightCanonicalPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter IsRightCanonicalPerm

theorem rightCanonicalPerms_def (n : ℕ) :
    rightCanonicalPerms n = Finset.univ.filter IsRightCanonicalPerm := rfl

@[simp, grind =] theorem mem_rightCanonicalPerms_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ rightCanonicalPerms n ↔ IsRightCanonicalPerm π := by simp [rightCanonicalPerms_def]

/-- Canonical equivalence between `\mathcal{A}_n` and `\mathcal{C}_n` for `1 ≤ n`. -/
def admissiblePinnacleSetsEquivRightCanonicalPerms {n : ℕ} (hn : 1 ≤ n) :
    admissiblePinnacleSets n ≃ rightCanonicalPerms n where
  toFun S := ⟨rightCanonicalPerm hn S.1 S.2,
    mem_rightCanonicalPerms_iff.mpr (Or.inr ⟨hn, S.1, S.2, rfl⟩)⟩
  invFun π := ⟨pinnacleSet π.1, mem_admissiblePinnacleSets_iff.mpr ⟨π.1, rfl⟩⟩
  left_inv S := Subtype.ext (pinnacleSet_rightCanonicalPerm hn S.1 S.2)
  right_inv π := Subtype.ext
    ((isRightCanonicalPerm_iff_of_one_le hn π.1).mp (mem_rightCanonicalPerms_iff.mp π.2))

@[simp, grind =] theorem val_admissiblePinnacleSetsEquivRightCanonicalPerms_apply
    {n : ℕ} (hn : 1 ≤ n) (S : admissiblePinnacleSets n) :
    (admissiblePinnacleSetsEquivRightCanonicalPerms hn S).1 = rightCanonicalPerm hn S.1 S.2 := rfl

@[simp, grind =] theorem val_admissiblePinnacleSetsEquivRightCanonicalPerms_symm_apply
    {n : ℕ} (hn : 1 ≤ n) (π : rightCanonicalPerms n) :
    ((admissiblePinnacleSetsEquivRightCanonicalPerms hn).symm π).1 = pinnacleSet π.1 := rfl

/-- For every `n : ℕ`, `|\mathcal{C}_n| = |\mathcal{A}_n|`. -/
theorem card_rightCanonicalPerms (n : ℕ) :
    (rightCanonicalPerms n).card = (admissiblePinnacleSets n).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hrc0 : rightCanonicalPerms 0 = {1} := by
      ext π; simp [isRightCanonicalPerm_def, Subsingleton.elim π 1]
    have hadm0 : admissiblePinnacleSets 0 = {∅} := by
      ext S; simp [mem_admissiblePinnacleSets_iff, Subsingleton.elim _ (1 : Equiv.Perm (Fin 0)),
        eq_comm]
    simp [hrc0, hadm0]
  · simpa only [Fintype.card_coe] using
      (Fintype.card_congr (admissiblePinnacleSetsEquivRightCanonicalPerms hn)).symm

end RightCanonicalPermutations

end Papers.arxiv_2105_10388
