module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Lihong Yang, Yunwei
   Huang, Xue Zhu, "Quasi-Stirling Permutations on Multisets", arXiv:2106.04348,
   https://arxiv.org/abs/2106.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04348.Defs
public import Papers.arxiv_2106_04348.PathCycle

import Mathlib.Data.List.DropRight

/-!
# Excedance-Ascent Identity and Path-Cycle Bijections $\chi$ and $\delta$

Equation (3.1) (``), Lemma 3.1 (``), Lemma 3.2 (``), and the
Section 3 worked example connecting quasi-Stirling permutations on $\{1, \dots, n - 1, n^m\}$ and
$\{1^m, 2, \dots, n\}$ with partial permutations $\mathcal{J}_{n+m-1, m}$, formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_04348.exc_eq_sum_asc_sub_one`: Equation (3.1) (``), relating
  $\mathrm{exc}(\sigma)$ to $\sum (\mathrm{asc}(P_i) - 1) + \sum (\mathrm{asc}(C_j) - 1)$ for
  any standard disjoint path and cycle decomposition of $\sigma \in \mathcal{J}_{n+m-1, m}$.
* `Papers.arxiv_2106_04348.chiEquiv`,
  `Papers.arxiv_2106_04348.asc_eq_exc_chiEquiv_add_one`: Lemma 3.1 (``), the
  bijection $\chi : \overline{\mathcal{Q}}_{\{1, \dots, n-1, n^m\}} \simeq \mathcal{J}_{n+m-1, m}$
  via standard path-cycle notation satisfying $\mathrm{asc}(\pi) = \mathrm{exc}(\chi(\pi)) + 1$.
* `Papers.arxiv_2106_04348.chiEquiv_workedExample`: the Section 3 worked example ($n = 9, m = 3$,
  $\pi = 46995289173$, $\sigma = 7816293(11)$, $\mathrm{exc}(\sigma) = 5$, $\mathrm{asc}(\pi) = 6$).
* `Papers.arxiv_2106_04348.deltaEquiv`,
  `Papers.arxiv_2106_04348.des_eq_exc_deltaEquiv_add_one`,
  `Papers.arxiv_2106_04348.deltaFilterEquiv`: Lemma 3.2 (``), the bijection
  $\delta : \overline{\mathcal{Q}}_{\{1^m, 2, \dots, n\}} \simeq \mathcal{J}_{n+m-1, m}$
  satisfying $\mathrm{des}(\pi) = \mathrm{exc}(\delta(\pi)) + 1$, and its restriction to fixed
  descent / excedance slices.

## Source correspondence

* `stirling-bi-arxiv.tex` (`arXiv:2106.04348`, Section 3,
  lines 421–455): Equation ``, Lemma ``, Lemma ``, and the
  line 418/425/441 worked example.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_04348

/-! ### Part 1: Equation (3.1) (``) -/

private theorem asc_sub_one_eq_card_internal :
    ∀ {l : List ℕ}, l ≠ [] → (∀ x ∈ l, 0 < x) →
      asc l - 1 = (Finset.univ.filter fun i : Fin (l.length - 1) ↦
        l[i.val]'(by have := i.isLt; omega) < l[i.val + 1]'(by have := i.isLt; omega)).card := by
  intro l hne hpos; cases l with
  | nil => exact absurd rfl hne
  | cons a xs =>
    induction xs generalizing a with
    | nil => rw [asc_singleton (hpos a List.mem_cons_self)]; simp
    | cons b ys ih =>
      have ha : 0 < a := hpos a List.mem_cons_self
      have hbs : ∀ x ∈ b :: ys, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
      have hb1 : 1 ≤ asc (b :: ys) := one_le_asc_of_ne_nil (List.cons_ne_nil b ys) hbs
      have hcons := asc_cons_of_ne_nil ha (List.cons_ne_nil b ys) hbs
      have ih' := ih b (List.cons_ne_nil b ys) hbs; rw [hcons, wordFirst_cons]
      let f : Fin (ys.length + 1) → ℕ := fun i ↦
        if (a :: b :: ys)[i.val]'(by have := i.isLt; simp only [List.length_cons]; omega) <
            (a :: b :: ys)[i.val + 1]'(by have := i.isLt; simp only [List.length_cons]; omega)
        then 1 else 0
      have hsum : (Finset.univ.filter fun i : Fin ((a :: b :: ys).length - 1) ↦
          (a :: b :: ys)[i.val]'(by have := i.isLt; omega) <
            (a :: b :: ys)[i.val + 1]'(by have := i.isLt; omega)).card =
          ∑ i : Fin (ys.length + 1), f i := by rw [Finset.card_filter]; simp [f]
      rw [hsum, Fin.sum_univ_succ]
      have h0 : f 0 = if a < b then 1 else 0 := rfl
      have hs : (∑ i : Fin ys.length, f i.succ) =
          (Finset.univ.filter fun i : Fin ((b :: ys).length - 1) ↦
            (b :: ys)[i.val]'(by have := i.isLt; omega) <
              (b :: ys)[i.val + 1]'(by have := i.isLt; omega)).card := by
        rw [Finset.card_filter]; simp [f]
      rw [h0, hs, ← ih']; omega

/-- For any standard disjoint path and cycle decomposition $\sigma = P_1 \dots P_s C_1 \dots C_t$
of a partial permutation $\sigma \in \mathcal{J}_{n+m-1, m}$ ($n \ge 1$),
$\mathrm{exc}(\sigma) = \sum_{i=1}^s (\mathrm{asc}(P_i) - 1) +
\sum_{j=1}^t (\mathrm{asc}(C_j) - 1)$. -/
theorem exc_eq_sum_asc_sub_one {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m)
    {d : PathCycleDecomp n m σ} (hd : d.IsStandard) :
    exc σ = (d.paths.map fun p ↦ asc p - 1).sum + (d.cycles.map fun c ↦ asc c - 1).sum := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_len : σ.length = n - 1 := by omega
  have hrange := pathCycleDecomp_mem_range d
  have hd_std := (PathCycleDecomp.isStandard_def d).mp hd
  rw [exc_def]
  have hpath_excs : ∀ p ∈ d.paths,
      ((Finset.univ.filter fun i : Fin σ.length ↦ i.val + 1 ∈ p ∧ i.val + 1 < σ[i]).card) =
        asc p - 1 := by
    intro p hp; have hp_prop := (isPathOf_def _ _ _).mp (d.isPath p hp)
    rw [asc_sub_one_eq_card_internal hp_prop.1 (fun x hx ↦ (hrange.1 p hp x hx).1)]
    have hidx_lt_sub : ∀ {i : Fin σ.length}, i.val + 1 ∈ p →
        p.idxOf (i.val + 1) + 1 < p.length := by
      intro i hi; let idx := p.idxOf (i.val + 1)
      have hidx_lt : idx < p.length := List.idxOf_lt_length_of_mem hi
      have hjp : p[idx] = i.val + 1 := List.getElem_idxOf hidx_lt
      by_contra hnot; have hlast : idx = p.length - 1 := by omega
      have hw : p[idx] = wordLast p := by rw [← list_getElem_wordLast_eq hp_prop.1]; congr 1
      have := hp_prop.2.2.2; omega
    refine Finset.card_bij (fun i hi ↦ ⟨p.idxOf (i.val + 1),
        by have := hidx_lt_sub (Finset.mem_filter.mp hi).2.1; omega⟩)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      set idx := p.idxOf (i.val + 1)
      have hidx_lt1 : idx + 1 < p.length := hidx_lt_sub hi.1
      have hidx_eq : p[idx]'(by omega) = i.val + 1 := List.getElem_idxOf (by omega)
      have hstep := hp_prop.2.2.1 idx hidx_lt1; have hnext := hstep.2.2 ⟨hstep.1, hstep.2.1⟩
      have hσ_eq : σ[i.val] = p[idx + 1] := by
        have hi_idx : p[idx]'(by omega) - 1 = i.val := by omega
        calc σ[i.val] = σ[p[idx] - 1]'(by omega) := by congr 1; exact hi_idx.symm
          _ = p[idx + 1] := hnext
      have hlt_p : i.val + 1 < σ[i.val] := hi.2; rw [hσ_eq, ← hidx_eq] at hlt_p; exact hlt_p
    · have hmem1 : i₁.val + 1 ∈ p := (Finset.mem_filter.mp hi₁).2.1
      have hmem2 : i₂.val + 1 ∈ p := (Finset.mem_filter.mp hi₂).2.1
      have h1 : p[p.idxOf (i₁.val + 1)]'(List.idxOf_lt_length_of_mem hmem1) = i₁.val + 1 :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem1)
      have h2 : p[p.idxOf (i₂.val + 1)]'(List.idxOf_lt_length_of_mem hmem2) = i₂.val + 1 :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem2)
      have hv : p.idxOf (i₁.val + 1) = p.idxOf (i₂.val + 1) := congrArg Fin.val heq
      have h1' : p[p.idxOf (i₂.val + 1)]'(List.idxOf_lt_length_of_mem hmem2) = i₁.val + 1 := by
        rw [← h1]; congr 1; exact hv.symm
      exact Fin.ext (by omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hj_lt : j.val + 1 < p.length := by have := j.isLt; omega
      have hstep := hp_prop.2.2.1 j.val hj_lt
      let i : Fin σ.length := ⟨p[j.val] - 1, by have := hstep.1; have := hstep.2.1; omega⟩
      have hpi : i.val + 1 = p[j.val] := by dsimp [i]; have := hstep.1; omega
      refine ⟨i, ⟨hpi ▸ List.getElem_mem (by omega), ?_⟩, ?_⟩
      · have hnext := hstep.2.2 ⟨hstep.1, hstep.2.1⟩
        change i.val + 1 < σ[i.val]
        have hσ_eq : σ[i.val] = p[j.val + 1] := hnext
        rw [hσ_eq, hpi]; exact hj
      · ext; dsimp; rw [hpi, hp_prop.2.1.idxOf_getElem]
  have hcyc_excs : ∀ c ∈ d.cycles,
      ((Finset.univ.filter fun i : Fin σ.length ↦ i.val + 1 ∈ c ∧ i.val + 1 < σ[i]).card) =
        asc c - 1 := by
    intro c hc; have hc_prop := (isCycleOf_def _ _).mp (d.isCycle c hc)
    rw [asc_sub_one_eq_card_internal hc_prop.1 (fun x hx ↦ (hrange.2 c hc x hx).1)]
    have hidx_lt_sub : ∀ {i : Fin σ.length}, i.val + 1 ∈ c → i.val + 1 < σ[i] →
        c.idxOf (i.val + 1) + 1 < c.length := by
      intro i hmem hlt; let idx := c.idxOf (i.val + 1)
      have hidx_lt : idx < c.length := List.idxOf_lt_length_of_mem hmem
      by_contra hnot; have hlast : idx + 1 = c.length := by omega
      have hcj : c[idx] = i.val + 1 := List.getElem_idxOf hidx_lt
      have hstep := hc_prop.2.2.2 ⟨idx, hidx_lt⟩ (hc_prop.2.2.1 _ (List.getElem_mem hidx_lt))
      have hmod : (idx + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
      simp only [hmod] at hstep
      have h0 : c[0]'(List.length_pos_of_ne_nil hc_prop.1) = wordFirst c := by
        cases c with
        | nil => exact absurd rfl hc_prop.1
        | cons a _ => exact (wordFirst_cons a _).symm
      rw [h0] at hstep
      have hmin : wordFirst c ≤ c[idx] := hd_std.2.1 c hc _ (List.getElem_mem hidx_lt)
      have hi_idx : c[idx] - 1 = i.val := by omega
      have hσ_eq : σ[i.val] = wordFirst c := by
        calc σ[i.val] = σ[c[idx] - 1]'(by omega) := by congr 1; exact hi_idx.symm
          _ = wordFirst c := hstep
      have hlt' : i.val + 1 < σ[i.val] := hlt; rw [hσ_eq, ← hcj] at hlt'; omega
    refine Finset.card_bij (fun i hi ↦ ⟨c.idxOf (i.val + 1),
        by have h := Finset.mem_filter.mp hi; have := hidx_lt_sub h.2.1 h.2.2; omega⟩)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      set idx := c.idxOf (i.val + 1)
      have hidx_lt1 : idx + 1 < c.length := hidx_lt_sub hi.1 hi.2
      have hidx_eq : c[idx]'(by omega) = i.val + 1 := List.getElem_idxOf (by omega)
      have hstep := hc_prop.2.2.2 ⟨idx, by omega⟩ (hc_prop.2.2.1 _ (List.getElem_mem (by omega)))
      have hmod : (idx + 1) % c.length = idx + 1 := Nat.mod_eq_of_lt hidx_lt1
      simp only [hmod] at hstep
      have hi_idx : c[idx]'(by omega) - 1 = i.val := by omega
      have hσ_eq : σ[i.val] = c[idx + 1] := by
        calc σ[i.val] = σ[c[idx] - 1]'(by omega) := by congr 1; exact hi_idx.symm
          _ = c[idx + 1] := hstep
      have hlt_c : i.val + 1 < σ[i.val] := hi.2; rw [hσ_eq, ← hidx_eq] at hlt_c; exact hlt_c
    · have hmem1 : i₁.val + 1 ∈ c := (Finset.mem_filter.mp hi₁).2.1
      have hmem2 : i₂.val + 1 ∈ c := (Finset.mem_filter.mp hi₂).2.1
      have h1 : c[c.idxOf (i₁.val + 1)]'(List.idxOf_lt_length_of_mem hmem1) = i₁.val + 1 :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem1)
      have h2 : c[c.idxOf (i₂.val + 1)]'(List.idxOf_lt_length_of_mem hmem2) = i₂.val + 1 :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem2)
      have hv : c.idxOf (i₁.val + 1) = c.idxOf (i₂.val + 1) := congrArg Fin.val heq
      have h1' : c[c.idxOf (i₂.val + 1)]'(List.idxOf_lt_length_of_mem hmem2) = i₁.val + 1 := by
        rw [← h1]; congr 1; exact hv.symm
      exact Fin.ext (by omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hj_lt : j.val + 1 < c.length := by have := j.isLt; omega
      have hbd := hc_prop.2.2.1 c[j.val] (List.getElem_mem (by omega))
      let i : Fin σ.length := ⟨c[j.val] - 1, by have := hbd.1; have := hbd.2; omega⟩
      have hci : i.val + 1 = c[j.val] := by dsimp [i]; have := hbd.1; omega
      refine ⟨i, ⟨hci ▸ List.getElem_mem (by omega), ?_⟩, ?_⟩
      · have hstep := hc_prop.2.2.2 ⟨j.val, by omega⟩ hbd
        have hmod : (j.val + 1) % c.length = j.val + 1 := Nat.mod_eq_of_lt hj_lt
        simp only [hmod] at hstep
        change i.val + 1 < σ[i.val]
        have hσ_eq : σ[i.val] = c[j.val + 1] := hstep
        rw [hσ_eq, hci]; exact hj
      · ext; dsimp; rw [hci, hc_prop.2.1.idxOf_getElem]
  have hpw := pathCycleDecomp_nodup_and_disjoint d
  have hsum_paths : ∀ (ps : List (List ℕ)), ps.Pairwise List.Disjoint →
      (ps.map fun p ↦ (Finset.univ.filter fun i : Fin σ.length ↦
          i.val + 1 ∈ p ∧ i.val + 1 < σ[i]).card).sum =
        (Finset.univ.filter fun i : Fin σ.length ↦
          (∃ p ∈ ps, i.val + 1 ∈ p) ∧ i.val + 1 < σ[i]).card := by
    intro ps hps_pw; induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.pairwise_cons] at hps_pw
      simp only [List.map_cons, List.sum_cons, ih hps_pw.2]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_cons, exists_eq_or_imp]; tauto
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        rcases hi2.1 with ⟨p', hp', hmem'⟩; exact hps_pw.1 p' hp' hi1.1 hmem'
  have hdisj_pc : Disjoint
      (Finset.univ.filter fun i : Fin σ.length ↦
        (∃ p ∈ d.paths, i.val + 1 ∈ p) ∧ i.val + 1 < σ[i])
      (Finset.univ.filter fun i : Fin σ.length ↦
        (∃ c ∈ d.cycles, i.val + 1 ∈ c) ∧ i.val + 1 < σ[i]) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    obtain ⟨p, hp, hxp⟩ := hi1.1; obtain ⟨c, hc, hxc⟩ := hi2.1; exact hpw.2.2 p hp c hc hxp hxc
  have hp_map_eq : (d.paths.map fun p ↦ asc p - 1) =
      d.paths.map fun p ↦
        (Finset.univ.filter fun i : Fin σ.length ↦ i.val + 1 ∈ p ∧ i.val + 1 < σ[i]).card :=
    List.map_congr_left fun p hp ↦ (hpath_excs p hp).symm
  have hc_map_eq : (d.cycles.map fun c ↦ asc c - 1) =
      d.cycles.map fun c ↦
        (Finset.univ.filter fun i : Fin σ.length ↦ i.val + 1 ∈ c ∧ i.val + 1 < σ[i]).card :=
    List.map_congr_left fun c hc ↦ (hcyc_excs c hc).symm
  rw [hp_map_eq, hc_map_eq, hsum_paths d.paths hpw.1, hsum_paths d.cycles hpw.2.1,
    ← Finset.card_union_of_disjoint hdisj_pc]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi_mem : i.val + 1 ∈ (Multiset.ofList (d.paths.map Multiset.ofList)).sum +
      (Multiset.ofList (d.cycles.map Multiset.ofList)).sum := by
    rw [d.partition, Finset.mem_val, Finset.mem_Icc]; omega
  rw [Multiset.mem_add, mem_sum_map_ofList, mem_sum_map_ofList] at hi_mem
  constructor
  · intro hlt; rcases hi_mem with hp | hc <;> [exact Or.inl ⟨hp, hlt⟩; exact Or.inr ⟨hc, hlt⟩]
  · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> exact hlt

/-! ### Part 2: Left-to-right minimum splitting for cycles -/

private theorem takeWhile_eq_self_of_forall {p : ℕ → Bool} :
    ∀ {l : List ℕ}, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.takeWhile, h x List.mem_cons_self,
      takeWhile_eq_self_of_forall fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

private theorem dropWhile_eq_nil_of_forall {p : ℕ → Bool} :
    ∀ {l : List ℕ}, (∀ x ∈ l, p x = true) → l.dropWhile p = []
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.dropWhile, h x List.mem_cons_self,
      dropWhile_eq_nil_of_forall fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

private theorem takeWhile_append_cons_of_forall {p : ℕ → Bool} {b : ℕ} (hb : p b = false)
    (rest : List ℕ) :
    ∀ {r : List ℕ}, (∀ x ∈ r, p x = true) → (r ++ b :: rest).takeWhile p = r
  | [], _ => by simp [hb]
  | x :: xs, h => by
    simp [h x List.mem_cons_self,
      takeWhile_append_cons_of_forall hb rest fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

private theorem dropWhile_append_cons_of_forall {p : ℕ → Bool} {b : ℕ} (hb : p b = false)
    (rest : List ℕ) :
    ∀ {r : List ℕ}, (∀ x ∈ r, p x = true) → (r ++ b :: rest).dropWhile p = b :: rest
  | [], _ => by simp [hb]
  | x :: xs, h => by
    simp [h x List.mem_cons_self,
      dropWhile_append_cons_of_forall hb rest fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

private theorem mem_takeWhile_imp {p : ℕ → Bool} :
    ∀ {l : List ℕ} {x : ℕ}, x ∈ l.takeWhile p → p x = true
  | [], _, hx => by simp at hx
  | a :: xs, x, hx => by
    simp only [List.takeWhile] at hx
    cases hpa : p a with
    | false => simp [hpa] at hx
    | true =>
      simp only [hpa, List.mem_cons] at hx
      rcases hx with rfl | hxs
      · exact hpa
      · exact mem_takeWhile_imp hxs

private theorem head_dropWhile_false {p : ℕ → Bool} :
    ∀ {l : List ℕ} {y : ℕ} {ys : List ℕ}, l.dropWhile p = y :: ys → p y = false
  | [], _, _, h => by simp at h
  | a :: xs, y, ys, h => by
    simp only [List.dropWhile] at h
    cases hpa : p a with
    | false =>
      simp only [hpa, List.cons.injEq] at h
      exact h.1 ▸ hpa
    | true =>
      simp only [hpa] at h
      exact head_dropWhile_false h

private theorem length_dropWhile_le {p : ℕ → Bool} :
    ∀ (l : List ℕ), (l.dropWhile p).length ≤ l.length
  | [] => le_rfl
  | a :: xs => by
    simp only [List.dropWhile]
    cases p a with
    | false => exact le_rfl
    | true => exact Nat.le_succ_of_le (length_dropWhile_le xs)

/-- Splits a word before each strict left-to-right minimum into nonempty blocks, each beginning
with its minimum element and ordered by strictly decreasing first element. -/
private def splitLTRMin : List ℕ → List (List ℕ)
  | [] => []
  | a :: xs =>
    (a :: xs.takeWhile fun x ↦ decide (a ≤ x)) ::
      splitLTRMin (xs.dropWhile fun x ↦ decide (a ≤ x))
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (length_dropWhile_le xs)

private theorem splitLTRMin_nil : splitLTRMin [] = [] := by
  unfold splitLTRMin; rfl

private theorem splitLTRMin_flatten (l : List ℕ) : (splitLTRMin l).flatten = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    cases l with
    | nil => rw [splitLTRMin_nil]; rfl
    | cons a xs =>
      unfold splitLTRMin
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq, true_and]
      have hlen : (xs.dropWhile fun x ↦ decide (a ≤ x)).length < k := by
        rw [← hn]; exact Nat.lt_succ_of_le (length_dropWhile_le xs)
      rw [ih _ hlen _ rfl]
      exact List.takeWhile_append_dropWhile

private theorem splitLTRMin_spec (l : List ℕ) :
    (∀ c ∈ splitLTRMin l, c ≠ []) ∧
      (∀ c ∈ splitLTRMin l, ∀ x ∈ c, wordFirst c ≤ x) ∧
      ((splitLTRMin l).map wordFirst).SortedGT ∧
      (∀ a ∈ (splitLTRMin l).map wordFirst, l ≠ [] → a ≤ wordFirst l) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    cases l with
    | nil => simp [splitLTRMin_nil, List.sortedGT_nil]
    | cons a xs =>
      unfold splitLTRMin
      set rest := xs.dropWhile fun x ↦ decide (a ≤ x)
      have hlen : rest.length < k := by
        rw [← hn]; exact Nat.lt_succ_of_le (length_dropWhile_le xs)
      obtain ⟨ih_ne, ih_min, ih_gt, ih_le⟩ := ih _ hlen rest rfl
      have hhead_min : ∀ x ∈ a :: xs.takeWhile (fun x ↦ decide (a ≤ x)), a ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact le_rfl
        · exact of_decide_eq_true (mem_takeWhile_imp hxt)
      have hgt_rest : ∀ b ∈ (splitLTRMin rest).map wordFirst, b < a := by
        intro b hb
        cases hrest : rest with
        | nil => simp [hrest, splitLTRMin_nil] at hb
        | cons y ys =>
          have hy_false := head_dropWhile_false hrest
          have hya : y < a := by
            have := of_decide_eq_false hy_false; omega
          have hrest_ne : rest ≠ [] := by rw [hrest]; exact List.cons_ne_nil y ys
          have hby : b ≤ y := by
            have h := ih_le b hb hrest_ne
            rwa [hrest, wordFirst_cons] at h
          omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcr
        · exact List.cons_ne_nil _ _
        · exact ih_ne c hcr
      · intro c hc x hx
        rcases List.mem_cons.mp hc with rfl | hcr
        · rw [wordFirst_cons]; exact hhead_min x hx
        · exact ih_min c hcr x hx
      · simp only [List.map_cons, wordFirst_cons, List.sortedGT_cons]
        exact ⟨fun b hb ↦ hgt_rest b hb, ih_gt⟩
      · intro b hb _
        rw [wordFirst_cons]
        simp only [List.map_cons, wordFirst_cons, List.mem_cons] at hb
        rcases hb with rfl | hbr
        · exact le_rfl
        · exact le_of_lt (hgt_rest b hbr)

private theorem splitLTRMin_flatten_of_standard {cs : List (List ℕ)}
    (hne : ∀ c ∈ cs, c ≠ [])
    (hmin : ∀ c ∈ cs, ∀ x ∈ c, wordFirst c ≤ x)
    (hgt : (cs.map wordFirst).SortedGT) :
    splitLTRMin cs.flatten = cs := by
  induction cs with
  | nil => exact splitLTRMin_nil
  | cons c cs ih =>
    obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil (hne c List.mem_cons_self)
    have hr_ge : ∀ x ∈ r, decide (a ≤ x) = true := fun x hx ↦
      decide_eq_true (by
        have h := hmin (a :: r) List.mem_cons_self x (List.mem_cons_of_mem a hx)
        rwa [wordFirst_cons] at h)
    cases cs with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      unfold splitLTRMin
      rw [takeWhile_eq_self_of_forall hr_ge, dropWhile_eq_nil_of_forall hr_ge, splitLTRMin_nil]
    | cons c₂ cs' =>
      obtain ⟨b, r₂, rfl⟩ := List.exists_cons_of_ne_nil
        (hne c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hba : b < a := by
        simp only [List.map_cons, wordFirst_cons, List.sortedGT_cons] at hgt
        exact hgt.1 b List.mem_cons_self
      have hb_false : decide (a ≤ b) = false := decide_eq_false (by omega)
      have hflat : ((a :: r) :: (b :: r₂) :: cs').flatten =
          a :: (r ++ b :: (r₂ ++ cs'.flatten)) := by simp
      rw [hflat]
      unfold splitLTRMin
      rw [takeWhile_append_cons_of_forall (p := fun x ↦ decide (a ≤ x)) hb_false _ hr_ge,
        dropWhile_append_cons_of_forall (p := fun x ↦ decide (a ≤ x)) hb_false _ hr_ge]
      congr 1
      have hflat2 : b :: (r₂ ++ cs'.flatten) = ((b :: r₂) :: cs').flatten := by simp
      rw [hflat2]
      exact ih
        (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hmin x (List.mem_cons_of_mem _ hx))
        (by rw [List.map_cons, List.sortedGT_cons] at hgt; exact hgt.2)

/-! ### Part 3: Reconstructing a partial permutation from paths and cycles -/

private def pathSucc? (p : List ℕ) (x : ℕ) : Option ℕ :=
  let i := p.idxOf x
  if h : i + 1 < p.length then some (p[i + 1]'h) else none

private def cycleSucc? (c : List ℕ) (x : ℕ) : Option ℕ :=
  if h : c.idxOf x < c.length then
    some (c[(c.idxOf x + 1) % c.length]'(Nat.mod_lt _ (by omega)))
  else none

private def blocksSucc (paths cycles : List (List ℕ)) (x : ℕ) : ℕ :=
  match paths.findSome? (fun p ↦ pathSucc? p x) with
  | some y => y
  | none => (cycles.findSome? (fun c ↦ cycleSucc? c x)).getD 0

private def sigmaOfBlocks (n : ℕ) (paths cycles : List (List ℕ)) : List ℕ :=
  List.ofFn fun i : Fin (n - 1) ↦ blocksSucc paths cycles (i.val + 1)

private theorem findSome?_eq_some_of_forall {α β : Type*} {f : α → Option β} {y : β} :
    ∀ {ls : List α}, (∃ a ∈ ls, f a = some y) → (∀ a ∈ ls, ∀ z, f a = some z → z = y) →
      ls.findSome? f = some y
  | [], ⟨_, ha, _⟩, _ => by cases ha
  | a :: as, hex, hall => by
    simp only [List.findSome?]
    cases hfa : f a with
    | some z => rw [hall a List.mem_cons_self z hfa]
    | none =>
      refine findSome?_eq_some_of_forall ?_ fun b hb ↦ hall b (List.mem_cons_of_mem a hb)
      rcases hex with ⟨b, hb_mem, hfb⟩
      rcases List.mem_cons.mp hb_mem with rfl | hb
      · rw [hfa] at hfb; cases hfb
      · exact ⟨b, hb, hfb⟩

private theorem findSome?_eq_none_of_forall {α β : Type*} {f : α → Option β} :
    ∀ {ls : List α}, (∀ a ∈ ls, f a = none) → ls.findSome? f = none
  | [], _ => rfl
  | a :: as, hall => by
    simp [List.findSome?, hall a List.mem_cons_self,
      findSome?_eq_none_of_forall fun b hb ↦ hall b (List.mem_cons_of_mem a hb)]

private theorem pathSucc?_eq_none_of_not_mem {p : List ℕ} {x : ℕ} (hx : x ∉ p) :
    pathSucc? p x = none := by
  have hge : ¬ p.idxOf x < p.length := mt List.idxOf_lt_length_iff.mp hx
  have hge' : ¬ p.idxOf x + 1 < p.length := by omega
  simp [pathSucc?, hge']

private theorem cycleSucc?_eq_none_of_not_mem {c : List ℕ} {x : ℕ} (hx : x ∉ c) :
    cycleSucc? c x = none := by
  have hge : ¬ c.idxOf x < c.length := mt List.idxOf_lt_length_iff.mp hx
  simp [cycleSucc?, hge]

private theorem pairwise_disjoint_of_ne :
    ∀ {ls : List (List ℕ)} {l₁ l₂ : List ℕ},
      ls.Pairwise List.Disjoint → l₁ ∈ ls → l₂ ∈ ls → l₁ ≠ l₂ → List.Disjoint l₁ l₂
  | [], _, _, _, h₁, _, _ => by cases h₁
  | a :: ls, l₁, l₂, hpw, h₁, h₂, hne => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · exact absurd rfl hne
    · exact hpw.1 l₂ h₂'
    · exact (hpw.1 l₁ h₁').symm
    · exact pairwise_disjoint_of_ne hpw.2 h₁' h₂' hne

private theorem blocksSucc_of_path {paths cycles : List (List ℕ)}
    (hpw : paths.Pairwise List.Disjoint) (hnd : ∀ p ∈ paths, p.Nodup)
    {p : List ℕ} (hp : p ∈ paths) {i : ℕ} (hi : i + 1 < p.length) :
    blocksSucc paths cycles (p[i]'(by omega)) = p[i + 1]'hi := by
  have hidx : p.idxOf (p[i]'(by omega)) = i := (hnd p hp).idxOf_getElem i (by omega)
  have hlt : p.idxOf (p[i]'(by omega)) + 1 < p.length := by omega
  have hps : pathSucc? p (p[i]'(by omega)) = some (p[i + 1]'hi) := by
    unfold pathSucc?
    simp only [hlt, ↓reduceDIte]
    congr 1; congr 1; omega
  have hfind : paths.findSome? (fun q ↦ pathSucc? q (p[i]'(by omega))) = some (p[i + 1]'hi) := by
    refine findSome?_eq_some_of_forall ⟨p, hp, hps⟩ fun q hq z hqz ↦ ?_
    by_cases hqp : q = p
    · subst hqp; exact Option.some.inj (hqz.symm.trans hps)
    · have hnot : p[i]'(by omega) ∉ q := fun hmq ↦
        pairwise_disjoint_of_ne hpw hp hq (Ne.symm hqp) (List.getElem_mem (by omega)) hmq
      rw [pathSucc?_eq_none_of_not_mem hnot] at hqz; cases hqz
  simp [blocksSucc, hfind]

private theorem blocksSucc_of_cycle {paths cycles : List (List ℕ)}
    (hpc : ∀ p ∈ paths, ∀ c ∈ cycles, List.Disjoint p c)
    (hpw : cycles.Pairwise List.Disjoint) (hnd : ∀ c ∈ cycles, c.Nodup)
    {c : List ℕ} (hc : c ∈ cycles) {i : ℕ} (hi : i < c.length) :
    blocksSucc paths cycles (c[i]'hi) = c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) := by
  have hnone : paths.findSome? (fun p ↦ pathSucc? p (c[i]'hi)) = none :=
    findSome?_eq_none_of_forall fun p hp ↦
      pathSucc?_eq_none_of_not_mem fun hmp ↦ hpc p hp c hc hmp (List.getElem_mem hi)
  have hidx : c.idxOf (c[i]'hi) = i := (hnd c hc).idxOf_getElem i hi
  have hlt : c.idxOf (c[i]'hi) < c.length := by omega
  have hcs : cycleSucc? c (c[i]'hi) =
      some (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
    unfold cycleSucc?
    simp only [hlt, ↓reduceDIte]
    congr 1; congr 1; rw [hidx]
  have hfind : cycles.findSome? (fun q ↦ cycleSucc? q (c[i]'hi)) =
      some (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
    refine findSome?_eq_some_of_forall ⟨c, hc, hcs⟩ fun q hq z hqz ↦ ?_
    by_cases hqc : q = c
    · subst hqc; exact Option.some.inj (hqz.symm.trans hcs)
    · have hnot : c[i]'hi ∉ q := fun hmq ↦
        pairwise_disjoint_of_ne hpw hc hq (Ne.symm hqc) (List.getElem_mem hi) hmq
      rw [cycleSucc?_eq_none_of_not_mem hnot] at hqz; cases hqz
  simp [blocksSucc, hnone, hfind]

private theorem eq_of_succ_mod_eq {L a b : ℕ} (ha : a < L) (hb : b < L)
    (h : (a + 1) % L = (b + 1) % L) : a = b := by
  by_cases ha' : a + 1 = L <;> by_cases hb' : b + 1 = L
  · omega
  · have h1 : (a + 1) % L = 0 := by rw [ha', Nat.mod_self]
    have h2 : (b + 1) % L = b + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (a + 1) % L = a + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (b + 1) % L = 0 := by rw [hb', Nat.mod_self]
    omega
  · have h1 : (a + 1) % L = a + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (b + 1) % L = b + 1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem sigmaOfBlocks_mem_and_decomp {n m : ℕ} (hn : 1 ≤ n)
    {paths cycles : List (List ℕ)}
    (hp_ne : ∀ p ∈ paths, p ≠ [])
    (hp_init : ∀ p ∈ paths, ∀ (i : ℕ) (hi : i + 1 < p.length), p[i]'(by omega) < n)
    (hp_last : ∀ p ∈ paths, n ≤ wordLast p)
    (hc_ne : ∀ c ∈ cycles, c ≠ [])
    (hc_lt : ∀ c ∈ cycles, ∀ x ∈ c, x < n)
    (hpart : (Multiset.ofList (paths.map Multiset.ofList)).sum +
      (Multiset.ofList (cycles.map Multiset.ofList)).sum = (Finset.Icc 1 (n + m - 1)).val) :
    sigmaOfBlocks n paths cycles ∈ partialPerms (n + m - 1) m ∧
      ∃ d : PathCycleDecomp n m (sigmaOfBlocks n paths cycles),
        d.paths = paths ∧ d.cycles = cycles := by
  set σ := sigmaOfBlocks n paths cycles
  have hσ_len : σ.length = n - 1 := List.length_ofFn
  have hnd_all : ((Multiset.ofList (paths.map Multiset.ofList)).sum +
      (Multiset.ofList (cycles.map Multiset.ofList)).sum).Nodup := by
    rw [hpart]; exact (Finset.Icc 1 (n + m - 1)).nodup
  rw [Multiset.nodup_add] at hnd_all
  rcases hnd_all with ⟨hp_sum_nd, hc_sum_nd, hpc_disj⟩
  obtain ⟨hp_nd, hp_pw⟩ := nodup_sum_map_ofList_iff.mp hp_sum_nd
  obtain ⟨hc_nd, hc_pw⟩ := nodup_sum_map_ofList_iff.mp hc_sum_nd
  rw [Multiset.disjoint_left] at hpc_disj
  have hpc : ∀ p ∈ paths, ∀ c ∈ cycles, List.Disjoint p c := fun p hp c hc x hxp hxc ↦
    hpc_disj (mem_sum_map_ofList.mpr ⟨p, hp, hxp⟩) (mem_sum_map_ofList.mpr ⟨c, hc, hxc⟩)
  have hrange_p : ∀ p ∈ paths, ∀ x ∈ p, 1 ≤ x ∧ x ≤ n + m - 1 := fun p hp x hxp ↦ by
    have hmem : x ∈ (Finset.Icc 1 (n + m - 1)).val := by
      rw [← hpart]; exact Multiset.mem_add.mpr (Or.inl (mem_sum_map_ofList.mpr ⟨p, hp, hxp⟩))
    exact Finset.mem_Icc.mp (Finset.mem_val.mp hmem)
  have hrange_c : ∀ c ∈ cycles, ∀ x ∈ c, 1 ≤ x ∧ x ≤ n + m - 1 := fun c hc x hxc ↦ by
    have hmem : x ∈ (Finset.Icc 1 (n + m - 1)).val := by
      rw [← hpart]; exact Multiset.mem_add.mpr (Or.inr (mem_sum_map_ofList.mpr ⟨c, hc, hxc⟩))
    exact Finset.mem_Icc.mp (Finset.mem_val.mp hmem)
  have hloc : ∀ (i : ℕ) (hi : i < n - 1),
      (∃ p ∈ paths, ∃ (j : ℕ) (hj : j + 1 < p.length),
          p[j]'(by omega) = i + 1 ∧ σ[i]'(by omega) = p[j + 1]'hj) ∨
        (∃ c ∈ cycles, ∃ (j : ℕ) (hj : j < c.length),
          c[j]'hj = i + 1 ∧
            σ[i]'(by omega) = c[(j + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hmem : i + 1 ∈ (Multiset.ofList (paths.map Multiset.ofList)).sum +
        (Multiset.ofList (cycles.map Multiset.ofList)).sum := by
      rw [hpart, Finset.mem_val, Finset.mem_Icc]; omega
    rcases Multiset.mem_add.mp hmem with hxp | hxc
    · left
      obtain ⟨p, hp, hx_p⟩ := mem_sum_map_ofList.mp hxp
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hx_p
      have hj_lt : j + 1 < p.length := by
        by_contra hnot
        have hlast : j = p.length - 1 := by omega
        have hw : p[j]'hj = wordLast p := by
          rw [← list_getElem_wordLast_eq (hp_ne p hp)]; congr 1
        have := hp_last p hp; omega
      refine ⟨p, hp, j, hj_lt, hj_eq, ?_⟩
      simp only [σ, sigmaOfBlocks, List.getElem_ofFn, ← hj_eq]
      exact blocksSucc_of_path hp_pw hp_nd hp hj_lt
    · right
      obtain ⟨c, hc, hx_c⟩ := mem_sum_map_ofList.mp hxc
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hx_c
      refine ⟨c, hc, j, hj, hj_eq, ?_⟩
      simp only [σ, sigmaOfBlocks, List.getElem_ofFn, ← hj_eq]
      exact blocksSucc_of_cycle hpc hc_pw hc_nd hc hj
  have hσ_range : ∀ y ∈ σ, 1 ≤ y ∧ y ≤ n + m - 1 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rcases hloc i (by omega) with ⟨p, hp, j, hj, _, heq⟩ | ⟨c, hc, j, hj, _, heq⟩
    · rw [heq]; exact hrange_p p hp _ (List.getElem_mem hj)
    · rw [heq]; exact hrange_c c hc _ (List.getElem_mem (Nat.mod_lt _ (by omega)))
  have hσ_nd : σ.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; dsimp only at hab
    suffices a = b by ext; exact this
    rcases hloc a (by omega) with
        ⟨p₁, hp₁, j₁, hj₁, ha_eq, hσa⟩ | ⟨c₁, hc₁, j₁, hj₁, ha_eq, hσa⟩ <;>
      rcases hloc b (by omega) with
        ⟨p₂, hp₂, j₂, hj₂, hb_eq, hσb⟩ | ⟨c₂, hc₂, j₂, hj₂, hb_eq, hσb⟩
    · have hval : p₁[j₁ + 1]'hj₁ = p₂[j₂ + 1]'hj₂ := hσa.symm.trans (hab.trans hσb)
      have hpeq : p₁ = p₂ := by
        by_contra hne
        exact pairwise_disjoint_of_ne hp_pw hp₁ hp₂ hne
          (List.getElem_mem hj₁) (hval ▸ List.getElem_mem hj₂)
      subst hpeq
      have hj_eq : j₁ + 1 = j₂ + 1 := ((hp_nd p₁ hp₁).getElem_inj_iff).mp hval
      have : j₁ = j₂ := by omega
      subst this; omega
    · exfalso
      have hval : p₁[j₁ + 1]'hj₁ = c₂[(j₂ + 1) % c₂.length]'(Nat.mod_lt _ (by omega)) :=
        hσa.symm.trans (hab.trans hσb)
      exact hpc p₁ hp₁ c₂ hc₂ (List.getElem_mem hj₁)
        (hval ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))
    · exfalso
      have hval : c₁[(j₁ + 1) % c₁.length]'(Nat.mod_lt _ (by omega)) = p₂[j₂ + 1]'hj₂ :=
        hσa.symm.trans (hab.trans hσb)
      exact hpc p₂ hp₂ c₁ hc₁ (List.getElem_mem hj₂)
        (hval.symm ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))
    · have hval : c₁[(j₁ + 1) % c₁.length]'(Nat.mod_lt _ (by omega)) =
          c₂[(j₂ + 1) % c₂.length]'(Nat.mod_lt _ (by omega)) :=
        hσa.symm.trans (hab.trans hσb)
      have hceq : c₁ = c₂ := by
        by_contra hne
        exact pairwise_disjoint_of_ne hc_pw hc₁ hc₂ hne
          (List.getElem_mem (Nat.mod_lt _ (by omega)))
          (hval.symm ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))
      subst hceq
      have hmod_eq : (j₁ + 1) % c₁.length = (j₂ + 1) % c₁.length :=
        ((hc_nd c₁ hc₁).getElem_inj_iff).mp hval
      have : j₁ = j₂ := eq_of_succ_mod_eq hj₁ hj₂ hmod_eq
      subst this; omega
  have hσ_mem : σ ∈ partialPerms (n + m - 1) m :=
    (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mpr ⟨by omega, hσ_nd, hσ_range⟩
  have hisPath : ∀ p ∈ paths, IsPathOf n σ p := by
    intro p hp
    rw [isPathOf_def]
    refine ⟨hp_ne p hp, hp_nd p hp, fun i hi ↦ ?_, hp_last p hp⟩
    have hb1 : 1 ≤ p[i]'(by omega) := (hrange_p p hp _ (List.getElem_mem (by omega))).1
    have hb2 : p[i]'(by omega) ≤ σ.length := by have := hp_init p hp i hi; omega
    refine ⟨hb1, hb2, fun _ ↦ ?_⟩
    simp only [σ, sigmaOfBlocks, List.getElem_ofFn]
    have hadd : p[i]'(by omega) - 1 + 1 = p[i]'(by omega) := by omega
    rw [hadd]
    exact blocksSucc_of_path hp_pw hp_nd hp hi
  have hisCycle : ∀ c ∈ cycles, IsCycleOf σ c := by
    intro c hc
    rw [isCycleOf_def]
    have hbd : ∀ a ∈ c, 1 ≤ a ∧ a ≤ σ.length := fun a ha ↦
      ⟨(hrange_c c hc a ha).1, by have := hc_lt c hc a ha; omega⟩
    refine ⟨hc_ne c hc, hc_nd c hc, hbd, fun i hi ↦ ?_⟩
    simp only [σ, sigmaOfBlocks, List.getElem_ofFn]
    have hadd : c[i] - 1 + 1 = c[i] := by omega
    rw [hadd]
    exact blocksSucc_of_cycle hpc hc_pw hc_nd hc i.isLt
  exact ⟨hσ_mem, ⟨paths, cycles, hisPath, hisCycle, hpart⟩, rfl, rfl⟩

private theorem sigmaOfBlocks_eq_self {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m) (d : PathCycleDecomp n m σ) :
    sigmaOfBlocks n d.paths d.cycles = σ := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_len : σ.length = n - 1 := by omega
  have hpw := pathCycleDecomp_nodup_and_disjoint d
  refine List.ext_getElem (by simp [sigmaOfBlocks, hσ_len]) fun i hi1 hi2 ↦ ?_
  simp only [sigmaOfBlocks, List.getElem_ofFn]
  have hi_mem : i + 1 ∈ (Multiset.ofList (d.paths.map Multiset.ofList)).sum +
      (Multiset.ofList (d.cycles.map Multiset.ofList)).sum := by
    rw [d.partition, Finset.mem_val, Finset.mem_Icc]; omega
  rcases Multiset.mem_add.mp hi_mem with hxp | hxc
  · obtain ⟨p, hp, hxp'⟩ := mem_sum_map_ofList.mp hxp
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxp'
    have hp_prop := (isPathOf_def _ _ _).mp (d.isPath p hp)
    have hj_lt : j + 1 < p.length := by
      by_contra hnot
      have hlast : j = p.length - 1 := by omega
      have hw : p[j]'hj = wordLast p := by
        rw [← list_getElem_wordLast_eq hp_prop.1]; congr 1
      have := hp_prop.2.2.2; omega
    rw [← hj_eq, blocksSucc_of_path hpw.1
      (fun q hq ↦ ((isPathOf_def _ _ _).mp (d.isPath q hq)).2.1) hp hj_lt]
    have hstep := hp_prop.2.2.1 j hj_lt
    have hnext := hstep.2.2 ⟨hstep.1, hstep.2.1⟩
    rw [← hnext]; congr 1; omega
  · obtain ⟨c, hc, hxc'⟩ := mem_sum_map_ofList.mp hxc
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxc'
    have hc_prop := (isCycleOf_def _ _).mp (d.isCycle c hc)
    rw [← hj_eq, blocksSucc_of_cycle hpw.2.2 hpw.2.1
      (fun q hq ↦ ((isCycleOf_def _ _).mp (d.isCycle q hq)).2.1) hc hj]
    have hnext := hc_prop.2.2.2 ⟨j, hj⟩ (hc_prop.2.2.1 _ (List.getElem_mem hj))
    change σ[c[j] - 1]'(by omega) = _ at hnext
    rw [← hnext]; congr 1; omega

/-! ### Part 4: Lemma 3.1 (``), the bijection $\chi$ and its ascent-excedance law -/

private def chiPaths (n m : ℕ) (π : List ℕ) : List (List ℕ) :=
  let bs := (disassembleBlocks n π).1
  (List.finRange m).map fun i : Fin m ↦ bs.getD i.val [] ++ [n + i.val]

private def chiCycles (n : ℕ) (π : List ℕ) : List (List ℕ) :=
  splitLTRMin (disassembleBlocks n π).2

private def chiFun (n m : ℕ) (π : List ℕ) : List ℕ :=
  sigmaOfBlocks n (chiPaths n m π) (chiCycles n π)

private noncomputable def chiInvFun {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m) : List ℕ :=
  let d := stdPathCycleDecomp hn hσ
  (d.paths ++ d.cycles).flatten.map fun x ↦ min x n

private theorem count_flatten_eq_sum_map :
    ∀ (ls : List (List ℕ)) (x : ℕ), ls.flatten.count x = (ls.map fun l ↦ l.count x).sum
  | [], _ => rfl
  | l :: ls, x => by
    simp [List.flatten_cons, List.count_append, count_flatten_eq_sum_map ls x]

private theorem multiset_ofList_flatten (ls : List (List ℕ)) :
    (ls.flatten : Multiset ℕ) = (Multiset.ofList (ls.map Multiset.ofList)).sum := by
  ext x
  rw [Multiset.coe_count, multiset_sum_map_ofList_count, count_flatten_eq_sum_map]

private theorem dropLast_append_wordLast :
    ∀ {l : List ℕ}, l ≠ [] → l.dropLast ++ [wordLast l] = l
  | [], h => absurd rfl h
  | [x], _ => by simp [wordLast_singleton]
  | x :: y :: ys, _ => by
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys),
      wordLast_cons_of_ne_nil x (List.cons_ne_nil y ys), List.cons_append,
      dropLast_append_wordLast (List.cons_ne_nil y ys)]

private theorem sum_map_finRange_getD :
    ∀ (bs : List (List ℕ)) (f : List ℕ → ℕ),
      ((List.finRange bs.length).map fun i : Fin bs.length ↦ f (bs.getD i.val [])).sum =
        (bs.map f).sum := by
  intro bs f
  have hmap : ((List.finRange bs.length).map fun i : Fin bs.length ↦ f (bs.getD i.val [])) =
      bs.map f := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  rw [hmap]

private theorem count_flatMap_append_singleton {r x : ℕ} (hxr : x ≠ r) :
    ∀ (bs : List (List ℕ)), (bs.flatMap fun b ↦ b ++ [r]).count x = (bs.map fun b ↦ b.count x).sum
  | [] => rfl
  | b :: bs => by
    simp [List.flatMap_cons, List.count_append, hxr.symm,
      count_flatMap_append_singleton hxr bs]

private theorem sum_map_finRange_count_add (n m x : ℕ) :
    ((List.finRange m).map fun i : Fin m ↦ ([n + i.val] : List ℕ).count x).sum =
      if n ≤ x ∧ x < n + m then 1 else 0 := by
  induction m with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.sum_nil]
    split_ifs <;> omega
  | succ m ih =>
    have hfr : List.finRange (m + 1) =
        ((List.finRange m).map Fin.castSucc) ++ [Fin.last m] := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      by_cases him : i < m
      · simp [List.getElem_append_left, him]
      · have hieq : i = m := by simp at hi1; omega
        rw [List.getElem_append_right (by simp; omega)]
        exact Fin.ext (by simp [hieq])
    rw [hfr, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    have hcomp : ((fun i : Fin (m + 1) ↦ ([n + i.val] : List ℕ).count x) ∘ Fin.castSucc) =
        fun i : Fin m ↦ ([n + i.val] : List ℕ).count x := rfl
    rw [hcomp, ih]
    simp only [Fin.val_last, List.count_singleton, beq_iff_eq]
    split_ifs <;> omega

private theorem chiFun_spec {n m : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ quasiStirlingPerms (upperMultiset n m)) :
    ∃ (hσ : chiFun n m π ∈ partialPerms (n + m - 1) m),
      (stdPathCycleDecomp hn hσ).paths = chiPaths n m π ∧
        (stdPathCycleDecomp hn hσ).cycles = chiCycles n π := by
  have hcoe : (π : Multiset ℕ) = upperMultiset n m := (mem_quasiStirlingPerms_iff.mp hπ).1
  set bs := (disassembleBlocks n π).1
  set tail := (disassembleBlocks n π).2
  have hdecomp : (bs.flatMap fun b ↦ b ++ [n]) ++ tail = π := disassembleBlocks_flatMap_append n π
  have hnot_n : (∀ b ∈ bs, n ∉ b) ∧ n ∉ tail := disassembleBlocks_not_mem n π
  have hbs_len : bs.length = m := by
    rw [length_fst_disassembleBlocks, ← Multiset.coe_count, hcoe, count_upperMultiset]; simp
  have hπ_le : ∀ x ∈ π, 1 ≤ x ∧ x ≤ n := fun x hx ↦
    ⟨pos_of_mem_upperMultiset hn (hcoe ▸ Multiset.mem_coe.mpr hx),
      le_of_mem_upperMultiset (hcoe ▸ Multiset.mem_coe.mpr hx)⟩
  have hbs_lt : ∀ b ∈ bs, ∀ x ∈ b, 1 ≤ x ∧ x < n := fun b hb x hxb ↦ by
    have hxπ : x ∈ π := by
      rw [← hdecomp, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨b, hb, List.mem_append_left _ hxb⟩
    have hbd := hπ_le x hxπ
    have hne : x ≠ n := fun hEq ↦ hnot_n.1 b hb (hEq ▸ hxb)
    omega
  have htail_lt : ∀ x ∈ tail, 1 ≤ x ∧ x < n := fun x hxt ↦ by
    have hxπ : x ∈ π := by rw [← hdecomp]; exact List.mem_append_right _ hxt
    have hbd := hπ_le x hxπ
    have hne : x ≠ n := fun hEq ↦ hnot_n.2 (hEq ▸ hxt)
    omega
  set ps := chiPaths n m π
  set cs := chiCycles n π
  have hcs_flat : cs.flatten = tail := splitLTRMin_flatten tail
  obtain ⟨hcs_ne, hcs_min, hcs_gt, _⟩ := splitLTRMin_spec tail
  have hcs_lt : ∀ c ∈ cs, ∀ x ∈ c, x < n := fun c hc x hxc ↦
    (htail_lt x (hcs_flat ▸ List.mem_flatten.mpr ⟨c, hc, hxc⟩)).2
  have hps_ne : ∀ p ∈ ps, p ≠ [] := by
    intro p hp
    simp only [ps, chiPaths, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨i, rfl⟩ := hp; simp
  have hps_init : ∀ p ∈ ps, ∀ (j : ℕ) (hj : j + 1 < p.length), p[j]'(by omega) < n := by
    intro p hp j hj
    simp only [ps, chiPaths, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    have hi_bs : i.val < bs.length := by omega
    have hgetD : (disassembleBlocks n π).1.getD i.val [] = bs[i.val]'hi_bs := by
      change bs.getD i.val [] = bs[i.val]'hi_bs
      simp [List.getD_eq_getElem?_getD, hi_bs]
    revert hj
    rw [hgetD]
    intro hj
    have hj_lt : j < bs[i.val].length := by simp at hj; omega
    rw [List.getElem_append_left hj_lt]
    exact (hbs_lt _ (List.getElem_mem hi_bs) _ (List.getElem_mem hj_lt)).2
  have hps_wordLast : ps.map wordLast = List.ofFn fun i : Fin m ↦ n + i.val := by
    simp only [ps, chiPaths, List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [wordLast_append_of_ne_nil]
  have hps_last : ∀ p ∈ ps, n ≤ wordLast p := by
    intro p hp
    have hmem : wordLast p ∈ List.ofFn fun i : Fin m ↦ n + i.val :=
      hps_wordLast ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem; omega
  have hpart : (Multiset.ofList (ps.map Multiset.ofList)).sum +
      (Multiset.ofList (cs.map Multiset.ofList)).sum = (Finset.Icc 1 (n + m - 1)).val := by
    ext x
    rw [Multiset.count_add, multiset_sum_map_ofList_count, multiset_sum_map_ofList_count,
      ← count_flatten_eq_sum_map cs x, hcs_flat]
    have hps_cnt : (ps.map fun p ↦ p.count x).sum =
        (bs.map fun b ↦ b.count x).sum + (if n ≤ x ∧ x < n + m then 1 else 0) := by
      have hmap_add : (ps.map fun p ↦ p.count x) =
          (List.finRange m).map fun i : Fin m ↦
            (bs.getD i.val []).count x + ([n + i.val] : List ℕ).count x := by
        simp only [ps, chiPaths, List.map_map]
        refine List.map_congr_left fun i _ ↦ ?_
        exact List.count_append
      rw [hmap_add]
      have hsum_add : ∀ (l : List (Fin m)) (f g : Fin m → ℕ),
          (l.map fun i ↦ f i + g i).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with
        | nil => simp
        | cons a l ih => simp [ih]; omega
      rw [hsum_add, sum_map_finRange_count_add]
      congr 1
      subst hbs_len
      exact sum_map_finRange_getD bs fun b ↦ b.count x
    rw [hps_cnt]
    have hicc : (Finset.Icc 1 (n + m - 1)).val.count x =
        if 1 ≤ x ∧ x ≤ n + m - 1 then 1 else 0 := by
      by_cases hx : x ∈ Finset.Icc 1 (n + m - 1)
      · rw [Multiset.count_eq_one_of_mem (Finset.Icc 1 (n + m - 1)).nodup hx]
        simp [Finset.mem_Icc.mp hx]
      · rw [Multiset.count_eq_zero.mpr hx]
        simp [mt Finset.mem_Icc.mpr hx]
    rw [hicc]
    by_cases hxn : x < n
    · have hπ_cnt : π.count x = (bs.map fun b ↦ b.count x).sum + tail.count x := by
        rw [← hdecomp, List.count_append, count_flatMap_append_singleton (by omega)]
      have hup : π.count x = if 1 ≤ x ∧ x ≤ n - 1 then 1 else 0 := by
        rw [← Multiset.coe_count, hcoe, count_upperMultiset]
        simp [show x ≠ n by omega]
      split_ifs at hup ⊢ <;> omega
    · have hbs0 : (bs.map fun b ↦ b.count x).sum = 0 :=
        List.sum_eq_zero fun y hy ↦ by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          exact List.count_eq_zero.mpr fun hxb ↦ by have := (hbs_lt b hb x hxb).2; omega
      have htail0 : tail.count x = 0 :=
        List.count_eq_zero.mpr fun hxt ↦ by have := (htail_lt x hxt).2; omega
      rw [hbs0, htail0]; split_ifs <;> omega
  obtain ⟨hσ, d, hd_p, hd_c⟩ :=
    sigmaOfBlocks_mem_and_decomp hn hps_ne hps_init hps_last hcs_ne hcs_lt hpart
  have hσ_len : (sigmaOfBlocks n ps cs).length = n - 1 := List.length_ofFn
  have hd_std : d.IsStandard := by
    rw [PathCycleDecomp.isStandard_def]
    refine ⟨?_, ?_, ?_⟩
    · have hmap : d.paths.map (fun p ↦ p.foldr max 0) = d.paths.map wordLast :=
        List.map_congr_left fun p hp ↦
          (IsPathOf.init_lt_and_foldr_max_eq_wordLast hσ_len (d.isPath p hp)).2
      rw [hmap, hd_p, hps_wordLast]
      have hmono : StrictMono fun i : Fin m ↦ n + i.val := fun a b hab ↦ by
        rw [Fin.lt_def] at hab; dsimp; omega
      have hfin : List.ofFn (fun i : Fin m ↦ n + i.val) =
          (List.finRange m).map fun i : Fin m ↦ n + i.val :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [hfin]; exact hmono.sortedLT_listMap.mpr (List.pairwise_lt_finRange m).sortedLT
    · rw [hd_c]; exact hcs_min
    · rw [hd_c]; exact hcs_gt
  have hdeq : d = stdPathCycleDecomp hn hσ := eq_stdPathCycleDecomp_of_isStandard hn hσ hd_std
  exact ⟨hσ, hdeq ▸ hd_p, hdeq ▸ hd_c⟩

private theorem chiInvFun_mem {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m) :
    chiInvFun hn hσ ∈ quasiStirlingPerms (upperMultiset n m) := by
  rw [quasiStirlingPerms_upperMultiset, mem_multisetPerms_iff]
  set d := stdPathCycleDecomp hn hσ
  have hcoe : (chiInvFun hn hσ : Multiset ℕ) =
      ((Finset.Icc 1 (n + m - 1)).val).map fun x ↦ min x n := by
    change (((d.paths ++ d.cycles).flatten.map fun x ↦ min x n : List ℕ) : Multiset ℕ) = _
    rw [← Multiset.map_coe, List.flatten_append, ← Multiset.coe_add,
      multiset_ofList_flatten, multiset_ofList_flatten, d.partition]
  rw [hcoe]
  ext y
  rw [count_upperMultiset]
  have hsplit : (Finset.Icc 1 (n + m - 1)).val =
      (Finset.Icc 1 (n - 1)).val + (Finset.Icc n (n + m - 1)).val := by
    ext x
    rw [Multiset.count_add]
    have hcnt : ∀ a b : ℕ, (Finset.Icc a b).val.count x = if a ≤ x ∧ x ≤ b then 1 else 0 := by
      intro a b
      by_cases hx : x ∈ Finset.Icc a b
      · rw [Multiset.count_eq_one_of_mem (Finset.Icc a b).nodup hx]
        simp [Finset.mem_Icc.mp hx]
      · rw [Multiset.count_eq_zero.mpr hx]
        simp [mt Finset.mem_Icc.mpr hx]
    rw [hcnt, hcnt, hcnt]; split_ifs <;> omega
  rw [hsplit, Multiset.map_add, Multiset.count_add]
  have hleft : ((Finset.Icc 1 (n - 1)).val).map (fun x ↦ min x n) = (Finset.Icc 1 (n - 1)).val := by
    refine (Multiset.map_congr rfl fun x hx ↦ ?_).trans (Multiset.map_id' _)
    have := (Finset.mem_Icc.mp (Finset.mem_val.mp hx)).2; omega
  have hright : ((Finset.Icc n (n + m - 1)).val).map (fun x ↦ min x n) =
      Multiset.replicate m n := by
    have hconst : ((Finset.Icc n (n + m - 1)).val).map (fun x ↦ min x n) =
        ((Finset.Icc n (n + m - 1)).val).map fun _ ↦ n :=
      Multiset.map_congr rfl fun x hx ↦ by
        have := (Finset.mem_Icc.mp (Finset.mem_val.mp hx)).1; omega
    rw [hconst, Multiset.map_const', ← Finset.card_def, Nat.card_Icc]
    congr 1; omega
  rw [hleft, hright, Multiset.count_replicate]
  have hcnt1 : (Finset.Icc 1 (n - 1)).val.count y = if 1 ≤ y ∧ y ≤ n - 1 then 1 else 0 := by
    by_cases hy : y ∈ Finset.Icc 1 (n - 1)
    · rw [Multiset.count_eq_one_of_mem (Finset.Icc 1 (n - 1)).nodup hy]
      simp [Finset.mem_Icc.mp hy]
    · rw [Multiset.count_eq_zero.mpr hy]
      simp [mt Finset.mem_Icc.mpr hy]
  rw [hcnt1]; split_ifs <;> omega

private theorem chiInvFun_eq_flatMap {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m) :
    let d := stdPathCycleDecomp hn hσ
    chiInvFun hn hσ = ((d.paths.map List.dropLast).flatMap fun b ↦ b ++ [n]) ++ d.cycles.flatten ∧
      (∀ b ∈ d.paths.map List.dropLast, n ∉ b) ∧ n ∉ d.cycles.flatten := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_len : σ.length = n - 1 := by omega
  set d := stdPathCycleDecomp hn hσ
  have hp_drop_lt : ∀ p ∈ d.paths, ∀ x ∈ p.dropLast, x < n := by
    intro p hp x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_dropLast]
    have hj' : j + 1 < p.length := by simp [List.length_dropLast] at hj; omega
    exact (IsPathOf.init_lt_and_foldr_max_eq_wordLast hσ_len (d.isPath p hp)).1 j hj'
  have hp_map : ∀ p ∈ d.paths, p.map (fun x ↦ min x n) = p.dropLast ++ [n] := by
    intro p hp
    have hp_prop := (isPathOf_def _ _ _).mp (d.isPath p hp)
    conv_lhs => rw [← dropLast_append_wordLast hp_prop.1]
    rw [List.map_append, List.map_singleton]
    have hdl : p.dropLast.map (fun x ↦ min x n) = p.dropLast :=
      (List.map_congr_left fun x hx ↦ by
        have := hp_drop_lt p hp x hx; dsimp; omega).trans (List.map_id _)
    have hwl : min (wordLast p) n = n := by have := hp_prop.2.2.2; omega
    rw [hdl, hwl]
  have hc_lt : ∀ x ∈ d.cycles.flatten, x < n := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx
    have := ((isCycleOf_def _ _).mp (d.isCycle c hc)).2.2.1 x hxc; omega
  have hc_map : d.cycles.flatten.map (fun x ↦ min x n) = d.cycles.flatten :=
    (List.map_congr_left fun x hx ↦ by have := hc_lt x hx; dsimp; omega).trans (List.map_id _)
  have hflat_map : ∀ (ls : List (List ℕ)),
      ls.flatten.map (fun x ↦ min x n) = ls.flatMap fun p ↦ p.map (fun x ↦ min x n) := by
    intro ls; induction ls with | nil => rfl | cons l ls ih => simp [ih]
  refine ⟨?_, ?_, ?_⟩
  · change ((d.paths ++ d.cycles).flatten.map fun x ↦ min x n) = _
    rw [List.flatten_append, List.map_append, hc_map, hflat_map, List.flatMap_map]
    congr 1
    exact List.flatMap_congr fun p hp ↦ hp_map p hp
  · intro b hb hnb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    have := hp_drop_lt p hp n hnb; omega
  · intro hnc; have := hc_lt n hnc; omega

private theorem chiInvFun_chiFun {n m : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ quasiStirlingPerms (upperMultiset n m)) :
    chiInvFun hn (chiFun_spec hn hπ).1 = π := by
  obtain ⟨hσ, hd_p, hd_c⟩ := chiFun_spec hn hπ
  obtain ⟨hinv, _, _⟩ := chiInvFun_eq_flatMap hn hσ
  have hcoe : (π : Multiset ℕ) = upperMultiset n m := (mem_quasiStirlingPerms_iff.mp hπ).1
  set bs := (disassembleBlocks n π).1
  have hbs_len : bs.length = m := by
    rw [length_fst_disassembleBlocks, ← Multiset.coe_count, hcoe, count_upperMultiset]; simp
  have hdrop : (chiPaths n m π).map List.dropLast = bs := by
    simp only [chiPaths, List.map_map]
    refine List.ext_getElem (by simp [hbs_len]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
      List.append_nil]
    change bs.getD i [] = bs[i]'hi2
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hinv, hd_p, hd_c, hdrop, chiCycles, splitLTRMin_flatten]
  exact disassembleBlocks_flatMap_append n π

private theorem chiFun_chiInvFun {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m) :
    chiFun n m (chiInvFun hn hσ) = σ := by
  set d := stdPathCycleDecomp hn hσ
  have hd : d.IsStandard := stdPathCycleDecomp_isStandard hn hσ
  have hd_std := (PathCycleDecomp.isStandard_def d).mp hd
  obtain ⟨hinv, hnot_bs, hnot_tail⟩ := chiInvFun_eq_flatMap hn hσ
  have hdis : disassembleBlocks n (chiInvFun hn hσ) =
      (d.paths.map List.dropLast, d.cycles.flatten) := by
    rw [hinv]
    exact disassembleBlocks_flatMap_of_not_mem hnot_bs hnot_tail
  have hpaths_len : d.paths.length = m := hd.paths_length_eq hn hσ
  have hpaths_last : d.paths.map wordLast = List.ofFn fun i : Fin m ↦ n + i.val :=
    hd.paths_wordLast_eq hn hσ
  have hchi_p : chiPaths n m (chiInvFun hn hσ) = d.paths := by
    simp only [chiPaths, hdis]
    refine List.ext_getElem (by simp [hpaths_len]) fun i hi1 hi2 ↦ ?_
    have him : i < m := by omega
    have hwl : wordLast (d.paths[i]'hi2) = n + i := by
      have h1 := congrArg (fun l : List ℕ ↦ l[i]?) hpaths_last
      rw [List.getElem?_map, List.getElem?_eq_getElem hi2, List.getElem?_ofFn,
        dite_eq_left_of_eq_true (eq_true him), Option.map_some, Option.some.injEq] at h1
      exact h1
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hi2, Option.map_some, Option.getD_some]
    rw [← hwl]
    exact dropLast_append_wordLast ((isPathOf_def _ _ _).mp (d.isPath _ (List.getElem_mem hi2))).1
  have hchi_c : chiCycles n (chiInvFun hn hσ) = d.cycles := by
    simp only [chiCycles, hdis]
    exact splitLTRMin_flatten_of_standard
      (fun c hc ↦ ((isCycleOf_def _ _).mp (d.isCycle c hc)).1) hd_std.2.1 hd_std.2.2
  rw [chiFun, hchi_p, hchi_c]
  exact sigmaOfBlocks_eq_self hn hσ d

/-- Explicit bijection $\chi$ between quasi-Stirling permutations
$\overline{\mathcal{Q}}_{\{1, \dots, n - 1, n^m\}}$ and partial permutations
$\mathcal{J}_{n+m-1, m}$ ($n \ge 1$) via standard disjoint path and cycle notation. -/
noncomputable def chiEquiv {n m : ℕ} (hn : 1 ≤ n) :
    { π // π ∈ quasiStirlingPerms (upperMultiset n m) } ≃
      { σ // σ ∈ partialPerms (n + m - 1) m } where
  toFun π := ⟨chiFun n m π.1, (chiFun_spec hn π.2).1⟩
  invFun σ := ⟨chiInvFun hn σ.2, chiInvFun_mem hn σ.2⟩
  left_inv π := Subtype.ext (chiInvFun_chiFun hn π.2)
  right_inv σ := Subtype.ext (chiFun_chiInvFun hn σ.2)

private theorem asc_flatten_of_no_boundary_asc :
    ∀ {blocks : List (List ℕ)}, blocks ≠ [] →
      (∀ u ∈ blocks, u ≠ [] ∧ ∀ x ∈ u, 0 < x) →
      blocks.IsChain (fun u v ↦ ¬ wordLast u < wordFirst v) →
      asc blocks.flatten = (blocks.map fun u ↦ asc u - 1).sum + 1
  | [], hne, _, _ => absurd rfl hne
  | [u], _, hall, _ => by
    have hu := hall u List.mem_cons_self
    have h1 := one_le_asc_of_ne_nil hu.1 hu.2
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    omega
  | u :: v :: rest, _, hall, hchain => by
    rw [List.isChain_cons_cons] at hchain
    have hu := hall u List.mem_cons_self
    have hv := hall v (List.mem_cons_of_mem u List.mem_cons_self)
    have hrest_all : ∀ w ∈ v :: rest, w ≠ [] ∧ ∀ x ∈ w, 0 < x :=
      fun w hw ↦ hall w (List.mem_cons_of_mem u hw)
    have hflat_ne : (v :: rest).flatten ≠ [] := by
      rw [List.flatten_cons]; exact List.append_ne_nil_of_left_ne_nil hv.1 _
    have hflat_pos : ∀ x ∈ (v :: rest).flatten, 0 < x := by
      intro x hx; obtain ⟨w, hw, hxw⟩ := List.mem_flatten.mp hx; exact (hrest_all w hw).2 x hxw
    have hflat_wf : wordFirst (v :: rest).flatten = wordFirst v := by
      rw [List.flatten_cons]; exact wordFirst_append_of_ne_nil hv.1 _
    have ih := asc_flatten_of_no_boundary_asc (List.cons_ne_nil v rest) hrest_all hchain.2
    have h1u := one_le_asc_of_ne_nil hu.1 hu.2
    rw [List.flatten_cons, asc_append u hflat_ne hflat_pos, hflat_wf, ih]
    simp only [hchain.1, ↓reduceIte, List.map_cons, List.sum_cons]
    omega

private theorem asc_append_last_eq {b : List ℕ} {n y : ℕ}
    (hb : ∀ x ∈ b, 0 < x ∧ x < n) (hn : 1 ≤ n) (hy : n ≤ y) :
    asc (b ++ [n]) = asc (b ++ [y]) := by
  by_cases hb0 : b = []
  · subst hb0
    simp [asc_singleton (by omega : 0 < n), asc_singleton (by omega : 0 < y)]
  · have hlast := hb (wordLast b) (wordLast_mem_of_ne_nil hb0)
    have hly : wordLast b < y := by omega
    rw [asc_append b (List.cons_ne_nil n []) (by simpa using (by omega : 0 < n)),
      asc_append b (List.cons_ne_nil y []) (by simpa using (by omega : 0 < y)),
      asc_singleton (by omega : 0 < n), asc_singleton (by omega : 0 < y),
      wordFirst_singleton, wordFirst_singleton]
    simp only [hlast.2, hly, ↓reduceIte]

/-- Ascent-excedance identity for $\chi$: for positive integers $n, m$ and every
$\pi \in \overline{\mathcal{Q}}_{\{1, \dots, n - 1, n^m\}}$,
$\mathrm{asc}(\pi) = \mathrm{exc}(\chi(\pi)) + 1$. -/
theorem asc_eq_exc_chiEquiv_add_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (π : { π // π ∈ quasiStirlingPerms (upperMultiset n m) }) :
    asc π.1 = exc (chiEquiv hn π).1 + 1 := by
  set σ := (chiEquiv hn π).1
  have hσ : σ ∈ partialPerms (n + m - 1) m := (chiEquiv hn π).2
  set d := stdPathCycleDecomp hn hσ
  have hd : d.IsStandard := stdPathCycleDecomp_isStandard hn hσ
  have hd_std := (PathCycleDecomp.isStandard_def d).mp hd
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_len : σ.length = n - 1 := by omega
  have hrange := pathCycleDecomp_mem_range d
  have hflat_drop : ∀ (ls : List (List ℕ)),
      ((ls.map List.dropLast).flatMap fun b ↦ b ++ [n]) =
        (ls.map fun p ↦ p.dropLast ++ [n]).flatten := by
    intro ls; induction ls with | nil => rfl | cons l ls ih => simp [ih]
  have hπ_eq : π.1 = ((d.paths.map fun p ↦ p.dropLast ++ [n]) ++ d.cycles).flatten := by
    have hinv : chiInvFun hn hσ = π.1 := chiInvFun_chiFun hn π.2
    rw [← hinv, (chiInvFun_eq_flatMap hn hσ).1, List.flatten_append, hflat_drop]
  set paths' := d.paths.map fun p ↦ p.dropLast ++ [n]
  have hpaths'_ne : paths' ≠ [] := by
    have hlen : paths'.length = m := by
      simp [paths', hd.paths_length_eq hn hσ]
    intro h; rw [h] at hlen; simp at hlen; omega
  have hblocks_ne : paths' ++ d.cycles ≠ [] := List.append_ne_nil_of_left_ne_nil hpaths'_ne _
  have hblocks_all : ∀ u ∈ paths' ++ d.cycles, u ≠ [] ∧ ∀ x ∈ u, 0 < x := by
    intro u hu
    rcases List.mem_append.mp hu with hp' | hc
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      refine ⟨by simp, fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with hxd | hxn
      · exact (hrange.1 p hp x (List.dropLast_sublist p |>.subset hxd)).1
      · simp only [List.mem_singleton] at hxn; omega
    · exact ⟨((isCycleOf_def _ _).mp (d.isCycle u hc)).1, fun x hx ↦ (hrange.2 u hc x hx).1⟩
  have hpath'_last : ∀ u ∈ paths', wordLast u = n := by
    intro u hu; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu
    rw [wordLast_append_of_ne_nil p.dropLast (List.cons_ne_nil n []), wordLast_singleton]
  have hpath'_le : ∀ u ∈ paths', ∀ x ∈ u, x ≤ n := by
    intro u hu x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    rcases List.mem_append.mp hx with hxd | hxn
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxd
      rw [List.getElem_dropLast]
      have hj' : j + 1 < p.length := by simp [List.length_dropLast] at hj; omega
      exact le_of_lt ((IsPathOf.init_lt_and_foldr_max_eq_wordLast hσ_len (d.isPath p hp)).1 j hj')
    · simp only [List.mem_singleton] at hxn; omega
  have hcyc_lt : ∀ c ∈ d.cycles, ∀ x ∈ c, x < n := fun c hc x hx ↦ by
    have := ((isCycleOf_def _ _).mp (d.isCycle c hc)).2.2.1 x hx; omega
  have hchain_append : ∀ {l₁ l₂ : List (List ℕ)},
      l₁.IsChain (fun u v ↦ ¬ wordLast u < wordFirst v) →
      l₂.IsChain (fun u v ↦ ¬ wordLast u < wordFirst v) →
      (∀ u ∈ l₁, ∀ v ∈ l₂, ¬ wordLast u < wordFirst v) →
      (l₁ ++ l₂).IsChain (fun u v ↦ ¬ wordLast u < wordFirst v) := by
    intro l₁ l₂ h₁ h₂ hcross
    induction l₁ with
    | nil => exact h₂
    | cons a as ih =>
      cases as with
      | nil =>
        cases l₂ with
        | nil => simp
        | cons b bs =>
          simp only [List.singleton_append, List.isChain_cons_cons]
          exact ⟨hcross a List.mem_cons_self b List.mem_cons_self, h₂⟩
      | cons a₂ as' =>
        rw [List.isChain_cons_cons] at h₁
        simp only [List.cons_append, List.isChain_cons_cons]
        exact ⟨h₁.1, ih h₁.2 fun u hu v hv ↦ hcross u (List.mem_cons_of_mem a hu) v hv⟩
  have hchain_paths' : paths'.IsChain (fun u v ↦ ¬ wordLast u < wordFirst v) := by
    refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
    have hu := hpath'_last (paths'[i]'(by omega)) (List.getElem_mem (by omega))
    have hv := hpath'_le (paths'[i + 1]'hi) (List.getElem_mem hi) _
      (wordFirst_mem_of_ne_nil (hblocks_all _ (List.mem_append_left _ (List.getElem_mem hi))).1)
    omega
  have hchain_cycles : d.cycles.IsChain (fun u v ↦ ¬ wordLast u < wordFirst v) := by
    refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
    have hgt := List.sortedGT_iff_pairwise.mp hd_std.2.2
    have hlt : wordFirst (d.cycles[i + 1]'hi) < wordFirst (d.cycles[i]'(by omega)) := by
      have hi0 : i < (d.cycles.map wordFirst).length := by simp; omega
      have hi1 : i + 1 < (d.cycles.map wordFirst).length := by simpa using hi
      have hpw_g := List.pairwise_iff_getElem.mp hgt i (i + 1) hi0 hi1 (by omega)
      simpa using hpw_g
    have hle : wordFirst (d.cycles[i]'(by omega)) ≤ wordLast (d.cycles[i]'(by omega)) :=
      hd_std.2.1 _ (List.getElem_mem (by omega)) _
        (wordLast_mem_of_ne_nil
          ((isCycleOf_def _ _).mp (d.isCycle _ (List.getElem_mem (by omega)))).1)
    omega
  have hchain_all : (paths' ++ d.cycles).IsChain (fun u v ↦ ¬ wordLast u < wordFirst v) := by
    refine hchain_append hchain_paths' hchain_cycles fun u hu c hc ↦ ?_
    have hul := hpath'_last u hu
    have hcf := hcyc_lt c hc _ (wordFirst_mem_of_ne_nil ((isCycleOf_def _ _).mp (d.isCycle c hc)).1)
    omega
  have hasc_paths' : (paths'.map fun u ↦ asc u - 1) = d.paths.map fun p ↦ asc p - 1 := by
    simp only [paths', List.map_map]
    refine List.map_congr_left fun p hp ↦ ?_
    have hp_prop := (isPathOf_def _ _ _).mp (d.isPath p hp)
    have hb : ∀ x ∈ p.dropLast, 0 < x ∧ x < n := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_dropLast]
      have hj' : j + 1 < p.length := by simp [List.length_dropLast] at hj; omega
      exact ⟨(hrange.1 p hp _ (List.getElem_mem (by omega))).1,
        (IsPathOf.init_lt_and_foldr_max_eq_wordLast hσ_len (d.isPath p hp)).1 j hj'⟩
    have hEq := asc_append_last_eq hb hn hp_prop.2.2.2
    rw [dropLast_append_wordLast hp_prop.1] at hEq
    dsimp; rw [hEq]
  rw [hπ_eq, asc_flatten_of_no_boundary_asc hblocks_ne hblocks_all hchain_all,
    List.map_append, List.sum_append, hasc_paths', exc_eq_sum_asc_sub_one hn hσ hd]

/-! ### Part 5: Worked example on $\{1, \dots, 8, 9^3\}$ -/

/-- Concrete benchmark for $\chi$: for $n = 9, m = 3$,
$\pi = 46995289173 \in \overline{\mathcal{Q}}_{\{1, \dots, 8, 9^3\}}$ maps under $\chi$ to
$\sigma = 7816293(11) \in \mathcal{J}_{11, 3}$ with standard path-cycle decomposition
$\langle 4, 6, 9 \rangle \langle 10 \rangle \langle 5, 2, 8, 11 \rangle (1, 7, 3)$,
$\mathrm{exc}(\sigma) = 5$, and $\mathrm{asc}(\pi) = 6$. -/
theorem chiEquiv_workedExample :
    ∃ (hπ : [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] ∈ quasiStirlingPerms (upperMultiset 9 3))
      (hσ : [7, 8, 1, 6, 2, 9, 3, 11] ∈ partialPerms (9 + 3 - 1) 3),
      (stdPathCycleDecomp (n := 9) (m := 3) (by decide) hσ).paths =
        [[4, 6, 9], [10], [5, 2, 8, 11]] ∧
      (stdPathCycleDecomp (n := 9) (m := 3) (by decide) hσ).cycles = [[1, 7, 3]] ∧
      (chiEquiv (n := 9) (m := 3) (by decide)
        ⟨[4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3], hπ⟩).1 = [7, 8, 1, 6, 2, 9, 3, 11] ∧
      exc [7, 8, 1, 6, 2, 9, 3, 11] = 5 ∧
      asc [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] = 6 := by
  have hπ : [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] ∈ quasiStirlingPerms (upperMultiset 9 3) := by
    rw [quasiStirlingPerms_upperMultiset, mem_multisetPerms_iff]
    ext x; rw [Multiset.coe_count, count_upperMultiset]
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · have hnot : k + 10 ∉ ([4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] : List ℕ) := fun hm ↦ by
        have hle : ∀ y ∈ ([4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] : List ℕ), y ≤ 9 := by decide
        have := hle _ hm; omega
      rw [List.count_eq_zero.mpr hnot]; split_ifs <;> omega
  have hdis : disassembleBlocks 9 [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] =
      ([[4, 6], [], [5, 2, 8]], [1, 7, 3]) :=
    disassembleBlocks_flatMap_of_not_mem (r := 9) (bs := [[4, 6], [], [5, 2, 8]])
      (α := [1, 7, 3]) (by decide) (by decide)
  have hpaths_eval : chiPaths 9 3 [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] =
      [[4, 6, 9], [10], [5, 2, 8, 11]] := by
    unfold chiPaths; rw [hdis]; decide
  have hcycles_eval : chiCycles 9 [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] = [[1, 7, 3]] := by
    unfold chiCycles; rw [hdis]
    exact splitLTRMin_flatten_of_standard (cs := [[1, 7, 3]]) (by simp)
      (fun c hc x hx ↦ by
        simp only [List.mem_singleton] at hc; subst hc
        rw [wordFirst_cons]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
      (by simp [wordFirst_cons, List.sortedGT_nil])
  have hchi_eq : chiFun 9 3 [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] = [7, 8, 1, 6, 2, 9, 3, 11] := by
    unfold chiFun; rw [hpaths_eval, hcycles_eval]; decide
  obtain ⟨hσ', hp', hc'⟩ := chiFun_spec (by decide : 1 ≤ 9) hπ
  have hσ : [7, 8, 1, 6, 2, 9, 3, 11] ∈ partialPerms (9 + 3 - 1) 3 := hchi_eq ▸ hσ'
  have htransport : ∀ {σ₁ σ₂ : List ℕ} (h : σ₁ = σ₂) (h₁ : σ₁ ∈ partialPerms (9 + 3 - 1) 3)
      (h₂ : σ₂ ∈ partialPerms (9 + 3 - 1) 3),
      (stdPathCycleDecomp (by decide : 1 ≤ 9) h₁).paths =
        (stdPathCycleDecomp (by decide : 1 ≤ 9) h₂).paths ∧
      (stdPathCycleDecomp (by decide : 1 ≤ 9) h₁).cycles =
        (stdPathCycleDecomp (by decide : 1 ≤ 9) h₂).cycles := by
    rintro σ₁ _ rfl _ _; exact ⟨rfl, rfl⟩
  have hp : (stdPathCycleDecomp (n := 9) (m := 3) (by decide) hσ).paths =
      [[4, 6, 9], [10], [5, 2, 8, 11]] := by
    rw [← (htransport hchi_eq hσ' hσ).1, hp', hpaths_eval]
  have hc : (stdPathCycleDecomp (n := 9) (m := 3) (by decide) hσ).cycles = [[1, 7, 3]] := by
    rw [← (htransport hchi_eq hσ' hσ).2, hc', hcycles_eval]
  have hexc : exc [7, 8, 1, 6, 2, 9, 3, 11] = 5 := by rw [exc_def]; decide
  have hasc : asc [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] = 6 := by
    have h := asc_eq_exc_chiEquiv_add_one (n := 9) (m := 3) (by decide) (by decide)
      ⟨[4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3], hπ⟩
    change asc [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3] =
      exc (chiFun 9 3 [4, 6, 9, 9, 5, 2, 8, 9, 1, 7, 3]) + 1 at h
    rw [hchi_eq, hexc] at h; exact h
  exact ⟨hπ, hσ, hp, hc, hchi_eq, hexc, hasc⟩

/-! ### Part 6: The bijection $\delta$ and filtered slices -/

private def compEquiv {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    { π // π ∈ quasiStirlingPerms (lowerMultiset n m) } ≃
      { π // π ∈ quasiStirlingPerms (upperMultiset n m) } where
  toFun π := ⟨π.1.map fun x ↦ n + 1 - x, by
    have hcoe : (π.1 : Multiset ℕ) = lowerMultiset n m := (mem_quasiStirlingPerms_iff.mp π.2).1
    rw [quasiStirlingPerms_upperMultiset, mem_multisetPerms_iff, ← Multiset.map_coe, hcoe]
    exact map_sub_lowerMultiset_eq_upperMultiset hn m⟩
  invFun π := ⟨π.1.map fun x ↦ n + 1 - x, by
    have hcoe : (π.1 : Multiset ℕ) = upperMultiset n m := (mem_quasiStirlingPerms_iff.mp π.2).1
    rw [quasiStirlingPerms_lowerMultiset, mem_multisetPerms_iff, ← Multiset.map_coe, hcoe]
    exact map_sub_upperMultiset_eq_lowerMultiset hn m⟩
  left_inv π := by
    ext1; dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id _)
    have hcoe : (π.1 : Multiset ℕ) = lowerMultiset n m := (mem_quasiStirlingPerms_iff.mp π.2).1
    have hmem : x ∈ lowerMultiset n m := hcoe ▸ Multiset.mem_coe.mpr hx
    have := pos_of_mem_lowerMultiset hmem
    have := le_of_mem_lowerMultiset hn hmem
    dsimp; omega
  right_inv π := by
    ext1; dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id _)
    have hcoe : (π.1 : Multiset ℕ) = upperMultiset n m := (mem_quasiStirlingPerms_iff.mp π.2).1
    have hmem : x ∈ upperMultiset n m := hcoe ▸ Multiset.mem_coe.mpr hx
    have := pos_of_mem_upperMultiset hn hmem
    have := le_of_mem_upperMultiset hmem
    dsimp; omega

/-- Explicit bijection $\delta$ between quasi-Stirling permutations
$\overline{\mathcal{Q}}_{\{1^m, 2, \dots, n\}}$ and partial permutations
$\mathcal{J}_{n+m-1, m}$ ($n \ge 1$), obtained by composing value complementation
$i \mapsto n + 1 - i$ with $\chi$. -/
noncomputable def deltaEquiv {n m : ℕ} (hn : 1 ≤ n) :
    { π // π ∈ quasiStirlingPerms (lowerMultiset n m) } ≃
      { σ // σ ∈ partialPerms (n + m - 1) m } :=
  (compEquiv hn m).trans (chiEquiv hn)

/-- Descent-excedance identity for $\delta$: for positive integers $n, m$ and every
$\pi \in \overline{\mathcal{Q}}_{\{1^m, 2, \dots, n\}}$,
$\mathrm{des}(\pi) = \mathrm{exc}(\delta(\pi)) + 1$. -/
theorem des_eq_exc_deltaEquiv_add_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (π : { π // π ∈ quasiStirlingPerms (lowerMultiset n m) }) :
    des π.1 = exc (deltaEquiv hn π).1 + 1 := by
  have hcoe : (π.1 : Multiset ℕ) = lowerMultiset n m := (mem_quasiStirlingPerms_iff.mp π.2).1
  have hbd : ∀ x ∈ π.1, 1 ≤ x ∧ x ≤ n := fun x hx ↦ by
    have hmem : x ∈ lowerMultiset n m := hcoe ▸ Multiset.mem_coe.mpr hx
    exact ⟨pos_of_mem_lowerMultiset hmem, le_of_mem_lowerMultiset hn hmem⟩
  rw [des_map_sub_eq_asc hbd]
  exact asc_eq_exc_chiEquiv_add_one hn hm (compEquiv hn m π)

/-- Restricted bijection $\delta$ between quasi-Stirling permutations
$\pi \in \overline{\mathcal{Q}}_{\{1^m, 2, \dots, n\}}$ with $\mathrm{des}(\pi) = d + 1$ and
partial permutations $\sigma \in \mathcal{J}_{n+m-1, m}$ with $\mathrm{exc}(\sigma) = d$. -/
noncomputable def deltaFilterEquiv {n m d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    { π // π ∈ quasiStirlingPerms (lowerMultiset n m) ∧ des π = d + 1 } ≃
      { σ // σ ∈ partialPerms (n + m - 1) m ∧ exc σ = d } where
  toFun π :=
    ⟨(deltaEquiv hn ⟨π.1, π.2.1⟩).1, (deltaEquiv hn ⟨π.1, π.2.1⟩).2, by
      have h := des_eq_exc_deltaEquiv_add_one hn hm ⟨π.1, π.2.1⟩
      dsimp only at h
      have hdes : des π.1 = d + 1 := π.2.2
      omega⟩
  invFun σ :=
    ⟨((deltaEquiv hn).symm ⟨σ.1, σ.2.1⟩).1, ((deltaEquiv hn).symm ⟨σ.1, σ.2.1⟩).2, by
      have h := des_eq_exc_deltaEquiv_add_one hn hm ((deltaEquiv hn).symm ⟨σ.1, σ.2.1⟩)
      simp only [Equiv.apply_symm_apply] at h
      have hexc : exc σ.1 = d := σ.2.2
      omega⟩
  left_inv π := Subtype.ext (by simp only [Subtype.coe_eta, Equiv.symm_apply_apply])
  right_inv σ := Subtype.ext (by simp only [Subtype.coe_eta, Equiv.apply_symm_apply])

end Papers.arxiv_2106_04348
