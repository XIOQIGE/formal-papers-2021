module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPBoundarySlice

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary-Patching Superadditivity for 2D Euclidean TSP

This module proves boundary-patching superadditivity of 2D Euclidean TSP tours across pairwise
disjoint half-open rectangles `H_j = [x_j, x_j + w_j) × [y_j, y_j + h_j)`:

  `∑ j ∈ J, tspCost (Fj j) ≤ tspCost F + 3 * ∑ j ∈ J, (R j).perim`

whenever `Fj j ⊆ F` and `Fj j ⊆ (R j).halfOpen`.

## Main results

- `tspCost_disjoint_rects_superadd`: boundary-patching superadditivity across pairwise disjoint
  half-open rectangles.
-/

public section

namespace Papers.arxiv_2109_06958

section PathDecompose

/-- Sum of `segLenInHalfOpen` along consecutive edges of a path. -/
noncomputable def pathSegLen : List Plane → Rect → ℝ
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: rest, R => segLenInHalfOpen a b R + pathSegLen (b :: rest) R

private theorem pathSegLen_nonneg (l : List Plane) (R : Rect) : 0 ≤ pathSegLen l R := by
  induction l with
  | nil => simp [pathSegLen]
  | cons a as ih =>
    cases as with
    | nil => simp [pathSegLen]
    | cons b bs =>
      simpa [pathSegLen] using add_nonneg (segLenInHalfOpen_nonneg a b R) ih

private theorem pathSegLen_append_cons (l : List Plane) (x : Plane) (xs : List Plane) (R : Rect) :
    pathSegLen (l ++ x :: xs) R = pathSegLen (l ++ [x]) R + pathSegLen (x :: xs) R := by
  induction l with
  | nil => simp [pathSegLen]
  | cons a as ih =>
    cases as with
    | nil => simp [pathSegLen]
    | cons b bs =>
      simp only [List.cons_append, pathSegLen] at ih ⊢
      linarith

private theorem pathSegLen_eq_pathCost_of_mem {R : Rect} :
    ∀ (l : List Plane), (∀ p ∈ l, p ∈ R.halfOpen) → pathSegLen l R = pathCost l := by
  intro l
  induction l with
  | nil => intro _; simp [pathSegLen]
  | cons a as ih =>
    cases as with
    | nil => intro _; simp [pathSegLen]
    | cons b bs =>
      intro hmem
      simp only [pathSegLen, pathCost_cons_cons]
      rw [segLenInHalfOpen_eq_dist_of_mem (hmem a List.mem_cons_self)
        (hmem b (List.mem_cons_of_mem _ List.mem_cons_self)),
        ih (fun p hp ↦ hmem p (List.mem_cons_of_mem _ hp))]

private theorem sum_pathSegLen_le {ι : Type*} (J : Finset ι) (R : ι → Rect)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (R i).halfOpen (R j).halfOpen)
    (l : List Plane) :
    ∑ j ∈ J, pathSegLen l (R j) ≤ pathCost l := by
  induction l with
  | nil => simp [pathSegLen]
  | cons a as ih =>
    cases as with
    | nil => simp [pathSegLen]
    | cons b bs =>
      simp only [pathSegLen, Finset.sum_add_distrib, pathCost_cons_cons]
      linarith [sum_segLenInHalfOpen_le J R hdisj a b]

/-- Decompose a path `a :: rest` starting and ending outside `R.halfOpen` into boundary-to-boundary
subpaths covering all vertices of `a :: rest` lying in `R.halfOpen`. -/
private theorem decompose_inside_blocks (R : Rect) :
    ∀ (n : ℕ) (a : Plane) (rest : List Plane),
      rest.length ≤ n →
      a ∉ R.halfOpen →
      (a :: rest).getLast (List.cons_ne_nil _ _) ∉ R.halfOpen →
      ∃ blocks : List (List Plane),
        (∀ P ∈ blocks, ∃ (hne : P ≠ []), R.OnBoundary (P.head hne) ∧ R.OnBoundary (P.getLast hne)) ∧
        (∀ p ∈ a :: rest, p ∈ R.halfOpen → ∃ P ∈ blocks, p ∈ P) ∧
        (blocks.map pathCost).sum ≤ pathSegLen (a :: rest) R := by
  classical
  intro n
  induction n with
  | zero =>
    intro a rest hlen ha _
    have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    refine ⟨[], by simp, fun p hp hpR ↦ ?_, by simp [pathSegLen]⟩
    simp only [List.mem_singleton] at hp; exact absurd (hp ▸ hpR) ha
  | succ n ih =>
    intro a rest hlen ha hlast
    cases rest with
    | nil =>
      refine ⟨[], by simp, fun p hp hpR ↦ ?_, by simp [pathSegLen]⟩
      simp only [List.mem_singleton] at hp; exact absurd (hp ▸ hpR) ha
    | cons x xs =>
      by_cases hxR : x ∈ R.halfOpen
      · let pB : Plane → Bool := fun p ↦ decide (p ∈ R.halfOpen)
        let ins := (x :: xs).takeWhile pB
        let rem := (x :: xs).dropWhile pB
        have hsplit : ins ++ rem = x :: xs := List.takeWhile_append_dropWhile
        have htake_mem : ∀ (l : List Plane) (p : Plane), p ∈ l.takeWhile pB → pB p = true := by
          intro l
          induction l with
          | nil => intro _ h; simp at h
          | cons c cs ihc =>
            intro p hp
            rw [List.takeWhile_cons] at hp
            cases hc : pB c with
            | false => simp [hc] at hp
            | true =>
              simp only [hc, ↓reduceIte, List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact hc
              · exact ihc p hp'
        have hins_mem : ∀ p ∈ ins, p ∈ R.halfOpen := fun p hp ↦
          of_decide_eq_true (htake_mem (x :: xs) p hp)
        have hins_head : ∃ ins_tl, ins = x :: ins_tl := by
          simp [ins, pB, hxR]
        obtain ⟨ins_tl, hins_eq⟩ := hins_head
        have hrem_ne : rem ≠ [] := by
          intro hnil
          have heq : ins = x :: xs := by simpa [hnil] using hsplit
          have hmem_last : (a :: x :: xs).getLast (List.cons_ne_nil _ _) ∈ ins := by
            rw [heq]; exact List.getLast_mem _
          exact hlast (hins_mem _ hmem_last)
        obtain ⟨y, ys, hrem_eq⟩ := List.exists_cons_of_ne_nil hrem_ne
        have hyR : y ∉ R.halfOpen := by
          have hdrop_head : ∀ (l : List Plane) (c : Plane) (cs : List Plane),
              l.dropWhile pB = c :: cs → pB c = false := by
            intro l
            induction l with
            | nil => intro _ _ h; simp at h
            | cons d ds ihd =>
              intro c cs h
              rw [List.dropWhile_cons] at h
              cases hd : pB d with
              | false =>
                simp only [hd, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
                rw [← h.1]; exact hd
              | true =>
                simp only [hd, ↓reduceIte] at h
                exact ihd c cs h
          exact of_decide_eq_false (hdrop_head (x :: xs) y ys hrem_eq)
        have hys_len : ys.length ≤ n := by
          have hlen_eq : ins.length + rem.length = (x :: xs).length := by
            rw [← List.length_append, hsplit]
          rw [hins_eq, hrem_eq] at hlen_eq
          simp at hlen hlen_eq; omega
        have hcat : a :: x :: xs = (a :: ins) ++ (y :: ys) := by
          rw [← hrem_eq, List.cons_append, hsplit]
        have hlast_y : (y :: ys).getLast (List.cons_ne_nil _ _) ∉ R.halfOpen := by
          have h1 : (a :: x :: xs).getLast (List.cons_ne_nil _ _) =
              (y :: ys).getLast (List.cons_ne_nil _ _) := by
            simp only [hcat, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rwa [← h1]
        obtain ⟨blocks_rem, hbr_bd, hbr_cov, hbr_cost⟩ := ih y ys hys_len hyR hlast_y
        obtain ⟨u, hu_bd, hu_dist⟩ := exists_entry_portal ha hxR
        have hins_ne : ins ≠ [] := by rw [hins_eq]; exact List.cons_ne_nil _ _
        have hins_last_mem : ins.getLast hins_ne ∈ R.halfOpen := hins_mem _ (List.getLast_mem _)
        obtain ⟨v, hv_bd, hv_dist⟩ := exists_exit_portal hins_last_mem hyR
        let P : List Plane := u :: ins ++ [v]
        have hP_ne : P ≠ [] := List.cons_ne_nil _ _
        have hP_cost : pathCost P =
            segLenInHalfOpen a x R + pathCost ins + segLenInHalfOpen (ins.getLast hins_ne) y R := by
          dsimp only [P]
          simp only [hins_eq]
          change pathCost (u :: x :: (ins_tl ++ [v])) = _
          rw [pathCost_cons_cons, ← List.cons_append, pathCost_cons_append_singleton]
          rw [show (x :: ins_tl).getLast (List.cons_ne_nil _ _) = ins.getLast hins_ne by
            simp [hins_eq], hu_dist, hv_dist]
          ring
        have hseg_eq : pathSegLen (a :: x :: xs) R =
            segLenInHalfOpen a x R + pathCost ins + segLenInHalfOpen (ins.getLast hins_ne) y R +
              pathSegLen (y :: ys) R := by
          rw [hcat, pathSegLen_append_cons]
          have hleft : pathSegLen ((a :: ins) ++ [y]) R =
              segLenInHalfOpen a x R + pathCost ins +
                segLenInHalfOpen (ins.getLast hins_ne) y R := by
            have hgen : ∀ (c : Plane) (cs : List Plane),
                pathSegLen (c :: cs ++ [y]) R =
                  pathSegLen (c :: cs) R +
                    segLenInHalfOpen ((c :: cs).getLast (List.cons_ne_nil _ _)) y R := by
              intro c cs
              induction cs generalizing c with
              | nil => simp [pathSegLen]
              | cons d ds ihs =>
                simp only [List.cons_append, pathSegLen] at ihs ⊢
                rw [ihs d]
                have hgl : (c :: d :: ds).getLast (List.cons_ne_nil _ _) =
                    (d :: ds).getLast (List.cons_ne_nil _ _) := rfl
                rw [hgl]; ring
            have htail : pathSegLen ((x :: ins_tl) ++ [y]) R =
                pathSegLen (x :: ins_tl) R + segLenInHalfOpen (ins.getLast hins_ne) y R := by
              simpa [hins_eq] using hgen x ins_tl
            have hstep1 : pathSegLen ((a :: ins) ++ [y]) R =
                segLenInHalfOpen a x R + pathSegLen ((x :: ins_tl) ++ [y]) R := by
              simp only [hins_eq, List.cons_append, pathSegLen]
            rw [hstep1, htail, ← hins_eq, pathSegLen_eq_pathCost_of_mem ins hins_mem]
            ring
          rw [hleft]
        refine ⟨P :: blocks_rem, ?_, ?_, ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQr
          · refine ⟨hP_ne, ?_, ?_⟩
            · simpa [P] using hu_bd
            · have : P.getLast hP_ne = v := by simp [P]
              rwa [this]
          · exact hbr_bd Q hQr
        · intro p hp hpR
          rw [hcat, List.mem_append, List.mem_cons] at hp
          rcases hp with (rfl | hp_ins) | hp_rem
          · exact absurd hpR ha
          · exact ⟨P, List.mem_cons_self, by simp [P, hp_ins]⟩
          · obtain ⟨Q, hQr, hpQ⟩ := hbr_cov p hp_rem hpR
            exact ⟨Q, List.mem_cons_of_mem _ hQr, hpQ⟩
        · simp only [List.map_cons, List.sum_cons]
          linarith
      · have hxs_len : xs.length ≤ n := by simp at hlen; omega
        have hlast_x : (x :: xs).getLast (List.cons_ne_nil _ _) ∉ R.halfOpen := by
          simpa using hlast
        obtain ⟨blocks, hbd, hcov, hcost⟩ := ih x xs hxs_len hxR hlast_x
        refine ⟨blocks, hbd, ?_, ?_⟩
        · intro p hp hpR
          rcases List.mem_cons.mp hp with rfl | hpxs
          · exact absurd hpR ha
          · exact hcov p hpxs hpR
        · simp only [pathSegLen]
          linarith [segLenInHalfOpen_nonneg a x R]

end PathDecompose

section BoundaryPatchSuperadd

/-- Single-rectangle patching bound: for any global tour `t` covering `S ⊆ R.halfOpen`,
`tspCost S ≤ pathSegLen (t ++ [t.head]) R + 3 * R.perim`. -/
private theorem single_rect_patch_bound {R : Rect} {S : Finset Plane}
    (hS : ∀ p ∈ S, p ∈ R.halfOpen) {a : Plane} {as : List Plane}
    (hcov : ∀ p ∈ S, p ∈ a :: as) :
    tspCost S ≤ pathSegLen ((a :: as) ++ [a]) R + 3 * R.perim := by
  classical
  have hperim_nn : 0 ≤ R.perim := by rw [Rect.perim_eq]; linarith [R.hw, R.hh]
  by_cases hcard : S.card ≤ 1
  · have hz : tspCost S = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, tspCost_empty]
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1; exact tspCost_singleton x
    rw [hz]; linarith [pathSegLen_nonneg ((a :: as) ++ [a]) R]
  · push Not at hcard
    by_cases hall : ∀ p ∈ a :: as, p ∈ R.halfOpen
    · have hmem_app : ∀ p ∈ (a :: as) ++ [a], p ∈ R.halfOpen := fun p hp ↦ by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hall p h1
        · rw [List.mem_singleton.mp h2]; exact hall a List.mem_cons_self
      calc tspCost S ≤ cycleCost (a :: as) := tspCost_le_cycleCost_of_subset hcov
        _ = pathCost ((a :: as) ++ [a]) := cycleCost_eq_pathCost_append_head a as
        _ = pathSegLen ((a :: as) ++ [a]) R := (pathSegLen_eq_pathCost_of_mem _ hmem_app).symm
        _ ≤ pathSegLen ((a :: as) ++ [a]) R + 3 * R.perim := by linarith
    · push Not at hall
      obtain ⟨v₀, hv₀_mem, hv₀_out⟩ := hall
      obtain ⟨u, v, huv⟩ := List.append_of_mem hv₀_mem
      -- Rotate the tour so it starts and ends at `v₀ ∉ R.halfOpen`.
      let rot : List Plane := v₀ :: (v ++ u)
      have hrot_cov : ∀ p ∈ S, p ∈ rot ++ [v₀] := fun p hp ↦ by
        have h1 := hcov p hp
        rw [huv] at h1
        simp only [rot, List.mem_append, List.mem_cons] at h1 ⊢
        tauto
      have hrot_seg : pathSegLen (rot ++ [v₀]) R = pathSegLen ((a :: as) ++ [a]) R := by
        -- Both are cyclic sums of `segLenInHalfOpen` over the same cyclic edge multiset.
        have hcyc_rot : ∀ (l₁ l₂ : List Plane) (x : Plane) (xs : List Plane),
            l₁ ++ x :: xs = a :: as →
            pathSegLen ((x :: xs ++ l₁) ++ [x]) R = pathSegLen ((a :: as) ++ [a]) R := by
          intro l₁ _ x xs heq
          cases l₁ with
          | nil =>
            simp only [List.nil_append] at heq
            obtain ⟨rfl, rfl⟩ := List.cons.inj heq
            simp
          | cons c cs =>
            have h1 : (a :: as) ++ [a] = (c :: cs) ++ x :: (xs ++ [c]) := by
              have hca : c = a := by
                have := congrArg List.head? heq; simpa using this
              rw [← heq, hca]; simp [List.append_assoc]
            have h2 : (x :: xs ++ c :: cs) ++ [x] = (x :: xs) ++ c :: (cs ++ [x]) := by
              simp [List.append_assoc]
            rw [h1, h2, pathSegLen_append_cons (c :: cs) x (xs ++ [c]),
              pathSegLen_append_cons (x :: xs) c (cs ++ [x])]
            have ha1 : ((c :: cs) ++ [x]) = c :: (cs ++ [x]) := rfl
            have ha2 : ((x :: xs) ++ [c]) = x :: (xs ++ [c]) := rfl
            rw [ha1, ha2]; ring
        simpa [rot, List.cons_append] using hcyc_rot u v v₀ v huv.symm
      have hrot_last : (rot ++ [v₀]).getLast (by simp [rot]) ∉ R.halfOpen := by
        simpa [rot] using hv₀_out
      obtain ⟨blocks, hbl_bd, hbl_cov, hbl_cost⟩ :=
        decompose_inside_blocks R ((v ++ u) ++ [v₀]).length v₀ ((v ++ u) ++ [v₀])
          le_rfl hv₀_out (by simpa [rot, List.cons_append] using hrot_last)
      set k := blocks.length
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hnil : blocks = [] := List.eq_nil_of_length_eq_zero (by omega)
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨P, hP, _⟩ := hbl_cov x (by simpa [rot] using hrot_cov x hx) (hS x hx)
        rw [hnil] at hP; simp at hP
      have hdiv_lt : ∀ idx : Fin (2 * k), idx.val / 2 < k := fun idx ↦
        Nat.div_lt_of_lt_mul (by linarith [idx.isLt])
      let rawPortal : Fin (2 * k) → Plane := fun idx ↦
        have hne_r : blocks[idx.val / 2]'(hdiv_lt idx) ≠ [] :=
          (hbl_bd _ (List.getElem_mem (hdiv_lt idx))).choose
        if idx.val % 2 = 0 then (blocks[idx.val / 2]'(hdiv_lt idx)).head hne_r
        else (blocks[idx.val / 2]'(hdiv_lt idx)).getLast hne_r
      have hraw_bd : ∀ idx : Fin (2 * k), R.OnBoundary (rawPortal idx) := fun idx ↦ by
        dsimp only [rawPortal]
        have hspec := (hbl_bd _ (List.getElem_mem (hdiv_lt idx))).choose_spec
        split_ifs
        · exact hspec.1
        · exact hspec.2
      choose θ₀ hθ₀_Icc hθ₀_eq using fun idx ↦ R.exists_perimMap_eq_of_onBoundary (hraw_bd idx)
      let e : Equiv.Perm (Fin (2 * k)) := Tuple.sort θ₀
      let θ : Fin (2 * k) → ℝ := θ₀ ∘ e
      have hθ_Icc : ∀ i : Fin (2 * k), θ i ∈ Set.Icc 0 R.perim := fun i ↦ hθ₀_Icc (e i)
      have hθ_mono : Monotone θ := Tuple.monotone_sort θ₀
      let portal : Fin (2 * k) → Plane := rawPortal ∘ e
      have hportal_eq : ∀ i : Fin (2 * k), R.perimMap (θ i) = portal i := fun i ↦ hθ₀_eq (e i)
      let rawPath : Fin (2 * k) → List Plane := fun idx ↦
        if idx.val % 2 = 0 then blocks[idx.val / 2]'(hdiv_lt idx)
        else (blocks[idx.val / 2]'(hdiv_lt idx)).reverse
      let pathOf : Fin (2 * k) → List Plane := rawPath ∘ e
      let flipFun : Fin (2 * k) → Fin (2 * k) := fun i ↦
        if h : i.val % 2 = 0 then ⟨i.val + 1, by have := i.isLt; omega⟩
        else ⟨i.val - 1, by have := i.isLt; omega⟩
      have hflip2 : ∀ i, flipFun (flipFun i) = i := fun i ↦ by
        have hi := i.isLt
        ext; dsimp only [flipFun]
        by_cases h : i.val % 2 = 0
        · simp only [h, ↓reduceDIte]
          have h' : ¬ (i.val + 1) % 2 = 0 := by omega
          simp only [h', ↓reduceDIte]; omega
        · simp only [h, ↓reduceDIte]
          have h' : (i.val - 1) % 2 = 0 := by omega
          simp only [h', ↓reduceDIte]; omega
      have hflip_ne : ∀ i, flipFun i ≠ i := fun i h ↦ by
        have hi := i.isLt
        have hv := congrArg Fin.val h
        dsimp only [flipFun] at hv
        by_cases he : i.val % 2 = 0
        · simp only [he, ↓reduceDIte] at hv; omega
        · simp only [he, ↓reduceDIte] at hv; omega
      let σ : Equiv.Perm (Fin (2 * k)) := ⟨flipFun, flipFun, hflip2, hflip2⟩
      let τ : Equiv.Perm (Fin (2 * k)) := (e.trans σ).trans e.symm
      have hτ2 : ∀ i, τ (τ i) = i := fun i ↦ by simp [τ, σ, hflip2]
      have hτne : ∀ i, τ i ≠ i := fun i h ↦ by
        have h1 : σ (e i) = e i := by
          have := congrArg e h
          simpa [τ] using this
        exact hflip_ne (e i) h1
      have hpath_ne : ∀ i, pathOf i ≠ [] := fun i ↦ by
        dsimp only [pathOf, Function.comp_apply, rawPath]
        have hne_r := (hbl_bd _ (List.getElem_mem (hdiv_lt (e i)))).choose
        split_ifs
        · exact hne_r
        · exact List.reverse_ne_nil_iff.mpr hne_r
      have hpath_rev : ∀ i, pathOf (τ i) = (pathOf i).reverse := fun i ↦ by
        have heτ : e (τ i) = σ (e i) := by simp [τ]
        dsimp only [pathOf, Function.comp_apply]
        rw [heτ]
        have hei := (e i).isLt
        by_cases he : (e i).val % 2 = 0
        · have hσ : σ (e i) = ⟨(e i).val + 1, by omega⟩ := by
            change flipFun (e i) = _; simp only [flipFun, he, ↓reduceDIte]
          rw [hσ]; dsimp only [rawPath]
          have hodd : ¬ ((e i).val + 1) % 2 = 0 := by omega
          have hdiv : ((e i).val + 1) / 2 = (e i).val / 2 := by omega
          simp only [he, hodd, ↓reduceIte, hdiv]
        · have hσ : σ (e i) = ⟨(e i).val - 1, by omega⟩ := by
            change flipFun (e i) = _; simp only [flipFun, he, ↓reduceDIte]
          rw [hσ]; dsimp only [rawPath]
          have heven : ((e i).val - 1) % 2 = 0 := by omega
          have hdiv : ((e i).val - 1) / 2 = (e i).val / 2 := by omega
          simp only [he, heven, ↓reduceIte, hdiv, List.reverse_reverse]
      have hpath_head : ∀ i, (pathOf i).head (hpath_ne i) = portal i := fun i ↦ by
        dsimp only [pathOf, portal, Function.comp_apply, rawPath, rawPortal]
        split_ifs with h
        · rfl
        · simp [List.head_reverse]
      have hpath_last : ∀ i, (pathOf i).getLast (hpath_ne i) = portal (τ i) := fun i ↦ by
        have h1 := hpath_head (τ i)
        simp only [hpath_rev i, List.head_reverse] at h1
        exact h1
      obtain ⟨comps, hcomps_cov, hcomps_hit, hcomps_cost⟩ :=
        two_involutions_cycle_decomp τ σ hτ2 hflip2 hτne hflip_ne portal pathOf
          hpath_ne hpath_head hpath_last hpath_rev
      have hsplit2 : ∀ f : Fin (2 * k) → ℝ,
          ∑ idx : Fin (2 * k), f idx =
            ∑ r : Fin k, (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩) := by
        intro f
        have hbij : (Finset.univ : Finset (Fin (2 * k))) =
            Finset.univ.image (fun r : Fin k ↦ (⟨2 * r.val, by omega⟩ : Fin (2 * k))) ∪
            Finset.univ.image (fun r : Fin k ↦ (⟨2 * r.val + 1, by omega⟩ : Fin (2 * k))) := by
          ext idx
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
          have hi := idx.isLt
          by_cases h : idx.val % 2 = 0
          · left; exact ⟨⟨idx.val / 2, hdiv_lt idx⟩, Fin.ext (by dsimp only; omega)⟩
          · right; exact ⟨⟨idx.val / 2, hdiv_lt idx⟩, Fin.ext (by dsimp only; omega)⟩
        have hdisj : Disjoint
            (Finset.univ.image (fun r : Fin k ↦ (⟨2 * r.val, by omega⟩ : Fin (2 * k))))
            (Finset.univ.image (fun r : Fin k ↦ (⟨2 * r.val + 1, by omega⟩ : Fin (2 * k)))) := by
          rw [Finset.disjoint_left]
          intro idx h1 h2
          obtain ⟨r1, _, hr1⟩ := Finset.mem_image.mp h1
          obtain ⟨r2, _, hr2⟩ := Finset.mem_image.mp h2
          have hv1 := congrArg Fin.val hr1
          have hv2 := congrArg Fin.val hr2
          dsimp at hv1 hv2; omega
        have hinj0 : ∀ a ∈ (Finset.univ : Finset (Fin k)), ∀ b ∈ (Finset.univ : Finset (Fin k)),
            (⟨2 * a.val, by omega⟩ : Fin (2 * k)) = ⟨2 * b.val, by omega⟩ → a = b :=
          fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        have hinj1 : ∀ a ∈ (Finset.univ : Finset (Fin k)), ∀ b ∈ (Finset.univ : Finset (Fin k)),
            (⟨2 * a.val + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * b.val + 1, by omega⟩ → a = b :=
          fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        rw [hbij, Finset.sum_union hdisj, Finset.sum_image hinj0, Finset.sum_image hinj1,
          ← Finset.sum_add_distrib]
      have hsum_paths : ∑ i : Fin (2 * k), pathCost (pathOf i) =
          2 * (blocks.map pathCost).sum := by
        change ∑ i : Fin (2 * k), pathCost (rawPath (e i)) = _
        rw [Equiv.sum_comp e (fun idx ↦ pathCost (rawPath idx)), hsplit2]
        have hterm : ∀ r : Fin k,
            pathCost (rawPath ⟨2 * r.val, by omega⟩) +
              pathCost (rawPath ⟨2 * r.val + 1, by omega⟩) =
              2 * pathCost (blocks[r.val]) := fun r ↦ by
          dsimp only [rawPath]
          have h0 : (2 * r.val) % 2 = 0 := by omega
          have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
          have hd0 : (2 * r.val) / 2 = r.val := by omega
          have hd1 : (2 * r.val + 1) / 2 = r.val := by omega
          simp only [h0, h1, ↓reduceIte, hd0, hd1, pathCost_reverse]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        have hmap : blocks.map pathCost = List.ofFn (fun r : Fin k ↦ pathCost (blocks[r.val])) := by
          apply List.ext_getElem <;> simp [k]
        rw [hmap, List.sum_ofFn]
      have hsum_match : ∑ i : Fin (2 * k), dist (portal i) (portal (σ i)) ≤ 2 * R.perim := by
        have hsplit : ∑ i : Fin (2 * k), dist (portal i) (portal (σ i)) =
            ∑ r : Fin k, (dist (portal ⟨2 * r.val, by omega⟩) (portal ⟨2 * r.val + 1, by omega⟩) +
              dist (portal ⟨2 * r.val + 1, by omega⟩) (portal ⟨2 * r.val, by omega⟩)) := by
          rw [hsplit2]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hσ0 : σ ⟨2 * r.val, by omega⟩ = ⟨2 * r.val + 1, by omega⟩ := by
            ext
            change (flipFun ⟨2 * r.val, by omega⟩).val = _
            have h0 : (2 * r.val) % 2 = 0 := by omega
            simp only [flipFun, h0, ↓reduceDIte]
          have hσ1 : σ ⟨2 * r.val + 1, by omega⟩ = ⟨2 * r.val, by omega⟩ := by
            ext
            change (flipFun ⟨2 * r.val + 1, by omega⟩).val = _
            have h1 : ¬ (2 * r.val + 1) % 2 = 0 := by omega
            simp only [flipFun, h1, ↓reduceDIte]
            omega
          rw [hσ0, hσ1]
        let stepDiff (j : ℕ) : ℝ :=
          if h : j < 2 * k - 1 then θ ⟨j + 1, by omega⟩ - θ ⟨j, by omega⟩ else 0
        have htele : ∀ t : ℕ, (ht : t ≤ 2 * k - 1) →
            ∑ j ∈ Finset.range t, stepDiff j = θ ⟨t, by omega⟩ - θ ⟨0, by omega⟩ := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t ih =>
            intro ht
            rw [Finset.sum_range_succ, ih (by omega)]
            have hlt : t < 2 * k - 1 := by omega
            simp only [stepDiff, hlt, ↓reduceDIte]
            ring
        have hsum_even : ∑ r : Fin k,
            (θ ⟨2 * r.val + 1, by omega⟩ - θ ⟨2 * r.val, by omega⟩) ≤ R.perim := by
          have hle_all : ∑ r : Fin k,
              (θ ⟨2 * r.val + 1, by omega⟩ - θ ⟨2 * r.val, by omega⟩) ≤
              ∑ j ∈ Finset.range (2 * k - 1), stepDiff j := by
            have hinj : Function.Injective (fun r : Fin k ↦ 2 * r.val) :=
              fun a b h ↦ Fin.ext (by dsimp only at h; omega)
            have hcongr1 : ∑ r : Fin k,
                (θ ⟨2 * r.val + 1, by omega⟩ - θ ⟨2 * r.val, by omega⟩) =
                ∑ r : Fin k, stepDiff (2 * r.val) :=
              Finset.sum_congr rfl fun r _ ↦ by
                have hlt : 2 * r.val < 2 * k - 1 := by omega
                simp only [stepDiff, hlt, ↓reduceDIte]
            rw [hcongr1, ← Finset.sum_image (fun a _ b _ h ↦ hinj h)]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro j hj
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
              exact Finset.mem_range.mpr (by omega)
            · intro j _ _
              dsimp only [stepDiff]
              split_ifs with h
              · exact sub_nonneg.mpr (hθ_mono (show (⟨j, by omega⟩ : Fin (2 * k)) ≤
                  ⟨j + 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)))
              · exact le_rfl
          rw [htele (2 * k - 1) le_rfl] at hle_all
          linarith [(hθ_Icc ⟨2 * k - 1, by omega⟩).2, (hθ_Icc ⟨0, by omega⟩).1]
        rw [hsplit]
        have hpair_le : ∑ r : Fin k,
            (dist (portal ⟨2 * r.val, by omega⟩) (portal ⟨2 * r.val + 1, by omega⟩) +
              dist (portal ⟨2 * r.val + 1, by omega⟩) (portal ⟨2 * r.val, by omega⟩)) ≤
            ∑ r : Fin k, 2 * (θ ⟨2 * r.val + 1, by omega⟩ - θ ⟨2 * r.val, by omega⟩) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [dist_comm (portal ⟨2 * r.val + 1, by omega⟩), ← hportal_eq, ← hportal_eq]
          have hle := hθ_mono (show (⟨2 * r.val, by omega⟩ : Fin (2 * k)) ≤
            ⟨2 * r.val + 1, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by omega))
          have hd := R.dist_perimMap_le hle
          linarith
        rw [← Finset.mul_sum] at hpair_le
        linarith
      have hcomps_le : (comps.map fun c ↦ cycleCost c.1).sum ≤
          (blocks.map pathCost).sum + R.perim := by
        rw [Finset.sum_add_distrib, hsum_paths] at hcomps_cost
        linarith
      -- Now merge all cycle components along `0, 1, ..., 2k - 1` using `tspCost_union_le_of_mem`.
      let m := comps.length
      have hcomp_idx : ∀ i : Fin (2 * k), ∃ idx : Fin m, i ∈ (comps[idx.val]).2 := fun i ↦ by
        obtain ⟨c, hc, hic⟩ := hcomps_hit i
        obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hc
        exact ⟨⟨idx, hlt⟩, hic⟩
      choose compOf hcompOf using hcomp_idx
      let V : Fin m → Finset Plane := fun j ↦ (comps[j.val]).1.toFinset
      have hV_cost : ∀ j : Fin m, tspCost (V j) ≤ cycleCost (comps[j.val]).1 := fun j ↦
        tspCost_le_cycleCost_of_subset fun p hp ↦ List.mem_toFinset.mp hp
      have hV_portal : ∀ i : Fin (2 * k), portal i ∈ V (compOf i) := fun i ↦
        List.mem_toFinset.mpr (hcomps_cov _ (List.getElem_mem _) i (hcompOf i)).1
      have hmerge : ∀ t : ℕ, (ht : t < 2 * k) →
          ∃ A : Finset (Fin m),
            (∀ j : ℕ, (hj : j ≤ t) → compOf ⟨j, by omega⟩ ∈ A) ∧
            tspCost (A.biUnion V) ≤
              (∑ j ∈ A, cycleCost (comps[j.val]).1) +
                2 * (θ ⟨t, ht⟩ - θ ⟨0, by omega⟩) := by
        intro t
        induction t with
        | zero =>
          intro ht
          refine ⟨{compOf ⟨0, ht⟩}, ?_, ?_⟩
          · intro j hj
            have : j = 0 := by omega
            subst this; exact Finset.mem_singleton_self _
          · simp only [Finset.singleton_biUnion, Finset.sum_singleton, sub_self, mul_zero, add_zero]
            exact hV_cost _
        | succ t ih =>
          intro ht
          obtain ⟨A, hA_cov, hA_cost⟩ := ih (by omega)
          have hstep_dist : dist (portal ⟨t, by omega⟩) (portal ⟨t + 1, ht⟩) ≤
              θ ⟨t + 1, ht⟩ - θ ⟨t, by omega⟩ := by
            rw [← hportal_eq, ← hportal_eq]
            exact R.dist_perimMap_le (hθ_mono (Fin.mk_le_mk.mpr (by omega)))
          by_cases hmem : compOf ⟨t + 1, ht⟩ ∈ A
          · refine ⟨A, ?_, ?_⟩
            · intro j hj
              by_cases hjeq : j = t + 1
              · subst hjeq; exact hmem
              · exact hA_cov j (by omega)
            · have hnn : 0 ≤ θ ⟨t + 1, ht⟩ - θ ⟨t, by omega⟩ :=
                sub_nonneg.mpr (hθ_mono (Fin.mk_le_mk.mpr (by omega)))
              linarith
          · refine ⟨insert (compOf ⟨t + 1, ht⟩) A, ?_, ?_⟩
            · intro j hj
              by_cases hjeq : j = t + 1
              · subst hjeq; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hA_cov j (by omega))
            · rw [Finset.biUnion_insert, Finset.sum_insert hmem]
              have ha_in : portal ⟨t, by omega⟩ ∈ A.biUnion V :=
                Finset.mem_biUnion.mpr ⟨compOf ⟨t, by omega⟩, hA_cov t le_rfl, hV_portal _⟩
              have hb_in : portal ⟨t + 1, ht⟩ ∈ V (compOf ⟨t + 1, ht⟩) := hV_portal _
              have hunion := tspCost_union_le_of_mem hb_in ha_in
              rw [dist_comm] at hunion
              linarith [hV_cost (compOf ⟨t + 1, ht⟩)]
      obtain ⟨A, hA_cov, hA_cost⟩ := hmerge (2 * k - 1) (by omega)
      have hS_sub : S ⊆ A.biUnion V := by
        intro p hpS
        obtain ⟨P, hP_mem, hpP⟩ := hbl_cov p (by simpa [rot] using hrot_cov p hpS) (hS p hpS)
        obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hP_mem
        let idx₀ : Fin (2 * k) := ⟨2 * r, by omega⟩
        let i : Fin (2 * k) := e.symm idx₀
        have hi_path : pathOf i = blocks[r] := by
          dsimp only [pathOf, Function.comp_apply, i]
          rw [Equiv.apply_symm_apply]
          dsimp only [rawPath, idx₀]
          have h0 : (2 * r) % 2 = 0 := by omega
          have hd : (2 * r) / 2 = r := by omega
          simp [h0, hd]
        have hp_in_V : p ∈ V (compOf i) := by
          rw [← hi_path] at hpP
          exact List.mem_toFinset.mpr
            ((hcomps_cov _ (List.getElem_mem _) i (hcompOf i)).2 p hpP)
        exact Finset.mem_biUnion.mpr ⟨compOf i, hA_cov i.val (by omega), hp_in_V⟩
      have hsum_A : ∑ j ∈ A, cycleCost (comps[j.val]).1 ≤
          (comps.map fun c ↦ cycleCost c.1).sum := by
        have hle_univ : ∑ j ∈ A, cycleCost (comps[j.val]).1 ≤
            ∑ j : Fin m, cycleCost (comps[j.val]).1 :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ cycleCost_nonneg _
        have heq_list : ∑ j : Fin m, cycleCost (comps[j.val]).1 =
            (comps.map fun c ↦ cycleCost c.1).sum := by
          rw [← List.sum_ofFn (f := fun j : Fin m ↦ cycleCost (comps[j.val]).1)]
          congr 1
          apply List.ext_getElem <;> simp [m]
        linarith
      have hθ_diff : θ ⟨2 * k - 1, by omega⟩ - θ ⟨0, by omega⟩ ≤ R.perim := by
        linarith [(hθ_Icc ⟨2 * k - 1, by omega⟩).2, (hθ_Icc ⟨0, by omega⟩).1]
      have hbl_cost' : (blocks.map pathCost).sum ≤ pathSegLen ((a :: as) ++ [a]) R := by
        rw [← hrot_seg]
        simpa [rot, List.cons_append] using hbl_cost
      calc tspCost S ≤ tspCost (A.biUnion V) := tspCost_mono hS_sub
        _ ≤ (∑ j ∈ A, cycleCost (comps[j.val]).1) +
              2 * (θ ⟨2 * k - 1, by omega⟩ - θ ⟨0, by omega⟩) := hA_cost
        _ ≤ pathSegLen ((a :: as) ++ [a]) R + 3 * R.perim := by linarith

/-- Boundary-patching superadditivity across pairwise disjoint half-open rectangles:
if `Fj j ⊆ F` and `Fj j ⊆ (R j).halfOpen` for each `j ∈ J`, then
`∑ j ∈ J, tspCost (Fj j) ≤ tspCost F + 3 * ∑ j ∈ J, (R j).perim`. -/
theorem tspCost_disjoint_rects_superadd {ι : Type*} (J : Finset ι)
    (R : ι → Rect)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (R i).halfOpen (R j).halfOpen)
    (F : Finset Plane) (Fj : ι → Finset Plane)
    (hFj_sub : ∀ j ∈ J, Fj j ⊆ F)
    (hFj_mem : ∀ j ∈ J, ∀ p ∈ Fj j, p ∈ (R j).halfOpen) :
    ∑ j ∈ J, tspCost (Fj j) ≤ tspCost F + 3 * ∑ j ∈ J, (R j).perim := by
  have hperim_sum_nn : 0 ≤ ∑ j ∈ J, (R j).perim :=
    Finset.sum_nonneg fun j _ ↦ by rw [Rect.perim_eq]; linarith [(R j).hw, (R j).hh]
  obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour F
  cases t with
  | nil =>
    have hFempty : F = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; exact List.not_mem_nil (((isTSPTour_iff.mp ht).2 p).2 hp)
    have hzero : ∀ j ∈ J, tspCost (Fj j) = 0 := fun j hj ↦ by
      have : Fj j = ∅ := Finset.subset_empty.mp (hFempty ▸ hFj_sub j hj)
      rw [this, tspCost_empty]
    rw [Finset.sum_eq_zero hzero, ← hct]
    simp; linarith
  | cons a as =>
    have hcov_j : ∀ j ∈ J, ∀ p ∈ Fj j, p ∈ a :: as := fun j hj p hp ↦
      ((isTSPTour_iff.mp ht).2 p).2 (hFj_sub j hj hp)
    have hle_j : ∀ j ∈ J,
        tspCost (Fj j) ≤ pathSegLen ((a :: as) ++ [a]) (R j) + 3 * (R j).perim := fun j hj ↦
      single_rect_patch_bound (hFj_mem j hj) (hcov_j j hj)
    have hsum1 : ∑ j ∈ J, tspCost (Fj j) ≤
        (∑ j ∈ J, pathSegLen ((a :: as) ++ [a]) (R j)) + 3 * ∑ j ∈ J, (R j).perim := by
      calc ∑ j ∈ J, tspCost (Fj j)
          ≤ ∑ j ∈ J, (pathSegLen ((a :: as) ++ [a]) (R j) + 3 * (R j).perim) :=
            Finset.sum_le_sum hle_j
        _ = (∑ j ∈ J, pathSegLen ((a :: as) ++ [a]) (R j)) + 3 * ∑ j ∈ J, (R j).perim := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum2 : ∑ j ∈ J, pathSegLen ((a :: as) ++ [a]) (R j) ≤ tspCost F := by
      calc ∑ j ∈ J, pathSegLen ((a :: as) ++ [a]) (R j)
          ≤ pathCost ((a :: as) ++ [a]) := sum_pathSegLen_le J R hdisj ((a :: as) ++ [a])
        _ = cycleCost (a :: as) := (cycleCost_eq_pathCost_append_head a as).symm
        _ = tspCost F := hct
    linarith

end BoundaryPatchSuperadd

end Papers.arxiv_2109_06958

