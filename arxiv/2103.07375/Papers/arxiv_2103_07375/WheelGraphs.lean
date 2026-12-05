module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunjeong Yi, "On the edge dimension and
   fractional edge dimension of graphs", arXiv:2103.07375, https://arxiv.org/abs/2103.07375.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07375.CyclePetersen
public import PaperLib.Combinatorics.FailedZeroForcing.Products

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Fractional Metric and Fractional Edge Dimensions of Wheel Graphs

This module formalizes the exact evaluations of $\dim_f(W_n)$ and $\mathrm{edim}_f(W_n)$ for
wheel graphs $W_n = K_1 + C_{n-1}$ ($n \ge 4$) in Section 3 of Eunjeong Yi, *On the edge
dimension and fractional edge dimension of graphs* (`arXiv:2103.07375v1`):

* $\dim_f(W_n) = 2$ for $n \in \{4, 5\}$, $3 / 2$ for $n = 6$, and $(n - 1) / 4$ for $n \ge 7$.
* $\mathrm{edim}_f(W_n) = n / 2$ for $n \in \{4, 5\}$ and $(n - 1) / 2$ for $n \ge 6$.
* Strict separation $\dim_f(W_n) < \mathrm{edim}_f(W_n)$ for every $n \ge 5$.

## Main declarations

* `wheelGraph_fractionalMetricDim_eq`
* `wheelGraph_fractionalEdgeMetricDim_eq`
* `wheelGraph_dim_frac_lt_edim_frac`

## Source correspondence

* Section 3 (`main.tex:742-748`, `\label{dim_frac_graph}`(d)):
  `wheelGraph_fractionalMetricDim_eq`.
* Section 3 (`main.tex:855-877`): `wheelGraph_fractionalEdgeMetricDim_eq`,
  `wheelGraph_dim_frac_lt_edim_frac`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_07375

open SimpleGraph

/-! ### 3. Wheel Graphs $W_n = K_1 + C_{n-1}$ ($n \ge 4$) -/

section Wheels

private lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  by_cases hle : b.val ≤ a.val
  · simp only [hle, ↓reduceIte]
    exact Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hle)
  · simp only [hle, ↓reduceIte]
    have hlt : a < b := Fin.lt_def.mpr (by omega)
    have hc := Fin.coe_sub_iff_lt.mpr hlt
    omega

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
  by_cases h : x.val + 1 < n
  · simp [h, Nat.mod_eq_of_lt h]
  · simp [show x.val + 1 = n by omega]

private def wheelDist {m : ℕ} (x y : Option (Fin m)) : ℕ :=
  match x, y with
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some i, some j => if i = j then 0 else if (cycleGraph m).Adj i j then 1 else 2

private lemma wheelGraph_dist_eq {m : ℕ} :
    ∀ x y : Option (Fin m), (wheelGraph m).dist x y = wheelDist x y := by
  refine (connected_and_dist_eq_of_step (wheelGraph m) wheelDist
    (fun v ↦ by cases v <;> simp [wheelDist]) ?_ ?_).2
  · intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact (huv rfl).elim
      | some j => exact ⟨some j, trivial, by simp [wheelDist]⟩
    | some i =>
      cases v with
      | none => exact ⟨none, trivial, by simp [wheelDist]⟩
      | some j =>
        have hij : i ≠ j := fun h ↦ huv (congrArg some h)
        by_cases hadj : (cycleGraph m).Adj i j
        · exact ⟨some j, hadj, by simp [wheelDist, hij, hadj]⟩
        · exact ⟨none, trivial, by simp [wheelDist, hij, hadj]⟩
  · intro u w v hadj
    cases u with
    | none =>
      cases w with
      | none => exact hadj.elim
      | some k =>
        cases v with
        | none => dsimp [wheelDist]; omega
        | some j => dsimp [wheelDist]; split_ifs <;> omega
    | some i =>
      cases w with
      | none =>
        cases v with
        | none => dsimp [wheelDist]; omega
        | some j => dsimp [wheelDist]; split_ifs <;> omega
      | some k =>
        cases v with
        | none => dsimp [wheelDist]; omega
        | some j =>
          dsimp [wheelDist]
          by_cases h1 : i = j
          · simp [h1]
          · by_cases h2 : (cycleGraph m).Adj i j
            · simp [h1, h2]
            · by_cases h3 : k = j
              · subst h3; exact (h2 hadj).elim
              · simp only [h1, h2, h3, ↓reduceIte]
                split_ifs <;> omega

private def wheelRot {m : ℕ} (hm : 3 ≤ m) (k : Fin m) : wheelGraph m ≃g wheelGraph m where
  toEquiv := Equiv.optionCongr (cycleRot hm k).toEquiv
  map_rel_iff' {x y} := by
    cases x with
    | none => cases y <;> simp
    | some i =>
      cases y with
      | none => simp
      | some j => exact (cycleRot hm k).map_adj_iff

/-- For the wheel graph $W_n = K_1 + C_{n-1}$ of order $n \ge 4$ (`wheelGraph (n - 1)`),
$\dim_f(W_n) = 2$ if $n \in \{4, 5\}$, $3 / 2$ if $n = 6$, and $(n - 1) / 4$ if $n \ge 7$. -/
theorem wheelGraph_fractionalMetricDim_eq {n : ℕ} (hn : 4 ≤ n) :
    (wheelGraph (n - 1)).fractionalMetricDim =
      if n = 4 ∨ n = 5 then 2 else if n = 6 then 3 / 2 else ((n : ℝ) - 1) / 4 := by
  classical
  rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n) with rfl | rfl | rfl | hn7
  · -- n = 4: wheelGraph 3 ≃g completeGraph (Fin 4)
    simp only [true_or, ↓reduceIte]
    rw [wheelGraphThreeIsoFinFour.fractionalMetricDim_eq]
    apply le_antisymm
    · exact (completeGraph (Fin 4)).fractionalMetricDim_le_half_card.trans_eq (by norm_num)
    · refine (completeGraph (Fin 4)).le_fractionalMetricDim_of_forall fun g hg ↦ ?_
      have h := half_card_le_sum_of_forall_one_le_add (S := (Finset.univ : Finset (Fin 4)))
        (by decide) fun x _ y _ hxy ↦ hg.one_le_add_of_isTwin
          ((isTwin_iff_forall_adj_of_ne (completeGraph (Fin 4)) x y).mpr
            ⟨hxy, fun w hwx hwy ↦ by simp [hwx.symm, hwy.symm]⟩)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      linarith
  · -- n = 5 (wheelGraph 4)
    simp only [show ¬(5 = 4) by decide, false_or, ↓reduceIte]
    have hd := wheelGraph_dist_eq (m := 4)
    have hconn := connected_wheelGraph 4
    apply le_antisymm
    · let h : Option (Fin 4) → ℝ := fun o ↦ match o with | none => 0 | some _ => 1 / 2
      have rim_ge2 : ∀ x y : Option (Fin 4), x ≠ y →
          2 ≤ ((Finset.univ : Finset (Fin 4)).filter fun i ↦
            wheelDist (some i) x ≠ wheelDist (some i) y).card := by
        decide
      have hh_res : (wheelGraph 4).IsResolvingFun h :=
        ⟨fun o ↦ by cases o <;> norm_num [h], fun x y hxy ↦ by
          have hsub : ((Finset.univ : Finset (Fin 4)).filter fun i ↦
              wheelDist (some i) x ≠ wheelDist (some i) y).image some ⊆
              (wheelGraph 4).vertexResolvingFinset x y := by
            intro z hz
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
            rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
              hconn.mem_vertexResolvingSet_iff_dist, hd, hd]
            exact (Finset.mem_filter.mp hi).2
          have hc : (2 : ℝ) ≤ (((Finset.univ : Finset (Fin 4)).filter fun i ↦
              wheelDist (some i) x ≠ wheelDist (some i) y).card : ℝ) := by
            exact_mod_cast rim_ge2 x y hxy
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (f := h) (fun o _ _ ↦ by cases o <;> norm_num [h])
          rw [Finset.sum_image (fun _ _ _ _ h' ↦ Option.some.inj h')] at hle
          simp only [h, Finset.sum_const, nsmul_eq_mul] at hle
          linarith⟩
      refine ((wheelGraph 4).fractionalMetricDim_le_sum hh_res).trans_eq ?_
      simp [h, Fintype.sum_option]
      norm_num
    · refine (wheelGraph 4).le_fractionalMetricDim_of_forall fun g hg ↦ ?_
      have ht02 : (wheelGraph 4).IsTwin (some 0) (some 2) :=
        (isTwin_iff_forall_adj_of_ne _ _ _).mpr
          ⟨by decide, fun w hw1 hw2 ↦ by fin_cases w <;> revert hw1 hw2 <;> decide⟩
      have ht13 : (wheelGraph 4).IsTwin (some 1) (some 3) :=
        (isTwin_iff_forall_adj_of_ne _ _ _).mpr
          ⟨by decide, fun w hw1 hw2 ↦ by fin_cases w <;> revert hw1 hw2 <;> decide⟩
      have h1 := hg.one_le_add_of_isTwin ht02
      have h2 := hg.one_le_add_of_isTwin ht13
      have h0 := hg.nonneg none
      have hsum : ∑ v : Option (Fin 4), g v =
          g none + (g (some 0) + g (some 1) + g (some 2) + g (some 3)) := by
        simp only [Fintype.sum_option, Fin.sum_univ_four]
      linarith
  · -- n = 6 (wheelGraph 5)
    simp only [show ¬(6 = 4 ∨ 6 = 5) by decide, ↓reduceIte]
    have hd := wheelGraph_dist_eq (m := 5)
    have hconn := connected_wheelGraph 5
    apply le_antisymm
    · let h : Option (Fin 5) → ℝ := fun _ ↦ 1 / 4
      have all_ge4 : ∀ x y : Option (Fin 5), x ≠ y →
          4 ≤ ((Finset.univ : Finset (Option (Fin 5))).filter fun z ↦
            wheelDist z x ≠ wheelDist z y).card := by
        decide
      have hh_res : (wheelGraph 5).IsResolvingFun h :=
        ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun x y hxy ↦ by
          have hfilt : (wheelGraph 5).vertexResolvingFinset x y =
              Finset.univ.filter fun z ↦ wheelDist z x ≠ wheelDist z y := by
            ext z
            simp [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
              hconn.mem_vertexResolvingSet_iff_dist, hd]
          have hc : (4 : ℝ) ≤ (((wheelGraph 5).vertexResolvingFinset x y).card : ℝ) := by
            rw [hfilt]; exact_mod_cast all_ge4 x y hxy
          simp only [h, Finset.sum_const, nsmul_eq_mul]
          linarith⟩
      refine ((wheelGraph 5).fractionalMetricDim_le_sum hh_res).trans_eq ?_
      simp [h, Fintype.card_option]
      norm_num
    · refine (wheelGraph 5).le_fractionalMetricDim_of_forall fun g hg ↦ ?_
      have hub_rv : ∀ i : Fin 5,
          1 ≤ g none + g (some i) + g (some (i + 2)) + g (some (i + 3)) := fun i ↦ by
        have hset : (wheelGraph 5).vertexResolvingFinset none (some i) =
            ({none, some i, some (i + 2), some (i + 3)} : Finset (Option (Fin 5))) := by
          ext z
          rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist, hd, hd]
          fin_cases i <;> fin_cases z <;> decide
        have h1 := hg.one_le_sum (show (none : Option (Fin 5)) ≠ some i by simp)
        rw [hset] at h1
        fin_cases i <;>
          (rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_pair (by decide)] at h1; linarith)
      have rim_rv : ∀ i : Fin 5,
          1 ≤ g (some i) + g (some (i + 1)) + g (some (i + 2)) + g (some (i + 4)) := fun i ↦ by
        have hne : (some i : Option (Fin 5)) ≠ some (i + 1) := by fin_cases i <;> decide
        have hset : (wheelGraph 5).vertexResolvingFinset (some i) (some (i + 1)) =
            ({some i, some (i + 1), some (i + 2), some (i + 4)} : Finset (Option (Fin 5))) := by
          ext z
          rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist, hd, hd]
          fin_cases i <;> fin_cases z <;> decide
        have h1 := hg.one_le_sum hne
        rw [hset] at h1
        fin_cases i <;>
          (rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_pair (by decide)] at h1; linarith)
      have hA := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hub_rv i
      have hB := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ rim_rv i
      have sh1 : ∑ i : Fin 5, g (some (i + 1)) = ∑ i : Fin 5, g (some i) :=
        Equiv.sum_comp (Equiv.addRight 1) (fun i ↦ g (some i))
      have sh2 : ∑ i : Fin 5, g (some (i + 2)) = ∑ i : Fin 5, g (some i) :=
        Equiv.sum_comp (Equiv.addRight 2) (fun i ↦ g (some i))
      have sh3 : ∑ i : Fin 5, g (some (i + 3)) = ∑ i : Fin 5, g (some i) :=
        Equiv.sum_comp (Equiv.addRight 3) (fun i ↦ g (some i))
      have sh4 : ∑ i : Fin 5, g (some (i + 4)) = ∑ i : Fin 5, g (some i) :=
        Equiv.sum_comp (Equiv.addRight 4) (fun i ↦ g (some i))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, mul_one, sh1, sh2, sh3, sh4] at hA hB
      have htot : ∑ v : Option (Fin 5), g v = g none + ∑ i : Fin 5, g (some i) :=
        Fintype.sum_option g
      linarith
  · -- n ≥ 7: m = n - 1 ≥ 6
    simp only [show ¬(n = 4 ∨ n = 5) by omega, show ¬(n = 6) by omega, ↓reduceIte]
    let m := n - 1
    have hm : 6 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    have hd := wheelGraph_dist_eq (m := m)
    have hconn := connected_wheelGraph m
    obtain ⟨_, hcdist⟩ := cycleGraph_connected_and_dist (n := m) (by omega)
    have adj_iff_cdist : ∀ i j : Fin m, (cycleGraph m).Adj i j ↔ (cycleGraph m).dist i j = 1 := by
      intro i j
      refine ⟨fun h ↦ dist_eq_one_iff_adj.mpr h, fun h ↦ ?_⟩
      rw [hcdist] at h
      have h1 : (j - i).val = 1 ∨ (i - j).val = 1 := by omega
      rcases h1 with h1 | h1
      · have hj : j = i + 1 := by
          have : j - i = 1 := Fin.ext (by rw [h1, Fin.val_one' m, Nat.mod_eq_of_lt (by omega)])
          simp [← this]
        exact hj ▸ TauCeti.cycleGraph_adj_add_one (by omega) i
      · have hi : i = j + 1 := by
          have : i - j = 1 := Fin.ext (by rw [h1, Fin.val_one' m, Nat.mod_eq_of_lt (by omega)])
          simp [← this]
        exact (hi ▸ TauCeti.cycleGraph_adj_add_one (by omega) j).symm
    change (wheelGraph m).fractionalMetricDim = ((n : ℝ) - 1) / 4
    have hmR : (m : ℝ) = (n : ℝ) - 1 := by
      dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← hmR]
    apply le_antisymm
    · -- Upper bound: h(none) = 0, h(some i) = 1/4!
      let h : Option (Fin m) → ℝ := fun o ↦ match o with | none => 0 | some _ => 1 / 4
      have rim_ge4 : ∀ x y : Option (Fin m), x ≠ y →
          4 ≤ ((Finset.univ : Finset (Fin m)).filter fun z ↦
            wheelDist (some z) x ≠ wheelDist (some z) y).card := by
        intro x y hxy
        have symm_filter : ∀ a b : Option (Fin m),
            ((Finset.univ : Finset (Fin m)).filter fun z ↦
              wheelDist (some z) a ≠ wheelDist (some z) b) =
            ((Finset.univ : Finset (Fin m)).filter fun z ↦
              wheelDist (some z) b ≠ wheelDist (some z) a) := by
          intro a b; ext z; simp [ne_comm]
        have hub_case : ∀ i : Fin m,
            4 ≤ ((Finset.univ : Finset (Fin m)).filter fun z ↦
              wheelDist (some z) none ≠ wheelDist (some z) (some i)).card := by
          intro i
          -- Every z ∉ {i - 1, i + 1} resolves none vs some i!
          let S : Finset (Fin m) := (Finset.univ.erase (i - 1)).erase (i + 1)
          have hS_sub : S ⊆ Finset.univ.filter fun z ↦
              wheelDist (some z) none ≠ wheelDist (some z) (some i) := by
            intro z hz
            have hz1 : z ≠ i + 1 := (Finset.mem_erase.mp hz).1
            have hz2 : z ≠ i - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ z, ?_⟩
            dsimp [wheelDist]
            by_cases hzi : z = i
            · simp [hzi]
            · have hnot_adj : ¬ (cycleGraph m).Adj z i := fun ha ↦ by
                rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha with rfl | rfl
                · exact hz2 (by abel)
                · exact hz1 rfl
              simp [hzi, hnot_adj]
          have hle1 := Finset.card_erase_le (s := Finset.univ.erase (i - 1)) (a := i + 1)
          have hc1 : (Finset.univ.erase (i - 1) : Finset (Fin m)).card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have hc2 : m - 2 ≤ S.card := by
            have := Finset.card_erase_add_one (s := Finset.univ.erase (i - 1)) (a := i + 1)
            by_cases hm_in : i + 1 ∈ Finset.univ.erase (i - 1)
            · have hEq := Finset.card_erase_of_mem hm_in
              dsimp [S]; omega
            · have hEq := Finset.erase_eq_of_notMem hm_in
              dsimp [S]; rw [hEq, hc1]; omega
          have := Finset.card_le_card hS_sub
          omega
        cases x with
        | none =>
          cases y with
          | none => exact (hxy rfl).elim
          | some i => exact hub_case i
        | some i =>
          cases y with
          | none => rw [symm_filter]; exact hub_case i
          | some j =>
            have hij : i ≠ j := fun h ↦ hxy (congrArg some h)
            -- Rotate by -i so i becomes 0 and j becomes d = j - i ≠ 0!
            obtain ⟨d, hd_eq⟩ : ∃ d : Fin m, j - i = d := ⟨j - i, rfl⟩
            have hd0 : d ≠ 0 := hd_eq ▸ sub_ne_zero.mpr hij.symm
            have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero fun h ↦ hd0 (Fin.ext h)
            have hd_lt : d.val < m := d.2
            -- Explicitly exhibit 4 distinct vertices in Fin m resolving 0 vs d (shifted by + i):
            -- Check d.val in {1, m - 1, 2, m - 2} or 3 ≤ min d.val (m - d.val):
            have wd_eq : ∀ z a : Fin m, wheelDist (some z) (some a) =
                if z = a then 0
                else if min (a - z).val (z - a).val = 1 then 1 else 2 := by
              intro z a
              dsimp [wheelDist]
              by_cases hza : z = a
              · simp [hza]
              · simp only [hza, ↓reduceIte, adj_iff_cdist, hcdist]
            have mem_res : ∀ u : Fin m,
                wheelDist (some (i + u)) (some i) ≠ wheelDist (some (i + u)) (some (i + d)) →
                i + u ∈ Finset.univ.filter fun z ↦
                  wheelDist (some z) (some i) ≠ wheelDist (some z) (some j) := by
              intro u hne_u
              have hid : i + d = j := by rw [← hd_eq]; abel
              rw [hid] at hne_u
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_u⟩
            have eval_u : ∀ u : Fin m,
                (wheelDist (some (i + u)) (some i), wheelDist (some (i + u)) (some (i + d))) =
                (if u.val = 0 then 0 else if min (m - u.val) u.val = 1 then 1 else 2,
                 if u.val = d.val then 0
                 else if min (if u.val ≤ d.val then d.val - u.val else m + d.val - u.val)
                             (if d.val ≤ u.val then u.val - d.val else m + u.val - d.val) = 1
                      then 1 else 2) := by
              intro u
              rw [wd_eq, wd_eq]
              have h1 : i + u = i ↔ u.val = 0 := by
                refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
                · have h0 : u = 0 := add_left_cancel (by simpa using h : i + u = i + 0)
                  rw [h0, Fin.val_zero]
                · have hu0 : u = 0 := Fin.ext (by simpa using h : u.val = (0 : Fin m).val)
                  rw [hu0, add_zero]
              have h2 : i + u = i + d ↔ u.val = d.val := by
                rw [add_left_cancel_iff, Fin.ext_iff]
              have s1 : i - (i + u) = 0 - u := by abel
              have s2 : (i + u) - i = u := by abel
              have s3 : (i + d) - (i + u) = d - u := by abel
              have s4 : (i + u) - (i + d) = u - d := by abel
              simp only [h1, h2]
              rw [s1, s2, s3, s4, fin_sub_val 0 u, fin_sub_val d u, fin_sub_val u d,
                Fin.val_zero]
              apply Prod.ext
              · by_cases hu0 : u.val = 0 <;> simp [hu0]
              · rfl
            have mem_res_val : ∀ u : Fin m,
                (if u.val = 0 then 0 else if min (m - u.val) u.val = 1 then 1 else 2) ≠
                (if u.val = d.val then 0
                 else if min (if u.val ≤ d.val then d.val - u.val else m + d.val - u.val)
                             (if d.val ≤ u.val then u.val - d.val else m + u.val - d.val) = 1
                      then 1 else 2) →
                i + u ∈ Finset.univ.filter fun z ↦
                  wheelDist (some z) (some i) ≠ wheelDist (some z) (some j) := by
              intro u hne
              refine mem_res u ?_
              obtain ⟨e1, e2⟩ := Prod.mk.inj (eval_u u)
              rwa [e1, e2]
            have mem_u0 : i + ⟨0, by omega⟩ ∈ Finset.univ.filter fun z ↦
                wheelDist (some z) (some i) ≠ wheelDist (some z) (some j) := by
              have hi0 : i + (⟨0, by omega⟩ : Fin m) = i := add_zero i
              rw [hi0, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              dsimp [wheelDist]
              simp only [↓reduceIte, hij]
              split_ifs <;> decide
            have mem_ud : i + d ∈ Finset.univ.filter fun z ↦
                wheelDist (some z) (some i) ≠ wheelDist (some z) (some j) := by
              have hid : i + d = j := by rw [← hd_eq]; abel
              rw [hid, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              dsimp [wheelDist]
              simp only [hij.symm, ↓reduceIte]
              split_ifs <;> decide
            have ne_u : ∀ a b : Fin m, a.val ≠ b.val → i + a ≠ i + b :=
              fun a b hne hEq ↦ hne (congrArg Fin.val (add_left_cancel hEq))
            by_cases hd_le : d.val ≤ m - 3
            · let u₁ : Fin m := ⟨0, by omega⟩
              let u₂ : Fin m := d
              let u₃ : Fin m := ⟨m - 1, by omega⟩
              let u₄ : Fin m := ⟨d.val + 1, by omega⟩
              let Q : Finset (Fin m) := {i + u₁, i + u₂, i + u₃, i + u₄}
              have hQ_sub : Q ⊆ Finset.univ.filter fun z ↦
                  wheelDist (some z) (some i) ≠ wheelDist (some z) (some j) := by
                intro z hz
                simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact mem_u0
                · exact mem_ud
                · refine mem_res_val u₃ ?_; dsimp [u₃]; split_ifs <;> omega
                · refine mem_res_val u₄ ?_; dsimp [u₄]; split_ifs <;> omega
              have hQ_card : Q.card = 4 := by
                dsimp [Q]
                rw [Finset.card_insert_of_notMem
                    (by simp [ne_u u₁ u₂ (by dsimp [u₁, u₂]; omega),
                              ne_u u₁ u₃ (by dsimp [u₁, u₃]; omega),
                              ne_u u₁ u₄ (by dsimp [u₁, u₄]; omega)]),
                  Finset.card_insert_of_notMem
                    (by simp [ne_u u₂ u₃ (by dsimp [u₂, u₃]; omega),
                              ne_u u₂ u₄ (by dsimp [u₂, u₄]; omega)]),
                  Finset.card_pair (ne_u u₃ u₄ (by dsimp [u₃, u₄]; omega))]
              exact hQ_card ▸ Finset.card_le_card hQ_sub
            · -- d.val ∈ {m - 2, m - 1}: use {0, d, 1, d - 1}!
              let u₁ : Fin m := ⟨0, by omega⟩
              let u₂ : Fin m := d
              let u₃ : Fin m := ⟨1, by omega⟩
              let u₄ : Fin m := ⟨d.val - 1, by omega⟩
              let Q : Finset (Fin m) := {i + u₁, i + u₂, i + u₃, i + u₄}
              have hQ_sub : Q ⊆ Finset.univ.filter fun z ↦
                  wheelDist (some z) (some i) ≠ wheelDist (some z) (some j) := by
                intro z hz
                simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact mem_u0
                · exact mem_ud
                · refine mem_res_val u₃ ?_; dsimp [u₃]; split_ifs <;> omega
                · refine mem_res_val u₄ ?_; dsimp [u₄]; split_ifs <;> omega
              have hQ_card : Q.card = 4 := by
                dsimp [Q]
                rw [Finset.card_insert_of_notMem
                    (by simp [ne_u u₁ u₂ (by dsimp [u₁, u₂]; omega),
                              ne_u u₁ u₃ (by dsimp [u₁, u₃]; omega),
                              ne_u u₁ u₄ (by dsimp [u₁, u₄]; omega)]),
                  Finset.card_insert_of_notMem
                    (by simp [ne_u u₂ u₃ (by dsimp [u₂, u₃]; omega),
                              ne_u u₂ u₄ (by dsimp [u₂, u₄]; omega)]),
                  Finset.card_pair (ne_u u₃ u₄ (by dsimp [u₃, u₄]; omega))]
              exact hQ_card ▸ Finset.card_le_card hQ_sub
      have hh_res : (wheelGraph m).IsResolvingFun h :=
        ⟨fun o ↦ by cases o <;> norm_num [h], fun x y hxy ↦ by
          have hsub : ((Finset.univ : Finset (Fin m)).filter fun z ↦
              wheelDist (some z) x ≠ wheelDist (some z) y).image some ⊆
              (wheelGraph m).vertexResolvingFinset x y := by
            intro w hw
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
            rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
              hconn.mem_vertexResolvingSet_iff_dist, hd, hd]
            exact (Finset.mem_filter.mp hz).2
          have hc : (4 : ℝ) ≤ (((Finset.univ : Finset (Fin m)).filter fun z ↦
              wheelDist (some z) x ≠ wheelDist (some z) y).card : ℝ) := by
            exact_mod_cast rim_ge4 x y hxy
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (f := h) (fun o _ _ ↦ by cases o <;> norm_num [h])
          rw [Finset.sum_image (fun _ _ _ _ h' ↦ Option.some.inj h')] at hle
          simp only [h, Finset.sum_const, nsmul_eq_mul] at hle
          linarith⟩
      refine ((wheelGraph m).fractionalMetricDim_le_sum hh_res).trans_eq ?_
      simp [h, Fintype.sum_option]
      ring
    · -- Lower bound: R_v{some i, some (i + 1)} ⊆ {some (i - 1), some i, some (i + 1), some (i + 2)}
      refine (wheelGraph m).le_fractionalMetricDim_of_forall fun g hg ↦ ?_
      let d2 : Fin m := ⟨2, by omega⟩
      have per_i : ∀ i : Fin m,
          1 ≤ g (some (i - 1)) + g (some i) + g (some (i + 1)) + g (some (i + d2)) := fun i ↦ by
        have hne : (some i : Option (Fin m)) ≠ some (i + 1) := fun h ↦ by
          have h0 : (0 : Fin m) = 1 := by simpa using sub_eq_zero.mpr (Option.some.inj h).symm
          have := congrArg Fin.val h0
          rw [Fin.val_zero, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)] at this
          omega
        have hsub : (wheelGraph m).vertexResolvingFinset (some i) (some (i + 1)) ⊆
            ({some (i - 1), some i, some (i + 1), some (i + d2)} : Finset (Option (Fin m))) := by
          intro w hw
          rw [mem_vertexResolvingFinset_iff, ← mem_vertexResolvingSet_iff,
            hconn.mem_vertexResolvingSet_iff_dist, hd, hd] at hw
          cases w with
          | none => simp [wheelDist] at hw
          | some z =>
            by_contra hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, not_or] at hnot
            obtain ⟨hn1, hn2, hn3, hn4⟩ := hnot
            have nadj1 : ¬ (cycleGraph m).Adj z i := fun ha ↦ by
              rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha with rfl | rfl
              · exact hn1 (by abel)
              · exact hn3 rfl
            have nadj2 : ¬ (cycleGraph m).Adj z (i + 1) := fun ha ↦ by
              rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha with h | h
              · exact hn2 (add_right_cancel h.symm)
              · apply hn4
                rw [h, add_assoc]; congr 1; ext
                simp [d2, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
                  Nat.mod_eq_of_lt (by omega : 2 < m)]
            dsimp [wheelDist] at hw
            simp [hn2, hn3, nadj1, nadj2] at hw
        have hle := (hg.one_le_sum hne).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hg.nonneg z)
        have sum_ins : ∀ (a : Option (Fin m)) (s : Finset (Option (Fin m))),
            ∑ z ∈ insert a s, g z ≤ g a + ∑ z ∈ s, g z := fun a s ↦ by
          by_cases hm_a : a ∈ s
          · rw [Finset.insert_eq_of_mem hm_a]; linarith [hg.nonneg a]
          · rw [Finset.sum_insert hm_a]
        have hsum4 : ∑ z ∈ ({some (i - 1), some i, some (i + 1), some (i + d2)} : Finset _), g z ≤
            g (some (i - 1)) + g (some i) + g (some (i + 1)) + g (some (i + d2)) := by
          have h1 := sum_ins (some (i - 1)) {some i, some (i + 1), some (i + d2)}
          have h2 := sum_ins (some i) {some (i + 1), some (i + d2)}
          have h3 := sum_ins (some (i + 1)) {some (i + d2)}
          simp only [Finset.sum_singleton] at h3
          linarith
        linarith
      have hsum_m := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ per_i i
      have sh_m1 : ∑ i : Fin m, g (some (i - 1)) = ∑ i : Fin m, g (some i) :=
        Equiv.sum_comp (Equiv.subRight 1) (fun i ↦ g (some i))
      have sh_p1 : ∑ i : Fin m, g (some (i + 1)) = ∑ i : Fin m, g (some i) :=
        Equiv.sum_comp (Equiv.addRight 1) (fun i ↦ g (some i))
      have sh_p2 : ∑ i : Fin m, g (some (i + d2)) = ∑ i : Fin m, g (some i) :=
        Equiv.sum_comp (Equiv.addRight d2) (fun i ↦ g (some i))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sh_m1, sh_p1, sh_p2] at hsum_m
      have htot : ∑ i : Fin m, g (some i) ≤ ∑ v : Option (Fin m), g v := by
        rw [Fintype.sum_option]
        linarith [hg.nonneg none]
      linarith

/-- For the wheel graph $W_n = K_1 + C_{n-1}$ of order $n \ge 4$ (`wheelGraph (n - 1)`),
$\mathrm{edim}_f(W_n) = n / 2$ if $n \in \{4, 5\}$ and $(n - 1) / 2$ if $n \ge 6$. -/
theorem wheelGraph_fractionalEdgeMetricDim_eq {n : ℕ} (hn : 4 ≤ n) :
    (wheelGraph (n - 1)).fractionalEdgeMetricDim =
      if n = 4 ∨ n = 5 then (n : ℝ) / 2 else ((n : ℝ) - 1) / 2 := by
  classical
  rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
  · -- n = 4: dim_f(W_4) = 2 = 4 / 2 implies edim_f(W_4) = 2!
    simp only [true_or, ↓reduceIte]
    have hdf : (wheelGraph 3).fractionalMetricDim = (Fintype.card (Option (Fin 3)) : ℝ) / 2 := by
      have h := wheelGraph_fractionalMetricDim_eq (n := 4) (by decide)
      simp only [true_or, ↓reduceIte] at h
      simp only [Fintype.card_option, Fintype.card_fin]
      linarith
    have hef := edim_frac_eq_half_card_of_dim_frac_eq_half_card (connected_wheelGraph 3)
      (by simp : 3 ≤ Fintype.card (Option (Fin 3))) hdf
    simp only [Fintype.card_option, Fintype.card_fin] at hef
    linarith
  · -- n = 5: exact spade + maltese linear combination from main.tex:874!
    simp only [show ¬(5 = 4) by decide, false_or, ↓reduceIte]
    have hd := wheelGraph_dist_eq (m := 4)
    have hconn := connected_wheelGraph 4
    apply le_antisymm
    · simpa [Fintype.card_option] using (wheelGraph 4).fractionalEdgeMetricDim_le_half_card
    · refine (wheelGraph 4).le_fractionalEdgeMetricDim_of_forall fun g hg ↦ ?_
      have spade : ∀ i : Fin 4, 1 ≤ g (some i) + g (some (i + 1)) := fun i ↦ by
        let e₁ : (wheelGraph 4).edgeSet := ⟨s(none, some i), trivial⟩
        let e₂ : (wheelGraph 4).edgeSet := ⟨s(none, some (i + 1)), trivial⟩
        have he_ne : e₁ ≠ e₂ := by fin_cases i <;> decide
        have hset : (wheelGraph 4).edgeResolvingFinset e₁.1 e₂.1 = {some i, some (i + 1)} := by
          ext z
          rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
            hconn.mem_edgeResolvingSet_iff_dist]
          dsimp only [e₁, e₂]
          simp only [SimpleGraph.edgeDist_mk, hd]
          fin_cases i <;> fin_cases z <;> decide
        have h1 := hg.one_le_sum he_ne
        rw [hset] at h1
        fin_cases i <;> (rw [Finset.sum_pair (by decide)] at h1; linarith)
      have maltese : ∀ i : Fin 4, 1 ≤ g none + g (some (i + 1)) := fun i ↦ by
        let e₁ : (wheelGraph 4).edgeSet := ⟨s(some i, none), trivial⟩
        let e₂ : (wheelGraph 4).edgeSet :=
          ⟨s(some i, some (i + 1)), TauCeti.cycleGraph_adj_add_one (by decide) i⟩
        have he_ne : e₁ ≠ e₂ := by fin_cases i <;> decide
        have hset : (wheelGraph 4).edgeResolvingFinset e₁.1 e₂.1 = {none, some (i + 1)} := by
          ext z
          rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
            hconn.mem_edgeResolvingSet_iff_dist]
          dsimp only [e₁, e₂]
          simp only [SimpleGraph.edgeDist_mk, hd]
          fin_cases i <;> fin_cases z <;> decide
        have h1 := hg.one_le_sum he_ne
        rw [hset] at h1
        fin_cases i <;> (rw [Finset.sum_pair (by decide)] at h1; linarith)
      have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ spade i
      have hM := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ maltese i
      have sh1 : ∑ i : Fin 4, g (some (i + 1)) = ∑ i : Fin 4, g (some i) :=
        Equiv.sum_comp (Equiv.addRight 1) (fun i ↦ g (some i))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, mul_one, sh1] at hS hM
      have htot : ∑ v : Option (Fin 4), g v = g none + ∑ i : Fin 4, g (some i) :=
        Fintype.sum_option g
      linarith
  · -- n ≥ 6 (m = n - 1 ≥ 5): edim_f(W_n) = (n - 1) / 2!
    simp only [show ¬(n = 4 ∨ n = 5) by omega, ↓reduceIte]
    let m := n - 1
    have hm : 5 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    have hd := wheelGraph_dist_eq (m := m)
    have hconn := connected_wheelGraph m
    change (wheelGraph m).fractionalEdgeMetricDim = ((n : ℝ) - 1) / 2
    have hmR : (m : ℝ) = (n : ℝ) - 1 := by
      dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← hmR]
    apply le_antisymm
    · -- Upper bound: h(none) = 0, h(some i) = 1/2!
      let h : Option (Fin m) → ℝ := fun o ↦ match o with | none => 0 | some _ => 1 / 2
      have two_rim_re : ∀ ⦃e₁ e₂ : (wheelGraph m).edgeSet⦄, e₁ ≠ e₂ →
          ∃ i j : Fin m, i ≠ j ∧
            some i ∈ (wheelGraph m).edgeResolvingFinset e₁.1 e₂.1 ∧
            some j ∈ (wheelGraph m).edgeResolvingFinset e₁.1 e₂.1 := by
        intro e₁ e₂ he_ne
        have mem_re_iff : ∀ (z : Fin m) (s₁ s₂ : Sym2 (Option (Fin m))),
            some z ∈ (wheelGraph m).edgeResolvingFinset s₁ s₂ ↔
              (wheelGraph m).edgeDist (some z) s₁ ≠ (wheelGraph m).edgeDist (some z) s₂ := by
          intro z s₁ s₂
          rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
            hconn.mem_edgeResolvingSet_iff_dist]
        -- Helper: if some i ∈ e_a \ e_b, then some i ∈ R_e{e₁, e₂}!
        have mem_of_inc1 : ∀ (i : Fin m), some i ∈ e₁.1 → some i ∉ e₂.1 →
            some i ∈ (wheelGraph m).edgeResolvingFinset e₁.1 e₂.1 := fun i h1 h2 ↦ by
          rw [mem_edgeResolvingFinset_iff]
          exact (wheelGraph m).mem_edgeResolvingSet_of_mem_notMem h1 h2
        have mem_of_inc2 : ∀ (i : Fin m), some i ∈ e₂.1 → some i ∉ e₁.1 →
            some i ∈ (wheelGraph m).edgeResolvingFinset e₁.1 e₂.1 := fun i h2 h1 ↦ by
          rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff, edgeResolvingSet_comm]
          exact (wheelGraph m).mem_edgeResolvingSet_of_mem_notMem h2 h1
        -- Every edge has at least one rim endpoint!
        -- Check whether e₁ and e₂ share an endpoint or are disjoint:
        by_cases hshare : ∃ v : Option (Fin m), v ∈ e₁.1 ∧ v ∈ e₂.1
        · obtain ⟨v, hv1, hv2⟩ := hshare
          cases v with
          | none =>
            -- Both e₁ and e₂ are hub spokes: e₁ = s(none, some i), e₂ = s(none, some j) with i ≠ j!
            have spoke1 : ∃ i : Fin m, e₁.1 = s(none, some i) := by
              rcases e₁ with ⟨s₁, hs₁⟩
              induction s₁ using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hv1 with rfl | rfl
                · cases b with | none => exact hs₁.elim | some i => exact ⟨i, rfl⟩
                · cases a with | none => exact hs₁.elim | some i => exact ⟨i, Sym2.eq_swap⟩
            have spoke2 : ∃ j : Fin m, e₂.1 = s(none, some j) := by
              rcases e₂ with ⟨s₂, hs₂⟩
              induction s₂ using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hv2 with rfl | rfl
                · cases b with | none => exact hs₂.elim | some j => exact ⟨j, rfl⟩
                · cases a with | none => exact hs₂.elim | some j => exact ⟨j, Sym2.eq_swap⟩
            obtain ⟨i, hi⟩ := spoke1
            obtain ⟨j, hj⟩ := spoke2
            have hij : i ≠ j := fun h ↦ he_ne (Subtype.ext (hi.trans (h ▸ hj.symm)))
            exact ⟨i, j, hij,
              mem_of_inc1 i (by rw [hi]; simp) (by rw [hj]; simp [hij]),
              mem_of_inc2 j (by rw [hj]; simp) (by rw [hi]; simp [hij.symm])⟩
          | some i =>
            -- Shared rim vertex `some i`: find the other endpoints u₁ ≠ u₂ of e₁ and e₂!
            have other1 : ∃ u₁ : Option (Fin m),
                e₁.1 = s(some i, u₁) ∧ (wheelGraph m).Adj (some i) u₁ := by
              rcases e₁ with ⟨s₁, hs₁⟩
              induction s₁ using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hv1 with rfl | rfl
                · exact ⟨b, rfl, hs₁⟩
                · exact ⟨a, Sym2.eq_swap, hs₁.symm⟩
            have other2 : ∃ u₂ : Option (Fin m),
                e₂.1 = s(some i, u₂) ∧ (wheelGraph m).Adj (some i) u₂ := by
              rcases e₂ with ⟨s₂, hs₂⟩
              induction s₂ using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hv2 with rfl | rfl
                · exact ⟨b, rfl, hs₂⟩
                · exact ⟨a, Sym2.eq_swap, hs₂.symm⟩
            obtain ⟨u₁, hu₁, hadj1⟩ := other1
            obtain ⟨u₂, hu₂, hadj2⟩ := other2
            have hu_ne : u₁ ≠ u₂ := fun h ↦ he_ne (Subtype.ext (hu₁.trans (h ▸ hu₂.symm)))
            -- Helper for spoke vs rim edge at some i:
            have spoke_vs_rim : ∀ (j : Fin m), (cycleGraph m).Adj i j →
                ∃ k : Fin m, k ≠ j ∧
                  (wheelGraph m).edgeDist (some k) s(some i, none) ≠
                  (wheelGraph m).edgeDist (some k) s(some i, some j) := by
              intro j hij
              let d3 : Fin m := ⟨3, by omega⟩
              rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
              · -- j = i + 1: take k = i + 3!
                refine ⟨i + d3, ?_, ?_⟩
                · intro hEq
                  have h31 : d3 = 1 := add_left_cancel hEq
                  have := congrArg Fin.val h31
                  simp [d3, Nat.mod_eq_of_lt (by omega : 1 < m)] at this
                · simp only [SimpleGraph.edgeDist_mk, hd]
                  have hki : i + d3 ≠ i := fun h ↦ by
                    have h0 : d3 = 0 := add_left_cancel (by simpa using h : i + d3 = i + 0)
                    have := congrArg Fin.val h0; simp [d3] at this
                  have hkj : i + d3 ≠ i + 1 := fun h ↦ by
                    have h31 : d3 = 1 := add_left_cancel h
                    have := congrArg Fin.val h31
                    simp [d3, Nat.mod_eq_of_lt (by omega : 1 < m)] at this
                  have nadj_i : ¬ (cycleGraph m).Adj (i + d3) i := fun ha ↦ by
                    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha with h | h
                    · have h' : d3 + 1 = 0 := by
                        have : i + (d3 + 1) = i + 0 := by simpa [add_assoc] using h.symm
                        exact add_left_cancel this
                      have := congrArg Fin.val h'
                      rw [fin_add_one_val (by omega) d3, Fin.val_zero] at this
                      dsimp [d3] at this; split_ifs at this; omega
                    · have h' : d3 = 1 := add_left_cancel h
                      have := congrArg Fin.val h'
                      simp [d3, Nat.mod_eq_of_lt (by omega : 1 < m)] at this
                  have nadj_j : ¬ (cycleGraph m).Adj (i + d3) (i + 1) := fun ha ↦ by
                    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha with h | h
                    · have h' : d3 + 1 = 1 := by
                        have : i + (d3 + 1) = i + 1 := by simpa [add_assoc] using h.symm
                        exact add_left_cancel this
                      have h0 : d3 = 0 := add_right_cancel (by simpa using h' : d3 + 1 = 0 + 1)
                      have := congrArg Fin.val h0; simp [d3] at this
                    · have h' : d3 = 1 + 1 := by
                        have : i + d3 = i + (1 + 1) := by simpa [add_assoc] using h
                        exact add_left_cancel this
                      have := congrArg Fin.val h'
                      rw [fin_add_one_val (by omega) 1, Fin.val_one' m,
                        Nat.mod_eq_of_lt (by omega : 1 < m)] at this
                      dsimp [d3] at this; split_ifs at this; omega
                  dsimp [wheelDist]
                  simp [hki, hkj, nadj_i, nadj_j]
              · -- i = j + 1: take k = j - 2!
                let d2 : Fin m := ⟨2, by omega⟩
                refine ⟨j - d2, ?_, ?_⟩
                · intro hEq
                  have h0 : d2 = 0 := by simpa using sub_eq_self.mp hEq
                  have := congrArg Fin.val h0; simp [d2] at this
                · simp only [SimpleGraph.edgeDist_mk, hd]
                  have hkj : j - d2 ≠ j := fun h ↦ by
                    have h0 : d2 = 0 := by simpa using sub_eq_self.mp h
                    have := congrArg Fin.val h0; simp [d2] at this
                  have hki : j - d2 ≠ j + 1 := fun h ↦ by
                    have h3 : d2 + 1 = 0 := by
                      have : j = j + (d2 + 1) := by
                        calc j = (j - d2) + d2 := (sub_add_cancel j d2).symm
                          _ = (j + 1) + d2 := by rw [h]
                          _ = j + (d2 + 1) := by abel
                      simpa using (add_left_cancel (a := j) (b := 0) (c := d2 + 1)
                        (by simpa using this)).symm
                    have := congrArg Fin.val h3
                    rw [fin_add_one_val (by omega) d2, Fin.val_zero] at this
                    dsimp [d2] at this; split_ifs at this; omega
                  have nadj_j : ¬ (cycleGraph m).Adj (j - d2) j := fun ha ↦ by
                    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha with h | h
                    · have h1 : d2 = 1 := by
                        have : (j - d2) + d2 = (j - d2) + 1 := by
                          calc (j - d2) + d2 = j := sub_add_cancel j d2
                            _ = (j - d2) + 1 := h
                        exact add_left_cancel this
                      have := congrArg Fin.val h1
                      simp [d2, Nat.mod_eq_of_lt (by omega : 1 < m)] at this
                    · have h3 : d2 + 1 = 0 := by
                        have : j - d2 + d2 = j + 1 + d2 := congrArg (· + d2) h
                        rw [sub_add_cancel] at this
                        have : j + 0 = j + (d2 + 1) := by
                          simpa [add_assoc, add_comm 1 d2] using this
                        exact (add_left_cancel this).symm
                      have := congrArg Fin.val h3
                      rw [fin_add_one_val (by omega) d2, Fin.val_zero] at this
                      dsimp [d2] at this; split_ifs at this; omega
                  have nadj_i : ¬ (cycleGraph m).Adj (j - d2) (j + 1) := fun ha ↦ by
                    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj ha with h | h
                    · have h0 : d2 = 0 := by
                        have : j - d2 + 1 = j + 1 := h.symm
                        have : j - d2 = j := add_right_cancel this
                        exact sub_eq_self.mp this
                      have := congrArg Fin.val h0; simp [d2] at this
                    · have h4 : (d2 + 1) + 1 = 0 := by
                        have : j - d2 + d2 = j + 1 + 1 + d2 := congrArg (· + d2) h
                        rw [sub_add_cancel] at this
                        have : j + 0 = j + ((d2 + 1) + 1) := by
                          calc j + 0 = j := add_zero j
                            _ = j + 1 + 1 + d2 := this
                            _ = j + ((d2 + 1) + 1) := by abel
                        exact (add_left_cancel this).symm
                      have := congrArg Fin.val h4
                      rw [fin_add_one_val (by omega) (d2 + 1), fin_add_one_val (by omega) d2,
                        Fin.val_zero] at this
                      dsimp [d2] at this; split_ifs at this <;> omega
                  dsimp [wheelDist]
                  simp [hki, hkj, nadj_i, nadj_j]
            cases u₁ with
            | none =>
              cases u₂ with
              | none => exact (hu_ne rfl).elim
              | some j₂ =>
                obtain ⟨k, hkj, hdist_k⟩ := spoke_vs_rim j₂ hadj2
                exact ⟨j₂, k, hkj.symm,
                  mem_of_inc2 j₂ (by rw [hu₂]; simp) (by rw [hu₁]; simp [hadj2.ne.symm]),
                  (mem_re_iff k e₁.1 e₂.1).mpr (by rw [hu₁, hu₂]; exact hdist_k)⟩
            | some j₁ =>
              cases u₂ with
              | none =>
                obtain ⟨k, hkj, hdist_k⟩ := spoke_vs_rim j₁ hadj1
                exact ⟨j₁, k, hkj.symm,
                  mem_of_inc1 j₁ (by rw [hu₁]; simp) (by rw [hu₂]; simp [hadj1.ne.symm]),
                  (mem_re_iff k e₁.1 e₂.1).mpr (by rw [hu₁, hu₂]; exact hdist_k.symm)⟩
              | some j₂ =>
                have hj12 : j₁ ≠ j₂ := fun h ↦ hu_ne (congrArg some h)
                exact ⟨j₁, j₂, hj12,
                  mem_of_inc1 j₁ (by rw [hu₁]; simp) (by rw [hu₂]; simp [hadj1.ne.symm, hj12]),
                  mem_of_inc2 j₂ (by rw [hu₂]; simp) (by rw [hu₁]; simp [hadj2.ne.symm, hj12.symm])⟩
        · -- Disjoint edges: pick one rim endpoint in e₁ and one rim endpoint in e₂!
          push Not at hshare
          have has_rim : ∀ e : (wheelGraph m).edgeSet, ∃ i : Fin m, some i ∈ e.1 := by
            rintro ⟨s, hs⟩
            induction s using Sym2.ind with
            | _ a b =>
              cases a with
              | none =>
                cases b with
                | none => exact hs.elim
                | some j => exact ⟨j, Sym2.mem_mk_right _ _⟩
              | some i => exact ⟨i, Sym2.mem_mk_left _ _⟩
          obtain ⟨i, hi1⟩ := has_rim e₁
          obtain ⟨j, hj2⟩ := has_rim e₂
          have hi2 : some i ∉ e₂.1 := hshare (some i) hi1
          have hj1 : some j ∉ e₁.1 := fun hj ↦ hshare (some j) hj hj2
          have hij : i ≠ j := fun h ↦ hi2 (h ▸ hj2)
          exact ⟨i, j, hij, mem_of_inc1 i hi1 hi2, mem_of_inc2 j hj2 hj1⟩
      have hh_res : (wheelGraph m).IsEdgeResolvingFun h :=
        ⟨fun o ↦ by cases o <;> norm_num [h], fun e₁ e₂ he ↦ by
          obtain ⟨i, j, hij, hi, hj⟩ := two_rim_re he
          have hpair : ({some i, some j} : Finset (Option (Fin m))) ⊆
              (wheelGraph m).edgeResolvingFinset e₁.1 e₂.1 := fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz2
            · exact hi
            · exact (Finset.mem_singleton.mp hz2) ▸ hj
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
            (f := h) (fun o _ _ ↦ by cases o <;> norm_num [h])
          rw [Finset.sum_pair (Option.some_injective _ |>.ne hij)] at hle
          dsimp [h] at hle
          linarith⟩
      refine ((wheelGraph m).fractionalEdgeMetricDim_le_sum hh_res).trans_eq ?_
      simp [h, Fintype.sum_option]
      ring
    · -- Lower bound: R_e{s(none, some i), s(none, some (i + 1))} = {some i, some (i + 1)}!
      refine (wheelGraph m).le_fractionalEdgeMetricDim_of_forall fun g hg ↦ ?_
      have per_i : ∀ i : Fin m, 1 ≤ g (some i) + g (some (i + 1)) := fun i ↦ by
        let e₁ : (wheelGraph m).edgeSet := ⟨s(none, some i), trivial⟩
        let e₂ : (wheelGraph m).edgeSet := ⟨s(none, some (i + 1)), trivial⟩
        have hij : i ≠ i + 1 := fun h ↦ by
          have h0 : (0 : Fin m) = 1 := by simpa using sub_eq_zero.mpr h.symm
          have := congrArg Fin.val h0
          rw [Fin.val_zero, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)] at this
          omega
        have he_ne : e₁ ≠ e₂ := fun hEq ↦ by
          have hm : some i ∈ e₂.1 := by
            rw [← congrArg Subtype.val hEq]; exact Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp hm with h | h
          · simp at h
          · exact hij (Option.some.inj h)
        have hsub : (wheelGraph m).edgeResolvingFinset e₁.1 e₂.1 ⊆ {some i, some (i + 1)} := by
          intro w hw
          rw [mem_edgeResolvingFinset_iff, ← mem_edgeResolvingSet_iff,
            hconn.mem_edgeResolvingSet_iff_dist] at hw
          dsimp only [e₁, e₂] at hw
          simp only [SimpleGraph.edgeDist_mk, hd] at hw
          cases w with
          | none => simp [wheelDist] at hw
          | some z =>
            by_contra hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, not_or] at hnot
            dsimp [wheelDist] at hw
            simp [hnot.1, hnot.2] at hw
            split_ifs at hw <;> omega
        have hle := (hg.one_le_sum he_ne).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hg.nonneg z)
        rwa [Finset.sum_pair (Option.some_injective _ |>.ne hij)] at hle
      have hsum_m := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ per_i i
      have sh1 : ∑ i : Fin m, g (some (i + 1)) = ∑ i : Fin m, g (some i) :=
        Equiv.sum_comp (Equiv.addRight 1) (fun i ↦ g (some i))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sh1] at hsum_m
      have htot : ∑ i : Fin m, g (some i) ≤ ∑ v : Option (Fin m), g v := by
        rw [Fintype.sum_option]
        linarith [hg.nonneg none]
      linarith

/-- For every $n \ge 5$, $\dim_f(W_n) < \mathrm{edim}_f(W_n)$. -/
theorem wheelGraph_dim_frac_lt_edim_frac {n : ℕ} (hn : 5 ≤ n) :
    (wheelGraph (n - 1)).fractionalMetricDim < (wheelGraph (n - 1)).fractionalEdgeMetricDim := by
  rw [wheelGraph_fractionalMetricDim_eq (by omega),
    wheelGraph_fractionalEdgeMetricDim_eq (by omega)]
  rcases (by omega : n = 5 ∨ n = 6 ∨ 7 ≤ n) with rfl | rfl | hn7
  · norm_num
  · norm_num
  · simp only [show ¬(n = 4 ∨ n = 5) by omega, show ¬(n = 6) by omega, ↓reduceIte]
    have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
    linarith

end Wheels

end Papers.arxiv_2103_07375

end
