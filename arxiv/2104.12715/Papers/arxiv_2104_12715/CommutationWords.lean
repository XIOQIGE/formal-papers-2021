module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold, Christian Kondor,
   "Topological invariants of sorting networks", arXiv:2104.12715,
   https://arxiv.org/abs/2104.12715, DOI: https://doi.org/10.2140/involve.2022.15.39. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12715.Defs

/-!
# Commutation Equivalence of Words and the Standard Sorting Network (`arXiv:2104.12715`, Sec. 5.3)

This module formalizes commutation equivalence (`m = 2` Coxeter moves `i j ↔ j i` for `|i - j| ≥ 2`)
on words in `Fin (n - 1)`, proves that every commutation path induces an explicit index
bijection preserving signed braid words and crossing pairs, proves `IsSortingNetwork n
(standardSortingNetwork n)`, and formalizes the iterative commutation argument of Section 5.3
showing that `standardSortingNetwork n` is commutation-equivalent to its reverse.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section CommutationEquivalence

/-- A single commutation move `pre ++ [i, j] ++ suf ↦ pre ++ [j, i] ++ suf` with `|i - j| ≥ 2`. -/
inductive IsCommutationStep {n : ℕ} : List (Fin (n - 1)) → List (Fin (n - 1)) → Prop
  | swap (pre suf : List (Fin (n - 1))) (i j : Fin (n - 1))
      (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      IsCommutationStep (pre ++ [i, j] ++ suf) (pre ++ [j, i] ++ suf)

/-- Reflexive-transitive closure of commutation moves `i j ↔ j i` (`|i - j| ≥ 2`). -/
abbrev IsCommutationEquiv {n : ℕ} : List (Fin (n - 1)) → List (Fin (n - 1)) → Prop :=
  Relation.ReflTransGen IsCommutationStep

lemma IsCommutationStep.length_eq {n : ℕ} {u v : List (Fin (n - 1))}
    (h : IsCommutationStep u v) : v.length = u.length := by
  cases h
  simp

theorem isCommutationEquiv_length_eq {n : ℕ} {u v : List (Fin (n - 1))}
    (h : IsCommutationEquiv u v) : v.length = u.length := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact hstep.length_eq.trans ih

lemma IsCommutationStep.append_left {n : ℕ} (w : List (Fin (n - 1)))
    {u v : List (Fin (n - 1))} (h : IsCommutationStep u v) :
    IsCommutationStep (w ++ u) (w ++ v) := by
  cases h with
  | swap pre suf i j hij =>
    simpa [List.append_assoc] using IsCommutationStep.swap (w ++ pre) suf i j hij

lemma IsCommutationStep.append_right {n : ℕ} (w : List (Fin (n - 1)))
    {u v : List (Fin (n - 1))} (h : IsCommutationStep u v) :
    IsCommutationStep (u ++ w) (v ++ w) := by
  cases h with
  | swap pre suf i j hij =>
    simpa [List.append_assoc] using IsCommutationStep.swap pre (suf ++ w) i j hij

theorem isCommutationEquiv_append_left {n : ℕ} (w : List (Fin (n - 1)))
    {u v : List (Fin (n - 1))} (h : IsCommutationEquiv u v) :
    IsCommutationEquiv (w ++ u) (w ++ v) :=
  h.lift (fun x ↦ w ++ x) fun _ _ hs ↦ hs.append_left w

theorem isCommutationEquiv_append_right {n : ℕ} (w : List (Fin (n - 1)))
    {u v : List (Fin (n - 1))} (h : IsCommutationEquiv u v) :
    IsCommutationEquiv (u ++ w) (v ++ w) :=
  h.lift (fun x ↦ x ++ w) fun _ _ hs ↦ hs.append_right w

theorem isCommutationEquiv_map_castSucc {m : ℕ} {u v : List (Fin m)}
    (h : IsCommutationEquiv (n := m + 1) u v) :
    IsCommutationEquiv (n := m + 2) (u.map Fin.castSucc) (v.map Fin.castSucc) := by
  refine h.lift (fun x ↦ x.map Fin.castSucc) fun a b hs ↦ ?_
  cases hs with
  | swap pre suf i j hij =>
    have hij' : (i.castSucc : ℕ) + 2 ≤ j.castSucc ∨ (j.castSucc : ℕ) + 2 ≤ i.castSucc := by
      simpa using hij
    change IsCommutationStep (n := m + 2) ((pre ++ [i, j] ++ suf).map Fin.castSucc)
      ((pre ++ [j, i] ++ suf).map Fin.castSucc)
    simpa [List.map_append] using
      IsCommutationStep.swap (n := m + 2) (pre.map Fin.castSucc) (suf.map Fin.castSucc)
        i.castSucc j.castSucc hij'

theorem isCommutationEquiv_map_rev {n : ℕ} {u v : List (Fin (n - 1))}
    (h : IsCommutationEquiv u v) :
    IsCommutationEquiv (u.map Fin.rev) (v.map Fin.rev) := by
  refine h.lift (fun x ↦ x.map Fin.rev) fun a b hs ↦ ?_
  cases hs with
  | swap pre suf i j hij =>
    have hij' : (Fin.rev i : ℕ) + 2 ≤ Fin.rev j ∨ (Fin.rev j : ℕ) + 2 ≤ Fin.rev i := by
      simp only [Fin.val_rev]
      omega
    change IsCommutationStep ((pre ++ [i, j] ++ suf).map Fin.rev)
      ((pre ++ [j, i] ++ suf).map Fin.rev)
    simpa [List.map_append] using
      IsCommutationStep.swap (pre.map Fin.rev) (suf.map Fin.rev) (Fin.rev i) (Fin.rev j) hij'

private lemma transposition_comm_of_not_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    transposition i * transposition j = transposition j * transposition i := by
  have hne1 : strand i ≠ strand j := by
    intro h1; have := congrArg Fin.val h1; rw [val_strand, val_strand] at this; omega
  have hne2 : strand i ≠ strandSucc j := by
    intro h1; have := congrArg Fin.val h1; rw [val_strand, val_strandSucc] at this; omega
  have hne3 : strandSucc i ≠ strand j := by
    intro h1; have := congrArg Fin.val h1; rw [val_strandSucc, val_strand] at this; omega
  have hne4 : strandSucc i ≠ strandSucc j := by
    intro h1; have := congrArg Fin.val h1; rw [val_strandSucc, val_strandSucc] at this; omega
  ext y
  simp only [Equiv.Perm.mul_apply, transposition_eq_swap]
  by_cases hy1 : y = strand i
  · rw [hy1, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne3 hne4]
  · by_cases hy2 : y = strandSucc i
    · rw [hy2, Equiv.swap_apply_of_ne_of_ne hne3 hne4, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · by_cases hy3 : y = strand j
      · rw [hy3, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hne2) (Ne.symm hne4),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hne1) (Ne.symm hne3),
          Equiv.swap_apply_left]
      · by_cases hy4 : y = strandSucc j
        · rw [hy4, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hne1) (Ne.symm hne3),
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hne2) (Ne.symm hne4),
            Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hy3 hy4, Equiv.swap_apply_of_ne_of_ne hy1 hy2,
            Equiv.swap_apply_of_ne_of_ne hy3 hy4]

private lemma signedBraidWord_two_elem {n : ℕ} (a b : Fin (n - 1)) (τ : Fin [a, b].length → Sign) :
    signedBraidWord [a, b] τ =
      (sigma a) ^ (τ ⟨0, Nat.zero_lt_succ _⟩).toInt *
        (sigma b) ^ (τ ⟨1, Nat.lt_add_of_pos_left Nat.one_pos⟩).toInt := by
  simp [signedBraidWord_def, List.finRange_succ, List.finRange_zero]

private lemma exists_commutation_step_perm {n : ℕ} {u v : List (Fin (n - 1))}
    (h : IsCommutationStep u v) :
    ∃ e : Fin v.length ≃ Fin u.length,
      (∀ k : Fin v.length, v[k] = u[e k]) ∧
      (∀ σ : Fin u.length → Sign, signedBraidWord u σ = signedBraidWord v (σ ∘ e)) ∧
      (∀ k : Fin v.length, crossingPair v k = crossingPair u (e k)) := by
  cases h with
  | swap pre suf i j hij =>
    let len := (pre ++ [i, j] ++ suf).length
    have hlen_eq : (pre ++ [j, i] ++ suf).length = len := by simp [len]; omega
    let idx0 : Fin len := ⟨pre.length, by simp [len]; omega⟩
    let idx1 : Fin len := ⟨pre.length + 1, by simp [len]; omega⟩
    let e0 : Equiv.Perm (Fin len) := Equiv.swap idx0 idx1
    let e : Fin (pre ++ [j, i] ++ suf).length ≃ Fin len :=
      (finCongr hlen_eq).trans e0
    have he_val : ∀ k : Fin (pre ++ [j, i] ++ suf).length,
        (e k).1 = if k.1 = pre.length then pre.length + 1
          else if k.1 = pre.length + 1 then pre.length else k.1 := by
      intro k
      dsimp only [e, e0, Equiv.trans_apply, finCongr_apply, Equiv.swap_apply_def, idx0, idx1]
      split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]
    have hget_eq : ∀ k : Fin (pre ++ [j, i] ++ suf).length,
        (pre ++ [j, i] ++ suf)[k] = (pre ++ [i, j] ++ suf)[e k] := by
      intro k
      simp only [Fin.getElem_fin, he_val k]
      by_cases hk0 : k.1 = pre.length
      · simp only [hk0, ↓reduceIte]
        have hl : (pre ++ [j, i])[pre.length]'(by simp) = j := by
          rw [List.getElem_append_right (by simp)]
          simp
        have hr : (pre ++ [i, j])[pre.length + 1]'(by simp) = j := by
          rw [List.getElem_append_right (by simp)]
          simp
        rw [List.getElem_append_left (by simp), hl, List.getElem_append_left (by simp), hr]
      · by_cases hk1 : k.1 = pre.length + 1
        · simp only [hk1, ↓reduceIte]
          have hl : (pre ++ [j, i])[pre.length + 1]'(by simp) = i := by
            rw [List.getElem_append_right (by simp)]
            simp
          have hr : (pre ++ [i, j])[pre.length]'(by simp) = i := by
            rw [List.getElem_append_right (by simp)]
            simp
          have hif : (if pre.length + 1 = pre.length then pre.length + 1 else pre.length) =
              pre.length := by split_ifs <;> omega
          simp only [hif]
          rw [List.getElem_append_left (by simp), hl,
            List.getElem_append_left (by simp), hr]
        · simp only [hk0, hk1, ↓reduceIte]
          by_cases hlt : k.1 < pre.length
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
              List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
          · have hgt : pre.length + 2 ≤ k.1 := by omega
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            congr 1
            simp only [List.length_append, List.length_cons, List.length_nil]
    refine ⟨e, hget_eq, ?_, ?_⟩
    · intro σ
      rw [signedBraidWord_append, signedBraidWord_append, signedBraidWord_append,
        signedBraidWord_append]
      congr 1
      · congr 1
        · congr 1
          ext m
          simp only [Function.comp_apply]
          congr 1
          ext
          rw [he_val]
          have hm : m.1 < pre.length := m.2
          simp [show m.1 ≠ pre.length by omega, show m.1 ≠ pre.length + 1 by omega]
        · rw [signedBraidWord_two_elem, signedBraidWord_two_elem,
            Commute.zpow_zpow (sigma_mul_sigma_comm hij) _ _]
          congr 1
          · simp only [Function.comp_apply]
            have hfin1 : (⟨pre.length + 1, by simp⟩ : Fin (pre ++ [i, j] ++ suf).length) =
                e ⟨pre.length + 0, by simp⟩ := by
              ext
              rw [he_val]
              simp
            exact congrArg (fun x ↦ sigma j ^ (σ x).toInt) hfin1
          · simp only [Function.comp_apply]
            have hfin2 : (⟨pre.length + 0, by simp⟩ : Fin (pre ++ [i, j] ++ suf).length) =
                e ⟨pre.length + 1, by simp⟩ := by
              ext
              rw [he_val]
              simp
            exact congrArg (fun x ↦ sigma i ^ (σ x).toInt) hfin2
      · congr 1
        ext m
        simp only [Function.comp_apply]
        congr 1
        ext
        rw [he_val]
        simp only [List.length_append, List.length_cons, List.length_nil]
        split_ifs <;> omega
    · intro k
      have hk_get := hget_eq k
      simp only [Fin.getElem_fin, he_val k] at hk_get
      have hij1 : strand i ≠ strand j := by
        intro h1; have := congrArg Fin.val h1; rw [val_strand, val_strand] at this; omega
      have hij2 : strand i ≠ strandSucc j := by
        intro h1; have := congrArg Fin.val h1; rw [val_strand, val_strandSucc] at this; omega
      have hij3 : strandSucc i ≠ strand j := by
        intro h1; have := congrArg Fin.val h1; rw [val_strandSucc, val_strand] at this; omega
      have hij4 : strandSucc i ≠ strandSucc j := by
        intro h1; have := congrArg Fin.val h1; rw [val_strandSucc, val_strandSucc] at this; omega
      by_cases hk0 : k.1 = pre.length
      · have hek : (e k).1 = pre.length + 1 := by rw [he_val]; simp [hk0]
        have hcfg_l : config (pre ++ [j, i] ++ suf) k.1 =
            config (pre ++ [i, j] ++ suf) pre.length := by
          simp [config_def, hk0, List.append_assoc]
        have hcfg_r : config (pre ++ [i, j] ++ suf) (e k).1 =
            config (pre ++ [i, j] ++ suf) pre.length * transposition i := by
          rw [hek]
          have htake : (pre ++ [i, j] ++ suf).take (pre.length + 1) = pre ++ [i] := by
            rw [List.append_assoc, List.take_append]
            simp
          have htake0 : (pre ++ [i, j] ++ suf).take pre.length = pre := by
            rw [List.append_assoc, List.take_append_of_le_length (le_refl _)]
            simp
          rw [config_def, config_def, htake, htake0, wordPerm_append, wordPerm_cons,
            wordPerm_nil, mul_one]
        have hget_l : (pre ++ [j, i] ++ suf)[k] = j := by
          simp only [Fin.getElem_fin, hk0]
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        have hget_r : (pre ++ [i, j] ++ suf)[e k] = j := by
          simp only [Fin.getElem_fin, hek]
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        have hti1 : transposition i (strand j) = strand j := by
          rw [transposition_eq_swap]
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hij1) (Ne.symm hij3)
        have hti2 : transposition i (strandSucc j) = strandSucc j := by
          rw [transposition_eq_swap]
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hij2) (Ne.symm hij4)
        simp only [crossingPair_def, hcfg_l, hcfg_r, hget_l, hget_r,
          Equiv.Perm.mul_apply, hti1, hti2]
      · by_cases hk1 : k.1 = pre.length + 1
        · have hek : (e k).1 = pre.length := by rw [he_val]; simp [hk1]
          have hcfg_l : config (pre ++ [j, i] ++ suf) k.1 =
              config (pre ++ [i, j] ++ suf) pre.length * transposition j := by
            rw [hk1]
            have htake : (pre ++ [j, i] ++ suf).take (pre.length + 1) = pre ++ [j] := by
              rw [List.append_assoc, List.take_append]
              simp
            have htake0 : (pre ++ [i, j] ++ suf).take pre.length = pre := by
              rw [List.append_assoc, List.take_append_of_le_length (le_refl _)]
              simp
            rw [config_def, config_def, htake, htake0, wordPerm_append, wordPerm_cons,
              wordPerm_nil, mul_one]
          have hcfg_r : config (pre ++ [i, j] ++ suf) (e k).1 =
              config (pre ++ [i, j] ++ suf) pre.length := by
            simp [config_def, hek, List.append_assoc]
          have hget_l : (pre ++ [j, i] ++ suf)[k] = i := by
            simp only [Fin.getElem_fin, hk1]
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
            simp
          have hget_r : (pre ++ [i, j] ++ suf)[e k] = i := by
            simp only [Fin.getElem_fin, hek]
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
            simp
          have htj1 : transposition j (strand i) = strand i := by
            rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hij1 hij2
          have htj2 : transposition j (strandSucc i) = strandSucc i := by
            rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hij3 hij4
          simp only [crossingPair_def, hcfg_l, hcfg_r, hget_l, hget_r,
            Equiv.Perm.mul_apply, htj1, htj2]
        · have hek : (e k).1 = k.1 := by rw [he_val]; simp [hk0, hk1]
          have hcfg : config (pre ++ [j, i] ++ suf) k.1 =
              config (pre ++ [i, j] ++ suf) (e k).1 := by
            rw [hek]
            by_cases hlt : k.1 < pre.length
            · simp [config_def, List.append_assoc,
                List.take_append_of_le_length (Nat.le_of_lt hlt)]
            · have hge : pre.length + 2 ≤ k.1 := by omega
              have htake_ji : ([j, i] ++ suf).take (k.1 - pre.length) =
                  [j, i] ++ suf.take (k.1 - pre.length - 2) := by
                rw [List.take_append, List.take_of_length_le (by simp; omega)]
                rfl
              have htake_ij : ([i, j] ++ suf).take (k.1 - pre.length) =
                  [i, j] ++ suf.take (k.1 - pre.length - 2) := by
                rw [List.take_append, List.take_of_length_le (by simp; omega)]
                rfl
              simp only [config_def, List.append_assoc, List.take_append, htake_ji, htake_ij,
                wordPerm_append]
              congr 1
              simpa [wordPerm_def] using (transposition_comm_of_not_adj hij).symm
          have hget' : (pre ++ [j, i] ++ suf)[k] = (pre ++ [i, j] ++ suf)[e k] := hget_eq k
          simp only [crossingPair_def, hcfg, Fin.getElem_fin, hget']

/-- Every commutation-equivalence path induces a bijection of step indices preserving letters,
signed braid words, and crossing pairs. -/
theorem exists_commutation_perm {n : ℕ} {u v : List (Fin (n - 1))}
    (h : IsCommutationEquiv u v) :
    ∃ e : Fin v.length ≃ Fin u.length,
      (∀ k : Fin v.length, v[k] = u[e k]) ∧
      (∀ σ : Fin u.length → Sign, signedBraidWord u σ = signedBraidWord v (σ ∘ e)) ∧
      (∀ k : Fin v.length, crossingPair v k = crossingPair u (e k)) := by
  induction h with
  | refl =>
    exact ⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨e₁, hg₁, hb₁, hc₁⟩
    rcases exists_commutation_step_perm hstep with ⟨e₂, hg₂, hb₂, hc₂⟩
    refine ⟨e₂.trans e₁, ?_, ?_, ?_⟩
    · intro k
      exact (hg₂ k).trans (hg₁ (e₂ k))
    · intro σ
      exact (hb₁ σ).trans (hb₂ (σ ∘ e₁))
    · intro k
      exact (hc₂ k).trans (hc₁ (e₂ k))

end CommutationEquivalence

section StandardSortingNetwork

private lemma val_strand_succ_dim {k : ℕ} (i : Fin k) :
    (strand (n := k + 1) i).1 = i.1 :=
  val_strand (n := k + 1) i

private lemma val_strandSucc_succ_dim {k : ℕ} (i : Fin k) :
    (strandSucc (n := k + 1) i).1 = i.1 + 1 :=
  val_strandSucc (n := k + 1) i

private lemma wordPerm_map_castSucc (k : ℕ) (l : List (Fin k)) (y : Fin (k + 2)) :
    wordPerm (n := k + 2) (l.map (fun i : Fin k ↦ i.castSucc)) y =
      if h : y.1 < k + 1 then (wordPerm (n := k + 1) l ⟨y.1, h⟩).castSucc else y := by
  induction l generalizing y with
  | nil =>
    simp only [List.map_nil, wordPerm_nil, Equiv.Perm.one_apply]
    split_ifs <;> rfl
  | cons a t iht =>
    simp only [List.map_cons, wordPerm_cons, Equiv.Perm.mul_apply, iht]
    have hs1 : (strand (n := k + 2) a.castSucc).1 = a.1 :=
      (val_strand (n := k + 2) a.castSucc).trans (Fin.val_castSucc a)
    have hs2 : (strandSucc (n := k + 2) a.castSucc).1 = a.1 + 1 :=
      (val_strandSucc (n := k + 2) a.castSucc).trans (congrArg (· + 1) (Fin.val_castSucc a))
    by_cases hy : y.1 < k + 1
    · simp only [hy, ↓reduceDIte]
      rw [wordPerm_cons, Equiv.Perm.mul_apply]
      have hlt_wp := (wordPerm (n := k + 1) t ⟨y.1, hy⟩).isLt
      have ha_lt := a.isLt
      simp only [transposition_eq_swap, Equiv.swap_apply_def, Fin.ext_iff,
        Fin.val_castSucc, hs1, hs2, val_strand_succ_dim, val_strandSucc_succ_dim]
      split_ifs <;> simp only [Fin.val_castSucc, hs1, hs2,
        val_strand_succ_dim, val_strandSucc_succ_dim]
    · simp only [hy, ↓reduceDIte]
      have hne1 : y ≠ strand (n := k + 2) a.castSucc := by
        intro h1; have := congrArg Fin.val h1; rw [hs1] at this; omega
      have hne2 : y ≠ strandSucc (n := k + 2) a.castSucc := by
        intro h1; have := congrArg Fin.val h1; rw [hs2] at this; omega
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

private lemma wordPerm_finRange_succ_apply (m : ℕ) (x : Fin (m + 2)) :
    wordPerm (n := m + 2) (List.finRange (m + 1)) x =
      if h : x.1 = m + 1 then ⟨0, Nat.zero_lt_succ _⟩ else ⟨x.1 + 1, by omega⟩ := by
  induction m with
  | zero =>
    rw [List.finRange_succ, List.finRange_zero, List.map_nil, wordPerm_cons, wordPerm_nil, mul_one]
    fin_cases x <;> simp [Fin.ext_iff, transposition_eq_swap, Equiv.swap_apply_def]
  | succ m ih =>
    have hfin : List.finRange (m + 2) =
        (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦ i.castSucc) ++ [Fin.last (m + 1)] :=
      List.finRange_succ_last
    rw [hfin, wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, Equiv.Perm.mul_apply,
      wordPerm_map_castSucc]
    have h_last_s : (strand (n := m + 1 + 2) (Fin.last (m + 1))).1 = m + 1 :=
      val_strand (n := m + 1 + 2) _
    have h_last_ss : (strandSucc (n := m + 1 + 2) (Fin.last (m + 1))).1 = m + 2 :=
      val_strandSucc (n := m + 1 + 2) _
    have hx_lt_top : x.1 < m + 1 + 2 := x.2
    by_cases hxlt : x.1 < m + 1
    · have htr : transposition (Fin.last (m + 1)) x = x := by
        rw [transposition_eq_swap]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h1; have := congrArg Fin.val h1; rw [h_last_s] at this; omega
        · intro h1; have := congrArg Fin.val h1; rw [h_last_ss] at this; omega
      have hih := ih ⟨x.1, by omega⟩
      simp only [htr, show x.1 < m + 1 + 1 by omega, ↓reduceDIte, hih,
        show x.1 ≠ m + 1 by omega, show x.1 ≠ m + 1 + 1 by omega, Fin.ext_iff, Fin.val_castSucc]
    · by_cases hxm : x.1 = m + 1
      · have hx_eq_s : x = strand (n := m + 1 + 2) (Fin.last (m + 1)) :=
          Fin.ext (hxm.trans h_last_s.symm)
        have htr : transposition (Fin.last (m + 1)) x =
            strandSucc (n := m + 1 + 2) (Fin.last (m + 1)) := by
          rw [hx_eq_s]; exact transposition_apply_strand _
        simp only [htr, h_last_ss, show ¬ (m + 2 < m + 1 + 1) by omega, ↓reduceDIte, hxm,
          show ¬ (m + 1 = m + 1 + 1) by omega, Fin.ext_iff]
      · have hx_eq : x.1 = m + 1 + 1 := by omega
        have hx_eq_ss : x = strandSucc (n := m + 1 + 2) (Fin.last (m + 1)) :=
          Fin.ext (hx_eq.trans h_last_ss.symm)
        have htr : transposition (Fin.last (m + 1)) x =
            strand (n := m + 1 + 2) (Fin.last (m + 1)) := by
          rw [hx_eq_ss]; exact transposition_apply_strandSucc _
        have hih := ih ⟨m + 1, by omega⟩
        have hsub_eq : (⟨(strand (n := m + 1 + 2) (Fin.last (m + 1))).1,
            by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ := Fin.ext h_last_s
        simp only [htr, h_last_s, show m + 1 < m + 1 + 1 by omega, ↓reduceDIte, hih,
          hx_eq, Fin.ext_iff, Fin.val_castSucc]

/-- The standard bubble-sort network `S_0 = (1 2 ⋯ n-1)(1 2 ⋯ n-2)⋯(1 2)1` is a valid sorting
network for every `n : ℕ` (Section 5.3). -/
theorem isSortingNetwork_standardSortingNetwork (n : ℕ) :
    IsSortingNetwork n (standardSortingNetwork n) := by
  induction n with
  | zero =>
    rw [standardSortingNetwork_zero]
    refine ⟨rfl, ?_⟩
    ext x; exact Fin.elim0 x
  | succ m ih =>
    cases m with
    | zero =>
      rw [standardSortingNetwork_one]
      refine ⟨rfl, ?_⟩
      ext x; fin_cases x; rfl
    | succ m =>
      rcases ih with ⟨hlen, hprod⟩
      rw [standardSortingNetwork_succ_succ]
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_finRange, List.length_map, hlen]
        rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
      · rw [wordPerm_append]
        ext x
        simp only [Equiv.Perm.mul_apply]
        rw [wordPerm_map_castSucc]
        have hx_lt_top : x.1 < m + 1 + 1 := x.2
        by_cases hxlt : x.1 < m + 1
        · simp only [hxlt, ↓reduceDIte, hprod, Fin.revPerm_apply]
          rw [wordPerm_finRange_succ_apply]
          have hrev_val := Fin.val_rev (⟨x.1, hxlt⟩ : Fin (m + 1))
          have hrev_x := Fin.val_rev x
          split_ifs with hif <;>
            simp only [Fin.val_castSucc, hrev_val, hrev_x] at * <;>
            omega
        · have hx_eq : x.1 = m + 1 := by omega
          simp only [hxlt, ↓reduceDIte, Fin.revPerm_apply]
          rw [wordPerm_finRange_succ_apply]
          have hrev_x := Fin.val_rev x
          simp only [hx_eq, ↓reduceDIte, Fin.val_mk, hrev_x]
          omega

private lemma last_comm_past_double_castSucc {m : ℕ} (l : List (Fin m)) :
    IsCommutationEquiv (n := m + 3)
      ([Fin.last (m + 1)] ++ l.map (fun i : Fin m ↦ i.castSucc.castSucc))
      (l.map (fun i : Fin m ↦ i.castSucc.castSucc) ++ [Fin.last (m + 1)]) := by
  induction l with
  | nil => exact Relation.ReflTransGen.refl
  | cons a t ih =>
    have hstep : IsCommutationStep (n := m + 3)
        ([] ++ [Fin.last (m + 1), a.castSucc.castSucc] ++
          t.map (fun i : Fin m ↦ i.castSucc.castSucc))
        ([] ++ [a.castSucc.castSucc, Fin.last (m + 1)] ++
          t.map (fun i : Fin m ↦ i.castSucc.castSucc)) :=
      IsCommutationStep.swap [] _ _ _ (Or.inr (by simp))
    have h1 : IsCommutationEquiv (n := m + 3)
        ([Fin.last (m + 1)] ++ (a :: t).map (fun i : Fin m ↦ i.castSucc.castSucc))
        ([a.castSucc.castSucc] ++ ([Fin.last (m + 1)] ++
          t.map (fun i : Fin m ↦ i.castSucc.castSucc))) :=
      Relation.ReflTransGen.single (by simpa using hstep)
    exact h1.trans (by simpa using isCommutationEquiv_append_left [a.castSucc.castSucc] ih)

private lemma row_append_rev_standard_comm (m : ℕ) :
    IsCommutationEquiv (n := m + 2)
      (List.finRange (m + 1) ++
        ((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc))
      (((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc) ++
        (List.finRange (m + 1)).reverse) := by
  induction m with
  | zero =>
    rw [standardSortingNetwork_one]
    simp only [List.reverse_nil, List.map_nil, List.append_nil, List.nil_append]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    have hfin : List.finRange (m + 2) =
        (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦ i.castSucc) ++ [Fin.last (m + 1)] :=
      List.finRange_succ_last
    have hrev_std : (standardSortingNetwork (m + 2)).reverse =
        ((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc) ++
          (List.finRange (m + 1)).reverse := by
      rw [standardSortingNetwork_succ_succ, List.reverse_append, List.map_reverse]
    rw [hfin, hrev_std, List.map_append, List.map_map]
    have hmove_last :=
      last_comm_past_double_castSucc (m := m) (standardSortingNetwork (m + 1)).reverse
    have hstep1 : IsCommutationEquiv (n := m + 3)
        (((List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦ i.castSucc) ++ [Fin.last (m + 1)]) ++
          (((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc.castSucc) ++
            ((List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc)))
        ((((List.finRange (m + 1) ++
            ((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc)).map
            (fun i : Fin (m + 1) ↦ i.castSucc))) ++
          ([Fin.last (m + 1)] ++
            ((List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc))) := by
      have hassoc1 :
          ((List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦ i.castSucc) ++ [Fin.last (m + 1)]) ++
            (((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc.castSucc) ++
              ((List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc)) =
          (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦ i.castSucc) ++
            (([Fin.last (m + 1)] ++
              ((standardSortingNetwork (m + 1)).reverse).map
                (fun i : Fin m ↦ i.castSucc.castSucc)) ++
              ((List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc)) := by
        simp [List.append_assoc]
      have hassoc2 :
          (((List.finRange (m + 1) ++
            ((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc)).map
            (fun i : Fin (m + 1) ↦ i.castSucc))) ++
            ([Fin.last (m + 1)] ++
              ((List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc)) =
          (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦ i.castSucc) ++
            ((((standardSortingNetwork (m + 1)).reverse).map
                (fun i : Fin m ↦ i.castSucc.castSucc) ++
              [Fin.last (m + 1)]) ++
              ((List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc)) := by
        simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      rw [hassoc1, hassoc2]
      exact isCommutationEquiv_append_left _ (isCommutationEquiv_append_right _ hmove_last)
    have hih_cast := isCommutationEquiv_append_right
      ([Fin.last (m + 1)] ++
        ((List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc))
      (isCommutationEquiv_map_castSucc ih)
    have hfinal :
        ((((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc) ++
          (List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc)) ++
          ([Fin.last (m + 1)] ++
            ((List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc)) =
        (((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc.castSucc) ++
          ((List.finRange (m + 1)).reverse).map (fun i : Fin (m + 1) ↦ i.castSucc)) ++
          ((List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦ i.castSucc) ++
            [Fin.last (m + 1)]).reverse := by
      simp [List.map_append, List.map_map, Function.comp_def,
        List.reverse_append, List.append_assoc]
    exact hstep1.trans (hfinal ▸ hih_cast)

/-- **Section 5.3**: the standard bubble-sort sorting network `S_0 = standardSortingNetwork n` is
connected to its reverse `S_0^*` using only commutations (`|i - j| ≥ 2`). -/
theorem isCommutationEquiv_standardSortingNetwork_reverse (n : ℕ) :
    IsCommutationEquiv (standardSortingNetwork n) (standardSortingNetwork n).reverse := by
  induction n with
  | zero =>
    rw [standardSortingNetwork_zero]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    cases m with
    | zero =>
      rw [standardSortingNetwork_one]
      exact Relation.ReflTransGen.refl
    | succ m =>
      rw [standardSortingNetwork_succ_succ]
      have h1 : IsCommutationEquiv (n := m + 2)
          (List.finRange (m + 1) ++
            (standardSortingNetwork (m + 1)).map (fun i : Fin m ↦ i.castSucc))
          (List.finRange (m + 1) ++
            ((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc)) :=
        isCommutationEquiv_append_left _ (isCommutationEquiv_map_castSucc ih)
      have h2 := row_append_rev_standard_comm m
      have hrev :
          (List.finRange (m + 1) ++
            (standardSortingNetwork (m + 1)).map (fun i : Fin m ↦ i.castSucc)).reverse =
          ((standardSortingNetwork (m + 1)).reverse).map (fun i : Fin m ↦ i.castSucc) ++
            (List.finRange (m + 1)).reverse := by
        simp [List.map_reverse]
      exact h1.trans (hrev ▸ h2)

end StandardSortingNetwork

end Papers.arxiv_2104_12715
