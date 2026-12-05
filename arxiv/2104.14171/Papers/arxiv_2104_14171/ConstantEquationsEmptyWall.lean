module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14171.ConstantEquationsEmptyPoly
import Mathlib.Data.List.Infix

/-!
# Section 4 (Part IIIb): Reversal-Wall Pinning Lemma (`arXiv:2104.14171`, §4)

Pinning lemma for the single-wall empty-blocks construction of Theorem 7
(`prop:W-hard-2eq-emptyBlocks`): any satisfying empty-block assignment to the two reversal-wall
equations must map the prefix `Γ`-blocks to `γ^{2κ+1}` and the post-wall blocks to the common
tail string.
-/

public section

namespace Papers.arxiv_2104_14171

open Cslib Cslib.Complexity
open scoped List

theorem list_split_unique_char {a : ℕ} {l₁ r₁ l₂ r₂ : List ℕ}
    (h1 : a ∉ l₁) (h2 : a ∉ l₂) (heq : l₁ ++ a :: r₁ = l₂ ++ a :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simpa using heq
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) h2
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) h1
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      obtain ⟨hl, hr⟩ := ih (fun hm ↦ h1 (List.mem_cons_of_mem _ hm))
        (fun hm ↦ h2 (List.mem_cons_of_mem _ hm)) htail
      exact ⟨congrArg (x :: ·) hl, hr⟩

theorem evalBlocks_split_unique {σ : ℕ → List ℕ} {a : ℕ} :
    ∀ (bs : List ℕ) {Tpre Tsuf : List ℕ},
      a ∉ Tpre → a ∉ Tsuf → evalBlocks σ bs = Tpre ++ a :: Tsuf →
      ∃ (p : ℕ) (hp : p < bs.length) (u v : List ℕ),
        σ bs[p] = u ++ a :: v ∧
        evalBlocks σ (bs.take p) ++ u = Tpre ∧
        v ++ evalBlocks σ (bs.drop (p + 1)) = Tsuf ∧
        (∀ (j : ℕ) (hj : j < bs.length), j ≠ p → a ∉ σ bs[j])
  | [], _, _, _, _, heq => by
    simp [evalBlocks] at heq
  | b :: bs', Tpre, Tsuf, hpre, hsuf, heq => by
    rw [evalBlocks_cons] at heq
    by_cases hab : a ∈ σ b
    · obtain ⟨u, v, huv⟩ := List.append_of_mem hab
      have heq' : u ++ a :: (v ++ evalBlocks σ bs') = Tpre ++ a :: Tsuf := by
        simpa [huv, List.append_assoc] using heq
      have hcnt : (u ++ a :: (v ++ evalBlocks σ bs')).count a = 1 := by
        rw [heq', List.count_append, List.count_cons_self, List.count_eq_zero.2 hpre,
          List.count_eq_zero.2 hsuf]
      have hu_na : a ∉ u := by
        intro hm; rw [List.count_append, List.count_cons_self] at hcnt
        have := List.count_pos_iff.2 hm; omega
      have hrest_na : a ∉ v ++ evalBlocks σ bs' := by
        intro hm; rw [List.count_append, List.count_cons_self] at hcnt
        have := List.count_pos_iff.2 hm; omega
      obtain ⟨hu_eq, hv_eq⟩ := list_split_unique_char hu_na hpre heq'
      refine ⟨0, by simp, u, v, huv, by simpa [evalBlocks_eq_flatMap] using hu_eq, hv_eq, ?_⟩
      intro j hj hne
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        intro hm
        apply hrest_na
        refine List.mem_append_right v ?_
        exact List.mem_flatMap.2 ⟨bs'[j']'(by simp at hj; omega), List.getElem_mem _, hm⟩
    · have hlen_le : (σ b).length ≤ Tpre.length := by
        by_contra hlt; push Not at hlt
        have hget := congrArg (fun l ↦ l[Tpre.length]?) heq
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
          List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        exact hab (hget ▸ List.getElem_mem hlt)
      have hpre_eq : σ b ++ Tpre.drop (σ b).length = Tpre := by
        have ht := congrArg (List.take (σ b).length) heq
        rw [List.take_left, List.take_append_of_le_length hlen_le] at ht
        nth_rw 1 [ht]
        exact List.take_append_drop _ _
      have htail : evalBlocks σ bs' = Tpre.drop (σ b).length ++ a :: Tsuf := by
        have hd := congrArg (List.drop (σ b).length) heq
        rw [List.drop_left, List.drop_append_of_le_length hlen_le] at hd
        exact hd
      have hpre'_na : a ∉ Tpre.drop (σ b).length := fun hm ↦
        hpre (hpre_eq ▸ List.mem_append_right _ hm)
      obtain ⟨p', hp', u, v, hσp, hpre', hsuf', huniq'⟩ :=
        evalBlocks_split_unique bs' hpre'_na hsuf htail
      refine ⟨p' + 1, by simp; omega, u, v, hσp, ?_, hsuf', ?_⟩
      · simp only [List.take_succ_cons, evalBlocks_cons, List.append_assoc, hpre', hpre_eq]
      · intro j hj hne
        cases j with
        | zero => exact hab
        | succ j' => exact huniq' j' (by simp at hj; omega) (by omega)

theorem evalBlocks_between_eq {σ : ℕ → List ℕ} {bs : List ℕ}
    {a b : ℕ} {Tpre Tmid Tsuf : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < bs.length)
    {u₁ v₁ u₂ v₂ : List ℕ}
    (ha_pre : a ∉ Tpre) (ha_mid : a ∉ Tmid) (hab : a ≠ b) (ha_suf : a ∉ Tsuf)
    (hb_pre : b ∉ Tpre) (hb_mid : b ∉ Tmid) (hb_suf : b ∉ Tsuf)
    (heval : evalBlocks σ bs = Tpre ++ a :: (Tmid ++ b :: Tsuf))
    (hσi : σ bs[i] = u₁ ++ a :: v₁) (hσj : σ bs[j] = u₂ ++ b :: v₂) :
    v₁ ++ evalBlocks σ ((bs.drop (i + 1)).take (j - (i + 1))) ++ u₂ = Tmid := by
  have hcnt_a : (evalBlocks σ bs).count a = 1 := by
    simp only [heval, List.count_append, List.count_cons_self, List.count_cons,
      beq_eq_false_iff_ne.2 hab.symm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      List.count_eq_zero.2 ha_pre, List.count_eq_zero.2 ha_mid, List.count_eq_zero.2 ha_suf]
  have hcnt_b : (evalBlocks σ bs).count b = 1 := by
    simp only [heval, List.count_append, List.count_cons, beq_eq_false_iff_ne.2 hab,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      List.count_eq_zero.2 hb_pre, List.count_eq_zero.2 hb_mid, List.count_eq_zero.2 hb_suf]
  have hi : i < bs.length := hij.trans hj
  have hbs_split : bs = bs.take i ++ bs[i] ::
      ((bs.drop (i + 1)).take (j - (i + 1)) ++ bs[j] :: bs.drop (j + 1)) := by
    have h1 : bs = bs.take i ++ bs[i] :: bs.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have h2 : bs.drop (i + 1) = (bs.drop (i + 1)).take (j - (i + 1)) ++
        bs[j] :: bs.drop (j + 1) := by
      have hj' : j - (i + 1) < (bs.drop (i + 1)).length := by simp; omega
      have hdrop : (bs.drop (i + 1)).drop (j - (i + 1)) = bs[j] :: bs.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons hj', List.getElem_drop, List.drop_drop]
        simp only [show i + 1 + (j - (i + 1)) = j by omega,
          show i + 1 + (j - (i + 1) + 1) = j + 1 by omega]
      rw [← hdrop, List.take_append_drop]
    rw [← h2]; exact h1
  have heq_a : (evalBlocks σ (bs.take i) ++ u₁) ++ a ::
      (v₁ ++ evalBlocks σ ((bs.drop (i + 1)).take (j - (i + 1))) ++ u₂ ++
        b :: (v₂ ++ evalBlocks σ (bs.drop (j + 1)))) = Tpre ++ a :: (Tmid ++ b :: Tsuf) := by
    conv_rhs => rw [← heval, hbs_split]
    simp only [evalBlocks_append, evalBlocks_cons, hσi, hσj, List.append_assoc, List.cons_append]
  have ha_l : a ∉ evalBlocks σ (bs.take i) ++ u₁ := by
    intro hm
    have h1 := congrArg (List.count a) heq_a
    rw [List.count_append, List.count_cons_self] at h1
    have h2 := List.count_pos_iff.2 hm
    rw [← heval] at h1
    omega
  have hsuf_eq := (list_split_unique_char ha_l ha_pre heq_a).2
  have hb_l : b ∉ v₁ ++ evalBlocks σ ((bs.drop (i + 1)).take (j - (i + 1))) ++ u₂ := by
    intro hm
    have h1 := congrArg (List.count b) hsuf_eq
    simp only [List.count_append, List.count_cons_self,
      List.count_eq_zero.2 hb_mid, List.count_eq_zero.2 hb_suf] at h1
    have h2 := List.count_pos_iff.2 hm
    simp only [List.count_append] at h2
    omega
  exact (list_split_unique_char hb_l hb_mid hsuf_eq).1

/-- In `vertBlocks7 κ mkG mkX`, every `mkG s'` (`s' < s`) occurs strictly before `mkG s`. -/
theorem vertBlocks7_gamma_order (κ : ℕ) (mkG : ℕ → ℕ) (mkX : ℕ → ℕ → ℕ) (s : ℕ)
    (hs : s < 2 * κ + 1) :
    ∃ pre suf, vertBlocks7 κ mkG mkX = pre ++ mkG s :: suf ∧
      ∀ s' < s, mkG s' ∈ pre := by
  cases s with
  | zero =>
    refine ⟨[], [idA7 0] ++ (List.range κ).flatMap (fun i ↦
      [mkG (2 * i + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (mkX i) ++
        [mkG (2 * i + 2), idA7 (i + 1)]), by simp [vertBlocks7_eq], fun s' h ↦ by omega⟩
  | succ s0 =>
    let i := s0 / 2
    have hi : i < κ := by omega
    have hrange : List.range κ = List.range i ++ i ::
        (List.range (κ - (i + 1))).map (i + 1 + ·) := by
      refine List.ext_getElem (by simp; omega) fun idx h1 _ ↦ ?_
      simp only [List.length_range] at h1
      by_cases hlt : idx < i
      · rw [List.getElem_append_left (by simp [hlt])]; simp
      · by_cases heq : idx = i
        · subst heq; rw [List.getElem_append_right (by simp)]; simp
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show i < idx by omega)
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range, show i + d + 1 - i = d + 1 by omega,
            List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
    by_cases hev : s0 % 2 = 0
    · have hs_eq : s0 + 1 = 2 * i + 1 := by omega
      refine ⟨[mkG 0, idA7 0] ++ (List.range i).flatMap (fun r ↦
          [mkG (2 * r + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ r)).map (mkX r) ++
            [mkG (2 * r + 2), idA7 (r + 1)]),
        ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (mkX i) ++
          [mkG (2 * i + 2), idA7 (i + 1)] ++
          ((List.range (κ - (i + 1))).map (i + 1 + ·)).flatMap (fun r ↦
            [mkG (2 * r + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ r)).map (mkX r) ++
              [mkG (2 * r + 2), idA7 (r + 1)]),
        by simp only [vertBlocks7_eq, hs_eq]; rw [hrange]; simp [List.flatMap_append,
          List.flatMap_cons, List.append_assoc], ?_⟩
      intro s' hs'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range]
      cases s' with
      | zero => exact Or.inl (Or.inl rfl)
      | succ s'0 =>
        right
        refine ⟨s'0 / 2, by omega, ?_⟩
        by_cases h2 : s'0 % 2 = 0
        · left; left; congr 1; omega
        · right; left; congr 1; omega
    · have hs_eq : s0 + 1 = 2 * i + 2 := by omega
      refine ⟨[mkG 0, idA7 0] ++ (List.range i).flatMap (fun r ↦
          [mkG (2 * r + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ r)).map (mkX r) ++
            [mkG (2 * r + 2), idA7 (r + 1)]) ++
          [mkG (2 * i + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (mkX i),
        [idA7 (i + 1)] ++
          ((List.range (κ - (i + 1))).map (i + 1 + ·)).flatMap (fun r ↦
            [mkG (2 * r + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ r)).map (mkX r) ++
              [mkG (2 * r + 2), idA7 (r + 1)]),
        by simp only [vertBlocks7_eq, hs_eq]; rw [hrange]; simp [List.flatMap_append,
          List.flatMap_cons, List.append_assoc], ?_⟩
      intro s' hs'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range]
      cases s' with
      | zero => exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
      | succ s'0 =>
        by_cases hlt : s'0 / 2 < i
        · left; left; right
          refine ⟨s'0 / 2, hlt, ?_⟩
          by_cases h2 : s'0 % 2 = 0
          · left; left; congr 1; omega
          · right; left; congr 1; omega
        · left; right; congr 1; omega

/-- **Reversal-wall pinning lemma**: for the repaired Theorem 7 equations, any empty-block
satisfying assignment pins the reversal wall `Φ₀ … Φ_{K-1}` identically and separates the
`Γ`-prefixes from the common tail in both equations. -/
theorem reversal_wall_extract {κ γ phiBase : ℕ} {tail : List ℕ} {σ : ℕ → List ℕ}
    (hγ_lt : γ < phiBase) (htail_lt : ∀ a ∈ tail, a < phiBase)
    (hnd1 : (gammaBlocks7 (idG7 κ (orderedPairs κ).length) κ ++
        phiBlocks7 κ (orderedPairs κ).length ++ [idZ7] ++
        vertBlocks7 κ (idG7' κ (orderedPairs κ).length) (idX7 κ (orderedPairs κ).length) ++
        [idZ7'] ++ edgeBlocks7 κ (orderedPairs κ) (idX7' κ (orderedPairs κ).length)).Nodup)
    (hnd2 : (gammaBlocks7 (idG7' κ (orderedPairs κ).length) κ ++
        phiBlocks7Rev κ (orderedPairs κ).length ++ [idZ7'] ++
        vertBlocks7 κ (idG7 κ (orderedPairs κ).length) (idX7' κ (orderedPairs κ).length) ++
        [idZ7] ++ edgeBlocks7 κ (orderedPairs κ) (idX7 κ (orderedPairs κ).length)).Nodup)
    (hblks_same : ∀ b,
      (b ∈ gammaBlocks7 (idG7 κ (orderedPairs κ).length) κ ++
        phiBlocks7 κ (orderedPairs κ).length ++ [idZ7] ++
        vertBlocks7 κ (idG7' κ (orderedPairs κ).length) (idX7 κ (orderedPairs κ).length) ++
        [idZ7'] ++ edgeBlocks7 κ (orderedPairs κ) (idX7' κ (orderedPairs κ).length)) ↔
      (b ∈ gammaBlocks7 (idG7' κ (orderedPairs κ).length) κ ++
        phiBlocks7Rev κ (orderedPairs κ).length ++ [idZ7'] ++
        vertBlocks7 κ (idG7 κ (orderedPairs κ).length) (idX7' κ (orderedPairs κ).length) ++
        [idZ7] ++ edgeBlocks7 κ (orderedPairs κ) (idX7 κ (orderedPairs κ).length)))
    (hsat1 : evalBlocks σ (gammaBlocks7 (idG7 κ (orderedPairs κ).length) κ ++
        phiBlocks7 κ (orderedPairs κ).length ++ [idZ7] ++
        vertBlocks7 κ (idG7' κ (orderedPairs κ).length) (idX7 κ (orderedPairs κ).length) ++
        [idZ7'] ++ edgeBlocks7 κ (orderedPairs κ) (idX7' κ (orderedPairs κ).length)) =
      List.replicate (2 * κ + 1) γ ++
        (List.range (wallLen7 κ)).map (fun t ↦ phiBase + t) ++ tail)
    (hsat2 : evalBlocks σ (gammaBlocks7 (idG7' κ (orderedPairs κ).length) κ ++
        phiBlocks7Rev κ (orderedPairs κ).length ++ [idZ7'] ++
        vertBlocks7 κ (idG7 κ (orderedPairs κ).length) (idX7' κ (orderedPairs κ).length) ++
        [idZ7] ++ edgeBlocks7 κ (orderedPairs κ) (idX7 κ (orderedPairs κ).length)) =
      List.replicate (2 * κ + 1) γ ++
        (List.range (wallLen7 κ)).map (fun t ↦ phiBase + (wallLen7 κ - 1 - t)) ++ tail) :
    evalBlocks σ (gammaBlocks7 (idG7 κ (orderedPairs κ).length) κ) =
      List.replicate (2 * κ + 1) γ ∧
    evalBlocks σ (gammaBlocks7 (idG7' κ (orderedPairs κ).length) κ) =
      List.replicate (2 * κ + 1) γ ∧
    evalBlocks σ ([idZ7] ++
        vertBlocks7 κ (idG7' κ (orderedPairs κ).length) (idX7 κ (orderedPairs κ).length) ++
        [idZ7'] ++ edgeBlocks7 κ (orderedPairs κ) (idX7' κ (orderedPairs κ).length)) = tail ∧
    evalBlocks σ ([idZ7'] ++
        vertBlocks7 κ (idG7 κ (orderedPairs κ).length) (idX7' κ (orderedPairs κ).length) ++
        [idZ7] ++ edgeBlocks7 κ (orderedPairs κ) (idX7 κ (orderedPairs κ).length)) = tail := by
  set ps := orderedPairs κ
  set pLen := ps.length
  set K := wallLen7 κ
  set tgt1 := List.replicate (2 * κ + 1) γ ++ (List.range K).map (fun t ↦ phiBase + t) ++ tail
  set tgt2 := List.replicate (2 * κ + 1) γ ++
    (List.range K).map (fun t ↦ phiBase + (K - 1 - t)) ++ tail
  set blks1 := gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
    [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
    [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)
  set blks2 := gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
    [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
    [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)
  have hK_ge2 : 2 ≤ K := by dsimp only [K, wallLen7_eq]; omega
  -- Split `tgt1` and `tgt2` at any `phiBase + t` (`t < K`)
  have htgt1_split : ∀ t < K,
      tgt1 = (List.replicate (2 * κ + 1) γ ++ (List.range t).map (fun s ↦ phiBase + s)) ++
        (phiBase + t) ::
          (((List.range (K - (t + 1))).map (fun s ↦ phiBase + (t + 1 + s))) ++ tail) := by
    intro t ht
    have hr : List.range K = List.range t ++ t :: (List.range (K - (t + 1))).map (t + 1 + ·) := by
      refine List.ext_getElem (by simp; omega) fun idx h1 _ ↦ ?_
      simp only [List.length_range] at h1
      by_cases hlt : idx < t
      · rw [List.getElem_append_left (by simp [hlt])]; simp
      · by_cases heq : idx = t
        · subst heq; rw [List.getElem_append_right (by simp)]; simp
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show t < idx by omega)
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range, show t + d + 1 - t = d + 1 by omega,
            List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
    simp only [tgt1, hr, List.map_append, List.map_cons, List.map_map, List.append_assoc]
    rfl
  have htgt2_split : ∀ t < K,
      tgt2 = (List.replicate (2 * κ + 1) γ ++
        (List.range (K - 1 - t)).map (fun s ↦ phiBase + (K - 1 - s))) ++
        (phiBase + t) ::
          (((List.range t).map (fun s ↦ phiBase + (t - 1 - s))) ++ tail) := by
    intro t ht
    have hmap : (List.range K).map (fun s ↦ phiBase + (K - 1 - s)) =
        (List.range (K - 1 - t)).map (fun s ↦ phiBase + (K - 1 - s)) ++
          (phiBase + t) :: (List.range t).map (fun s ↦ phiBase + (t - 1 - s)) := by
      refine List.ext_getElem (by simp; omega) fun idx h1 _ ↦ ?_
      simp only [List.length_map, List.length_range] at h1
      by_cases hlt : idx < K - 1 - t
      · rw [List.getElem_append_left (by simp [hlt])]; simp
      · by_cases heq : idx = K - 1 - t
        · subst heq; rw [List.getElem_append_right (by simp)]; simp; omega
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show K - 1 - t < idx by omega)
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range,
            show K - 1 - t + d + 1 - (K - 1 - t) = d + 1 by omega,
            List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
    simp only [tgt2, hmap, List.append_assoc, List.cons_append]
  -- Extract unique block positions `p₁ t` in `blks1` and `p₂ t` in `blks2` for each `t < K`
  have hex1 : ∀ t < K, ∃ (p : ℕ) (hp : p < blks1.length) (u v : List ℕ),
      σ blks1[p] = u ++ (phiBase + t) :: v ∧
      evalBlocks σ (blks1.take p) ++ u =
        List.replicate (2 * κ + 1) γ ++ (List.range t).map (fun s ↦ phiBase + s) ∧
      v ++ evalBlocks σ (blks1.drop (p + 1)) =
        (List.range (K - (t + 1))).map (fun s ↦ phiBase + (t + 1 + s)) ++ tail ∧
      (∀ (j : ℕ) (hj : j < blks1.length), j ≠ p → phiBase + t ∉ σ blks1[j]) := by
    intro t ht
    refine evalBlocks_split_unique blks1 ?_ ?_ (hsat1.trans (htgt1_split t ht))
    · simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
      rintro (⟨_, h⟩ | ⟨s, hs, h⟩) <;> omega
    · simp only [List.mem_append, List.mem_map, List.mem_range]
      rintro (⟨s, hs, h⟩ | hm)
      · omega
      · have := htail_lt _ hm; omega
  have hex2 : ∀ t < K, ∃ (p : ℕ) (hp : p < blks2.length) (u v : List ℕ),
      σ blks2[p] = u ++ (phiBase + t) :: v ∧
      evalBlocks σ (blks2.take p) ++ u =
        List.replicate (2 * κ + 1) γ ++
          (List.range (K - 1 - t)).map (fun s ↦ phiBase + (K - 1 - s)) ∧
      v ++ evalBlocks σ (blks2.drop (p + 1)) =
        (List.range t).map (fun s ↦ phiBase + (t - 1 - s)) ++ tail ∧
      (∀ (j : ℕ) (hj : j < blks2.length), j ≠ p → phiBase + t ∉ σ blks2[j]) := by
    intro t ht
    refine evalBlocks_split_unique blks2 ?_ ?_ (hsat2.trans (htgt2_split t ht))
    · simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
      rintro (⟨_, h⟩ | ⟨s, hs, h⟩) <;> omega
    · simp only [List.mem_append, List.mem_map, List.mem_range]
      rintro (⟨s, hs, h⟩ | hm)
      · omega
      · have := htail_lt _ hm; omega
  classical
  choose p₁ hp₁ u₁ v₁ hσ₁ hpre₁ hsuf₁ huniq₁ using hex1
  choose p₂ hp₂ u₂ v₂ hσ₂ hpre₂ hsuf₂ huniq₂ using hex2
  -- `blks1` and `blks2` have the exact same set of blocks and are both `.Nodup`
  -- Each `phiBase + t` lives in the SAME block `blks1[p₁ t] = blks2[p₂ t]`
  have hsame_blk : ∀ t (ht : t < K), blks1[p₁ t ht]'(hp₁ t ht) = blks2[p₂ t ht]'(hp₂ t ht) := by
    intro t ht
    have hmem2 : blks1[p₁ t ht]'(hp₁ t ht) ∈ blks2 :=
      (hblks_same _).1 (List.getElem_mem _)
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem2
    have hφ_in : phiBase + t ∈ σ blks2[j] := by
      rw [hget, hσ₁ t ht]; simp
    by_cases hjp : j = p₂ t ht
    · subst hjp; exact hget.symm
    · exact absurd hφ_in (huniq₂ t ht j hj hjp)
  -- `p₁` is strictly increasing and `p₂` is strictly decreasing on `[0, K)`
  have hblk_ne : ∀ t₁ t₂ (ht₁ : t₁ < K) (ht₂ : t₂ < K), t₁ < t₂ →
      blks1[p₁ t₁ ht₁]'(hp₁ t₁ ht₁) ≠ blks1[p₁ t₂ ht₂]'(hp₁ t₂ ht₂) := by
    intro t₁ t₂ ht₁ ht₂ hlt heq
    have hp_eq : p₁ t₁ ht₁ = p₁ t₂ ht₂ := (List.Nodup.getElem_inj_iff hnd1).1 heq
    have hp2_eq : p₂ t₁ ht₁ = p₂ t₂ ht₂ := by
      apply (List.Nodup.getElem_inj_iff hnd2).1
      rw [← hsame_blk t₁ ht₁, ← hsame_blk t₂ ht₂, heq]
    -- In `σ (blks1[p₁ t₁])`, `phiBase + t₁` appears before `phiBase + t₂` (from `tgt1`),
    -- yet `phiBase + t₂` appears before `phiBase + t₁` (from `tgt2`)!
    have h1_in_u2 : phiBase + t₁ ∈ u₁ t₂ ht₂ := by
      have hm : phiBase + t₁ ∈ evalBlocks σ (blks1.take (p₁ t₂ ht₂)) ++ u₁ t₂ ht₂ := by
        rw [hpre₁ t₂ ht₂]; simp only [List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨t₁, hlt, rfl⟩
      rcases List.mem_append.1 hm with hpre | hu
      · exfalso
        obtain ⟨b, hb, hφb⟩ := List.mem_flatMap.1 hpre
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        simp only [List.length_take] at hj
        have hj_lt : j < p₁ t₁ ht₁ := by omega
        rw [List.getElem_take] at hφb
        exact huniq₁ t₁ ht₁ j (by omega) (by omega) hφb
      · exact hu
    have h2_in_u1 : phiBase + t₂ ∈ u₂ t₁ ht₁ := by
      have hm : phiBase + t₂ ∈ evalBlocks σ (blks2.take (p₂ t₁ ht₁)) ++ u₂ t₁ ht₁ := by
        rw [hpre₂ t₁ ht₁]; simp only [List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨K - 1 - t₂, by omega, by congr 1; omega⟩
      rcases List.mem_append.1 hm with hpre | hu
      · exfalso
        obtain ⟨b, hb, hφb⟩ := List.mem_flatMap.1 hpre
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        simp only [List.length_take] at hj
        rw [List.getElem_take] at hφb
        exact huniq₂ t₂ ht₂ j (by omega) (by omega) hφb
      · exact hu
    -- Now `σ b` equals both `u₁ t₂ ++ (phiBase + t₂) :: v₁ t₂` (with `phiBase + t₁ ∈ u₁ t₂`)
    -- and `u₂ t₁ ++ (phiBase + t₁) :: v₂ t₁` (with `phiBase + t₂ ∈ u₂ t₁`)!
    -- Comparing lengths of prefixes before `phiBase + t₁` and `phiBase + t₂` yields `False`.
    have hσ_eq : u₁ t₂ ht₂ ++ (phiBase + t₂) :: v₁ t₂ ht₂ =
        u₂ t₁ ht₁ ++ (phiBase + t₁) :: v₂ t₁ ht₁ := by
      rw [← hσ₁ t₂ ht₂, ← hσ₂ t₁ ht₁, ← hsame_blk t₁ ht₁, heq]
    obtain ⟨a₁, b₁, hab₁⟩ := List.append_of_mem h1_in_u2
    obtain ⟨a₂, b₂, hab₂⟩ := List.append_of_mem h2_in_u1
    -- `phiBase + t₁` is unique in `σ b` (since unique in `tgt1`), so `a₁ = u₂ t₁`
    have hna1 : phiBase + t₁ ∉ u₂ t₁ ht₁ := by
      intro hm
      have hcnt := congrArg (List.count (phiBase + t₁)) (hpre₂ t₁ ht₁)
      have h1 : (evalBlocks σ (blks2.take (p₂ t₁ ht₁)) ++ u₂ t₁ ht₁).count (phiBase + t₁) ≥ 1 := by
        rw [List.count_append]; have := List.count_pos_iff.2 hm; omega
      have h2 : (List.replicate (2 * κ + 1) γ ++
          (List.range (K - 1 - t₁)).map (fun s ↦ phiBase + (K - 1 - s))).count
            (phiBase + t₁) = 0 := by
        rw [List.count_eq_zero]
        simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
        rintro (⟨_, h⟩ | ⟨s, hs, h⟩) <;> omega
      omega
    have hna1' : phiBase + t₁ ∉ a₁ := by
      intro hm
      have hmem_pre : phiBase + t₁ ∈ a₁ ++ (phiBase + t₁) :: b₁ :=
        List.mem_append_left _ hm
      have hcnt_u : (u₁ t₂ ht₂).count (phiBase + t₁) ≥ 2 := by
        rw [hab₁, List.count_append, List.count_cons_self]
        have := List.count_pos_iff.2 hm; omega
      have hcnt_pre := congrArg (List.count (phiBase + t₁)) (hpre₁ t₂ ht₂)
      have hcnt_rhs : (List.replicate (2 * κ + 1) γ ++
          (List.range t₂).map (fun s ↦ phiBase + s)).count (phiBase + t₁) ≤ 1 := by
        have hnot_rep : phiBase + t₁ ∉ List.replicate (2 * κ + 1) γ := by
          simp only [List.mem_replicate, not_and]; intro _; omega
        rw [List.count_append, List.count_eq_zero.2 hnot_rep, Nat.zero_add]
        have hnd : ((List.range t₂).map fun s ↦ phiBase + s).Nodup :=
          List.Nodup.map_on (fun x _ y _ h ↦ by omega) List.nodup_range
        exact List.nodup_iff_count_le_one.1 hnd (phiBase + t₁)
      rw [List.count_append] at hcnt_pre; omega
    have heq_a1 : a₁ = u₂ t₁ ht₁ := by
      have := list_split_unique_char hna1' hna1 (by simpa [hab₁, List.append_assoc] using hσ_eq)
      exact this.1
    -- But `phiBase + t₂ ∈ u₂ t₁ = a₁`, contradicting `phiBase + t₂ ∉ u₁ t₂`!
    have h2_in_u1_t2 : phiBase + t₂ ∈ u₁ t₂ ht₂ := by
      rw [hab₁, heq_a1]; exact List.mem_append_left _ h2_in_u1
    have hcnt_pre := congrArg (List.count (phiBase + t₂)) (hpre₁ t₂ ht₂)
    have h1 : (evalBlocks σ (blks1.take (p₁ t₂ ht₂)) ++ u₁ t₂ ht₂).count (phiBase + t₂) ≥ 1 := by
      rw [List.count_append]; have := List.count_pos_iff.2 h2_in_u1_t2; omega
    have h2 : (List.replicate (2 * κ + 1) γ ++
        (List.range t₂).map (fun s ↦ phiBase + s)).count (phiBase + t₂) = 0 := by
      rw [List.count_eq_zero]
      simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
      rintro (⟨_, h⟩ | ⟨s, hs, h⟩) <;> omega
    omega
  have hp₁_mono : ∀ t₁ t₂ (ht₁ : t₁ < K) (ht₂ : t₂ < K), t₁ < t₂ →
      p₁ t₁ ht₁ < p₁ t₂ ht₂ := by
    intro t₁ t₂ ht₁ ht₂ hlt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hblk_ne t₁ t₂ ht₁ ht₂ hlt (by simp [heq])
    · have hm : phiBase + t₂ ∈ evalBlocks σ (blks1.take (p₁ t₁ ht₁)) ++ u₁ t₁ ht₁ := by
        refine List.mem_append_left _ (List.mem_flatMap.2 ⟨blks1[p₁ t₂ ht₂]'(hp₁ t₂ ht₂), ?_, ?_⟩)
        · have hm' : (blks1.take (p₁ t₁ ht₁))[p₁ t₂ ht₂]'(by
              have := hp₁ t₁ ht₁; simp; omega) ∈
              blks1.take (p₁ t₁ ht₁) := List.getElem_mem _
          simpa [List.getElem_take] using hm'
        · rw [hσ₁ t₂ ht₂]; simp
      rw [hpre₁ t₁ ht₁] at hm
      simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range] at hm
      rcases hm with ⟨_, h⟩ | ⟨s, hs, h⟩ <;> omega
  have hp₂_anti : ∀ t₁ t₂ (ht₁ : t₁ < K) (ht₂ : t₂ < K), t₁ < t₂ →
      p₂ t₂ ht₂ < p₂ t₁ ht₁ := by
    intro t₁ t₂ ht₁ ht₂ hlt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · apply hblk_ne t₁ t₂ ht₁ ht₂ hlt
      rw [hsame_blk t₁ ht₁, hsame_blk t₂ ht₂]; simp [heq]
    · have hm : phiBase + t₁ ∈ evalBlocks σ (blks2.take (p₂ t₂ ht₂)) ++ u₂ t₂ ht₂ := by
        refine List.mem_append_left _ (List.mem_flatMap.2 ⟨blks2[p₂ t₁ ht₁]'(hp₂ t₁ ht₁), ?_, ?_⟩)
        · have hm' : (blks2.take (p₂ t₂ ht₂))[p₂ t₁ ht₁]'(by
              have := hp₂ t₂ ht₂; simp; omega) ∈
              blks2.take (p₂ t₂ ht₂) := List.getElem_mem _
          simpa [List.getElem_take] using hm'
        · rw [hσ₂ t₁ ht₁]; simp
      rw [hpre₂ t₂ ht₂] at hm
      simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range] at hm
      rcases hm with ⟨_, h⟩ | ⟨s, hs, h⟩ <;> omega
  -- Pigeonhole: since `nonPhiLen < K`, some `r < K` has `p₁ r` in the `Φ` window!
  have hlen_blks1_sub : blks1.length - K < K := by
    have hlenG : (gammaBlocks7 (idG7 κ pLen) κ).length = 2 * κ + 1 := by simp [gammaBlocks7_eq]
    have hlenP : (phiBlocks7 κ pLen).length = K := by simp [phiBlocks7_eq, K]
    have hlenV := length_vertBlocks7_le κ (idG7' κ pLen) (idX7 κ pLen)
    have hlenE : (edgeBlocks7 κ ps (idX7' κ pLen)).length ≤ 3 * (κ * κ / 2) + 1 := by
      simp only [edgeBlocks7_eq]
      simp only [List.length_append, List.length_singleton,
        List.length_flatMap]
      have hmap : (ps.zipIdx.map fun (p, idx) ↦
          ([idX7' κ pLen p.1 p.2, idX7' κ pLen p.2 p.1, idB7 κ (idx + 1)]).length) =
          List.replicate ps.length 3 := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [hmap, List.sum_replicate, smul_eq_mul]
      have h2 : 2 * ps.length ≤ κ * κ := two_mul_length_orderedPairs_le κ; omega
    have hblks_len : blks1.length = (2 * κ + 1) + K + 1 +
        (vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen)).length + 1 +
        (edgeBlocks7 κ ps (idX7' κ pLen)).length := by
      simp only [blks1, List.length_append, List.length_singleton, hlenG, hlenP]
    have hK_def : K = 3 * (κ * κ) + 5 * κ + 7 := by dsimp only [K, wallLen7_eq]; ring
    have hdiv : 2 * (κ * κ / 2) ≤ κ * κ := Nat.mul_div_le (κ * κ) 2
    omega
  have hex_r : ∃ (r : ℕ) (hr : r < K), 2 * κ + 1 ≤ p₁ r hr ∧ p₁ r hr < 2 * κ + 1 + K := by
    by_contra hall
    push Not at hall
    -- Every `p₁ t` lies in `{0..2κ} ∪ {2κ+1+K .. blks1.length-1}`, cardinality `blks1.length - K <
    -- K`
    let S : Finset ℕ := (Finset.range blks1.length).filter
      fun idx ↦ idx < 2 * κ + 1 ∨ 2 * κ + 1 + K ≤ idx
    have hScard : S.card ≤ blks1.length - K := by
      have hpart : S ∪ ((Finset.range K).image (· + (2 * κ + 1))) ⊆
          Finset.range blks1.length := by
        intro a ha
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
          S] at ha ⊢
        rcases ha with ⟨h1, _⟩ | ⟨t, ht, rfl⟩
        · exact h1
        · have : (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen).length ≤ blks1.length := by
            simp [blks1]
          simp only [List.length_append, gammaBlocks7_eq, phiBlocks7_eq, List.length_map,
            List.length_range] at this
          omega
      have hdisj : Disjoint S ((Finset.range K).image (· + (2 * κ + 1))) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at ha1 ha2
        obtain ⟨t, ht, rfl⟩ := ha2
        omega
      have hcard_u := Finset.card_le_card hpart
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
        (fun a b h ↦ by omega), Finset.card_range, Finset.card_range] at hcard_u
      omega
    let img : Finset ℕ := (Finset.range K).attach.image fun t ↦ p₁ t.1 (Finset.mem_range.1 t.2)
    have himg_sub : img ⊆ S := by
      intro a ha
      simp only [img, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at ha
      obtain ⟨t, ht, rfl⟩ := ha
      have ht' := Finset.mem_range.1 ht
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨hp₁ t ht', ?_⟩
      by_cases hlt : p₁ t ht' < 2 * κ + 1
      · exact Or.inl hlt
      · exact Or.inr (hall t ht' (by omega))
    have himg_card : img.card = K := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have ha' := Finset.mem_range.1 ha
        have hb' := Finset.mem_range.1 hb
        rcases lt_trichotomy a b with h | h | h
        · exact absurd hab (Nat.ne_of_lt (hp₁_mono a b ha' hb' h))
        · exact Subtype.ext h
        · exact absurd hab.symm (Nat.ne_of_lt (hp₁_mono b a hb' ha' h))
    have := Finset.card_le_card himg_sub
    omega
  obtain ⟨r, hr, hr_lo, hr_hi⟩ := hex_r
  -- Helper: `p₁ t` in the `Φ` window iff `p₂ t` in the `Φ` window
  have hphi_win1 : ∀ t (ht : t < K),
      (2 * κ + 1 ≤ p₁ t ht ∧ p₁ t ht < 2 * κ + 1 + K) ↔
        (2 * κ + 1 ≤ p₂ t ht ∧ p₂ t ht < 2 * κ + 1 + K) := by
    intro t ht
    have hmem1 : ∀ j (hj : j < blks1.length),
        (2 * κ + 1 ≤ j ∧ j < 2 * κ + 1 + K) ↔ blks1[j] ∈ phiBlocks7 κ pLen := by
      intro j hj
      have hG_len : (gammaBlocks7 (idG7 κ pLen) κ).length = 2 * κ + 1 := by simp [gammaBlocks7_eq]
      have hP_len : (phiBlocks7 κ pLen).length = K := by simp [phiBlocks7_eq, K]
      constructor
      · rintro ⟨h1, h2⟩
        have hget : blks1[j] = (phiBlocks7 κ pLen)[j - (2 * κ + 1)]'(by omega) := by
          have hpref : blks1 = (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen) ++
              ([idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
                [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) := by
            simp [blks1, List.append_assoc]
          have := congrArg (fun l ↦ l[j]?) hpref
          have hlt' : j < (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen).length := by
            simp [hG_len, hP_len]; omega
          rw [List.getElem?_eq_getElem hj, List.getElem?_append_left hlt',
            List.getElem?_append_right (by simp [hG_len]; omega), hG_len,
            List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
          exact this
        rw [hget]; exact List.getElem_mem _
      · intro hm
        obtain ⟨q, hq, hget⟩ := List.getElem_of_mem hm
        have hq_lt : 2 * κ + 1 + q < blks1.length := by
          simp only [blks1, List.length_append, hG_len, hP_len] at hj ⊢; omega
        have hget2 : blks1[2 * κ + 1 + q]'hq_lt = blks1[j] := by
          have hpref : blks1 = (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen) ++
              ([idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
                [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) := by
            simp [blks1, List.append_assoc]
          have := congrArg (fun l ↦ l[2 * κ + 1 + q]?) hpref
          rw [List.getElem?_eq_getElem hq_lt,
            List.getElem?_append_left (by simp [hG_len, hP_len] at hq ⊢; omega),
            List.getElem?_append_right (by simp [hG_len]), hG_len,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hq, Option.some.injEq] at this
          rw [this, hget]
        have heq_j := (List.Nodup.getElem_inj_iff hnd1).1 hget2
        rw [← heq_j]; rw [hP_len] at hq; omega
    have hmem2 : ∀ j (hj : j < blks2.length),
        (2 * κ + 1 ≤ j ∧ j < 2 * κ + 1 + K) ↔ blks2[j] ∈ phiBlocks7Rev κ pLen := by
      intro j hj
      have hG_len : (gammaBlocks7 (idG7' κ pLen) κ).length = 2 * κ + 1 := by simp [gammaBlocks7_eq]
      have hP_len : (phiBlocks7Rev κ pLen).length = K := by simp [phiBlocks7Rev_eq, K]
      constructor
      · rintro ⟨h1, h2⟩
        have hget : blks2[j] = (phiBlocks7Rev κ pLen)[j - (2 * κ + 1)]'(by omega) := by
          have hpref : blks2 = (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen) ++
              ([idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
                [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) := by
            simp [blks2, List.append_assoc]
          have := congrArg (fun l ↦ l[j]?) hpref
          have hlt' : j < (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen).length := by
            simp [hG_len, hP_len]; omega
          rw [List.getElem?_eq_getElem hj, List.getElem?_append_left hlt',
            List.getElem?_append_right (by simp [hG_len]; omega), hG_len,
            List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
          exact this
        rw [hget]; exact List.getElem_mem _
      · intro hm
        obtain ⟨q, hq, hget⟩ := List.getElem_of_mem hm
        have hq_lt : 2 * κ + 1 + q < blks2.length := by
          simp only [blks2, List.length_append, hG_len, hP_len] at hj ⊢; omega
        have hget2 : blks2[2 * κ + 1 + q]'hq_lt = blks2[j] := by
          have hpref : blks2 = (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen) ++
              ([idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
                [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) := by
            simp [blks2, List.append_assoc]
          have := congrArg (fun l ↦ l[2 * κ + 1 + q]?) hpref
          rw [List.getElem?_eq_getElem hq_lt,
            List.getElem?_append_left (by simp [hG_len, hP_len] at hq ⊢; omega),
            List.getElem?_append_right (by simp [hG_len]), hG_len,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hq, Option.some.injEq] at this
          rw [this, hget]
        have heq_j := (List.Nodup.getElem_inj_iff hnd2).1 hget2
        rw [← heq_j]; rw [hP_len] at hq; omega
    have hphi_iff : ∀ a, a ∈ phiBlocks7 κ pLen ↔ a ∈ phiBlocks7Rev κ pLen := by
      intro a
      simp only [phiBlocks7_eq, phiBlocks7Rev_eq, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨K - 1 - q, by omega, by congr 1; omega⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨K - 1 - q, by omega, rfl⟩
    rw [hmem1 _ (hp₁ t ht), hmem2 _ (hp₂ t ht), hsame_blk t ht, hphi_iff]
  -- Prove EVERY `t < K` lies in the `Φ` window!
  have hall_in_phi : ∀ t (ht : t < K), 2 * κ + 1 ≤ p₁ t ht ∧ p₁ t ht < 2 * κ + 1 + K := by
    intro t ht
    rcases lt_trichotomy t r with hlt | rfl | hgt
    · have hp_lt : p₁ t ht < 2 * κ + 1 + K := (hp₁_mono t r ht hr hlt).trans hr_hi
      refine ⟨?_, hp_lt⟩
      by_contra hltG; push Not at hltG
      -- `p₁ t < 2κ + 1`, so `blks1[p₁ t] = idG7 κ pLen (p₁ t)`!
      set s := p₁ t ht
      have hG_len : (gammaBlocks7 (idG7 κ pLen) κ).length = 2 * κ + 1 := by
        simp [gammaBlocks7_eq]
      have hblk_G : blks1[s]'(hp₁ t ht) = idG7 κ pLen s := by
        have hpref : blks1 = gammaBlocks7 (idG7 κ pLen) κ ++
            (phiBlocks7 κ pLen ++ [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
              [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) := by simp [blks1, List.append_assoc]
        have := congrArg (fun l ↦ l[s]?) hpref
        rw [List.getElem?_eq_getElem (hp₁ t ht), List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
        simpa [gammaBlocks7_eq] using this
      -- `blks1.take s = (List.range s).map (idG7 κ pLen)`
      have htake_G : blks1.take s = (List.range s).map (idG7 κ pLen) := by
        have hs_lt := hp₁ t ht
        refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
        simp only [List.length_take] at hj
        have hj_lt : j < 2 * κ + 1 := by omega
        have hpref : blks1 = gammaBlocks7 (idG7 κ pLen) κ ++
            (phiBlocks7 κ pLen ++ [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
              [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) := by simp [blks1, List.append_assoc]
        have := congrArg (fun l ↦ l[j]?) hpref
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
        simpa [gammaBlocks7_eq] using this
      -- In `blks2`, `p₂ r < p₂ t`, and ALL of `idG7 0 .. idG7 (s-1)` lie strictly between
      -- `p₂ r` and `p₂ t`!
      have hmid_eq : v₂ r hr ++
          evalBlocks σ ((blks2.drop (p₂ r hr + 1)).take (p₂ t ht - (p₂ r hr + 1))) ++
            u₂ t ht =
          (List.range (r - t - 1)).map fun q ↦ phiBase + (r - 1 - q) := by
        have htgt2_mid : tgt2 =
            (List.replicate (2 * κ + 1) γ ++
              (List.range (K - 1 - r)).map (fun q ↦ phiBase + (K - 1 - q))) ++
            (phiBase + r) ::
              (((List.range (r - t - 1)).map fun q ↦ phiBase + (r - 1 - q)) ++
                (phiBase + t) ::
                  ((List.range t).map (fun q ↦ phiBase + (t - 1 - q)) ++ tail)) := by
          rw [htgt2_split r hr]
          congr 1; congr 1
          have hsplit : (List.range r).map (fun q ↦ phiBase + (r - 1 - q)) =
              (List.range (r - t - 1)).map (fun q ↦ phiBase + (r - 1 - q)) ++
                (phiBase + t) :: (List.range t).map (fun q ↦ phiBase + (t - 1 - q)) := by
            refine List.ext_getElem (by simp; omega) fun idx h1 _ ↦ ?_
            simp only [List.length_map, List.length_range] at h1
            by_cases hlt1 : idx < r - t - 1
            · rw [List.getElem_append_left (by simp [hlt1])]; simp
            · by_cases heq1 : idx = r - t - 1
              · subst heq1; rw [List.getElem_append_right (by simp)]; simp; omega
              · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show r - t - 1 < idx by omega)
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_range,
                  show r - t - 1 + d + 1 - (r - t - 1) = d + 1 by omega,
                  List.getElem_cons_succ, List.getElem_map, List.getElem_range]
                omega
          rw [hsplit, List.append_assoc, List.cons_append]
        refine evalBlocks_between_eq (hp₂_anti t r ht hr hlt) (hp₂ t ht) ?_ ?_ (by omega) ?_
          ?_ ?_ ?_ (hsat2.trans htgt2_mid) (hσ₂ r hr) (hσ₂ t ht)
        · simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
          rintro (⟨_, h⟩ | ⟨q, hq, h⟩) <;> omega
        · simp only [List.mem_map, List.mem_range]; rintro ⟨q, hq, h⟩; omega
        · simp only [List.mem_append, List.mem_map, List.mem_range]
          rintro (⟨q, hq, h⟩ | hm); · omega
          · have := htail_lt _ hm; omega
        · simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
          rintro (⟨_, h⟩ | ⟨q, hq, h⟩) <;> omega
        · simp only [List.mem_map, List.mem_range]; rintro ⟨q, hq, h⟩; omega
        · simp only [List.mem_append, List.mem_map, List.mem_range]
          rintro (⟨q, hq, h⟩ | hm); · omega
          · have := htail_lt _ hm; omega
      -- Now `γ ∈ evalBlocks σ (blks1.take s) ++ u₁ t ht` (from `hpre₁ t ht`),
      -- yet `u₁ t ht = u₂ t ht` (unique `phiBase + t` in `σ (idG7 s)`!) and every
      -- `idG7 s'` (`s' < s`) occurs in `(blks2.drop (p₂ r + 1)).take (p₂ t - (p₂ r + 1))`!
      have hu_eq : u₁ t ht = u₂ t ht := by
        have hσeq : u₁ t ht ++ (phiBase + t) :: v₁ t ht =
            u₂ t ht ++ (phiBase + t) :: v₂ t ht := by
          rw [← hσ₁ t ht, ← hσ₂ t ht, hsame_blk t ht]
        have hna1 : phiBase + t ∉ u₁ t ht := by
          intro hm
          have h := hpre₁ t ht
          have hm' : phiBase + t ∈ List.replicate (2 * κ + 1) γ ++
              (List.range t).map (fun q ↦ phiBase + q) :=
            h ▸ List.mem_append_right _ hm
          simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range] at hm'
          rcases hm' with ⟨_, h'⟩ | ⟨q, hq, h'⟩ <;> omega
        have hna2 : phiBase + t ∉ u₂ t ht := by
          intro hm
          have h := hpre₂ t ht
          have hm' : phiBase + t ∈ List.replicate (2 * κ + 1) γ ++
              (List.range (K - 1 - t)).map (fun q ↦ phiBase + (K - 1 - q)) :=
            h ▸ List.mem_append_right _ hm
          simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range] at hm'
          rcases hm' with ⟨_, h'⟩ | ⟨q, hq, h'⟩ <;> omega
        exact (list_split_unique_char hna1 hna2 hσeq).1
      have hγ_in_lhs : γ ∈ evalBlocks σ (blks1.take s) ++ u₁ t ht := by
        rw [hpre₁ t ht]; exact List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩)
      -- Show `γ ∈ v₂ r ++ evalBlocks σ mid ++ u₂ t`, contradicting `hmid_eq`!
      have hγ_in_mid : γ ∈ v₂ r hr ++
          evalBlocks σ ((blks2.drop (p₂ r hr + 1)).take (p₂ t ht - (p₂ r hr + 1))) ++
            u₂ t ht := by
        rcases List.mem_append.1 hγ_in_lhs with hpre_γ | hu_γ
        · rw [htake_G] at hpre_γ
          obtain ⟨b, hb, hγb⟩ := List.mem_flatMap.1 hpre_γ
          obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hb
          rw [List.mem_range] at hs'
          -- Show `idG7 κ pLen s'` lies in `(blks2.drop (p₂ r + 1)).take (p₂ t - (p₂ r + 1))`
          obtain ⟨preV, sufV, hVeq, hVpre⟩ :=
            vertBlocks7_gamma_order κ (idG7 κ pLen) (idX7' κ pLen) s hltG
          have hpref0_len : (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
              [idZ7']).length = 2 * κ + 1 + K + 1 := by
            simp [gammaBlocks7_eq, phiBlocks7Rev_eq, K]; omega
          have hpref_len : (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
              [idZ7'] ++ preV).length = 2 * κ + 1 + K + 1 + preV.length := by
            rw [List.length_append, hpref0_len]
          have hblks2_eq : blks2 = (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
              [idZ7'] ++ preV) ++ idG7 κ pLen s ::
                (sufV ++ [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) := by
            simp only [blks2, hVeq, List.append_assoc, List.cons_append]
          have hp2_t_eq : p₂ t ht = 2 * κ + 1 + K + 1 + preV.length := by
            have hlt_idx : 2 * κ + 1 + K + 1 + preV.length < blks2.length := by
              rw [hblks2_eq, List.length_append, hpref_len, List.length_cons]; omega
            have hget : blks2[2 * κ + 1 + K + 1 + preV.length]'hlt_idx =
                blks2[p₂ t ht]'(hp₂ t ht) := by
              rw [← hsame_blk t ht, hblk_G]
              have := congrArg (fun l ↦ l[2 * κ + 1 + K + 1 + preV.length]?) hblks2_eq
              rw [List.getElem?_eq_getElem hlt_idx,
                List.getElem?_append_right (by omega), hpref_len, Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq] at this
              exact this
            exact ((List.Nodup.getElem_inj_iff hnd2).1 hget).symm
          have hs'_in_preV : idG7 κ pLen s' ∈ preV := hVpre s' hs'
          obtain ⟨q, hq, hqget⟩ := List.getElem_of_mem hs'_in_preV
          have hr2_lt : p₂ r hr < 2 * κ + 1 + K := ((hphi_win1 r hr).1 ⟨hr_lo, hr_hi⟩).2
          have hp2_t_lt := hp₂ t ht
          have hidx_mid : 2 * κ + 1 + K + 1 + q - (p₂ r hr + 1) <
              ((blks2.drop (p₂ r hr + 1)).take (p₂ t ht - (p₂ r hr + 1))).length := by
            simp only [List.length_take, List.length_drop]; omega
          have hmem_mid : idG7 κ pLen s' ∈
              (blks2.drop (p₂ r hr + 1)).take (p₂ t ht - (p₂ r hr + 1)) := by
            have hgm := List.getElem_mem hidx_mid
            have hge_eq : ((blks2.drop (p₂ r hr + 1)).take (p₂ t ht - (p₂ r hr + 1)))[
                2 * κ + 1 + K + 1 + q - (p₂ r hr + 1)]'hidx_mid = idG7 κ pLen s' := by
              have hidx_eq : p₂ r hr + 1 + (2 * κ + 1 + K + 1 + q - (p₂ r hr + 1)) =
                  2 * κ + 1 + K + 1 + q := by omega
              rw [List.getElem_take, List.getElem_drop]
              have := congrArg (fun l ↦ l[2 * κ + 1 + K + 1 + q]?) hblks2_eq
              rw [← hidx_eq, List.getElem?_eq_getElem (by omega)] at this
              conv_rhs at this => rw [hidx_eq]
              rw [List.getElem?_append_left (by omega),
                List.getElem?_append_right (by omega),
                hpref0_len, Nat.add_sub_cancel_left,
                List.getElem?_eq_getElem hq, Option.some.injEq] at this
              exact this.trans hqget
            exact hge_eq ▸ hgm
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨idG7 κ pLen s', hmem_mid, hγb⟩))
        · rw [hu_eq] at hu_γ
          exact List.mem_append_right _ hu_γ
      rw [hmid_eq] at hγ_in_mid
      simp only [List.mem_map, List.mem_range] at hγ_in_mid
      obtain ⟨q, _, hq⟩ := hγ_in_mid; omega
    · exact ⟨hr_lo, hr_hi⟩
    · -- Symmetric case `r < t`: use `p₂ t < p₂ r < 2κ + 1 + K` and `idG7'`!
      rw [hphi_win1 t ht]
      have hp2_lt : p₂ t ht < 2 * κ + 1 + K :=
        (hp₂_anti r t hr ht hgt).trans ((hphi_win1 r hr).1 ⟨hr_lo, hr_hi⟩).2
      refine ⟨?_, hp2_lt⟩
      by_contra hltG; push Not at hltG
      set s := p₂ t ht
      have hG_len : (gammaBlocks7 (idG7' κ pLen) κ).length = 2 * κ + 1 := by
        simp [gammaBlocks7_eq]
      have hblk_G : blks2[s]'(hp₂ t ht) = idG7' κ pLen s := by
        have hpref : blks2 = gammaBlocks7 (idG7' κ pLen) κ ++
            (phiBlocks7Rev κ pLen ++ [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
              [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) := by simp [blks2, List.append_assoc]
        have := congrArg (fun l ↦ l[s]?) hpref
        rw [List.getElem?_eq_getElem (hp₂ t ht), List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
        simpa [gammaBlocks7_eq] using this
      have htake_G : blks2.take s = (List.range s).map (idG7' κ pLen) := by
        have hs_lt := hp₂ t ht
        refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
        simp only [List.length_take] at hj
        have hpref : blks2 = gammaBlocks7 (idG7' κ pLen) κ ++
            (phiBlocks7Rev κ pLen ++ [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
              [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) := by simp [blks2, List.append_assoc]
        have := congrArg (fun l ↦ l[j]?) hpref
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
        simpa [gammaBlocks7_eq] using this
      have hmid_eq : v₁ r hr ++
          evalBlocks σ ((blks1.drop (p₁ r hr + 1)).take (p₁ t ht - (p₁ r hr + 1))) ++
            u₁ t ht =
          (List.range (t - r - 1)).map fun q ↦ phiBase + (r + 1 + q) := by
        have htgt1_mid : tgt1 =
            (List.replicate (2 * κ + 1) γ ++
              (List.range r).map (fun q ↦ phiBase + q)) ++
            (phiBase + r) ::
              (((List.range (t - r - 1)).map fun q ↦ phiBase + (r + 1 + q)) ++
                (phiBase + t) ::
                  ((List.range (K - (t + 1))).map (fun q ↦ phiBase + (t + 1 + q)) ++ tail)) := by
          rw [htgt1_split r hr]
          congr 1; congr 1
          have hsplit : (List.range (K - (r + 1))).map (fun q ↦ phiBase + (r + 1 + q)) =
              (List.range (t - r - 1)).map (fun q ↦ phiBase + (r + 1 + q)) ++
                (phiBase + t) :: (List.range (K - (t + 1))).map (fun q ↦ phiBase + (t + 1 +
                  q)) := by
            refine List.ext_getElem (by simp; omega) fun idx h1 _ ↦ ?_
            simp only [List.length_map, List.length_range] at h1
            by_cases hlt1 : idx < t - r - 1
            · rw [List.getElem_append_left (by simp [hlt1])]; simp
            · by_cases heq1 : idx = t - r - 1
              · subst heq1; rw [List.getElem_append_right (by simp)]; simp; omega
              · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show t - r - 1 < idx by omega)
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_range,
                  show t - r - 1 + d + 1 - (t - r - 1) = d + 1 by omega,
                  List.getElem_cons_succ, List.getElem_map, List.getElem_range]
                omega
          rw [hsplit, List.append_assoc, List.cons_append]
        refine evalBlocks_between_eq (hp₁_mono r t hr ht hgt) (hp₁ t ht) ?_ ?_ (by omega) ?_
          ?_ ?_ ?_ (hsat1.trans htgt1_mid) (hσ₁ r hr) (hσ₁ t ht)
        · simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
          rintro (⟨_, h⟩ | ⟨q, hq, h⟩) <;> omega
        · simp only [List.mem_map, List.mem_range]; rintro ⟨q, hq, h⟩; omega
        · simp only [List.mem_append, List.mem_map, List.mem_range]
          rintro (⟨q, hq, h⟩ | hm); · omega
          · have := htail_lt _ hm; omega
        · simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
          rintro (⟨_, h⟩ | ⟨q, hq, h⟩) <;> omega
        · simp only [List.mem_map, List.mem_range]; rintro ⟨q, hq, h⟩; omega
        · simp only [List.mem_append, List.mem_map, List.mem_range]
          rintro (⟨q, hq, h⟩ | hm); · omega
          · have := htail_lt _ hm; omega
      have hu_eq : u₂ t ht = u₁ t ht := by
        have hσeq : u₂ t ht ++ (phiBase + t) :: v₂ t ht =
            u₁ t ht ++ (phiBase + t) :: v₁ t ht := by
          rw [← hσ₂ t ht, ← hσ₁ t ht, hsame_blk t ht]
        have hna2 : phiBase + t ∉ u₂ t ht := by
          intro hm
          have hm' : phiBase + t ∈ List.replicate (2 * κ + 1) γ ++
              (List.range (K - 1 - t)).map (fun q ↦ phiBase + (K - 1 - q)) :=
            (hpre₂ t ht) ▸ List.mem_append_right _ hm
          simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range] at hm'
          rcases hm' with ⟨_, h'⟩ | ⟨q, hq, h'⟩ <;> omega
        have hna1 : phiBase + t ∉ u₁ t ht := by
          intro hm
          have hm' : phiBase + t ∈ List.replicate (2 * κ + 1) γ ++
              (List.range t).map (fun q ↦ phiBase + q) :=
            (hpre₁ t ht) ▸ List.mem_append_right _ hm
          simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range] at hm'
          rcases hm' with ⟨_, h'⟩ | ⟨q, hq, h'⟩ <;> omega
        exact (list_split_unique_char hna2 hna1 hσeq).1
      have hγ_in_lhs : γ ∈ evalBlocks σ (blks2.take s) ++ u₂ t ht := by
        rw [hpre₂ t ht]; exact List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩)
      have hγ_in_mid : γ ∈ v₁ r hr ++
          evalBlocks σ ((blks1.drop (p₁ r hr + 1)).take (p₁ t ht - (p₁ r hr + 1))) ++
            u₁ t ht := by
        rcases List.mem_append.1 hγ_in_lhs with hpre_γ | hu_γ
        · rw [htake_G] at hpre_γ
          obtain ⟨b, hb, hγb⟩ := List.mem_flatMap.1 hpre_γ
          obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hb
          rw [List.mem_range] at hs'
          obtain ⟨preV, sufV, hVeq, hVpre⟩ :=
            vertBlocks7_gamma_order κ (idG7' κ pLen) (idX7 κ pLen) s hltG
          have hpref0_len : (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
              [idZ7]).length = 2 * κ + 1 + K + 1 := by
            simp [gammaBlocks7_eq, phiBlocks7_eq, K]; omega
          have hpref_len : (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
              [idZ7] ++ preV).length = 2 * κ + 1 + K + 1 + preV.length := by
            rw [List.length_append, hpref0_len]
          have hblks1_eq : blks1 = (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
              [idZ7] ++ preV) ++ idG7' κ pLen s ::
                (sufV ++ [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) := by
            simp only [blks1, hVeq, List.append_assoc, List.cons_append]
          have hp1_t_eq : p₁ t ht = 2 * κ + 1 + K + 1 + preV.length := by
            have hlt_idx : 2 * κ + 1 + K + 1 + preV.length < blks1.length := by
              rw [hblks1_eq, List.length_append, hpref_len, List.length_cons]; omega
            have hget : blks1[2 * κ + 1 + K + 1 + preV.length]'hlt_idx =
                blks1[p₁ t ht]'(hp₁ t ht) := by
              rw [hsame_blk t ht, hblk_G]
              have := congrArg (fun l ↦ l[2 * κ + 1 + K + 1 + preV.length]?) hblks1_eq
              rw [List.getElem?_eq_getElem hlt_idx,
                List.getElem?_append_right (by omega), hpref_len, Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq] at this
              exact this
            exact ((List.Nodup.getElem_inj_iff hnd1).1 hget).symm
          have hs'_in_preV : idG7' κ pLen s' ∈ preV := hVpre s' hs'
          obtain ⟨q, hq, hqget⟩ := List.getElem_of_mem hs'_in_preV
          have hp1_t_lt := hp₁ t ht
          have hidx_mid : 2 * κ + 1 + K + 1 + q - (p₁ r hr + 1) <
              ((blks1.drop (p₁ r hr + 1)).take (p₁ t ht - (p₁ r hr + 1))).length := by
            simp only [List.length_take, List.length_drop]; omega
          have hmem_mid : idG7' κ pLen s' ∈
              (blks1.drop (p₁ r hr + 1)).take (p₁ t ht - (p₁ r hr + 1)) := by
            have hgm := List.getElem_mem hidx_mid
            have hge_eq : ((blks1.drop (p₁ r hr + 1)).take (p₁ t ht - (p₁ r hr + 1)))[
                2 * κ + 1 + K + 1 + q - (p₁ r hr + 1)]'hidx_mid = idG7' κ pLen s' := by
              have hidx_eq : p₁ r hr + 1 + (2 * κ + 1 + K + 1 + q - (p₁ r hr + 1)) =
                  2 * κ + 1 + K + 1 + q := by omega
              rw [List.getElem_take, List.getElem_drop]
              have := congrArg (fun l ↦ l[2 * κ + 1 + K + 1 + q]?) hblks1_eq
              rw [← hidx_eq, List.getElem?_eq_getElem (by omega)] at this
              conv_rhs at this => rw [hidx_eq]
              rw [List.getElem?_append_left (by omega),
                List.getElem?_append_right (by omega),
                hpref0_len, Nat.add_sub_cancel_left,
                List.getElem?_eq_getElem hq, Option.some.injEq] at this
              exact this.trans hqget
            exact hge_eq ▸ hgm
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨idG7' κ pLen s', hmem_mid, hγb⟩))
        · rw [hu_eq] at hu_γ
          exact List.mem_append_right _ hu_γ
      rw [hmid_eq] at hγ_in_mid
      simp only [List.mem_map, List.mem_range] at hγ_in_mid
      obtain ⟨q, _, hq⟩ := hγ_in_mid; omega
  -- Strictly increasing `p₁` inside `[2κ+1, 2κ+1+K)` forces `p₁ t = 2κ + 1 + t` and
  -- `p₂ t = 2κ + 1 + (K - 1 - t)`!
  have hp₁_exact : ∀ t (ht : t < K), p₁ t ht = 2 * κ + 1 + t := by
    have hlo : ∀ t (ht : t < K), 2 * κ + 1 + t ≤ p₁ t ht := by
      intro t
      induction t with
      | zero => intro ht; exact (hall_in_phi 0 ht).1
      | succ t' ih =>
        intro ht
        have := ih (by omega)
        have := hp₁_mono t' (t' + 1) (by omega) ht (by omega)
        omega
    have hhi : ∀ d (hd : d < K), p₁ (K - 1 - d) (by omega) ≤ 2 * κ + 1 + (K - 1 - d) := by
      intro d
      induction d with
      | zero =>
        intro hd
        simp only [Nat.sub_zero]
        have := (hall_in_phi (K - 1) (by omega)).2
        omega
      | succ d' ih =>
        intro hd
        have := ih (by omega)
        have := hp₁_mono (K - 1 - (d' + 1)) (K - 1 - d') (by omega) (by omega) (by omega)
        omega
    intro t ht
    have h1 := hlo t ht
    have h2 := hhi (K - 1 - t) (by omega)
    have hsub : K - 1 - (K - 1 - t) = t := by omega
    simp only [hsub] at h2
    omega
  have hp₂_exact : ∀ t (ht : t < K), p₂ t ht = 2 * κ + 1 + (K - 1 - t) := by
    intro t ht
    have hG_len : (gammaBlocks7 (idG7' κ pLen) κ).length = 2 * κ + 1 := by simp [gammaBlocks7_eq]
    have hG1_len : (gammaBlocks7 (idG7 κ pLen) κ).length = 2 * κ + 1 := by simp [gammaBlocks7_eq]
    have hP_len : (phiBlocks7 κ pLen).length = K := by simp [phiBlocks7_eq, K]
    have hP2_len : (phiBlocks7Rev κ pLen).length = K := by simp [phiBlocks7Rev_eq, K]
    have hblk1 : blks1[p₁ t ht]'(hp₁ t ht) = idPhi7 κ pLen t := by
      have hpref : blks1 = (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen) ++
          ([idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
            [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) := by simp [blks1, List.append_assoc]
      have := congrArg (fun l ↦ l[p₁ t ht]?) hpref
      have hp1_eq := hp₁_exact t ht
      rw [List.getElem?_eq_getElem (hp₁ t ht)] at this
      conv_rhs at this => rw [hp1_eq]
      rw [List.getElem?_append_left (by simp [hG1_len, hP_len]; omega),
        List.getElem?_append_right (by simp [hG1_len]), hG1_len,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
      simpa [phiBlocks7_eq] using this
    have hlt2 : 2 * κ + 1 + (K - 1 - t) < blks2.length := by
      simp only [blks2, List.length_append, hG_len, hP2_len]; omega
    have hblk2 : blks2[2 * κ + 1 + (K - 1 - t)]'hlt2 = idPhi7 κ pLen t := by
      have hpref : blks2 = (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen) ++
          ([idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
            [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) := by simp [blks2, List.append_assoc]
      have := congrArg (fun l ↦ l[2 * κ + 1 + (K - 1 - t)]?) hpref
      rw [List.getElem?_eq_getElem hlt2,
        List.getElem?_append_left (by simp [hG_len, hP2_len]; omega),
        List.getElem?_append_right (by simp [hG_len]), hG_len,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
      simpa [phiBlocks7Rev_eq, K, show K - 1 - (K - 1 - t) = t by omega] using this
    have hget_eq : blks2[p₂ t ht]'(hp₂ t ht) = blks2[2 * κ + 1 + (K - 1 - t)]'hlt2 := by
      rw [← hsame_blk t ht, hblk1, hblk2]
    exact (List.Nodup.getElem_inj_iff hnd2).1 hget_eq
  -- Adjacent `Φ` pairs kill `u₁ 0`, `v₁ (K-1)`, `u₂ (K-1)`, `v₂ 0` in 4 lines!
  have hu_zero : u₁ 0 (by omega) = [] ∧ v₂ 0 (by omega) = [] := by
    have hmid := evalBlocks_between_eq (a := phiBase + 1) (b := phiBase + 0)
      (Tpre := List.replicate (2 * κ + 1) γ ++
        (List.range (K - 1 - 1)).map (fun q ↦ phiBase + (K - 1 - q)))
      (Tmid := []) (Tsuf := tail)
      (hp₂_anti 0 1 (by omega) (by omega) (by omega)) (hp₂ 0 (by omega))
      (by simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
          rintro (⟨_, h⟩ | ⟨q, hq, h⟩) <;> omega)
      (by simp) (by omega) (fun hm ↦ by have := htail_lt _ hm; omega)
      (by simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
          rintro (⟨_, h⟩ | ⟨q, hq, h⟩) <;> omega)
      (by simp) (fun hm ↦ by have := htail_lt _ hm; omega)
      (by rw [hsat2, htgt2_split 1 (by omega)]; simp [List.range_one])
      (hσ₂ 1 (by omega)) (hσ₂ 0 (by omega))
    have hu2_nil : u₂ 0 (by omega) = [] := by
      simp only [List.append_eq_nil_iff] at hmid; exact hmid.2
    -- Also `u₁ 0 = u₂ 0` and `v₁ 0 = v₂ 0` because `σ (blks1[p₁ 0]) = σ (blks2[p₂ 0])`
    have hσ0 : u₁ 0 (by omega) ++ (phiBase + 0) :: v₁ 0 (by omega) =
        u₂ 0 (by omega) ++ (phiBase + 0) :: v₂ 0 (by omega) := by
      rw [← hσ₁ 0 (by omega), ← hσ₂ 0 (by omega), hsame_blk 0 (by omega)]
    have hna1 : phiBase + 0 ∉ u₁ 0 (by omega) := by
      intro hm
      have hm' : phiBase + 0 ∈ List.replicate (2 * κ + 1) γ ++
          (List.range 0).map (fun q ↦ phiBase + q) :=
        (hpre₁ 0 (by omega)) ▸ List.mem_append_right _ hm
      simp only [List.mem_append, List.mem_replicate, List.range_zero, List.map_nil,
        List.not_mem_nil, or_false] at hm'
      omega
    have hna2 : phiBase + 0 ∉ u₂ 0 (by omega) := by rw [hu2_nil]; simp
    obtain ⟨hu_eq, hv_eq⟩ := list_split_unique_char hna1 hna2 hσ0
    -- And `v₁ 0 = []` from `tgt1` between `phiBase + 0` and `phiBase + 1`!
    have hmid1 := evalBlocks_between_eq (a := phiBase + 0) (b := phiBase + 1)
      (Tpre := List.replicate (2 * κ + 1) γ) (Tmid := [])
      (Tsuf := (List.range (K - 2)).map (fun q ↦ phiBase + (2 + q)) ++ tail)
      (hp₁_mono 0 1 (by omega) (by omega) (by omega)) (hp₁ 1 (by omega))
      (by simp only [List.mem_replicate, not_and]; intro _; omega)
      (by simp) (by omega)
      (by simp only [List.mem_append, List.mem_map, List.mem_range]
          rintro (⟨q, _, h⟩ | hm); · omega
          · have := htail_lt _ hm; omega)
      (by simp only [List.mem_replicate, not_and]; intro _; omega)
      (by simp)
      (by simp only [List.mem_append, List.mem_map, List.mem_range]
          rintro (⟨q, _, h⟩ | hm); · omega
          · have := htail_lt _ hm; omega)
      (by rw [hsat1, htgt1_split 0 (by omega)]
          simp only [List.range_zero, List.map_nil, List.append_nil, List.nil_append]
          congr 1; congr 1
          have hr : List.range (K - 1) = 0 :: (List.range (K - 2)).map (· + 1) := by
            refine List.ext_getElem (by simp; omega) fun idx h1 _ ↦ ?_
            cases idx with
            | zero => simp
            | succ d => simp
          rw [hr]
          simp only [List.map_cons, List.map_map, List.cons_append]
          congr 1; congr 1
          refine List.map_congr_left fun q _ ↦ ?_
          dsimp only [Function.comp_def]; omega)
      (hσ₁ 0 (by omega)) (hσ₁ 1 (by omega))
    have hv1_nil : v₁ 0 (by omega) = [] := by
      simp only [List.append_eq_nil_iff] at hmid1; exact hmid1.1.1
    exact ⟨hu_eq.trans hu2_nil, hv_eq.symm.trans hv1_nil⟩
  have huv_last : u₂ (K - 1) (by omega) = [] ∧ v₁ (K - 1) (by omega) = [] := by
    have hmid1 := evalBlocks_between_eq (a := phiBase + (K - 2)) (b := phiBase + (K - 1))
      (Tpre := List.replicate (2 * κ + 1) γ ++ (List.range (K - 2)).map (fun q ↦ phiBase + q))
      (Tmid := []) (Tsuf := tail)
      (hp₁_mono (K - 2) (K - 1) (by omega) (by omega) (by omega)) (hp₁ (K - 1) (by omega))
      (by simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
          rintro (⟨_, h⟩ | ⟨q, hq, h⟩) <;> omega)
      (by simp) (by omega) (fun hm ↦ by have := htail_lt _ hm; omega)
      (by simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_range]
          rintro (⟨_, h⟩ | ⟨q, hq, h⟩) <;> omega)
      (by simp) (fun hm ↦ by have := htail_lt _ hm; omega)
      (by rw [hsat1, htgt1_split (K - 2) (by omega)]
          have h1 : K - (K - 2 + 1) = 1 := by omega
          rw [h1, List.range_one, List.map_singleton, List.singleton_append,
            show K - 2 + 1 + 0 = K - 1 by omega, List.nil_append])
      (hσ₁ (K - 2) (by omega)) (hσ₁ (K - 1) (by omega))
    have hu1_nil : u₁ (K - 1) (by omega) = [] := by
      simp only [List.append_eq_nil_iff] at hmid1; exact hmid1.2
    have hmid2 := evalBlocks_between_eq (a := phiBase + (K - 1)) (b := phiBase + (K - 2))
      (Tpre := List.replicate (2 * κ + 1) γ) (Tmid := [])
      (Tsuf := (List.range (K - 2)).map (fun q ↦ phiBase + (K - 2 - 1 - q)) ++ tail)
      (hp₂_anti (K - 2) (K - 1) (by omega) (by omega) (by omega)) (hp₂ (K - 2) (by omega))
      (by simp only [List.mem_replicate, not_and]; intro _; omega)
      (by simp) (by omega)
      (by simp only [List.mem_append, List.mem_map, List.mem_range]
          rintro (⟨q, hq, h⟩ | hm); · omega
          · have := htail_lt _ hm; omega)
      (by simp only [List.mem_replicate, not_and]; intro _; omega)
      (by simp)
      (by simp only [List.mem_append, List.mem_map, List.mem_range]
          rintro (⟨q, hq, h⟩ | hm); · omega
          · have := htail_lt _ hm; omega)
      (by rw [hsat2, htgt2_split (K - 1) (by omega)]
          simp only [Nat.sub_self, List.range_zero, List.map_nil, List.append_nil,
            List.nil_append]
          congr 1; congr 1
          have hr : List.range (K - 1) = 0 :: (List.range (K - 2)).map (· + 1) := by
            refine List.ext_getElem (by simp; omega) fun idx h1 _ ↦ ?_
            cases idx with
            | zero => simp
            | succ d => simp
          rw [hr]
          simp only [List.map_cons, List.map_map, List.cons_append]
          refine congrArg₂ List.cons (by omega) (congrArg (· ++ tail) ?_)
          refine List.map_congr_left fun q _ ↦ ?_
          dsimp only [Function.comp_def]; omega)
      (hσ₂ (K - 1) (by omega)) (hσ₂ (K - 2) (by omega))
    have hv2_nil : v₂ (K - 1) (by omega) = [] := by
      simp only [List.append_eq_nil_iff] at hmid2; exact hmid2.1.1
    have hσK : u₁ (K - 1) (by omega) ++ (phiBase + (K - 1)) :: v₁ (K - 1) (by omega) =
        u₂ (K - 1) (by omega) ++ (phiBase + (K - 1)) :: v₂ (K - 1) (by omega) := by
      rw [← hσ₁ (K - 1) (by omega), ← hσ₂ (K - 1) (by omega), hsame_blk (K - 1) (by omega)]
    have hna2 : phiBase + (K - 1) ∉ u₂ (K - 1) (by omega) := by
      intro hm
      have hm' : phiBase + (K - 1) ∈ List.replicate (2 * κ + 1) γ ++
          (List.range (K - 1 - (K - 1))).map (fun q ↦ phiBase + (K - 1 - q)) :=
        (hpre₂ (K - 1) (by omega)) ▸ List.mem_append_right _ hm
      simp only [Nat.sub_self, List.range_zero, List.map_nil, List.append_nil,
        List.mem_replicate] at hm'
      omega
    obtain ⟨hu_eq, hv_eq⟩ := list_split_unique_char (by rw [hu1_nil]; simp) hna2 hσK
    exact ⟨hu_eq.symm.trans hu1_nil, hv_eq.trans hv2_nil⟩
  -- Extract the 4 clean split identities from `hpre₁ 0`, `hpre₂ (K-1)`, `hsuf₁ (K-1)`, `hsuf₂ 0`!
  have heval_G1 : evalBlocks σ (gammaBlocks7 (idG7 κ pLen) κ) = List.replicate (2 * κ + 1) γ := by
    have h := hpre₁ 0 (by omega)
    rw [hp₁_exact 0 (by omega), hu_zero.1, List.append_nil, Nat.add_zero] at h
    have htake : blks1.take (2 * κ + 1) = gammaBlocks7 (idG7 κ pLen) κ := by
      have hpref : blks1 = gammaBlocks7 (idG7 κ pLen) κ ++
          (phiBlocks7 κ pLen ++ [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
            [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) := by simp [blks1, List.append_assoc]
      rw [hpref, List.take_append_of_le_length (by simp [gammaBlocks7_eq]),
        List.take_of_length_le (by simp [gammaBlocks7_eq])]
    simpa [htake] using h
  have heval_G2 : evalBlocks σ (gammaBlocks7 (idG7' κ pLen) κ) = List.replicate (2 * κ + 1) γ := by
    have h := hpre₂ (K - 1) (by omega)
    rw [hp₂_exact (K - 1) (by omega), Nat.sub_self, Nat.add_zero, huv_last.1,
      List.append_nil] at h
    have htake : blks2.take (2 * κ + 1) = gammaBlocks7 (idG7' κ pLen) κ := by
      have hpref : blks2 = gammaBlocks7 (idG7' κ pLen) κ ++
          (phiBlocks7Rev κ pLen ++ [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
            [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) := by simp [blks2, List.append_assoc]
      rw [hpref, List.take_append_of_le_length (by simp [gammaBlocks7_eq]),
        List.take_of_length_le (by simp [gammaBlocks7_eq])]
    simpa [htake] using h
  have heval_tail1 : evalBlocks σ ([idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
      [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) = tail := by
    have h := hsuf₁ (K - 1) (by omega)
    rw [hp₁_exact (K - 1) (by omega), huv_last.2, List.nil_append] at h
    have hdrop : blks1.drop (2 * κ + 1 + (K - 1) + 1) =
        [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
          [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen) := by
      have hpref : blks1 = (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen) ++
          ([idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
            [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) := by simp [blks1, List.append_assoc]
      rw [hpref, show 2 * κ + 1 + (K - 1) + 1 =
        (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen).length by
          simp [gammaBlocks7_eq, phiBlocks7_eq, K]; omega, List.drop_left]
    rw [hdrop, show K - (K - 1 + 1) = 0 by omega, List.range_zero, List.map_nil,
      List.nil_append] at h
    exact h
  have heval_tail2 : evalBlocks σ ([idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
      [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) = tail := by
    have h := hsuf₂ 0 (by omega)
    rw [hp₂_exact 0 (by omega), Nat.sub_zero, hu_zero.2, List.nil_append] at h
    have hdrop : blks2.drop (2 * κ + 1 + (K - 1) + 1) =
        [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
          [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen) := by
      have hpref : blks2 = (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen) ++
          ([idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
            [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) := by simp [blks2, List.append_assoc]
      rw [hpref, show 2 * κ + 1 + (K - 1) + 1 =
        (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen).length by
          simp [gammaBlocks7_eq, phiBlocks7Rev_eq, K]; omega, List.drop_left]
    rw [hdrop, List.range_zero, List.map_nil, List.nil_append] at h
    exact h
  exact ⟨heval_G1, heval_G2, heval_tail1, heval_tail2⟩

end Papers.arxiv_2104_14171
