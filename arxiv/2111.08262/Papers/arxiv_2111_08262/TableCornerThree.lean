module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08262.TableCornerOneTwo

/-!
# Table 1, Part IIb: Corner Hypergraph Power `n = 3` (`24 < 32 \le Q_{\mathrm{IM}}`)

This module formalizes the `n = 3` row of Table 1 (`\label{tab:max_induced_matching}`, L573)
of Christandl, Fawzi, Ta, and Zuiddam (`arXiv:2111.08262v1`): exact independence number `24`,
induced matching lower bound `32 ≤ Q_{\mathrm{IM}}(H_{\cor,\mathbb{F}_2}^{\boxtimes 3})`,
and strict separation `24 < 32 ≤ Q_{\mathrm{IM}}`.

## Main declarations

* `Papers.«arxiv-2111.08262».indepNum_cornerHypergraph_ZMod2_strongPow_three`: `\alpha = 24`.
* `32 ≤ Q_{\mathrm{IM}}`:
  `thirty_two_le_inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three`
  (with helper `inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_eq`).
* `Papers.«arxiv-2111.08262».indepNum_lt_inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three`:
  strict separation `\alpha < Q_{\mathrm{IM}}`.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 1.3 Table 1
  (`\label{tab:max_induced_matching}`, L573).

-/

public section

namespace Papers.arxiv_2111_08262

private def f3EquivFin8 : (Fin 3 → ZMod 2) ≃ Fin 8 where
  toFun x := ⟨4 * (x 0).val + 2 * (x 1).val + (x 2).val, by
    have := ZMod.val_lt (x 0); have := ZMod.val_lt (x 1); have := ZMod.val_lt (x 2); omega⟩
  invFun i := ![((i.val / 4 : ℕ) : ZMod 2), ((i.val / 2 % 2 : ℕ) : ZMod 2),
    ((i.val % 2 : ℕ) : ZMod 2)]
  left_inv x := by
    have h : ∀ u : Fin 3 → ZMod 2,
        ![(((4 * (u 0).val + 2 * (u 1).val + (u 2).val) / 4 : ℕ) : ZMod 2),
          (((4 * (u 0).val + 2 * (u 1).val + (u 2).val) / 2 % 2 : ℕ) : ZMod 2),
          (((4 * (u 0).val + 2 * (u 1).val + (u 2).val) % 2 : ℕ) : ZMod 2)] = u := by decide
    exact h x
  right_inv i := by fin_cases i <;> decide

private structure Mask8 where
  (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
  deriving DecidableEq

private def Mask8.get (m : Mask8) : Fin 8 → Bool
  | 0 => m.b0 | 1 => m.b1 | 2 => m.b2 | 3 => m.b3
  | 4 => m.b4 | 5 => m.b5 | 6 => m.b6 | 7 => m.b7

private def Mask8.ofFun (f : Fin 8 → Bool) : Mask8 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

private lemma Mask8.get_ofFun (f : Fin 8 → Bool) (y : Fin 8) : (Mask8.ofFun f).get y = f y := by
  fin_cases y <;> rfl

private def Mask8.ofNat (n : ℕ) : Mask8 :=
  ⟨n % 2 == 1, n / 2 % 2 == 1, n / 4 % 2 == 1, n / 8 % 2 == 1,
   n / 16 % 2 == 1, n / 32 % 2 == 1, n / 64 % 2 == 1, n / 128 % 2 == 1⟩

private def Mask8.toNat (m : Mask8) : ℕ :=
  (if m.b0 then 1 else 0) + 2 * ((if m.b1 then 1 else 0) + 2 * ((if m.b2 then 1 else 0) +
  2 * ((if m.b3 then 1 else 0) + 2 * ((if m.b4 then 1 else 0) + 2 * ((if m.b5 then 1 else 0) +
  2 * ((if m.b6 then 1 else 0) + 2 * (if m.b7 then 1 else 0)))))))

private lemma Mask8.toNat_lt (m : Mask8) : m.toNat < 256 := by
  rcases m with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

private lemma Mask8.ofNat_toNat (m : Mask8) : Mask8.ofNat m.toNat = m := by
  rcases m with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

private def Mask8.card (m : Mask8) : ℕ :=
  (if m.b0 then 1 else 0) + (if m.b1 then 1 else 0) + (if m.b2 then 1 else 0) +
  (if m.b3 then 1 else 0) + (if m.b4 then 1 else 0) + (if m.b5 then 1 else 0) +
  (if m.b6 then 1 else 0) + (if m.b7 then 1 else 0)

private lemma Mask8.card_eq (m : Mask8) :
    m.card = (Finset.univ.filter fun y : Fin 8 ↦ m.get y = true).card := by
  rcases m with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

private lemma Mask8.ext {m₁ m₂ : Mask8} (h : ∀ y : Fin 8, m₁.get y = m₂.get y) : m₁ = m₂ := by
  cases m₁; cases m₂
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6; have := h 7; simp_all [Mask8.get]

private def xor3 (a b : ℕ) : ℕ :=
  4 * ((a / 4 + b / 4) % 2) + 2 * ((a / 2 % 2 + b / 2 % 2) % 2) + ((a % 2 + b % 2) % 2)

private def xadd (a b : Fin 8) : Fin 8 := f3EquivFin8 (f3EquivFin8.symm a + f3EquivFin8.symm b)

private lemma xor3_eq (a b : Fin 8) : xor3 a.val b.val = (xadd a b).val := by revert a b; decide

private def ok2 (a1 b1 a2 b2 : Bool) : Bool :=
  !((a1 && a2) && (b1 || b2)) && !((b1 && b2) && (a1 || a2))

private lemma ok2_iff (a1 b1 a2 b2 : Bool) :
    ok2 a1 b1 a2 b2 = true ↔
      ¬(a1 = true ∧ a2 = true ∧ (b1 = true ∨ b2 = true)) ∧
      ¬(b1 = true ∧ b2 = true ∧ (a1 = true ∨ a2 = true)) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

private def okP (m₁ m₂ : Mask8) (a b : Fin 8) : Bool :=
  ok2 (m₁.get a) (m₁.get b) (m₂.get a) (m₂.get b)

private lemma okP_iff (m₁ m₂ : Mask8) {a b d : Fin 8} (h1 : xadd a d = b) (h2 : xadd b d = a) :
    okP m₁ m₂ a b = true ↔
      ¬(m₁.get a = true ∧ m₂.get a = true ∧
        (m₁.get (xadd a d) = true ∨ m₂.get (xadd a d) = true)) ∧
      ¬(m₁.get b = true ∧ m₂.get b = true ∧
        (m₁.get (xadd b d) = true ∨ m₂.get (xadd b d) = true)) := by
  rw [h1, h2]; exact ok2_iff _ _ _ _

private def ok4 (m₁ m₂ : Mask8) (a0 b0 a1 b1 a2 b2 a3 b3 : Fin 8) : Bool :=
  okP m₁ m₂ a0 b0 && okP m₁ m₂ a1 b1 && okP m₁ m₂ a2 b2 && okP m₁ m₂ a3 b3

private def okD (d : ℕ) (m₁ m₂ : Mask8) : Bool :=
  match d with
  | 1 => ok4 m₁ m₂ 0 1 2 3 4 5 6 7 | 2 => ok4 m₁ m₂ 0 2 1 3 4 6 5 7
  | 3 => ok4 m₁ m₂ 0 3 1 2 4 7 5 6 | 4 => ok4 m₁ m₂ 0 4 1 5 2 6 3 7
  | 5 => ok4 m₁ m₂ 0 5 1 4 2 7 3 6 | 6 => ok4 m₁ m₂ 0 6 1 7 2 4 3 5
  | 7 => ok4 m₁ m₂ 0 7 1 6 2 5 3 4 | _ => true

private def okPair8 (x₁ : ℕ) (m₁ : Mask8) (x₂ : ℕ) (m₂ : Mask8) : Bool :=
  okD (xor3 x₁ x₂) m₁ m₂

private lemma ok4_iff {d a0 b0 a1 b1 a2 b2 a3 b3 : Fin 8} (m₁ m₂ : Mask8)
    (hp0 : xadd a0 d = b0 ∧ xadd b0 d = a0) (hp1 : xadd a1 d = b1 ∧ xadd b1 d = a1)
    (hp2 : xadd a2 d = b2 ∧ xadd b2 d = a2) (hp3 : xadd a3 d = b3 ∧ xadd b3 d = a3)
    (hu : ∀ y : Fin 8, y = a0 ∨ y = b0 ∨ y = a1 ∨ y = b1 ∨ y = a2 ∨ y = b2 ∨ y = a3 ∨ y = b3) :
    ok4 m₁ m₂ a0 b0 a1 b1 a2 b2 a3 b3 = true ↔
      ∀ y : Fin 8, ¬(m₁.get y = true ∧ m₂.get y = true ∧
        (m₁.get (xadd y d) = true ∨ m₂.get (xadd y d) = true)) := by
  simp only [ok4, Bool.and_eq_true, okP_iff m₁ m₂ hp0.1 hp0.2, okP_iff m₁ m₂ hp1.1 hp1.2,
    okP_iff m₁ m₂ hp2.1 hp2.2, okP_iff m₁ m₂ hp3.1 hp3.2]
  refine ⟨fun h y ↦ ?_, fun h ↦ ⟨⟨⟨⟨h a0, h b0⟩, ⟨h a1, h b1⟩⟩, ⟨h a2, h b2⟩⟩, ⟨h a3, h b3⟩⟩⟩
  rcases hu y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2.1
  · exact h.1.1.2.2
  · exact h.1.2.1
  · exact h.1.2.2
  · exact h.2.1
  · exact h.2.2

private lemma okD_iff (d : Fin 8) (hd : d ≠ 0) (m₁ m₂ : Mask8) :
    okD d.val m₁ m₂ = true ↔
      ∀ y : Fin 8, ¬(m₁.get y = true ∧ m₂.get y = true ∧
        (m₁.get (xadd y d) = true ∨ m₂.get (xadd y d) = true)) := by
  fin_cases d <;> first
    | exact absurd rfl hd
    | exact ok4_iff m₁ m₂ (by decide) (by decide) (by decide) (by decide) (by decide)

private def allMasks256 : List Mask8 := (List.range 256).map Mask8.ofNat

private lemma mem_allMasks256 (m : Mask8) : m ∈ allMasks256 :=
  List.mem_map.mpr ⟨m.toNat, List.mem_range.mpr m.toNat_lt, m.ofNat_toNat⟩

private def initDom (maxK : ℕ) (s0 : Mask8) (x : ℕ) : List (Mask8 × ℕ) :=
  ([4, 3, 2, 1, 0].filter (· ≤ maxK)).flatMap fun k ↦
    allMasks256.filterMap fun m ↦ if m.card == k && okPair8 0 s0 x m then some (m, k) else none

private def remUb : List (ℕ × List (Mask8 × ℕ)) → ℕ
  | [] => 0
  | (_, ms) :: rest => (ms.headD (Mask8.ofNat 0, 0)).2 + remUb rest

private def filterGe (d : ℕ) (m : Mask8) (minK : ℕ) : List (Mask8 × ℕ) → List (Mask8 × ℕ)
  | [] => []
  | a :: t =>
    if a.2 < minK then [] else if okD d m a.1 then a :: filterGe d m minK t else filterGe d m minK t

private def filterRest (x : ℕ) (m : Mask8) (slack : ℕ) :
    List (ℕ × List (Mask8 × ℕ)) → Option (List (ℕ × List (Mask8 × ℕ)))
  | [] => some []
  | (x₂, ms₂) :: rest =>
    let mmax := (ms₂.headD (Mask8.ofNat 0, 0)).2
    match filterGe (xor3 x x₂) m (mmax - slack) ms₂ with
    | [] => none
    | a :: t =>
      let drop := mmax - a.2
      if slack < drop then none
      else (filterRest x m (slack - drop) rest).map fun frest ↦ (x₂, a :: t) :: frest

private def searchDom : ℕ → List (ℕ × List (Mask8 × ℕ)) → ℕ → Bool
  | 0, rem, curSum => match rem with | [] => decide (25 ≤ curSum) | _ => false
  | _ + 1, [], curSum => decide (25 ≤ curSum)
  | fuel + 1, (x, ms) :: rest, curSum =>
    let rmax := remUb rest
    ms.any fun (m, mc) ↦
      if curSum + mc + rmax < 25 then false
      else match filterRest x m (curSum + mc + rmax - 25) rest with
        | none => false
        | some newRem => searchDom fuel newRem (curSum + mc)

private lemma list_pairwise_head_ge {ms : List (Mask8 × ℕ)}
    (hp : ms.Pairwise fun a b ↦ b.2 ≤ a.2) : ∀ a ∈ ms, a.2 ≤ (ms.headD (Mask8.ofNat 0, 0)).2 := by
  cases ms with
  | nil => simp
  | cons h t =>
    intro a ha; rcases List.mem_cons.mp ha with rfl | hat
    · exact le_rfl
    · exact (List.pairwise_cons.mp hp).1 a hat

private lemma sum_le_remUb {rem : List (ℕ × List (Mask8 × ℕ))} {M : ℕ → Mask8}
    (hmem : ∀ p ∈ rem, (M p.1, (M p.1).card) ∈ p.2)
    (hpw : ∀ p ∈ rem, p.2.Pairwise fun a b ↦ b.2 ≤ a.2) :
    (rem.map fun p ↦ (M p.1).card).sum ≤ remUb rem := by
  induction rem with
  | nil => simp [remUb]
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, remUb]
    have := list_pairwise_head_ge (hpw p List.mem_cons_self) _ (hmem p List.mem_cons_self)
    have := ih (fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hpw q (List.mem_cons_of_mem _ hq))
    omega

private lemma mem_filterGe {d : ℕ} {m : Mask8} {minK : ℕ} {ms : List (Mask8 × ℕ)}
    (hpw : ms.Pairwise fun a b ↦ b.2 ≤ a.2) {a : Mask8 × ℕ} (ha : a ∈ ms) (hmin : minK ≤ a.2)
    (hok : okD d m a.1 = true) : a ∈ filterGe d m minK ms := by
  induction ms with
  | nil => simp at ha
  | cons h t ih =>
    have hc := List.pairwise_cons.mp hpw
    have hh : ¬ h.2 < minK := by
      rcases List.mem_cons.mp ha with rfl | hat
      · omega
      · have := hc.1 a hat; omega
    simp only [filterGe, hh, ↓reduceIte]
    rcases List.mem_cons.mp ha with rfl | hat <;> [simp [hok]; split_ifs <;> simp [ih hc.2 hat]]

private lemma filterGe_sublist {d : ℕ} {m : Mask8} {minK : ℕ} (ms : List (Mask8 × ℕ)) :
    List.Sublist (filterGe d m minK ms) ms := by
  induction ms with
  | nil => simp [filterGe]
  | cons h t ih =>
    dsimp only [filterGe]; split_ifs
    · exact List.nil_sublist _
    · exact List.Sublist.cons_cons h ih
    · exact List.Sublist.cons h ih

private lemma filterRest_sound {x : ℕ} {M : ℕ → Mask8} {slack : ℕ}
    {rest : List (ℕ × List (Mask8 × ℕ))}
    (hmem : ∀ p ∈ rest, (M p.1, (M p.1).card) ∈ p.2)
    (hpw : ∀ p ∈ rest, p.2.Pairwise fun a b ↦ b.2 ≤ a.2)
    (hok : ∀ p ∈ rest, okPair8 x (M x) p.1 (M p.1) = true)
    (hsl : remUb rest ≤ (rest.map fun p ↦ (M p.1).card).sum + slack) :
    ∃ newRem, filterRest x (M x) slack rest = some newRem ∧
      newRem.length = rest.length ∧ (newRem.map fun p ↦ p.1) = (rest.map fun p ↦ p.1) ∧
      (∀ p ∈ newRem, (M p.1, (M p.1).card) ∈ p.2) ∧
      (∀ p ∈ newRem, p.2.Pairwise fun a b ↦ b.2 ≤ a.2) := by
  induction rest generalizing slack with
  | nil => exact ⟨[], rfl, rfl, rfl, fun _ h ↦ absurd h (List.not_mem_nil),
      fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | cons p rest ih =>
    obtain ⟨x₂, ms₂⟩ := p
    have hsum_rest := sum_le_remUb (fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hpw q (List.mem_cons_of_mem _ hq))
    simp only [remUb, List.map_cons, List.sum_cons] at hsl
    have hM2_mem := mem_filterGe (hpw _ List.mem_cons_self) (hmem _ List.mem_cons_self)
      (by omega : (ms₂.headD (Mask8.ofNat 0, 0)).2 - slack ≤ (M x₂).card)
      (hok _ List.mem_cons_self)
    have hf_pw := (hpw _ List.mem_cons_self).sublist
      (filterGe_sublist (d := xor3 x x₂) (m := M x)
        (minK := (ms₂.headD (Mask8.ofNat 0, 0)).2 - slack) ms₂)
    cases hf : filterGe (xor3 x x₂) (M x) ((ms₂.headD (Mask8.ofNat 0, 0)).2 - slack) ms₂ with
    | nil => rw [hf] at hM2_mem; exact False.elim (List.not_mem_nil hM2_mem)
    | cons a t =>
      have hf_pw' : (a :: t).Pairwise fun a b ↦ b.2 ≤ a.2 := hf ▸ hf_pw
      have hm_mem : (M x₂, (M x₂).card) ∈ a :: t := by
        dsimp only at hM2_mem
        rw [hf] at hM2_mem
        exact hM2_mem
      have ha_ge : (M x₂).card ≤ a.2 := list_pairwise_head_ge hf_pw' _ hm_mem
      have ha_le : a.2 ≤ (ms₂.headD (Mask8.ofNat 0, 0)).2 :=
        list_pairwise_head_ge (hpw (x₂, ms₂) List.mem_cons_self) a
          ((filterGe_sublist ms₂).mem (hf ▸ List.mem_cons_self))
      have hndrop : ¬ slack < (ms₂.headD (Mask8.ofNat 0, 0)).2 - a.2 := by omega
      have hsl_next : remUb rest ≤
          (rest.map fun q ↦ (M q.1).card).sum +
            (slack - ((ms₂.headD (Mask8.ofNat 0, 0)).2 - a.2)) := by omega
      obtain ⟨frest, hfrest, hlen, hfst, hmem', hpw'⟩ :=
        @ih (slack - ((ms₂.headD (Mask8.ofNat 0, 0)).2 - a.2))
          (fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hpw q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hok q (List.mem_cons_of_mem _ hq)) hsl_next
      refine ⟨(x₂, a :: t) :: frest, ?_, by simp [hlen], by simp [hfst], ?_, ?_⟩
      · rw [filterRest]; dsimp only; rw [hf]; dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndrop, hfrest]; rfl
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · exact hf ▸ hM2_mem
        · exact hmem' q hq'
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · exact hf ▸ hf_pw
        · exact hpw' q hq'

private lemma searchDom_sound {fuel : ℕ} {rem : List (ℕ × List (Mask8 × ℕ))} {curSum : ℕ}
    {M : ℕ → Mask8} (hlen : rem.length ≤ fuel) (hpdist : rem.Pairwise fun p q ↦ p.1 ≠ q.1)
    (hmem : ∀ p ∈ rem, (M p.1, (M p.1).card) ∈ p.2)
    (hpw : ∀ p ∈ rem, p.2.Pairwise fun a b ↦ b.2 ≤ a.2)
    (hok : ∀ p ∈ rem, ∀ q ∈ rem, p.1 ≠ q.1 → okPair8 p.1 (M p.1) q.1 (M q.1) = true)
    (hge : 25 ≤ curSum + (rem.map fun p ↦ (M p.1).card).sum) :
    searchDom fuel rem curSum = true := by
  induction fuel generalizing rem curSum with
  | zero =>
    have hnil : rem = [] := List.length_eq_zero_iff.mp (by omega); subst hnil
    simp only [searchDom, List.map_nil, List.sum_nil, add_zero] at hge ⊢; exact decide_eq_true hge
  | succ fuel ih =>
    cases rem with
    | nil =>
      simp only [searchDom, List.map_nil, List.sum_nil, add_zero] at hge ⊢; exact decide_eq_true hge
    | cons p rest =>
      obtain ⟨x, ms⟩ := p; have hpw_cons := List.pairwise_cons.mp hpdist
      simp only [searchDom, List.any_eq_true]
      refine ⟨(M x, (M x).card), hmem (x, ms) List.mem_cons_self, ?_⟩
      have hrest_sum := sum_le_remUb (fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hpw q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons] at hge
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      obtain ⟨newRem, hfilt, hnew_len, hnew_fst, hnew_mem, hnew_pw⟩ := filterRest_sound
        (slack := curSum + (M x).card + remUb rest - 25)
        (fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hpw q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hok (x, ms) List.mem_cons_self q (List.mem_cons_of_mem _ hq) (hpw_cons.1 q hq))
        (by omega)
      rw [hfilt]; dsimp only
      have hsum_eq : (newRem.map fun p ↦ (M p.1).card).sum =
          (rest.map fun p ↦ (M p.1).card).sum := by
        have h1 : (newRem.map fun p ↦ (M p.1).card) =
            (newRem.map Prod.fst).map fun k ↦ (M k).card := by simp [List.map_map]
        have h2 : (rest.map fun p ↦ (M p.1).card) =
            (rest.map Prod.fst).map fun k ↦ (M k).card := by simp [List.map_map]
        rw [h1, h2, hnew_fst]
      refine ih (by rw [hnew_len]; simp at hlen; omega)
        (List.pairwise_map.mp (hnew_fst ▸ List.pairwise_map.mpr hpw_cons.2))
        hnew_mem hnew_pw (fun a ha b hb hab ↦ ?_) (by rw [hsum_eq]; omega)
      obtain ⟨a₀, ha₀, ha₀eq⟩ := List.mem_map.mp (hnew_fst ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
      obtain ⟨b₀, hb₀, hb₀eq⟩ := List.mem_map.mp (hnew_fst ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
      have h := hok a₀ (List.mem_cons_of_mem _ ha₀) b₀ (List.mem_cons_of_mem _ hb₀)
        (by rw [ha₀eq, hb₀eq]; exact hab)
      rwa [ha₀eq, hb₀eq] at h

private lemma pairwise_initDom (maxK : ℕ) (s0 : Mask8) (x : ℕ) :
    (initDom maxK s0 x).Pairwise fun a b ↦ b.2 ≤ a.2 := by
  have hfm : ∀ l : List ℕ, (l.Pairwise fun a b ↦ b ≤ a) →
      (l.flatMap fun k ↦ allMasks256.filterMap fun m ↦
        if m.card == k && okPair8 0 s0 x m then some (m, k) else none).Pairwise
        fun a b ↦ b.2 ≤ a.2 := by
    intro l hl; induction l with
    | nil => simp
    | cons k t ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      have hc := List.pairwise_cons.mp hl
      have hmem : ∀ {k'}, ∀ p ∈ allMasks256.filterMap (fun m ↦
          if m.card == k' && okPair8 0 s0 x m then some (m, k') else none), p.2 = k' := by
        intro k' p hp; obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp hp
        split_ifs at hm; simp only [Option.some.injEq] at hm; rw [← hm]
      refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ by
          rw [hmem _ (List.getElem_mem hi), hmem _ (List.getElem_mem hj)], ih hc.2,
        fun a ha b hb ↦ ?_⟩
      obtain ⟨k', hk', hbk'⟩ := List.mem_flatMap.mp hb
      rw [hmem _ ha, hmem _ hbk']; exact hc.1 k' hk'
  exact hfm _ ((by decide : [4, 3, 2, 1, 0].Pairwise fun a b ↦ b ≤ a).filter _)

private lemma cornerFree_fin3_norm_le_24 {S : Finset ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))}
    (hS : IsCornerFree (S : Set ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))))
    (hle4 : ∀ x : Fin 3 → ZMod 2, x ≠ 0 → (Finset.univ.filter fun y ↦ (x, y) ∈ S).card ≤ 4)
    (hs0 : (Finset.univ.filter fun y ↦ (0, y) ∈ S) =
        Finset.univ.filter (fun y ↦ f3EquivFin8 y ∈ ({0, 1, 2, 3} : Finset (Fin 8))) ∨
      (Finset.univ.filter fun y ↦ (0, y) ∈ S) =
        Finset.univ.filter (fun y ↦ f3EquivFin8 y ∈ ({0, 1, 2, 4} : Finset (Fin 8))) ∨
      ((Finset.univ.filter fun y ↦ (0, y) ∈ S) =
        Finset.univ.filter (fun y ↦ f3EquivFin8 y ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8))) ∧
        ∀ x : Fin 3 → ZMod 2, x ≠ 0 → (Finset.univ.filter fun y ↦ (x, y) ∈ S).card ≤ 3)) :
    S.card ≤ 24 := by
  by_contra h25; push Not at h25
  let T : Finset (Fin 8 × Fin 8) := S.image fun p ↦ (f3EquivFin8 p.1, f3EquivFin8 p.2)
  let M (x : ℕ) : Mask8 :=
    if hx : x < 8 then Mask8.ofFun fun y ↦ decide ((⟨x, hx⟩, y) ∈ T) else Mask8.ofNat 0
  have hM_bit : ∀ (x y : Fin 8), (M x.val).get y = decide ((x, y) ∈ T) := fun x y ↦ by
    dsimp only [M]; simp only [x.isLt, ↓reduceDIte, Mask8.get_ofFun]
  have hT_iff : ∀ u v : Fin 3 → ZMod 2, (f3EquivFin8 u, f3EquivFin8 v) ∈ T ↔ (u, v) ∈ S :=
    fun u v ↦ ⟨fun h ↦ by
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h
      have hp_eq : p = (u, v) := Prod.ext (f3EquivFin8.injective (congr_arg Prod.fst hpe))
        (f3EquivFin8.injective (congr_arg Prod.snd hpe))
      exact hp_eq ▸ hp,
      fun h ↦ Finset.mem_image.mpr ⟨(u, v), h, rfl⟩⟩
  have hM_card : ∀ x : Fin 8, (M x.val).card =
      (Finset.univ.filter fun y : Fin 3 → ZMod 2 ↦ (f3EquivFin8.symm x, y) ∈ S).card := fun x ↦ by
    rw [Mask8.card_eq, show (Finset.univ.filter fun y : Fin 8 ↦ (M x.val).get y = true) =
        Finset.univ.filter fun y : Fin 8 ↦ (x, y) ∈ T from by ext y; simp [hM_bit x y]]
    refine Finset.card_bij (fun y _ ↦ f3EquivFin8.symm y)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hT_iff, f3EquivFin8.apply_symm_apply, f3EquivFin8.apply_symm_apply]
        exact (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h ↦ f3EquivFin8.symm.injective h)
      (fun u hu ↦ ⟨f3EquivFin8 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← f3EquivFin8.apply_symm_apply x, hT_iff]; exact (Finset.mem_filter.mp hu).2⟩,
        f3EquivFin8.symm_apply_apply u⟩)
  have h0val : f3EquivFin8 0 = 0 := by decide
  have hM_ok : ∀ x₁ x₂ : Fin 8, x₁ ≠ x₂ → okPair8 x₁.val (M x₁.val) x₂.val (M x₂.val) = true :=
    fun x₁ x₂ hne ↦ by
      have hd : xadd x₁ x₂ ≠ 0 := fun h ↦ hne (f3EquivFin8.symm.injective
        (zmod2_add_eq_zero_iff.mp (f3EquivFin8.injective.eq_iff.mp (h.trans h0val.symm))))
      rw [okPair8, xor3_eq, okD_iff _ hd]; rintro y ⟨hb1, hb2, hbad⟩
      have hmem : ∀ a b : Fin 8, (M a.val).get b = true →
          (f3EquivFin8.symm a, f3EquivFin8.symm b) ∈ S := fun a b hb ↦ by
        have h := of_decide_eq_true ((hM_bit a b).symm.trans hb)
        rwa [← f3EquivFin8.apply_symm_apply a, ← f3EquivFin8.apply_symm_apply b, hT_iff] at h
      have hne_u : f3EquivFin8.symm x₁ ≠ f3EquivFin8.symm x₂ :=
        fun h ↦ hne (f3EquivFin8.symm.injective h)
      have hzeq : f3EquivFin8.symm (xadd y (xadd x₁ x₂)) =
          f3EquivFin8.symm y + (f3EquivFin8.symm x₁ + f3EquivFin8.symm x₂) := by
        simp [xadd, f3EquivFin8.symm_apply_apply]
      rcases hbad with hz | hz
      · refine hne_u (hS ⟨hmem x₁ y hb1, hzeq ▸ hmem x₁ _ hz, hmem x₂ y hb2, ?_⟩)
        calc f3EquivFin8.symm x₁ + (f3EquivFin8.symm y + (f3EquivFin8.symm x₁ +
              f3EquivFin8.symm x₂)) = (f3EquivFin8.symm x₁ + f3EquivFin8.symm x₁) +
                (f3EquivFin8.symm x₂ + f3EquivFin8.symm y) := by abel
          _ = f3EquivFin8.symm x₂ + f3EquivFin8.symm y := by rw [zmod2_add_self, zero_add]
      · refine hne_u.symm (hS ⟨hmem x₂ y hb2, hzeq ▸ hmem x₂ _ hz, hmem x₁ y hb1, ?_⟩)
        calc f3EquivFin8.symm x₂ + (f3EquivFin8.symm y + (f3EquivFin8.symm x₁ +
              f3EquivFin8.symm x₂)) = (f3EquivFin8.symm x₂ + f3EquivFin8.symm x₂) +
                (f3EquivFin8.symm x₁ + f3EquivFin8.symm y) := by abel
          _ = f3EquivFin8.symm x₁ + f3EquivFin8.symm y := by rw [zmod2_add_self, zero_add]
  have hS_sum : S.card = ∑ x : Fin 8, (M x.val).card := by
    rw [finset_prod_card_eq_sum_slice]
    exact Finset.sum_equiv f3EquivFin8 (by simp) fun u _ ↦ by
      rw [hM_card (f3EquivFin8 u), f3EquivFin8.symm_apply_apply]
  have hrun : ∀ (k : ℕ), k ≤ 4 →
      (∀ x : Fin 3 → ZMod 2, x ≠ 0 → (Finset.univ.filter fun y ↦ (x, y) ∈ S).card ≤ k) →
      ∀ (s0 : Mask8), M 0 = s0 →
      searchDom 7 ([1, 2, 4, 5, 3, 6, 7].map fun x ↦ (x, initDom k s0 x)) s0.card = false →
      False := by
    intro k hk4 hlek s0 hs0eq hfalse
    let ord : List ℕ := [1, 2, 4, 5, 3, 6, 7]; let rem := ord.map fun x ↦ (x, initDom k s0 x)
    have hord_in : ∀ x ∈ ord, 1 ≤ x ∧ x < 8 := by decide
    have hrem_mem : ∀ p ∈ rem, (M p.1, (M p.1).card) ∈ p.2 := fun p hp ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; obtain ⟨hx1, hxlt⟩ := hord_in x hx
      let xF : Fin 8 := ⟨x, hxlt⟩
      have hxne0 : f3EquivFin8.symm xF ≠ 0 := fun h ↦ by
        have := congr_arg Fin.val (h0val ▸ congr_arg f3EquivFin8 h)
        rw [f3EquivFin8.apply_symm_apply] at this; dsimp [xF] at this; omega
      have hcard_leK : (M x).card ≤ k := by
        change (M xF.val).card ≤ k; rw [hM_card xF]; exact hlek _ hxne0
      have hok0 : okPair8 0 s0 x (M x) = true := by
        rw [← hs0eq]
        exact hM_ok 0 xF (fun h ↦ by have := congr_arg Fin.val h; dsimp [xF] at this; omega)
      simp only [initDom, List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false, decide_eq_true_eq]
      refine ⟨(M x).card, ⟨?_, hcard_leK⟩, M x, mem_allMasks256 _, by simp [hok0]⟩
      have : (M x).card ≤ 4 := hcard_leK.trans hk4; interval_cases (M x).card <;> simp
    have hsum7 : 25 ≤ s0.card + (rem.map fun p ↦ (M p.1).card).sum := by
      have hv : (0 : Fin 8).val = 0 ∧ (1 : Fin 8).val = 1 ∧ (2 : Fin 8).val = 2 ∧
          (3 : Fin 8).val = 3 ∧ (4 : Fin 8).val = 4 ∧ (5 : Fin 8).val = 5 ∧
          (6 : Fin 8).val = 6 ∧ (7 : Fin 8).val = 7 := by decide
      have h8 : S.card = (M 0).card + (rem.map fun p ↦ (M p.1).card).sum := by
        rw [hS_sum, Fin.sum_univ_eight, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
          hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]
        simp only [rem, ord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        omega
      rw [← hs0eq]; omega
    have htrue := searchDom_sound (fuel := 7) (rem := rem) (curSum := s0.card) (M := M)
      (by simp [rem, ord]) (List.pairwise_map.mpr (by decide : ord.Pairwise (· ≠ ·)))
      hrem_mem
      (fun p hp ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp; exact pairwise_initDom k s0 x)
      (fun p hp q hq hpq ↦ by
        obtain ⟨xp, hxp, rfl⟩ := List.mem_map.mp hp; obtain ⟨xq, hxq, rfl⟩ := List.mem_map.mp hq
        exact hM_ok ⟨xp, (hord_in xp hxp).2⟩ ⟨xq, (hord_in xq hxq).2⟩
          (fun h ↦ hpq (congr_arg Fin.val h))) hsum7
    rw [hfalse] at htrue; exact Bool.false_ne_true htrue
  have hm_eq : ∀ (n : ℕ) (A : Finset (Fin 8)),
      (∀ y : Fin 8, ((Mask8.ofNat n).get y = true ↔ y ∈ A)) →
      (Finset.univ.filter fun y : Fin 3 → ZMod 2 ↦ (0, y) ∈ S) =
        (Finset.univ.filter fun y ↦ f3EquivFin8 y ∈ A) → M 0 = Mask8.ofNat n := fun n A hA hs ↦ by
    have hsub : ∀ y : Fin 8, (⟨0, by omega⟩, y) ∈ T ↔ y ∈ A := fun y ↦ by
      rw [← f3EquivFin8.apply_symm_apply y, show (⟨0, by omega⟩ : Fin 8) = f3EquivFin8 0 from
        h0val.symm, hT_iff]
      simpa [Finset.mem_filter, f3EquivFin8.apply_symm_apply] using
        Finset.ext_iff.mp hs (f3EquivFin8.symm y)
    dsimp only [M]; simp only [Nat.ofNat_pos, ↓reduceDIte]
    exact Mask8.ext fun y ↦ by
      rw [Mask8.get_ofFun, Bool.eq_iff_iff, decide_eq_true_iff, hsub y, hA y]
  rcases hs0 with hs | hs | ⟨hs, hle3⟩
  · exact hrun 4 le_rfl hle4 (Mask8.ofNat 15) (hm_eq 15 {0, 1, 2, 3} (by decide) hs) (by decide)
  · exact hrun 4 le_rfl hle4 (Mask8.ofNat 23) (hm_eq 23 {0, 1, 2, 4} (by decide) hs) (by decide)
  · exact hrun 3 (by omega) hle3 (Mask8.ofNat 248)
      (hm_eq 248 {3, 4, 5, 6, 7} (by decide) hs) (by decide)

private lemma isCornerFree_translate {n : ℕ}
    (S : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hS : IsCornerFree (S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
    (a b : Fin n → ZMod 2) :
    IsCornerFree ((S.image fun p ↦ (p.1 + a, p.2 + b)) :
      Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) := by
  intro x₁ y₁ x₂ y₂ hcor
  obtain ⟨⟨u₁, v₁⟩, h1, hp1⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hcor.fst_fst_mem)
  obtain ⟨⟨u₂, v₂⟩, h2, hp2⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hcor.fst_snd_mem)
  obtain ⟨⟨u₃, v₃⟩, h3, hp3⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hcor.snd_fst_mem)
  have heq : x₁ = u₁ + a ∧ y₁ = v₁ + b ∧ x₁ = u₂ + a ∧ y₂ = v₂ + b ∧
      x₂ = u₃ + a ∧ y₁ = v₃ + b :=
    ⟨(congr_arg Prod.fst hp1).symm, (congr_arg Prod.snd hp1).symm,
      (congr_arg Prod.fst hp2).symm, (congr_arg Prod.snd hp2).symm,
      (congr_arg Prod.fst hp3).symm, (congr_arg Prod.snd hp3).symm⟩
  have hu : u₂ = u₁ := add_right_cancel (heq.2.2.1.symm.trans heq.1)
  have hv : v₃ = v₁ := add_right_cancel (heq.2.2.2.2.2.symm.trans heq.2.1)
  have hadd : u₁ + v₂ = u₃ + v₁ := add_right_cancel (by
    calc (u₁ + v₂) + (a + b) = (u₁ + a) + (v₂ + b) := by abel
      _ = (u₃ + a) + (v₁ + b) := by rw [← heq.1, ← heq.2.2.2.1, ← heq.2.2.2.2.1, ← heq.2.1,
          hcor.add_eq_add]
      _ = (u₃ + v₁) + (a + b) := by abel)
  rw [heq.1, heq.2.2.2.2.1, hS ⟨h1, hu ▸ h2, hv ▸ h3, hadd⟩]

private lemma cornerFree_translate_slice {n : ℕ}
    (S : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hS : IsCornerFree (S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
    (x₀ y₀ : Fin n → ZMod 2) :
    let S₁ := S.image fun p ↦ (p.1 + x₀, p.2 + y₀)
    IsCornerFree (S₁ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) ∧ S₁.card = S.card ∧
      ∀ x, (Finset.univ.filter fun y ↦ (x, y) ∈ S₁) =
        (Finset.univ.filter fun y ↦ (x + x₀, y) ∈ S).image (· + y₀) := by
  refine ⟨isCornerFree_translate S hS x₀ y₀, Finset.card_image_of_injective S
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Prod.mk.injEq] at h
                             exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2),
    fun x ↦ by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, Prod.mk.injEq, true_and]
      refine ⟨fun ⟨p, hp, h1, h2⟩ ↦ ⟨p.2, ?_, h2⟩,
        fun ⟨w, hw, hwy⟩ ↦ ⟨(x + x₀, w), hw, by rw [add_assoc, zmod2_add_self, add_zero], hwy⟩⟩
      have hp1' : p.1 = x + x₀ := by rw [← h1, add_assoc, zmod2_add_self, add_zero]
      rwa [← hp1']⟩

private lemma isCornerFree_comap_addEquiv {n : ℕ}
    (S : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hS : IsCornerFree (S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
    (T : (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2)) :
    IsCornerFree ((S.image fun p ↦ (T.symm p.1, T.symm p.2)) :
      Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) := by
  intro x₁ y₁ x₂ y₂ hcor
  have get_mem : ∀ {u v : Fin n → ZMod 2},
      (u, v) ∈ (S.image fun p ↦ (T.symm p.1, T.symm p.2)) → (T u, T v) ∈ S := fun h ↦ by
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h
    rwa [← T.symm_apply_eq.mp (congr_arg Prod.fst hpe),
      ← T.symm_apply_eq.mp (congr_arg Prod.snd hpe)]
  exact T.injective (hS ⟨get_mem hcor.fst_fst_mem, get_mem hcor.fst_snd_mem,
    get_mem hcor.snd_fst_mem, by rw [← map_add, ← map_add, hcor.add_eq_add]⟩)

private noncomputable def mkBasisEquiv (v₀ v₁ v₂ : Fin 3 → ZMod 2)
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂) (hsum : v₀ + v₁ ≠ v₂) :
    (Fin 3 → ZMod 2) ≃+ (Fin 3 → ZMod 2) :=
  let f : (Fin 3 → ZMod 2) →+ (Fin 3 → ZMod 2) :=
    { toFun := fun t ↦ t 0 • v₀ + t 1 • v₁ + t 2 • v₂
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul]; abel }
  have hfinj : Function.Injective f := fun x y h ↦ by
    have hsub_eq : f (x - y) = 0 := by rw [map_sub, h, sub_self]
    have ht : (x - y) 0 • v₀ + (x - y) 1 • v₁ + (x - y) 2 • v₂ = 0 := hsub_eq
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have ht0 : x - y = 0 := by
      rcases hz2 ((x - y) 0) with c0 | c0 <;> rcases hz2 ((x - y) 1) with c1 | c1 <;>
        rcases hz2 ((x - y) 2) with c2 | c2
      · ext i; fin_cases i <;> assumption
      all_goals simp only [c0, c1, c2, zero_smul, one_smul, zero_add, add_zero] at ht
      · exact absurd ht hv₂
      · exact absurd ht hv₁
      · exact absurd (zmod2_add_eq_zero_iff.mp ht) h12
      · exact absurd ht hv₀
      · exact absurd (zmod2_add_eq_zero_iff.mp ht) h02
      · exact absurd (zmod2_add_eq_zero_iff.mp ht) h01
      · exact absurd (zmod2_add_eq_zero_iff.mp ht) hsum
    exact sub_eq_zero.mp ht0
  AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)

private lemma mkBasisEquiv_apply (v₀ v₁ v₂ : Fin 3 → ZMod 2)
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂) (hsum : v₀ + v₁ ≠ v₂)
    (t : Fin 3 → ZMod 2) :
    mkBasisEquiv v₀ v₁ v₂ hv₀ hv₁ hv₂ h01 h02 h12 hsum t =
      t 0 • v₀ + t 1 • v₁ + t 2 • v₂ := rfl

private lemma cornerFree_fin3_pullback_le_24
    {S : Finset ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))}
    (hS : IsCornerFree (S : Set ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))))
    (hle4 : ∀ x : Fin 3 → ZMod 2, x ≠ 0 → (Finset.univ.filter fun y ↦ (x, y) ∈ S).card ≤ 4)
    (T : (Fin 3 → ZMod 2) ≃+ (Fin 3 → ZMod 2))
    (hs0 : (∀ y, T y ∈ (Finset.univ.filter fun w ↦ (0, w) ∈ S) ↔
        f3EquivFin8 y ∈ ({0, 1, 2, 3} : Finset (Fin 8))) ∨
      (∀ y, T y ∈ (Finset.univ.filter fun w ↦ (0, w) ∈ S) ↔
        f3EquivFin8 y ∈ ({0, 1, 2, 4} : Finset (Fin 8))) ∨
      ((∀ y, T y ∈ (Finset.univ.filter fun w ↦ (0, w) ∈ S) ↔
        f3EquivFin8 y ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8))) ∧
        ∀ x : Fin 3 → ZMod 2, x ≠ 0 → (Finset.univ.filter fun y ↦ (x, y) ∈ S).card ≤ 3)) :
    S.card ≤ 24 := by
  let S₂ := S.image fun p ↦ (T.symm p.1, T.symm p.2)
  have hS₂cf : IsCornerFree (S₂ : Set ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) :=
    isCornerFree_comap_addEquiv S hS T
  have hS₂card : S₂.card = S.card := Finset.card_image_of_injective _ fun p q h ↦
    Prod.ext (T.symm.injective (congr_arg Prod.fst h)) (T.symm.injective (congr_arg Prod.snd h))
  have hS₂_slice : ∀ x, (Finset.univ.filter fun y ↦ (x, y) ∈ S₂) =
      (Finset.univ.filter fun y ↦ (T x, y) ∈ S).image T.symm := fun x ↦ by
    ext y; simp only [S₂, Finset.mem_filter, Finset.mem_univ, Finset.mem_image,
      Prod.mk.injEq, true_and]
    exact ⟨fun ⟨p, hp, h1, h2⟩ ↦ ⟨p.2, (T.eq_symm_apply.mp h1.symm) ▸ hp, h2⟩,
      fun ⟨u, hu, huT⟩ ↦ ⟨(T x, u), hu, T.symm_apply_apply x, huT⟩⟩
  have hS₂_le : ∀ k, (∀ x : Fin 3 → ZMod 2, x ≠ 0 →
      (Finset.univ.filter fun y ↦ (x, y) ∈ S).card ≤ k) →
      ∀ x : Fin 3 → ZMod 2, x ≠ 0 → (Finset.univ.filter fun y ↦ (x, y) ∈ S₂).card ≤ k :=
    fun k hlek x hx ↦ by
      rw [hS₂_slice, Finset.card_image_of_injective _ T.symm.injective]
      exact hlek (T x) (fun h ↦ hx (T.injective (h.trans (map_zero T).symm)))
  have hmk : ∀ (A : Finset (Fin 8)),
      (∀ y, T y ∈ (Finset.univ.filter fun w ↦ (0, w) ∈ S) ↔ f3EquivFin8 y ∈ A) →
      (Finset.univ.filter fun y ↦ (0, y) ∈ S₂) =
        (Finset.univ.filter fun y ↦ f3EquivFin8 y ∈ A) := fun A hA ↦ by
    ext y; simp only [hS₂_slice, map_zero, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu, huy⟩ ↦ (hA y).mp (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [← huy, T.apply_symm_apply]; exact hu⟩),
      fun hy ↦ ⟨T y, (Finset.mem_filter.mp ((hA y).mpr hy)).2, T.symm_apply_apply y⟩⟩
  rw [← hS₂card]
  rcases hs0 with h | h | ⟨h, hle3⟩
  · exact cornerFree_fin3_norm_le_24 hS₂cf (hS₂_le 4 hle4) (Or.inl (hmk _ h))
  · exact cornerFree_fin3_norm_le_24 hS₂cf (hS₂_le 4 hle4) (Or.inr (Or.inl (hmk _ h)))
  · exact cornerFree_fin3_norm_le_24 hS₂cf (hS₂_le 4 hle4)
      (Or.inr (Or.inr ⟨hmk _ h, hS₂_le 3 hle3⟩))

/-- Table 1: `\alpha(H_{\cor, \mathbb{F}_2}^{\boxtimes 3}) = 24` (L573). -/
theorem indepNum_cornerHypergraph_ZMod2_strongPow_three :
    ((cornerHypergraph (ZMod 2)).strongPow 3).indepNum = 24 := by
  rw [indepNum_cornerHypergraph_ZMod2_strongPow_eq]; refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ :=
      (cornerHypergraph (Fin 3 → ZMod 2)).exists_isIndepSet_card_eq_indepNum (by decide)
    rw [← hScard]; rw [isIndepSet_cornerHypergraph_iff] at hS
    let slice (T : Finset ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) (x : Fin 3 → ZMod 2) :=
      Finset.univ.filter fun y : Fin 3 → ZMod 2 ↦ (x, y) ∈ T
    have huniv8 : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
    by_cases hex6 : ∃ x₀, 6 ≤ (slice S x₀).card
    · obtain ⟨x₀, hx₀⟩ := hex6
      have hle2 : ∀ x ≠ x₀, (slice S x).card ≤ 8 - (slice S x₀).card := fun x hx ↦ by
        have hsum := cornerFree_slice_add_le hS hx.symm (W := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)
        simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum
        dsimp only [slice]; omega
      have hsum := finset_prod_card_eq_sum_slice S
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)] at hsum
      have hrest : ∑ x ∈ Finset.univ.erase x₀, (slice S x).card ≤ 7 * (8 - (slice S x₀).card) :=
        (Finset.sum_le_sum fun x hx ↦ hle2 x (Finset.mem_erase.mp hx).1).trans_eq (by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), huniv8])
      have hle8 : (slice S x₀).card ≤ 8 := (Finset.card_le_univ _).trans_eq huniv8
      dsimp only [slice] at hx₀ hle8 hrest; omega
    · by_cases hex5 : ∃ x₀, (slice S x₀).card = 5
      · obtain ⟨x₀, hx₀⟩ := hex5
        have hc_pos : 0 < (Finset.univ \ slice S x₀).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv8, hx₀]; omega
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hc_pos
        obtain ⟨hS₁cf, hS₁card, hS₁_slice⟩ := cornerFree_translate_slice S hS x₀ z₀
        let S₁ := S.image fun p ↦ (p.1 + x₀, p.2 + z₀)
        have hS₁_0card : (slice S₁ 0).card = 5 := by
          change (Finset.univ.filter fun y ↦ (0, y) ∈ S₁).card = 5
          rw [hS₁_slice 0, zero_add, Finset.card_image_of_injective _ (add_left_injective z₀), hx₀]
        have h0_notin : (0 : Fin 3 → ZMod 2) ∉ slice S₁ 0 := fun h ↦ by
          change 0 ∈ Finset.univ.filter fun y ↦ (0, y) ∈ S₁ at h
          rw [hS₁_slice 0, zero_add] at h; obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp h
          exact (Finset.mem_sdiff.mp hz₀).2 (zmod2_add_eq_zero_iff.mp hwz ▸ hw)
        have hS₁_le3 : ∀ x ≠ 0, (slice S₁ x).card ≤ 3 := fun x hx ↦ by
          have hsum := cornerFree_slice_add_le hS₁cf hx.symm (W := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)
          simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum
          change (Finset.univ.filter fun y ↦ (0, y) ∈ S₁).card +
            (Finset.univ.filter fun y ↦ (x, y) ∈ S₁).card ≤ 8 at hsum
          change (Finset.univ.filter fun y ↦ (x, y) ∈ S₁).card ≤ 3
          change (Finset.univ.filter fun y ↦ (0, y) ∈ S₁).card = 5 at hS₁_0card
          omega
        let C := Finset.univ \ slice S₁ 0
        have hCrem : (C.erase 0).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0_notin⟩),
            Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv8, hS₁_0card]
        obtain ⟨u, v, huv, hCeq⟩ := Finset.card_eq_two.mp hCrem
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp (by rw [hCeq]; simp)).1
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp (by rw [hCeq]; simp)).1
        have hnot4 : ∃ w : Fin 3 → ZMod 2, w ∉ ({0, u, v, u + v} : Finset _) := by
          by_contra hall; push Not at hall
          have := Finset.card_le_card
            (fun a _ ↦ hall a : Finset.univ ⊆ ({0, u, v, u + v} : Finset _))
          have h4 : ({0, u, v, u + v} : Finset (Fin 3 → ZMod 2)).card ≤ 4 := Finset.card_le_four
          rw [huniv8] at this; omega
        obtain ⟨w, hw⟩ := hnot4
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        let T := mkBasisEquiv w v u hw.1 hv0 hu0 hw.2.2.1 hw.2.1 huv.symm fun h ↦
          hw.2.2.2 (calc w = w + (v + v) := by rw [zmod2_add_self, add_zero]
            _ = (w + v) + v := by abel
            _ = u + v := by rw [h])
        rw [← hS₁card]
        refine cornerFree_fin3_pullback_le_24 hS₁cf
          (fun x hx ↦ (hS₁_le3 x hx).trans (by omega)) T (Or.inr (Or.inr ⟨fun y ↦ ?_, hS₁_le3⟩))
        have hC_eq : C = {0, u, v} :=
          (Finset.insert_erase (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0_notin⟩)).symm.trans
            (by rw [hCeq])
        have hy_vals : ∀ t : Fin 3 → ZMod 2,
            (t ≠ ![0, 0, 0] ∧ t ≠ ![0, 0, 1] ∧ t ≠ ![0, 1, 0]) ↔
            f3EquivFin8 t ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)) := by decide
        have hTy_C : T y ∈ slice S₁ 0 ↔ T y ∉ ({0, u, v} : Finset _) := by rw [← hC_eq]; simp [C]
        have heq0 : (T y = 0 ↔ y = ![0, 0, 0]) ∧ (T y = u ↔ y = ![0, 0, 1]) ∧
            (T y = v ↔ y = ![0, 1, 0]) := by
          have e0 : (0 : Fin 3 → ZMod 2) = T ![0, 0, 0] := by
            rw [mkBasisEquiv_apply]; simp
          have eu : u = T ![0, 0, 1] := by
            rw [mkBasisEquiv_apply]; simp
          have ev : v = T ![0, 1, 0] := by
            rw [mkBasisEquiv_apply]; simp
          exact ⟨by rw [e0, T.injective.eq_iff],
            by rw [eu, T.injective.eq_iff], by rw [ev, T.injective.eq_iff]⟩
        change T y ∈ slice S₁ 0 ↔ _
        rw [← hy_vals, hTy_C]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, heq0.1, heq0.2.1, heq0.2.2]
      · by_cases hex4 : ∃ x₀, (slice S x₀).card = 4
        · obtain ⟨x₀, hx₀⟩ := hex4
          have hle4 : ∀ x, (slice S x).card ≤ 4 := fun x ↦ by
            have hle8 := (Finset.card_le_univ (slice S x)).trans_eq huniv8
            have h6 : ¬ 6 ≤ (slice S x).card := fun h ↦ hex6 ⟨x, h⟩
            have h5 : (slice S x).card ≠ 5 := fun h ↦ hex5 ⟨x, h⟩; omega
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (slice S x₀).card)
          obtain ⟨hS₁cf, hS₁card, hS₁_slice⟩ := cornerFree_translate_slice S hS x₀ y₀
          let S₁ := S.image fun p ↦ (p.1 + x₀, p.2 + y₀)
          have hS₁_le4 : ∀ x, (slice S₁ x).card ≤ 4 := fun x ↦ by
            change (Finset.univ.filter fun y ↦ (x, y) ∈ S₁).card ≤ 4
            rw [hS₁_slice, Finset.card_image_of_injective _ (add_left_injective y₀)]; exact hle4 _
          have hS₁_0card : (slice S₁ 0).card = 4 := by
            change (Finset.univ.filter fun y ↦ (0, y) ∈ S₁).card = 4
            rw [hS₁_slice 0, zero_add, Finset.card_image_of_injective _ (add_left_injective y₀)]
            exact hx₀
          have h0_mem : (0 : Fin 3 → ZMod 2) ∈ slice S₁ 0 := by
            change 0 ∈ Finset.univ.filter fun y ↦ (0, y) ∈ S₁
            rw [hS₁_slice 0, zero_add]; exact Finset.mem_image.mpr ⟨y₀, hy₀, zmod2_add_self y₀⟩
          obtain ⟨a, b, c, hab, hac, hbc, hs0_eq⟩ := Finset.card_eq_three.mp
            (by rw [Finset.card_erase_of_mem h0_mem, hS₁_0card] : ((slice S₁ 0).erase 0).card = 3)
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp (by rw [hs0_eq]; simp)).1
          have hb0 : b ≠ 0 := (Finset.mem_erase.mp (by rw [hs0_eq]; simp)).1
          have hc0 : c ≠ 0 := (Finset.mem_erase.mp (by rw [hs0_eq]; simp)).1
          have hs0_full : slice S₁ 0 = {0, a, b, c} := by rw [← Finset.insert_erase h0_mem, hs0_eq]
          rw [← hS₁card]
          by_cases habc : a + b = c
          · have hnot : ∃ w : Fin 3 → ZMod 2, w ∉ slice S₁ 0 := by
              by_contra hall; push Not at hall
              have := Finset.eq_univ_iff_forall.mpr hall
              have : (slice S₁ 0).card = 8 := by rw [this]; exact huniv8
              omega
            obtain ⟨w, hw⟩ := hnot
            let T := mkBasisEquiv w a b (fun h ↦ hw (h ▸ h0_mem)) ha0 hb0
              (fun h ↦ hw (h ▸ hs0_full ▸ by simp)) (fun h ↦ hw (h ▸ hs0_full ▸ by simp)) hab
              fun h ↦ hw (by
                have hzero : w + (a + b) = 0 := by
                  calc w + (a + b) = (w + a) + b := by abel
                    _ = b + b := by rw [h]
                    _ = 0 := zmod2_add_self b
                rw [zmod2_add_eq_zero_iff.mp hzero, habc]; exact hs0_full ▸ by simp)
            refine cornerFree_fin3_pullback_le_24 hS₁cf (fun x _ ↦ hS₁_le4 x) T (Or.inl fun y ↦ ?_)
            have hy_vals : ∀ u : Fin 3 → ZMod 2,
                u ∈ ({![0, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1]} : Finset _) ↔
                f3EquivFin8 u ∈ ({0, 1, 2, 3} : Finset (Fin 8)) := by decide
            have e0 : (0 : Fin 3 → ZMod 2) = T ![0, 0, 0] := by
              rw [mkBasisEquiv_apply]; simp
            have ea : a = T ![0, 1, 0] := by
              rw [mkBasisEquiv_apply]; simp
            have eb : b = T ![0, 0, 1] := by
              rw [mkBasisEquiv_apply]; simp
            have ec : c = T ![0, 1, 1] := by
              rw [mkBasisEquiv_apply]; simp [habc]
            change T y ∈ slice S₁ 0 ↔ _
            rw [← hy_vals, hs0_full]; simp only [Finset.mem_insert, Finset.mem_singleton]
            rw [e0, ea, eb, ec]; simp only [T.injective.eq_iff]
          · let T := mkBasisEquiv a b c ha0 hb0 hc0 hab hac hbc habc
            refine cornerFree_fin3_pullback_le_24 hS₁cf (fun x _ ↦ hS₁_le4 x) T
              (Or.inr (Or.inl fun y ↦ ?_))
            have hy_vals : ∀ u : Fin 3 → ZMod 2,
                u ∈ ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} : Finset _) ↔
                f3EquivFin8 u ∈ ({0, 1, 2, 4} : Finset (Fin 8)) := by decide
            have e0 : (0 : Fin 3 → ZMod 2) = T ![0, 0, 0] := by
              rw [mkBasisEquiv_apply]; simp
            have ea : a = T ![1, 0, 0] := by
              rw [mkBasisEquiv_apply]; simp
            have eb : b = T ![0, 1, 0] := by
              rw [mkBasisEquiv_apply]; simp
            have ec : c = T ![0, 0, 1] := by
              rw [mkBasisEquiv_apply]; simp
            change T y ∈ slice S₁ 0 ↔ _
            rw [← hy_vals, hs0_full]; simp only [Finset.mem_insert, Finset.mem_singleton]
            rw [e0, ea, eb, ec]; simp only [T.injective.eq_iff]
        · have hle3 : ∀ x, (slice S x).card ≤ 3 := fun x ↦ by
            have hle8 := (Finset.card_le_univ (slice S x)).trans_eq huniv8
            have h6 : ¬ 6 ≤ (slice S x).card := fun h ↦ hex6 ⟨x, h⟩
            have h5 : (slice S x).card ≠ 5 := fun h ↦ hex5 ⟨x, h⟩
            have h4 : (slice S x).card ≠ 4 := fun h ↦ hex4 ⟨x, h⟩; omega
          rw [finset_prod_card_eq_sum_slice]
          exact (Finset.sum_le_sum fun x _ ↦ hle3 x).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul, huniv8])
  · let s24M : Fin 8 → Mask8 := ![Mask8.ofNat 57, Mask8.ofNat 5, Mask8.ofNat 147,
      Mask8.ofNat 80, Mask8.ofNat 108, Mask8.ofNat 80, Mask8.ofNat 198, Mask8.ofNat 5]
    let S₂₄ : Finset ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :=
      Finset.univ.filter fun p ↦ (s24M (f3EquivFin8 p.1)).get (f3EquivFin8 p.2) = true
    have hS₂₄_cf : (cornerHypergraph (Fin 3 → ZMod 2)).IsIndepSet (S₂₄ : Set _) := by
      rw [isIndepSet_cornerHypergraph_iff]; intro x₁ y₁ x₂ y₂ hcor; by_contra hne
      have hxne : f3EquivFin8 x₁ ≠ f3EquivFin8 x₂ := fun h ↦ hne (f3EquivFin8.injective h)
      have hok : ∀ a b : Fin 8, a ≠ b → okPair8 a.val (s24M a) b.val (s24M b) = true := by decide
      have h0val : f3EquivFin8 0 = 0 := by decide
      have hd : xadd (f3EquivFin8 x₁) (f3EquivFin8 x₂) ≠ 0 := fun h ↦
        hxne (f3EquivFin8.symm.injective
        (by simpa [xadd] using
          zmod2_add_eq_zero_iff.mp (f3EquivFin8.injective (h.trans h0val.symm))))
      have hpair := (okD_iff _ hd (s24M (f3EquivFin8 x₁)) (s24M (f3EquivFin8 x₂))).mp
        (by simpa [okPair8, xor3_eq] using hok _ _ hxne) (f3EquivFin8 y₁)
      have hy2 : f3EquivFin8 y₂ =
          xadd (f3EquivFin8 y₁) (xadd (f3EquivFin8 x₁) (f3EquivFin8 x₂)) := by
        simp only [xadd, f3EquivFin8.symm_apply_apply]; congr 1
        calc y₂ = y₂ + (x₁ + x₁) + (y₁ + y₁) := by
              rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = (x₁ + y₂) + x₁ + y₁ + y₁ := by abel
          _ = y₁ + (x₁ + x₂) + (y₁ + y₁) := by rw [hcor.add_eq_add]; abel
          _ = y₁ + (x₁ + x₂) := by rw [zmod2_add_self, add_zero]
      exact hpair ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hcor.fst_fst_mem)).2,
        (Finset.mem_filter.mp (Finset.mem_coe.mp hcor.snd_fst_mem)).2,
        Or.inl (hy2 ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hcor.fst_snd_mem)).2)⟩
    have hS₂₄_card : S₂₄.card = 24 := by
      rw [finset_prod_card_eq_sum_slice]
      have heq : ∑ x : Fin 3 → ZMod 2, (Finset.univ.filter fun y ↦ (x, y) ∈ S₂₄).card =
          ∑ i : Fin 8, (s24M i).card := by
        refine Finset.sum_equiv f3EquivFin8 (by simp) fun x _ ↦ ?_
        rw [Mask8.card_eq]
        exact Finset.card_bij (fun y _ ↦ f3EquivFin8 y)
          (fun y hy ↦ by simpa [S₂₄] using (Finset.mem_filter.mp hy).2)
          (fun _ _ _ _ h ↦ f3EquivFin8.injective h)
          (fun j hj ↦ ⟨f3EquivFin8.symm j, by
            simpa [S₂₄] using (Finset.mem_filter.mp hj).2, f3EquivFin8.apply_symm_apply j⟩)
      rw [heq]; decide
    exact hS₂₄_card ▸ DirectedHypergraph.card_le_indepNum hS₂₄_cf

/-- Table 1: `32 ≤ Q_{\mathrm{IM}}(H_{\cor, \mathbb{F}_2}^{\boxtimes 3})` (L573). -/
theorem thirty_two_le_inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three :
    32 ≤ inducedMatchingNum ((cornerHypergraph (ZMod 2)).strongPow 3).adjSupport := by
  rw [inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_eq,
    le_inducedMatchingNum_cornerHypergraph_iff]
  let x8 : Fin 32 → Fin 8 := ![
    0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 6, 7, 0, 2, 5, 7,
    0, 3, 5, 6, 1, 2, 4, 7, 1, 3, 4, 6, 2, 3, 4, 5]
  let y8 : Fin 32 → Fin 8 := ![
    0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3,
    4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7]
  let q8 : Fin 32 → Fin 8 := ![
    0, 1, 2, 3, 4, 5, 6, 7, 5, 4, 3, 2, 6, 4, 3, 1,
    7, 4, 2, 1, 6, 5, 3, 0, 7, 5, 2, 0, 7, 6, 1, 0]
  have hxq8 : Function.Injective (fun α : Fin 32 ↦ (x8 α, q8 α)) := by decide
  have hc8 : ∀ α β : Fin 32, α ≠ β → y8 α = y8 β →
      ∀ γ : Fin 32, ¬ (x8 α = x8 γ ∧ q8 β = q8 γ) := by decide
  refine ⟨fun α ↦ f3EquivFin8.symm (x8 α), fun α ↦ f3EquivFin8.symm (y8 α),
    fun α ↦ f3EquivFin8.symm (q8 α),
    cornerMatching_lift f3EquivFin8.symm x8 y8 q8 (by decide) (by decide) hxq8 ?_⟩
  intro α β γ ⟨h1, h2, h3⟩
  have hαβ : α = β := by_contra fun hne ↦ hc8 α β hne h2 γ ⟨h1, h3⟩
  exact ⟨hαβ, hαβ.symm.trans (hxq8 (Prod.ext h1 (hαβ ▸ h3)))⟩

/-- Strict separation `\alpha(H_{\cor, \mathbb{F}_2}^{\boxtimes 3}) <
Q_{\mathrm{IM}}(H_{\cor, \mathbb{F}_2}^{\boxtimes 3})` (`24 < 32`, Table 1). -/
theorem indepNum_lt_inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three :
    ((cornerHypergraph (ZMod 2)).strongPow 3).indepNum <
      inducedMatchingNum ((cornerHypergraph (ZMod 2)).strongPow 3).adjSupport := by
  have h1 := indepNum_cornerHypergraph_ZMod2_strongPow_three
  have h2 := thirty_two_le_inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three; omega

end Papers.arxiv_2111_08262
