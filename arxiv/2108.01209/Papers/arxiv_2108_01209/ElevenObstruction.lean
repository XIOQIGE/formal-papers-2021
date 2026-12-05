module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Vázquez-Ávila, "On ($1,C_4$)
   one-factorization and two orthogonal ($2,C_4$) one-factorization of complete graphs",
   arXiv:2108.01209, https://arxiv.org/abs/2108.01209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01209.FourCycleCriterion
public import Papers.arxiv_2108_01209.ResidueObstructions

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Complete `q = 11` (`K₁₂`) Obstruction for `(1, C₄)` One-Factorizations

This module proves, under standard Lean axioms, that no `(1, C₄)` `1`-factorization of the complete
graph `K₁₂` exists over any finite index type, thereby refuting the literal universal statement of
Theorem 1.4 / Theorem 2.7 (`\label{theorem:main_1}`, `main.tex:125, 292`) in `arXiv:2108.01209v1`
at `q = 11` (`11 ≡ 3 (mod 8)` and `11 ≡ -1 (mod 12)`).

## Main declarations

* `Papers.arxiv_2108_01209.not_exists_isLCkOneFactorization_one_four_twelve`: no `(1, C₄)`
  `1`-factorization of `⊤ : SimpleGraph (Fin 12)` exists at all.
* `Papers.arxiv_2108_01209.not_exists_isLCkOneFactorization_one_four_eleven`: transport of the
  `K₁₂` obstruction to `Option (ZMod 11)`.
* `Papers.arxiv_2108_01209.zmod_eleven_satisfies_main_1_hypotheses`: non-vacuity witness showing
  `ZMod 11` satisfies the arithmetic hypotheses `|F| ≡ 3 (mod 8)` and `|F| ≡ 11 (mod 12)`.
* `Papers.arxiv_2108_01209.not_theorem_main_1_literal`: refutation of literal Theorem 1.4 / 2.7.

## Source correspondence

* Section 1, Theorem 1.4 (`main.tex:125–127`) and Section 2, Theorem 2.7 (`\label{theorem:main_1}`,
  `main.tex:292–294`) — refuted at `q = 11` by `not_theorem_main_1_literal`.
-/

public section

namespace Papers.arxiv_2108_01209

open SimpleGraph

/-! ### 3. Complete `q = 11` (`K₁₂`) Obstruction: Refutation of Literal Theorem 1.4 / 2.7 -/

section ElevenObstruction

private local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! #### Pure-kernel exhaustive search for `(1, C₄)` `1`-factorizations of `K₁₂` -/

/-- Twelve-element enumeration for fast kernel reduction without `Fin` proof obligations. -/
private inductive V12
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11
  deriving DecidableEq

private def V12.beq : V12 → V12 → Bool
  | .v0, .v0 | .v1, .v1 | .v2, .v2 | .v3, .v3 | .v4, .v4 | .v5, .v5
  | .v6, .v6 | .v7, .v7 | .v8, .v8 | .v9, .v9 | .v10, .v10 | .v11, .v11 => true
  | _, _ => false

private lemma V12.beq_eq_true_iff (a b : V12) : a.beq b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private def v12ToFin : V12 → Fin 12
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4 | .v5 => 5
  | .v6 => 6 | .v7 => 7 | .v8 => 8 | .v9 => 9 | .v10 => 10 | .v11 => 11

private def finToV12 : Fin 12 → V12
  | ⟨0, _⟩ => .v0 | ⟨1, _⟩ => .v1 | ⟨2, _⟩ => .v2 | ⟨3, _⟩ => .v3
  | ⟨4, _⟩ => .v4 | ⟨5, _⟩ => .v5 | ⟨6, _⟩ => .v6 | ⟨7, _⟩ => .v7
  | ⟨8, _⟩ => .v8 | ⟨9, _⟩ => .v9 | ⟨10, _⟩ => .v10 | ⟨11, _⟩ => .v11

private def v12Equiv : V12 ≃ Fin 12 where
  toFun := v12ToFin
  invFun := finToV12
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma finToV12_v12ToFin (v : V12) : finToV12 (v12ToFin v) = v := v12Equiv.left_inv v

private lemma v12ToFin_finToV12 (x : Fin 12) : v12ToFin (finToV12 x) = x := v12Equiv.right_inv x

private lemma v12ToFin_injective : Function.Injective v12ToFin := v12Equiv.injective

/-- Compact `12`-entry table representing a function `V12 → V12` with `O(1)` kernel lookup. -/
private structure M12 where
  a0 : V12
  a1 : V12
  a2 : V12
  a3 : V12
  a4 : V12
  a5 : V12
  a6 : V12
  a7 : V12
  a8 : V12
  a9 : V12
  a10 : V12
  a11 : V12
  deriving DecidableEq

private def M12.get (m : M12) : V12 → V12
  | .v0 => m.a0 | .v1 => m.a1 | .v2 => m.a2 | .v3 => m.a3
  | .v4 => m.a4 | .v5 => m.a5 | .v6 => m.a6 | .v7 => m.a7
  | .v8 => m.a8 | .v9 => m.a9 | .v10 => m.a10 | .v11 => m.a11

private def M12.ofFn (f : V12 → V12) : M12 :=
  ⟨f .v0, f .v1, f .v2, f .v3, f .v4, f .v5, f .v6, f .v7, f .v8, f .v9, f .v10, f .v11⟩

private lemma M12.get_ofFn (f : V12 → V12) (x : V12) : (M12.ofFn f).get x = f x := by
  cases x <;> rfl

private lemma M12.ext_get {m₁ m₂ : M12} (h : ∀ x, m₁.get x = m₂.get x) : m₁ = m₂ := by
  cases m₁; cases m₂
  have h0 := h .v0; have h1 := h .v1; have h2 := h .v2; have h3 := h .v3
  have h4 := h .v4; have h5 := h .v5; have h6 := h .v6; have h7 := h .v7
  have h8 := h .v8; have h9 := h .v9; have h10 := h .v10; have h11 := h .v11
  simp only [M12.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst_vars; rfl

private def M12.set (m : M12) (k v : V12) : M12 :=
  match k with
  | .v0 => { m with a0 := v } | .v1 => { m with a1 := v }
  | .v2 => { m with a2 := v } | .v3 => { m with a3 := v }
  | .v4 => { m with a4 := v } | .v5 => { m with a5 := v }
  | .v6 => { m with a6 := v } | .v7 => { m with a7 := v }
  | .v8 => { m with a8 := v } | .v9 => { m with a9 := v }
  | .v10 => { m with a10 := v } | .v11 => { m with a11 := v }

private lemma M12.get_set (m : M12) (k v x : V12) :
    (m.set k v).get x = if x = k then v else m.get x := by
  cases k <;> cases x <;> rfl

private def M12.setPair (m : M12) (u v : V12) : M12 :=
  (m.set u v).set v u

private def M12.disj (a b : M12) : Bool :=
  !a.a0.beq b.a0 && !a.a1.beq b.a1 && !a.a2.beq b.a2 && !a.a3.beq b.a3 &&
  !a.a4.beq b.a4 && !a.a5.beq b.a5 && !a.a6.beq b.a6 && !a.a7.beq b.a7 &&
  !a.a8.beq b.a8 && !a.a9.beq b.a9 && !a.a10.beq b.a10 && !a.a11.beq b.a11

private lemma M12.disj_eq_true_iff (a b : M12) :
    a.disj b = true ↔ ∀ x : V12, a.get x ≠ b.get x := by
  simp only [M12.disj, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, V12.beq_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ x
    cases x <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h .v0, h .v1⟩, h .v2⟩, h .v3⟩, h .v4⟩, h .v5⟩, h .v6⟩, h .v7⟩,
      h .v8⟩, h .v9⟩, h .v10⟩, h .v11⟩

private def M12.alt4Count (a b : M12) : Nat :=
  let c (v : V12) : Nat := if (b.get (a.get (b.get (a.get v)))).beq v then 1 else 0
  c .v0 + c .v1 + c .v2 + c .v3 + c .v4 + c .v5 +
  c .v6 + c .v7 + c .v8 + c .v9 + c .v10 + c .v11

private def M12.compat (a b : M12) : Bool :=
  a.disj b && (a.alt4Count b == 4)

private lemma M12.compat_ofFn_eq_true {f g : V12 → V12}
    (hdisj : ∀ x, f x ≠ g x)
    (hcnt : {x : Fin 12 | IsAltFourCycle (fun i ↦ v12ToFin (f (finToV12 i)))
      (fun i ↦ v12ToFin (g (finToV12 i))) x}.ncard = 4) :
    (M12.ofFn f).compat (M12.ofFn g) = true := by
  classical
  rw [M12.compat, Bool.and_eq_true, M12.disj_eq_true_iff, beq_iff_eq]
  refine ⟨fun x ↦ by simpa [M12.get_ofFn] using hdisj x, ?_⟩
  have hnc : {x : Fin 12 | IsAltFourCycle (fun i ↦ v12ToFin (f (finToV12 i)))
      (fun i ↦ v12ToFin (g (finToV12 i))) x}.ncard =
      ∑ x : Fin 12, if (g (f (g (f (finToV12 x))))).beq (finToV12 x) then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hfilt : {x : Fin 12 | IsAltFourCycle (fun i ↦ v12ToFin (f (finToV12 i)))
        (fun i ↦ v12ToFin (g (finToV12 i))) x}.toFinset =
        Finset.univ.filter fun x : Fin 12 ↦
          (g (f (g (f (finToV12 x))))).beq (finToV12 x) = true := by
      ext x
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        isAltFourCycle_iff, V12.beq_eq_true_iff, finToV12_v12ToFin, v12ToFin_injective.eq_iff,
        ne_eq]
      have hiff : v12ToFin (g (f (g (f (finToV12 x))))) = x ↔
          g (f (g (f (finToV12 x)))) = finToV12 x := by
        rw [← v12ToFin_injective.eq_iff, v12ToFin_finToV12]
      rw [hiff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdisj (finToV12 x), h⟩⟩
    rw [hfilt, Finset.sum_filter]
  rw [hnc] at hcnt
  rw [← hcnt]
  simp only [M12.alt4Count, M12.get_ofFn, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change _ = (if (g (f (g (f .v0)))).beq .v0 then 1 else 0) +
    ((if (g (f (g (f .v1)))).beq .v1 then 1 else 0) +
    ((if (g (f (g (f .v2)))).beq .v2 then 1 else 0) +
    ((if (g (f (g (f .v3)))).beq .v3 then 1 else 0) +
    ((if (g (f (g (f .v4)))).beq .v4 then 1 else 0) +
    ((if (g (f (g (f .v5)))).beq .v5 then 1 else 0) +
    ((if (g (f (g (f .v6)))).beq .v6 then 1 else 0) +
    ((if (g (f (g (f .v7)))).beq .v7 then 1 else 0) +
    ((if (g (f (g (f .v8)))).beq .v8 then 1 else 0) +
    ((if (g (f (g (f .v9)))).beq .v9 then 1 else 0) +
    ((if (g (f (g (f .v10)))).beq .v10 then 1 else 0) +
    (if (g (f (g (f .v11)))).beq .v11 then 1 else 0)))))))))))
  omega

/-- Canonical first `1`-factor `f₀` on `V12`: `(0,1)(2,3)(4,5)(6,7)(8,9)(10,11)`. -/
private def f0M : M12 :=
  ⟨.v1, .v0, .v3, .v2, .v5, .v4, .v7, .v6, .v9, .v8, .v11, .v10⟩

/-- Canonical second `1`-factor `f₁` on `V12`: `(0,3)(1,2)(4,11)(5,6)(7,8)(9,10)`. -/
private def f1M : M12 :=
  ⟨.v3, .v2, .v1, .v0, .v11, .v6, .v5, .v8, .v7, .v10, .v9, .v4⟩

/-- Structurally recursive inner loop for `genPairs`, selecting a partner for `v` from `rem`. -/
private def genPairsGo (cont : M12 → List V12 → List M12) (cur : M12) (v : V12)
    (acc : List V12) : List V12 → List M12
  | [] => []
  | w :: ws =>
    let tail := genPairsGo cont cur v (w :: acc) ws
    if w.beq (f0M.get v) || w.beq (f1M.get v) then
      tail
    else
      cont (cur.setPair v w) (acc ++ ws) ++ tail

/-- Exhaustive generator of all `1`-factors on `V12` extending `cur` on the remaining unmatched
vertices `rem` (`rem.length = 2 * n`) that are `(1, C₄)`-compatible with `f0M` and `f1M`. -/
private def genPairs : Nat → M12 → List V12 → List M12
  | 0, cur, [] => if f0M.compat cur && f1M.compat cur then [cur] else []
  | n + 1, cur, v :: rest => genPairsGo (genPairs n) cur v [] rest
  | _, _, _ => []

private def allRest : List V12 :=
  [.v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11]

private def candsFor (k : V12) : List M12 :=
  genPairs 5 ((M12.ofFn id).setPair .v0 k) (allRest.erase k)

private lemma mem_genPairs_go_of_mem {cont : M12 → List V12 → List M12} {cur : M12} {v w₀ : V12}
    (hf0 : w₀.beq (f0M.get v) = false) (hf1 : w₀.beq (f1M.get v) = false)
    {m : M12} :
    ∀ (pre post acc : List V12),
      m ∈ cont (cur.setPair v w₀) (pre.reverse ++ acc ++ post) →
      m ∈ genPairsGo cont cur v acc (pre ++ w₀ :: post)
  | [], post, acc, hm => by
    simp only [List.nil_append, List.reverse_nil] at hm ⊢
    unfold genPairsGo
    rw [hf0, hf1]
    exact List.mem_append_left _ hm
  | x :: pre, post, acc, hm => by
    have hm' : m ∈ cont (cur.setPair v w₀) (pre.reverse ++ (x :: acc) ++ post) := by
      simpa [List.reverse_cons, List.append_assoc] using hm
    have hrec := mem_genPairs_go_of_mem hf0 hf1 pre post (x :: acc) hm'
    simp only [List.cons_append]
    unfold genPairsGo
    split_ifs
    · exact hrec
    · exact List.mem_append_right _ hrec

private lemma mem_genPairs_of_valid {g : V12 → V12}
    (hinv : Function.Involutive g) (hne : ∀ x, g x ≠ x)
    (hf0 : f0M.compat (M12.ofFn g) = true) (hf1 : f1M.compat (M12.ofFn g) = true) :
    ∀ (n : Nat) (cur : M12) (rem : List V12),
      rem.length = 2 * n → rem.Nodup →
      (∀ x, x ∈ rem → g x ∈ rem) →
      (∀ x, x ∉ rem → cur.get x = g x) →
      M12.ofFn g ∈ genPairs n cur rem := by
  have hdisj0 : ∀ x, f0M.get x ≠ g x := by
    have h := (M12.disj_eq_true_iff _ _).mp (Bool.and_eq_true_iff.mp hf0).1
    intro x; simpa [M12.get_ofFn] using h x
  have hdisj1 : ∀ x, f1M.get x ≠ g x := by
    have h := (M12.disj_eq_true_iff _ _).mp (Bool.and_eq_true_iff.mp hf1).1
    intro x; simpa [M12.get_ofFn] using h x
  intro n
  induction n with
  | zero =>
    intro cur rem hlen _ _ hagree
    cases rem with
    | nil =>
      have hcur : cur = M12.ofFn g := M12.ext_get fun x ↦ by
        rw [M12.get_ofFn]; exact hagree x (by simp)
      subst hcur
      simp [genPairs, hf0, hf1]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro cur rem hlen hnodup hclosed hagree
    cases rem with
    | nil => simp at hlen
    | cons v rest =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hv_not_rest, hrest_nodup⟩
      have hgv_mem : g v ∈ v :: rest := hclosed v (List.mem_cons_self ..)
      have hgv_rest : g v ∈ rest := (List.mem_cons.mp hgv_mem).resolve_left (hne v)
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hgv_rest
      have hbeq0 : (g v).beq (f0M.get v) = false :=
        Bool.eq_false_iff.mpr fun h ↦ (hdisj0 v) ((V12.beq_eq_true_iff _ _).mp h).symm
      have hbeq1 : (g v).beq (f1M.get v) = false :=
        Bool.eq_false_iff.mpr fun h ↦ (hdisj1 v) ((V12.beq_eq_true_iff _ _).mp h).symm
      unfold genPairs
      refine mem_genPairs_go_of_mem hbeq0 hbeq1 pre post [] ?_
      simp only [List.append_nil]
      refine ih (cur.setPair v (g v)) (pre.reverse ++ post) ?_ ?_ ?_ ?_
      · simp only [List.length_cons, List.length_append, List.length_reverse] at hlen ⊢
        omega
      · rw [List.nodup_append] at hrest_nodup ⊢
        rcases hrest_nodup with ⟨hpre, hpost_cons, hdisj⟩
        rw [List.nodup_cons] at hpost_cons
        refine ⟨List.nodup_reverse.mpr hpre, hpost_cons.2, fun a ha b hb ↦ ?_⟩
        exact hdisj a (List.mem_reverse.mp ha) b (List.mem_cons_of_mem _ hb)
      · intro x hx
        have hx_rest : x ∈ pre ++ g v :: post := by
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append_left _ (List.mem_reverse.mp h1)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hxv : x ≠ v := fun h ↦ hv_not_rest (h ▸ hx_rest)
        have hxgv : x ≠ g v := by
          intro h
          subst h
          rw [List.nodup_append] at hrest_nodup
          rcases hrest_nodup with ⟨_, hpost_cons, hdisj⟩
          rcases List.mem_append.mp hx with h1 | h2
          · exact hdisj (g v) (List.mem_reverse.mp h1) (g v) (List.mem_cons_self ..) rfl
          · exact (List.nodup_cons.mp hpost_cons).1 h2
        have hgx_mem : g x ∈ v :: (pre ++ g v :: post) := hclosed x (List.mem_cons_of_mem _ hx_rest)
        have hgx_ne_v : g x ≠ v := fun h ↦ hxgv (by rw [← hinv x, h])
        have hgx_ne_gv : g x ≠ g v := fun h ↦ hxv (hinv.injective h)
        have hgx_rest : g x ∈ pre ++ g v :: post := (List.mem_cons.mp hgx_mem).resolve_left hgx_ne_v
        rcases List.mem_append.mp hgx_rest with h1 | h2
        · exact List.mem_append_left _ (List.mem_reverse.mpr h1)
        · exact List.mem_append_right _ ((List.mem_cons.mp h2).resolve_left hgx_ne_gv)
      · intro x hx
        simp only [M12.setPair, M12.get_set]
        by_cases hxgv : x = g v
        · subst hxgv; simp [hinv v]
        · by_cases hxv : x = v
          · subst hxv; simp [hxgv]
          · simp only [hxgv, hxv, ↓reduceIte]
            apply hagree
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact hxv rfl
            · rcases List.mem_append.mp hrest with h1 | h2
              · exact hx (List.mem_append_left _ (List.mem_reverse.mpr h1))
              · exact hx (List.mem_append_right _ ((List.mem_cons.mp h2).resolve_left hxgv))

private lemma mem_candsFor_of_valid {g : V12 → V12} {k : V12} (hk : k ≠ .v0)
    (hinv : Function.Involutive g) (hne : ∀ x, g x ≠ x) (hg0 : g .v0 = k)
    (hf0 : f0M.compat (M12.ofFn g) = true) (hf1 : f1M.compat (M12.ofFn g) = true) :
    M12.ofFn g ∈ candsFor k := by
  have hk_mem : k ∈ allRest := by cases k <;> simp [allRest] at hk ⊢
  have hnodup_all : allRest.Nodup := by decide
  have hlen_all : allRest.length = 11 := rfl
  refine mem_genPairs_of_valid hinv hne hf0 hf1 5 _ (allRest.erase k) ?_
    (hnodup_all.erase k) ?_ ?_
  · rw [List.length_erase_of_mem hk_mem, hlen_all]
  · intro x hx
    have hx_ne_k : x ≠ k := (hnodup_all.mem_erase_iff.mp hx).1
    have hx_ne_0 : x ≠ .v0 := fun h ↦ by
      subst h
      have : V12.v0 ∈ allRest := List.mem_of_mem_erase hx
      simp [allRest] at this
    have hgx_ne_k : g x ≠ k := fun h ↦ hx_ne_0 (hinv.injective (h.trans hg0.symm))
    have hgx_ne_0 : g x ≠ .v0 := fun h ↦ hx_ne_k (by rw [← hinv x, h, hg0])
    have hgx_all : g x ∈ allRest := by cases h : g x <;> simp [allRest, h] at hgx_ne_0 ⊢
    exact hnodup_all.mem_erase_iff.mpr ⟨hgx_ne_k, hgx_all⟩
  · intro x hx
    simp only [M12.setPair, M12.get_set]
    by_cases hxk : x = k
    · subst hxk; simp [← hg0, hinv .v0]
    · by_cases hx0 : x = .v0
      · subst hx0; simp [hk.symm, hg0]
      · exfalso
        have hx_all : x ∈ allRest := by cases x <;> simp [allRest] at hx0 ⊢
        exact hx (hnodup_all.mem_erase_iff.mpr ⟨hxk, hx_all⟩)

/-- Forward-checking backtracking search over ordered candidate buckets with structural fuel. -/
private def searchBuckets : Nat → List (List M12) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, cs :: rest =>
    cs.any fun c ↦
      let rest' := rest.map fun ds ↦ ds.filter (c.compat)
      rest'.all (fun ds ↦ !ds.isEmpty) && searchBuckets fuel rest'

private lemma searchBuckets_eq_true_of_valid :
    ∀ (n : Nat) (buckets : List (List M12)) (picks : List M12)
      (_ : buckets.length = n) (hlen : picks.length = buckets.length),
      (∀ i (hi : i < picks.length), picks[i] ∈ buckets[i]'(by omega)) →
      (∀ i j (hij : i < j) (hj : j < picks.length),
        (picks[i]'(by omega)).compat picks[j] = true) →
      searchBuckets n buckets = true
  | 0, [], [], _, _, _, _ => rfl
  | _ + 1, [], [], _, _, _, _ => rfl
  | _, _ :: _, [], _, hlen, _, _ => by simp at hlen
  | _, [], _ :: _, _, hlen, _, _ => by simp at hlen
  | 0, _ :: _, _ :: _, hn, _, _, _ => by simp at hn
  | fuel + 1, cs :: rest, c :: ps, hn, hlen, hmem, hcomp => by
    unfold searchBuckets
    rw [List.any_eq_true]
    refine ⟨c, hmem 0 (by simp), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro ds hds
      rw [List.mem_map] at hds
      obtain ⟨ds₀, hds₀, rfl⟩ := hds
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hds₀
      have hlen' : ps.length = rest.length := by simpa using hlen
      have hj_ps : j < ps.length := by omega
      have hps_mem : ps[j] ∈ rest[j].filter c.compat := by
        rw [List.mem_filter]
        have hm := hmem (j + 1) (by simp; omega)
        have hc := hcomp 0 (j + 1) (Nat.zero_lt_succ j) (by simp; omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm hc
        exact ⟨hm, hc⟩
      cases h : rest[j].filter c.compat with
      | nil => rw [h] at hps_mem; simp at hps_mem
      | cons _ _ => rfl
    · refine searchBuckets_eq_true_of_valid fuel (rest.map fun ds ↦ ds.filter c.compat) ps
        (by simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
            simp only [List.length_map]; exact hn)
        (by simpa using hlen) ?_ ?_
      · intro i hi
        simp only [List.getElem_map, List.mem_filter]
        have hm := hmem (i + 1) (by simp; omega)
        have hc := hcomp 0 (i + 1) (Nat.zero_lt_succ i) (by simp; omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm hc
        exact ⟨hm, hc⟩
      · intro i j hij hj
        have hc := hcomp (i + 1) (j + 1) (by omega) (by simp; omega)
        simp only [List.getElem_cons_succ] at hc
        exact hc

private def cand4 : List M12 := open V12 in [
  ⟨v4,v3,v8,v1,v0,v9,v10,v11,v2,v5,v6,v7⟩, ⟨v4,v5,v11,v6,v0,v1,v3,v9,v10,v7,v8,v2⟩,
  ⟨v4,v5,v6,v8,v0,v1,v2,v10,v3,v11,v7,v9⟩, ⟨v4,v5,v6,v9,v0,v1,v2,v11,v10,v3,v8,v7⟩,
  ⟨v4,v5,v6,v9,v0,v1,v2,v10,v11,v3,v7,v8⟩, ⟨v4,v5,v6,v10,v0,v1,v2,v9,v11,v7,v3,v8⟩,
  ⟨v4,v5,v7,v11,v0,v1,v9,v2,v10,v6,v8,v3⟩, ⟨v4,v5,v9,v11,v0,v1,v8,v10,v6,v2,v7,v3⟩,
  ⟨v4,v5,v8,v11,v0,v1,v9,v10,v2,v6,v7,v3⟩, ⟨v4,v5,v8,v11,v0,v1,v10,v9,v2,v7,v6,v3⟩,
  ⟨v4,v6,v5,v7,v0,v2,v1,v3,v10,v11,v8,v9⟩, ⟨v4,v6,v10,v11,v0,v8,v1,v9,v5,v7,v2,v3⟩,
  ⟨v4,v7,v10,v11,v0,v9,v8,v1,v6,v5,v2,v3⟩, ⟨v4,v7,v10,v11,v0,v8,v9,v1,v5,v6,v2,v3⟩,
  ⟨v4,v7,v8,v9,v0,v11,v10,v1,v2,v3,v6,v5⟩, ⟨v4,v7,v8,v9,v0,v10,v11,v1,v2,v3,v5,v6⟩,
  ⟨v4,v8,v10,v11,v0,v7,v9,v5,v1,v6,v2,v3⟩, ⟨v4,v8,v7,v6,v0,v10,v3,v2,v1,v11,v5,v9⟩,
  ⟨v4,v9,v11,v10,v0,v7,v8,v5,v6,v1,v3,v2⟩, ⟨v4,v10,v5,v11,v0,v2,v8,v9,v6,v7,v1,v3⟩,
  ⟨v4,v10,v9,v8,v0,v7,v11,v5,v3,v2,v1,v6⟩]
private lemma candsFor_v4 : candsFor .v4 = cand4 := by decide

private def cand5 : List M12 := open V12 in [
  ⟨v5,v3,v9,v1,v8,v0,v10,v11,v4,v2,v6,v7⟩, ⟨v5,v4,v8,v6,v1,v0,v3,v10,v2,v11,v7,v9⟩,
  ⟨v5,v4,v9,v6,v1,v0,v3,v11,v10,v2,v8,v7⟩, ⟨v5,v4,v9,v6,v1,v0,v3,v10,v11,v2,v7,v8⟩,
  ⟨v5,v4,v10,v6,v1,v0,v3,v9,v11,v7,v2,v8⟩, ⟨v5,v4,v11,v7,v1,v0,v9,v3,v10,v6,v8,v2⟩,
  ⟨v5,v4,v11,v8,v1,v0,v10,v9,v3,v7,v6,v2⟩, ⟨v5,v4,v11,v8,v1,v0,v9,v10,v3,v6,v7,v2⟩,
  ⟨v5,v4,v11,v9,v1,v0,v8,v10,v6,v3,v7,v2⟩, ⟨v5,v4,v6,v11,v1,v0,v2,v9,v10,v7,v8,v3⟩,
  ⟨v5,v7,v4,v6,v2,v0,v3,v1,v10,v11,v8,v9⟩, ⟨v5,v7,v8,v9,v10,v0,v11,v1,v2,v3,v4,v6⟩,
  ⟨v5,v8,v6,v7,v10,v0,v2,v3,v1,v11,v4,v9⟩, ⟨v5,v9,v10,v11,v7,v0,v8,v4,v6,v1,v2,v3⟩,
  ⟨v5,v9,v7,v6,v10,v0,v3,v2,v11,v1,v4,v8⟩, ⟨v5,v10,v7,v6,v9,v0,v3,v2,v11,v4,v1,v8⟩,
  ⟨v5,v10,v9,v8,v7,v0,v11,v4,v3,v2,v1,v6⟩, ⟨v5,v10,v9,v8,v6,v0,v4,v11,v3,v2,v1,v7⟩,
  ⟨v5,v10,v7,v6,v8,v0,v3,v2,v4,v11,v1,v9⟩, ⟨v5,v11,v7,v6,v9,v0,v3,v2,v10,v4,v8,v1⟩,
  ⟨v5,v11,v4,v10,v2,v0,v8,v9,v6,v7,v3,v1⟩]
private lemma candsFor_v5 : candsFor .v5 = cand5 := by decide

private def cand6 : List M12 := open V12 in [
  ⟨v6,v3,v10,v1,v8,v9,v0,v11,v4,v5,v2,v7⟩, ⟨v6,v4,v7,v5,v1,v3,v0,v2,v10,v11,v8,v9⟩,
  ⟨v6,v4,v11,v10,v1,v8,v0,v9,v5,v7,v3,v2⟩, ⟨v6,v7,v10,v5,v8,v3,v0,v1,v4,v11,v2,v9⟩,
  ⟨v6,v7,v11,v5,v9,v3,v0,v1,v10,v4,v8,v2⟩, ⟨v6,v7,v10,v5,v9,v3,v0,v1,v11,v4,v2,v8⟩,
  ⟨v6,v7,v9,v5,v10,v3,v0,v1,v11,v2,v4,v8⟩, ⟨v6,v7,v5,v8,v10,v2,v0,v1,v3,v11,v4,v9⟩,
  ⟨v6,v7,v8,v11,v10,v9,v0,v1,v2,v5,v4,v3⟩, ⟨v6,v7,v8,v11,v9,v10,v0,v1,v2,v4,v5,v3⟩,
  ⟨v6,v7,v8,v4,v3,v10,v0,v1,v2,v11,v5,v9⟩, ⟨v6,v7,v8,v10,v9,v11,v0,v1,v2,v4,v3,v5⟩,
  ⟨v6,v8,v7,v9,v10,v11,v0,v2,v1,v3,v4,v5⟩, ⟨v6,v8,v4,v5,v2,v3,v0,v10,v1,v11,v7,v9⟩,
  ⟨v6,v9,v10,v11,v7,v8,v0,v4,v5,v1,v2,v3⟩, ⟨v6,v9,v10,v11,v8,v7,v0,v5,v4,v1,v2,v3⟩,
  ⟨v6,v9,v4,v5,v2,v3,v0,v11,v10,v1,v8,v7⟩, ⟨v6,v9,v4,v5,v2,v3,v0,v10,v11,v1,v7,v8⟩,
  ⟨v6,v10,v4,v5,v2,v3,v0,v9,v11,v7,v1,v8⟩, ⟨v6,v10,v9,v8,v7,v11,v0,v4,v3,v2,v1,v5⟩,
  ⟨v6,v11,v5,v4,v3,v2,v0,v9,v10,v7,v8,v1⟩]
private lemma candsFor_v6 : candsFor .v6 = cand6 := by decide

private def cand7 : List M12 := open V12 in [
  ⟨v7,v3,v11,v1,v8,v9,v10,v0,v4,v5,v6,v2⟩, ⟨v7,v4,v9,v8,v1,v11,v10,v0,v3,v2,v6,v5⟩,
  ⟨v7,v4,v9,v8,v1,v10,v11,v0,v3,v2,v5,v6⟩, ⟨v7,v4,v11,v10,v1,v8,v9,v0,v5,v6,v3,v2⟩,
  ⟨v7,v4,v11,v10,v1,v9,v8,v0,v6,v5,v3,v2⟩, ⟨v7,v5,v6,v4,v3,v1,v2,v0,v10,v11,v8,v9⟩,
  ⟨v7,v5,v9,v8,v10,v1,v11,v0,v3,v2,v4,v6⟩, ⟨v7,v6,v8,v5,v10,v3,v1,v0,v2,v11,v4,v9⟩,
  ⟨v7,v6,v5,v9,v10,v2,v1,v0,v11,v3,v4,v8⟩, ⟨v7,v6,v5,v10,v9,v2,v1,v0,v11,v4,v3,v8⟩,
  ⟨v7,v6,v5,v10,v8,v2,v1,v0,v4,v11,v3,v9⟩, ⟨v7,v6,v5,v11,v9,v2,v1,v0,v10,v4,v8,v3⟩,
  ⟨v7,v6,v11,v8,v10,v9,v1,v0,v3,v5,v4,v2⟩, ⟨v7,v6,v11,v8,v9,v10,v1,v0,v3,v4,v5,v2⟩,
  ⟨v7,v6,v4,v8,v2,v10,v1,v0,v3,v11,v5,v9⟩, ⟨v7,v6,v10,v8,v9,v11,v1,v0,v3,v4,v2,v5⟩,
  ⟨v7,v9,v10,v11,v6,v8,v4,v0,v5,v1,v2,v3⟩, ⟨v7,v9,v6,v8,v10,v11,v2,v0,v3,v1,v4,v5⟩,
  ⟨v7,v10,v8,v9,v6,v11,v4,v0,v2,v3,v1,v5⟩, ⟨v7,v11,v4,v5,v2,v3,v9,v0,v10,v6,v8,v1⟩,
  ⟨v7,v11,v9,v8,v6,v10,v4,v0,v3,v2,v5,v1⟩]
private lemma candsFor_v7 : candsFor .v7 = cand7 := by decide

private def cand8 : List M12 := open V12 in [
  ⟨v8,v3,v4,v1,v2,v9,v10,v11,v0,v5,v6,v7⟩, ⟨v8,v4,v6,v7,v1,v10,v2,v3,v0,v11,v5,v9⟩,
  ⟨v8,v4,v11,v10,v1,v7,v9,v5,v0,v6,v3,v2⟩, ⟨v8,v5,v7,v6,v10,v1,v3,v2,v0,v11,v4,v9⟩,
  ⟨v8,v6,v5,v4,v3,v2,v1,v10,v0,v11,v7,v9⟩, ⟨v8,v6,v9,v7,v10,v11,v1,v3,v0,v2,v4,v5⟩,
  ⟨v8,v9,v10,v4,v3,v7,v11,v5,v0,v1,v2,v6⟩, ⟨v8,v9,v10,v5,v7,v3,v11,v4,v0,v1,v2,v6⟩,
  ⟨v8,v9,v10,v6,v7,v11,v3,v4,v0,v1,v2,v5⟩, ⟨v8,v9,v11,v7,v6,v10,v4,v3,v0,v1,v5,v2⟩,
  ⟨v8,v9,v4,v7,v2,v11,v10,v3,v0,v1,v6,v5⟩, ⟨v8,v9,v4,v7,v2,v10,v11,v3,v0,v1,v5,v6⟩,
  ⟨v8,v9,v5,v7,v10,v2,v11,v3,v0,v1,v4,v6⟩, ⟨v8,v9,v7,v10,v6,v11,v4,v2,v0,v1,v3,v5⟩,
  ⟨v8,v9,v10,v5,v6,v3,v4,v11,v0,v1,v2,v7⟩, ⟨v8,v10,v6,v7,v9,v11,v2,v3,v0,v4,v1,v5⟩,
  ⟨v8,v10,v9,v11,v6,v7,v4,v5,v0,v2,v1,v3⟩, ⟨v8,v11,v4,v5,v2,v3,v9,v10,v0,v6,v7,v1⟩,
  ⟨v8,v11,v4,v5,v2,v3,v10,v9,v0,v7,v6,v1⟩, ⟨v8,v11,v6,v7,v9,v10,v2,v3,v0,v4,v5,v1⟩,
  ⟨v8,v11,v6,v7,v10,v9,v2,v3,v0,v5,v4,v1⟩]
private lemma candsFor_v8 : candsFor .v8 = cand8 := by decide

private def cand9 : List M12 := open V12 in [
  ⟨v9,v3,v5,v1,v8,v2,v10,v11,v4,v0,v6,v7⟩, ⟨v9,v4,v10,v11,v1,v7,v8,v5,v6,v0,v2,v3⟩,
  ⟨v9,v5,v11,v10,v7,v1,v8,v4,v6,v0,v3,v2⟩, ⟨v9,v5,v6,v7,v10,v1,v2,v3,v11,v0,v4,v8⟩,
  ⟨v9,v6,v5,v4,v3,v2,v1,v10,v11,v0,v7,v8⟩, ⟨v9,v6,v5,v4,v3,v2,v1,v11,v10,v0,v8,v7⟩,
  ⟨v9,v6,v11,v10,v8,v7,v1,v5,v4,v0,v3,v2⟩, ⟨v9,v6,v11,v10,v7,v8,v1,v4,v5,v0,v3,v2⟩,
  ⟨v9,v7,v11,v10,v6,v8,v4,v1,v5,v0,v3,v2⟩, ⟨v9,v7,v8,v6,v10,v11,v3,v1,v2,v0,v4,v5⟩,
  ⟨v9,v8,v4,v10,v2,v7,v11,v5,v1,v0,v3,v6⟩, ⟨v9,v8,v5,v10,v7,v2,v11,v4,v1,v0,v3,v6⟩,
  ⟨v9,v8,v6,v10,v7,v11,v2,v4,v1,v0,v3,v5⟩, ⟨v9,v8,v10,v7,v6,v11,v4,v3,v1,v0,v2,v5⟩,
  ⟨v9,v8,v7,v4,v3,v10,v11,v2,v1,v0,v5,v6⟩, ⟨v9,v8,v7,v4,v3,v11,v10,v2,v1,v0,v6,v5⟩,
  ⟨v9,v8,v7,v5,v10,v3,v11,v2,v1,v0,v4,v6⟩, ⟨v9,v8,v7,v11,v6,v10,v4,v2,v1,v0,v5,v3⟩,
  ⟨v9,v8,v5,v10,v6,v2,v4,v11,v1,v0,v3,v7⟩, ⟨v9,v11,v4,v5,v2,v3,v8,v10,v6,v0,v7,v1⟩,
  ⟨v9,v11,v8,v10,v6,v7,v4,v5,v2,v0,v3,v1⟩]
private lemma candsFor_v9 : candsFor .v9 = cand9 := by decide

private def cand10 : List M12 := open V12 in [
  ⟨v10,v3,v6,v1,v8,v9,v2,v11,v4,v5,v0,v7⟩, ⟨v10,v4,v11,v5,v1,v3,v8,v9,v6,v7,v0,v2⟩,
  ⟨v10,v4,v8,v9,v1,v7,v11,v5,v2,v3,v0,v6⟩, ⟨v10,v5,v8,v9,v6,v1,v4,v11,v2,v3,v0,v7⟩,
  ⟨v10,v5,v8,v9,v7,v1,v11,v4,v2,v3,v0,v6⟩, ⟨v10,v5,v6,v7,v8,v1,v2,v3,v4,v11,v0,v9⟩,
  ⟨v10,v5,v6,v7,v9,v1,v2,v3,v11,v4,v0,v8⟩, ⟨v10,v6,v5,v4,v3,v2,v1,v9,v11,v7,v0,v8⟩,
  ⟨v10,v6,v8,v9,v7,v11,v1,v4,v2,v3,v0,v5⟩, ⟨v10,v7,v9,v8,v6,v11,v4,v1,v3,v2,v0,v5⟩,
  ⟨v10,v8,v11,v9,v6,v7,v4,v5,v1,v3,v0,v2⟩, ⟨v10,v8,v7,v6,v9,v11,v3,v2,v1,v4,v0,v5⟩,
  ⟨v10,v11,v4,v6,v2,v8,v3,v9,v5,v7,v0,v1⟩, ⟨v10,v11,v4,v8,v2,v7,v9,v5,v3,v6,v0,v1⟩,
  ⟨v10,v11,v4,v7,v2,v8,v9,v3,v5,v6,v0,v1⟩, ⟨v10,v11,v4,v7,v2,v9,v8,v3,v6,v5,v0,v1⟩,
  ⟨v10,v11,v7,v9,v6,v8,v4,v2,v5,v3,v0,v1⟩, ⟨v10,v11,v5,v9,v7,v2,v8,v4,v6,v3,v0,v1⟩,
  ⟨v10,v11,v6,v9,v7,v8,v2,v4,v5,v3,v0,v1⟩, ⟨v10,v11,v6,v9,v8,v7,v2,v5,v4,v3,v0,v1⟩,
  ⟨v10,v11,v9,v4,v3,v7,v8,v5,v6,v2,v0,v1⟩]
private lemma candsFor_v10 : candsFor .v10 = cand10 := by decide

private def cand11 : List M12 := open V12 in [
  ⟨v11,v3,v7,v1,v8,v9,v10,v2,v4,v5,v6,v0⟩, ⟨v11,v5,v10,v4,v3,v1,v8,v9,v6,v7,v2,v0⟩,
  ⟨v11,v5,v6,v7,v9,v1,v2,v3,v10,v4,v8,v0⟩, ⟨v11,v6,v4,v5,v2,v3,v1,v9,v10,v7,v8,v0⟩,
  ⟨v11,v7,v8,v9,v6,v10,v4,v1,v2,v3,v5,v0⟩, ⟨v11,v7,v5,v4,v3,v2,v9,v1,v10,v6,v8,v0⟩,
  ⟨v11,v8,v7,v6,v10,v9,v3,v2,v1,v5,v4,v0⟩, ⟨v11,v8,v7,v6,v9,v10,v3,v2,v1,v4,v5,v0⟩,
  ⟨v11,v8,v5,v4,v3,v2,v10,v9,v1,v7,v6,v0⟩, ⟨v11,v8,v5,v4,v3,v2,v9,v10,v1,v6,v7,v0⟩,
  ⟨v11,v9,v5,v4,v3,v2,v8,v10,v6,v1,v7,v0⟩, ⟨v11,v9,v10,v8,v6,v7,v4,v5,v3,v1,v2,v0⟩,
  ⟨v11,v10,v6,v4,v3,v8,v2,v9,v5,v7,v1,v0⟩, ⟨v11,v10,v8,v4,v3,v7,v9,v5,v2,v6,v1,v0⟩,
  ⟨v11,v10,v7,v4,v3,v8,v9,v2,v5,v6,v1,v0⟩, ⟨v11,v10,v7,v4,v3,v9,v8,v2,v6,v5,v1,v0⟩,
  ⟨v11,v10,v4,v9,v2,v7,v8,v5,v6,v3,v1,v0⟩, ⟨v11,v10,v9,v5,v7,v3,v8,v4,v6,v2,v1,v0⟩,
  ⟨v11,v10,v9,v6,v8,v7,v3,v5,v4,v2,v1,v0⟩, ⟨v11,v10,v9,v6,v7,v8,v3,v4,v5,v2,v1,v0⟩,
  ⟨v11,v10,v9,v7,v6,v8,v4,v3,v5,v2,v1,v0⟩]
private lemma candsFor_v11 : candsFor .v11 = cand11 := by decide

/-- Pure kernel verification that no `8`-tuple of pairwise `(1, C₄)`-compatible `1`-factors for
partners `v4..v11` of `v0` extends `(f0M, f1M)`. -/
private lemma k12_search_eq_false :
    searchBuckets 8 ([V12.v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11].map candsFor) = false := by
  simp only [List.map_cons, List.map_nil, candsFor_v4, candsFor_v5, candsFor_v6, candsFor_v7,
    candsFor_v8, candsFor_v9, candsFor_v10, candsFor_v11]
  decide

/-! #### Graph-theoretic normalization of any `(1, C₄)` `1`-factorization of `K₁₂` -/

/-- For two fixed-point-free involutions `a, b`, `a` never fixes an iterate of `t = b ∘ a`. -/
private lemma involution_ne_iterate_comp {V : Type*} {a b : V → V}
    (ha : (⊤ : SimpleGraph V).IsOneFactor a) (hb : (⊤ : SimpleGraph V).IsOneFactor b) :
    ∀ (m : ℕ) (x : V), a ((b ∘ a)^[m] x) ≠ x := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x heq
    match m with
    | 0 => exact ha.ne x heq
    | 1 =>
      simp only [Function.iterate_one, Function.comp_apply] at heq
      have h1 : b (a x) = a x := by
        calc b (a x) = a (a (b (a x))) := (ha.1 _).symm
          _ = a x := congrArg a heq
      exact hb.ne (a x) h1
    | m + 2 =>
      have h1 : b (a ((b ∘ a)^[m + 1] x)) = a x := by
        calc b (a ((b ∘ a)^[m + 1] x)) = a (a ((b ∘ a)^[m + 2] x)) := by
              rw [Function.iterate_succ_apply' (b ∘ a) (m + 1) x, Function.comp_apply, ha.1]
          _ = a x := congrArg a heq
      have h2 : a ((b ∘ a)^[m] (b (a x))) = b (a x) := by
        calc a ((b ∘ a)^[m] (b (a x))) = a ((b ∘ a)^[m + 1] x) := by
              rw [Function.iterate_succ_apply (b ∘ a) m x, Function.comp_apply]
          _ = b (b (a ((b ∘ a)^[m + 1] x))) := (hb.1 _).symm
          _ = b (a x) := congrArg b h1
      exact ih m (by omega) (b (a x)) h2

/-- Any two disjoint `1`-factors on `Fin 12` whose union has `copyCount (cycleGraph 4) = 1`
conjugate simultaneously to `(f0M, f1M)`. -/
private lemma exists_perm_conjugating_pair_fin_twelve
    {a b : Fin 12 → Fin 12}
    (ha : (⊤ : SimpleGraph (Fin 12)).IsOneFactor a)
    (hb : (⊤ : SimpleGraph (Fin 12)).IsOneFactor b)
    (hdisj : ∀ x, a x ≠ b x)
    (hcnt : (ha.toSimpleGraph ⊔ hb.toSimpleGraph).copyCount (cycleGraph 4) = 1) :
    ∃ π : V12 ≃ Fin 12,
      (∀ v, π.symm (a (π v)) = f0M.get v) ∧
      (∀ v, π.symm (b (π v)) = f1M.get v) := by
  classical
  obtain ⟨u₀, hu₀, huniq⟩ := (copyCount_sup_cycleGraph_four_eq_one_iff ha hb).mp hcnt
  let O₄ : Set (Fin 12) := {u₀, a u₀, b (a u₀), a (b (a u₀))}
  have hO₄_card : O₄.ncard = 4 := (isAltFourCycle_orbit_mem ha hb hu₀).2.2.2
  have ha_O₄ : ∀ x ∈ O₄, a x ∈ O₄ := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · rw [ha.1]; exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [ha.1]; exact Or.inr (Or.inr (Or.inl rfl))
  have hbu₀ : b u₀ = a (b (a u₀)) := by
    calc b u₀ = b (b (a (b (a u₀)))) := by rw [(isAltFourCycle_iff.mp hu₀).2]
      _ = a (b (a u₀)) := hb.1 _
  have hb_O₄ : ∀ x ∈ O₄, b x ∈ O₄ := by
    rintro x (rfl | rfl | rfl | rfl)
    · rw [hbu₀]; exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hb.1]; exact Or.inr (Or.inl rfl)
    · rw [(isAltFourCycle_iff.mp hu₀).2]; exact Or.inl rfl
  have ha_compl : ∀ x, x ∉ O₄ → a x ∉ O₄ := fun x hx hax ↦ hx (ha.1 x ▸ ha_O₄ (a x) hax)
  have hb_compl : ∀ x, x ∉ O₄ → b x ∉ O₄ := fun x hx hbx ↦ hx (hb.1 x ▸ hb_O₄ (b x) hbx)
  have hcompl_ne : (Set.univ \ O₄).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [Set.ncard_sdiff (Set.subset_univ O₄) (Set.toFinite _), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, hO₄_card]
    decide
  obtain ⟨w₀, _, hw₀_not⟩ := hcompl_ne
  let t : Fin 12 → Fin 12 := b ∘ a
  have ht_inj : Function.Injective t := hb.1.injective.comp ha.1.injective
  have ht_compl : ∀ n, t^[n] w₀ ∉ O₄ := by
    intro n; induction n with
    | zero => exact hw₀_not
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hb_compl _ (ha_compl _ ih)
  have ht1_ne : ∀ x, x ∉ O₄ → t x ≠ x := fun x _ h ↦
    hdisj x (by calc a x = b (b (a x)) := (hb.1 _).symm
      _ = b x := congrArg b h)
  have ht2_ne : ∀ x, x ∉ O₄ → t^[2] x ≠ x := fun x hx h ↦
    hx (huniq x (isAltFourCycle_iff.mpr ⟨hdisj x, h⟩))
  have ht3_ne : ∀ x, x ∉ O₄ → t^[3] x ≠ x := by
    intro x hx h3
    let C₆ : Set (Fin 12) := {x, a x, t x, a (t x), t^[2] x, a (t^[2] x)}
    have hC₆_disj : Disjoint O₄ C₆ := by
      rw [Set.disjoint_right]
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hx
      · exact ha_compl x hx
      · exact hb_compl _ (ha_compl x hx)
      · exact ha_compl _ (hb_compl _ (ha_compl x hx))
      · exact hb_compl _ (ha_compl _ (hb_compl _ (ha_compl x hx)))
      · exact ha_compl _ (hb_compl _ (ha_compl _ (hb_compl _ (ha_compl x hx))))
    have ha_C₆ : ∀ y ∈ C₆, a y ∈ C₆ := by
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · rw [ha.1]; exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [ha.1]; exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rw [ha.1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hb_x : b x = a (t^[2] x) := by
      have h3' : b (a (t^[2] x)) = x := by
        simpa [Function.iterate_succ_apply', t] using h3
      calc b x = b (b (a (t^[2] x))) := by rw [h3']
        _ = a (t^[2] x) := hb.1 _
    have hb_C₆ : ∀ y ∈ C₆, b y ∈ C₆ := by
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [hb_x]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · change b (b (a x)) ∈ C₆; rw [hb.1]; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · change b (b (a (t x))) ∈ C₆; rw [hb.1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hba : b (a (t^[2] x)) = x := by
          simpa [Function.iterate_succ_apply', t] using h3
        rw [hba]; exact Or.inl rfl
    have ha_ne_t : ∀ i j : Fin 3, a (t^[i.1] x) ≠ t^[j.1] x := by
      intro i j hij
      rcases le_total i.1 j.1 with hle | hle
      · have hmul : a (t^[j.1 - i.1] (t^[i.1] x)) = t^[i.1] x := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, ← hij, ha.1]
        exact involution_ne_iterate_comp ha hb (j.1 - i.1) (t^[i.1] x) hmul
      · have hmul : a (t^[i.1 - j.1] (t^[j.1] x)) = t^[j.1] x := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hij]
        exact involution_ne_iterate_comp ha hb (i.1 - j.1) (t^[j.1] x) hmul
    have hC₆_card : C₆.ncard = 6 := by
      let f6 : Fin 6 → Fin 12
        | 0 => x | 1 => a x | 2 => t x | 3 => a (t x) | 4 => t^[2] x | 5 => a (t^[2] x)
      have hf6_inj : Function.Injective f6 := by
        intro i j hij
        have ht01 : x ≠ t x := (ht1_ne x hx).symm
        have ht02 : x ≠ t^[2] x := (ht2_ne x hx).symm
        have ht12 : t x ≠ t^[2] x := fun h ↦ ht1_ne (t x) (hb_compl _ (ha_compl x hx)) h.symm
        fin_cases i <;> fin_cases j <;> simp only [f6] at hij
        all_goals first
          | rfl
          | exact absurd hij ht01 | exact absurd hij ht01.symm
          | exact absurd hij ht02 | exact absurd hij ht02.symm
          | exact absurd hij ht12 | exact absurd hij ht12.symm
          | exact absurd (ha.1.injective hij) ht01 | exact absurd (ha.1.injective hij) ht01.symm
          | exact absurd (ha.1.injective hij) ht02 | exact absurd (ha.1.injective hij) ht02.symm
          | exact absurd (ha.1.injective hij) ht12 | exact absurd (ha.1.injective hij) ht12.symm
          | exact absurd hij (ha_ne_t 0 0) | exact absurd hij.symm (ha_ne_t 0 0)
          | exact absurd hij (ha_ne_t 0 1) | exact absurd hij.symm (ha_ne_t 0 1)
          | exact absurd hij (ha_ne_t 0 2) | exact absurd hij.symm (ha_ne_t 0 2)
          | exact absurd hij (ha_ne_t 1 0) | exact absurd hij.symm (ha_ne_t 1 0)
          | exact absurd hij (ha_ne_t 1 1) | exact absurd hij.symm (ha_ne_t 1 1)
          | exact absurd hij (ha_ne_t 1 2) | exact absurd hij.symm (ha_ne_t 1 2)
          | exact absurd hij (ha_ne_t 2 0) | exact absurd hij.symm (ha_ne_t 2 0)
          | exact absurd hij (ha_ne_t 2 1) | exact absurd hij.symm (ha_ne_t 2 1)
          | exact absurd hij (ha_ne_t 2 2) | exact absurd hij.symm (ha_ne_t 2 2)
      have hrange : C₆ = Set.range f6 := by
        ext y; simp only [C₆, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
        · rintro ⟨k, rfl⟩
          fin_cases k <;> simp [f6]
      rw [hrange, Set.ncard_range_of_injective hf6_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    let R : Set (Fin 12) := Set.univ \ (O₄ ∪ C₆)
    have hR_card : R.ncard = 2 := by
      rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin,
        Set.ncard_union_eq hC₆_disj (Set.toFinite _) (Set.toFinite _), hO₄_card, hC₆_card]
    obtain ⟨z, hz⟩ : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hz_not : z ∉ O₄ ∪ C₆ := hz.2
    have haz_R : a z ∈ R := ⟨trivial, fun h ↦ hz_not (by
      rcases h with h1 | h2
      · exact Or.inl (ha.1 z ▸ ha_O₄ (a z) h1)
      · exact Or.inr (ha.1 z ▸ ha_C₆ (a z) h2))⟩
    have hbz_R : b z ∈ R := ⟨trivial, fun h ↦ hz_not (by
      rcases h with h1 | h2
      · exact Or.inl (hb.1 z ▸ hb_O₄ (b z) h1)
      · exact Or.inr (hb.1 z ▸ hb_C₆ (b z) h2))⟩
    have hpair_sub : ({z, a z} : Set (Fin 12)) ⊆ R := by
      rintro y (rfl | rfl) <;> assumption
    have hpair_card : ({z, a z} : Set (Fin 12)).ncard = 2 :=
      Set.ncard_pair (ha.ne z).symm
    have hR_eq : ({z, a z} : Set (Fin 12)) = R :=
      Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hpair_card, hR_card]) (Set.toFinite _)
    have hbz_in : b z ∈ ({z, a z} : Set (Fin 12)) := hR_eq ▸ hbz_R
    rcases hbz_in with hbz0 | hbz1
    · exact hb.ne z hbz0
    · exact hdisj z hbz1.symm
  let fn : V12 → Fin 12
    | .v0 => u₀ | .v1 => a u₀ | .v2 => b (a u₀) | .v3 => a (b (a u₀))
    | .v4 => w₀ | .v5 => a w₀ | .v6 => t w₀ | .v7 => a (t w₀)
    | .v8 => t^[2] w₀ | .v9 => a (t^[2] w₀) | .v10 => t^[3] w₀ | .v11 => a (t^[3] w₀)
  have hO₄_distinct : u₀ ≠ a u₀ ∧ u₀ ≠ b (a u₀) ∧ u₀ ≠ a (b (a u₀)) ∧
      a u₀ ≠ b (a u₀) ∧ a u₀ ≠ a (b (a u₀)) ∧ b (a u₀) ≠ a (b (a u₀)) := by
    let f4 := mkAltFourCopy ha hb le_sup_left le_sup_right hu₀
    have h0 : f4 0 = u₀ := mkAltFourCopy_zero ha hb le_sup_left le_sup_right hu₀
    have h1 : f4 1 = a u₀ := mkAltFourCopy_one ha hb le_sup_left le_sup_right hu₀
    have h2 : f4 2 = b (a u₀) := mkAltFourCopy_two ha hb le_sup_left le_sup_right hu₀
    have h3 : f4 3 = a (b (a u₀)) := mkAltFourCopy_three ha hb le_sup_left le_sup_right hu₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h1, ← h0]; exact f4.injective.ne (by decide)
    · rw [← h2, ← h0]; exact f4.injective.ne (by decide)
    · rw [← h3, ← h0]; exact f4.injective.ne (by decide)
    · rw [← h2, ← h1]; exact f4.injective.ne (by decide)
    · rw [← h3, ← h1]; exact f4.injective.ne (by decide)
    · rw [← h3, ← h2]; exact f4.injective.ne (by decide)
  have hfn_O₄ : ∀ v : V12, fn v ∈ O₄ ↔ v = .v0 ∨ v = .v1 ∨ v = .v2 ∨ v = .v3 := by
    intro v
    cases v
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ Or.inr (Or.inl rfl)⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)), fun _ ↦ Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨fun h ↦ (ht_compl 0 h).elim, by simp⟩
    · exact ⟨fun h ↦ (ha_compl _ (ht_compl 0) h).elim, by simp⟩
    · exact ⟨fun h ↦ (ht_compl 1 h).elim, by simp⟩
    · exact ⟨fun h ↦ (ha_compl _ (ht_compl 1) h).elim, by simp⟩
    · exact ⟨fun h ↦ (ht_compl 2 h).elim, by simp⟩
    · exact ⟨fun h ↦ (ha_compl _ (ht_compl 2) h).elim, by simp⟩
    · exact ⟨fun h ↦ (ht_compl 3 h).elim, by simp⟩
    · exact ⟨fun h ↦ (ha_compl _ (ht_compl 3) h).elim, by simp⟩
  have ha_ne_t4 : ∀ i j : Fin 4, a (t^[i.1] w₀) ≠ t^[j.1] w₀ := by
    intro i j hij
    rcases le_total i.1 j.1 with hle | hle
    · have hmul : a (t^[j.1 - i.1] (t^[i.1] w₀)) = t^[i.1] w₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, ← hij, ha.1]
      exact involution_ne_iterate_comp ha hb (j.1 - i.1) (t^[i.1] w₀) hmul
    · have hmul : a (t^[i.1 - j.1] (t^[j.1] w₀)) = t^[j.1] w₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hij]
      exact involution_ne_iterate_comp ha hb (i.1 - j.1) (t^[j.1] w₀) hmul
  have ht_ne4 : ∀ i j : Fin 4, i < j → t^[i.1] w₀ ≠ t^[j.1] w₀ := by
    intro i j hij heq
    have hdiff : t^[j.1 - i.1] (t^[i.1] w₀) = t^[i.1] w₀ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij), heq]
    have hnot := ht_compl i.1
    have hlt : j.1 - i.1 = 1 ∨ j.1 - i.1 = 2 ∨ j.1 - i.1 = 3 := by omega
    rcases hlt with h1 | h2 | h3
    · rw [h1] at hdiff; exact ht1_ne _ hnot hdiff
    · rw [h2] at hdiff; exact ht2_ne _ hnot hdiff
    · rw [h3] at hdiff; exact ht3_ne _ hnot hdiff
  have hfn_inj : Function.Injective fn := by
    intro x y hxy
    by_cases hx : fn x ∈ O₄
    · have hy : fn y ∈ O₄ := hxy ▸ hx
      rcases (hfn_O₄ x).mp hx with rfl | rfl | rfl | rfl <;>
        rcases (hfn_O₄ y).mp hy with rfl | rfl | rfl | rfl <;>
        dsimp only [fn] at hxy
      all_goals first
        | rfl
        | exact absurd hxy hO₄_distinct.1
        | exact absurd hxy.symm hO₄_distinct.1
        | exact absurd hxy hO₄_distinct.2.1
        | exact absurd hxy.symm hO₄_distinct.2.1
        | exact absurd hxy hO₄_distinct.2.2.1
        | exact absurd hxy.symm hO₄_distinct.2.2.1
        | exact absurd hxy hO₄_distinct.2.2.2.1
        | exact absurd hxy.symm hO₄_distinct.2.2.2.1
        | exact absurd hxy hO₄_distinct.2.2.2.2.1
        | exact absurd hxy.symm hO₄_distinct.2.2.2.2.1
        | exact absurd hxy hO₄_distinct.2.2.2.2.2
        | exact absurd hxy.symm hO₄_distinct.2.2.2.2.2
    · have hy : fn y ∉ O₄ := fun h ↦ hx (hxy.symm ▸ h)
      let idx : V12 → Fin 4
        | .v4 | .v5 => 0 | .v6 | .v7 => 1 | .v8 | .v9 => 2 | .v10 | .v11 => 3 | _ => 0
      let par : V12 → Bool
        | .v5 | .v7 | .v9 | .v11 => true | _ => false
      have hrep : ∀ v, fn v ∉ O₄ →
          fn v = if par v then a (t^[(idx v).1] w₀) else t^[(idx v).1] w₀ := by
        intro v hv
        cases v
        · exact absurd ((hfn_O₄ .v0).mpr (Or.inl rfl)) hv
        · exact absurd ((hfn_O₄ .v1).mpr (Or.inr (Or.inl rfl))) hv
        · exact absurd ((hfn_O₄ .v2).mpr (Or.inr (Or.inr (Or.inl rfl)))) hv
        · exact absurd ((hfn_O₄ .v3).mpr (Or.inr (Or.inr (Or.inr rfl)))) hv
        all_goals rfl
      let ofIdxPar : Fin 4 → Bool → V12
        | 0, false => .v4 | 0, true => .v5
        | 1, false => .v6 | 1, true => .v7
        | 2, false => .v8 | 2, true => .v9
        | 3, false => .v10 | 3, true => .v11
      have hof : ∀ v : V12,
          (v ≠ .v0 ∧ v ≠ .v1 ∧ v ≠ .v2 ∧ v ≠ .v3) → ofIdxPar (idx v) (par v) = v := by
        intro v hv
        cases v
        · exact absurd rfl hv.1
        · exact absurd rfl hv.2.1
        · exact absurd rfl hv.2.2.1
        · exact absurd rfl hv.2.2.2
        all_goals rfl
      have hkey_dec : ∀ v w : V12,
          (v ≠ .v0 ∧ v ≠ .v1 ∧ v ≠ .v2 ∧ v ≠ .v3) →
          (w ≠ .v0 ∧ w ≠ .v1 ∧ w ≠ .v2 ∧ w ≠ .v3) →
          idx v = idx w → par v = par w → v = w := by
        intro v w hv hw hi hp
        rw [← hof v hv, ← hof w hw, hi, hp]
      have hkey : ∀ v w, fn v ∉ O₄ → fn w ∉ O₄ → idx v = idx w → par v = par w → v = w := by
        intro v w hv hw hi hp
        exact hkey_dec v w (by simpa [hfn_O₄] using hv) (by simpa [hfn_O₄] using hw) hi hp
      rw [hrep x hx, hrep y hy] at hxy
      cases hpx : par x <;> cases hpy : par y <;>
        simp only [hpx, hpy, Bool.false_eq_true, ↓reduceIte] at hxy
      · have hi : idx x = idx y := by
          rcases lt_trichotomy (idx x) (idx y) with hlt | heq | hgt
          · exact absurd hxy (ht_ne4 _ _ hlt)
          · exact heq
          · exact absurd hxy.symm (ht_ne4 _ _ hgt)
        exact hkey x y hx hy hi (hpx.trans hpy.symm)
      · exact absurd hxy.symm (ha_ne_t4 (idx y) (idx x))
      · exact absurd hxy (ha_ne_t4 (idx x) (idx y))
      · have hxy' := ha.1.injective hxy
        have hi : idx x = idx y := by
          rcases lt_trichotomy (idx x) (idx y) with hlt | heq | hgt
          · exact absurd hxy' (ht_ne4 _ _ hlt)
          · exact heq
          · exact absurd hxy'.symm (ht_ne4 _ _ hgt)
        exact hkey x y hx hy hi (hpx.trans hpy.symm)
  let _ : Fintype V12 := Fintype.ofEquiv (Fin 12) v12Equiv.symm
  have hbij : Function.Bijective fn :=
    (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, by
      rw [Fintype.card_congr v12Equiv]⟩
  let π : V12 ≃ Fin 12 := Equiv.ofBijective fn hbij
  have ht4 : t^[4] w₀ = w₀ := by
    obtain ⟨v, hv⟩ := π.surjective (t^[4] w₀)
    have hv_eq : fn v = t^[4] w₀ := hv
    have hnotO : t^[4] w₀ ∉ O₄ := ht_compl 4
    have ha_ne4 : ∀ j : Fin 4, a (t^[j.1] w₀) ≠ t^[4] w₀ := by
      intro j hj
      have hmul : a (t^[4 - j.1] (t^[j.1] w₀)) = t^[j.1] w₀ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : j.1 ≤ 4), ← hj, ha.1]
      exact involution_ne_iterate_comp ha hb (4 - j.1) (t^[j.1] w₀) hmul
    cases v
    · exact (hnotO (hv_eq ▸ Or.inl rfl)).elim
    · exact (hnotO (hv_eq ▸ Or.inr (Or.inl rfl))).elim
    · exact (hnotO (hv_eq ▸ Or.inr (Or.inr (Or.inl rfl)))).elim
    · exact (hnotO (hv_eq ▸ Or.inr (Or.inr (Or.inr rfl)))).elim
    · exact hv_eq.symm
    · exact (ha_ne4 0 hv_eq).elim
    · exact (ht3_ne (t w₀) (ht_compl 1) (by
        have h : t^[3] (t w₀) = t^[4] w₀ := by rw [← Function.iterate_succ_apply t 3 w₀]
        exact h.trans hv_eq.symm)).elim
    · exact (ha_ne4 1 hv_eq).elim
    · exact (ht2_ne (t^[2] w₀) (ht_compl 2) (by
        have h : t^[2] (t^[2] w₀) = t^[4] w₀ := by rw [← Function.iterate_add_apply]
        exact h.trans hv_eq.symm)).elim
    · exact (ha_ne4 2 hv_eq).elim
    · exact (ht1_ne (t^[3] w₀) (ht_compl 3) (by
        have h : t (t^[3] w₀) = t^[4] w₀ := by rw [← Function.iterate_succ_apply' t 3 w₀]
        exact h.trans hv_eq.symm)).elim
    · exact (ha_ne4 3 hv_eq).elim
  have hbw₀ : b w₀ = a (t^[3] w₀) := by
    calc b w₀ = b (t^[4] w₀) := by rw [ht4]
      _ = b (b (a (t^[3] w₀))) := by rw [Function.iterate_succ_apply' t 3 w₀]; rfl
      _ = a (t^[3] w₀) := hb.1 _
  have ha_inv : ∀ x, a (a x) = x := ha.1
  refine ⟨π, fun v ↦ π.injective ?_, fun v ↦ π.injective ?_⟩
  · rw [Equiv.apply_symm_apply]
    change a (fn v) = fn (f0M.get v)
    cases v <;> simp [fn, f0M, M12.get, ha_inv]
  · rw [Equiv.apply_symm_apply]
    change b (fn v) = fn (f1M.get v)
    cases v
    · exact hbu₀
    · rfl
    · exact hb.1 _
    · exact (isAltFourCycle_iff.mp hu₀).2
    · exact hbw₀
    · rfl
    · exact hb.1 _
    · rfl
    · exact hb.1 _
    · rfl
    · exact hb.1 _
    · simpa [fn, f1M, M12.get, Function.iterate_succ_apply', t] using ht4

/-- **Universal `K₁₂` obstruction**: no `(1, C₄)` `1`-factorization of the complete graph `K₁₂`
exists over any finite index type `I`. -/
theorem not_exists_isLCkOneFactorization_one_four_twelve :
    ¬ ∃ (I : Type _) (_ : Fintype I) (Ffac : I → SimpleGraph (Fin 12)),
      IsLCkOneFactorization (⊤ : SimpleGraph (Fin 12)) 1 4 Ffac := by
  classical
  rintro ⟨I, _, Ffac, hLC⟩
  have hK := hLC.2.2.1
  have hfac_exists : ∀ i : I, ∃ σ : Fin 12 → Fin 12,
      ∃ hσ : (⊤ : SimpleGraph (Fin 12)).IsOneFactor σ, hσ.toSimpleGraph = Ffac i :=
    fun i ↦ isKFactor_one_iff_exists_isOneFactor.mp (hK.isKFactor i)
  let σ : I → Fin 12 → Fin 12 := fun i ↦ (hfac_exists i).choose
  have hσ : ∀ i, (⊤ : SimpleGraph (Fin 12)).IsOneFactor (σ i) :=
    fun i ↦ (hfac_exists i).choose_spec.choose
  have hσ_eq : ∀ i, (hσ i).toSimpleGraph = Ffac i :=
    fun i ↦ (hfac_exists i).choose_spec.choose_spec
  have hdisj_σ : ∀ ⦃i j : I⦄, i ≠ j → ∀ x, σ i x ≠ σ j x := by
    intro i j hij x heq
    have hd := hK.pairwise_disjoint hij
    have hadj_i : (Ffac i).Adj x (σ i x) := by rw [← hσ_eq i]; exact rfl
    have hadj_j : (Ffac j).Adj x (σ i x) := by rw [← hσ_eq j, heq]; exact rfl
    have hbot : (Ffac i ⊓ Ffac j).Adj x (σ i x) := ⟨hadj_i, hadj_j⟩
    rw [hd.eq_bot] at hbot
    exact hbot
  have hcover : ∀ u v : Fin 12, u ≠ v → ∃ i : I, σ i u = v := by
    intro u v huv
    have hadj : (⨆ i, Ffac i).Adj u v := by rw [hK.iSup_eq]; exact huv
    obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hadj
    rw [← hσ_eq i] at hi
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hcover 0 1 (by decide)
  obtain ⟨i₁, hi₁⟩ := hcover 0 2 (by decide)
  have hi01 : i₀ ≠ i₁ := fun h ↦ by
    have : (1 : Fin 12) = 2 := hi₀.symm.trans (by rw [h]; exact hi₁)
    exact (by decide : (1 : Fin 12) ≠ 2) this
  have hcnt01 : ((hσ i₀).toSimpleGraph ⊔ (hσ i₁).toSimpleGraph).copyCount (cycleGraph 4) = 1 := by
    rw [hσ_eq i₀, hσ_eq i₁]; exact hLC.2.2.2 hi01
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm_conjugating_pair_fin_twelve (hσ i₀) (hσ i₁)
    (hdisj_σ hi01) hcnt01
  let τ : I → V12 → V12 := fun i v ↦ π.symm (σ i (π v))
  have hτ_inv : ∀ i, Function.Involutive (τ i) := fun i v ↦ by
    simp only [τ, Equiv.apply_symm_apply]
    rw [(hσ i).1, Equiv.symm_apply_apply]
  have hτ_ne : ∀ i v, τ i v ≠ v := fun i v h ↦
    (hσ i).ne (π v) (by simpa [τ] using congrArg π h)
  have hτ_disj : ∀ ⦃i j : I⦄, i ≠ j → ∀ v, τ i v ≠ τ j v := fun i j hij v h ↦
    hdisj_σ hij (π v) (π.symm.injective h)
  have hτ_compat : ∀ ⦃i j : I⦄, i ≠ j →
      (M12.ofFn (τ i)).compat (M12.ofFn (τ j)) = true := by
    intro i j hij
    refine M12.compat_ofFn_eq_true (hτ_disj hij) ?_
    have h1 : (⊤ : SimpleGraph (Fin 12)).IsOneFactor
        (fun x ↦ v12ToFin (τ i (finToV12 x))) := by
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · change v12ToFin (τ i (finToV12 (v12ToFin (τ i (finToV12 x))))) = x
        rw [finToV12_v12ToFin, hτ_inv i, v12ToFin_finToV12]
      · change x ≠ v12ToFin (τ i (finToV12 x))
        intro h
        exact hτ_ne i (finToV12 x) (by
          have := congrArg finToV12 h.symm
          rwa [finToV12_v12ToFin] at this)
    have h2 : (⊤ : SimpleGraph (Fin 12)).IsOneFactor
        (fun x ↦ v12ToFin (τ j (finToV12 x))) := by
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · change v12ToFin (τ j (finToV12 (v12ToFin (τ j (finToV12 x))))) = x
        rw [finToV12_v12ToFin, hτ_inv j, v12ToFin_finToV12]
      · change x ≠ v12ToFin (τ j (finToV12 x))
        intro h
        exact hτ_ne j (finToV12 x) (by
          have := congrArg finToV12 h.symm
          rwa [finToV12_v12ToFin] at this)
    have hiso : ((hσ i).toSimpleGraph ⊔ (hσ j).toSimpleGraph) ≃g
        (h1.toSimpleGraph ⊔ h2.toSimpleGraph) :=
      { toEquiv := π.symm.trans v12Equiv
        map_rel_iff' := by
          intro x y
          simp only [sup_adj, IsOneFactor.toSimpleGraph_adj, Equiv.trans_apply]
          have hstep : ∀ k : I,
              v12ToFin (τ k (finToV12 (v12ToFin (π.symm x)))) = v12ToFin (π.symm y) ↔
              σ k x = y := fun k ↦ by
            rw [finToV12_v12ToFin, v12ToFin_injective.eq_iff]
            simp only [τ, Equiv.apply_symm_apply, π.symm.injective.eq_iff]
          exact or_congr (hstep i) (hstep j) }
    have h4 := four_mul_copyCount_sup_cycleGraph_four h1 h2
    have hc : (h1.toSimpleGraph ⊔ h2.toSimpleGraph).copyCount (cycleGraph 4) = 1 := by
      rw [← iso_copyCount_eq hiso (cycleGraph 4), hσ_eq i, hσ_eq j]
      exact hLC.2.2.2 hij
    omega
  have hτ0_eq : M12.ofFn (τ i₀) = f0M := M12.ext_get fun v ↦ by
    rw [M12.get_ofFn]; exact hπ0 v
  have hτ1_eq : M12.ofFn (τ i₁) = f1M := M12.ext_get fun v ↦ by
    rw [M12.get_ofFn]; exact hπ1 v
  have hex_k : ∀ k : V12, k ≠ .v0 → ∃ i : I, τ i .v0 = k := by
    intro k hk
    obtain ⟨i, hi⟩ := hcover (π .v0) (π k) (π.injective.ne hk.symm)
    exact ⟨i, by simp [τ, hi]⟩
  let idx : V12 → I := fun k ↦ if h : k ≠ .v0 then (hex_k k h).choose else i₀
  have hidx_val : ∀ k : V12, k ≠ .v0 → τ (idx k) .v0 = k := fun k hk ↦ by
    dsimp only [idx]; split_ifs; exact (hex_k k hk).choose_spec
  let ks : List V12 := [.v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11]
  have hks_ne0 : ∀ k ∈ ks, k ≠ .v0 := by decide
  have hks_ne1 : ∀ k ∈ ks, k ≠ .v1 := by decide
  have hks_ne3 : ∀ k ∈ ks, k ≠ .v3 := by decide
  have hks_nodup : ks.Nodup := by decide
  let picks : List M12 := ks.map fun k ↦ M12.ofFn (τ (idx k))
  have htrue : searchBuckets 8 (ks.map candsFor) = true := by
    refine searchBuckets_eq_true_of_valid 8 (ks.map candsFor) picks rfl (by simp [picks]) ?_ ?_
    · intro r hr
      simp only [picks, List.length_map] at hr
      simp only [picks, List.getElem_map]
      have hk_mem : ks[r] ∈ ks := List.getElem_mem hr
      have hk0 := hks_ne0 ks[r] hk_mem
      have hne_i0 : i₀ ≠ idx ks[r] := fun h ↦ hks_ne1 ks[r] hk_mem (by
        have := hπ0 .v0
        change τ i₀ .v0 = .v1 at this
        rw [h, hidx_val ks[r] hk0] at this; exact this)
      have hne_i1 : i₁ ≠ idx ks[r] := fun h ↦ hks_ne3 ks[r] hk_mem (by
        have := hπ1 .v0
        change τ i₁ .v0 = .v3 at this
        rw [h, hidx_val ks[r] hk0] at this; exact this)
      exact mem_candsFor_of_valid hk0 (hτ_inv _) (hτ_ne _) (hidx_val ks[r] hk0)
        (hτ0_eq ▸ hτ_compat hne_i0) (hτ1_eq ▸ hτ_compat hne_i1)
    · intro r s hrs hs
      simp only [picks, List.length_map] at hs
      simp only [picks, List.getElem_map]
      have hne_k : ks[r]'(by omega) ≠ ks[s] :=
        (List.Nodup.getElem_inj_iff hks_nodup).not.mpr (by omega)
      have hne_idx : idx (ks[r]'(by omega)) ≠ idx ks[s] := fun h ↦
        hne_k (by
          rw [← hidx_val (ks[r]'(by omega)) (hks_ne0 _ (List.getElem_mem (by omega))),
            ← hidx_val ks[s] (hks_ne0 _ (List.getElem_mem hs)), h])
      exact hτ_compat hne_idx
  exact Bool.eq_false_iff.mp k12_search_eq_false htrue

/-- **Universal `q = 11` obstruction on `Option (ZMod 11)`**: no `(1, C₄)` `1`-factorization of
`K_{12}` on `Option (ZMod 11)` exists. -/
theorem not_exists_isLCkOneFactorization_one_four_eleven :
    ¬ ∃ (I : Type _) (_ : Fintype I) (Ffac : I → SimpleGraph (Option (ZMod 11))),
      IsLCkOneFactorization (⊤ : SimpleGraph (Option (ZMod 11))) 1 4 Ffac := by
  rintro ⟨I, hI, Ffac, hLC⟩
  let e : Option (ZMod 11) ≃ Fin 12 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option, ZMod.card, Fintype.card_fin])
  exact not_exists_isLCkOneFactorization_one_four_twelve
    ⟨I, hI, _, hLC.congr (Iso.completeGraph e)⟩

/-- **Non-vacuity witness for `ZMod 11`**: `ZMod 11` satisfies the standing arithmetic hypotheses
of Theorem 1.4 / Theorem 2.7 (`|F| ≡ 3 (mod 8)` and `|F| ≡ 11 (mod 12)`). -/
theorem zmod_eleven_satisfies_main_1_hypotheses :
    Fintype.card (ZMod 11) % 8 = 3 ∧ Fintype.card (ZMod 11) % 12 = 11 := by
  decide

/-- **Disproof of literal Theorem 1.4 / Theorem 2.7** (`arXiv:2108.01209v1`, lines 125 & 292):
the unrestricted claim that every finite field `F` with `|F| ≡ 3 (mod 8)` and `|F| ≡ 11 (mod 12)`
admits a `(1, C₄)` `1`-factorization of `K_{|F| + 1}` is false, refuted by `F = ZMod 11`. -/
theorem not_theorem_main_1_literal :
    ¬ ∀ (F : Type) [Field F] [Fintype F],
      Fintype.card F % 8 = 3 → Fintype.card F % 12 = 11 →
      ∃ (I : Type) (_ : Fintype I) (Ffac : I → SimpleGraph (Option F)),
        IsLCkOneFactorization (⊤ : SimpleGraph (Option F)) 1 4 Ffac := by
  intro hall
  exact not_exists_isLCkOneFactorization_one_four_eleven
    (hall (ZMod 11) zmod_eleven_satisfies_main_1_hypotheses.1
      zmod_eleven_satisfies_main_1_hypotheses.2)

end ElevenObstruction

end Papers.arxiv_2108_01209

end
