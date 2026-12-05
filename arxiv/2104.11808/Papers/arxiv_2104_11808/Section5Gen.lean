module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.Defs
import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.AppendixA
import Papers.arxiv_2104_11808.Section4Subdirect
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.TaylorProps
import Papers.arxiv_2104_11808.Section5General
import Papers.arxiv_2104_11808.Section5MajClone
import Papers.arxiv_2104_11808.Section5Center
import Papers.arxiv_2104_11808.Section5EdgeQuotients
import Papers.arxiv_2104_11808.Section5Edges
import Papers.arxiv_2104_11808.Section5EdgeStable
import Papers.arxiv_2104_11808.Section5BinStable
import Papers.arxiv_2104_11808.Section5AbsStable
import Papers.arxiv_2104_11808.Section5Unified
import Papers.arxiv_2104_11808.Section5NonEdge
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Single-Operation Clone Generation in Minimal Taylor Algebras (Theorems C.20 and 5.23)

This module proves:
- `thm_real_single_operation_generates` (Theorem C.20): any collection of term operations of a
  minimal Taylor algebra acting nontrivially on every maximal edge quotient generates `Clo(𝒜)`;
- `thm_single_operation_generates` (Theorem 5.23): any ternary operation satisfying the first three
  items of Theorem 5.22 generates `Clo(𝒜)`.
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### Helper Lemmas: Extracting Edge Operations from Non-Projections -/

/-- Every non-projection operation in `orClone` has `orBoolOp` as a binary minor. -/
private theorem exists_orBoolOp_minor_of_not_proj {m : ℕ} {g : (Fin m → Bool) → Bool}
    (hg : g ∈ orClone.ops m) (hnot : ¬ ∃ i : Fin m, ∀ x, g x = x i) :
    ∃ π : Fin m → Fin 2, ∀ u : Fin 2 → Bool, g (u ∘ π) = orBoolOp u := by
  have hterm : (FinAlg.ofOp (by decide : 0 < 2) orBoolOp).TermOp m g := FinAlg.mem_clone_iff.mp hg
  have hform : ∀ {k : ℕ} {h : (Fin k → Bool) → Bool},
      (FinAlg.ofOp (by decide : 0 < 2) orBoolOp).TermOp k h →
      ∃ S : Finset (Fin k), S.Nonempty ∧
        ∀ x : Fin k → Bool, h x = decide (∃ i ∈ S, x i = true) := by
    intro k h hh
    induction hh with
    | proj i =>
      refine ⟨{i}, ⟨i, Finset.mem_singleton_self i⟩, fun x => ?_⟩
      cases hx : x i <;> simp [hx]
    | @comp s _ _ gs _ ih =>
      cases s
      obtain ⟨S0, hS0ne, hS0⟩ := ih ⟨0, by decide⟩
      obtain ⟨S1, hS1ne, hS1⟩ := ih ⟨1, by decide⟩
      refine ⟨S0 ∪ S1, hS0ne.mono Finset.subset_union_left, fun x => ?_⟩
      change orBoolOp (fun r => gs r x) = decide (∃ i ∈ S0 ∪ S1, x i = true)
      have h01 : orBoolOp (fun r => gs r x) = (gs ⟨0, by decide⟩ x || gs ⟨1, by decide⟩ x) := rfl
      rw [h01, hS0 x, hS1 x]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
      constructor
      · rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩)
        · exact ⟨i, Or.inl hi, hxi⟩
        · exact ⟨i, Or.inr hi, hxi⟩
      · rintro ⟨i, hi | hi, hxi⟩
        · exact Or.inl ⟨i, hi, hxi⟩
        · exact Or.inr ⟨i, hi, hxi⟩
  obtain ⟨S, ⟨i₀, hi₀⟩, hS⟩ := hform hterm
  have hex_i₁ : ∃ i₁ ∈ S, i₁ ≠ i₀ := by
    by_contra hno; push Not at hno
    apply hnot; refine ⟨i₀, fun x => ?_⟩
    rw [hS x]
    cases hx : x i₀
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro j hj hxj; rw [hno j hj] at hxj; rw [hx] at hxj; exact Bool.noConfusion hxj
    · simp only [decide_eq_true_eq]; exact ⟨i₀, hi₀, hx⟩
  obtain ⟨i₁, hi₁, hne⟩ := hex_i₁
  refine ⟨fun j => if j = i₀ then 0 else 1, fun u => ?_⟩
  rw [hS (u ∘ fun j => if j = i₀ then 0 else 1)]
  change decide (∃ j ∈ S, u (if j = i₀ then 0 else 1) = true) = (u 0 || u 1)
  cases hu0 : u 0 <;> cases hu1 : u 1
  · simp only [Bool.or_false, decide_eq_false_iff_not, not_exists, not_and]
    intro j _; split_ifs <;> simp [hu0, hu1]
  · simp only [Bool.false_or, decide_eq_true_eq]
    exact ⟨i₁, hi₁, by simp [hne, hu1]⟩
  · simp only [Bool.true_or, decide_eq_true_eq]
    exact ⟨i₀, hi₀, by simp [hu0]⟩
  · simp only [Bool.true_or, decide_eq_true_eq]
    exact ⟨i₀, hi₀, by simp [hu0]⟩

/-- Every non-projection operation in `majClone` has `FinAlg.majBoolOp` as a ternary minor. -/
private theorem exists_majBoolOp_minor_of_not_proj {m : ℕ} {g : (Fin m → Bool) → Bool}
    (hg : g ∈ majClone.ops m) (hnot : ¬ ∃ i : Fin m, ∀ x, g x = x i) :
    ∃ π : Fin m → Fin 3, ∀ u : Fin 3 → Bool, g (u ∘ π) = FinAlg.majBoolOp u := by
  classical
  obtain ⟨hm, hmono, hsd⟩ := mem_majClone_iff.mp hg
  let Win : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S => g (fun i => decide (i ∈ S)) = true
  have hWin_ne : Win.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h1 := isIdempotent_of_monotone_selfDual hmono hsd true
    convert h1 using 1; congr 1; funext i; simp
  obtain ⟨W, hW_mem, hW_min⟩ := Finset.exists_min_image Win Finset.card hWin_ne
  have hW_true : g (fun i => decide (i ∈ W)) = true := (Finset.mem_filter.mp hW_mem).2
  have hW_ne : W.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have h0 := isIdempotent_of_monotone_selfDual hmono hsd false
    have heq : (fun i : Fin m => decide (i ∈ (∅ : Finset (Fin m)))) = fun _ => false := by
      funext i; simp
    rw [heq, h0] at hW_true; exact Bool.noConfusion hW_true
  obtain ⟨i₀, hi₀⟩ := hW_ne
  have hW_ge2 : 2 ≤ W.card := by
    by_contra hlt
    have hcard1 : W.card = 1 := by
      have : 1 ≤ W.card := Finset.one_le_card.mpr ⟨i₀, hi₀⟩; omega
    have hW_sing : W = {i₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun j hj => by
        by_contra hne
        have h2 : 2 ≤ W.card := Finset.one_lt_card.mpr ⟨j, hj, i₀, hi₀, hne⟩
        omega⟩
    apply hnot; refine ⟨i₀, fun x => ?_⟩
    cases hx : x i₀
    · have hnot_t : g (fun i => !(x i)) = true := by
        refine hmono (fun i => decide (i ∈ W)) (fun i => !(x i)) (fun i hi => ?_) hW_true
        rw [decide_eq_true_eq, hW_sing, Finset.mem_singleton] at hi
        subst hi; simp [hx]
      have hsdx := hsd x
      rw [hnot_t] at hsdx
      cases hgx : g x <;> simp [hgx] at hsdx ⊢
    · refine hmono (fun i => decide (i ∈ W)) x (fun i hi => ?_) hW_true
      rw [decide_eq_true_eq, hW_sing, Finset.mem_singleton] at hi
      subst hi; exact hx
  let π : Fin m → Fin 3 := fun j => if j = i₀ then 0 else if j ∈ W then 1 else 2
  refine ⟨π, fun u => ?_⟩
  let h : (Fin 3 → Bool) → Bool := fun v => g (v ∘ π)
  have hh_mem : h ∈ majClone.ops 3 := majClone.minor hm (by decide : 0 < 3) hg π
  have hh_01 : h ![true, false, false] = false := by
    by_contra hne
    have ht : h ![true, false, false] = true := by cases hv : h ![true, false, false] <;> simp_all
    have hS_in : ({i₀} : Finset (Fin m)) ∈ Win := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      convert ht using 1; congr 1; funext j; dsimp only [Function.comp, π]
      by_cases hj : j = i₀
      · simp [hj]
      · by_cases hjW : j ∈ W <;> simp [hj, hjW]
    have hle := hW_min {i₀} hS_in
    simp at hle; omega
  have hh_02 : h ![false, true, false] = false := by
    by_contra hne
    have ht : h ![false, true, false] = true := by cases hv : h ![false, true, false] <;> simp_all
    have hS_in : W.erase i₀ ∈ Win := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      convert ht using 1; congr 1; funext j; dsimp only [Function.comp, π]
      by_cases hj : j = i₀
      · simp [hj]
      · by_cases hjW : j ∈ W <;> simp [hj, hjW]
    have hle := hW_min (W.erase i₀) hS_in
    have hcard_er : (W.erase i₀).card = W.card - 1 := Finset.card_erase_of_mem hi₀
    omega
  have hh_110 : h ![true, true, false] = true := by
    change g (![true, true, false] ∘ π) = true
    convert hW_true using 1; congr 1; funext j; dsimp only [Function.comp, π]
    by_cases hj : j = i₀
    · subst hj; simp [hi₀]
    · by_cases hjW : j ∈ W <;> simp [hj, hjW]
  have hh_03 : h ![false, false, true] = false := by
    have hsd3 := (mem_majClone_iff.mp hh_mem).2.2 ![true, true, false]
    have heq : (fun i : Fin 3 => !(![true, true, false] i)) = ![false, false, true] := by
      ext i; fin_cases i <;> rfl
    rw [heq, hh_110] at hsd3; exact hsd3
  rcases majClone_ternary_cases hh_mem with hmaj | ⟨k, hk⟩
  · exact congrFun hmaj u
  · exfalso; fin_cases k
    · have := congrFun hk ![true, false, false]; rw [hh_01] at this; exact Bool.noConfusion this
    · have := congrFun hk ![false, true, false]; rw [hh_02] at this; exact Bool.noConfusion this
    · have := congrFun hk ![false, false, true]; rw [hh_03] at this; exact Bool.noConfusion this

/-- Every non-projection operation in the affine Mal'cev clone on `ZMod p` (`p` prime) generates
the Mal'cev operation `x - y + z`. -/
private theorem affineMalcev_mem_clone_of_not_proj {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    {g : (Fin m → ZMod p) → ZMod p}
    (hg : g ∈ (FinAlg.ofOp (n := 3) (by decide)
      (fun x : Fin 3 → ZMod p => x 0 - x 1 + x 2)).clone.ops m)
    (hnot : ¬ ∃ i : Fin m, ∀ x, g x = x i) :
    (fun x : Fin 3 → ZMod p => x 0 - x 1 + x 2) ∈ (FinAlg.ofOp hm g).clone.ops 3 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨cInt, hcInt_sum, hg_eq⟩ := mem_affineMalcev_clone_exists_coeffs hg
  let c : Fin m → ZMod p := fun i => (cInt i : ZMod p)
  have hc_sum : (∑ i : Fin m, c i) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hcInt_sum
    simpa [c] using this
  have hg_c : ∀ x : Fin m → ZMod p, g x = ∑ i : Fin m, c i * x i := fun x => by
    rw [hg_eq x]; refine Finset.sum_congr rfl fun i _ => ?_; simp [c, zsmul_eq_mul]
  let 𝒢 := FinAlg.ofOp hm g
  have hg_in : g ∈ 𝒢.clone.ops m := 𝒢.interp_mem_clone PUnit.unit
  by_cases hex_mid : ∃ i : Fin m, c i ≠ 0 ∧ c i ≠ 1
  · -- Case 1: some coefficient `c₀ = c i ∉ {0, 1}`!
    obtain ⟨i₀, hc0, hc1⟩ := hex_mid
    let c₀ := c i₀
    let h : (Fin 2 → ZMod p) → ZMod p := fun u => g (fun j => if j = i₀ then u 0 else u 1)
    have hh_clo : h ∈ 𝒢.clone.ops 2 := by
      convert 𝒢.clone.minor hm (by decide : 0 < 2) hg_in (fun j => if j = i₀ then 0 else 1) using 1
      funext u; dsimp only [h]; congr 1; funext j; dsimp; split_ifs <;> rfl
    have hh_eq : ∀ x y : ZMod p, h ![x, y] = c₀ * x + (1 - c₀) * y := fun x y => by
      dsimp only [h]; rw [hg_c]
      change (∑ j : Fin m, c j * (if j = i₀ then x else y)) = c₀ * x + (1 - c₀) * y
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin m =>
        c j * (if j = i₀ then x else y)) (Finset.mem_univ i₀)
      rw [← hsplit]; simp only [↓reduceIte]
      have hrest : (∑ j ∈ Finset.univ.erase i₀, c j * (if j = i₀ then x else y)) =
          (∑ j ∈ Finset.univ.erase i₀, c j) * y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [hrest]
      have hsum_er : (∑ j ∈ Finset.univ.erase i₀, c j) = 1 - c₀ := by
        have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)
        rw [hc_sum] at h1
        exact eq_sub_of_add_eq' h1
      rw [hsum_er]
    let iterH : ℕ → (Fin 2 → ZMod p) → ZMod p :=
      Nat.rec (fun u => u 0) (fun _ rec u => h ![rec u, u 1])
    have hiterH_clo : ∀ k : ℕ, iterH k ∈ 𝒢.clone.ops 2 := fun k => by
      induction k with
      | zero => exact 𝒢.clone.proj 0
      | succ k ih =>
        convert 𝒢.clone.comp (by decide : 0 < 2) (by decide : 0 < 2) hh_clo
          (g := ![iterH k, fun u => u 1]) (fun r => by fin_cases r; exacts [ih, 𝒢.clone.proj 1])
          using 1
        funext u; dsimp only [iterH]; congr 1
    have hiterH_eq : ∀ (k : ℕ) (x y : ZMod p), iterH k ![x, y] = c₀ ^ k * x + (1 - c₀ ^ k) * y :=
      fun k x y => by
        induction k with
        | zero => simp [iterH]
        | succ k ih =>
          change h ![iterH k ![x, y], y] = _
          rw [hh_eq, ih, pow_succ']; ring
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      by_contra hlt
      have hp2' : p = 2 := by omega
      subst hp2'
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
        fin_cases z; exacts [Or.inl rfl, Or.inr rfl]
      rcases hz2 c₀ with h0 | h1
      · exact hc0 h0
      · exact hc1 h1
    let q : (Fin 3 → ZMod p) → ZMod p := fun u => h ![iterH (p - 2) ![u 0, u 1], u 2]
    have hq_clo : q ∈ 𝒢.clone.ops 3 := by
      have hleft : (fun u : Fin 3 → ZMod p => iterH (p - 2) ![u 0, u 1]) ∈ 𝒢.clone.ops 3 := by
        convert 𝒢.clone.minor (by decide : 0 < 2) (by decide : 0 < 3) (hiterH_clo (p - 2)) ![0, 1]
          using 1
        funext u; congr 1; funext i; fin_cases i <;> rfl
      convert 𝒢.clone.comp (by decide : 0 < 2) (by decide : 0 < 3) hh_clo
        (g := ![fun u => iterH (p - 2) ![u 0, u 1], fun u => u 2])
        (fun r => by fin_cases r; exacts [hleft, 𝒢.clone.proj 2]) using 1
      funext u; dsimp only [q]; congr 1
    have hq_eq : ∀ x y z : ZMod p, q ![x, y, z] = x + (1 - c₀) * (z - y) := fun x y z => by
      change h ![iterH (p - 2) ![x, y], z] = _
      rw [hh_eq, hiterH_eq]
      have hpow : c₀ * c₀ ^ (p - 2) = 1 := by
        have heq : c₀ * c₀ ^ (p - 2) = c₀ ^ (p - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [heq]; exact ZMod.pow_card_sub_one_eq_one hc0
      calc c₀ * (c₀ ^ (p - 2) * x + (1 - c₀ ^ (p - 2)) * y) + (1 - c₀) * z
          = (c₀ * c₀ ^ (p - 2)) * x + (c₀ - c₀ * c₀ ^ (p - 2)) * y + (1 - c₀) * z := by ring
        _ = 1 * x + (c₀ - 1) * y + (1 - c₀) * z := by rw [hpow]
        _ = x + (1 - c₀) * (z - y) := by ring
    let iterQ : ℕ → (Fin 3 → ZMod p) → ZMod p :=
      Nat.rec (fun u => u 0) (fun _ rec u => q ![rec u, u 1, u 2])
    have hiterQ_clo : ∀ k : ℕ, iterQ k ∈ 𝒢.clone.ops 3 := fun k => by
      induction k with
      | zero => exact 𝒢.clone.proj 0
      | succ k ih =>
        convert 𝒢.clone.comp (by decide : 0 < 3) (by decide : 0 < 3) hq_clo
          (g := ![iterQ k, fun u => u 1, fun u => u 2])
          (fun r => by fin_cases r; exacts [ih, 𝒢.clone.proj 1, 𝒢.clone.proj 2]) using 1
        funext u; dsimp only [iterQ]; congr 1
    have hiterQ_eq : ∀ (k : ℕ) (x y z : ZMod p),
        iterQ k ![x, y, z] = x + (k : ZMod p) * (1 - c₀) * (z - y) := fun k x y z => by
      induction k with
      | zero => simp [iterQ]
      | succ k ih =>
        change q ![iterQ k ![x, y, z], y, z] = _
        rw [hq_eq, ih]; push_cast; ring
    let d : ZMod p := (1 - c₀)⁻¹
    have hd_mul : d * (1 - c₀) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hc1.symm)
    convert hiterQ_clo d.val using 1
    funext u
    have hu : u = ![u 0, u 1, u 2] := by ext i; fin_cases i <;> rfl
    rw [hu, hiterQ_eq, ZMod.natCast_zmod_val, hd_mul]
    change u 0 - u 1 + u 2 = u 0 + 1 * (u 2 - u 1); ring
  · -- Case 2: `∀ i, c i = 0 ∨ c i = 1`, so there exist `i₀ ≠ i₁` with `c i₀ = c i₁ = 1`!
    push Not at hex_mid
    have h01 : ∀ i : Fin m, c i = 0 ∨ c i = 1 := fun i =>
      if h : c i = 0 then Or.inl h else Or.inr (hex_mid i h)
    have hex0 : ∃ i₀ : Fin m, c i₀ = 1 := by
      by_contra hno; push Not at hno
      have hall0 : ∀ i : Fin m, c i = 0 := fun i => (h01 i).resolve_right (hno i)
      have h0 : (∑ i : Fin m, c i) = 0 := Finset.sum_eq_zero fun i _ => hall0 i
      rw [hc_sum] at h0; exact one_ne_zero h0
    obtain ⟨i₀, hi₀⟩ := hex0
    have hex1 : ∃ i₁ : Fin m, i₁ ≠ i₀ ∧ c i₁ = 1 := by
      by_contra hno; push Not at hno
      apply hnot; refine ⟨i₀, fun x => ?_⟩
      rw [hg_c]
      rw [Finset.sum_eq_single i₀]
      · rw [hi₀, one_mul]
      · intro j _ hjne; rw [(h01 j).resolve_right (hno j hjne), zero_mul]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    obtain ⟨i₁, hne, hi₁⟩ := hex1
    let π : Fin m → Fin 3 := fun j => if j = i₀ then 0 else if j = i₁ then 2 else 1
    convert 𝒢.clone.minor hm (by decide : 0 < 3) hg_in π using 1
    funext u; rw [hg_c]; dsimp only [Function.comp]
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun j : Fin m => c j * u (π j))
      (Finset.mem_univ i₀)
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i₀) (fun j : Fin m => c j * u (π j))
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)
    rw [← hsplit1, ← hsplit2]
    have h0 : c i₀ * u (π i₀) = u 0 := by simp [π, hi₀]
    have h1 : c i₁ * u (π i₁) = u 2 := by simp [π, hne, hi₁]
    rw [h0, h1]
    have hrest : (∑ j ∈ (Finset.univ.erase i₀).erase i₁, c j * u (π j)) =
        (∑ j ∈ (Finset.univ.erase i₀).erase i₁, c j) * u 1 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [π, hj0, hj1]
    rw [hrest]
    have hcsum_rest : (∑ j ∈ (Finset.univ.erase i₀).erase i₁, c j) = -1 := by
      have s1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)
      have s2 := Finset.add_sum_erase (Finset.univ.erase i₀) c
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)
      rw [hc_sum, hi₀] at s1; rw [hi₁] at s2
      calc ∑ j ∈ (Finset.univ.erase i₀).erase i₁, c j
          = (1 + ∑ j ∈ (Finset.univ.erase i₀).erase i₁, c j) - 1 := by ring
        _ = (∑ j ∈ Finset.univ.erase i₀, c j) - 1 := by rw [s2]
        _ = (1 + ∑ j ∈ Finset.univ.erase i₀, c j) - 2 := by ring
        _ = 1 - 2 := by rw [s1]
        _ = -1 := by ring
    rw [hcsum_rest]; ring

/-! ### Theorem C.20 (`thm:real_single_operation_generates`) & Theorem 5.23 -/

/-- Theorem C.20 (`thm:real_single_operation_generates`): let `𝒜` be a finite idempotent minimal
Taylor algebra and `𝒢` a reduct (`𝒢.clone ≤ 𝒜.clone`) such that for every edge `(a, b)` of `𝒜`
and every maximal congruence `θ` of `Sg_𝒜(a, b)`, some basic operation of `𝒢` acts as a
non-projection on `Sg_𝒜(a, b)/θ`. Then `𝒢.clone = 𝒜.clone`. -/
theorem thm_real_single_operation_generates {σ : AlgSignature.{u}} {τ : AlgSignature.{w}}
    {A : Type v} [Finite A] {𝒜 : FinAlg σ A} {𝒢 : FinAlg τ A}
    (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) (hle : 𝒢.clone ≤ 𝒜.clone)
    (hact : ∀ (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence),
      𝒜.IsEdgeWitness a b θ → θ.IsMaximal →
      ∃ (s : τ.Sym) (fQ : (Fin (τ.arity s) → Quotient θ.toSetoid) → Quotient θ.toSetoid),
        (∀ x : Fin (τ.arity s) → 𝒜.sgPair a b,
          Quotient.mk θ.toSetoid ⟨𝒢.interp s (fun i => (x i).1),
            (𝒜.sg_isSubuniverse {a, b}).termOp
              (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
              (fun i => (x i).2)⟩ = fQ (fun i => Quotient.mk θ.toSetoid (x i))) ∧
        ¬ ∃ j : Fin (τ.arity s), ∀ u, fQ u = u j) :
    𝒢.clone = 𝒜.clone := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have h𝒢id : 𝒢.IsIdempotent := fun s a =>
    (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s))).idempotent hid a
  -- By minimality of `𝒜`, it suffices to show `𝒢.IsTaylor`!
  suffices h𝒢T : 𝒢.IsTaylor by
    by_contra hne
    have hlt : 𝒢.clone < 𝒜.clone := lt_of_le_of_ne hle hne
    have hCT : 𝒢.clone.toFinAlg.IsTaylor :=
      (FinAlg.isTaylor_congr_clone (FinAlg.toFinAlg_clone 𝒢.clone).symm).mp h𝒢T
    exact hMT.2 𝒢.clone hlt hCT
  -- By `isTaylor_iff_no_subalg_quotient_proj`, suppose for contradiction some subalgebra `B ≤ 𝒢`
  -- has a 2-element projection quotient. Pick `(a, b)` minimizing `|Sg_𝒢(a, b)|`!
  rw [isTaylor_iff_no_subalg_quotient_proj h𝒢id]
  rintro B hB α₀ ⟨⟨e₀⟩, hproj₀⟩
  -- Pick `a₀, b₀ ∈ B` in different `α₀`-blocks!
  have hex_bad : ∃ p : A × A, ∃ α : (𝒢.sgPairAlg p.1 p.2).Congruence,
      Nonempty (Quotient α.toSetoid ≃ Bool) ∧
      ((𝒢.sgPairAlg p.1 p.2).quotient α).IsProjectionAlg := by
    let x₀ : B := Quotient.out (e₀.symm false)
    let x₁ : B := Quotient.out (e₀.symm true)
    have hne : ¬ α₀.rel x₀ x₁ := fun h => by
      have hq : Quotient.mk α₀.toSetoid x₀ = Quotient.mk α₀.toSetoid x₁ := Quotient.sound h
      simp only [x₀, x₁, Quotient.out_eq] at hq
      exact Bool.noConfusion (e₀.symm.injective hq)
    have hsg_le : 𝒢.sgPair x₀.1 x₁.1 ⊆ B :=
      𝒢.sg_min hB (by
        rintro z (rfl | rfl)
        · exact x₀.2
        · exact x₁.2)
    let α : (𝒢.sgPairAlg x₀.1 x₁.1).Congruence :=
      { rel := fun u v => α₀.rel ⟨u.1, hsg_le u.2⟩ ⟨v.1, hsg_le v.2⟩
        iseqv := ⟨fun _ => α₀.iseqv.1 _, fun h => α₀.iseqv.2 h, fun h1 h2 => α₀.iseqv.3 h1 h2⟩
        compat := fun s us vs huv => α₀.compat s (fun i => ⟨(us i).1, hsg_le (us i).2⟩)
          (fun i => ⟨(vs i).1, hsg_le (vs i).2⟩) huv }
    let qmap : Quotient α.toSetoid → Bool :=
      Quotient.lift (fun u => e₀ (Quotient.mk α₀.toSetoid ⟨u.1, hsg_le u.2⟩))
        (fun _ _ h => congrArg e₀ (Quotient.sound h))
    have hqmap_bij : Function.Bijective qmap := by
      refine ⟨fun q₁ q₂ h => ?_, fun b => ?_⟩
      · induction q₁ using Quotient.ind with | _ u₁ =>
        induction q₂ using Quotient.ind with | _ u₂ =>
        exact Quotient.sound (show α.rel u₁ u₂ from Quotient.exact (e₀.injective h))
      · cases b
        · exact ⟨Quotient.mk α.toSetoid ⟨x₀.1, 𝒢.left_mem_sgPair x₀.1 x₁.1⟩, by
            change e₀ (Quotient.mk α₀.toSetoid x₀) = false; simp [x₀]⟩
        · exact ⟨Quotient.mk α.toSetoid ⟨x₁.1, 𝒢.right_mem_sgPair x₀.1 x₁.1⟩, by
            change e₀ (Quotient.mk α₀.toSetoid x₁) = true; simp [x₁]⟩
    refine ⟨(x₀.1, x₁.1), α, ⟨Equiv.ofBijective qmap hqmap_bij⟩, fun s => ?_⟩
    obtain ⟨j, hj⟩ := hproj₀ s
    refine ⟨j, fun qs => ?_⟩
    choose us hus using fun i => Quotient.exists_rep (qs i)
    have hqs : qs = fun i => Quotient.mk α.toSetoid (us i) := funext fun i => (hus i).symm
    rw [hqs, FinAlg.quotient_interp_mk]
    apply Quotient.sound
    have hB_eq := hj (fun i => Quotient.mk α₀.toSetoid ⟨(us i).1, hsg_le (us i).2⟩)
    rw [FinAlg.quotient_interp_mk] at hB_eq
    exact show α.rel _ _ from Quotient.exact hB_eq
  -- Choose `(a, b)` minimizing `Nat.card (𝒢.sgPair a b)`!
  let Bad : Finset (A × A) := Finset.univ.filter fun p =>
    ∃ α : (𝒢.sgPairAlg p.1 p.2).Congruence,
      Nonempty (Quotient α.toSetoid ≃ Bool) ∧
      ((𝒢.sgPairAlg p.1 p.2).quotient α).IsProjectionAlg
  have hBad_ne : Bad.Nonempty := by
    obtain ⟨p, hp⟩ := hex_bad
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
    Finset.exists_min_image Bad (fun p => Nat.card (𝒢.sgPair p.1 p.2)) hBad_ne
  obtain ⟨α, ⟨eα⟩, hα_proj⟩ := (Finset.mem_filter.mp hab_mem).2
  have hα_ab : ¬ α.rel ⟨a, 𝒢.left_mem_sgPair a b⟩ ⟨b, 𝒢.right_mem_sgPair a b⟩ := fun hab => by
    have hconst : ∀ u : 𝒢.sgPair a b, α.rel ⟨a, 𝒢.left_mem_sgPair a b⟩ u := fun u => by
      have hsub : 𝒢.IsSubuniverse {z : A | ∃ h : z ∈ 𝒢.sgPair a b,
          α.rel ⟨a, 𝒢.left_mem_sgPair a b⟩ ⟨z, h⟩} := fun s zs hzs =>
        ⟨(𝒢.sg_isSubuniverse {a, b}) s zs (fun i => (hzs i).1), by
          have hc := α.compat s (fun _ => ⟨a, 𝒢.left_mem_sgPair a b⟩)
            (fun i => ⟨zs i, (hzs i).1⟩) (fun i => (hzs i).2)
          have ha_id : (𝒢.sgPairAlg a b).interp s (fun _ => ⟨a, 𝒢.left_mem_sgPair a b⟩) =
              ⟨a, 𝒢.left_mem_sgPair a b⟩ := Subtype.ext (h𝒢id s a)
          rw [ha_id] at hc; exact hc⟩
      exact (𝒢.sg_min hsub (by
        rintro z (hz | hz)
        · rw [hz]; exact ⟨𝒢.left_mem_sgPair a b, α.iseqv.refl _⟩
        · rw [hz]; exact ⟨𝒢.right_mem_sgPair a b, hab⟩) u.2).2
    let hq0 := Quotient.out (eα.symm false)
    let hq1 := Quotient.out (eα.symm true)
    have hrel : α.rel hq0 hq1 := α.iseqv.trans (α.iseqv.symm (hconst hq0)) (hconst hq1)
    have heq : Quotient.mk α.toSetoid hq0 = Quotient.mk α.toSetoid hq1 := Quotient.sound hrel
    simp only [hq0, hq1, Quotient.out_eq] at heq
    exact Bool.noConfusion (eα.symm.injective heq)
  have hab_ne : a ≠ b := fun heq => by
    apply hα_ab; subst heq; exact α.iseqv.refl _
  -- Helper: any `𝒢`-term operation acts as a projection on `Sg_𝒢(a, b) / α`!
  have hterm_proj : ∀ {m : ℕ} {h : (Fin m → A) → A} (hh : 𝒢.TermOp m h),
      ∃ j : Fin m, ∀ (xs : Fin m → 𝒢.sgPair a b),
        α.rel ⟨h (fun i => (xs i).1),
          (𝒢.sg_isSubuniverse {a, b}).termOp hh (fun i => (xs i).2)⟩ (xs j) := by
    intro m h hh
    induction hh with
    | proj i => exact ⟨i, fun xs => α.iseqv.refl _⟩
    | @comp s n hn gs hgs ih =>
      choose js hjs using ih
      obtain ⟨r₀, hr₀⟩ := hα_proj s
      refine ⟨js r₀, fun xs => ?_⟩
      have hstep1 : α.rel ⟨𝒢.interp s (fun r => gs r (fun i => (xs i).1)), _⟩
          ⟨𝒢.interp s (fun r => (xs (js r)).1), _⟩ :=
        α.compat s (fun r => ⟨gs r (fun i => (xs i).1), _⟩) (fun r => xs (js r))
          (fun r => hjs r xs)
      have hstep2 := hr₀ (fun r => Quotient.mk α.toSetoid (xs (js r)))
      rw [FinAlg.quotient_interp_mk] at hstep2
      exact α.iseqv.trans hstep1 (Quotient.exact hstep2)
  -- Helper: if `x, y ∈ Sg_𝒢(a, b)` lie in different `α`-blocks AND `Sg_𝒢(x, y) ⊂ Sg_𝒢(a, b)`,
  -- we contradict minimality of `(a, b)`!
  have hmin_contra : ∀ (x y : 𝒢.sgPair a b), ¬ α.rel x y →
      𝒢.sgPair x.1 y.1 ⊂ 𝒢.sgPair a b → False := by
    intro x y hxy hssub
    have hsg_le : 𝒢.sgPair x.1 y.1 ⊆ 𝒢.sgPair a b := hssub.1
    let α' : (𝒢.sgPairAlg x.1 y.1).Congruence :=
      { rel := fun u v => α.rel ⟨u.1, hsg_le u.2⟩ ⟨v.1, hsg_le v.2⟩
        iseqv := ⟨fun _ => α.iseqv.1 _, fun h => α.iseqv.2 h, fun h1 h2 => α.iseqv.3 h1 h2⟩
        compat := fun s us vs huv => α.compat s (fun i => ⟨(us i).1, hsg_le (us i).2⟩)
          (fun i => ⟨(vs i).1, hsg_le (vs i).2⟩) huv }
    have hcard_lt : Nat.card (𝒢.sgPair x.1 y.1) < Nat.card (𝒢.sgPair a b) := by
      have : Fintype (𝒢.sgPair x.1 y.1) := Fintype.ofFinite _
      have : Fintype (𝒢.sgPair a b) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun hle' => hssub.2 fun z hz => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hsg_le hz
      · have := hle' (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
    let qmap : Quotient α'.toSetoid → Bool :=
      Quotient.lift (fun u => eα (Quotient.mk α.toSetoid ⟨u.1, hsg_le u.2⟩))
        (fun _ _ h => congrArg eα (Quotient.sound h))
    have hqmap_bij : Function.Bijective qmap := by
      refine ⟨fun q₁ q₂ h => ?_, fun c => ?_⟩
      · induction q₁ using Quotient.ind with | _ u₁ =>
        induction q₂ using Quotient.ind with | _ u₂ =>
        exact Quotient.sound (show α'.rel u₁ u₂ from Quotient.exact (eα.injective h))
      · have hne_b : eα (Quotient.mk α.toSetoid x) ≠ eα (Quotient.mk α.toSetoid y) :=
          fun h => hxy (Quotient.exact (eα.injective h))
        by_cases hc : c = eα (Quotient.mk α.toSetoid x)
        · exact ⟨Quotient.mk α'.toSetoid ⟨x.1, 𝒢.left_mem_sgPair x.1 y.1⟩, hc.symm⟩
        · have hcy : c = eα (Quotient.mk α.toSetoid y) := by
            cases c <;> cases h1 : eα (Quotient.mk α.toSetoid x) <;>
              cases h2 : eα (Quotient.mk α.toSetoid y) <;> simp_all
          exact ⟨Quotient.mk α'.toSetoid ⟨y.1, 𝒢.right_mem_sgPair x.1 y.1⟩, hcy.symm⟩
    have hbad' : (x.1, y.1) ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, α', ⟨Equiv.ofBijective qmap hqmap_bij⟩,
        fun s => ?_⟩
      obtain ⟨j, hj⟩ := hα_proj s
      refine ⟨j, fun qs => ?_⟩
      choose us hus using fun i => Quotient.exists_rep (qs i)
      have hqs : qs = fun i => Quotient.mk α'.toSetoid (us i) := funext fun i => (hus i).symm
      rw [hqs, FinAlg.quotient_interp_mk]
      apply Quotient.sound
      have h1 := hj (fun i => Quotient.mk α.toSetoid ⟨(us i).1, hsg_le (us i).2⟩)
      rw [FinAlg.quotient_interp_mk] at h1
      exact show α'.rel _ _ from Quotient.exact h1
    have hle_min := hab_min (x.1, y.1) hbad'
    dsimp only at hle_min
    omega
  -- Now apply Theorem C.18 (`thm_simple_non_edge_has_ternary_absorption`) to `ℰ := Sg_𝒜(a, b)`!
  let ℰ := 𝒜.sgPairAlg a b
  have hℰid : ℰ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
  have hℰMT : ℰ.IsMinimalTaylor := prop_MinimalVariety_restrict hid hMT (𝒜.sg_isSubuniverse {a, b})
  let aE : ℰ.sgPair ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩ :=
    ⟨⟨a, 𝒜.left_mem_sgPair a b⟩, ℰ.left_mem_sgPair _ _⟩
  have hℰgen : ℰ.sgPair ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩ = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]
    have hsub : 𝒜.IsSubuniverse (Subtype.val ''
        ℰ.sgPair ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩) := fun s xs hxs => by
      choose ys hys hyE using hxs
      refine ⟨ℰ.interp s ys, (ℰ.sg_isSubuniverse _) s ys hys, ?_⟩
      change 𝒜.interp s (fun i => (ys i).1) = 𝒜.interp s xs; congr 1; funext i; exact hyE i
    have hgen' : ({a, b} : Set A) ⊆ Subtype.val ''
        ℰ.sgPair ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩ := by
      rintro z (hz | hz)
      · rw [hz]; exact ⟨⟨a, 𝒜.left_mem_sgPair a b⟩, ℰ.left_mem_sgPair _ _, rfl⟩
      · rw [hz]; exact ⟨⟨b, 𝒜.right_mem_sgPair a b⟩, ℰ.right_mem_sgPair _ _, rfl⟩
    obtain ⟨y, hy, hyx⟩ := 𝒜.sg_min hsub hgen' x.2
    have hye : y = x := Subtype.ext hyx; rwa [← hye]
  have h𝒢_sub_𝒜 : 𝒢.sgPair a b ⊆ 𝒜.sgPair a b :=
    𝒢.sg_min (fun s xs hxs => (𝒜.sg_isSubuniverse {a, b}).termOp
      (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s))) hxs)
      (by
        rintro z (hz | hz)
        · rw [hz]; exact 𝒜.left_mem_sgPair a b
        · rw [hz]; exact 𝒜.right_mem_sgPair a b)
  rcases thm_simple_non_edge_has_ternary_absorption hℰid hℰMT
      (a := ⟨a, 𝒜.left_mem_sgPair a b⟩) (b := ⟨b, 𝒜.right_mem_sgPair a b⟩)
      (fun h => hab_ne (congrArg Subtype.val h)) hℰgen with
    ⟨θ₀, hθ₀_prop, hθ₀_ab⟩ | ⟨C, hCprop, hC3, habC⟩
  · -- Case 1: `Sg_𝒜(a, b)` has a nontrivial abelian quotient!
    obtain ⟨θ, hθ_ge, hθ_max⟩ := ℰ.exists_maximal_congruence θ₀ hθ₀_prop
    have hθ_ab : (ℰ.quotient θ).IsAbelian := by
      -- `ℰ/θ` is a quotient of `ℰ/θ₀` which is affine Mal'cev, hence abelian!
      obtain ⟨grp0, hclo0, _⟩ :=
        thm_minimaledgesquotients_abelian hid hMT ⟨hθ₀_prop, hθ₀_ab⟩
      let _ : AddCommGroup (Quotient θ₀.toSetoid) := grp0
      let π : Quotient θ₀.toSetoid → Quotient θ.toSetoid :=
        Quotient.lift (fun x => Quotient.mk θ.toSetoid x)
          (fun _ _ h => Quotient.sound (hθ_ge _ _ h))
      -- `K := {q | π q = π 0}` is a subgroup, so `Quotient θ` gets an `AddCommGroup` quotient!
      have hmal0 : (fun u : Fin 3 → Quotient θ₀.toSetoid => u 0 - u 1 + u 2) ∈
          (ℰ.quotient θ₀).clone.ops 3 := by
        rw [hclo0]
        exact (FinAlg.ofOp (by decide : 0 < 3) (fun u : Fin 3 → Quotient θ₀.toSetoid =>
          u 0 - u 1 + u 2)).interp_mem_clone PUnit.unit
      obtain ⟨mE, hmE_term, hmE_eq⟩ :=
        (FinAlg.termOp_quotient_iff θ₀).mp (FinAlg.mem_clone_iff.mp hmal0)
      obtain ⟨mQ, hmQ_term, hmQ_eq⟩ := (ℰ.quotientHom θ).map_termOp hmE_term
      have hπ_mal : ∀ u : Fin 3 → Quotient θ₀.toSetoid,
          π (u 0 - u 1 + u 2) = mQ (fun i => π (u i)) := fun u => by
        choose xs hxs using fun i => Quotient.exists_rep (u i)
        have hu : u = fun i => Quotient.mk θ₀.toSetoid (xs i) := funext fun i => (hxs i).symm
        rw [hu]
        have hm1 : (fun i => Quotient.mk θ₀.toSetoid (xs i)) 0 -
            (fun i => Quotient.mk θ₀.toSetoid (xs i)) 1 +
            (fun i => Quotient.mk θ₀.toSetoid (xs i)) 2 =
            Quotient.mk θ₀.toSetoid (mE xs) := hmE_eq xs
        rw [hm1]; exact hmQ_eq xs
      have hπ_surj : Function.Surjective π := fun q => by
        induction q using Quotient.ind with | _ x => exact ⟨Quotient.mk θ₀.toSetoid x, rfl⟩
      -- Directly build congruence `η'` on `(ℰ/θ)²` via `(π x₁, π x₂) ~ (π y₁, π y₂) ↔ π(x₁ - x₂) =
      -- π(y₁ - y₂)`!
      let diffQ : Quotient θ.toSetoid × Quotient θ.toSetoid → Quotient θ.toSetoid :=
        fun p => mQ ![p.1, p.2, π 0]
      have hdiff_π : ∀ x y : Quotient θ₀.toSetoid, diffQ (π x, π y) = π (x - y) := fun x y => by
        have h := hπ_mal ![x, y, 0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero] at h
        rw [h]; dsimp only [diffQ]; congr 1; funext i; fin_cases i <;> rfl
      refine ⟨{
        rel := fun p q => diffQ p = diffQ q
        iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
        compat := fun s ps qs hpq => by
          choose x1 hx1 using fun i => hπ_surj (ps i).1
          choose x2 hx2 using fun i => hπ_surj (ps i).2
          choose y1 hy1 using fun i => hπ_surj (qs i).1
          choose y2 hy2 using fun i => hπ_surj (qs i).2
          have hsym0 : (ℰ.quotient θ₀).interp s ∈ (ℰ.quotient θ₀).clone.ops (σ.arity s) :=
            (ℰ.quotient θ₀).interp_mem_clone s
          rw [hclo0] at hsym0
          obtain ⟨c, hcsum, hseq⟩ := mem_affineMalcev_clone_exists_coeffs hsym0
          have hπ_hom : ∀ ws : Fin (σ.arity s) → Quotient θ₀.toSetoid,
              (ℰ.quotient θ).interp s (fun i => π (ws i)) = π ((ℰ.quotient θ₀).interp s ws) := by
            intro ws
            choose zs hzs using fun i => Quotient.exists_rep (ws i)
            have hws : ws = fun i => Quotient.mk θ₀.toSetoid (zs i) := funext fun i => (hzs i).symm
            rw [hws, FinAlg.quotient_interp_mk]
            exact FinAlg.quotient_interp_mk ℰ θ s zs
          have hps1 : (fun i => (ps i).1) = fun i => π (x1 i) := funext fun i => (hx1 i).symm
          have hps2 : (fun i => (ps i).2) = fun i => π (x2 i) := funext fun i => (hx2 i).symm
          have hqs1 : (fun i => (qs i).1) = fun i => π (y1 i) := funext fun i => (hy1 i).symm
          have hqs2 : (fun i => (qs i).2) = fun i => π (y2 i) := funext fun i => (hy2 i).symm
          change diffQ ((ℰ.quotient θ).interp s (fun i => (ps i).1),
              (ℰ.quotient θ).interp s (fun i => (ps i).2)) =
            diffQ ((ℰ.quotient θ).interp s (fun i => (qs i).1),
              (ℰ.quotient θ).interp s (fun i => (qs i).2))
          rw [hps1, hps2, hqs1, hqs2, hπ_hom, hπ_hom, hπ_hom, hπ_hom, hdiff_π, hdiff_π,
            hseq x1, hseq x2, hseq y1, hseq y2]
          -- `π` preserves `x - y + z` and hence `∑ c_i • (x1 i - x2 i) = ∑ c_i • (y1 i - y2 i)` mod
          -- `ker π`!
          have hker_add : ∀ u₁ u₂ v₁ v₂ : Quotient θ₀.toSetoid,
              π u₁ = π v₁ → π u₂ = π v₂ → π (u₁ + u₂) = π (v₁ + v₂) := fun u₁ u₂ v₁ v₂ h1 h2 => by
            have := hπ_mal ![u₁, 0, u₂]; have := hπ_mal ![v₁, 0, v₂]
            simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
            rw [‹π (u₁ + u₂) = _›, ‹π (v₁ + v₂) = _›]; congr 1; ext i; fin_cases i <;> simp [h1, h2]
          have hker_neg : ∀ u v : Quotient θ₀.toSetoid,
              π u = π v → π (-u) = π (-v) := fun u v h1 => by
            have := hπ_mal ![0, u, 0]; have := hπ_mal ![0, v, 0]
            simp only [zero_sub, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val] at *
            rw [‹π (-u) = _›, ‹π (-v) = _›]; congr 1; ext i; fin_cases i <;> simp [h1]
          have hker_zsmul : ∀ (k : ℤ) (u v : Quotient θ₀.toSetoid),
              π u = π v → π (k • u) = π (k • v) := fun k u v huv => by
            induction k using Int.induction_on with
            | zero => simp
            | succ n ih => rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul]
                           exact hker_add _ _ _ _ ih huv
            | pred n ih => rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul]
                           exact hker_add _ _ _ _ ih (hker_neg _ _ huv)
          have hker_sum : ∀ (S : Finset (Fin (σ.arity s)))
              (f₁ f₂ : Fin (σ.arity s) → Quotient θ₀.toSetoid),
              (∀ i ∈ S, π (f₁ i) = π (f₂ i)) → π (∑ i ∈ S, f₁ i) = π (∑ i ∈ S, f₂ i) := by
            intro S; induction S using Finset.induction_on with
            | empty => intros; simp
            | insert k S hk ih =>
              intro f₁ f₂ hf
              rw [Finset.sum_insert hk, Finset.sum_insert hk]
              exact hker_add _ _ _ _ (hf k (Finset.mem_insert_self k S))
                (ih f₁ f₂ fun i hi => hf i (Finset.mem_insert_of_mem hi))
          have hdiff_i : ∀ i : Fin (σ.arity s), π (x1 i - x2 i) = π (y1 i - y2 i) := fun i => by
            have hi : diffQ ((ps i).1, (ps i).2) = diffQ ((qs i).1, (qs i).2) := hpq i
            rw [← hx1 i, ← hx2 i, ← hy1 i, ← hy2 i, hdiff_π, hdiff_π] at hi
            exact hi
          have hsub_eq1 : (∑ i, c i • x1 i) - (∑ i, c i • x2 i) = ∑ i, c i • (x1 i - x2 i) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_sub]
          have hsub_eq2 : (∑ i, c i • y1 i) - (∑ i, c i • y2 i) = ∑ i, c i • (y1 i - y2 i) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_sub]
          rw [hsub_eq1, hsub_eq2]
          exact hker_sum Finset.univ _ _ fun i _ => hker_zsmul (c i) _ _ (hdiff_i i) },
        fun p q => by
          obtain ⟨x, rfl⟩ := hπ_surj p; obtain ⟨y, rfl⟩ := hπ_surj q
          change diffQ (π x, π x) = diffQ (π y, π y)
          rw [hdiff_π, hdiff_π, sub_self, sub_self],
        fun p q r h => by
          obtain ⟨x, rfl⟩ := hπ_surj p; obtain ⟨y, rfl⟩ := hπ_surj q; obtain ⟨z, rfl⟩ := hπ_surj r
          change diffQ (π x, π y) = diffQ (π z, π z) at h
          rw [hdiff_π, hdiff_π, sub_self] at h
          have h1 := hπ_mal ![x - y, 0, y]
          have h2 := hπ_mal ![0, 0, y]
          simp only [sub_zero, sub_add_cancel, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at h1 h2
          rw [h1, h2]; congr 1; ext i; fin_cases i <;> simp [h]⟩
    have hθ_wit : 𝒜.IsAbelianEdgeWitness a b θ := ⟨hθ_max.1, hθ_ab⟩
    obtain ⟨s, fQ, hfQ_eq, hfQ_not⟩ := hact a b θ (Or.inr (Or.inr hθ_wit)) hθ_max
    -- By Theorem 5.12(3), `ℰ/θ ≃ (ZMod p; x - y + z)` for a prime `p`!
    obtain ⟨p, hp, e, hec⟩ := thm_minimaledgesquotients_abelian_maximal hid hMT hθ_wit hθ_max
    let gZ : (Fin (τ.arity s) → ZMod p) → ZMod p := fun u => e (fQ (fun i => e.symm (u i)))
    have hgZ_in : gZ ∈ (FinAlg.ofOp (n := 3) (by decide)
        (fun x : Fin 3 → ZMod p => x 0 - x 1 + x 2)).clone.ops (τ.arity s) := by
      rw [← hec]
      change (fun q => e.symm (gZ (fun i => e (q i)))) ∈ (ℰ.quotient θ).clone.ops (τ.arity s)
      have hfE : ∃ fE, ℰ.TermOp (τ.arity s) fE ∧ ∀ x, (fE x).1 = 𝒢.interp s (fun i => (x i).1) :=
        termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
          (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
      obtain ⟨fE, hfE_term, hfE_eq⟩ := hfE
      obtain ⟨fQ', hfQ'_term, hfQ'_eq⟩ := (ℰ.quotientHom θ).map_termOp hfE_term
      have hfQ_eq' : fQ' = fQ := by
        funext qs
        choose xs hxs using fun i => Quotient.exists_rep (qs i)
        have hqs : qs = fun i => Quotient.mk θ.toSetoid (xs i) := funext fun i => (hxs i).symm
        have hq1 := hfQ'_eq xs; simp only [FinAlg.quotientHom_apply] at hq1
        rw [hqs, ← hq1, ← hfQ_eq xs]
        congr 1; apply Subtype.ext; exact hfE_eq xs
      convert FinAlg.mem_clone_iff.mpr (hfQ_eq' ▸ hfQ'_term) using 1
      funext q; simp [gZ]
    have hgZ_not : ¬ ∃ j : Fin (τ.arity s), ∀ u, gZ u = u j := fun ⟨j, hj⟩ =>
      hfQ_not ⟨j, fun q => e.injective (by simpa [gZ] using hj (fun i => e (q i)))⟩
    have hmalZ := affineMalcev_mem_clone_of_not_proj hp (τ.arity_pos s) hgZ_in hgZ_not
    -- Lift the term tree of `x - y + z` in `gZ` back to a ternary `𝒢`-term operation `pOp`!
    have hlift : ∀ {k : ℕ} {hZ : (Fin k → ZMod p) → ZMod p},
        (FinAlg.ofOp (τ.arity_pos s) gZ).TermOp k hZ →
        ∃ (pOp : (Fin k → A) → A) (hpOp : 𝒢.TermOp k pOp),
          ∀ xs : Fin k → 𝒜.sgPair a b,
            e (Quotient.mk θ.toSetoid ⟨pOp (fun i => (xs i).1),
              (𝒜.sg_isSubuniverse {a, b}).termOp
                (FinAlg.mem_clone_iff.mp (hle k (FinAlg.mem_clone_iff.mpr hpOp)))
                (fun i => (xs i).2)⟩) =
              hZ (fun i => e (Quotient.mk θ.toSetoid (xs i))) := by
      intro k hZ hhZ
      induction hhZ with
      | proj i => exact ⟨fun u => u i, FinAlg.TermOp.proj i, fun _ => rfl⟩
      | @comp sym n hn gs _ ih =>
        cases sym
        choose ps hps_term hps_eq using ih
        refine ⟨fun u => 𝒢.interp s (fun r => ps r u), FinAlg.TermOp.comp s hn hps_term,
          fun xs => ?_⟩
        have h1 := hfQ_eq (fun r => ⟨ps r (fun i => (xs i).1),
          (𝒜.sg_isSubuniverse {a, b}).termOp
            (FinAlg.mem_clone_iff.mp (hle n (FinAlg.mem_clone_iff.mpr (hps_term r))))
            (fun i => (xs i).2)⟩)
        have h2 := congrArg e h1
        change e (Quotient.mk θ.toSetoid ⟨𝒢.interp s (fun r => ps r (fun i => (xs i).1)), _⟩) =
          e (fQ (fun r => Quotient.mk θ.toSetoid ⟨ps r (fun i => (xs i).1), _⟩)) at h2
        rw [h2]; dsimp only [gZ]; congr 1; congr 1; funext r
        dsimp only; rw [← hps_eq r xs, e.symm_apply_apply]
    obtain ⟨pOp, hpOp_term, hpOp_eq⟩ := hlift (FinAlg.mem_clone_iff.mp hmalZ)
    -- `pOp` acts as a projection `j` on `Sg_𝒢(a, b) / α`!
    obtain ⟨j, hj⟩ := hterm_proj hpOp_term
    have haG : a ∈ 𝒢.sgPair a b := 𝒢.left_mem_sgPair a b
    have hbG : b ∈ 𝒢.sgPair a b := 𝒢.right_mem_sgPair a b
    have hθ_ab_ne : ¬ θ.rel ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩ := fun hab =>
      hθ_max.1 (by
        ext u v
        have hsub : 𝒜.IsSubuniverse {z : A | ∃ h : z ∈ 𝒜.sgPair a b,
            θ.rel ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨z, h⟩} := fun s zs hzs =>
          ⟨(𝒜.sg_isSubuniverse {a, b}) s zs (fun i => (hzs i).1), by
            have hc := θ.compat s (fun _ => ⟨a, 𝒜.left_mem_sgPair a b⟩)
              (fun i => ⟨zs i, (hzs i).1⟩) (fun i => (hzs i).2)
            have ha_id : (𝒜.sgPairAlg a b).interp s (fun _ => ⟨a, 𝒜.left_mem_sgPair a b⟩) =
                ⟨a, 𝒜.left_mem_sgPair a b⟩ := Subtype.ext (hid s a)
            rw [ha_id] at hc; exact hc⟩
        have hall : ∀ w : 𝒜.sgPair a b, θ.rel ⟨a, 𝒜.left_mem_sgPair a b⟩ w := fun w =>
          (𝒜.sg_min hsub (by
            rintro z (hz | hz)
            · rw [hz]; exact ⟨𝒜.left_mem_sgPair a b, θ.iseqv.refl _⟩
            · rw [hz]; exact ⟨𝒜.right_mem_sgPair a b, hab⟩) w.2).2
        exact ⟨fun _ => trivial, fun _ => θ.iseqv.trans (θ.iseqv.symm (hall u)) (hall v)⟩)
    -- If `j ≠ 2`, use `c := pOp ![a, a, b] ∈ a/α ∩ b/θ`; if `j = 2`, use `c := pOp ![b, a, a] ∈ a/α
    -- ∩ b/θ`!
    by_cases hj2 : j = 2
    · let c : A := pOp ![b, a, a]
      have hcG : c ∈ 𝒢.sgPair a b :=
        (𝒢.sg_isSubuniverse {a, b}).termOp hpOp_term (x := ![b, a, a])
          (fun i => by fin_cases i; exacts [hbG, haG, haG])
      have hc_α : α.rel ⟨c, hcG⟩ ⟨a, haG⟩ := by
        have h := hj ![⟨b, hbG⟩, ⟨a, haG⟩, ⟨a, haG⟩]
        rw [hj2] at h
        convert h using 1
        · apply Subtype.ext; dsimp only [c]; congr 1; funext i; fin_cases i <;> rfl
        · rfl
      have hc_θ : θ.rel ⟨c, h𝒢_sub_𝒜 hcG⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩ := by
        refine show θ.rel _ _ from Quotient.exact (e.injective ?_)
        have h := hpOp_eq ![⟨b, 𝒜.right_mem_sgPair a b⟩, ⟨a, 𝒜.left_mem_sgPair a b⟩,
          ⟨a, 𝒜.left_mem_sgPair a b⟩]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_add_cancel] at h
        refine (congrArg (fun x => e (Quotient.mk θ.toSetoid x)) ?_).trans h
        apply Subtype.ext; dsimp only [c]; congr 1; funext i; fin_cases i <;> rfl
      have hssub : 𝒢.sgPair c b ⊂ 𝒢.sgPair a b := by
        refine ⟨𝒢.sg_min (𝒢.sg_isSubuniverse {a, b}) (by
            rintro z (hz | hz)
            · rw [hz]; exact hcG
            · rw [hz]; exact hbG),
          fun hle' => hθ_ab_ne ?_⟩
        have hsub : 𝒢.IsSubuniverse {z : A | ∃ h : z ∈ 𝒜.sgPair a b,
            θ.rel ⟨z, h⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩} := fun s zs hzs =>
          ⟨(𝒜.sg_isSubuniverse {a, b}).termOp
            (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
            (fun i => (hzs i).1), by
            have hc := (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
            obtain ⟨fE, hfE_term, hfE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b}) hc
            have hc1 := θ.compat_termOp hfE_term (fun i => (hzs i).2)
            have hid1 : fE (fun _ => ⟨b, 𝒜.right_mem_sgPair a b⟩) = ⟨b, 𝒜.right_mem_sgPair a b⟩ :=
              hfE_term.idempotent hℰid _
            have hc2 : θ.rel (fE (fun i => ⟨zs i, (hzs i).1⟩)) ⟨b, 𝒜.right_mem_sgPair a b⟩ :=
              hid1 ▸ hc1
            exact (show (⟨𝒢.interp s zs, _⟩ : 𝒜.sgPair a b) = fE (fun i => ⟨zs i, (hzs i).1⟩) from
              Subtype.ext (hfE_eq (fun i => ⟨zs i, (hzs i).1⟩)).symm) ▸ hc2⟩
        exact (𝒢.sg_min hsub (by
          rintro z (hz | hz)
          · rw [hz]; exact ⟨h𝒢_sub_𝒜 hcG, hc_θ⟩
          · rw [hz]; exact ⟨𝒜.right_mem_sgPair a b, θ.iseqv.refl _⟩) (hle' haG)).2
      exact hmin_contra ⟨c, hcG⟩ ⟨b, hbG⟩ (fun h => hα_ab (α.iseqv.trans (α.iseqv.symm hc_α) h))
        hssub
    · let c : A := pOp ![a, a, b]
      have hcG : c ∈ 𝒢.sgPair a b :=
        (𝒢.sg_isSubuniverse {a, b}).termOp hpOp_term (x := ![a, a, b])
          (fun i => by fin_cases i; exacts [haG, haG, hbG])
      have hc_α : α.rel ⟨c, hcG⟩ ⟨a, haG⟩ := by
        have h := hj ![⟨a, haG⟩, ⟨a, haG⟩, ⟨b, hbG⟩]
        have harg : (⟨c, hcG⟩ : 𝒢.sgPair a b) =
            ⟨pOp (fun i => ((![⟨a, haG⟩, ⟨a, haG⟩, ⟨b, hbG⟩] : Fin 3 → 𝒢.sgPair a b) i).1),
              (𝒢.sg_isSubuniverse {a, b}).termOp hpOp_term
                (fun i => ((![⟨a, haG⟩, ⟨a, haG⟩, ⟨b, hbG⟩] : Fin 3 → 𝒢.sgPair a b) i).2)⟩ := by
          apply Subtype.ext; dsimp only [c]; congr 1; funext i; fin_cases i <;> rfl
        rw [harg]
        fin_cases j
        · exact h
        · exact h
        · exact (hj2 rfl).elim
      have hc_θ : θ.rel ⟨c, h𝒢_sub_𝒜 hcG⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩ := by
        refine show θ.rel _ _ from Quotient.exact (e.injective ?_)
        have h := hpOp_eq ![⟨a, 𝒜.left_mem_sgPair a b⟩, ⟨a, 𝒜.left_mem_sgPair a b⟩,
          ⟨b, 𝒜.right_mem_sgPair a b⟩]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_self, zero_add] at h
        refine (congrArg (fun x => e (Quotient.mk θ.toSetoid x)) ?_).trans h
        apply Subtype.ext; dsimp only [c]; congr 1; funext i; fin_cases i <;> rfl
      have hssub : 𝒢.sgPair c b ⊂ 𝒢.sgPair a b := by
        refine ⟨𝒢.sg_min (𝒢.sg_isSubuniverse {a, b}) (by
            rintro z (hz | hz)
            · rw [hz]; exact hcG
            · rw [hz]; exact hbG),
          fun hle' => hθ_ab_ne ?_⟩
        have hsub : 𝒢.IsSubuniverse {z : A | ∃ h : z ∈ 𝒜.sgPair a b,
            θ.rel ⟨z, h⟩ ⟨b, 𝒜.right_mem_sgPair a b⟩} := fun s zs hzs =>
          ⟨(𝒜.sg_isSubuniverse {a, b}).termOp
            (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
            (fun i => (hzs i).1), by
            obtain ⟨fE, hfE_term, hfE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
              (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
            have hc1 := θ.compat_termOp hfE_term (fun i => (hzs i).2)
            have hid1 : fE (fun _ => ⟨b, 𝒜.right_mem_sgPair a b⟩) = ⟨b, 𝒜.right_mem_sgPair a b⟩ :=
              hfE_term.idempotent hℰid _
            have hc2 : θ.rel (fE (fun i => ⟨zs i, (hzs i).1⟩)) ⟨b, 𝒜.right_mem_sgPair a b⟩ :=
              hid1 ▸ hc1
            exact (show (⟨𝒢.interp s zs, _⟩ : 𝒜.sgPair a b) = fE (fun i => ⟨zs i, (hzs i).1⟩) from
              Subtype.ext (hfE_eq (fun i => ⟨zs i, (hzs i).1⟩)).symm) ▸ hc2⟩
        exact (𝒢.sg_min hsub (by
          rintro z (hz | hz)
          · rw [hz]; exact ⟨h𝒢_sub_𝒜 hcG, hc_θ⟩
          · rw [hz]; exact ⟨𝒜.right_mem_sgPair a b, θ.iseqv.refl _⟩) (hle' haG)).2
      exact hmin_contra ⟨c, hcG⟩ ⟨b, hbG⟩ (fun h => hα_ab (α.iseqv.trans (α.iseqv.symm hc_α) h))
        hssub
  · -- Case 2: one of `a, b` lies in a proper 3-absorbing subuniverse `C ◁_3 ℰ`!
    -- Show there is a ternary `t ∈ 𝒢.clone.ops 3` witnessing `C ◁_3 ℰ`!
    have hex_t : ∃ (t : (Fin 3 → A) → A) (ht : 𝒢.TermOp 3 t),
        ∀ u : Fin 3 → 𝒜.sgPair a b, (∀ i j : Fin 3, i ≠ j → u i ∈ C ∨ u j ∈ C) →
          (⟨t (fun i => (u i).1), (𝒜.sg_isSubuniverse {a, b}).termOp
            (FinAlg.mem_clone_iff.mp (hle 3 (FinAlg.mem_clone_iff.mpr ht)))
            (fun i => (u i).2)⟩ : 𝒜.sgPair a b) ∈ C := by
      have hCne : C.Nonempty := by
        rcases habC with haC | hbC
        · exact ⟨⟨a, 𝒜.left_mem_sgPair a b⟩, haC⟩
        · exact ⟨⟨b, 𝒜.right_mem_sgPair a b⟩, hbC⟩
      by_cases hC2 : ℰ.Absorbs 2 C
      · -- Subcase 2a: `C ◁_2 ℰ` ⇒ pick an `s`-edge `(x, y)` in `ℰ` going into `C`!
        have hex_out : ∃ z : 𝒜.sgPair a b, z ∉ C := by
          by_contra hall; push Not at hall; exact hCprop (Set.eq_univ_of_forall hall)
        obtain ⟨z₀, hz₀⟩ := hex_out
        obtain ⟨y₀, hy₀C, hxy_s, _⟩ := (prop_inside_abs hℰid hℰMT hCne hz₀).1 hC2
        -- `(z₀.1, y₀.1)` is a minimal semilattice edge of `𝒜` (since `Sg_ℰ(z₀, y₀) ≃ Sg_𝒜(z₀.1,
        -- y₀.1)`)!
        have hzy_s : 𝒜.IsSEdge z₀.1 y₀.1 :=
          (isSEdge_restrict_iff hid hMT (𝒜.sg_isSubuniverse {a, b}) z₀ y₀).mp hxy_s
        obtain ⟨θ, hθ_sem, hθ_min⟩ := hzy_s
        obtain ⟨s, fQ, hfQ_eq, hfQ_not⟩ := hact z₀.1 y₀.1 θ (Or.inl hθ_sem) hθ_min.1
        obtain ⟨⟨e, hea, heb, hec⟩, _, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθ_sem
        let gB : (Fin (τ.arity s) → Bool) → Bool := fun u => e (fQ (fun i => e.symm (u i)))
        have hgB_in : gB ∈ orClone.ops (τ.arity s) := by
          rw [← hec]
          change (fun q => e.symm (gB (fun i => e (q i)))) ∈
            ((𝒜.sgPairAlg z₀.1 y₀.1).quotient θ).clone.ops (τ.arity s)
          obtain ⟨fE, hfE_term, hfE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {z₀.1, y₀.1})
            (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
          obtain ⟨fQ', hfQ'_term, hfQ'_eq⟩ :=
            ((𝒜.sgPairAlg z₀.1 y₀.1).quotientHom θ).map_termOp hfE_term
          have hfQ_eq' : fQ' = fQ := by
            funext qs; choose xs hxs using fun i => Quotient.exists_rep (qs i)
            have hq1 := hfQ'_eq xs; simp only [FinAlg.quotientHom_apply] at hq1
            rw [show qs = fun i => Quotient.mk θ.toSetoid (xs i) from funext fun i => (hxs i).symm,
              ← hq1, ← hfQ_eq xs]
            change Quotient.mk θ.toSetoid (fE xs) = _
            congr 1; apply Subtype.ext; exact hfE_eq xs
          convert FinAlg.mem_clone_iff.mpr (hfQ_eq' ▸ hfQ'_term) using 1
          funext q; simp [gB]
        have hgB_not : ¬ ∃ j : Fin (τ.arity s), ∀ u, gB u = u j := fun ⟨j, hj⟩ =>
          hfQ_not ⟨j, fun q => e.injective (by simpa [gB] using hj (fun i => e (q i)))⟩
        obtain ⟨π, hπ⟩ := exists_orBoolOp_minor_of_not_proj hgB_in hgB_not
        let h : (Fin 2 → A) → A := fun u => 𝒢.interp s (u ∘ π)
        have hh_term : 𝒢.TermOp 2 h :=
          FinAlg.TermOp.comp s (by decide : 0 < 2) (fun i => FinAlg.TermOp.proj (π i))
        have hh_clo : h ∈ 𝒜.clone.ops 2 := hle 2 (FinAlg.mem_clone_iff.mpr hh_term)
        -- `h` restricted to `ℰ` has BOTH coordinates essential (verified on `z₀, y₀` mod `θ`)!
        obtain ⟨hE, hhE_term, hhE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
          (FinAlg.mem_clone_iff.mp hh_clo)
        have hh_zy : ∀ u : Fin 2 → 𝒜.sgPair z₀.1 y₀.1,
            e (Quotient.mk θ.toSetoid ⟨h (fun i => (u i).1),
              (𝒜.sg_isSubuniverse {z₀.1, y₀.1}).termOp (FinAlg.mem_clone_iff.mp hh_clo)
                (fun i => (u i).2)⟩) =
              orBoolOp (fun i => e (Quotient.mk θ.toSetoid (u i))) := fun u => by
          have h1 := congrArg e (hfQ_eq (u ∘ π))
          have h2 := hπ (fun i => e (Quotient.mk θ.toSetoid (u i)))
          rw [← h2]; dsimp only [gB, Function.comp]
          simp only [e.symm_apply_apply]
          exact h1
        have hzy_ne : z₀ ≠ y₀ := fun heq => hz₀ (heq ▸ hy₀C)
        have hhz : h ![z₀.1, z₀.1] = z₀.1 := by
          convert (FinAlg.mem_clone_iff.mp hh_clo).idempotent hid z₀.1 using 1
          congr 1; funext i; fin_cases i <;> rfl
        have hne_01 : h ![z₀.1, y₀.1] ≠ z₀.1 := fun heq => by
          let u : Fin 2 → 𝒜.sgPair z₀.1 y₀.1 :=
            ![⟨z₀.1, 𝒜.left_mem_sgPair _ _⟩, ⟨y₀.1, 𝒜.right_mem_sgPair _ _⟩]
          have h1 := hh_zy u
          have hu1 : (fun i => (u i).1) = ![z₀.1, y₀.1] := funext fun i => by fin_cases i <;> rfl
          have hl : e (Quotient.mk θ.toSetoid ⟨h (fun i => (u i).1),
              (𝒜.sg_isSubuniverse {z₀.1, y₀.1}).termOp (FinAlg.mem_clone_iff.mp hh_clo)
                (fun i => (u i).2)⟩) = false :=
            (congrArg (fun x => e (Quotient.mk θ.toSetoid x))
              (Subtype.ext ((congrArg h hu1).trans heq))).trans hea
          have hr : orBoolOp (fun i => e (Quotient.mk θ.toSetoid (u i))) = true := by
            change (e (𝒜.sgPairLeft z₀.1 y₀.1 θ) || e (𝒜.sgPairRight z₀.1 y₀.1 θ)) = true
            rw [hea, heb]; rfl
          rw [hl, hr] at h1; exact Bool.noConfusion h1
        have hne_10 : h ![y₀.1, z₀.1] ≠ z₀.1 := fun heq => by
          let u : Fin 2 → 𝒜.sgPair z₀.1 y₀.1 :=
            ![⟨y₀.1, 𝒜.right_mem_sgPair _ _⟩, ⟨z₀.1, 𝒜.left_mem_sgPair _ _⟩]
          have h1 := hh_zy u
          have hu1 : (fun i => (u i).1) = ![y₀.1, z₀.1] := funext fun i => by fin_cases i <;> rfl
          have hl : e (Quotient.mk θ.toSetoid ⟨h (fun i => (u i).1),
              (𝒜.sg_isSubuniverse {z₀.1, y₀.1}).termOp (FinAlg.mem_clone_iff.mp hh_clo)
                (fun i => (u i).2)⟩) = false :=
            (congrArg (fun x => e (Quotient.mk θ.toSetoid x))
              (Subtype.ext ((congrArg h hu1).trans heq))).trans hea
          have hr : orBoolOp (fun i => e (Quotient.mk θ.toSetoid (u i))) = true := by
            change (e (𝒜.sgPairRight z₀.1 y₀.1 θ) || e (𝒜.sgPairLeft z₀.1 y₀.1 θ)) = true
            rw [hea, heb]; rfl
          rw [hl, hr] at h1; exact Bool.noConfusion h1
        have hess0 : IsEssentialCoord hE 0 :=
          ⟨![y₀, z₀], ![z₀, z₀], fun j hj => by
            fin_cases j
            · exact (hj rfl).elim
            · rfl, fun heq =>
            hne_10 (by
              have hval := congrArg Subtype.val heq; rw [hhE_eq, hhE_eq] at hval
              have ha1 : (fun i => ((![y₀, z₀] : Fin 2 → 𝒜.Sg {a, b}) i).1) = ![y₀.1, z₀.1] :=
                funext fun i => by fin_cases i <;> rfl
              have ha2 : (fun i => ((![z₀, z₀] : Fin 2 → 𝒜.Sg {a, b}) i).1) = ![z₀.1, z₀.1] :=
                funext fun i => by fin_cases i <;> rfl
              rw [ha1, ha2, hhz] at hval; exact hval)⟩
        have hess1 : IsEssentialCoord hE 1 :=
          ⟨![z₀, y₀], ![z₀, z₀], fun j hj => by
            fin_cases j
            · rfl
            · exact (hj rfl).elim, fun heq =>
            hne_01 (by
              have hval := congrArg Subtype.val heq; rw [hhE_eq, hhE_eq] at hval
              have ha1 : (fun i => ((![z₀, y₀] : Fin 2 → 𝒜.Sg {a, b}) i).1) = ![z₀.1, y₀.1] :=
                funext fun i => by fin_cases i <;> rfl
              have ha2 : (fun i => ((![z₀, z₀] : Fin 2 → 𝒜.Sg {a, b}) i).1) = ![z₀.1, z₀.1] :=
                funext fun i => by fin_cases i <;> rfl
              rw [ha1, ha2, hhz] at hval; exact hval)⟩
        have hCsp : ℰ.IsStronglyProjective C :=
          (thm_bin_abs hℰid hℰMT C).2.2.mp ((thm_bin_abs hℰid hℰMT C).2.1.mp
            ((thm_bin_abs hℰid hℰMT C).1.mp hC2))
        -- Pad `h` to a ternary operation `t(u) := h ![u 0, u 1]`!
        let t : (Fin 3 → A) → A := fun u => h ![u 0, u 1]
        have ht_term : 𝒢.TermOp 3 t := by
          convert FinAlg.TermOp.comp s (by decide : 0 < 3)
            (fun i => FinAlg.TermOp.proj (if π i = 0 then (0 : Fin 3) else 1)) using 1
          funext u; dsimp only [t, h, Function.comp]; congr 1; funext i
          cases hpi : π i using Fin.cases with
          | zero => simp [hpi]
          | succ j => fin_cases j; simp [hpi]
        refine ⟨t, ht_term, fun u hu => ?_⟩
        have heq : (⟨t (fun i => (u i).1), (𝒜.sg_isSubuniverse {a, b}).termOp
            (FinAlg.mem_clone_iff.mp (hle 3 (FinAlg.mem_clone_iff.mpr ht_term)))
            (fun i => (u i).2)⟩ : 𝒜.sgPair a b) = hE ![u 0, u 1] :=
          Subtype.ext ((congrArg h (funext fun i => by fin_cases i <;> rfl)).trans
            (hhE_eq ![u 0, u 1]).symm)
        rw [heq]
        rcases hu 0 1 (by decide) with h0 | h1
        · exact hCsp 2 hE (FinAlg.mem_clone_iff.mpr hhE_term) 0 hess0 ![u 0, u 1] h0
        · exact hCsp 2 hE (FinAlg.mem_clone_iff.mpr hhE_term) 1 hess1 ![u 0, u 1] h1
      · -- Subcase 2b: `C ◁_3 ℰ` is NOT 2-absorbing ⇒ `C` is not stable under some majority edge!
        have hnot_stab : ¬ ℰ.IsStableUnderAllEdges C := fun hst =>
          hC2 ((thm_bin_abs_stable hℰid hℰMT C).mpr hst)
        have hC_sa := (lem_absorption_implies_stable hℰid hℰMT).1 ⟨3, hC3.2⟩
        have hex_maj : ∃ (x y : 𝒜.sgPair a b) (θ : (ℰ.sgPairAlg x y).Congruence),
            ℰ.IsMajorityEdgeWitness x y θ ∧ ¬ ℰ.IsStableUnderWitness C x y θ := by
          by_contra hno_m; push Not at hno_m
          apply hnot_stab
          intro x y θ hθ
          rcases hθ with hsem | hmaj | hab
          · exact hC_sa x y θ (Or.inl hsem)
          · exact hno_m x y θ hmaj
          · exact hC_sa x y θ (Or.inr hab)
        obtain ⟨x₀, y₀, θ₀, hθ₀_maj, hθ₀_not⟩ := hex_maj
        -- Refine `θ₀` to a maximal congruence `θ` on `Sg_𝒜(x₀.1, y₀.1)` (still a majority edge
        -- where `x₀/θ` hits `C` and `y₀/θ` misses `C`? Actually pick `x₁, y₁` minimizing or just
        -- note `θ₀` has `x₀` in a `C`-block and some `w` in a non-`C` block; wait: take ANY maximal
        -- `θ ≥ θ₀`! Wait: since `ℰ.sgPairAlg x₀ y₀ / θ₀` is a 2-element majority algebra by
        -- `thm_minimaledgesquotients_majority`, `θ₀` IS ALREADY MAXIMAL!!).
        -- OH! Check: `Quotient θ₀ ≃ Bool` has 2 elements, so `θ₀` has ONLY 2 blocks, hence `θ₀` IS
        -- MAXIMAL!
        obtain ⟨⟨e₀, he₀x, he₀y, he₀c⟩, _, _⟩ :=
          thm_minimaledgesquotients_majority hℰid hℰMT hθ₀_maj
        -- Transfer `θ₀` from `ℰ.sgPairAlg x₀ y₀` to `𝒜.sgPairAlg x₀.1 y₀.1`!
        have hsg_le : 𝒜.sgPair x₀.1 y₀.1 ⊆ 𝒜.sgPair a b :=
          𝒜.sg_min (𝒜.sg_isSubuniverse {a, b}) (by
            rintro z (rfl | rfl)
            · exact x₀.2
            · exact y₀.2)
        let eXY : 𝒜.sgPair x₀.1 y₀.1 ≃ ℰ.sgPair x₀ y₀ :=
          { toFun := fun z => ⟨⟨z.1, hsg_le z.2⟩, by
              have hS : 𝒜.IsSubuniverse (Subtype.val '' ℰ.sgPair x₀ y₀) :=
                fun s xs hxs => by
                  choose ys hys hyE using hxs
                  refine ⟨ℰ.interp s ys, (ℰ.sg_isSubuniverse _) s ys hys, ?_⟩
                  change 𝒜.interp s (fun i => (ys i).1) = 𝒜.interp s xs
                  congr 1; funext i; exact hyE i
              have hgen' : ({x₀.1, y₀.1} : Set A) ⊆ Subtype.val '' ℰ.sgPair x₀ y₀ := by
                rintro w (hw | hw)
                · rw [hw]; exact ⟨x₀, ℰ.left_mem_sgPair x₀ y₀, rfl⟩
                · rw [hw]; exact ⟨y₀, ℰ.right_mem_sgPair x₀ y₀, rfl⟩
              obtain ⟨w, hw, hwE⟩ := 𝒜.sg_min hS hgen' z.2
              have hze : w = ⟨z.1, hsg_le z.2⟩ := Subtype.ext hwE; rwa [← hze]⟩
            invFun := fun z => ⟨z.1.1, by
              have hS : ℰ.IsSubuniverse {w : 𝒜.sgPair a b | w.1 ∈ 𝒜.sgPair x₀.1 y₀.1} :=
                fun s ws hws => (𝒜.sg_isSubuniverse {x₀.1, y₀.1}) s (fun i => (ws i).1) hws
              exact ℰ.sg_min hS (by
                rintro w (hw | hw)
                · rw [hw]; exact 𝒜.left_mem_sgPair x₀.1 y₀.1
                · rw [hw]; exact 𝒜.right_mem_sgPair x₀.1 y₀.1) z.2⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
        let θ : (𝒜.sgPairAlg x₀.1 y₀.1).Congruence :=
          { rel := fun u v => θ₀.rel (eXY u) (eXY v)
            iseqv := ⟨fun _ => θ₀.iseqv.1 _, fun h => θ₀.iseqv.2 h, fun h1 h2 => θ₀.iseqv.3 h1 h2⟩
            compat := fun s us vs huv => θ₀.compat s (fun i => eXY (us i))
              (fun i => eXY (vs i)) huv }
        let qXY : Quotient θ.toSetoid ≃ Quotient θ₀.toSetoid :=
          { toFun := Quotient.lift (fun u => Quotient.mk θ₀.toSetoid (eXY u))
              (fun _ _ h => Quotient.sound h)
            invFun := Quotient.lift (fun u => Quotient.mk θ.toSetoid (eXY.symm u))
              (fun _ _ h => Quotient.sound (show θ.rel (eXY.symm _) (eXY.symm _) by
                dsimp only [θ]; rw [eXY.apply_symm_apply, eXY.apply_symm_apply]; exact h))
            left_inv := fun q => by induction q using Quotient.ind with | _ u => simp
            right_inv := fun q => by induction q using Quotient.ind with | _ u => simp }
        let e : Quotient θ.toSetoid ≃ Bool := qXY.trans e₀
        have hθ_max : θ.IsMaximal := by
          refine ⟨fun htop => hθ₀_maj.1 (by
              ext u v; have h : θ.rel (eXY.symm u) (eXY.symm v) := by rw [htop]; trivial
              exact ⟨fun _ => trivial, fun _ => by simpa [θ] using h⟩),
            fun η hθlt => ?_⟩
          have hθle : ∀ u v, θ.rel u v → η.rel u v := hθlt.1
          have hex_diff : ∃ u v : 𝒜.sgPair x₀.1 y₀.1, η.rel u v ∧ ¬ θ.rel u v := by
            by_contra hall; push Not at hall
            exact hθlt.2 fun u v h => hall u v h
          obtain ⟨u, v, huv_η, huv_nθ⟩ := hex_diff
          ext w₁ w₂; refine ⟨fun _ => trivial, fun _ => ?_⟩
          -- `e` maps `Quotient θ` bijectively to `Bool`, so `e(u/θ) ≠ e(v/θ)` covers both classes!
          have hne_b : e (Quotient.mk θ.toSetoid u) ≠ e (Quotient.mk θ.toSetoid v) :=
            fun h => huv_nθ (Quotient.exact (e.injective h))
          have hhit : ∀ w : 𝒜.sgPair x₀.1 y₀.1, θ.rel w u ∨ θ.rel w v := fun w => by
            cases hw : e (Quotient.mk θ.toSetoid w) <;>
              cases hu : e (Quotient.mk θ.toSetoid u) <;>
              cases hv : e (Quotient.mk θ.toSetoid v)
            all_goals try (left; exact Quotient.exact (e.injective (hw.trans hu.symm)))
            all_goals try (right; exact Quotient.exact (e.injective (hw.trans hv.symm)))
            all_goals exact (hne_b (hu.trans hv.symm)).elim
          rcases hhit w₁ with h1 | h1 <;> rcases hhit w₂ with h2 | h2
          · exact η.iseqv.trans (hθle _ _ h1) (η.iseqv.symm (hθle _ _ h2))
          · exact η.iseqv.trans (hθle _ _ h1) (η.iseqv.trans huv_η (η.iseqv.symm (hθle _ _ h2)))
          · exact η.iseqv.trans (hθle _ _ h1)
              (η.iseqv.trans (η.iseqv.symm huv_η) (η.iseqv.symm (hθle _ _ h2)))
          · exact η.iseqv.trans (hθle _ _ h1) (η.iseqv.symm (hθle _ _ h2))
        have hθ_maj : 𝒜.IsMajorityEdgeWitness x₀.1 y₀.1 θ := by
          obtain ⟨_, mE, hmE_clo, hmE_maj⟩ := hθ₀_maj
          obtain ⟨m, hm_term, hm_eq⟩ :=
            FinAlg.termOp_of_restrict (𝒜.sg_isSubuniverse {a, b}) (FinAlg.mem_clone_iff.mp hmE_clo)
          refine ⟨hθ_max.1, m, FinAlg.mem_clone_iff.mpr hm_term, fun u v hu hv => ?_⟩
          have h1 := hmE_maj (eXY u) (eXY v)
            (hu.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h))
            (hv.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h))
          refine ⟨?_, ?_, ?_⟩
          · change θ₀.rel (eXY _) (eXY u)
            convert h1.1 using 1
            apply Subtype.ext; apply Subtype.ext
            have h2 := hm_eq ![⟨u.1, hsg_le u.2⟩, ⟨u.1, hsg_le u.2⟩, ⟨v.1, hsg_le v.2⟩]
            exact (congrArg m (funext fun i => by fin_cases i <;> rfl)).trans h2.symm
          · change θ₀.rel (eXY _) (eXY u)
            convert h1.2.1 using 1
            apply Subtype.ext; apply Subtype.ext
            have h2 := hm_eq ![⟨u.1, hsg_le u.2⟩, ⟨v.1, hsg_le v.2⟩, ⟨u.1, hsg_le u.2⟩]
            exact (congrArg m (funext fun i => by fin_cases i <;> rfl)).trans h2.symm
          · change θ₀.rel (eXY _) (eXY u)
            convert h1.2.2 using 1
            apply Subtype.ext; apply Subtype.ext
            have h2 := hm_eq ![⟨v.1, hsg_le v.2⟩, ⟨u.1, hsg_le u.2⟩, ⟨u.1, hsg_le u.2⟩]
            exact (congrArg m (funext fun i => by fin_cases i <;> rfl)).trans h2.symm
        obtain ⟨s, fQ, hfQ_eq, hfQ_not⟩ := hact x₀.1 y₀.1 θ (Or.inr (Or.inl hθ_maj)) hθ_max
        obtain ⟨⟨e', he'x, he'y, he'c⟩, _, _⟩ := thm_minimaledgesquotients_majority hid hMT hθ_maj
        let gB : (Fin (τ.arity s) → Bool) → Bool := fun u => e' (fQ (fun i => e'.symm (u i)))
        have hgB_in : gB ∈ majClone.ops (τ.arity s) := by
          rw [← he'c]
          change (fun q => e'.symm (gB (fun i => e' (q i)))) ∈
            ((𝒜.sgPairAlg x₀.1 y₀.1).quotient θ).clone.ops (τ.arity s)
          obtain ⟨fE, hfE_term, hfE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {x₀.1, y₀.1})
            (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
          obtain ⟨fQ', hfQ'_term, hfQ'_eq⟩ :=
            ((𝒜.sgPairAlg x₀.1 y₀.1).quotientHom θ).map_termOp hfE_term
          have hfQ_eq' : fQ' = fQ := by
            funext qs; choose xs hxs using fun i => Quotient.exists_rep (qs i)
            have hq1 := hfQ'_eq xs; simp only [FinAlg.quotientHom_apply] at hq1
            rw [show qs = fun i => Quotient.mk θ.toSetoid (xs i) from funext fun i => (hxs i).symm,
              ← hq1, ← hfQ_eq xs]
            change Quotient.mk θ.toSetoid (fE xs) = _
            congr 1; apply Subtype.ext; exact hfE_eq xs
          convert FinAlg.mem_clone_iff.mpr (hfQ_eq' ▸ hfQ'_term) using 1
          funext q; simp [gB]
        have hgB_not : ¬ ∃ j : Fin (τ.arity s), ∀ u, gB u = u j := fun ⟨j, hj⟩ =>
          hfQ_not ⟨j, fun q => e'.injective (by simpa [gB] using hj (fun i => e' (q i)))⟩
        obtain ⟨π, hπ⟩ := exists_majBoolOp_minor_of_not_proj hgB_in hgB_not
        let t : (Fin 3 → A) → A := fun u => 𝒢.interp s (u ∘ π)
        have ht_term : 𝒢.TermOp 3 t :=
          FinAlg.TermOp.comp s (by decide : 0 < 3) (fun i => FinAlg.TermOp.proj (π i))
        have ht_clo : t ∈ 𝒜.clone.ops 3 := hle 3 (FinAlg.mem_clone_iff.mpr ht_term)
        -- By Theorem C.6 (`thm_tomajclone`), `t|_ℰ ~_C g'` for some `g' ∈ majClone.ops 3`!
        obtain ⟨Φ, hΦmaj, hΦsim, _⟩ := thm_tomajclone hℰid hℰMT
        obtain ⟨tE, htE_term, htE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
          (FinAlg.mem_clone_iff.mp ht_clo)
        have htE_clo : tE ∈ ℰ.clone.ops 3 := FinAlg.mem_clone_iff.mpr htE_term
        have hsimC : FinAlg.SimB C tE (Φ 3 tE) := hΦsim 3 tE htE_clo C hC3
        -- `Φ 3 tE` cannot be a projection (because `t` acts as `majBoolOp` on `Sg(x₀, y₀)/θ`,
        -- while `x₀/θ` hits `C` and the other block misses `C`!).
        have hΦ_maj : Φ 3 tE = FinAlg.majBoolOp := by
          rcases majClone_ternary_cases (hΦmaj 3 tE htE_clo) with hmaj | ⟨k₀, hk₀⟩
          · exact hmaj
          · exfalso
            -- From `¬ IsStableUnderWitness C x₀ y₀ θ₀`, pick `c₀ ∈ x₀/θ₀ ∩ C` and `w₀` with
            -- `w₀/θ₀ ∩ C = ∅`!
            have hθ₀_not' : (∃ x : ℰ.sgPair x₀ y₀, θ₀.rel ⟨x₀, ℰ.left_mem_sgPair x₀ y₀⟩ x ∧
                x.1 ∈ C) ∧ ∃ w : ℰ.sgPair x₀ y₀, ∀ z : ℰ.sgPair x₀ y₀, θ₀.rel w z → z.1 ∉ C := by
              by_contra hall; push Not at hall; exact hθ₀_not hall
            obtain ⟨⟨c₀, hc₀_rel, hc₀_C⟩, w₀, hw₀_no⟩ := hθ₀_not'
            have hcw_ne : ¬ θ₀.rel c₀ w₀ := fun h =>
              hw₀_no c₀ (θ₀.iseqv.symm h) hc₀_C
            let c₁ : 𝒜.sgPair x₀.1 y₀.1 := eXY.symm c₀
            let w₁ : 𝒜.sgPair x₀.1 y₀.1 := eXY.symm w₀
            have ht_maj_θ : ∀ u : Fin 3 → 𝒜.sgPair x₀.1 y₀.1,
                e' (Quotient.mk θ.toSetoid ⟨t (fun i => (u i).1),
                  (𝒜.sg_isSubuniverse {x₀.1, y₀.1}).termOp (FinAlg.mem_clone_iff.mp ht_clo)
                    (fun i => (u i).2)⟩) =
                  FinAlg.majBoolOp (fun i => e' (Quotient.mk θ.toSetoid (u i))) := fun u => by
              have h1 := congrArg e' (hfQ_eq (u ∘ π))
              have h2 := hπ (fun i => e' (Quotient.mk θ.toSetoid (u i)))
              rw [← h2]; dsimp only [gB, Function.comp]
              simp only [e'.symm_apply_apply]
              exact h1
            -- Evaluate `t` on tuple with `c₀` at `k₀` and `w₀` at the other two positions!
            let uA : Fin 3 → 𝒜.sgPair x₀.1 y₀.1 := fun i => if i = k₀ then c₁ else w₁
            let uE : Fin 3 → 𝒜.sgPair a b := fun i => (eXY (uA i)).1
            have hmemC : tE uE ∈ C := by
              refine hsimC uE (fun i => decide (uE i ∈ C)) (fun i => by simp) ?_
              rw [hk₀]; simp only [uE, uA, ↓reduceIte, decide_eq_true_eq]
              have : eXY c₁ = c₀ := eXY.apply_symm_apply c₀
              rw [this]; exact hc₀_C
            have ht_val : e' (Quotient.mk θ.toSetoid ⟨t (fun i => (uA i).1),
                (𝒜.sg_isSubuniverse {x₀.1, y₀.1}).termOp (FinAlg.mem_clone_iff.mp ht_clo)
                  (fun i => (uA i).2)⟩) = e' (Quotient.mk θ.toSetoid w₁) := by
              rw [ht_maj_θ uA]
              fin_cases k₀
              · change FinAlg.majBoolOp ![e' (Quotient.mk θ.toSetoid c₁),
                  e' (Quotient.mk θ.toSetoid w₁), e' (Quotient.mk θ.toSetoid w₁)] = _
                cases e' (Quotient.mk θ.toSetoid c₁) <;>
                  cases e' (Quotient.mk θ.toSetoid w₁) <;> rfl
              · change FinAlg.majBoolOp ![e' (Quotient.mk θ.toSetoid w₁),
                  e' (Quotient.mk θ.toSetoid c₁), e' (Quotient.mk θ.toSetoid w₁)] = _
                cases e' (Quotient.mk θ.toSetoid c₁) <;>
                  cases e' (Quotient.mk θ.toSetoid w₁) <;> rfl
              · change FinAlg.majBoolOp ![e' (Quotient.mk θ.toSetoid w₁),
                  e' (Quotient.mk θ.toSetoid w₁), e' (Quotient.mk θ.toSetoid c₁)] = _
                cases e' (Quotient.mk θ.toSetoid c₁) <;>
                  cases e' (Quotient.mk θ.toSetoid w₁) <;> rfl
            have hrel_w : θ₀.rel w₀ (eXY ⟨t (fun i => (uA i).1),
                (𝒜.sg_isSubuniverse {x₀.1, y₀.1}).termOp (FinAlg.mem_clone_iff.mp ht_clo)
                  (fun i => (uA i).2)⟩) := by
              have h1 := Quotient.exact (e'.injective ht_val)
              have h2 : θ₀.rel (eXY ⟨t (fun i => (uA i).1),
                  (𝒜.sg_isSubuniverse {x₀.1, y₀.1}).termOp (FinAlg.mem_clone_iff.mp ht_clo)
                    (fun i => (uA i).2)⟩) (eXY w₁) := h1
              rw [eXY.apply_symm_apply w₀] at h2
              exact θ₀.iseqv.symm h2
            have heq_tE : (eXY ⟨t (fun i => (uA i).1),
                (𝒜.sg_isSubuniverse {x₀.1, y₀.1}).termOp (FinAlg.mem_clone_iff.mp ht_clo)
                  (fun i => (uA i).2)⟩).1 = tE uE := by
              apply Subtype.ext
              change t (fun i => (uA i).1) = (tE uE).1
              rw [htE_eq uE]; rfl
            exact hw₀_no _ hrel_w (heq_tE ▸ hmemC)
        refine ⟨t, ht_term, fun u hu => ?_⟩
        have heq : (⟨t (fun i => (u i).1),
            (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp ht_clo)
              (fun i => (u i).2)⟩ : 𝒜.sgPair a b) = tE u :=
          Subtype.ext (htE_eq u).symm
        rw [heq]
        refine hsimC u (fun i => decide (u i ∈ C)) (fun i => by simp) ?_
        rw [hΦ_maj]
        rcases hu 0 1 (by decide) with h0 | h1
        · rcases hu 1 2 (by decide) with h1' | h2
          · simp [FinAlg.majBoolOp_eq, h0, h1']
          · simp [FinAlg.majBoolOp_eq, h0, h2]
        · rcases hu 0 2 (by decide) with h0 | h2
          · simp [FinAlg.majBoolOp_eq, h0, h1]
          · simp [FinAlg.majBoolOp_eq, h1, h2]
    obtain ⟨t, ht_term, ht_absC⟩ := hex_t
    obtain ⟨j, hj⟩ := hterm_proj ht_term
    have haG : a ∈ 𝒢.sgPair a b := 𝒢.left_mem_sgPair a b
    have hbG : b ∈ 𝒢.sgPair a b := 𝒢.right_mem_sgPair a b
    -- WLOG `a ∈ C` (symmetrically `b ∈ C`): then `b ∉ C` (since `C` is proper and `Sg_𝒜(a, b) =
    -- ℰ`)!
    have hfin_step : ∀ (x y : A) (hxG : x ∈ 𝒢.sgPair a b) (hyG : y ∈ 𝒢.sgPair a b)
        (hxE : x ∈ 𝒜.sgPair a b) (hyE : y ∈ 𝒜.sgPair a b),
        ¬ α.rel ⟨x, hxG⟩ ⟨y, hyG⟩ →
        (⟨x, hxE⟩ : 𝒜.sgPair a b) ∈ C → (⟨y, hyE⟩ : 𝒜.sgPair a b) ∉ C → False := by
      intro x y hxG hyG hxE hyE hxy_α hxC hyC
      let uG : Fin 3 → 𝒢.sgPair a b := fun i => if i = j then ⟨y, hyG⟩ else ⟨x, hxG⟩
      let uE : Fin 3 → 𝒜.sgPair a b := fun i => if i = j then ⟨y, hyE⟩ else ⟨x, hxE⟩
      let c : A := t (fun i => (uG i).1)
      have hcG : c ∈ 𝒢.sgPair a b :=
        (𝒢.sg_isSubuniverse {a, b}).termOp ht_term (fun i => (uG i).2)
      have hc_α : α.rel ⟨c, hcG⟩ ⟨y, hyG⟩ := by
        have h := hj uG; simpa [uG, c] using h
      have hc_C : (⟨c, h𝒢_sub_𝒜 hcG⟩ : 𝒜.sgPair a b) ∈ C := by
        have h := ht_absC uE fun i₁ i₂ hne => by
          by_cases h1 : i₁ = j
          · right; have h2 : i₂ ≠ j := fun he => hne (h1.trans he.symm)
            simp [uE, h2, hxC]
          · left; simp [uE, h1, hxC]
        convert h using 1; apply Subtype.ext; dsimp only [c, uG, uE]
        congr 1; funext i; split_ifs <;> rfl
      have hssub : 𝒢.sgPair x c ⊂ 𝒢.sgPair a b := by
        refine ⟨𝒢.sg_min (𝒢.sg_isSubuniverse {a, b}) (by
            rintro z (hz | hz)
            · rw [hz]; exact hxG
            · rw [hz]; exact hcG),
          fun hle' => hyC ?_⟩
        have hsub : 𝒢.IsSubuniverse {z : A | ∃ h : z ∈ 𝒜.sgPair a b, (⟨z, h⟩ : 𝒜.sgPair a b) ∈ C} :=
          fun s zs hzs =>
            ⟨(𝒜.sg_isSubuniverse {a, b}).termOp
              (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
              (fun i => (hzs i).1), by
              obtain ⟨fE, hfE_term, hfE_eq⟩ := termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b})
                (FinAlg.mem_clone_iff.mp (hle (τ.arity s) (𝒢.interp_mem_clone s)))
              have hc1 := hC3.1.termOp hfE_term (x := fun i => ⟨zs i, (hzs i).1⟩)
                (fun i => (hzs i).2)
              exact (show (⟨𝒢.interp s zs, _⟩ : 𝒜.sgPair a b) = fE (fun i => ⟨zs i, (hzs i).1⟩) from
                Subtype.ext (hfE_eq (fun i => ⟨zs i, (hzs i).1⟩)).symm) ▸ hc1⟩
        exact (𝒢.sg_min hsub (by
          rintro z (hz | hz)
          · rw [hz]; exact ⟨hxE, hxC⟩
          · rw [hz]; exact ⟨h𝒢_sub_𝒜 hcG, hc_C⟩) (hle' hyG)).2
      exact hmin_contra ⟨x, hxG⟩ ⟨c, hcG⟩
        (fun h => hxy_α (α.iseqv.trans h hc_α)) hssub
    rcases habC with haC | hbC
    · have hbnotC : (⟨b, 𝒜.right_mem_sgPair a b⟩ : 𝒜.sgPair a b) ∉ C := fun hbC =>
        hCprop (Set.Subset.antisymm (Set.subset_univ _) (hℰgen ▸ ℰ.sg_min hC3.1 (by
          rintro z (rfl | rfl)
          · exact haC
          · exact hbC)))
      exact hfin_step a b haG hbG (𝒜.left_mem_sgPair a b) (𝒜.right_mem_sgPair a b)
        hα_ab haC hbnotC
    · have hanotC : (⟨a, 𝒜.left_mem_sgPair a b⟩ : 𝒜.sgPair a b) ∉ C := fun haC =>
        hCprop (Set.Subset.antisymm (Set.subset_univ _) (hℰgen ▸ ℰ.sg_min hC3.1 (by
          rintro z (rfl | rfl)
          · exact haC
          · exact hbC)))
      exact hfin_step b a hbG haG (𝒜.right_mem_sgPair a b) (𝒜.left_mem_sgPair a b)
        (fun h => hα_ab (α.iseqv.symm h)) hbC hanotC

/-- Theorem 5.23 (`thm:single_operation_generates`): if `𝒜` is a finite idempotent minimal Taylor
algebra and `f ∈ Clo₃(𝒜)` satisfies the first three items of Theorem 5.22 (acting as `x ∨ y ∨ z` on
every semilattice edge quotient, as a majority operation on every majority edge quotient, and as a
Mal'cev operation on every abelian edge quotient), then `f` generates the entire clone `Clo(𝒜)`. -/
theorem thm_single_operation_generates {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {f : (Fin 3 → A) → A} (hf : f ∈ 𝒜.clone.ops 3)
    (hsem : ∀ (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence),
      𝒜.IsSemilatticeEdgeWitness a b θ →
      ∀ (fQ : (Fin 3 → Quotient θ.toSetoid) → Quotient θ.toSetoid),
        (∀ x : Fin 3 → 𝒜.sgPair a b,
          Quotient.mk θ.toSetoid ⟨f (fun i => (x i).1),
            (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf) (fun i => (x i).2)⟩ =
            fQ (fun i => Quotient.mk θ.toSetoid (x i))) →
        ∀ (e : Quotient θ.toSetoid ≃ Bool),
          e (𝒜.sgPairLeft a b θ) = false → e (𝒜.sgPairRight a b θ) = true →
          ∀ u : Fin 3 → Quotient θ.toSetoid,
            e (fQ u) = (e (u 0) || e (u 1) || e (u 2)))
    (hmaj : ∀ (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence),
      𝒜.IsMajorityEdgeWitness a b θ →
      ∀ (fQ : (Fin 3 → Quotient θ.toSetoid) → Quotient θ.toSetoid),
        (∀ x : Fin 3 → 𝒜.sgPair a b,
          Quotient.mk θ.toSetoid ⟨f (fun i => (x i).1),
            (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf) (fun i => (x i).2)⟩ =
            fQ (fun i => Quotient.mk θ.toSetoid (x i))) →
        IsMajorityOp fQ)
    (hab : ∀ (a b : A) (θ : (𝒜.sgPairAlg a b).Congruence),
      𝒜.IsAbelianEdgeWitness a b θ →
      ∀ (fQ : (Fin 3 → Quotient θ.toSetoid) → Quotient θ.toSetoid),
        (∀ x : Fin 3 → 𝒜.sgPair a b,
          Quotient.mk θ.toSetoid ⟨f (fun i => (x i).1),
            (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf) (fun i => (x i).2)⟩ =
            fQ (fun i => Quotient.mk θ.toSetoid (x i))) →
        IsMalcevOp fQ) :
    (FinAlg.ofOp (by decide : 0 < 3) f).clone = 𝒜.clone := by
  let 𝒢 := FinAlg.ofOp (by decide : 0 < 3) f
  have hle : 𝒢.clone ≤ 𝒜.clone := FinAlg.clone_le_iff.mpr fun _ => hf
  refine thm_real_single_operation_generates hid hMT hle fun a b θ hθ hθmax => ?_
  obtain ⟨fE, hfE_term, hfE_eq⟩ :=
    termOp_restrict_spec (𝒜.sg_isSubuniverse {a, b}) (FinAlg.mem_clone_iff.mp hf)
  obtain ⟨fQ, _, hfQ_eq⟩ := ((𝒜.sgPairAlg a b).quotientHom θ).map_termOp hfE_term
  have hfQ_spec : ∀ x : Fin 3 → 𝒜.sgPair a b,
      Quotient.mk θ.toSetoid ⟨f (fun i => (x i).1),
        (𝒜.sg_isSubuniverse {a, b}).termOp (FinAlg.mem_clone_iff.mp hf) (fun i => (x i).2)⟩ =
        fQ (fun i => Quotient.mk θ.toSetoid (x i)) := fun x => by
    have h := hfQ_eq x
    simp only [FinAlg.quotientHom_apply] at h
    rw [← h]; congr 1; apply Subtype.ext; exact (hfE_eq x).symm
  refine ⟨PUnit.unit, fQ, hfQ_spec, fun ⟨j, hj⟩ => ?_⟩
  have hne : 𝒜.sgPairLeft a b θ ≠ 𝒜.sgPairRight a b θ := fun heq => hθmax.1 (by
    ext u v
    have hsub : 𝒜.IsSubuniverse {z : A | ∃ h : z ∈ 𝒜.sgPair a b,
        θ.rel ⟨a, 𝒜.left_mem_sgPair a b⟩ ⟨z, h⟩} := fun s zs hzs =>
      ⟨(𝒜.sg_isSubuniverse {a, b}) s zs (fun i => (hzs i).1), by
        have hc := θ.compat s (fun _ => ⟨a, 𝒜.left_mem_sgPair a b⟩)
          (fun i => ⟨zs i, (hzs i).1⟩) (fun i => (hzs i).2)
        have ha_id : (𝒜.sgPairAlg a b).interp s (fun _ => ⟨a, 𝒜.left_mem_sgPair a b⟩) =
            ⟨a, 𝒜.left_mem_sgPair a b⟩ := Subtype.ext (hid s a)
        rw [ha_id] at hc; exact hc⟩
    have hall : ∀ w : 𝒜.sgPair a b, θ.rel ⟨a, 𝒜.left_mem_sgPair a b⟩ w := fun w =>
      (𝒜.sg_min hsub (by
        rintro z (rfl | rfl)
        · exact ⟨𝒜.left_mem_sgPair _ _, θ.iseqv.refl _⟩
        · exact ⟨𝒜.right_mem_sgPair _ _, Quotient.exact heq⟩) w.2).2
    exact ⟨fun _ => trivial, fun _ => θ.iseqv.trans (θ.iseqv.symm (hall u)) (hall v)⟩)
  let qa := 𝒜.sgPairLeft a b θ
  let qb := 𝒜.sgPairRight a b θ
  suffices hno_proj : ∀ k : Fin 3, (∀ u : Fin 3 → Quotient θ.toSetoid, fQ u = u k) → False from
    hno_proj j hj
  intro k hk
  rcases hθ with hθs | hθm | hθa
  · obtain ⟨⟨e, hea, heb, _⟩, _, _⟩ := thm_minimaledgesquotients_semilattice hid hMT hθs
    have hact := hsem a b θ hθs fQ hfQ_spec e hea heb
    let u : Fin 3 → Quotient θ.toSetoid := fun i => if i = k then qa else qb
    have h1 := hact u
    rw [hk u] at h1
    fin_cases k <;> simp [u, qa, qb, hea, heb] at h1
  · have hact := hmaj a b θ hθm fQ hfQ_spec qb qa
    fin_cases k
    · exact hne ((hk ![qa, qb, qb]).symm.trans hact.2.2)
    · exact hne ((hk ![qb, qa, qb]).symm.trans hact.2.1)
    · exact hne ((hk ![qb, qb, qa]).symm.trans hact.1)
  · have hact := hab a b θ hθa fQ hfQ_spec qa qb
    fin_cases k
    · exact hne ((hk ![qa, qa, qb]).symm.trans hact.2)
    · exact hne ((hk ![qb, qa, qa]).symm.trans hact.1)
    · exact hne ((hk ![qb, qa, qa]).symm.trans hact.1)

end

end Papers.arxiv_2104_11808
