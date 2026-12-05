module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02591.Defs

/-!
# Deterministic Bounds and Oriented Tight Twins

Deterministic foundations for Section 6 (``) of Dudek, Grytczuk, and Ruciński
(*Tight multiple twins in permutations*, `arXiv:2105.02591`):

1. **Pigeonhole lower bound on $r_{bt}^{(k)}(n)$ (`le_minMaxBlockTwinMult`)**:
   $\lfloor (n / k - 1) / k! \rfloor + 1 \le r_{bt}^{(k)}(n)$ for $1 \le k \le n$.
2. **Exact value of $r_{bt}^{(2)}(n)$ (`minMaxBlockTwinMult_two`)**:
   $r_{bt}^{(2)}(n) = \lfloor (n + 2) / 4 \rfloor$ for all $n \ge 2$, via the alternating
   permutation $\pi(0) < \pi(1) < \pi(2) > \pi(3) > \pi(4) < \pi(5) < \pi(6) > \pi(7) \cdots$.
3. **Oriented tight $r$-twins and bipartite matching bridge**:
   `HasOrientedTightRTwins`, `patAsc`, `patDesc`,
   `hasOrientedTightRTwins_patAsc_of_bipartite_matching`, and reversal symmetry `revPermFin`.

## Main declarations

- `le_minMaxBlockTwinMult`, `altUpDownSeq`, `altUpDownSeq_injective`, `altUpDown`,
  `minMaxBlockTwinMult_two`
- `HasOrientedTightRTwins`, `patAsc`, `patDesc`, `hasTightRTwins_of_oriented`,
  `maxTightTwinMult_two_eq_of_hasTightRTwins`,
  `hasOrientedTightRTwins_patAsc_of_bipartite_matching`,
  `revPermFin`, `hasOrientedTightRTwins_patDesc_iff`

## Source correspondence & errata

- `main.tex` (`arXiv:2105.02591`): Section 6 (``).
  Source discrepancies: None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2105_02591

/-! ### 1. Deterministic Bounds on $r_{bt}^{(k)}(n)$ and $r_{bt}^{(2)}(n)$ -/

section DeterministicBounds
private lemma le_minMaxBlockTwinMult_iff (k n r : ℕ) :
    r ≤ minMaxBlockTwinMult k n ↔ ∀ π : Equiv.Perm (Fin n), r ≤ maxBlockTwinMult k π := by
  rw [minMaxBlockTwinMult_def]
  generalize hS : (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦ maxBlockTwinMult k π) = S
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty
    (⟨maxBlockTwinMult k 1, hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩ : S.Nonempty)
  rw [hm, WithTop.untopD_coe]
  refine ⟨fun hrm π ↦ hrm.trans ?_, fun hall ↦ ?_⟩
  · have hle := Finset.min_le (hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ π))
    rw [hm] at hle; exact WithTop.coe_le_coe.mp hle
  · obtain ⟨π₀, _, hπ₀⟩ := Finset.mem_image.mp (hS ▸ Finset.mem_of_min hm)
    rw [← hπ₀]; exact hall π₀
private lemma minMaxBlockTwinMult_lt_iff (k n r : ℕ) :
    minMaxBlockTwinMult k n < r ↔ ∃ π : Equiv.Perm (Fin n), maxBlockTwinMult k π < r := by
  rw [← not_le, le_minMaxBlockTwinMult_iff]; push Not; rfl
private lemma exists_fiber_ge_of_mul_lt {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (r : ℕ) (hlt : Fintype.card β * (r - 1) < Fintype.card α) :
    ∃ y : β, r ≤ #(Finset.univ.filter fun x : α ↦ f x = y) := by
  by_contra hall; push Not at hall
  have hsum : ∑ y : β, #(Finset.univ.filter fun x : α ↦ f x = y) ≤ Fintype.card β * (r - 1) :=
    (Finset.sum_le_sum fun y _ ↦ (by have := hall y; omega :
      #(Finset.univ.filter fun x : α ↦ f x = y) ≤ r - 1)).trans
      (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
  have heq : ∑ y : β, #(Finset.univ.filter fun x : α ↦ f x = y) = Fintype.card α := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (f x)), Finset.card_univ]
  omega
private lemma hasBlockRTwins_of_pigeonhole {r k n : ℕ}
    (hn : k * ((r - 1) * k.factorial + 1) ≤ n) (π : Equiv.Perm (Fin n)) :
    HasBlockRTwins π r k := by
  classical
  let M : ℕ := (r - 1) * k.factorial + 1
  have hblock_bound : ∀ m : Fin M, m.1 * k + k ≤ n := fun m ↦ by
    have hmul : (m.1 + 1) * k ≤ M * k := Nat.mul_le_mul_right k m.2
    have hcomm : M * k = k * ((r - 1) * k.factorial + 1) := by dsimp only [M]; ring
    nlinarith
  let blockEmb : Fin M → (Fin k ↪o Fin n) := fun m ↦ shiftEmb (m.1 * k) (hblock_bound m)
  let stdMap : Fin M → Equiv.Perm (Fin k) := fun m ↦
    standardize (fun i : Fin k ↦ π (blockEmb m i))
      (fun i j hij ↦ (blockEmb m).injective (π.injective hij))
  have hlt : Fintype.card (Equiv.Perm (Fin k)) * (r - 1) < Fintype.card (Fin M) := by
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; dsimp only [M]
    nlinarith [Nat.factorial_pos k]
  obtain ⟨σ, hr_le_fib⟩ := exists_fiber_ge_of_mul_lt stdMap r hlt
  let fib := (Finset.univ : Finset (Fin M)).filter fun m ↦ stdMap m = σ
  let pick : Fin r → Fin M := fun a ↦ (fib.orderIsoOfFin rfl ⟨a.1, lt_of_lt_of_le a.2 hr_le_fib⟩).1
  have hpick_mem : ∀ a : Fin r, pick a ∈ fib := fun a ↦
    (fib.orderIsoOfFin rfl ⟨a.1, lt_of_lt_of_le a.2 hr_le_fib⟩).2
  have hpick_inj : Function.Injective pick := fun a b hab ↦
    Fin.ext (Fin.mk.inj ((fib.orderIsoOfFin rfl).injective (Subtype.ext hab)))
  refine ⟨fun a ↦ blockEmb (pick a), fun a ↦ isBlockEmb_shiftEmb _ _, fun a b hab ↦ ?_,
    fun a b ↦ ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have hj' : (pick b).1 * k + j.1 = (pick a).1 * k + i.1 := Fin.mk.inj hj
    have hi : i.1 < k := i.2; have hjk : j.1 < k := j.2
    exact hab (hpick_inj (Fin.ext (by nlinarith)))
  · have hstd_a : stdMap (pick a) = σ := (Finset.mem_filter.mp (hpick_mem a)).2
    have hstd_b : stdMap (pick b) = σ := (Finset.mem_filter.mp (hpick_mem b)).2
    have hsim_a := similar_standardize_comp (fun i : Fin k ↦ π (blockEmb (pick a) i))
      (fun i j hij ↦ (blockEmb (pick a)).injective (π.injective hij)) id
    have hsim_b := similar_standardize_comp (fun i : Fin k ↦ π (blockEmb (pick b) i))
      (fun i j hij ↦ (blockEmb (pick b)).injective (π.injective hij)) id
    refine hsim_a.symm.trans (Similar.trans (fun i j ↦ ?_) hsim_b)
    dsimp only [Function.comp_def, id_eq]
    change stdMap (pick a) i < stdMap (pick a) j ↔ stdMap (pick b) i < stdMap (pick b) j
    rw [hstd_a, hstd_b]

/-- **Pigeonhole lower bound on $r_{bt}^{(k)}(n)$**: for $1 \le k \le n$,
$\lfloor (n / k - 1) / k! \rfloor + 1 \le r_{bt}^{(k)}(n)$. -/
theorem le_minMaxBlockTwinMult {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n / k - 1) / k.factorial) + 1 ≤ minMaxBlockTwinMult k n := by
  set r : ℕ := ((n / k - 1) / k.factorial) + 1; have hr : 1 ≤ r := Nat.succ_pos _
  have hdiv1 : (r - 1) * k.factorial ≤ n / k - 1 := Nat.div_mul_le_self (n / k - 1) k.factorial
  have hnk_pos : 1 ≤ n / k := Nat.div_pos hkn (by omega)
  have hmul : k * ((r - 1) * k.factorial + 1) ≤ n :=
    (Nat.mul_le_mul_left k (by omega)).trans (Nat.mul_div_le n k)
  rw [le_minMaxBlockTwinMult_iff]; intro π; rw [le_maxBlockTwinMult_iff hk hr]
  exact hasBlockRTwins_of_pigeonhole hmul π

/-- Auxiliary injective sequence on `ℕ` alternating ascents of length `2` and descents of
length `2`. -/
def altUpDownSeq (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i % 4 = 2 then i + 2 else if i % 4 = 0 then i - 2 else i

/-- `altUpDownSeq` is injective on `ℕ`. -/
lemma altUpDownSeq_injective : Function.Injective altUpDownSeq := by
  intro i j hij; dsimp only [altUpDownSeq] at hij; split_ifs at hij <;> omega
private lemma altUpDownSeq_step_lt_iff (i : ℕ) :
    altUpDownSeq i < altUpDownSeq (i + 1) ↔ i % 4 < 2 := by
  rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h | h | h | h
  · by_cases hi0 : i = 0
    · subst hi0; decide
    · simp [altUpDownSeq, hi0, h, (by omega : (i + 1) % 4 = 1)]
  · have hi0 : i ≠ 0 := by omega
    simp [altUpDownSeq, hi0, h, (by omega : (i + 1) % 4 = 2)]; omega
  · have hi0 : i ≠ 0 := by omega
    simp [altUpDownSeq, hi0, h, (by omega : (i + 1) % 4 = 3)]
  · have hi0 : i ≠ 0 := by omega
    simp [altUpDownSeq, hi0, h, (by omega : (i + 1) % 4 = 0)]

/-- Explicit permutation $\pi \in S_n$ with alternating ascents and descents
$\pi(0) < \pi(1) < \pi(2) > \pi(3) > \pi(4) < \pi(5) < \pi(6) > \pi(7) \cdots$. -/
noncomputable def altUpDown (n : ℕ) : Equiv.Perm (Fin n) :=
  standardize (fun i : Fin n ↦ altUpDownSeq i.1)
    (fun _ _ hij ↦ Fin.ext (altUpDownSeq_injective hij))
private lemma altUpDown_step_lt_iff {n : ℕ} (i : ℕ) (hi : i + 1 < n) :
    altUpDown n ⟨i, by omega⟩ < altUpDown n ⟨i + 1, hi⟩ ↔ i % 4 < 2 := by
  rw [altUpDown]; exact (standardize_lt_iff _ _ _ _).trans (altUpDownSeq_step_lt_iff i)
private lemma not_hasBlockRTwins_altUpDown (n : ℕ) :
    ¬ HasBlockRTwins (altUpDown n) ((n + 2) / 4 + 1) 2 := by
  set r : ℕ := (n + 2) / 4 + 1; rintro ⟨emb, hblk, hdisj, hsim⟩
  choose s hs hemb using fun a ↦ exists_shiftEmb_of_isBlockEmb (by decide : 1 ≤ 2) (hblk a)
  have hs_sep : ∀ a b : Fin r, a ≠ b → s a + 2 ≤ s b ∨ s b + 2 ≤ s a := fun a b hab ↦ by
    have hd := Set.disjoint_left.mp (hdisj a b hab)
    have h00 : s a ≠ s b := fun heq ↦ hd ⟨0, rfl⟩ ⟨0, Fin.ext (by simp [hemb, heq])⟩
    have h10 : s a + 1 ≠ s b := fun heq ↦ hd ⟨1, rfl⟩ ⟨0, Fin.ext (by simp [hemb, heq])⟩
    have h01 : s a ≠ s b + 1 := fun heq ↦ hd ⟨0, rfl⟩ ⟨1, Fin.ext (by simp [hemb, heq])⟩; omega
  have hval_lt : ∀ a : Fin r, altUpDown n (emb a 0) < altUpDown n (emb a 1) ↔ s a % 4 < 2 := by
    intro a; have h0 : emb a 0 = ⟨s a, by have := hs a; omega⟩ := Fin.ext (by simp [hemb])
    have h1 : emb a 1 = ⟨s a + 1, by have := hs a; omega⟩ := Fin.ext (by simp [hemb])
    rw [h0, h1]; exact altUpDown_step_lt_iff (s a) (by have := hs a; omega)
  have hdir_all : (∀ a : Fin r, s a % 4 < 2) ∨ (∀ a : Fin r, 2 ≤ s a % 4) := by
    let a₀ : Fin r := ⟨0, Nat.succ_pos _⟩
    by_cases h0 : s a₀ % 4 < 2
    · exact Or.inl fun a ↦ (hval_lt a).mp ((hsim a a₀ 0 1).mpr ((hval_lt a₀).mpr h0))
    · refine Or.inr fun a ↦ ?_
      have hnot : ¬ (s a % 4 < 2) := fun ha ↦
        h0 ((hval_lt a₀).mp ((hsim a a₀ 0 1).mp ((hval_lt a).mpr ha))); omega
  let bucket : Fin r → Fin ((n + 2) / 4) := fun a ↦ ⟨s a / 4, by have := hs a; omega⟩
  have hbucket_inj : Function.Injective bucket := fun a b hab ↦ by
    by_contra hne; have hdiv_eq : s a / 4 = s b / 4 := Fin.mk.inj hab; have hsep := hs_sep a b hne
    rcases hdir_all with hlt | hge
    · have := hlt a; have := hlt b; omega
    · have := hge a; have := hge b; omega
  have hcard := Fintype.card_le_of_injective bucket hbucket_inj
  rw [Fintype.card_fin, Fintype.card_fin] at hcard; omega

/-- **Exact value of $r_{bt}^{(2)}(n)$**: for every $n \ge 2$,
$r_{bt}^{(2)}(n) = \lfloor (n + 2) / 4 \rfloor$. -/
theorem minMaxBlockTwinMult_two {n : ℕ} (hn : 2 ≤ n) : minMaxBlockTwinMult 2 n = (n + 2) / 4 := by
  refine le_antisymm ?_ ?_
  · rw [← Nat.lt_succ_iff, minMaxBlockTwinMult_lt_iff]; refine ⟨altUpDown n, ?_⟩
    rw [← not_le, le_maxBlockTwinMult_iff (by decide : 1 ≤ 2) (by omega)]
    exact not_hasBlockRTwins_altUpDown n
  · have hlow := le_minMaxBlockTwinMult (by decide : 1 ≤ 2) hn
    have heq : ((n / 2 - 1) / (2 : ℕ).factorial) + 1 = (n + 2) / 4 := by
      change ((n / 2 - 1) / 2) + 1 = (n + 2) / 4; omega
    rwa [heq] at hlow

end DeterministicBounds

/-! ### 2. Oriented Tight $r$-Twins of Length $2$, Matchings, and Reversal Symmetry -/

section OrientedTightTwins

/-- A sequence `π : Fin n → α` contains **oriented tight $r$-twins of pattern `pat`** if there
exist $r$ pairwise disjoint subsequences of length $k$ similar to `pat` whose union occupies a
contiguous block of length `r * k`. -/
def HasOrientedTightRTwins {n k : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (π : Fin n → α) (r : ℕ) (pat : Fin k → β) : Prop :=
  ∃ (s : ℕ) (hs : s + r * k ≤ n) (emb : Fin r → (Fin k ↪o Fin n)),
    (∀ a b : Fin r, a ≠ b → Disjoint (Set.range (emb a)) (Set.range (emb b))) ∧
    (∀ a : Fin r, Similar (π ∘ emb a) pat) ∧
    (⋃ a : Fin r, Set.range (emb a)) = Set.range (shiftEmb s hs)

/-- Ascending pattern `(0, 1)` of length `2` (representing `(1, 2)` in `1`-based notation). -/
def patAsc : Fin 2 → ℕ := fun i ↦ i.1

/-- Descending pattern `(1, 0)` of length `2` (representing `(2, 1)` in `1`-based notation). -/
def patDesc : Fin 2 → ℕ := fun i ↦ 1 - i.1

/-- Oriented tight $r$-twins of any pattern `pat` yield tight $r$-twins of length `k`. -/
theorem hasTightRTwins_of_oriented {n r k : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    {π : Fin n → α} {pat : Fin k → β} (h : HasOrientedTightRTwins π r pat) :
    HasTightRTwins π r k := by
  rcases h with ⟨s, hs, emb, hdisj, hsim, hunion⟩
  exact ⟨s, hs, emb, hdisj, fun a b ↦ (hsim a).trans (hsim b).symm, hunion⟩

/-- Any permutation `π : Equiv.Perm (Fin (2 * r))` with tight $r$-twins of length `2` achieves
maximum tight $2$-twin multiplicity `maxTightTwinMult 2 π = r`. -/
theorem maxTightTwinMult_two_eq_of_hasTightRTwins {r : ℕ}
    {π : Equiv.Perm (Fin (2 * r))} (h : HasTightRTwins π r 2) : maxTightTwinMult 2 π = r := by
  classical
  refine le_antisymm
    (maxTightTwinMult_le_of_mul_ge (by decide : 1 ≤ 2) (by omega : 2 * r ≤ r * 2) π) ?_
  rw [maxTightTwinMult_def]
  have hmem : r ∈ (Finset.range (2 * r + 1)).filter fun m ↦
      @Decidable.decide (HasTightRTwins π m 2) (Classical.propDecidable _) := by
    rw [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]; exact ⟨by omega, h⟩
  have hle := Finset.le_max hmem
  rcases hmax : ((Finset.range (2 * r + 1)).filter fun m ↦
      @Decidable.decide (HasTightRTwins π m 2) (Classical.propDecidable _)).max with _ | m
  · rw [hmax] at hle; cases hle
  · rw [hmax] at hle; exact WithBot.coe_le_coe.mp hle

/-- A bijection `f : U → W` between complementary `r`-element halves of `Fin (2 * r)` with
`u < f u` and `π u < π (f u)` produces `HasOrientedTightRTwins π r patAsc`. -/
theorem hasOrientedTightRTwins_patAsc_of_bipartite_matching {r : ℕ}
    {π : Equiv.Perm (Fin (2 * r))} {U W : Finset (Fin (2 * r))}
    (hU : #U = r) (hdisjUW : Disjoint U W) (hunionUW : U ∪ W = Finset.univ)
    {f : U → W} (hf_bij : Function.Bijective f)
    (hf_lt : ∀ u : U, u.1 < (f u).1) (hf_val : ∀ u : U, π u.1 < π (f u).1) :
    HasOrientedTightRTwins π r patAsc := by
  let iso : Fin r ≃o U := U.orderIsoOfFin hU
  let emb : Fin r → (Fin 2 ↪o Fin (2 * r)) := fun a ↦
    { toFun := fun i ↦ if i.1 = 0 then (iso a).1 else (f (iso a)).1
      inj' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only at hij
        · rfl
        · exact absurd hij (hf_lt (iso a)).ne
        · exact absurd hij.symm (hf_lt (iso a)).ne
        · rfl
      map_rel_iff' := @fun i j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only
        · simp
        · exact iff_of_true (hf_lt (iso a)).le (by decide)
        · exact iff_of_false (not_le_of_gt (hf_lt (iso a))) (by decide)
        · simp }
  refine ⟨0, by omega, emb, ?_, ?_, ?_⟩
  · intro a b hab; rw [Set.disjoint_left]; rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> dsimp only at hj
    · exact hab (iso.injective (Subtype.ext hj.symm))
    · have h' : (iso a).1 = (f (iso b)).1 := by simpa [emb] using hj.symm
      exact Finset.disjoint_left.mp hdisjUW (iso a).2 (h' ▸ (f (iso b)).2)
    · have h' : (iso b).1 = (f (iso a)).1 := by simpa [emb] using hj
      exact Finset.disjoint_left.mp hdisjUW (iso b).2 (h' ▸ (f (iso a)).2)
    · exact hab (iso.injective (hf_bij.1 (Subtype.ext hj.symm)))
  · intro a; change Similar (fun i : Fin 2 ↦ π (emb a i)) patAsc
    rw [similar_finTwo_iff (fun i j hij ↦ (emb a).injective (π.injective hij))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [patAsc] at hij ⊢)]
    exact iff_of_true (hf_val (iso a)) (by decide)
  · ext x; simp only [Set.mem_iUnion, Set.mem_range]
    refine ⟨fun _ ↦ ⟨⟨x.1, by omega⟩, Fin.ext (by simp)⟩, fun _ ↦ ?_⟩
    rcases Finset.mem_union.mp (hunionUW.symm ▸ Finset.mem_univ x) with hxU | hxW
    · exact ⟨iso.symm ⟨x, hxU⟩, 0, by simp [emb]⟩
    · obtain ⟨u, hu⟩ := hf_bij.2 ⟨x, hxW⟩; exact ⟨iso.symm u, 1, by simp [emb, hu]⟩

/-- The order-reversing involution `Fin.rev` packaged as a permutation in `Equiv.Perm (Fin n)`. -/
def revPermFin (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev (n := n)
  invFun := Fin.rev (n := n)
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- Left-multiplying `π` by `revPermFin (2 * r)` exchanges `(1, 0)`-oriented and `(0, 1)`-oriented
tight $r$-twins. -/
theorem hasOrientedTightRTwins_patDesc_iff {r : ℕ} (π : Equiv.Perm (Fin (2 * r))) :
    HasOrientedTightRTwins π r patDesc ↔ HasOrientedTightRTwins (revPermFin (2 * r) * π) r patAsc
      := by
  have hrev_lt : ∀ x y : Fin (2 * r),
      (revPermFin (2 * r) * π) x < (revPermFin (2 * r) * π) y ↔ π y < π x := fun x y ↦ by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, revPermFin, Equiv.coe_fn_mk, Fin.rev_lt_rev]
  constructor
  · rintro ⟨s, hs, emb, hdisj, hsim, hunion⟩; refine ⟨s, hs, emb, hdisj, fun a ↦ ?_, hunion⟩
    change Similar (fun i : Fin 2 ↦ (revPermFin (2 * r) * π) (emb a i)) patAsc
    rw [similar_finTwo_iff
      (fun i j hij ↦ (emb a).injective ((revPermFin (2 * r) * π).injective hij))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [patAsc] at hij ⊢)]
    simp only [hrev_lt, patAsc, Fin.val_zero, Fin.val_one]; have ha := hsim a 1 0
    simp only [Function.comp_def, patDesc, Fin.val_zero, Fin.val_one, tsub_zero, tsub_self] at ha
    exact iff_of_true (ha.mpr (by decide)) (by decide)
  · rintro ⟨s, hs, emb, hdisj, hsim, hunion⟩; refine ⟨s, hs, emb, hdisj, fun a ↦ ?_, hunion⟩
    change Similar (fun i : Fin 2 ↦ π (emb a i)) patDesc
    rw [similar_finTwo_iff (fun i j hij ↦ (emb a).injective (π.injective hij))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [patDesc] at hij ⊢)]
    simp only [patDesc, Fin.val_zero, Fin.val_one, tsub_zero, tsub_self]; have ha := hsim a 0 1
    simp only [Function.comp_def, hrev_lt, patAsc, Fin.val_zero, Fin.val_one] at ha
    exact iff_of_false (not_lt_of_gt (ha.mpr (by decide))) (by decide)

end OrientedTightTwins

end Papers.arxiv_2105_02591
