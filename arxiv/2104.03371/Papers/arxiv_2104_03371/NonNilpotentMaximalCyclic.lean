module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasyli A. Chupordia, Leonid A. Kurdachenko,
   Igor Ya. Subbotin, "On Leibniz algebras with maximal cyclic subalgebras", arXiv:2104.03371v1,
   https://arxiv.org/abs/2104.03371. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03371.DerivationsAndBases

/-!
# Non-Nilpotent Leibniz Algebras with Maximal Cyclic Subalgebras (Theorems B and C)

This module formalizes Section 3 (the proofs of Theorem 2 / Theorem B and Theorem 3 / Theorem C) of
Vasyli A. Chupordia, Leonid A. Kurdachenko, and Igor Ya. Subbotin,
*"On Leibniz algebras with maximal cyclic subalgebras"* (`arXiv:2104.03371v1`), together with the
concrete `(n + 1)`-dimensional non-nilpotent model algebra witnessing joint non-vacuity of the
hypotheses of Theorems B and C for every `n ≥ 2`.

## Main declarations

- `Papers.arxiv_2104_03371.isNilpotent_of_coeff_one_eq_zero`,
  `Papers.arxiv_2104_03371.coeff_one_ne_zero_of_not_isNilpotent`: the nilpotency criterion
  (`\cite[Theorem 3.1]{RCGHHZ2014}` specialization, `main.tex`, lines 551–555) showing that if the
  leading coefficient `\beta_1` of `[b, a_1]` vanishes, then `L` is nilpotent.
- `Papers.arxiv_2104_03371.theoremB`: Theorem 2 (``, `main.tex`,
  lines 102–120 and 543–615) giving the canonical structural decomposition of a non-nilpotent
  finite-dimensional left Leibniz algebra over an arbitrary field `F` containing a codimension-`1`
  cyclic nilpotent ideal `K`.
- `Papers.arxiv_2104_03371.exists_leibnizKernel_solution_of_charZero`: existence and
  coordinate representation (`main.tex`, lines 634–653) for `x ∈ \textbf{Leib}(L)` satisfying
  `[d, d] = [d, x]` in characteristic `0`.
- `Papers.arxiv_2104_03371.theoremC`: Theorem 3 (``, `main.tex`,
  lines 125–137 and 616–761) giving the normalized split structure `L = K ⊕ \langle s \rangle` with
  `[s, s] = 0`, `[b_1, s] = -b_1`, `[b_j, s] = 0` (`j ≥ 2`), and `[s, b_j] = j b_j` in
  characteristic `0`.
- `Papers.arxiv_2104_03371.NonNilpotentModel`: concrete `(n + 1)`-dimensional non-nilpotent left
  Leibniz algebra over `F` demonstrating joint non-vacuity of Theorems B and C for all `n ≥ 2`.
-/

@[expose] public section

namespace Papers.arxiv_2104_03371

open scoped BigOperators

universe u v

/-! ### Basis Coordinate Helpers for `CyclicNilpotentBasis` -/

section BasisHelpers

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Coercion from an ideal `K` to `L` commutes with finite sums. -/
theorem coe_finset_sum_ideal {ι : Type*} (K : LeftLeibnizIdeal F L) (s : Finset ι)
    (f : ι → ↥K) :
    ((∑ i ∈ s, f i : ↥K) : L) = ∑ i ∈ s, (f i : L) :=
  map_sum K.incl.toLinearMap f s

namespace CyclicNilpotentBasis

variable {n : ℕ} (b : CyclicNilpotentBasis F L n)

/-- Since `b.elem j = 0` for `j > n`, `[a_1, a_j] = a_{j + 1}` holds for every `j ≥ 1`. -/
theorem lie_elem_one_of_pos {j : ℕ} (hj : 1 ≤ j) :
    ⁅b.elem 1, b.elem j⁆ = b.elem (j + 1) := by
  rcases lt_trichotomy j n with hlt | rfl | hgt
  · exact b.lie_elem_one_of_lt hj hlt
  · rw [b.lie_elem_one_last, b.elem_of_gt (by omega)]
  · have hgt1 : n < j + 1 := by omega
    rw [b.elem_of_gt hgt, b.elem_of_gt hgt1, LeftLeibnizRing.lie_zero]

/-- Coordinate of `b.elem j` with respect to `b.basis` at index `i : Fin n`. -/
theorem repr_elem (j : ℕ) (i : Fin n) :
    b.basis.repr (b.elem j) i = if j = i.1 + 1 then 1 else 0 := by
  by_cases hj : 1 ≤ j ∧ j ≤ n
  · rw [b.elem_of_mem hj.1 hj.2, Module.Basis.repr_self, Finsupp.single_apply]
    have hiff : (⟨j - 1, by omega⟩ : Fin n) = i ↔ j = i.1 + 1 := by
      rw [Fin.ext_iff]; dsimp; omega
    simp [hiff]
  · rw [b.elem_of_notMem hj, map_zero, Finsupp.zero_apply, ite_eq_right (by omega)]

/-- Coordinate of a finite sum `∑ j ∈ s, c j • b.elem j` with respect to `b.basis` at
`i : Fin n`. -/
theorem repr_sum_elem (s : Finset ℕ) (c : ℕ → F) (i : Fin n) :
    b.basis.repr (∑ j ∈ s, c j • b.elem j) i =
      if i.1 + 1 ∈ s then c (i.1 + 1) else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.sum_cons, map_add, Finsupp.coe_add, Pi.add_apply, ih,
      map_smul, Finsupp.coe_smul, Pi.smul_apply, b.repr_elem, smul_eq_mul]
    simp only [Finset.mem_cons]
    by_cases hji : j = i.1 + 1
    · subst hji
      simp [hj]
    · have hij : i.1 + 1 ≠ j := Ne.symm hji
      simp [hji, hij]

/-- `1`-indexed coordinate function of an element `x ∈ L` with respect to `b`. -/
noncomputable def coeff (x : L) (j : ℕ) : F :=
  if h : 1 ≤ j ∧ j ≤ n then b.basis.repr x ⟨j - 1, by omega⟩ else 0

theorem coeff_of_mem (x : L) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    b.coeff x j = b.basis.repr x ⟨j - 1, by omega⟩ :=
  dite_eq_left ⟨hj1, hjn⟩

theorem sum_Icc_coeff_smul_elem (x : L) :
    ∑ j ∈ Finset.Icc 1 n, b.coeff x j • b.elem j = x :=
  b.sum_Icc_elem_repr x

theorem coeff_sum_elem (s : Finset ℕ) (c : ℕ → F) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    b.coeff (∑ j ∈ s, c j • b.elem j) k = if k ∈ s then c k else 0 := by
  rw [b.coeff_of_mem _ hk1 hkn, b.repr_sum_elem]
  have hk : k - 1 + 1 = k := by omega
  simp [hk]

theorem coeff_one_eq_zero_of_mem_leibnizKernel {x : L}
    (hx : x ∈ LeftLeibnizAlgebra.leibnizKernel F L) (hn : 1 ≤ n) :
    b.coeff x 1 = 0 := by
  rw [b.coeff_of_mem x le_rfl hn]
  change b.basis.repr x ⟨0, hn⟩ = 0
  rw [b.leibnizKernel_eq_span_tail] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, ⟨hj2, _⟩, rfl⟩ := h
    rw [b.repr_elem, ite_eq_right (by dsimp; omega)]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, Finsupp.coe_add, Pi.add_apply, ha, hb, add_zero]
  | smul r _ _ ha => rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, ha, smul_zero]

theorem eq_sum_Icc_two_of_mem_leibnizKernel {x : L}
    (hx : x ∈ LeftLeibnizAlgebra.leibnizKernel F L) (hn : 1 ≤ n) :
    x = ∑ j ∈ Finset.Icc 2 n, b.coeff x j • b.elem j := by
  conv_lhs => rw [← b.sum_Icc_coeff_smul_elem x]
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [hsplit, Finset.sum_insert hnot, b.coeff_one_eq_zero_of_mem_leibnizKernel hx hn,
    zero_smul, zero_add]

end CyclicNilpotentBasis

end BasisHelpers

/-! ### Nilpotency Criterion and Proof of Theorem 2 (Theorem B) -/

section TheoremB

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Decreasing tail subspaces `Z_m = \mathrm{span}_F \{a_{m + 1}, \ldots, a_n\} ≤ L` associated to a
standard cyclic nilpotent basis `b` of an ideal `K` (`main.tex`, line 551). -/
noncomputable def tailSpanSubmodule (K : LeftLeibnizIdeal F L) {n : ℕ}
    (b : CyclicNilpotentBasis F ↥K n) (m : ℕ) : Submodule F L :=
  Submodule.span F ((fun j ↦ (b.elem j : L)) '' Set.Icc (m + 1) n)

theorem elem_mem_tailSpanSubmodule (K : LeftLeibnizIdeal F L) {n : ℕ}
    (b : CyclicNilpotentBasis F ↥K n) {m j : ℕ} (hmj : m + 1 ≤ j) (hjn : j ≤ n) :
    (b.elem j : L) ∈ tailSpanSubmodule K b m :=
  Submodule.subset_span ⟨j, ⟨hmj, hjn⟩, rfl⟩

theorem tailSpanSubmodule_antitone (K : LeftLeibnizIdeal F L) {n : ℕ}
    (b : CyclicNilpotentBasis F ↥K n) :
    Antitone (tailSpanSubmodule K b) :=
  fun _ _ h ↦ Submodule.span_mono (Set.image_mono (Set.Icc_subset_Icc_left (by omega)))

theorem tailSpanSubmodule_one_eq_leibnizKernel [FiniteDimensional F L]
    (K : LeftLeibnizIdeal F L) (hcodimL : Module.finrank F (L ⧸ K) = 1)
    {n : ℕ} (b : CyclicNilpotentBasis F ↥K n) (hn : 2 ≤ n) :
    tailSpanSubmodule K b 1 = LeftLeibnizAlgebra.leibnizKernel F L :=
  (leibnizKernel_eq_span_tail_of_codim_one K hcodimL b hn).symm

theorem tailSpanSubmodule_self_eq_bot (K : LeftLeibnizIdeal F L) {n : ℕ}
    (b : CyclicNilpotentBasis F ↥K n) :
    tailSpanSubmodule K b n = ⊥ := by
  have hemp : Set.Icc (n + 1) n = ∅ := Set.Icc_eq_empty (by omega)
  rw [tailSpanSubmodule, hemp, Set.image_empty, Submodule.span_empty]

/-- In any left Leibniz algebra, `[x, y] + [y, x] ∈ \textbf{Leib}(L)`. -/
theorem lie_add_lie_swap_mem_leibnizKernel (x y : L) :
    ⁅x, y⁆ + ⁅y, x⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
  have h1 : ⁅x + y, x + y⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L :=
    LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (x + y)
  have h2 : ⁅x, x⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L :=
    LeftLeibnizAlgebra.lie_self_mem_leibnizKernel x
  have h3 : ⁅y, y⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L :=
    LeftLeibnizAlgebra.lie_self_mem_leibnizKernel y
  have heq : ⁅x, y⁆ + ⁅y, x⁆ = ⁅x + y, x + y⁆ - ⁅x, x⁆ - ⁅y, y⁆ := by
    simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add]
    abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3

/-- Three-part decomposition `x = c • b₀ + d • a_1 + z` with `z ∈ \textbf{Leib}(L)` when `K` has
codimension `1` and `b₀ ∉ K`. -/
theorem exists_decomp_mod_leibnizKernel [FiniteDimensional F L]
    (K : LeftLeibnizIdeal F L) (hcodimL : Module.finrank F (L ⧸ K) = 1)
    {n : ℕ} (b : CyclicNilpotentBasis F ↥K n) (hn : 2 ≤ n)
    {b₀ : L} (hb₀ : b₀ ∉ K) (x : L) :
    ∃ (c d : F) (z : L), z ∈ LeftLeibnizAlgebra.leibnizKernel F L ∧
      x = c • b₀ + d • (b.elem 1 : L) + z := by
  obtain ⟨c, k, hk, rfl⟩ := (exists_smul_add_mem_of_finrank_quotient_eq_one hcodimL hb₀).1 x
  let kK : ↥K := ⟨k, hk⟩
  have hsum := (b.sum_Icc_coeff_smul_elem kK).symm
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [hsplit, Finset.sum_insert hnot] at hsum
  let z : L := ∑ j ∈ Finset.Icc 2 n, b.coeff kK j • (b.elem j : L)
  have hz : z ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
    rw [← tailSpanSubmodule_one_eq_leibnizKernel K hcodimL b hn]
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    exact elem_mem_tailSpanSubmodule K b (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hk_eq : k = b.coeff kK 1 • (b.elem 1 : L) + z := by
    have hval := congrArg (Subtype.val : ↥K → L) hsum
    change k = b.coeff kK 1 • (b.elem 1 : L) +
      ((∑ j ∈ Finset.Icc 2 n, b.coeff kK j • b.elem j : ↥K) : L) at hval
    rw [coe_finset_sum_ideal] at hval
    exact hval
  refine ⟨c, b.coeff kK 1, z, hz, ?_⟩
  rw [hk_eq, add_assoc]

/-- **Nilpotency criterion** (`\cite[Theorem 3.1]{RCGHHZ2014}` specialization, `main.tex`,
line 551):
If `K` is a codimension-`1` cyclic nilpotent ideal of `L` with standard basis `b`, `b₀ ∉ K`, and the
`a_1`-coefficient `\beta_1` of `[b₀, a_1]` is `0`, then `L` is nilpotent. -/
theorem isNilpotent_of_coeff_one_eq_zero [FiniteDimensional F L]
    (K : LeftLeibnizIdeal F L) (hcodimL : Module.finrank F (L ⧸ K) = 1)
    {n : ℕ} (b : CyclicNilpotentBasis F ↥K n) (hn : 2 ≤ n)
    {b₀ : L} (hb₀ : b₀ ∉ K) (β : ℕ → F)
    (hβ : idealLeftMulDeriv K b₀ (b.elem 1) = ∑ j ∈ Finset.Icc 1 n, β j • b.elem j)
    (hβ1 : β 1 = 0) :
    IsNilpotent F L := by
  have hb₀_a1_mem : ⁅b₀, (b.elem 1 : L)⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
    rw [← tailSpanSubmodule_one_eq_leibnizKernel K hcodimL b hn]
    have hval := congrArg (Subtype.val : ↥K → L) hβ
    change ⁅b₀, (b.elem 1 : L)⁆ = ((∑ j ∈ Finset.Icc 1 n, β j • b.elem j : ↥K) : L) at hval
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [hsplit, Finset.sum_insert hnot, hβ1, zero_smul, zero_add] at hval
    rw [hval, coe_finset_sum_ideal]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [SetLike.val_smul]
    exact Submodule.smul_mem _ _ (elem_mem_tailSpanSubmodule K b
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  have ha1_b₀_mem : ⁅(b.elem 1 : L), b₀⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
    have hsum := lie_add_lie_swap_mem_leibnizKernel (F := F) b₀ (b.elem 1 : L)
    have hsub := Submodule.sub_mem _ hsum hb₀_a1_mem
    rwa [add_sub_cancel_left] at hsub
  have hlie_mem_A : ∀ x y : L, ⁅x, y⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L := fun x y ↦ by
    obtain ⟨c₁, d₁, z₁, hz₁, rfl⟩ := exists_decomp_mod_leibnizKernel K hcodimL b hn hb₀ x
    obtain ⟨c₂, d₂, z₂, hz₂, rfl⟩ := exists_decomp_mod_leibnizKernel K hcodimL b hn hb₀ y
    have hleft_y : ∀ u : L, ⁅u, b₀⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L →
        ⁅u, (b.elem 1 : L)⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L →
        ⁅u, c₂ • b₀ + d₂ • (b.elem 1 : L) + z₂⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
      intro u hub hua
      rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add,
        LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.lie_smul]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ c₂ hub) (Submodule.smul_mem _ d₂ hua))
        (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right u hz₂)
    rw [LeftLeibnizRing.add_lie,
      LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hz₁, add_zero,
      LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.smul_lie]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c₁ (hleft_y b₀
        (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel b₀) hb₀_a1_mem))
      (Submodule.smul_mem _ d₁ (hleft_y (b.elem 1 : L) ha1_b₀_mem
        (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (b.elem 1 : L))))
  have hstep : ∀ m : ℕ, 1 ≤ m →
      LeftLeibnizAlgebra.bracketSubmodule F L ⊤ (tailSpanSubmodule K b m) ≤
        tailSpanSubmodule K b (m + 1) := by
    intro m hm
    rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x _ y hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨k, ⟨hmk, hkn⟩, rfl⟩ := h
      obtain ⟨c, d, z, hz, rfl⟩ := exists_decomp_mod_leibnizKernel K hcodimL b hn hb₀ x
      rw [LeftLeibnizRing.add_lie,
        LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hz, add_zero,
        LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.smul_lie]
      refine Submodule.add_mem _ (Submodule.smul_mem _ c ?_) (Submodule.smul_mem _ d ?_)
      · have hlem3 := lemma3_derivation_cyclic_nilpotent b (idealLeftMulDeriv K b₀) β hβ
          (by omega : 1 ≤ k) hkn
        rw [hβ1, mul_zero, zero_smul, zero_add] at hlem3
        have hval := congrArg (Subtype.val : ↥K → L) hlem3
        change ⁅b₀, (b.elem k : L)⁆ =
          ((∑ j ∈ Finset.Icc (k + 1) n, β (j - k + 1) • b.elem j : ↥K) : L) at hval
        rw [hval, coe_finset_sum_ideal]
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        rw [SetLike.val_smul]
        exact Submodule.smul_mem _ _ (elem_mem_tailSpanSubmodule K b
          (by have := (Finset.mem_Icc.mp hj).1; omega) (Finset.mem_Icc.mp hj).2)
      · change ⁅(b.elem 1 : L), (b.elem k : L)⁆ ∈ tailSpanSubmodule K b (m + 1)
        rw [← LeftLeibnizIdeal.coe_bracket]
        rcases lt_or_eq_of_le hkn with hlt | rfl
        · rw [b.lie_elem_one_of_lt (by omega) hlt]
          exact elem_mem_tailSpanSubmodule K b (by omega) hlt
        · rw [b.lie_elem_one_last, ZeroMemClass.coe_zero]
          exact Submodule.zero_mem _
    | zero => rw [LeftLeibnizRing.lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
  have hlcs : ∀ m : ℕ, 1 ≤ m →
      LeftLeibnizAlgebra.lowerCentralSeries F L ((m + 1 : ℕ) : Ordinal.{v}) ≤
        tailSpanSubmodule K b m := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
    induction d with
    | zero =>
      have h1 : (1 : Ordinal.{v}) ≤ ((1 : ℕ) : Ordinal.{v}) := by exact_mod_cast le_rfl
      rw [zero_add, Nat.cast_add_one 1, LeftLeibnizAlgebra.lowerCentralSeries_add_one h1,
        Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one,
        tailSpanSubmodule_one_eq_leibnizKernel K hcodimL b hn,
        LeftLeibnizAlgebra.bracketSubmodule_le_iff]
      intro x _ y _
      exact hlie_mem_A x y
    | succ d ih =>
      have hd1 : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
      have h1_le : 1 ≤ d + 1 + 1 := by omega
      have hord : (1 : Ordinal.{v}) ≤ ((d + 1 + 1 : ℕ) : Ordinal.{v}) := by
        exact_mod_cast h1_le
      rw [show d + 1 + 1 + 1 = (d + 1 + 1) + 1 from rfl, Nat.cast_add_one (d + 1 + 1),
        LeftLeibnizAlgebra.lowerCentralSeries_add_one hord]
      exact (LeftLeibnizAlgebra.bracketSubmodule_mono le_rfl ih).trans (hstep (d + 1) hd1)
  refine ⟨n, eq_bot_iff.mpr ?_⟩
  rw [← tailSpanSubmodule_self_eq_bot K b]
  exact hlcs n (by omega)

/-- If `L` is not nilpotent, then the leading coefficient `\beta_1` of `[b₀, a_1]` is nonzero
(`main.tex`, line 555). -/
theorem coeff_one_ne_zero_of_not_isNilpotent [FiniteDimensional F L]
    (hnil : ¬ IsNilpotent F L)
    (K : LeftLeibnizIdeal F L) (hcodimL : Module.finrank F (L ⧸ K) = 1)
    {n : ℕ} (b : CyclicNilpotentBasis F ↥K n) (hn : 2 ≤ n)
    {b₀ : L} (hb₀ : b₀ ∉ K) (β : ℕ → F)
    (hβ : idealLeftMulDeriv K b₀ (b.elem 1) = ∑ j ∈ Finset.Icc 1 n, β j • b.elem j) :
    β 1 ≠ 0 :=
  fun h0 ↦ hnil (isNilpotent_of_coeff_one_eq_zero K hcodimL b hn hb₀ β hβ h0)

/-- **Theorem 2 / Theorem B** (``, `main.tex`, lines 102–120 and 543–615):
Let `L` be a non-nilpotent left Leibniz algebra of finite dimension `n + 1 ≥ 3` over a field `F`.
Suppose that `L` includes an ideal `K` of codimension `1` such that `K` as a subalgebra is cyclic
and nilpotent. Then `K` has a standard basis `a : CyclicNilpotentBasis F ↥K n` (`a_1, \ldots, a_n`)
and `L` has an element `d ∉ K`, coefficients `\gamma_2, \ldots, \gamma_n \in F` (with
`\gamma_2 = 0`), and `\delta_n \in F` such that:
- `L = K \oplus Fd`,
- `[a_1, d] = -a_1` and `[a_j, d] = 0` for `2 ≤ j ≤ n`,
- `[d, a_k] = k a_k + \sum_{j = k + 1}^n \gamma_{j - k + 1} a_j` for `1 ≤ k ≤ n`,
- `[d, d] = - (\gamma_3 a_2 + \gamma_4 a_3 + \ldots + \gamma_n a_{n - 1}) + \delta_n a_n`. -/
theorem theoremB [FiniteDimensional F L] {n : ℕ} (hn : 2 ≤ n)
    (hdimL : Module.finrank F L = n + 1)
    (hnotNil : ¬ IsNilpotent F L)
    (K : LeftLeibnizIdeal F L) (hcodimL : Module.finrank F (L ⧸ K) = 1)
    (hcycK : IsCyclicSubalgebra F K.toLeftLeibnizSubalgebra)
    (hnilK : IsNilpotent F ↥K) :
    ∃ (a : CyclicNilpotentBasis F ↥K n) (d : L) (γ : ℕ → F) (δ_n : F),
      d ∉ K ∧
      K.toSubmodule ⊔ Submodule.span F {d} = ⊤ ∧
      K.toSubmodule ⊓ Submodule.span F {d} = ⊥ ∧
      ⁅(a.elem 1 : L), d⁆ = -(a.elem 1 : L) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ n → ⁅(a.elem j : L), d⁆ = 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ⁅d, (a.elem k : L)⁆ =
          (k : F) • (a.elem k : L) +
            ∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • (a.elem j : L)) ∧
      γ 2 = 0 ∧
      ⁅d, d⁆ =
        - (∑ j ∈ Finset.Icc 2 (n - 1), γ (j + 1) • (a.elem j : L)) +
          δ_n • (a.elem n : L) := by
  have : FiniteDimensional F ↥K :=
    FiniteDimensional.of_injective K.incl.toLinearMap K.incl_injective
  have hdimK : Module.finrank F ↥K = n := by
    have hq : Module.finrank F (L ⧸ K) + Module.finrank F ↥K = Module.finrank F L :=
      Submodule.finrank_quotient_add_finrank K.toSubmodule
    omega
  have hcycK' : IsCyclicLeibniz F ↥K :=
    (isCyclicSubalgebra_iff_isCyclicLeibniz K.toLeftLeibnizSubalgebra).mp hcycK
  obtain ⟨a⟩ := exists_cyclicNilpotentBasis_of_isCyclic_isNilpotent hcycK' hnilK hdimK
  have hLeibL : LeftLeibnizAlgebra.leibnizKernel F L =
      Submodule.span F ((fun j ↦ (a.elem j : L)) '' Set.Icc 2 n) :=
    leibnizKernel_eq_span_tail_of_codim_one K hcodimL a hn
  have hmem_LeibK_of_mem_LeibL : ∀ x : ↥K, (x : L) ∈ LeftLeibnizAlgebra.leibnizKernel F L →
      x ∈ LeftLeibnizAlgebra.leibnizKernel F ↥K := by
    intro x hx
    obtain ⟨⟨u, v, huv⟩, hcodimK, _⟩ := cyclicNilpotentBasis_nonabelian_and_codim_leibnizKernel a hn
    have hnonab : ∃ p ∈ K, ∃ q ∈ K, ⁅p, q⁆ ≠ 0 :=
      ⟨u.1, u.2, v.1, v.2, fun h ↦ huv (Subtype.ext h)⟩
    rw [lemma6_leibnizKernel_eq K hcodimL hnonab hcodimK] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact Subtype.ext hyx ▸ hy
  obtain ⟨b₀, hb₀⟩ := exists_notMem_of_finrank_quotient_eq_one hcodimL
  let β : ℕ → F := a.coeff (idealLeftMulDeriv K b₀ (a.elem 1))
  have hβ : idealLeftMulDeriv K b₀ (a.elem 1) = ∑ j ∈ Finset.Icc 1 n, β j • a.elem j :=
    (a.sum_Icc_coeff_smul_elem _).symm
  have hβ1_ne : β 1 ≠ 0 :=
    coeff_one_ne_zero_of_not_isNilpotent hnotNil K hcodimL a hn hb₀ β hβ
  let b₁ : L := (β 1)⁻¹ • b₀
  have hb₁_notMem : b₁ ∉ K := fun hmem ↦ hb₀ (by
    simpa [b₁, hβ1_ne] using Submodule.smul_mem K.toSubmodule (β 1) hmem)
  have hb₁_deriv_eq :
      idealLeftMulDeriv K b₁ (a.elem 1) = (β 1)⁻¹ • idealLeftMulDeriv K b₀ (a.elem 1) :=
    Subtype.ext (LeftLeibnizAlgebra.smul_lie (β 1)⁻¹ b₀ (a.elem 1 : L))
  have hb₁_a1_coeff : a.coeff (idealLeftMulDeriv K b₁ (a.elem 1)) 1 = 1 := by
    rw [hb₁_deriv_eq, a.coeff_of_mem _ le_rfl (by omega), map_smul, Finsupp.coe_smul,
      Pi.smul_apply, ← a.coeff_of_mem _ le_rfl (by omega)]
    change (β 1)⁻¹ * β 1 = 1
    exact inv_mul_cancel₀ hβ1_ne
  let a1_b₁ : ↥K := ⟨⁅(a.elem 1 : L), b₁⁆, K.lie_mem_left (a.elem 1).2⟩
  let σ : ℕ → F := a.coeff a1_b₁
  have hσ1 : σ 1 = -1 := by
    have hsum_L : ((a1_b₁ + idealLeftMulDeriv K b₁ (a.elem 1) : ↥K) : L) ∈
        LeftLeibnizAlgebra.leibnizKernel F L :=
      lie_add_lie_swap_mem_leibnizKernel (a.elem 1 : L) b₁
    have hsum_K : a1_b₁ + idealLeftMulDeriv K b₁ (a.elem 1) ∈
        LeftLeibnizAlgebra.leibnizKernel F ↥K :=
      hmem_LeibK_of_mem_LeibL _ hsum_L
    have hc0 := a.coeff_one_eq_zero_of_mem_leibnizKernel hsum_K (by omega)
    rw [a.coeff_of_mem _ le_rfl (by omega), map_add, Finsupp.coe_add, Pi.add_apply,
      ← a.coeff_of_mem a1_b₁ le_rfl (by omega),
      ← a.coeff_of_mem (idealLeftMulDeriv K b₁ (a.elem 1)) le_rfl (by omega),
      hb₁_a1_coeff] at hc0
    change σ 1 + 1 = 0 at hc0
    exact eq_neg_of_add_eq_zero_left hc0
  have ha1_b₁_eq : ⁅(a.elem 1 : L), b₁⁆ =
      -(a.elem 1 : L) + ∑ j ∈ Finset.Icc 2 n, σ j • (a.elem j : L) := by
    have hsum := (a.sum_Icc_coeff_smul_elem a1_b₁).symm
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [hsplit, Finset.sum_insert hnot] at hsum
    have hval := congrArg (Subtype.val : ↥K → L) hsum
    change ⁅(a.elem 1 : L), b₁⁆ =
      σ 1 • (a.elem 1 : L) + ((∑ j ∈ Finset.Icc 2 n, σ j • a.elem j : ↥K) : L) at hval
    rw [coe_finset_sum_ideal, hσ1, neg_one_smul] at hval
    exact hval
  let uK : ↥K := ∑ j ∈ Finset.Icc 2 n, σ j • a.elem (j - 1)
  let d : L := b₁ - (uK : L)
  have hd_notMem : d ∉ K := fun hmem ↦ hb₁_notMem (by
    have h := Submodule.add_mem K.toSubmodule hmem uK.2
    simpa [d] using h)
  obtain ⟨_, hsup_d, hinf_d⟩ := exists_smul_add_mem_of_finrank_quotient_eq_one hcodimL hd_notMem
  have ha1_uK : ⁅(a.elem 1 : L), (uK : L)⁆ = ∑ j ∈ Finset.Icc 2 n, σ j • (a.elem j : L) := by
    change ((⁅a.elem 1, uK⁆ : ↥K) : L) = ∑ j ∈ Finset.Icc 2 n, σ j • (a.elem j : L)
    have hu : ⁅a.elem 1, uK⁆ = ∑ j ∈ Finset.Icc 2 n, σ j • a.elem j := by
      dsimp [uK]
      rw [lie_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [LeftLeibnizAlgebra.lie_smul]
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      rw [a.lie_elem_one_of_lt (by omega) (by omega), Nat.sub_add_cancel (by omega)]
    rw [hu, coe_finset_sum_ideal]
    rfl
  have ha1_d : ⁅(a.elem 1 : L), d⁆ = -(a.elem 1 : L) := by
    dsimp [d]
    rw [LeftLeibnizRing.lie_sub, ha1_b₁_eq, ha1_uK, add_sub_cancel_right]
  have haj_d : ∀ j : ℕ, 2 ≤ j → j ≤ n → ⁅(a.elem j : L), d⁆ = 0 := fun j hj2 hjn ↦ by
    have hmem : (a.elem j : L) ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
      rw [hLeibL]
      exact Submodule.subset_span ⟨j, ⟨hj2, hjn⟩, rfl⟩
    exact LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hmem d
  let γ : ℕ → F := a.coeff (idealLeftMulDeriv K d (a.elem 1))
  have hγ_sum : idealLeftMulDeriv K d (a.elem 1) = ∑ j ∈ Finset.Icc 1 n, γ j • a.elem j :=
    (a.sum_Icc_coeff_smul_elem _).symm
  have hγ1 : γ 1 = 1 := by
    have hswap : ⁅d, (a.elem 1 : L)⁆ + ⁅(a.elem 1 : L), d⁆ ∈
        LeftLeibnizAlgebra.leibnizKernel F L :=
      lie_add_lie_swap_mem_leibnizKernel d (a.elem 1 : L)
    rw [ha1_d, ← sub_eq_add_neg] at hswap
    have hsub_K : idealLeftMulDeriv K d (a.elem 1) - a.elem 1 ∈
        LeftLeibnizAlgebra.leibnizKernel F ↥K :=
      hmem_LeibK_of_mem_LeibL _ hswap
    have hc0 := a.coeff_one_eq_zero_of_mem_leibnizKernel hsub_K (by omega)
    rw [a.coeff_of_mem _ le_rfl (by omega), map_sub, Finsupp.coe_sub, Pi.sub_apply,
      ← a.coeff_of_mem _ le_rfl (by omega), a.repr_elem 1 ⟨0, by omega⟩,
      ite_eq_left rfl, sub_eq_zero] at hc0
    exact hc0
  have hd_ak_K : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      idealLeftMulDeriv K d (a.elem k) =
        (k : F) • a.elem k +
          ∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • a.elem j := by
    intro k hk1 hkn
    have hlem3 := lemma3_derivation_cyclic_nilpotent a (idealLeftMulDeriv K d) γ hγ_sum hk1 hkn
    rwa [hγ1, mul_one] at hlem3
  have hd_ak : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ⁅d, (a.elem k : L)⁆ =
        (k : F) • (a.elem k : L) +
          ∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • (a.elem j : L) := by
    intro k hk1 hkn
    have hval := congrArg (Subtype.val : ↥K → L) (hd_ak_K k hk1 hkn)
    change ⁅d, (a.elem k : L)⁆ = (k : F) • (a.elem k : L) +
      ((∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • a.elem j : ↥K) : L) at hval
    rw [coe_finset_sum_ideal] at hval
    exact hval
  have hdd_mem_A : ⁅d, d⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L :=
    LeftLeibnizAlgebra.lie_self_mem_leibnizKernel d
  have hdd_mem_K : ⁅d, d⁆ ∈ K := by
    rw [hLeibL] at hdd_mem_A
    refine Submodule.span_le.mpr ?_ hdd_mem_A
    rintro _ ⟨j, _, rfl⟩
    exact (a.elem j).2
  let ddK : ↥K := ⟨⁅d, d⁆, hdd_mem_K⟩
  have hddK_mem : ddK ∈ LeftLeibnizAlgebra.leibnizKernel F ↥K :=
    hmem_LeibK_of_mem_LeibL ddK hdd_mem_A
  let δ : ℕ → F := a.coeff ddK
  have hddK_eq : ddK = ∑ j ∈ Finset.Icc 2 n, δ j • a.elem j :=
    a.eq_sum_Icc_two_of_mem_leibnizKernel hddK_mem (by omega)
  have ha1_ddK : ⁅a.elem 1, ddK⁆ = ∑ k ∈ Finset.Icc 3 n, δ (k - 1) • a.elem k := by
    rw [hddK_eq, lie_sum]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n' + 1)]
    simp only [LeftLeibnizAlgebra.lie_smul, a.lie_elem_one_last, smul_zero, add_zero]
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        by have := (Finset.mem_Icc.mp hj).2; omega⟩)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
      (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩,
        by have := (Finset.mem_Icc.mp hk).1; omega⟩)
      fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n' := (Finset.mem_Icc.mp hj).2
    rw [a.lie_elem_one_of_lt (by omega) (by omega), Nat.add_sub_cancel]
  have ha1_dd_rhs : ⁅(a.elem 1 : L), ⁅d, d⁆⁆ =
      ((-(∑ j ∈ Finset.Icc 2 n, γ j • a.elem j) : ↥K) : L) := by
    rw [left_leibniz_add (a.elem 1 : L) d d, ha1_d, LeftLeibnizRing.neg_lie, ha1_d, neg_neg,
      LeftLeibnizRing.lie_neg, hd_ak 1 le_rfl (by omega), Nat.cast_one, one_smul]
    have h1 : (1 + 1 : ℕ) = 2 := rfl
    rw [h1, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    change - ∑ j ∈ Finset.Icc 2 n, γ (j - 1 + 1) • (a.elem j : L) =
      - ((∑ j ∈ Finset.Icc 2 n, γ j • a.elem j : ↥K) : L)
    rw [coe_finset_sum_ideal]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    rfl
  have ha1_ddK_eq : ⁅a.elem 1, ddK⁆ = -(∑ j ∈ Finset.Icc 2 n, γ j • a.elem j) := by
    apply Subtype.ext
    exact ha1_dd_rhs
  have hsum_eq : ∑ k ∈ Finset.Icc 3 n, δ (k - 1) • a.elem k =
      ∑ j ∈ Finset.Icc 2 n, (-γ j) • a.elem j := by
    rw [← ha1_ddK, ha1_ddK_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ (neg_smul (γ j) (a.elem j)).symm
  have hγ2 : γ 2 = 0 := by
    have hc := congrArg (fun x ↦ a.coeff x 2) hsum_eq
    rw [a.coeff_sum_elem _ _ (by omega) hn, a.coeff_sum_elem _ _ (by omega) hn] at hc
    have hnot3 : (2 : ℕ) ∉ Finset.Icc 3 n := by simp
    have hmem2 : (2 : ℕ) ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    rw [ite_eq_right hnot3, ite_eq_left hmem2, eq_comm, neg_eq_zero] at hc
    exact hc
  have hδ_eq : ∀ j ∈ Finset.Icc 2 (n - 1), δ j = -γ (j + 1) := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn1 : j ≤ n - 1 := (Finset.mem_Icc.mp hj).2
    have hc := congrArg (fun x ↦ a.coeff x (j + 1)) hsum_eq
    rw [a.coeff_sum_elem _ _ (by omega) (by omega),
      a.coeff_sum_elem _ _ (by omega) (by omega)] at hc
    have hmem3 : j + 1 ∈ Finset.Icc 3 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmem2 : j + 1 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [ite_eq_left hmem3, ite_eq_left hmem2, Nat.add_sub_cancel] at hc
    exact hc
  have hdd_final : ⁅d, d⁆ =
      - (∑ j ∈ Finset.Icc 2 (n - 1), γ (j + 1) • (a.elem j : L)) +
        δ n • (a.elem n : L) := by
    have hval := congrArg (Subtype.val : ↥K → L) hddK_eq
    change ⁅d, d⁆ = ((∑ j ∈ Finset.Icc 2 n, δ j • a.elem j : ↥K) : L) at hval
    rw [hval, coe_finset_sum_ideal]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n' + 1), Nat.add_sub_cancel,
      SetLike.val_smul]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [SetLike.val_smul, hδ_eq j (by simpa using hj), neg_smul]
  exact ⟨a, d, γ, δ n, hd_notMem, hsup_d, hinf_d, ha1_d, haj_d, hd_ak, hγ2, hdd_final⟩

end TheoremB

/-! ### Characteristic Zero Normalization and Proof of Theorem 3 (Theorem C) -/

section TheoremC

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- In characteristic `0`, any derivation `f` of `K` satisfying
`f(a_k) = k a_k + \sum_{j = k + 1}^n \gamma_{j - k + 1} a_j` maps each tail subspace
`\mathrm{span}_F \{a_m, \ldots, a_n\}` (`m ≥ 1`) surjectively onto itself (`main.tex`,
lines 634–653). -/
theorem exists_preimage_mem_span_Icc_of_upperTriangular [CharZero F] {K : Type v}
    [LeftLeibnizRing K] [LeftLeibnizAlgebra F K] {n : ℕ}
    (a : CyclicNilpotentBasis F K n) (f : K →ₗ[F] K) (γ : ℕ → F)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      f (a.elem k) =
        (k : F) • a.elem k + ∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • a.elem j) :
    ∀ {m : ℕ}, 1 ≤ m →
      ∀ y ∈ Submodule.span F (a.elem '' Set.Icc m n),
        ∃ x ∈ Submodule.span F (a.elem '' Set.Icc m n), f x = y := by
  have haux : ∀ (r : ℕ) {m : ℕ}, 1 ≤ m → n + 1 - m ≤ r →
      ∀ y ∈ Submodule.span F (a.elem '' Set.Icc m n),
        ∃ x ∈ Submodule.span F (a.elem '' Set.Icc m n), f x = y := by
    intro r
    induction r with
    | zero =>
      intro m _ hmr y hy
      have hemp : Set.Icc m n = ∅ := Set.Icc_eq_empty (by omega)
      rw [hemp, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hy
      exact ⟨0, Submodule.zero_mem _, by rw [hy, map_zero]⟩
    | succ r ih =>
      intro m hm1 hmr y hy
      by_cases hmn : m ≤ n
      · have hsub : Submodule.span F (a.elem '' Set.Icc (m + 1) n) ≤
            Submodule.span F (a.elem '' Set.Icc m n) :=
          Submodule.span_mono (Set.image_mono (Set.Icc_subset_Icc_left (by omega)))
        induction hy using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨k, ⟨hmk, hkn⟩, rfl⟩ := h
          rcases eq_or_lt_of_le hmk with rfl | hlt
          · let tail : K := ∑ j ∈ Finset.Icc (m + 1) n, γ (j - m + 1) • a.elem j
            have htail_mem : tail ∈ Submodule.span F (a.elem '' Set.Icc (m + 1) n) :=
              Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
                (Submodule.subset_span ⟨j, Finset.mem_Icc.mp hj, rfl⟩)
            obtain ⟨xt, hxt_mem, hxt_eq⟩ := ih (by omega : 1 ≤ m + 1) (by omega) tail htail_mem
            have hm_ne : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            let x : K := (m : F)⁻¹ • (a.elem m - xt)
            have hx_mem : x ∈ Submodule.span F (a.elem '' Set.Icc m n) :=
              Submodule.smul_mem _ _ (Submodule.sub_mem _
                (Submodule.subset_span ⟨m, ⟨le_rfl, hmn⟩, rfl⟩) (hsub hxt_mem))
            refine ⟨x, hx_mem, ?_⟩
            dsimp [x]
            rw [map_smul, map_sub, hf m hm1 hmn, hxt_eq]
            change (m : F)⁻¹ • ((m : F) • a.elem m + tail - tail) = a.elem m
            rw [add_sub_cancel_right, inv_smul_smul₀ hm_ne]
          · have hk_mem : a.elem k ∈ Submodule.span F (a.elem '' Set.Icc (m + 1) n) :=
              Submodule.subset_span ⟨k, ⟨hlt, hkn⟩, rfl⟩
            obtain ⟨x, hx_mem, hx_eq⟩ := ih (by omega : 1 ≤ m + 1) (by omega) (a.elem k) hk_mem
            exact ⟨x, hsub hx_mem, hx_eq⟩
        | zero => exact ⟨0, Submodule.zero_mem _, map_zero f⟩
        | add _ _ _ _ ha hb =>
          obtain ⟨x₁, hx₁, hfx₁⟩ := ha
          obtain ⟨x₂, hx₂, hfx₂⟩ := hb
          exact ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, by rw [map_add, hfx₁, hfx₂]⟩
        | smul c _ _ ha =>
          obtain ⟨x₁, hx₁, hfx₁⟩ := ha
          exact ⟨c • x₁, Submodule.smul_mem _ c hx₁, by rw [map_smul, hfx₁]⟩
      · have hemp : Set.Icc m n = ∅ := Set.Icc_eq_empty hmn
        rw [hemp, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hy
        exact ⟨0, Submodule.zero_mem _, by rw [hy, map_zero]⟩
  intro m hm y hy
  exact haux (n + 1 - m) hm le_rfl y hy

/-- Existence of `x = \sum_{j = 2}^n \lambda_j a_j \in \textbf{Leib}(K)` with `[d, x] = [d, d]`
(`main.tex`, lines 634–653). -/
theorem exists_leibnizKernel_solution_of_charZero [CharZero F] (K : LeftLeibnizIdeal F L)
    {n : ℕ} (hn : 2 ≤ n) (a : CyclicNilpotentBasis F ↥K n) (d : L) (γ : ℕ → F) (δ_n : F)
    (hd_ak : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ⁅d, (a.elem k : L)⁆ =
        (k : F) • (a.elem k : L) +
          ∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • (a.elem j : L))
    (hdd : ⁅d, d⁆ =
      - (∑ j ∈ Finset.Icc 2 (n - 1), γ (j + 1) • (a.elem j : L)) +
        δ_n • (a.elem n : L)) :
    ∃ (xK : ↥K) (lam : ℕ → F),
      xK ∈ LeftLeibnizAlgebra.leibnizKernel F ↥K ∧
      xK = ∑ j ∈ Finset.Icc 2 n, lam j • a.elem j ∧
      ⁅d, (xK : L)⁆ = ⁅d, d⁆ := by
  have hf : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (idealLeftMulDeriv K d).toLinearMap (a.elem k) =
        (k : F) • a.elem k + ∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • a.elem j := by
    intro k hk1 hkn
    apply Subtype.ext
    change ⁅d, (a.elem k : L)⁆ = (k : F) • (a.elem k : L) +
      ((∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • a.elem j : ↥K) : L)
    rw [coe_finset_sum_ideal]
    exact hd_ak k hk1 hkn
  let ddK : ↥K :=
    - (∑ j ∈ Finset.Icc 2 (n - 1), γ (j + 1) • a.elem j) + δ_n • a.elem n
  have hddK_coe : (ddK : L) = ⁅d, d⁆ := by
    dsimp [ddK]
    rw [coe_finset_sum_ideal, hdd]
    rfl
  have hddK_mem : ddK ∈ Submodule.span F (a.elem '' Set.Icc 2 n) := by
    refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_
    · refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn1 : j ≤ n - 1 := (Finset.mem_Icc.mp hj).2
      exact Submodule.subset_span ⟨j, ⟨hj2, by omega⟩, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, ⟨hn, le_rfl⟩, rfl⟩)
  obtain ⟨xK, hxK_mem, hxK_eq⟩ := exists_preimage_mem_span_Icc_of_upperTriangular a
    (idealLeftMulDeriv K d).toLinearMap γ hf (by omega : 1 ≤ 2) ddK hddK_mem
  have hxK_leib : xK ∈ LeftLeibnizAlgebra.leibnizKernel F ↥K := by
    rwa [a.leibnizKernel_eq_span_tail]
  refine ⟨xK, a.coeff xK, hxK_leib,
    a.eq_sum_Icc_two_of_mem_leibnizKernel hxK_leib (by omega), ?_⟩
  have hval := congrArg (Subtype.val : ↥K → L) hxK_eq
  change ⁅d, (xK : L)⁆ = (ddK : L) at hval
  rw [hval, hddK_coe]

/-- When `[s, s] = 0`, the cyclic subalgebra `\langle s \rangle` coincides with the `1`-dimensional
subspace `Fs` (`main.tex`, line 128). -/
theorem cyclicSubalgebra_toSubmodule_eq_span_singleton_of_lie_self_eq_zero
    {s : L} (hss : ⁅s, s⁆ = 0) :
    (cyclicSubalgebra F s).toSubmodule = Submodule.span F {s} := by
  rw [prop1_iii s]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨k, hk, rfl⟩
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact Submodule.mem_span_singleton_self s
    · have h2 : ln 2 s = 0 := hss
      rw [ln_eq_zero_of_ge (by omega : 1 ≤ 2) hgt h2]
      exact Submodule.zero_mem _
  · rintro _ rfl
    exact ⟨1, le_rfl, rfl⟩

/-- Upper-triangular expansion and standard basis property of `b_k = \textbf{ln}_k(b_1)` where
`b_1 = a_1 + [a_1, x]` (`main.tex`, lines 708–760). -/
theorem cyclicNilpotentBasis_of_shifted_generator {K : Type v}
    [LeftLeibnizRing K] [LeftLeibnizAlgebra F K] {n : ℕ} (hn : 2 ≤ n)
    (a : CyclicNilpotentBasis F K n) (xK : K) (lam : ℕ → F)
    (hxK_leib : xK ∈ LeftLeibnizAlgebra.leibnizKernel F K)
    (hxK_sum : xK = ∑ i ∈ Finset.Icc 2 n, lam i • a.elem i) :
    let b₁ : K := a.elem 1 + ⁅a.elem 1, xK⁆
    (∀ y : K, ⁅b₁, y⁆ = ⁅a.elem 1, y⁆) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      ln k b₁ = a.elem k + ∑ i ∈ Finset.Icc 2 (n - k), lam i • a.elem (i + k)) ∧
    ln n b₁ = a.elem n ∧
    ln (n + 1) b₁ = 0 ∧
    ∃ b : CyclicNilpotentBasis F K n, ∀ k : ℕ, 1 ≤ k → k ≤ n → b.elem k = ln k b₁ := by
  classical
  intro b₁
  have ha1_xK_leib : ⁅a.elem 1, xK⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F K :=
    LeftLeibnizAlgebra.lie_mem_leibnizKernel_right (a.elem 1) hxK_leib
  have hlie_b₁ : ∀ y : K, ⁅b₁, y⁆ = ⁅a.elem 1, y⁆ := fun y ↦ by
    dsimp [b₁]
    rw [LeftLeibnizRing.add_lie,
      LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel ha1_xK_leib y, add_zero]
  have hln_all : ∀ k : ℕ, 1 ≤ k →
      ln k b₁ = a.elem k + ∑ i ∈ Finset.Icc 2 n, lam i • a.elem (i + k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction m with
    | zero =>
      rw [zero_add, ln_one]
      dsimp [b₁]
      congr 1
      rw [hxK_sum, lie_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [LeftLeibnizAlgebra.lie_smul, a.lie_elem_one_of_pos (by omega)]
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, ln_succ_of_pos hm1, hlie_b₁, ih,
        LeftLeibnizRing.lie_add, a.lie_elem_one_of_pos hm1, lie_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [LeftLeibnizAlgebra.lie_smul, a.lie_elem_one_of_pos (by omega), add_assoc]
  have hln_trunc : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ln k b₁ = a.elem k + ∑ i ∈ Finset.Icc 2 (n - k), lam i • a.elem (i + k) := by
    intro k hk1 hkn
    rw [hln_all k hk1]
    congr 1
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun i hi hnot ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hik : n < i + k := by
      simp only [Finset.mem_Icc, not_and] at hnot
      have := hnot hi2
      omega
    rw [a.elem_of_gt hik, smul_zero]
  have hln_n : ln n b₁ = a.elem n := by
    rw [hln_trunc n (by omega) le_rfl, Nat.sub_self]
    simp
  have hln_succ : ln (n + 1) b₁ = 0 := by
    rw [ln_succ_of_pos (by omega : 1 ≤ n), hlie_b₁, hln_n, a.lie_elem_one_last]
  have hln_gt : ∀ t ≥ n + 1, ln t b₁ = 0 :=
    fun t ht ↦ ln_eq_zero_of_ge (by omega : 1 ≤ n + 1) ht hln_succ
  let v : Fin n → K := fun i ↦ ln (i.1 + 1) b₁
  have hlin_v : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnot
    push Not at hnot
    have hex_i : ∃ k : ℕ, ∃ hk : k < n, g ⟨k, hk⟩ ≠ 0 := by
      obtain ⟨i, hi⟩ := hnot; exact ⟨i.1, i.2, hi⟩
    let r := Nat.find hex_i
    obtain ⟨hr_lt, hgr_ne⟩ := Nat.find_spec hex_i
    have hgr_min : ∀ k < r, ∀ hk : k < n, g ⟨k, hk⟩ = 0 := fun k hkr hk ↦
      Classical.not_not.mp fun hne ↦ Nat.find_min hex_i hkr ⟨hk, hne⟩
    let L_b₁ : Module.End F K := LeftLeibnizAlgebra.leftMul F K b₁
    have hLb₁_pow : ∀ (d : ℕ) (k : ℕ), 1 ≤ k → (L_b₁ ^ d) (ln k b₁) = ln (k + d) b₁ := by
      intro d
      induction d with
      | zero => intro k _; simp
      | succ d ih =>
        intro k hk
        rw [pow_succ', mul_apply_eq_comp, ih k hk]
        change ⁅b₁, ln (k + d) b₁⁆ = ln (k + (d + 1)) b₁
        rw [← add_assoc, ln_succ_of_pos (hk.trans (Nat.le_add_right k d))]
    have happly := congrArg (L_b₁ ^ (n - 1 - r)) hg
    rw [map_zero, map_sum] at happly
    have hsum_eq : ∑ i : Fin n, (L_b₁ ^ (n - 1 - r)) (g i • v i) =
        g ⟨r, hr_lt⟩ • ln n b₁ := by
      rw [Finset.sum_eq_single ⟨r, hr_lt⟩]
      · rw [map_smul, hLb₁_pow (n - 1 - r) (r + 1) (by omega)]
        congr 2; omega
      · intro i _ hir
        rw [map_smul, hLb₁_pow (n - 1 - r) (i.1 + 1) (by omega)]
        rcases lt_trichotomy i.1 r with hlt | heq | hgt
        · rw [hgr_min i.1 hlt i.2, zero_smul]
        · exact False.elim (hir (Fin.ext heq))
        · rw [hln_gt (i.1 + 1 + (n - 1 - r)) (by omega), smul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum_eq, hln_n] at happly
    have han_ne : a.elem n ≠ 0 := by
      rw [a.elem_of_mem (by omega) le_rfl]
      exact a.basis.ne_zero ⟨n - 1, by omega⟩
    exact hgr_ne ((smul_eq_zero.mp happly).resolve_right han_ne)
  have ha_mem_span : ∀ (r : ℕ) {k : ℕ}, 1 ≤ k → n + 1 - k ≤ r →
      a.elem k ∈ Submodule.span F (Set.range v) := by
    intro r
    induction r with
    | zero =>
      intro k _ hkr
      rw [a.elem_of_gt (by omega)]
      exact Submodule.zero_mem _
    | succ r ih =>
      intro k hk1 hkr
      by_cases hkn : k ≤ n
      · have hln_mem : ln k b₁ ∈ Submodule.span F (Set.range v) :=
          Submodule.subset_span ⟨⟨k - 1, by omega⟩, by dsimp [v]; rw [Nat.sub_add_cancel hk1]⟩
        have htail_mem : ∑ i ∈ Finset.Icc 2 n, lam i • a.elem (i + k) ∈
            Submodule.span F (Set.range v) :=
          Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (ih
            (by have := (Finset.mem_Icc.mp hi).1; omega)
            (by have := (Finset.mem_Icc.mp hi).1; omega))
        have heq : a.elem k = ln k b₁ - ∑ i ∈ Finset.Icc 2 n, lam i • a.elem (i + k) := by
          rw [hln_all k hk1, add_sub_cancel_right]
        rw [heq]
        exact Submodule.sub_mem _ hln_mem htail_mem
      · rw [a.elem_of_gt (by omega)]
        exact Submodule.zero_mem _
  have hspan_v : Submodule.span F (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← a.basis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [a.basis_eq_elem i]
    exact ha_mem_span (n + 1 - (i.1 + 1)) (by omega) le_rfl
  let bv : Module.Basis (Fin n) F K := Module.Basis.mk hlin_v hspan_v.ge
  let b : CyclicNilpotentBasis F K n :=
    { basis := bv
      lie_zero_left := fun j _ ↦ by
        simp only [bv, Module.Basis.coe_mk, v, zero_add]
        rw [ln_one, ← ln_succ_of_pos (show 1 ≤ j.1 + 1 by omega)]
        split_ifs with h
        · rfl
        · have hjeq : j.1 + 1 = n := by omega
          rw [hjeq, hln_succ]
      lie_pos_left := fun m k hm ↦ by
        simp only [bv, Module.Basis.coe_mk, v]
        exact (prop1_i b₁ (Nat.succ_lt_succ hm)).1 }
  refine ⟨hlie_b₁, hln_trunc, hln_n, hln_succ, b, fun k hk1 hkn ↦ ?_⟩
  rw [b.elem_of_mem hk1 hkn]
  change bv ⟨k - 1, by omega⟩ = ln k b₁
  simp only [bv, Module.Basis.coe_mk, v]
  congr 1; omega

/-- **Theorem 3 / Theorem C** (``, `main.tex`, lines 125–137 and 616–761):
Let `L` be a non-nilpotent left Leibniz algebra of finite dimension `n + 1 ≥ 3` over a field `F`
of characteristic `0`. Suppose that `L` includes an ideal `K` of codimension `1` such that `K` as a
subalgebra is cyclic and nilpotent. Then `L` has an element `s ∉ K` and `K` has a standard basis
`b : CyclicNilpotentBasis F ↥K n` (`b_1, \ldots, b_n`) such that:
- `[s, s] = 0` (so `\langle s \rangle = Fs`), and `L = K \oplus \langle s \rangle`,
- `[b_1, b_1] = b_2`, `[b_1, b_{j - 1}] = b_j` (`3 ≤ j ≤ n`), `[b_1, b_n] = 0`, `[b_m, b_k] = 0`
  (`m > 1`, `1 ≤ k ≤ n`),
- `[b_1, s] = -b_1` and `[b_j, s] = 0` for `2 ≤ j ≤ n`,
- `[s, b_j] = j b_j` for `1 ≤ j ≤ n`. -/
theorem theoremC [CharZero F] [FiniteDimensional F L] {n : ℕ} (hn : 2 ≤ n)
    (hdimL : Module.finrank F L = n + 1)
    (hnotNil : ¬ IsNilpotent F L)
    (K : LeftLeibnizIdeal F L) (hcodimL : Module.finrank F (L ⧸ K) = 1)
    (hcycK : IsCyclicSubalgebra F K.toLeftLeibnizSubalgebra)
    (hnilK : IsNilpotent F ↥K) :
    ∃ (b : CyclicNilpotentBasis F ↥K n) (s : L),
      s ∉ K ∧
      ⁅s, s⁆ = 0 ∧
      (cyclicSubalgebra F s).toSubmodule = Submodule.span F {s} ∧
      K.toSubmodule ⊔ (cyclicSubalgebra F s).toSubmodule = ⊤ ∧
      K.toSubmodule ⊓ (cyclicSubalgebra F s).toSubmodule = ⊥ ∧
      ⁅(b.elem 1 : L), s⁆ = -(b.elem 1 : L) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ n → ⁅(b.elem j : L), s⁆ = 0) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n → ⁅s, (b.elem j : L)⁆ = (j : F) • (b.elem j : L)) := by
  obtain ⟨a, d, γ, δ_n, hd_notMem, _, _, ha1_d, _, hd_ak, _, hdd⟩ :=
    theoremB hn hdimL hnotNil K hcodimL hcycK hnilK
  have hLeibL : LeftLeibnizAlgebra.leibnizKernel F L =
      Submodule.span F ((fun j ↦ (a.elem j : L)) '' Set.Icc 2 n) :=
    leibnizKernel_eq_span_tail_of_codim_one K hcodimL a hn
  obtain ⟨xK, lam, hxK_leib, hxK_sum, hdxK⟩ :=
    exists_leibnizKernel_solution_of_charZero K hn a d γ δ_n hd_ak hdd
  have hx_leibL : (xK : L) ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
    rw [hxK_sum, coe_finset_sum_ideal, hLeibL]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [SetLike.val_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Icc.mp hj, rfl⟩)
  let s : L := d - (xK : L)
  have hs_notMem : s ∉ K := fun hmem ↦ hd_notMem (by
    have h := Submodule.add_mem K.toSubmodule hmem xK.2
    simpa [s] using h)
  have hs_lie : ∀ y : L, ⁅s, y⁆ = ⁅d, y⁆ := fun y ↦ by
    dsimp [s]
    rw [LeftLeibnizRing.sub_lie,
      LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hx_leibL y, sub_zero]
  have hss : ⁅s, s⁆ = 0 := by
    rw [hs_lie s]
    dsimp [s]
    rw [LeftLeibnizRing.lie_sub, hdxK, sub_self]
  have hcyc_s : (cyclicSubalgebra F s).toSubmodule = Submodule.span F {s} :=
    cyclicSubalgebra_toSubmodule_eq_span_singleton_of_lie_self_eq_zero hss
  obtain ⟨_, hsup_s, hinf_s⟩ := exists_smul_add_mem_of_finrank_quotient_eq_one hcodimL hs_notMem
  rw [← hcyc_s] at hsup_s hinf_s
  let b₁ : ↥K := a.elem 1 + ⁅a.elem 1, xK⁆
  have hb₁_coe : (b₁ : L) = (a.elem 1 : L) + ⁅(a.elem 1 : L), (xK : L)⁆ := rfl
  obtain ⟨_, _, _, _, b, hb_elem⟩ :=
    cyclicNilpotentBasis_of_shifted_generator hn a xK lam hxK_leib hxK_sum
  have hb_elem_L : ∀ j : ℕ, 1 ≤ j → j ≤ n → (b.elem j : L) = ln j (b₁ : L) := by
    intro j hj1 hjn
    have h1 : b.elem j = ln j b₁ := hb_elem j hj1 hjn
    rw [h1, ← coe_ln_subalgebra K.toLeftLeibnizSubalgebra b₁ j]
    rfl
  have hb1_eq : (b.elem 1 : L) = (b₁ : L) := by
    rw [hb_elem_L 1 le_rfl (by omega), ln_one]
  have hlie_add_z_s : ∀ z ∈ LeftLeibnizAlgebra.leibnizKernel F L,
      ⁅(a.elem 1 : L) + z, s⁆ = -(b₁ : L) := by
    intro z hz
    rw [LeftLeibnizRing.add_lie,
      LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hz s, add_zero]
    dsimp [s]
    rw [LeftLeibnizRing.lie_sub, ha1_d, hb₁_coe]
    abel
  have hb1_s : ⁅(b₁ : L), s⁆ = -(b₁ : L) := by
    have hz : ⁅(a.elem 1 : L), (xK : L)⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L :=
      LeftLeibnizAlgebra.lie_mem_leibnizKernel_right (a.elem 1 : L) hx_leibL
    rw [hb₁_coe]
    exact hlie_add_z_s ⁅(a.elem 1 : L), (xK : L)⁆ hz
  have hsb1_sub_mem : ⁅s, (b₁ : L)⁆ - (a.elem 1 : L) ∈
      LeftLeibnizAlgebra.leibnizKernel F L := by
    have h1 : ⁅s, (b₁ : L)⁆ + ⁅(b₁ : L), s⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L :=
      lie_add_lie_swap_mem_leibnizKernel s (b₁ : L)
    rw [hb1_s] at h1
    have h2 : ⁅(a.elem 1 : L), (xK : L)⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L :=
      LeftLeibnizAlgebra.lie_mem_leibnizKernel_right (a.elem 1 : L) hx_leibL
    have hadd := Submodule.add_mem _ h1 h2
    have heq : ⁅s, (b₁ : L)⁆ + -(b₁ : L) + ⁅(a.elem 1 : L), (xK : L)⁆ =
        ⁅s, (b₁ : L)⁆ - (a.elem 1 : L) := by
      rw [hb₁_coe]
      abel
    rwa [heq] at hadd
  have hsb1_s : ⁅⁅s, (b₁ : L)⁆, s⁆ = -(b₁ : L) := by
    have heq : ⁅s, (b₁ : L)⁆ = (a.elem 1 : L) + (⁅s, (b₁ : L)⁆ - (a.elem 1 : L)) := by abel
    rw [heq]
    exact hlie_add_z_s (⁅s, (b₁ : L)⁆ - (a.elem 1 : L)) hsb1_sub_mem
  have hs_b1 : ⁅s, (b₁ : L)⁆ = (b₁ : L) := by
    have hleib := left_leibniz_add s (b₁ : L) s
    rw [hb1_s, LeftLeibnizRing.lie_neg, hss, LeftLeibnizRing.lie_zero, add_zero, hsb1_s] at hleib
    exact neg_injective hleib
  have hs_ln : ∀ j : ℕ, 1 ≤ j → ⁅s, ln j (b₁ : L)⁆ = (j : F) • ln j (b₁ : L) := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; clear hj
    induction m with
    | zero =>
      rw [zero_add, ln_one, Nat.cast_one, one_smul, hs_b1]
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, ln_succ_of_pos hm1,
        left_leibniz_add s (b₁ : L) (ln (m + 1) (b₁ : L)), hs_b1, ih,
        LeftLeibnizAlgebra.lie_smul]
      calc ⁅(b₁ : L), ln (m + 1) (b₁ : L)⁆ +
            ((m + 1 : ℕ) : F) • ⁅(b₁ : L), ln (m + 1) (b₁ : L)⁆
        _ = (1 : F) • ⁅(b₁ : L), ln (m + 1) (b₁ : L)⁆ +
              ((m + 1 : ℕ) : F) • ⁅(b₁ : L), ln (m + 1) (b₁ : L)⁆ := by rw [one_smul]
        _ = ((m + 1 + 1 : ℕ) : F) • ⁅(b₁ : L), ln (m + 1) (b₁ : L)⁆ := by
              rw [← add_smul]; congr 1; push_cast; ring
  have hbj_s : ∀ j : ℕ, 2 ≤ j → j ≤ n → ⁅(b.elem j : L), s⁆ = 0 := fun j hj2 hjn ↦ by
    rw [hb_elem_L j (by omega) hjn]
    exact lie_ln_left_eq_zero (by omega : 1 < j) (b₁ : L) s
  refine ⟨b, s, hs_notMem, hss, hcyc_s, hsup_s, hinf_s, ?_, hbj_s, fun j hj1 hjn ↦ ?_⟩
  · rw [hb1_eq]; exact hb1_s
  · rw [hb_elem_L j hj1 hjn]; exact hs_ln j hj1

end TheoremC

/-! ### Concrete `(n + 1)`-Dimensional Non-Nilpotent Model Algebra and Joint Non-Vacuity -/

section NonNilpotentModel

/-- A cyclic left Leibniz algebra `K` with generator `a` satisfying `\textbf{ln}_{n + 1}(a) = 0` is
nilpotent (`\gamma_{n + 1}(K) = ⊥`). -/
theorem isNilpotent_of_cyclicSubalgebra_eq_top_of_ln_eq_zero {F : Type u} {K : Type v}
    [Field F] [LeftLeibnizRing K] [LeftLeibnizAlgebra F K] {a : K}
    (hcyc : cyclicSubalgebra F a = ⊤) {n : ℕ} (hln : ln (n + 1) a = 0) :
    IsNilpotent F K := by
  have htop : (⊤ : Submodule F K) = lnTailSpan F 1 a := by
    rw [← LeftLeibnizSubalgebra.top_toSubmodule, ← hcyc, prop1_iii a]
    rfl
  have hlcs : ∀ m : ℕ,
      LeftLeibnizAlgebra.lowerCentralSeries F K ((m + 1 : ℕ) : Ordinal.{v}) =
        lnTailSpan F (m + 1) a := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one, htop]
    | succ m ih =>
      have h1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hord : (1 : Ordinal.{v}) ≤ ((m + 1 : ℕ) : Ordinal.{v}) := by exact_mod_cast h1
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Nat.cast_add_one (m + 1),
        LeftLeibnizAlgebra.lowerCentralSeries_add_one hord, ih, htop,
        bracketSubmodule_lnTailSpan_one_lnTailSpan a h1]
  refine ⟨n, ?_⟩
  rw [hlcs n, eq_bot_iff, lnTailSpan_def, Submodule.span_le]
  rintro _ ⟨t, ht, rfl⟩
  rw [ln_eq_zero_of_ge (by omega : 1 ≤ n + 1) ht hln]
  exact Submodule.zero_mem _

/-- Concrete `(n + 1)`-dimensional non-nilpotent left Leibniz algebra `(Fin n → F) × F` realizing
the structure of Theorem B and Theorem C for any `n ≥ 2` (`main.tex`, lines 125–137). -/
def NonNilpotentModel (F : Type u) (n : ℕ) : Type u := (Fin n → F) × F

namespace NonNilpotentModel

variable {F : Type u} {n : ℕ}

/-- Constructor for `NonNilpotentModel F n`. -/
def mk (v : Fin n → F) (s : F) : NonNilpotentModel F n := (v, s)

/-- First projection (`K`-coordinates) of `NonNilpotentModel F n`. -/
def vec (x : NonNilpotentModel F n) : Fin n → F := x.1

/-- Second projection (`s`-coordinate) of `NonNilpotentModel F n`. -/
def scal (x : NonNilpotentModel F n) : F := x.2

@[ext] theorem ext {x y : NonNilpotentModel F n} (h₁ : x.vec = y.vec) (h₂ : x.scal = y.scal) :
    x = y :=
  Prod.ext h₁ h₂

@[simp] theorem vec_mk (v : Fin n → F) (s : F) : (mk v s).vec = v := rfl
@[simp] theorem scal_mk (v : Fin n → F) (s : F) : (mk v s).scal = s := rfl

variable [Field F]

instance instAddCommGroup : AddCommGroup (NonNilpotentModel F n) :=
  inferInstanceAs (AddCommGroup ((Fin n → F) × F))

instance instModule : Module F (NonNilpotentModel F n) :=
  inferInstanceAs (Module F ((Fin n → F) × F))

instance instFiniteDimensional : FiniteDimensional F (NonNilpotentModel F n) :=
  inferInstanceAs (FiniteDimensional F ((Fin n → F) × F))

@[simp] theorem vec_zero : (0 : NonNilpotentModel F n).vec = 0 := rfl
@[simp] theorem scal_zero : (0 : NonNilpotentModel F n).scal = 0 := rfl
@[simp] theorem vec_add (x y : NonNilpotentModel F n) : (x + y).vec = x.vec + y.vec := rfl
@[simp] theorem scal_add (x y : NonNilpotentModel F n) : (x + y).scal = x.scal + y.scal := rfl
@[simp] theorem vec_smul (r : F) (x : NonNilpotentModel F n) : (r • x).vec = r • x.vec := rfl
@[simp] theorem scal_smul (r : F) (x : NonNilpotentModel F n) : (r • x).scal = r * x.scal := rfl

instance instBracket : Bracket (NonNilpotentModel F n) (NonNilpotentModel F n) where
  bracket x y :=
    mk (fun i : Fin n ↦
      (if h0 : 0 < n then x.vec ⟨0, h0⟩ else 0) *
        (if hi : 0 < i.1 then y.vec ⟨i.1 - 1, by omega⟩ else -y.scal) +
      x.scal * ((i.1 + 1 : ℕ) : F) * y.vec i) 0

@[simp] theorem bracket_vec (x y : NonNilpotentModel F n) (i : Fin n) :
    (⁅x, y⁆ : NonNilpotentModel F n).vec i =
      (if h0 : 0 < n then x.vec ⟨0, h0⟩ else 0) *
        (if hi : 0 < i.1 then y.vec ⟨i.1 - 1, by omega⟩ else -y.scal) +
      x.scal * ((i.1 + 1 : ℕ) : F) * y.vec i := rfl

@[simp] theorem bracket_scal (x y : NonNilpotentModel F n) :
    (⁅x, y⁆ : NonNilpotentModel F n).scal = 0 := rfl

theorem bracket_vec_zero (x y : NonNilpotentModel F n) (h0 : 0 < n) :
    (⁅x, y⁆ : NonNilpotentModel F n).vec ⟨0, h0⟩ =
      -(x.vec ⟨0, h0⟩ * y.scal) + x.scal * y.vec ⟨0, h0⟩ := by
  rw [bracket_vec, dite_eq_left h0, dite_eq_right (Nat.lt_irrefl 0)]
  dsimp
  push_cast
  ring

theorem bracket_vec_pos (x y : NonNilpotentModel F n) (h0 : 0 < n) (i : Fin n) (hi : 0 < i.1) :
    (⁅x, y⁆ : NonNilpotentModel F n).vec i =
      x.vec ⟨0, h0⟩ * y.vec ⟨i.1 - 1, by omega⟩ + x.scal * ((i.1 + 1 : ℕ) : F) * y.vec i := by
  rw [bracket_vec, dite_eq_left h0, dite_eq_left hi]

instance instLeftLeibnizRing : LeftLeibnizRing (NonNilpotentModel F n) where
  add_lie x y z := by
    ext i
    · simp only [vec_add, scal_add, Pi.add_apply, bracket_vec]
      split_ifs <;> ring
    · simp
  lie_add x y z := by
    ext i
    · simp only [vec_add, scal_add, Pi.add_apply, bracket_vec]
      split_ifs <;> ring
    · simp
  leibniz_lie x y z := by
    ext i
    · have h0 : 0 < n := Nat.zero_lt_of_lt i.2
      rw [vec_add, Pi.add_apply]
      by_cases hi1 : 0 < i.1
      · rw [bracket_vec_pos x ⁅y, z⁆ h0 i hi1, bracket_vec_pos ⁅x, y⁆ z h0 i hi1,
          bracket_vec_pos y ⁅x, z⁆ h0 i hi1, bracket_vec_zero x y h0, bracket_scal]
        by_cases hi2 : 0 < (⟨i.1 - 1, by omega⟩ : Fin n).1
        · rw [bracket_vec_pos y z h0 ⟨i.1 - 1, by omega⟩ hi2,
            bracket_vec_pos x z h0 ⟨i.1 - 1, by omega⟩ hi2,
            bracket_vec_pos y z h0 i hi1, bracket_vec_pos x z h0 i hi1]
          have hcast : (((⟨i.1 - 1, by omega⟩ : Fin n).1 + 1 : ℕ) : F) = (i.1 : F) := by
            dsimp
            rw [Nat.sub_add_cancel hi1]
          rw [hcast]
          push_cast
          ring
        · have hi_eq1 : i.1 = 1 := by dsimp at hi2; omega
          have hidx0 : (⟨i.1 - 1, by omega⟩ : Fin n) = ⟨0, h0⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx0, bracket_vec_zero y z h0, bracket_vec_zero x z h0,
            bracket_vec_pos y z h0 i hi1, bracket_vec_pos x z h0 i hi1]
          simp only [hi_eq1]
          push_cast
          ring
      · have hidx0 : i = ⟨0, h0⟩ := by apply Fin.ext; dsimp; omega
        subst hidx0
        rw [bracket_vec_zero x ⁅y, z⁆ h0, bracket_vec_zero ⁅x, y⁆ z h0,
          bracket_vec_zero y ⁅x, z⁆ h0, bracket_vec_zero x y h0,
          bracket_vec_zero y z h0, bracket_vec_zero x z h0]
        simp only [bracket_scal]
        ring
    · simp

instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra F (NonNilpotentModel F n) where
  smul_lie r x y := by
    ext i
    · simp only [vec_smul, scal_smul, Pi.smul_apply, smul_eq_mul, bracket_vec]
      split_ifs <;> ring
    · simp
  lie_smul r x y := by
    ext i
    · simp only [vec_smul, scal_smul, Pi.smul_apply, smul_eq_mul, bracket_vec]
      split_ifs <;> ring
    · simp

variable (F n) in
/-- The generator `s = (0, 1)` of the complementary `1`-dimensional subalgebra (`main.tex`,
line 128). -/
def s : NonNilpotentModel F n := mk 0 1

variable (F n) in
/-- The `1`-indexed basis elements `b_1, \ldots, b_n` of `K = (Fin n → F) × {0}`. -/
noncomputable def bElem (j : ℕ) : NonNilpotentModel F n :=
  if h : 1 ≤ j ∧ j ≤ n then mk (Pi.single ⟨j - 1, by omega⟩ 1) 0 else 0

theorem bElem_of_mem {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    bElem F n j = mk (Pi.single ⟨j - 1, by omega⟩ 1) 0 :=
  dite_eq_left ⟨hj1, hjn⟩

theorem bElem_of_notMem {j : ℕ} (hj : ¬(1 ≤ j ∧ j ≤ n)) :
    bElem F n j = 0 :=
  dite_eq_right hj

theorem lie_bElem_one_bElem {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ⁅bElem F n 1, bElem F n k⁆ = bElem F n (k + 1) := by
  have h0 : 0 < n := by omega
  rw [bElem_of_mem le_rfl h0, bElem_of_mem hk1 hkn]
  rcases lt_or_eq_of_le hkn with hlt | hkeq
  · rw [bElem_of_mem (by omega) hlt]
    ext i
    · simp only [bracket_vec, vec_mk, scal_mk, dite_eq_left h0, Pi.single_eq_same, one_mul,
        zero_mul, add_zero]
      by_cases hi : 0 < i.1
      · rw [dite_eq_left hi, Pi.single_apply, Pi.single_apply]
        by_cases heq : i.1 = k
        · have h1 : (⟨i.1 - 1, by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          have h2 : i = ⟨k + 1 - 1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h1 : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ ⟨k - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : i ≠ ⟨k + 1 - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [ite_eq_right h1, ite_eq_right h2]
      · rw [dite_eq_right hi, neg_zero]
        have hne : i ≠ ⟨k + 1 - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne]
    · simp
  · rw [bElem_of_notMem (by omega)]
    ext i
    · simp only [bracket_vec, vec_mk, scal_mk, dite_eq_left h0, Pi.single_eq_same, one_mul,
        zero_mul, add_zero, vec_zero, Pi.zero_apply]
      by_cases hi : 0 < i.1
      · rw [dite_eq_left hi]
        have hne : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ ⟨k - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne]
      · rw [dite_eq_right hi, neg_zero]
    · simp

theorem ln_bElem_one {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    ln k (bElem F n 1) = bElem F n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1; clear hk1
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, ln_succ_of_pos hm1, ih (by omega),
      lie_bElem_one_bElem hm1 (by omega)]

theorem lie_s_bElem {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ⁅s F n, bElem F n j⁆ = (j : F) • bElem F n j := by
  have h0 : 0 < n := by omega
  rw [bElem_of_mem hj1 hjn]
  ext i
  · simp only [s, bracket_vec, vec_mk, scal_mk, dite_eq_left h0, Pi.zero_apply, zero_mul, zero_add,
      one_mul, vec_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = ⟨j - 1, by omega⟩
    · subst hij
      rw [Pi.single_eq_same, mul_one, mul_one]
      change (((j - 1) + 1 : ℕ) : F) = (j : F)
      rw [Nat.sub_add_cancel hj1]
    · rw [Pi.single_eq_of_ne hij, mul_zero, mul_zero]
  · simp [s]

theorem bElem_one_ne_zero (hn : 1 ≤ n) : bElem F n 1 ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg vec h) ⟨0, by omega⟩
  rw [bElem_of_mem le_rfl hn] at h1
  simp at h1

/-- Iterated brackets `[s, [s, \ldots, [s, b_1]\ldots]]` fix `b_1 ≠ 0`, so `NonNilpotentModel F n`
is non-nilpotent for every `n ≥ 1`. -/
theorem not_isNilpotent (hn : 1 ≤ n) : ¬ IsNilpotent F (NonNilpotentModel F n) := by
  have hmem : ∀ m : ℕ, bElem F n 1 ∈
      LeftLeibnizAlgebra.lowerCentralSeries F (NonNilpotentModel F n)
        ((m + 1 : ℕ) : Ordinal.{u}) := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one]
      trivial
    | succ m ih =>
      have h1_le : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hord : (1 : Ordinal.{u}) ≤ ((m + 1 : ℕ) : Ordinal.{u}) := by
        exact_mod_cast h1_le
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Nat.cast_add_one (m + 1),
        LeftLeibnizAlgebra.lowerCentralSeries_add_one hord]
      have hsb1 : ⁅s F n, bElem F n 1⁆ = bElem F n 1 := by
        simpa using lie_s_bElem (F := F) (n := n) le_rfl hn
      rw [← hsb1]
      exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top ih
  rintro ⟨k, hk⟩
  have hb1 : bElem F n 1 ∈ (⊥ : Submodule F (NonNilpotentModel F n)) := by
    rw [← hk]; exact hmem k
  exact bElem_one_ne_zero hn ((Submodule.mem_bot F).mp hb1)

variable (F n) in
/-- The codimension-`1` ideal `K = (Fin n → F) × {0}` of `NonNilpotentModel F n`. -/
def KIdeal : LeftLeibnizIdeal F (NonNilpotentModel F n) where
  carrier := {x | x.scal = 0}
  add_mem' {x y} hx hy := by change x.scal + y.scal = 0; rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' r {x} hx := by change r * x.scal = 0; rw [hx, mul_zero]
  lie_mem_left' {x} _ y := rfl
  lie_mem_right' x {y} _ := rfl

/-- Linear equivalence `NonNilpotentModel F n ≃ₗ[F] (Fin n → F) × F`. -/
def linearEquivProd : NonNilpotentModel F n ≃ₗ[F] (Fin n → F) × F where
  toFun x := (x.vec, x.scal)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_nonNilpotentModel :
    Module.finrank F (NonNilpotentModel F n) = n + 1 := by
  rw [(linearEquivProd (F := F) (n := n)).finrank_eq, Module.finrank_prod, Module.finrank_pi,
    Fintype.card_fin, Module.finrank_self]

theorem vec_sum {ι : Type*} (t : Finset ι) (f : ι → NonNilpotentModel F n) :
    (∑ i ∈ t, f i).vec = ∑ i ∈ t, (f i).vec :=
  Prod.fst_sum

theorem scal_sum {ι : Type*} (t : Finset ι) (f : ι → NonNilpotentModel F n) :
    (∑ i ∈ t, f i).scal = ∑ i ∈ t, (f i).scal :=
  Prod.snd_sum

theorem kIdeal_eq_cyclicSubalgebra (hn : 1 ≤ n) :
    (KIdeal F n).toLeftLeibnizSubalgebra = cyclicSubalgebra F (bElem F n 1) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    change x.scal = 0 at hx
    have hsum : ∑ i : Fin n, x.vec i • bElem F n (i.1 + 1) = x := by
      ext j
      · rw [vec_sum, Finset.sum_apply]
        have hterm : ∀ i : Fin n, (x.vec i • bElem F n (i.1 + 1)).vec j =
            if j = i then x.vec i else 0 := fun i ↦ by
          rw [bElem_of_mem (by omega) (by omega), vec_smul, vec_mk, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, show (⟨i.1 + 1 - 1, by omega⟩ : Fin n) = i from Fin.ext (by simp)]
          split_ifs with hij
          · subst hij; ring
          · ring
        simp [hterm]
      · rw [scal_sum, hx]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [bElem_of_mem (by omega) (by omega)]
        simp
    rw [← hsum]
    refine Submodule.sum_mem (cyclicSubalgebra F (bElem F n 1)).toSubmodule fun i _ ↦ ?_
    refine Submodule.smul_mem _ (x.vec i) ?_
    have hln_i : ln (i.1 + 1) (bElem F n 1) = bElem F n (i.1 + 1) :=
      ln_bElem_one (by omega) (by omega)
    rw [← hln_i]
    exact ln_mem_cyclicSubalgebra (bElem F n 1) (i.1 + 1)
  · rw [cyclicSubalgebra_le_iff]
    change (bElem F n 1).scal = 0
    rw [bElem_of_mem le_rfl hn]; rfl

theorem isCyclicSubalgebra_kIdeal (hn : 1 ≤ n) :
    IsCyclicSubalgebra F (KIdeal F n).toLeftLeibnizSubalgebra :=
  ⟨bElem F n 1, kIdeal_eq_cyclicSubalgebra hn⟩

theorem isNilpotent_kIdeal (hn : 1 ≤ n) :
    IsNilpotent F ↥(KIdeal F n) := by
  let b₁K : ↥(KIdeal F n) :=
    ⟨bElem F n 1, by change (bElem F n 1).scal = 0; rw [bElem_of_mem le_rfl hn]; rfl⟩
  have hcyc : cyclicSubalgebra F b₁K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : NonNilpotentModel F n) ∈
        Submodule.span F {y : NonNilpotentModel F n | ∃ k ≥ 1, ln k (bElem F n 1) = y} := by
      rw [← prop1_iii (bElem F n 1), ← kIdeal_eq_cyclicSubalgebra hn]
      exact x.2
    have hle : Submodule.span F {y : NonNilpotentModel F n | ∃ k ≥ 1, ln k (bElem F n 1) = y} ≤
        (cyclicSubalgebra F b₁K).toSubmodule.map
          (KIdeal F n).toLeftLeibnizSubalgebra.incl.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨k, _, rfl⟩
      exact ⟨ln k b₁K, ln_mem_cyclicSubalgebra b₁K k,
        coe_ln_subalgebra (KIdeal F n).toLeftLeibnizSubalgebra b₁K k⟩
    obtain ⟨y, hy, hyx⟩ := hle hx
    exact Subtype.ext hyx ▸ hy
  have hln_zero : ln (n + 1) b₁K = 0 := by
    apply Subtype.ext
    refine (coe_ln_subalgebra (KIdeal F n).toLeftLeibnizSubalgebra b₁K (n + 1)).trans ?_
    change ln (n + 1) (bElem F n 1) = 0
    rw [ln_bElem_one (by omega) le_rfl, bElem_of_notMem (by omega)]
  exact isNilpotent_of_cyclicSubalgebra_eq_top_of_ln_eq_zero hcyc hln_zero

/-- Linear equivalence `(Fin n → F) ≃ₗ[F] ↥(KIdeal F n)`. -/
def kIdealLinearEquiv : (Fin n → F) ≃ₗ[F] ↥(KIdeal F n) where
  toFun u := ⟨mk u 0, rfl⟩
  map_add' _ _ := Subtype.ext (ext rfl (add_zero 0).symm)
  map_smul' r _ := Subtype.ext (ext rfl (mul_zero r).symm)
  invFun x := x.1.vec
  left_inv _ := rfl
  right_inv x := Subtype.ext (ext rfl x.2.symm)

theorem finrank_kIdeal : Module.finrank F ↥(KIdeal F n) = n := by
  rw [← (kIdealLinearEquiv (F := F) (n := n)).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem finrank_quotient_kIdeal :
    Module.finrank F (NonNilpotentModel F n ⧸ KIdeal F n) = 1 := by
  have hq : Module.finrank F (NonNilpotentModel F n ⧸ KIdeal F n) +
      Module.finrank F ↥(KIdeal F n) = Module.finrank F (NonNilpotentModel F n) :=
    Submodule.finrank_quotient_add_finrank (KIdeal F n).toSubmodule
  rw [finrank_kIdeal, finrank_nonNilpotentModel] at hq
  omega

/-- Joint non-vacuity of the hypotheses of Theorem B and Theorem C for every `n ≥ 2`. -/
theorem joint_nonvacuity_theoremB_theoremC (hn : 2 ≤ n) :
    Module.finrank F (NonNilpotentModel F n) = n + 1 ∧
    ¬ IsNilpotent F (NonNilpotentModel F n) ∧
    Module.finrank F (NonNilpotentModel F n ⧸ KIdeal F n) = 1 ∧
    IsCyclicSubalgebra F (KIdeal F n).toLeftLeibnizSubalgebra ∧
    IsNilpotent F ↥(KIdeal F n) :=
  ⟨finrank_nonNilpotentModel, not_isNilpotent (by omega), finrank_quotient_kIdeal,
   isCyclicSubalgebra_kIdeal (by omega), isNilpotent_kIdeal (by omega)⟩

end NonNilpotentModel

end NonNilpotentModel

end Papers.arxiv_2104_03371
