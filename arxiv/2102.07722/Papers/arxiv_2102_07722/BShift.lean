module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.Admissible
public import PaperLib.Dynamics.SymbolicDynamics.Sofic

/-!
# The `β`-Shift, Closure `S_β`, Subshift Structure, and `X_{β,ℓ}` Decomposition

The closure `S_β` of `D_β`, Parry's closure characterization (`prop:ParryDS`), order and continuity
of `val_β` on `S_β`, the union `Δ_β` and `β`-shift `Σ_β`, subshift invariance (`prop:subshift`),
canonical `Subshift` and `SubshiftEquiv` embeddings onto `β.Alphabet`, factor and prefix language
equalities (`prop:Fac` via `InfiniteWord.oneSidedWordFactors` and
`SymbolicDynamics.FullShift.prefixLanguage`), and the `X_{β,ℓ}` word decomposition (`prop:DX` and
`cor:DX`), following Section 6 of Émilie Charlier and Célia Cisternino,
*Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.greedyClosure`: the closure `S_β = closure D_β`.
* `CantorRealBase.mem_greedyClosure_iff`: Proposition `prop:ParryDS`.
* `CantorRealBase.exists_isRep_le_one_of_mem_greedyClosure`,
  `CantorRealBase.continuousOn_val_greedyClosure`,
  `CantorRealBase.val_le_of_mem_greedyClosure_of_toLex_lt`,
  `CantorRealBase.toLex_lt_of_mem_greedyClosure_of_val_lt`: Proposition (L741–747).
* `CantorRealBase.unionShiftGreedy`, `CantorRealBase.betaShiftSet`,
  `CantorRealBase.mapsTo_shift_unionShiftGreedy`, `CantorRealBase.mapsTo_shift_betaShiftSet`,
  `CantorRealBase.betaShiftNat`, `CantorRealBase.betaSubshift`,
  `CantorRealBase.subshiftEquivBetaSubshift`: `Δ_β`, `Σ_β`, Proposition `prop:subshift`, and
  canonical subshift representations.
* `CantorRealBase.factors_greedyExpansions_eq_unionShiftGreedy`,
  `CantorRealBase.factors_unionShiftGreedy_eq_betaShiftSet`,
  `CantorRealBase.factors_betaShiftSet_eq_prefixLanguage_unionShiftGreedy`: Proposition `prop:Fac`.
* `CantorRealBase.XWords`, `CantorRealBase.concatWords`,
  `CantorRealBase.mem_greedyExpansions_iff_XWords_decomp`,
  `CantorRealBase.mem_greedyExpansions_iff_XWords_cons`,
  `CantorRealBase.infSlice_quasiGreedyOne_mem_prefixLanguage_greedyExpansions`: Proposition
  `prop:DX`, Corollary (L815–817), and Corollary `cor:DX`.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`),
Section ``:
* Proposition ``: `mem_greedyClosure_iff`.
* Proposition (L741–747): `val_le_of_mem_greedyClosure_of_toLex_lt`,
  `toLex_lt_of_mem_greedyClosure_of_val_lt` (and `continuousOn_val_greedyClosure`).
* Proposition ``: `mapsTo_shift_unionShiftGreedy`,
  `mapsTo_shift_betaShiftSet`, `betaShiftNat`, `betaSubshift`, `subshiftEquivBetaSubshift`.
* Proposition ``: `factors_greedyExpansions_eq_unionShiftGreedy`,
  `factors_unionShiftGreedy_eq_betaShiftSet`,
  `factors_betaShiftSet_eq_prefixLanguage_unionShiftGreedy`.
* Proposition ``: `mem_greedyExpansions_iff_XWords_decomp`.
* Corollary (L815–817): `mem_greedyExpansions_iff_XWords_cons`.
* Corollary ``: `infSlice_quasiGreedyOne_mem_prefixLanguage_greedyExpansions`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### Closure `S_β` and Proposition `prop:ParryDS` -/

/-- The closure `S_β = closure D_β` of all greedy `β`-expansions of numbers in `[0, 1)`. -/
def greedyClosure (β : CantorRealBase) : Set (ℕ → ℕ) :=
  closure β.greedyExpansions

/-- Definitional expansion of `greedyClosure`. -/
theorem greedyClosure_def (β : CantorRealBase) :
    β.greedyClosure = closure β.greedyExpansions := by rfl

/-- `D_β ⊆ S_β`. -/
theorem greedyExpansions_subset_greedyClosure (β : CantorRealBase) :
    β.greedyExpansions ⊆ β.greedyClosure :=
  subset_closure

/-- `S_β` is closed in the product topology on `ℕ → ℕ`. -/
theorem isClosed_greedyClosure (β : CantorRealBase) : IsClosed β.greedyClosure :=
  isClosed_closure

private lemma padZero_infSlice_zero_le (a : ℕ → ℕ) (k : ℕ) :
    toLex (padZero (InfiniteWord.infSlice a 0 k)) ≤ toLex a := by
  rcases eq_or_ne (padZero (InfiniteWord.infSlice a 0 k)) a with heq | hne
  · exact le_of_eq (toLex_inj.2 heq)
  · classical
    have hex : ∃ i, padZero (InfiniteWord.infSlice a 0 k) i ≠ a i := Function.ne_iff.1 hne
    let i := Nat.find hex
    have hi_ne : padZero (InfiniteWord.infSlice a 0 k) i ≠ a i := Nat.find_spec hex
    have hpre : ∀ j < i, padZero (InfiniteWord.infSlice a 0 k) j = a j := fun j hj ↦
      not_not.1 (Nat.find_min hex hj)
    have hki : k ≤ i := by
      by_contra hlt
      have hik : i < k := Nat.lt_of_not_ge hlt
      apply hi_ne
      rw [padZero_apply_of_lt (by simp [hik]), InfiniteWord.getElem_infSlice]
      simp
    have hp0 : padZero (InfiniteWord.infSlice a 0 k) i = 0 := padZero_apply_of_le (by simp [hki])
    have hai : 0 < a i := by omega
    exact le_of_lt (toLex_lt_iff.2 ⟨i, hpre, hp0.symm ▸ hai⟩)

private lemma shift_padZero_infSlice_zero (a : ℕ → ℕ) (k n : ℕ) :
    SymbolicDynamics.FullShift.shift n (padZero (InfiniteWord.infSlice a 0 k)) =
      padZero (InfiniteWord.infSlice (SymbolicDynamics.FullShift.shift n a) 0 (k - n)) := by
  ext m
  rw [SymbolicDynamics.FullShift.shift_apply]
  rcases lt_or_ge (n + m) k with hnm | hnm
  · have hm : m < k - n := by omega
    rw [padZero_apply_of_lt (by simp [hnm]), padZero_apply_of_lt (by simp [hm]),
      InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice,
      SymbolicDynamics.FullShift.shift_apply, Nat.zero_add, Nat.zero_add]
  · have hm : k - n ≤ m := by omega
    rw [padZero_apply_of_le (by simp [hnm]), padZero_apply_of_le (by simp [hm])]

/-- Proposition `prop:ParryDS`: `a ∈ S_β` iff `σ^n(a) ≤_{lex} d_{β^(n)}^*(1)` for all `n : ℕ`. -/
theorem mem_greedyClosure_iff (β : CantorRealBase) {a : ℕ → ℕ} :
    a ∈ β.greedyClosure ↔
      ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) ≤
        toLex ((β.shift n).quasiGreedyOne) := by
  constructor
  · intro ha n
    rw [greedyClosure_def] at ha
    let _ : (𝓝 a ⊓ 𝓟 β.greedyExpansions).NeBot := (mem_closure_iff_clusterPt.1 ha).neBot
    have ht : Tendsto (SymbolicDynamics.FullShift.shift n) (𝓝 a ⊓ 𝓟 β.greedyExpansions)
        (𝓝 (SymbolicDynamics.FullShift.shift n a)) :=
      (SymbolicDynamics.FullShift.continuous_shift n).continuousAt.tendsto.comp
        (tendsto_inf_left tendsto_id)
    have hle : ∀ᶠ b in 𝓝 a ⊓ 𝓟 β.greedyExpansions,
        toLex (SymbolicDynamics.FullShift.shift n b) ≤ toLex ((β.shift n).quasiGreedyOne) :=
      Filter.mem_inf_of_right <| Filter.mem_principal.2 fun b hb ↦
        ((β.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.1 hb) n).le
    exact toLex_le_of_tendsto ht hle
  · intro h
    let f : ℕ → ℕ → ℕ := fun k ↦ padZero (InfiniteWord.infSlice a 0 k)
    have ht : Tendsto f atTop (𝓝 a) := by
      simpa only [f, InfiniteWord.infSlice_def, Nat.zero_add] using tendsto_truncate_zero a
    have hmem : ∀ k : ℕ, f k ∈ β.greedyExpansions := by
      intro k
      refine β.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.2 fun n ↦ ?_
      have hsh : SymbolicDynamics.FullShift.shift n (f k) =
          padZero (InfiniteWord.infSlice (SymbolicDynamics.FullShift.shift n a) 0 (k - n)) :=
        shift_padZero_infSlice_zero a k n
      have hle1 : toLex (SymbolicDynamics.FullShift.shift n (f k)) ≤
          toLex (SymbolicDynamics.FullShift.shift n a) := by
        rw [hsh]
        exact padZero_infSlice_zero_le _ (k - n)
      have hle2 : toLex (SymbolicDynamics.FullShift.shift n (f k)) ≤
          toLex ((β.shift n).quasiGreedyOne) :=
        hle1.trans (h n)
      have hne : SymbolicDynamics.FullShift.shift n (f k) ≠ (β.shift n).quasiGreedyOne := by
        intro heq
        have hfin : IsFiniteWord (SymbolicDynamics.FullShift.shift n (f k)) := by
          rw [hsh]
          exact isFiniteWord_padZero _
        rw [heq] at hfin
        exact isInfiniteWord_iff.1 (β.shift n).isInfiniteWord_quasiGreedyOne hfin
      exact lt_of_le_of_ne hle2 (fun heq ↦ hne (toLex_inj.1 heq))
    rw [greedyClosure_def]
    exact mem_closure_of_tendsto ht (Eventually.of_forall hmem)

/-- Shifting `d_β^*(1)` by `m` steps is always lexicographically `≤ d_{β^(m)}^*(1)`. -/
theorem shift_quasiGreedyOne_le (β : CantorRealBase) (m : ℕ) :
    toLex (SymbolicDynamics.FullShift.shift m β.quasiGreedyOne) ≤
      toLex ((β.shift m).quasiGreedyOne) := by
  induction m using Nat.strong_induction_on generalizing β with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      let m := m' + 1
      by_cases hfin : IsFiniteWord (β.greedy 1)
      · let ℓ := finiteLen (β.greedy 1)
        have hℓ : 0 < ℓ := finiteLen_greedy_one_pos β hfin
        rcases lt_trichotomy m ℓ with hm | hm | hm
        · have hpre : ∀ j < ℓ - 1 - m,
              SymbolicDynamics.FullShift.shift m β.quasiGreedyOne j =
                SymbolicDynamics.FullShift.shift m (β.greedy 1) j := fun j hj ↦ by
            simp only [SymbolicDynamics.FullShift.shift_apply]
            exact quasiGreedyOne_apply_lt_sub_one hfin (by omega)
          have hlt_g : toLex (SymbolicDynamics.FullShift.shift m β.quasiGreedyOne) <
              toLex (SymbolicDynamics.FullShift.shift m (β.greedy 1)) := by
            refine toLex_lt_iff.2 ⟨ℓ - 1 - m, hpre, ?_⟩
            have hidx : m + (ℓ - 1 - m) = ℓ - 1 := by omega
            simp only [SymbolicDynamics.FullShift.shift_apply, hidx]
            rw [quasiGreedyOne_apply_sub_one hfin]
            have hpos := greedy_one_finiteLen_sub_one_pos β hfin
            dsimp only [ℓ]
            omega
          have hlt_q : toLex (SymbolicDynamics.FullShift.shift m (β.greedy 1)) <
              toLex ((β.shift m).quasiGreedyOne) :=
            ((β.greedy_eq_iff_forall_shift_lt_quasiGreedyOne ⟨zero_le_one, le_rfl⟩
              (β.isRep_greedy zero_le_one)).1 rfl) m (Nat.succ_pos m')
          exact (hlt_g.trans hlt_q).le
        · have hm' : m' + 1 = ℓ := hm
          rw [hm', shift_finiteLen_quasiGreedyOne hfin]
        · have hsh : SymbolicDynamics.FullShift.shift m β.quasiGreedyOne =
              SymbolicDynamics.FullShift.shift (m - ℓ) ((β.shift ℓ).quasiGreedyOne) := by
            rw [← shift_finiteLen_quasiGreedyOne hfin,
              ← SymbolicDynamics.FullShift.shift_add ℓ (m - ℓ),
              show ℓ + (m - ℓ) = m by omega]
          have hsh_b : β.shift m = (β.shift ℓ).shift (m - ℓ) := by
            rw [shift_shift, show ℓ + (m - ℓ) = m by omega]
          rw [hsh, hsh_b]
          exact ih (m - ℓ) (by omega) (β.shift ℓ)
      · rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord β (isInfiniteWord_iff.2 hfin)]
        exact (((β.greedy_eq_iff_forall_shift_lt_quasiGreedyOne ⟨zero_le_one, le_rfl⟩
          (β.isRep_greedy zero_le_one)).1 rfl) m (Nat.succ_pos m')).le

/-- Every quasi-greedy expansion `d_β^*(1)` belongs to `S_β`. -/
theorem quasiGreedyOne_mem_greedyClosure (β : CantorRealBase) :
    β.quasiGreedyOne ∈ β.greedyClosure :=
  β.mem_greedyClosure_iff.2 β.shift_quasiGreedyOne_le

/-- If `a ∈ S_β`, then `σ^k(a) ∈ S_{β^(k)}` for all `k : ℕ`. -/
theorem shift_mem_greedyClosure_of_mem {β : CantorRealBase} {a : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) (k : ℕ) :
    SymbolicDynamics.FullShift.shift k a ∈ (β.shift k).greedyClosure := by
  rw [mem_greedyClosure_iff] at ha ⊢
  intro m
  rw [shift_shift, ← SymbolicDynamics.FullShift.shift_add k m a]
  exact ha (k + m)

/-- Every digit of `a ∈ S_β` belongs to the greedy alphabet `β.alphabet`. -/
theorem mem_alphabet_of_mem_greedyClosure {β : CantorRealBase} {a : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) (n : ℕ) : a n ∈ β.alphabet := by
  have hle : toLex (SymbolicDynamics.FullShift.shift n a) ≤
      toLex ((β.shift n).quasiGreedyOne) :=
    (β.mem_greedyClosure_iff.1 ha) n
  have hd : a n ≤ (β.shift n).quasiGreedyOne 0 := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨i, hpre, hlti⟩ := toLex_lt_iff.1 hlt
      cases i with
      | zero => simpa [SymbolicDynamics.FullShift.shift_apply] using hlti.le
      | succ _ =>
        simpa [SymbolicDynamics.FullShift.shift_apply] using (hpre 0 (Nat.zero_lt_succ _)).le
    · have := congrFun (toLex_inj.1 heq) 0
      simpa [SymbolicDynamics.FullShift.shift_apply] using this.le
  have hfl : (β.shift n).quasiGreedyOne 0 ≤ Nat.floor (β n) := by
    simpa [shift_apply] using (β.shift n).quasiGreedyOne_le_floor 0
  exact β.le_floor_mem_alphabet n (hd.trans hfl)

/-! ### Representation, continuity, and order monotonicity on `S_β` (Proposition L741–747) -/

private lemma toLex_lt_of_le_of_ne {a b : ℕ → ℕ} (hle : toLex a ≤ toLex b) (hne : a ≠ b) :
    toLex a < toLex b := by
  classical
  have hex : ∃ i, a i ≠ b i := Function.ne_iff.1 hne
  let i := Nat.find hex
  have hpre : ∀ j < i, a j = b j := fun j hj ↦ not_not.1 (Nat.find_min hex hj)
  have hine : a i ≠ b i := Nat.find_spec hex
  rcases lt_or_gt_of_ne hine with hlt | hgt
  · exact toLex_lt_iff.2 ⟨i, hpre, hlt⟩
  · exfalso
    exact (toLex_lt_iff.2 ⟨i, fun j hj ↦ (hpre j hj).symm, hgt⟩).not_ge hle

/-- Every `a ∈ S_β` is a `β`-representation of a real number `x ≤ 1`. -/
theorem exists_isRep_le_one_of_mem_greedyClosure {β : CantorRealBase} {a : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) : ∃ x ≤ 1, β.IsRep a x := by
  have hle : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) ≤
      toLex ((β.shift n).quasiGreedyOne) :=
    β.mem_greedyClosure_iff.1 ha
  by_cases heq : a = β.quasiGreedyOne
  · rw [heq]
    exact ⟨1, le_rfl, β.isRep_quasiGreedyOne⟩
  · have hlt : toLex (SymbolicDynamics.FullShift.shift 0 a) <
        toLex (SymbolicDynamics.FullShift.shift 0 (β.shift 0).quasiGreedyOne) := by
      simpa [SymbolicDynamics.FullShift.shift_zero] using
        toLex_lt_of_le_of_ne (by simpa [SymbolicDynamics.FullShift.shift_zero] using hle 0) heq
    have hb : ∀ n : ℕ, (β.shift n).IsRep ((β.shift n).quasiGreedyOne) 1 := fun n ↦
      (β.shift n).isRep_quasiGreedyOne
    have hrep0 : (β.shift 0).IsRep (SymbolicDynamics.FullShift.shift 0 (β.shift 0).quasiGreedyOne)
        1 := by
      simpa [SymbolicDynamics.FullShift.shift_zero] using hb 0
    obtain ⟨x, hx1, hxrep⟩ := val_shift_le_of_toLex_lt hb hle hrep0 hlt
    refine ⟨x, hx1, ?_⟩
    simpa [SymbolicDynamics.FullShift.shift_zero] using hxrep

/-- Every `a ∈ S_β` is a `β`-representation of `β.val a`, and `β.val a ≤ 1`. -/
theorem isRep_val_le_one_of_mem_greedyClosure {β : CantorRealBase} {a : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) : β.IsRep a (β.val a) ∧ β.val a ≤ 1 := by
  obtain ⟨x, hx1, hxrep⟩ := exists_isRep_le_one_of_mem_greedyClosure ha
  rw [← hxrep.val_eq] at hx1 hxrep
  exact ⟨hxrep, hx1⟩

/-- Uniform tail bound for `val_β` on `S_β`: if `a, b ∈ S_β` agree on `Finset.range N`, then
`|β.val a - β.val b| ≤ (β.partialProd N)⁻¹`. -/
theorem abs_val_sub_le_inv_partialProd {β : CantorRealBase} {a b : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) (hb : b ∈ β.greedyClosure) (N : ℕ)
    (hpre : ∀ j < N, a j = b j) :
    |β.val a - β.val b| ≤ (β.partialProd N)⁻¹ := by
  have ha_rep := (isRep_val_le_one_of_mem_greedyClosure ha).1
  have hb_rep := (isRep_val_le_one_of_mem_greedyClosure hb).1
  have ha_sh := isRep_val_le_one_of_mem_greedyClosure (shift_mem_greedyClosure_of_mem ha N)
  have hb_sh := isRep_val_le_one_of_mem_greedyClosure (shift_mem_greedyClosure_of_mem hb N)
  have hsplit_a := β.val_eq_fin_add_shift ha_rep.summable N
  have hsplit_b := β.val_eq_fin_add_shift hb_rep.summable N
  have hfin_eq : β.finVal (List.ofFn fun i : Fin N ↦ a i) =
      β.finVal (List.ofFn fun i : Fin N ↦ b i) := by
    congr 1
    exact List.ext_getElem (by simp) fun i hi _ ↦ by
      have hi' : i < N := by simpa using hi
      simp [hpre i hi']
  have hdiff : β.val a - β.val b =
      ((β.shift N).val (SymbolicDynamics.FullShift.shift N a) -
        (β.shift N).val (SymbolicDynamics.FullShift.shift N b)) / β.partialProd N := by
    rw [hsplit_a, hsplit_b, hfin_eq]
    ring
  have h_a_nn : 0 ≤ (β.shift N).val (SymbolicDynamics.FullShift.shift N a) := ha_sh.1.nonneg
  have h_b_nn : 0 ≤ (β.shift N).val (SymbolicDynamics.FullShift.shift N b) := hb_sh.1.nonneg
  have h_a_le : (β.shift N).val (SymbolicDynamics.FullShift.shift N a) ≤ 1 := ha_sh.2
  have h_b_le : (β.shift N).val (SymbolicDynamics.FullShift.shift N b) ≤ 1 := hb_sh.2
  have habs : |(β.shift N).val (SymbolicDynamics.FullShift.shift N a) -
      (β.shift N).val (SymbolicDynamics.FullShift.shift N b)| ≤ 1 :=
    abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  rw [hdiff, abs_div, abs_of_pos (β.partialProd_pos N), inv_eq_one_div]
  exact div_le_div_of_nonneg_right habs (β.partialProd_pos N).le

/-- The value map `β.val` is continuous on `S_β = β.greedyClosure`. -/
theorem continuousOn_val_greedyClosure (β : CantorRealBase) :
    ContinuousOn β.val β.greedyClosure := by
  intro a ha
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (tendsto_inv_partialProd_zero β).eventually (gt_mem_nhds hε) |>.exists
  let U : Set (ℕ → ℕ) := {b : ℕ → ℕ | ∀ j ∈ Finset.range N, b j = a j}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ j ∈ Finset.range N, (fun b : ℕ → ℕ ↦ b j) ⁻¹' {a j} := by
      ext b; simp [U]
    rw [heq]
    exact isOpen_biInter_finset fun j _ ↦ (isOpen_discrete {a j}).preimage (continuous_apply j)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU_open.mem_nhds (fun _ _ ↦ rfl)] with b hbU hbS
  have hpre : ∀ j < N, b j = a j := fun j hj ↦ hbU j (Finset.mem_range.2 hj)
  rw [Real.dist_eq]
  exact (abs_val_sub_le_inv_partialProd hbS ha N hpre).trans_lt hN

/-- Proposition (L741–747, item 1): if `a, b ∈ S_β` satisfy `a <_{lex} b`, then
`β.val a ≤ β.val b`. -/
theorem val_le_of_mem_greedyClosure_of_toLex_lt {β : CantorRealBase} {a b : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) (hb : b ∈ β.greedyClosure) (hlt : toLex a < toLex b) :
    β.val a ≤ β.val b := by
  obtain ⟨ℓ, hpre, hltℓ⟩ := toLex_lt_iff.1 hlt
  let Ua : Set (ℕ → ℕ) := {x : ℕ → ℕ | ∀ j ≤ ℓ, x j = a j}
  let Ub : Set (ℕ → ℕ) := {y : ℕ → ℕ | ∀ j ≤ ℓ, y j = b j}
  have hUa_open : IsOpen Ua := by
    have heq : Ua = ⋂ j ∈ Finset.range (ℓ + 1), (fun x : ℕ → ℕ ↦ x j) ⁻¹' {a j} := by
      ext x; simp [Ua]
    rw [heq]
    exact isOpen_biInter_finset fun j _ ↦ (isOpen_discrete {a j}).preimage (continuous_apply j)
  have hUb_open : IsOpen Ub := by
    have heq : Ub = ⋂ j ∈ Finset.range (ℓ + 1), (fun y : ℕ → ℕ ↦ y j) ⁻¹' {b j} := by
      ext y; simp [Ub]
    rw [heq]
    exact isOpen_biInter_finset fun j _ ↦ (isOpen_discrete {b j}).preimage (continuous_apply j)
  let fa : Filter (ℕ → ℕ) := 𝓝 a ⊓ 𝓟 β.greedyExpansions
  let fb : Filter (ℕ → ℕ) := 𝓝 b ⊓ 𝓟 β.greedyExpansions
  have hfa : fa.NeBot := (mem_closure_iff_clusterPt.1 ha).neBot
  have hfb : fb.NeBot := (mem_closure_iff_clusterPt.1 hb).neBot
  let _ : (fa ×ˢ fb).NeBot := Filter.prod_neBot.2 ⟨hfa, hfb⟩
  have hta : Tendsto β.val fa (𝓝 (β.val a)) :=
    (β.continuousOn_val_greedyClosure a ha).tendsto.mono_left
      (inf_le_inf_left _ (Filter.principal_mono.2 β.greedyExpansions_subset_greedyClosure))
  have htb : Tendsto β.val fb (𝓝 (β.val b)) :=
    (β.continuousOn_val_greedyClosure b hb).tendsto.mono_left
      (inf_le_inf_left _ (Filter.principal_mono.2 β.greedyExpansions_subset_greedyClosure))
  have hUa_ev : ∀ᶠ x in fa, x ∈ Ua ∩ β.greedyExpansions :=
    Filter.inter_mem (Filter.mem_inf_of_left (hUa_open.mem_nhds fun _ _ ↦ rfl))
      (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have hUb_ev : ∀ᶠ y in fb, y ∈ Ub ∩ β.greedyExpansions :=
    Filter.inter_mem (Filter.mem_inf_of_left (hUb_open.mem_nhds fun _ _ ↦ rfl))
      (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have hprod_le : ∀ᶠ p : (ℕ → ℕ) × (ℕ → ℕ) in fa ×ˢ fb, β.val p.1 ≤ β.val p.2 := by
    refine (hUa_ev.prod_mk hUb_ev).mono ?_
    rintro ⟨x, y⟩ ⟨⟨hxa, hxD⟩, ⟨hyb, hyD⟩⟩
    obtain ⟨u, hu, hxu⟩ := mem_greedyExpansions_iff_exists.1 hxD
    obtain ⟨v, hv, hyv⟩ := mem_greedyExpansions_iff_exists.1 hyD
    dsimp only at hxa hyb hxu hyv
    rw [← hxu] at hxa
    rw [← hyv] at hyb
    have hlex : toLex (β.greedy u) < toLex (β.greedy v) := by
      refine toLex_lt_iff.2 ⟨ℓ, fun j hj ↦ ?_, ?_⟩
      · rw [hxa j hj.le, hyb j hj.le, hpre j hj]
      · rw [hxa ℓ le_rfl, hyb ℓ le_rfl]
        exact hltℓ
    have huv := (β.lt_iff_toLex_greedy_lt ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩).2 hlex
    rw [← hxu, ← hyv, β.val_greedy hu.1, β.val_greedy hv.1]
    exact huv.le
  exact le_of_tendsto_of_tendsto (hta.comp tendsto_fst) (htb.comp tendsto_snd) hprod_le

/-- Proposition (L741–747, item 2): if `a, b ∈ S_β` satisfy `β.val a < β.val b`, then
`a <_{lex} b`. -/
theorem toLex_lt_of_mem_greedyClosure_of_val_lt {β : CantorRealBase} {a b : ℕ → ℕ}
    (ha : a ∈ β.greedyClosure) (hb : b ∈ β.greedyClosure) (hlt : β.val a < β.val b) :
    toLex a < toLex b := by
  classical
  by_contra hnot
  rcases eq_or_ne b a with rfl | hne
  · exact lt_irrefl _ hlt
  · have hex : ∃ i, b i ≠ a i := Function.ne_iff.1 hne
    let i := Nat.find hex
    have hpre : ∀ j < i, b j = a j := fun j hj ↦ not_not.1 (Nat.find_min hex hj)
    have hine : b i ≠ a i := Nat.find_spec hex
    rcases lt_or_gt_of_ne hine with hba | hab
    · have hlt_ba : toLex b < toLex a := toLex_lt_iff.2 ⟨i, hpre, hba⟩
      have hv := val_le_of_mem_greedyClosure_of_toLex_lt hb ha hlt_ba
      linarith
    · exact hnot (toLex_lt_iff.2 ⟨i, fun j hj ↦ (hpre j hj).symm, hab⟩)

/-! ### `Δ_β`, `Σ_β`, Proposition `prop:subshift`, and canonical subshift types -/

/-- The union `Δ_β = ⋃ n, D_{β^(n)}` of greedy expansion sets over all shifts of `β`. -/
def unionShiftGreedy (β : CantorRealBase) : Set (ℕ → ℕ) :=
  ⋃ n : ℕ, (β.shift n).greedyExpansions

/-- Definitional expansion of `unionShiftGreedy`. -/
theorem unionShiftGreedy_def (β : CantorRealBase) :
    β.unionShiftGreedy = ⋃ n : ℕ, (β.shift n).greedyExpansions := by rfl

@[simp, grind =]
theorem mem_unionShiftGreedy_iff {β : CantorRealBase} {a : ℕ → ℕ} :
    a ∈ β.unionShiftGreedy ↔ ∃ n : ℕ, a ∈ (β.shift n).greedyExpansions :=
  Set.mem_iUnion

/-- The `β`-shift `Σ_β = closure Δ_β`. -/
def betaShiftSet (β : CantorRealBase) : Set (ℕ → ℕ) :=
  closure β.unionShiftGreedy

/-- Definitional expansion of `betaShiftSet`. -/
theorem betaShiftSet_def (β : CantorRealBase) :
    β.betaShiftSet = closure β.unionShiftGreedy := by rfl

theorem isClosed_betaShiftSet (β : CantorRealBase) : IsClosed β.betaShiftSet :=
  isClosed_closure

theorem unionShiftGreedy_subset_betaShiftSet (β : CantorRealBase) :
    β.unionShiftGreedy ⊆ β.betaShiftSet :=
  subset_closure

theorem greedyExpansions_subset_unionShiftGreedy (β : CantorRealBase) :
    β.greedyExpansions ⊆ β.unionShiftGreedy := fun _ ha ↦
  mem_unionShiftGreedy_iff.2 ⟨0, by simpa using ha⟩

theorem greedyClosure_subset_betaShiftSet (β : CantorRealBase) :
    β.greedyClosure ⊆ β.betaShiftSet :=
  closure_mono β.greedyExpansions_subset_unionShiftGreedy

/-- Proposition `prop:subshift` (part 1): `Δ_β` is invariant under every shift `σ^k`. -/
theorem mapsTo_shift_unionShiftGreedy (β : CantorRealBase) (k : ℕ) :
    Set.MapsTo (SymbolicDynamics.FullShift.shift k) β.unionShiftGreedy β.unionShiftGreedy := by
  intro a ha
  obtain ⟨n, hn⟩ := mem_unionShiftGreedy_iff.1 ha
  refine mem_unionShiftGreedy_iff.2 ⟨n + k, ?_⟩
  rw [← shift_shift]
  exact shift_mem_greedyExpansions_of_mem hn k

/-- Proposition `prop:subshift` (part 2): `Σ_β` is invariant under every shift `σ^k`. -/
theorem mapsTo_shift_betaShiftSet (β : CantorRealBase) (k : ℕ) :
    Set.MapsTo (SymbolicDynamics.FullShift.shift k) β.betaShiftSet β.betaShiftSet :=
  SymbolicDynamics.FullShift.mapsTo_shift_closure (β.mapsTo_shift_unionShiftGreedy k)

/-- The `β`-shift as a `SymbolicDynamics.FullShift.Subshift ℕ ℕ`. -/
def betaShiftNat (β : CantorRealBase) : SymbolicDynamics.FullShift.Subshift ℕ ℕ :=
  SymbolicDynamics.FullShift.Subshift.ofInvariantClosure β.unionShiftGreedy
    β.mapsTo_shift_unionShiftGreedy

@[simp, grind =]
theorem mem_betaShiftNat_iff {β : CantorRealBase} {a : ℕ → ℕ} :
    a ∈ β.betaShiftNat ↔ a ∈ β.betaShiftSet := Iff.rfl

theorem coe_betaShiftNat (β : CantorRealBase) :
    (β.betaShiftNat : Set (ℕ → ℕ)) = β.betaShiftSet :=
  SymbolicDynamics.FullShift.Subshift.coe_ofInvariantClosure _ _

/-- Every coordinate of every sequence in `Σ_β` belongs to the greedy alphabet `β.alphabet`. -/
theorem mem_alphabet_of_mem_betaShiftSet {β : CantorRealBase} {a : ℕ → ℕ}
    (ha : a ∈ β.betaShiftSet) (m : ℕ) : a m ∈ β.alphabet := by
  let S : Set (ℕ → ℕ) := ⋂ k : ℕ, (fun b : ℕ → ℕ ↦ b k) ⁻¹' β.alphabet
  have hS_closed : IsClosed S := isClosed_iInter fun k ↦
    (isClosed_discrete β.alphabet).preimage (continuous_apply k)
  have hsub : β.unionShiftGreedy ⊆ S := by
    intro b hb
    obtain ⟨n, hn⟩ := mem_unionShiftGreedy_iff.1 hb
    obtain ⟨x, hx, rfl⟩ := mem_greedyExpansions_iff_exists.1 hn
    refine Set.mem_iInter.2 fun k ↦ ?_
    exact β.shift_alphabet_subset n ((β.shift n).greedy_mem_alphabet ⟨hx.1, hx.2.le⟩ k)
  have hcl : β.betaShiftSet ⊆ S := closure_minimal hsub hS_closed
  exact Set.mem_iInter.1 (hcl ha) m

/-- The `β`-shift as a `SymbolicDynamics.FullShift.Subshift β.Alphabet ℕ` over the greedy
alphabet `β.Alphabet`. -/
def betaSubshift (β : CantorRealBase) : SymbolicDynamics.FullShift.Subshift β.Alphabet ℕ where
  carrier := (fun x : ℕ → β.Alphabet ↦ fun n ↦ (x n).1) ⁻¹' β.betaShiftSet
  isClosed := β.isClosed_betaShiftSet.preimage
    (continuous_pi fun n ↦ continuous_subtype_val.comp (continuous_apply n))
  mapsTo k _ hx := β.mapsTo_shift_betaShiftSet k hx

@[simp, grind =]
theorem mem_betaSubshift_iff {β : CantorRealBase} {x : ℕ → β.Alphabet} :
    x ∈ β.betaSubshift ↔ (fun n ↦ (x n).1) ∈ β.betaShiftSet := Iff.rfl

/-- Canonical topological conjugacy `β.betaSubshift ≃ β.betaShiftNat`. -/
def subshiftEquivBetaSubshift (β : CantorRealBase) :
    SymbolicDynamics.FullShift.SubshiftEquiv β.betaSubshift β.betaShiftNat :=
  SymbolicDynamics.FullShift.SubshiftEquiv.ofEquiv
    { toFun := fun x ↦ ⟨fun n ↦ (x.1 n).1, x.2⟩
      invFun := fun y ↦ ⟨fun n ↦ ⟨y.1 n, β.mem_alphabet_of_mem_betaShiftSet y.2 n⟩, y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
    ((continuous_pi fun n ↦ continuous_subtype_val.comp
      ((continuous_apply n).comp continuous_subtype_val)).subtype_mk _)
    ((continuous_pi fun n ↦ ((continuous_apply n).comp continuous_subtype_val).subtype_mk
      _).subtype_mk _)
    (fun _ _ ↦ Subtype.ext rfl)

/-! ### Factors, prefixes, and Proposition `prop:Fac` -/

private lemma prefixWord_shift_eq_infSlice (a : ℕ → ℕ) (k m : ℕ) :
    SymbolicDynamics.FullShift.prefixWord (SymbolicDynamics.FullShift.shift k a) m =
      InfiniteWord.infSlice a k m := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi' : i < m := by simpa using hi
  rw [SymbolicDynamics.FullShift.getElem_prefixWord _ _ _ (by simp [hi']),
    SymbolicDynamics.FullShift.shift_apply, InfiniteWord.getElem_infSlice _ _ _ _ (by simp [hi'])]

private lemma oneSidedWordFactors_iUnion_eq_prefixLanguage {L : Set (ℕ → ℕ)}
    (hinv : Set.MapsTo (SymbolicDynamics.FullShift.shift 1) L L) :
    (⋃ a ∈ L, InfiniteWord.oneSidedWordFactors a) =
      SymbolicDynamics.FullShift.prefixLanguage L := by
  ext w
  simp only [Set.mem_iUnion, InfiniteWord.mem_oneSidedWordFactors_iff, exists_prop]
  rw [SymbolicDynamics.FullShift.mem_prefixLanguage_iff_exists_shift_of_mapsTo hinv]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ exists_congr fun k ↦ ?_
  rw [prefixWord_shift_eq_infSlice]

/-- Proposition `prop:Fac` (part 1): `Fac(D_β) = Fac(Δ_β)`. -/
theorem factors_greedyExpansions_eq_unionShiftGreedy (β : CantorRealBase) :
    (⋃ a ∈ β.greedyExpansions, InfiniteWord.oneSidedWordFactors a) =
      ⋃ a ∈ β.unionShiftGreedy, InfiniteWord.oneSidedWordFactors a := by
  refine subset_antisymm
    (Set.biUnion_subset_biUnion_left β.greedyExpansions_subset_unionShiftGreedy) ?_
  intro w hw
  simp only [Set.mem_iUnion, InfiniteWord.mem_oneSidedWordFactors_iff, exists_prop] at hw ⊢
  obtain ⟨a, ha, k, hw⟩ := hw
  obtain ⟨n, hn⟩ := mem_unionShiftGreedy_iff.1 ha
  refine ⟨PiNat.prependWord (List.replicate n 0) a,
    prepend_zeros_mem_greedyExpansions hn, n + k, ?_⟩
  rw [← hw]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, Nat.add_assoc,
    PiNat.prependWord_apply_of_le (by simp)]
  simp

/-- Proposition `prop:Fac` (part 2): `Fac(Δ_β) = Fac(Σ_β)`. -/
theorem factors_unionShiftGreedy_eq_betaShiftSet (β : CantorRealBase) :
    (⋃ a ∈ β.unionShiftGreedy, InfiniteWord.oneSidedWordFactors a) =
      ⋃ a ∈ β.betaShiftSet, InfiniteWord.oneSidedWordFactors a := by
  refine subset_antisymm
    (Set.biUnion_subset_biUnion_left β.unionShiftGreedy_subset_betaShiftSet) ?_
  intro w hw
  simp only [Set.mem_iUnion, InfiniteWord.mem_oneSidedWordFactors_iff, exists_prop] at hw ⊢
  obtain ⟨a, ha, k, hw⟩ := hw
  let U : Set (ℕ → ℕ) := {b : ℕ → ℕ | ∀ i ∈ Finset.range w.length, b (k + i) = a (k + i)}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i ∈ Finset.range w.length,
        (fun b : ℕ → ℕ ↦ b (k + i)) ⁻¹' {a (k + i)} := by
      ext b; simp [U]
    rw [heq]
    exact isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete {a (k + i)}).preimage (continuous_apply (k + i))
  have haU : a ∈ U := fun _ _ ↦ rfl
  obtain ⟨b, hbU, hbΔ⟩ := mem_closure_iff.1 ha U hU_open haU
  refine ⟨b, hbΔ, k, ?_⟩
  rw [← hw]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi' : i < w.length := by simpa using hi
  rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
  exact hbU i (Finset.mem_range.2 hi')

/-- Proposition `prop:Fac` (summary): `Fac(Σ_β) = Pref(Δ_β)` (and `= Pref(Σ_β)`). -/
theorem factors_betaShiftSet_eq_prefixLanguage_unionShiftGreedy (β : CantorRealBase) :
    (⋃ a ∈ β.betaShiftSet, InfiniteWord.oneSidedWordFactors a) =
      SymbolicDynamics.FullShift.prefixLanguage β.unionShiftGreedy := by
  rw [← factors_unionShiftGreedy_eq_betaShiftSet]
  exact oneSidedWordFactors_iUnion_eq_prefixLanguage (β.mapsTo_shift_unionShiftGreedy 1)

theorem factors_betaShiftSet_eq_prefixLanguage (β : CantorRealBase) :
    (⋃ a ∈ β.betaShiftSet, InfiniteWord.oneSidedWordFactors a) =
      SymbolicDynamics.FullShift.prefixLanguage β.betaShiftSet :=
  oneSidedWordFactors_iUnion_eq_prefixLanguage (β.mapsTo_shift_betaShiftSet 1)

theorem prefixLanguage_betaShiftNat_eq (β : CantorRealBase) :
    SymbolicDynamics.FullShift.prefixLanguage (β.betaShiftNat : Set (ℕ → ℕ)) =
      SymbolicDynamics.FullShift.prefixLanguage β.unionShiftGreedy := by
  rw [coe_betaShiftNat, ← factors_betaShiftSet_eq_prefixLanguage,
    factors_betaShiftSet_eq_prefixLanguage_unionShiftGreedy]

/-- Membership of `u : List β.Alphabet` in `prefixLanguage β.betaSubshift` via `u.map Subtype.val`
in `Pref(Δ_β)`. -/
theorem mem_prefixLanguage_betaSubshift_iff (β : CantorRealBase) (u : List β.Alphabet) :
    u ∈ SymbolicDynamics.FullShift.prefixLanguage (β.betaSubshift : Set (ℕ → β.Alphabet)) ↔
      u.map Subtype.val ∈ SymbolicDynamics.FullShift.prefixLanguage β.unionShiftGreedy := by
  rw [← β.prefixLanguage_betaShiftNat_eq, coe_betaShiftNat,
    SymbolicDynamics.FullShift.mem_prefixLanguage_iff,
    SymbolicDynamics.FullShift.mem_prefixLanguage_iff]
  constructor
  · rintro ⟨y, hy, hyu⟩
    rw [SymbolicDynamics.FullShift.prefixWord_eq_iff] at hyu
    refine ⟨fun n ↦ (y n).1, hy, SymbolicDynamics.FullShift.prefixWord_eq_iff.2 ⟨by simp, ?_⟩⟩
    intro i hi
    have hi' : i < u.length := by simpa using hi
    rw [List.getElem_map]
    exact congrArg Subtype.val (hyu.2 i hi')
  · rintro ⟨a, ha, hau⟩
    rw [SymbolicDynamics.FullShift.prefixWord_eq_iff] at hau
    refine ⟨fun n ↦ ⟨a n, β.mem_alphabet_of_mem_betaShiftSet ha n⟩, ha,
      SymbolicDynamics.FullShift.prefixWord_eq_iff.2 ⟨rfl, fun i hi ↦ ?_⟩⟩
    exact Subtype.ext (by simpa using hau.2 i (by simpa using hi))

/-! ### The `X_{β,ℓ}` word decomposition (`prop:DX`, Cor L815–817, and `cor:DX`) -/

/-- The finite-word block set `X_{β,ℓ} = {t_0 ⋯ t_{ℓ-2} s | s < t_{ℓ-1}}` for `ℓ ≥ 1` (and `∅` for
`ℓ = 0`), where `t = β.quasiGreedyOne`. -/
def XWords (β : CantorRealBase) (ℓ : ℕ) : Set (List ℕ) :=
  {u : List ℕ | ∃ s : ℕ, 1 ≤ ℓ ∧ s < β.quasiGreedyOne (ℓ - 1) ∧
    u = InfiniteWord.infSlice β.quasiGreedyOne 0 (ℓ - 1) ++ [s]}

theorem mem_XWords_iff {β : CantorRealBase} {ℓ : ℕ} {u : List ℕ} :
    u ∈ β.XWords ℓ ↔ ∃ s : ℕ, 1 ≤ ℓ ∧ s < β.quasiGreedyOne (ℓ - 1) ∧
      u = InfiniteWord.infSlice β.quasiGreedyOne 0 (ℓ - 1) ++ [s] := Iff.rfl

theorem XWords_zero (β : CantorRealBase) : β.XWords 0 = ∅ := by
  ext u; simp [mem_XWords_iff]

theorem length_eq_of_mem_XWords {β : CantorRealBase} {ℓ : ℕ} {u : List ℕ}
    (hu : u ∈ β.XWords ℓ) : u.length = ℓ := by
  obtain ⟨s, hℓ, _, rfl⟩ := hu
  simp only [List.length_append, InfiniteWord.length_infSlice, List.length_singleton]
  omega

theorem XWords_nonempty_iff {β : CantorRealBase} {ℓ : ℕ} :
    (β.XWords ℓ).Nonempty ↔ 1 ≤ ℓ ∧ 0 < β.quasiGreedyOne (ℓ - 1) := by
  refine ⟨fun ⟨_, _, hℓ, hs, _⟩ ↦ ⟨hℓ, Nat.zero_lt_of_lt hs⟩, fun ⟨hℓ, hpos⟩ ↦ ?_⟩
  exact ⟨InfiniteWord.infSlice β.quasiGreedyOne 0 (ℓ - 1) ++ [0], 0, hℓ, hpos, rfl⟩

private def concatWordsAux (u : ℕ → List ℕ) (k n : ℕ) : ℕ :=
  if hpos : 0 < (u k).length then
    if _ : n < (u k).length then (u k)[n]
    else concatWordsAux u (k + 1) (n - (u k).length)
  else 0
termination_by n
decreasing_by omega

/-- Infinite concatenation `u 0 ++ u 1 ++ u 2 ++ ⋯` of a sequence of nonempty finite words
`u : ℕ → List ℕ`. -/
def concatWords (u : ℕ → List ℕ) : ℕ → ℕ :=
  concatWordsAux u 0

private lemma concatWordsAux_succ_left (u : ℕ → List ℕ) (k n : ℕ) :
    concatWordsAux u (k + 1) n = concatWordsAux (fun j ↦ u (j + 1)) k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    conv_lhs => rw [concatWordsAux]
    conv_rhs => rw [concatWordsAux]
    split_ifs with hpos hn
    · rfl
    · exact ih (n - (u (k + 1)).length) (by omega) (k + 1)
    · rfl

theorem concatWords_apply_lt {u : ℕ → List ℕ} {n : ℕ} (hn : n < (u 0).length) :
    concatWords u n = (u 0)[n] := by
  rw [concatWords, concatWordsAux]
  have hpos : 0 < (u 0).length := lt_of_le_of_lt (Nat.zero_le n) hn
  simp only [hpos, ↓reduceDIte, hn]

theorem concatWords_eq_prependWord {u : ℕ → List ℕ} (h0 : 0 < (u 0).length) :
    concatWords u = PiNat.prependWord (u 0) (concatWords fun k ↦ u (k + 1)) := by
  ext n
  rcases lt_or_ge n (u 0).length with hn | hn
  · rw [concatWords_apply_lt hn, PiNat.prependWord_apply_of_lt hn]
  · rw [PiNat.prependWord_apply_of_le hn, concatWords, concatWordsAux]
    have hnot : ¬ n < (u 0).length := not_lt.2 hn
    simp only [h0, ↓reduceDIte, hnot]
    exact concatWordsAux_succ_left u 0 (n - (u 0).length)

theorem shift_length_concatWords {u : ℕ → List ℕ} (h0 : 0 < (u 0).length) :
    SymbolicDynamics.FullShift.shift (u 0).length (concatWords u) =
      concatWords (fun k ↦ u (k + 1)) := by
  rw [concatWords_eq_prependWord h0]
  ext n
  simp [SymbolicDynamics.FullShift.shift_apply]

theorem infSlice_zero_concatWords (u : ℕ → List ℕ) :
    InfiniteWord.infSlice (concatWords u) 0 (u 0).length = u 0 := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi' : i < (u 0).length := by simpa using hi
  rw [InfiniteWord.getElem_infSlice, Nat.zero_add, concatWords_apply_lt hi']

theorem shift_sum_concatWords (u : ℕ → List ℕ) (hu : ∀ k, 0 < (u k).length) (k : ℕ) :
    SymbolicDynamics.FullShift.shift (∑ j ∈ Finset.range k, (u j).length) (concatWords u) =
      concatWords (fun j ↦ u (k + j)) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.add_comm _ (u 0).length,
      SymbolicDynamics.FullShift.shift_add, shift_length_concatWords (hu 0),
      ih (fun j ↦ u (j + 1)) (fun j ↦ hu (j + 1))]
    exact congrArg concatWords (funext fun j ↦ congrArg u (by omega))

private noncomputable def nextXLen (β : CantorRealBase) (a : ℕ → ℕ) : ℕ :=
  let _ : Decidable (a ∈ β.greedyExpansions) := Classical.propDecidable _
  if h : a ∈ β.greedyExpansions then
    Nat.find (toLex_lt_iff.1
      ((β.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.1 h) 0)) + 1
  else 1

private lemma one_le_nextXLen (β : CantorRealBase) (a : ℕ → ℕ) : 1 ≤ nextXLen β a := by
  dsimp only [nextXLen]
  split_ifs <;> omega

private lemma infSlice_nextXLen_mem {β : CantorRealBase} {a : ℕ → ℕ}
    (ha : a ∈ β.greedyExpansions) :
    InfiniteWord.infSlice a 0 (nextXLen β a) ∈ β.XWords (nextXLen β a) := by
  let _ : Decidable (a ∈ β.greedyExpansions) := Classical.propDecidable _
  have hlen : nextXLen β a =
      Nat.find (toLex_lt_iff.1
        ((β.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.1 ha) 0)) + 1 := by
    dsimp only [nextXLen]
    split_ifs
    rfl
  set idx := Nat.find (toLex_lt_iff.1
    ((β.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.1 ha) 0))
  have hspec := Nat.find_spec (toLex_lt_iff.1
    ((β.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.1 ha) 0))
  change (∀ j < idx, SymbolicDynamics.FullShift.shift 0 a j =
      (β.shift 0).quasiGreedyOne j) ∧
      SymbolicDynamics.FullShift.shift 0 a idx < (β.shift 0).quasiGreedyOne idx at hspec
  simp only [SymbolicDynamics.FullShift.shift_zero, shift_zero] at hspec
  rw [hlen]
  refine ⟨a idx, by omega, hspec.2, ?_⟩
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hj' : j < idx + 1 := by simpa using hj
  rw [InfiniteWord.getElem_infSlice, Nat.zero_add]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
  · rw [List.getElem_append_left (by simp [hlt]), InfiniteWord.getElem_infSlice, Nat.zero_add]
    exact hspec.1 j hlt
  · rw [List.getElem_append_right (by simp)]
    simp

private noncomputable def xDecompPos (β : CantorRealBase) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => xDecompPos β a k +
      nextXLen (β.shift (xDecompPos β a k)) (SymbolicDynamics.FullShift.shift (xDecompPos β a k) a)

private lemma xDecompPos_eq_sum (β : CantorRealBase) (a : ℕ → ℕ) (k : ℕ) :
    xDecompPos β a k = ∑ j ∈ Finset.range k,
      nextXLen (β.shift (xDecompPos β a j))
        (SymbolicDynamics.FullShift.shift (xDecompPos β a j) a) := by
  induction k with
  | zero => simp [xDecompPos]
  | succ k ih => rw [Finset.sum_range_succ, ← ih, xDecompPos]

/-- Proposition `prop:DX`: `D_β` is the set of infinite concatenations `u_0 u_1 u_2 ⋯` where each
`u_k ∈ X_{β^{(ℓ_0 + ⋯ + ℓ_{k-1})}, ℓ_k}`. -/
theorem mem_greedyExpansions_iff_XWords_decomp (β : CantorRealBase) {a : ℕ → ℕ} :
    a ∈ β.greedyExpansions ↔
      ∃ (ℓ : ℕ → ℕ) (u : ℕ → List ℕ),
        (∀ k : ℕ, 1 ≤ ℓ k ∧
          u k ∈ (β.shift (∑ j ∈ Finset.range k, ℓ j)).XWords (ℓ k)) ∧
        a = concatWords u := by
  constructor
  · intro ha
    let pos := xDecompPos β a
    let ℓ : ℕ → ℕ := fun k ↦
      nextXLen (β.shift (pos k)) (SymbolicDynamics.FullShift.shift (pos k) a)
    let u : ℕ → List ℕ := fun k ↦ InfiniteWord.infSlice a (pos k) (ℓ k)
    have hshift : ∀ k : ℕ, SymbolicDynamics.FullShift.shift (pos k) a ∈
        (β.shift (pos k)).greedyExpansions := by
      intro k
      induction k with
      | zero => simpa [pos, xDecompPos] using ha
      | succ k ih =>
        have hstep : SymbolicDynamics.FullShift.shift (pos k + ℓ k) a =
            SymbolicDynamics.FullShift.shift (ℓ k)
              (SymbolicDynamics.FullShift.shift (pos k) a) := by
          rw [SymbolicDynamics.FullShift.shift_add]
        have hpos_succ : pos (k + 1) = pos k + ℓ k := rfl
        have hβ_succ : β.shift (pos (k + 1)) = (β.shift (pos k)).shift (ℓ k) := by
          rw [hpos_succ, shift_shift]
        change SymbolicDynamics.FullShift.shift (pos (k + 1)) a ∈
          (β.shift (pos (k + 1))).greedyExpansions
        rw [hpos_succ, hstep, ← hpos_succ, hβ_succ]
        exact shift_mem_greedyExpansions_of_mem ih (ℓ k)
    have hpos_sum : ∀ k, pos k = ∑ j ∈ Finset.range k, ℓ j := xDecompPos_eq_sum β a
    have hconcat : ∀ r k : ℕ, concatWordsAux u k r = a (pos k + r) := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro k
        have hulen : (u k).length = ℓ k := InfiniteWord.length_infSlice _ _ _
        have hpos_len : 0 < (u k).length := by rw [hulen]; exact one_le_nextXLen _ _
        rw [concatWordsAux]
        simp only [hpos_len, ↓reduceDIte]
        split_ifs
        · rw [InfiniteWord.getElem_infSlice]
        · have hr' : r - (u k).length < r := by omega
          rw [ih (r - (u k).length) hr' (k + 1), hulen]
          have : pos (k + 1) = pos k + ℓ k := rfl
          rw [this]
          congr 1
          omega
    refine ⟨ℓ, u, fun k ↦ ⟨one_le_nextXLen _ _, ?_⟩, ?_⟩
    · rw [← hpos_sum k]
      have hws : u k = InfiniteWord.infSlice (SymbolicDynamics.FullShift.shift (pos k) a) 0
          (ℓ k) := by
        simp [u, InfiniteWord.infSlice_def]
      rw [hws]
      exact infSlice_nextXLen_mem (hshift k)
    · ext n
      have hn0 : concatWordsAux u 0 n = a (pos 0 + n) := hconcat n 0
      simpa [pos, xDecompPos, concatWords] using hn0.symm
  · rintro ⟨ℓ, u, hu, rfl⟩
    have hulen : ∀ k, (u k).length = ℓ k := fun k ↦ length_eq_of_mem_XWords (hu k).2
    have hupos : ∀ k, 0 < (u k).length := fun k ↦ by rw [hulen k]; exact (hu k).1
    let S : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, ℓ j
    have hS_sum : ∀ k, ∑ j ∈ Finset.range k, (u j).length = S k := fun k ↦
      Finset.sum_congr rfl fun j _ ↦ hulen j
    have hS_mono : ∀ k, k ≤ S k := fun k ↦ by
      induction k with
      | zero => simp [S]
      | succ k ih =>
        have hk := (hu k).1
        simp only [S, Finset.sum_range_succ] at ih ⊢
        omega
    refine β.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.2 fun n ↦ ?_
    let P : ℕ → Prop := fun k ↦ n < S (k + 1)
    have hP : ∃ k, P k := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hS_mono (n + 1))⟩
    classical
    let k := Nat.find hP
    have hk_lt : n < S (k + 1) := Nat.find_spec hP
    have hSk_le : S k ≤ n := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp [hk0, S]
      · have hmin := Nat.find_min hP (Nat.sub_lt hkpos Nat.zero_lt_one)
        dsimp only [P] at hmin
        rw [show Nat.find hP - 1 + 1 = k by omega] at hmin
        exact not_lt.1 hmin
    let m := n - S k
    have hm_lt : m < ℓ k := by
      have hsucc : S (k + 1) = S k + ℓ k := Finset.sum_range_succ _ k
      omega
    have hn_eq : n = S k + m := by omega
    have hsh_Sk : SymbolicDynamics.FullShift.shift (S k) (concatWords u) =
        concatWords (fun j ↦ u (k + j)) := by
      rw [← hS_sum k]
      exact shift_sum_concatWords u hupos k
    have hsh_n : SymbolicDynamics.FullShift.shift n (concatWords u) =
        SymbolicDynamics.FullShift.shift m (concatWords (fun j ↦ u (k + j))) := by
      rw [hn_eq, SymbolicDynamics.FullShift.shift_add, hsh_Sk]
    have hconcat_k : concatWords (fun j ↦ u (k + j)) =
        PiNat.prependWord (u k) (concatWords (fun j ↦ u (k + 1 + j))) := by
      simpa [Nat.add_comm 1, Nat.add_assoc] using
        concatWords_eq_prependWord (u := fun j ↦ u (k + j)) (hupos k)
    have hlt_Sk : toLex (SymbolicDynamics.FullShift.shift m (concatWords (fun j ↦ u (k + j)))) <
        toLex (SymbolicDynamics.FullShift.shift m ((β.shift (S k)).quasiGreedyOne)) := by
      obtain ⟨s, hℓk, hs, huk⟩ := (hu k).2
      have hpre_eq : ∀ j < ℓ k - 1 - m,
          SymbolicDynamics.FullShift.shift m (concatWords (fun j ↦ u (k + j))) j =
            SymbolicDynamics.FullShift.shift m ((β.shift (S k)).quasiGreedyOne) j := fun j hj ↦ by
        rw [SymbolicDynamics.FullShift.shift_apply, SymbolicDynamics.FullShift.shift_apply,
          hconcat_k, PiNat.prependWord_apply_of_lt (by rw [hulen k]; omega)]
        simp only [huk]
        rw [List.getElem_append_left (by simp; omega), InfiniteWord.getElem_infSlice, Nat.zero_add]
      refine toLex_lt_iff.2 ⟨ℓ k - 1 - m, hpre_eq, ?_⟩
      rw [SymbolicDynamics.FullShift.shift_apply, SymbolicDynamics.FullShift.shift_apply,
        hconcat_k, PiNat.prependWord_apply_of_lt (by rw [hulen k]; omega)]
      simp only [huk]
      rw [List.getElem_append_right (by simp; omega)]
      have hidx2 : m + (ℓ k - 1 - m) = ℓ k - 1 := by omega
      simp only [InfiniteWord.length_infSlice, List.getElem_singleton, hidx2]
      exact hs
    have hshift_le := (β.shift (S k)).shift_quasiGreedyOne_le m
    rw [shift_shift, ← hn_eq] at hshift_le
    rw [hsh_n]
    exact hlt_Sk.trans_le hshift_le

/-- Corollary (L815–817): `D_β = ⋃_{ℓ ≥ 1} X_{β,ℓ} D_{β^(ℓ)}`. -/
theorem mem_greedyExpansions_iff_XWords_cons (β : CantorRealBase) {a : ℕ → ℕ} :
    a ∈ β.greedyExpansions ↔
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ u ∈ β.XWords ℓ, ∃ b ∈ (β.shift ℓ).greedyExpansions,
        a = PiNat.prependWord u b := by
  constructor
  · intro ha
    obtain ⟨ℓ, u, hu, rfl⟩ := β.mem_greedyExpansions_iff_XWords_decomp.1 ha
    have hulen : ∀ k, (u k).length = ℓ k := fun k ↦ length_eq_of_mem_XWords (hu k).2
    have hu0 : 0 < (u 0).length := by rw [hulen 0]; exact (hu 0).1
    refine ⟨ℓ 0, (hu 0).1, u 0, by simpa using (hu 0).2, concatWords (fun k ↦ u (k + 1)), ?_, ?_⟩
    · refine (β.shift (ℓ 0)).mem_greedyExpansions_iff_XWords_decomp.2
        ⟨fun k ↦ ℓ (k + 1), fun k ↦ u (k + 1), fun k ↦ ⟨(hu (k + 1)).1, ?_⟩, rfl⟩
      have hsum : ∑ j ∈ Finset.range (k + 1), ℓ j =
          ℓ 0 + ∑ j ∈ Finset.range k, ℓ (j + 1) := by
        rw [Finset.sum_range_succ']
        ring
      have hk := (hu (k + 1)).2
      rwa [hsum, ← shift_shift] at hk
    · rw [concatWords_eq_prependWord hu0]
  · rintro ⟨ℓ, hℓ_pos, u, hu, b, hb, rfl⟩
    obtain ⟨ℓ', v, hv, rfl⟩ := (β.shift ℓ).mem_greedyExpansions_iff_XWords_decomp.1 hb
    have hu_len : u.length = ℓ := length_eq_of_mem_XWords hu
    let ℓ'' : ℕ → ℕ := fun k ↦ match k with | 0 => ℓ | k + 1 => ℓ' k
    let w : ℕ → List ℕ := fun k ↦ match k with | 0 => u | k + 1 => v k
    refine β.mem_greedyExpansions_iff_XWords_decomp.2 ⟨ℓ'', w, ?_, ?_⟩
    · intro k
      cases k with
      | zero => exact ⟨hℓ_pos, by simpa [ℓ'', w] using hu⟩
      | succ k =>
        have hsum : ∑ j ∈ Finset.range (k + 1), ℓ'' j =
            ℓ + ∑ j ∈ Finset.range k, ℓ' j := by
          rw [Finset.sum_range_succ', Nat.add_comm]
        have hk := hv k
        simpa [ℓ'', w, hsum, shift_shift] using hk
    · have hw0 : 0 < (w 0).length := by rw [show w 0 = u by rfl, hu_len]; exact hℓ_pos
      rw [concatWords_eq_prependWord hw0]

/-- Corollary `cor:DX`: every finite prefix of `d_β^*(1)` is a prefix of some word in `D_β`. -/
theorem infSlice_quasiGreedyOne_mem_prefixLanguage_greedyExpansions (β : CantorRealBase) (ℓ : ℕ) :
    InfiniteWord.infSlice β.quasiGreedyOne 0 ℓ ∈
      SymbolicDynamics.FullShift.prefixLanguage β.greedyExpansions := by
  rw [SymbolicDynamics.FullShift.mem_prefixLanguage_iff]
  cases ℓ with
  | zero =>
    refine ⟨fun _ ↦ 0, β.zero_word_mem_greedyExpansions, by simp⟩
  | succ ℓ' =>
    obtain ⟨k, hkl, hpos⟩ :=
      isInfiniteWord_iff_forall_exists_pos.1 β.isInfiniteWord_quasiGreedyOne (ℓ' + 1)
    let u : List ℕ := InfiniteWord.infSlice β.quasiGreedyOne 0 k ++ [0]
    have hu : u ∈ β.XWords (k + 1) := ⟨0, by omega, hpos, by simp [u]⟩
    have ha : PiNat.prependWord u (fun _ ↦ 0) ∈ β.greedyExpansions :=
      β.mem_greedyExpansions_iff_XWords_cons.2
        ⟨k + 1, by omega, u, hu, fun _ ↦ 0,
          (β.shift (k + 1)).zero_word_mem_greedyExpansions, rfl⟩
    refine ⟨PiNat.prependWord u (fun _ ↦ 0), ha, ?_⟩
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hj' : j < ℓ' + 1 := by simpa using hj
    have hju : j < u.length := by simp [u]; omega
    rw [SymbolicDynamics.FullShift.getElem_prefixWord _ _ _ (by simp [hj']),
      InfiniteWord.getElem_infSlice, Nat.zero_add, PiNat.prependWord_apply_of_lt hju,
      List.getElem_append_left (by simp; omega), InfiniteWord.getElem_infSlice, Nat.zero_add]

end CantorRealBase

end Papers.arxiv_2102_07722
