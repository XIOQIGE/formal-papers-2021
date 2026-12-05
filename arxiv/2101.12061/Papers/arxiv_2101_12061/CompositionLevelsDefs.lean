module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Ting Keshia Yap, David Wehlau, Imed
   Zaguia, "Permutations Avoiding Certain Partially-ordered Patterns", arXiv:2101.12061 (v1),
   https://arxiv.org/abs/2101.12061, DOI: https://doi.org/10.37236/10206.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Inflation
public import PaperLib.Combinatorics.PermutationPattern.PartiallyOrderedPattern
public import PaperLib.Combinatorics.PermutationPattern.Simple
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Partially Ordered Patterns $P_k$, Compositions of Ones and Twos, and Marked Levels

Formalization of the definitions, enumerations, and structural partitions of Section 4
(`\label{chap:levels}`) of Yap, Wehlau, and Zaguia, *Permutations Avoiding Certain
Partially-ordered Patterns* (`arXiv:2101.12061v1`), developed under standard Lean axioms:

- **Partially ordered patterns $P_k$, $P_3$, and $P_4$**: `popPk`, `popP3`, `popP4`, index
  avoidance characterizations (`avoidsPOP_popPk_iff`, `avoidsPOP_popP3_iff`, `avoidsPOP_popP4_iff`),
  identification with `popThreeLastLtFirst` and `popFourFirstGtThird`, direct-sum / inflation
  closure for `popP3`, and small-size verification of `Av_n(P_3)` and `Av_n(P_4)` for `n = 1..4`.
- **Compositions of `1`s and `2`s ($\mathcal{C}_n$)**: `IsOneTwoComp`, computable finset
  `compSetC`, membership equivalence `mem_compSetC`, small-size checks for `n = 1..4`,
  counterexample to the unshifted Fibonacci statement (`erratum_lemma_4_1`), and the repaired
  enumeration `card_compSetC` (`|𝒞_n| = F(n + 1)`).
- **Marked compositions ($\mathcal{L}_n$)**: `markedComps`, level constructors (`markAppendOne`,
  `markAppendTwo`, `markLevelOne`, `markLevelTwo`), four-way disjoint partition
  `markedComps_partition` into `markedSetA`..`markedSetD`, small-size checks for `n = 1..4`,
  enumeration `card_markedComps` (`|ℒ_n| = (n - 1) * F(n - 1)`), and split counts for last
  unmarked vs. last two marked terms.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Partially ordered patterns $P_k$, $P_3$, and $P_4$ -/

/-- Partially ordered pattern $P_k$ (`k ≥ 3`) on `Fin k` with sole relation `2 ≺ 0`
(1-indexed `1 > 3`). -/
def popPk (k : ℕ) (hk : 3 ≤ k) : PartiallyOrderedPattern where
  size := k
  size_pos := lt_of_lt_of_le (by decide) hk
  lt i j := i.val = 2 ∧ j.val = 0
  irrefl := ⟨fun _ ⟨h2, h0⟩ ↦ absurd h2 (by omega)⟩
  trans := ⟨fun _ _ _ ⟨_, h0⟩ ⟨h2, _⟩ ↦ absurd h2 (by omega)⟩

theorem popPk_def (k : ℕ) (hk : 3 ≤ k) :
    popPk k hk =
      { size := k, size_pos := lt_of_lt_of_le (by decide) hk,
        lt := (fun i j ↦ i.val = 2 ∧ j.val = 0),
        irrefl := ⟨fun _ ⟨h2, _⟩ ↦ absurd h2 (by omega)⟩,
        trans := ⟨fun _ _ _ ⟨_, _⟩ ⟨h2, _⟩ ↦ absurd h2 (by omega)⟩ } := by rfl

@[simp, grind =] theorem size_popPk (k : ℕ) (hk : 3 ≤ k) : (popPk k hk).size = k := by rfl

@[simp, grind =] theorem lt_popPk_iff (k : ℕ) (hk : 3 ≤ k) (i j : Fin (popPk k hk).size) :
    (popPk k hk).lt i j ↔ i.val = 2 ∧ j.val = 0 := by rfl

/-- The size-3 POP $P_3$ with sole relation `2 ≺ 0`. -/
def popP3 : PartiallyOrderedPattern := popPk 3 (by decide)

theorem popP3_def : popP3 = popPk 3 (by decide) := by rfl

@[simp, grind =] theorem size_popP3 : popP3.size = 3 := by rfl

@[simp, grind =] theorem lt_popP3_iff (i j : Fin popP3.size) :
    popP3.lt i j ↔ i.val = 2 ∧ j.val = 0 := by rfl

/-- `popP3` coincides with `PatternPerm.popThreeLastLtFirst`. -/
theorem popP3_eq_popThreeLastLtFirst : popP3 = popThreeLastLtFirst :=
  PartiallyOrderedPattern.ext rfl fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide

/-- The size-4 POP $P_4$ with sole relation `2 ≺ 0`. -/
def popP4 : PartiallyOrderedPattern := popPk 4 (by decide)

theorem popP4_def : popP4 = popPk 4 (by decide) := by rfl

@[simp, grind =] theorem size_popP4 : popP4.size = 4 := by rfl

@[simp, grind =] theorem lt_popP4_iff (i j : Fin popP4.size) :
    popP4.lt i j ↔ i.val = 2 ∧ j.val = 0 := by rfl

/-- `popP4` coincides with `PatternPerm.popFourFirstGtThird`. -/
theorem popP4_eq_popFourFirstGtThird : popP4 = popFourFirstGtThird :=
  PartiallyOrderedPattern.ext rfl fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide

/-- Index characterization of avoiding $P_k$ (`3 ≤ k`). -/
theorem avoidsPOP_popPk_iff (k : ℕ) (hk : 3 ≤ k) (π : PatternPerm) :
    π.AvoidsPOP (popPk k hk) ↔
      ∀ i j m : Fin π.size, i < j → j < m → m.val + k ≤ π.size + 2 → π.perm i < π.perm m := by
  rw [avoidsPOP_iff, containsPOP_iff]
  constructor
  · intro hnot i j m hij hjm htail
    by_contra hge
    have hlt : π.perm m < π.perm i :=
      lt_of_le_of_ne (not_lt.mp hge) fun h ↦ absurd (π.perm.injective h) (hij.trans hjm).ne'
    let fFun : Fin (popPk k hk).size → Fin π.size := fun r ↦
      if r.val = 0 then i else if r.val = 1 then j else ⟨m.val + (r.val - 2), by
        have hr : r.val < k := by simpa [size_popPk] using r.isLt
        omega⟩
    have hfMono : StrictMono fFun := fun a b hab ↦ by
      have hab' : a.val < b.val := Fin.lt_def.mp hab
      have hij' : i.val < j.val := Fin.lt_def.mp hij
      have hjm' : j.val < m.val := Fin.lt_def.mp hjm
      rw [Fin.lt_def]
      dsimp only [fFun]
      split_ifs
      all_goals
        first
        | omega
        | (dsimp only; omega)
    refine hnot ⟨OrderEmbedding.ofStrictMono fFun hfMono, fun a b hab ↦ ?_⟩
    rw [lt_popPk_iff] at hab
    rcases hab with ⟨ha2, hb0⟩
    simp [fFun, ha2, hb0, hlt]
  · rintro hall ⟨f, hf⟩
    have hsz : (popPk k hk).size = k := size_popPk k hk
    let i0 : Fin (popPk k hk).size := ⟨0, by omega⟩
    let i1 : Fin (popPk k hk).size := ⟨1, by omega⟩
    let i2 : Fin (popPk k hk).size := ⟨2, by omega⟩
    let last : Fin (popPk k hk).size := ⟨k - 1, by omega⟩
    have hij : f i0 < f i1 := f.strictMono (Fin.lt_def.mpr (by simp [i0, i1]))
    have hjm : f i1 < f i2 := f.strictMono (Fin.lt_def.mpr (by simp [i1, i2]))
    have hle : (f i2).val + (k - 3) ≤ (f last).val := by
      by_cases hk3 : k = 3
      · subst hk3; have : i2 = last := Fin.ext rfl; simp [this]
      · have h2l : i2 < last := Fin.lt_def.mpr (by simp [i2, last]; omega)
        have hgap : ∀ u v : Fin (popPk k hk).size, u ≤ v →
            (f u).val + (v.val - u.val) ≤ (f v).val := by
          intro u v huv
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp huv)
          induction d generalizing u with
          | zero =>
            have : u = v := Fin.ext (by omega)
            subst this; simp
          | succ d ih =>
            let u' : Fin (popPk k hk).size := ⟨u.val + 1, by omega⟩
            have hu' : u' ≤ v := Fin.le_def.mpr (by simp [u']; omega)
            have hstep : f u < f u' := f.strictMono (Fin.lt_def.mpr (by simp [u']))
            have hrec := ih u' hu' (by simp [u']; omega)
            simp only [u', Fin.lt_def] at hstep hrec; omega
        have := hgap i2 last h2l.le
        simp only [i2, last] at this; omega
    have htail : (f i2).val + k ≤ π.size + 2 := by have := (f last).isLt; omega
    have hlt := hall (f i0) (f i1) (f i2) hij hjm htail
    have hpop : (popPk k hk).lt i2 i0 := (lt_popPk_iff k hk i2 i0).mpr ⟨rfl, rfl⟩
    exact lt_asymm hlt (hf i2 i0 hpop)

/-- Index characterization of avoiding $P_3$. -/
theorem avoidsPOP_popP3_iff (π : PatternPerm) :
    π.AvoidsPOP popP3 ↔ ∀ i j m : Fin π.size, i < j → j < m → π.perm i < π.perm m := by
  rw [popP3_def, avoidsPOP_popPk_iff]
  refine ⟨fun h i j m hij hjm ↦ h i j m hij hjm (by have := m.isLt; omega),
    fun h i j m hij hjm _ ↦ h i j m hij hjm⟩

/-- Distance-two characterization of avoiding $P_3$: `π` avoids $P_3$ iff `i.val + 2 ≤ m.val`
implies `π.perm i < π.perm m`. -/
theorem avoidsPOP_popP3_iff_add_two (π : PatternPerm) :
    π.AvoidsPOP popP3 ↔ ∀ i m : Fin π.size, i.val + 2 ≤ m.val → π.perm i < π.perm m := by
  rw [avoidsPOP_popP3_iff]
  refine ⟨fun h i m him ↦ h i ⟨i.val + 1, by omega⟩ m (Fin.lt_def.mpr (by simp))
      (Fin.lt_def.mpr (by simp; omega)),
    fun h i j m hij hjm ↦ h i m (by simp only [Fin.lt_def] at hij hjm; omega)⟩

/-- Index characterization of avoiding $P_4$. -/
theorem avoidsPOP_popP4_iff (π : PatternPerm) :
    π.AvoidsPOP popP4 ↔
      ∀ i j m r : Fin π.size, i < j → j < m → m < r → π.perm i < π.perm m := by
  rw [popP4_def, avoidsPOP_popPk_iff]
  refine ⟨fun h i j m r hij hjm hmr ↦
      h i j m hij hjm (by have := r.isLt; simp only [Fin.lt_def] at hmr; omega),
    fun h i j m hij hjm htail ↦
      h i j m ⟨m.val + 1, by omega⟩ hij hjm (Fin.lt_def.mpr (by simp))⟩

/-- Distance-two non-final characterization of avoiding $P_4$. -/
theorem avoidsPOP_popP4_iff_add_two (π : PatternPerm) :
    π.AvoidsPOP popP4 ↔
      ∀ i m : Fin π.size, i.val + 2 ≤ m.val → m.val + 1 < π.size → π.perm i < π.perm m := by
  rw [avoidsPOP_popP4_iff]
  refine ⟨fun h i m him hm ↦
      h i ⟨i.val + 1, by omega⟩ m ⟨m.val + 1, hm⟩ (Fin.lt_def.mpr (by simp))
        (Fin.lt_def.mpr (by simp; omega)) (Fin.lt_def.mpr (by simp)),
    fun h i j m r hij hjm hmr ↦
      h i m (by simp only [Fin.lt_def] at hij hjm; omega)
        (by have := r.isLt; simp only [Fin.lt_def] at hmr; omega)⟩

/-- Direct-sum avoidance closure for $P_3$: `α ⊕ β` avoids $P_3$ iff both `α` and `β` avoid
$P_3$. -/
theorem avoidsPOP_popP3_directSum_iff (α β : PatternPerm) :
    (α.directSum β).AvoidsPOP popP3 ↔ α.AvoidsPOP popP3 ∧ β.AvoidsPOP popP3 := by
  rw [popP3_eq_popThreeLastLtFirst]
  exact avoidsPOP_directSum_iff_of_last_lt_first (by decide) α β

private lemma avoidsPOP_popP3_inflate_of_strictMono (σ : PatternPerm)
    (hmono : ∀ r s : Fin σ.size, r < s → σ.perm r < σ.perm s) (α : Fin σ.size → PatternPerm) :
    (σ.inflate α).AvoidsPOP popP3 ↔ ∀ r : Fin σ.size, (α r).AvoidsPOP popP3 := by
  constructor
  · intro h r
    exact h.anti_left (le_inflate_block σ α r)
  · intro h
    rw [avoidsPOP_popP3_iff]
    intro x y z hxy hyz
    obtain ⟨r₁, i₁, rfl⟩ := exists_inflateBlockEmb σ α x
    obtain ⟨r₂, i₂, rfl⟩ := exists_inflateBlockEmb σ α y
    obtain ⟨r₃, i₃, rfl⟩ := exists_inflateBlockEmb σ α z
    have h12 : r₁ ≤ r₂ := by
      by_contra hlt
      exact not_lt_of_ge hxy.le (inflateBlockEmb_lt_iff.mpr (Or.inl (not_le.mp hlt)))
    have h23 : r₂ ≤ r₃ := by
      by_contra hlt
      exact not_lt_of_ge hyz.le (inflateBlockEmb_lt_iff.mpr (Or.inl (not_le.mp hlt)))
    rcases eq_or_lt_of_le (h12.trans h23) with h13 | h13
    · have r12 : r₁ = r₂ := le_antisymm h12 (h13 ▸ h23)
      subst h13; subst r12
      rw [inflateBlockEmb_lt_iff] at hxy hyz
      rcases hxy with hlt | ⟨_, hi12⟩
      · exact absurd hlt (lt_irrefl _)
      · rcases hyz with hlt | ⟨_, hi23⟩
        · exact absurd hlt (lt_irrefl _)
        · have hi13 := ((avoidsPOP_popP3_iff (α r₁)).mp (h r₁)) i₁ i₂ i₃ hi12 hi23
          rw [← inflateBlockPatternEmb_apply σ α r₁ i₁,
            ← inflateBlockPatternEmb_apply σ α r₁ i₃]
          exact ((inflateBlockPatternEmb σ α r₁).perm_apply_lt_iff i₁ i₃).mpr hi13
    · rw [perm_inflate_block_lt_iff h13.ne]
      exact hmono r₁ r₃ h13

/-- Inflating an increasing permutation preserves avoidance of $P_3$ across blocks. -/
theorem avoidsPOP_popP3_inflate_increasingPerm (k : ℕ) (hk : 0 < k) (α : Fin k → PatternPerm) :
    ((increasingPerm k hk).inflate α).AvoidsPOP popP3 ↔ ∀ r : Fin k, (α r).AvoidsPOP popP3 := by
  have hmono : ∀ r s : Fin (increasingPerm k hk).size, r < s →
      (increasingPerm k hk).perm r < (increasingPerm k hk).perm s := by
    intro r s hrs
    rw [perm_increasingPerm]
    exact hrs
  simpa using avoidsPOP_popP3_inflate_of_strictMono (increasingPerm k hk) hmono α

/-- Basic small-pattern avoidance witnesses for $P_4$. -/
theorem avoidsPOP_popP4_witnesses :
    perm1.AvoidsPOP popP4 ∧ perm12.AvoidsPOP popP4 ∧ perm21.AvoidsPOP popP4 ∧
      perm312.AvoidsPOP popP4 ∧ perm3142.AvoidsPOP popP4 ∧ ¬ perm2413.AvoidsPOP popP4 := by
  decide

private lemma avoidsPOP_popP3_checks_sets :
    avoidsPOPOfSize 1 popP3 = {perm1} ∧
    avoidsPOPOfSize 2 popP3 = {perm12, perm21} ∧
    avoidsPOPOfSize 3 popP3 = {perm123, perm132, perm213} ∧
    avoidsPOPOfSize 4 popP3 = {perm1234, perm1243, perm1324, perm2134, perm2143} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext π; rw [mem_avoidsPOPOfSize, Finset.mem_singleton]
    exact ⟨fun ⟨hsz, _⟩ ↦ eq_perm1_of_size_eq_one hsz, by rintro rfl; exact ⟨rfl, by decide⟩⟩
  · ext π; rw [mem_avoidsPOPOfSize, ← mem_permsOfSize, permsOfSize_two_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hmem, _⟩ ↦ hmem, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨by simp, by decide⟩⟩
  · ext π; rw [mem_avoidsPOPOfSize, ← mem_permsOfSize, permsOfSize_three_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hav⟩
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | simp | exact absurd hav (by decide)
    · rintro (rfl | rfl | rfl) <;> exact ⟨by simp, by decide⟩
  · ext π; rw [mem_avoidsPOPOfSize, ← mem_permsOfSize, permsOfSize_four_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hav⟩
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | simp | exact absurd hav (by decide)
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by simp, by decide⟩

/-- Table 6 checks for $Av_n(P_3)$ (`n = 1..4`: sizes `1, 2, 3, 5`). -/
theorem table6_avoidsPOP_popP3_checks :
    (avoidsPOPOfSize 1 popP3).card = 1 ∧
    (avoidsPOPOfSize 2 popP3).card = 2 ∧
    (avoidsPOPOfSize 3 popP3).card = 3 ∧
    (avoidsPOPOfSize 4 popP3).card = 5 ∧
    avoidsPOPOfSize 1 popP3 = {perm1} ∧
    avoidsPOPOfSize 2 popP3 = {perm12, perm21} ∧
    avoidsPOPOfSize 3 popP3 = {perm123, perm132, perm213} ∧
    avoidsPOPOfSize 4 popP3 = {perm1234, perm1243, perm1324, perm2134, perm2143} := by
  obtain ⟨h1, h2, h3, h4⟩ := avoidsPOP_popP3_checks_sets
  exact ⟨by rw [h1]; decide, by rw [h2]; decide, by rw [h3]; decide, by rw [h4]; decide,
    h1, h2, h3, h4⟩

private lemma avoidsPOP_popP4_checks_sets :
    avoidsPOPOfSize 1 popP4 = {perm1} ∧
    avoidsPOPOfSize 2 popP4 = {perm12, perm21} ∧
    avoidsPOPOfSize 3 popP4 = permsOfSize 3 ∧
    avoidsPOPOfSize 4 popP4 =
      {perm1234, perm1243, perm1324, perm1342, perm1423, perm1432,
       perm2134, perm2143, perm2341, perm2431, perm3142, perm3241} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext π; rw [mem_avoidsPOPOfSize, Finset.mem_singleton]
    exact ⟨fun ⟨hsz, _⟩ ↦ eq_perm1_of_size_eq_one hsz, by rintro rfl; exact ⟨rfl, by decide⟩⟩
  · ext π; rw [mem_avoidsPOPOfSize, ← mem_permsOfSize, permsOfSize_two_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hmem, _⟩ ↦ hmem, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨by simp, by decide⟩⟩
  · ext π; rw [mem_avoidsPOPOfSize, ← mem_permsOfSize, permsOfSize_three_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hmem, _⟩ ↦ hmem, fun hmem ↦ by
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩⟩
  · ext π; rw [mem_avoidsPOPOfSize, ← mem_permsOfSize, permsOfSize_four_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hav⟩
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | simp | exact absurd hav (by decide)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨by simp, by decide⟩

/-- Table 6 checks for $Av_n(P_4)$ (`n = 1..4`: sizes `1, 2, 6, 12`). -/
theorem table6_avoidsPOP_popP4_checks :
    (avoidsPOPOfSize 1 popP4).card = 1 ∧
    (avoidsPOPOfSize 2 popP4).card = 2 ∧
    (avoidsPOPOfSize 3 popP4).card = 6 ∧
    (avoidsPOPOfSize 4 popP4).card = 12 ∧
    avoidsPOPOfSize 1 popP4 = {perm1} ∧
    avoidsPOPOfSize 2 popP4 = {perm12, perm21} ∧
    avoidsPOPOfSize 3 popP4 = permsOfSize 3 ∧
    avoidsPOPOfSize 4 popP4 =
      {perm1234, perm1243, perm1324, perm1342, perm1423, perm1432,
       perm2134, perm2143, perm2341, perm2431, perm3142, perm3241} := by
  obtain ⟨h1, h2, h3, h4⟩ := avoidsPOP_popP4_checks_sets
  exact ⟨by rw [h1]; decide, by rw [h2]; decide, by rw [h3, card_permsOfSize]; decide,
    by rw [h4]; decide, h1, h2, h3, h4⟩

/-! ### Compositions of `1`s and `2`s ($\mathcal{C}_n$) and Lemma 4.1 -/

/-- A `Composition n` is a composition of `1`s and `2`s when every block equals `1` or `2`. -/
def IsOneTwoComp {n : ℕ} (c : Composition n) : Prop :=
  ∀ x ∈ c.blocks, x = 1 ∨ x = 2

theorem isOneTwoComp_def {n : ℕ} (c : Composition n) :
    IsOneTwoComp c ↔ ∀ x ∈ c.blocks, x = 1 ∨ x = 2 := by rfl

@[simp, grind =] theorem isOneTwoComp_iff {n : ℕ} (c : Composition n) :
    IsOneTwoComp c ↔ ∀ x ∈ c.blocks, x = 1 ∨ x = 2 := by rfl

instance instDecidablePredIsOneTwoComp {n : ℕ} : DecidablePred (@IsOneTwoComp n) :=
  fun c ↦ inferInstanceAs (Decidable (∀ x ∈ c.blocks, x = 1 ∨ x = 2))

/-- Append a final block of size `1` to a composition of `n`. -/
def appendOne {n : ℕ} (c : Composition n) : Composition (n + 1) :=
  c.append (Composition.single 1 Nat.one_pos)

theorem appendOne_def {n : ℕ} (c : Composition n) :
    appendOne c = c.append (Composition.single 1 Nat.one_pos) := by rfl

@[simp, grind =] theorem appendOne_blocks {n : ℕ} (c : Composition n) :
    (appendOne c).blocks = c.blocks ++ [1] := by rfl

theorem appendOne_length {n : ℕ} (c : Composition n) :
    (appendOne c).blocks.length = c.blocks.length + 1 := by simp [appendOne_blocks]

theorem appendOne_injective {n : ℕ} : Function.Injective (@appendOne n) := fun c₁ c₂ h ↦ by
  apply Composition.ext
  have hb := congrArg Composition.blocks h
  simp only [appendOne_blocks] at hb
  exact List.append_cancel_right hb

/-- Embedding appending a final block of size `1`. -/
def appendOneEmb (n : ℕ) : Composition n ↪ Composition (n + 1) where
  toFun := appendOne
  inj' := appendOne_injective

@[simp, grind =] theorem appendOneEmb_apply (n : ℕ) (c : Composition n) :
    appendOneEmb n c = appendOne c := by rfl

/-- Append a final block of size `2` to a composition of `n`. -/
def appendTwo {n : ℕ} (c : Composition n) : Composition (n + 2) :=
  c.append (Composition.single 2 (by decide))

theorem appendTwo_def {n : ℕ} (c : Composition n) :
    appendTwo c = c.append (Composition.single 2 (by decide)) := by rfl

@[simp, grind =] theorem appendTwo_blocks {n : ℕ} (c : Composition n) :
    (appendTwo c).blocks = c.blocks ++ [2] := by rfl

theorem appendTwo_length {n : ℕ} (c : Composition n) :
    (appendTwo c).blocks.length = c.blocks.length + 1 := by simp [appendTwo_blocks]

theorem appendTwo_injective {n : ℕ} : Function.Injective (@appendTwo n) := fun c₁ c₂ h ↦ by
  apply Composition.ext
  have hb := congrArg Composition.blocks h
  simp only [appendTwo_blocks] at hb
  exact List.append_cancel_right hb

/-- Embedding appending a final block of size `2`. -/
def appendTwoEmb (n : ℕ) : Composition n ↪ Composition (n + 2) where
  toFun := appendTwo
  inj' := appendTwo_injective

@[simp, grind =] theorem appendTwoEmb_apply (n : ℕ) (c : Composition n) :
    appendTwoEmb n c = appendTwo c := by rfl

/-- A composition ending with `1` is never equal to a composition ending with `2`. -/
theorem appendOne_ne_appendTwo {n : ℕ} (c₁ : Composition (n + 1)) (c₂ : Composition n) :
    appendOne c₁ ≠ appendTwo c₂ := fun h ↦ by
  have hb := congrArg Composition.blocks h
  simp only [appendOne_blocks, appendTwo_blocks] at hb
  have hlast := congrArg (fun l : List ℕ ↦ l.getLast?) hb
  simp at hlast

theorem isOneTwoComp_appendOne {n : ℕ} (c : Composition n) :
    IsOneTwoComp (appendOne c) ↔ IsOneTwoComp c := by
  simp only [isOneTwoComp_iff, appendOne_blocks, List.mem_append, List.mem_singleton]
  exact ⟨fun h x hx ↦ h x (Or.inl hx), fun h x hx ↦ hx.elim (h x) (fun hx1 ↦ Or.inl hx1)⟩

theorem isOneTwoComp_appendTwo {n : ℕ} (c : Composition n) :
    IsOneTwoComp (appendTwo c) ↔ IsOneTwoComp c := by
  simp only [isOneTwoComp_iff, appendTwo_blocks, List.mem_append, List.mem_singleton]
  exact ⟨fun h x hx ↦ h x (Or.inl hx), fun h x hx ↦ hx.elim (h x) (fun hx2 ↦ Or.inr hx2)⟩

/-- Computable finset $\mathcal{C}_n$ of all compositions of `n` consisting of `1`s and `2`s. -/
def compSetC : (n : ℕ) → Finset (Composition n)
  | 0 => {Composition.ones 0}
  | 1 => {Composition.single 1 Nat.one_pos}
  | n + 2 =>
    (compSetC (n + 1)).map (appendOneEmb (n + 1)) ∪ (compSetC n).map (appendTwoEmb n)

theorem compSetC_zero : compSetC 0 = {Composition.ones 0} := by rfl

theorem compSetC_one : compSetC 1 = {Composition.single 1 Nat.one_pos} := by rfl

theorem compSetC_add_two (n : ℕ) :
    compSetC (n + 2) =
      (compSetC (n + 1)).map (appendOneEmb (n + 1)) ∪ (compSetC n).map (appendTwoEmb n) := by rfl

/-- Membership in `compSetC n` characterizes `IsOneTwoComp`. -/
@[simp, grind =] theorem mem_compSetC {n : ℕ} {c : Composition n} :
    c ∈ compSetC n ↔ IsOneTwoComp c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [compSetC_zero, Finset.mem_singleton]
      have h0 : ∀ d : Composition 0, d = Composition.ones 0 := fun d ↦
        Composition.ext (by simp)
      simp [h0 c, isOneTwoComp_iff]
    · rw [compSetC_one, Finset.mem_singleton]
      have h1 : ∀ d : Composition 1, d = Composition.single 1 Nat.one_pos := fun d ↦ by
        rw [Composition.eq_single_iff_length Nat.one_pos]
        have hlen := d.length_le
        have hpos := d.length_pos_of_pos Nat.one_pos
        omega
      simp [h1 c, isOneTwoComp_iff]
    · rw [compSetC_add_two, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      constructor
      · rintro (⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩)
        · exact (isOneTwoComp_appendOne c₁).mpr ((ih (n + 1) (by omega)).mp hc₁)
        · exact (isOneTwoComp_appendTwo c₂).mpr ((ih n (by omega)).mp hc₂)
      · intro hc
        have hne : c.blocks ≠ [] := by rw [Ne, Composition.blocks_eq_nil]; omega
        let pref := c.blocks.dropLast
        let x := c.blocks.getLast hne
        have hsplit : pref ++ [x] = c.blocks := List.dropLast_append_getLast hne
        have hpref_sub : ∀ y ∈ pref, y ∈ c.blocks := fun y hy ↦ by
          rw [← hsplit]; exact List.mem_append_left _ hy
        have hpref_pos : ∀ {y}, y ∈ pref → 0 < y := fun hy ↦ c.blocks_pos (hpref_sub _ hy)
        have hpref_12 : ∀ y ∈ pref, y = 1 ∨ y = 2 := fun y hy ↦ hc y (hpref_sub _ hy)
        have hsum : pref.sum + x = n + 2 := by
          have := congrArg List.sum hsplit
          rw [List.sum_append, List.sum_cons, List.sum_nil, add_zero, c.blocks_sum] at this
          omega
        have hx_mem : x ∈ c.blocks := List.getLast_mem hne
        rcases hc x hx_mem with hx1 | hx2
        · refine Or.inl ⟨⟨pref, hpref_pos, by omega⟩, (ih (n + 1) (by omega)).mpr hpref_12, ?_⟩
          exact Composition.ext (by simpa [appendOne_blocks, hx1] using hsplit)
        · refine Or.inr ⟨⟨pref, hpref_pos, by omega⟩, (ih n (by omega)).mpr hpref_12, ?_⟩
          exact Composition.ext (by simpa [appendTwo_blocks, hx2] using hsplit)

/-- Disjointness of the two inductive branches generating `compSetC (n + 2)`. -/
theorem disjoint_compSetC_branches (n : ℕ) :
    Disjoint ((compSetC (n + 1)).map (appendOneEmb (n + 1)))
      ((compSetC n).map (appendTwoEmb n)) := by
  rw [Finset.disjoint_left]
  intro c h1 h2
  rcases Finset.mem_map.mp h1 with ⟨c₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨c₂, _, heq⟩
  exact appendOne_ne_appendTwo c₁ c₂ heq.symm

/-- `compSetC n` equals the filter of `Finset.univ : Finset (Composition n)` by `IsOneTwoComp`. -/
theorem compSetC_eq_filter_univ (n : ℕ) :
    compSetC n = Finset.univ.filter (@IsOneTwoComp n) := by
  ext c; simp

/-- Erratum to Lemma 4.1 (`\label{lemma:av9-comps}`): with `F(0) = 0, F(1) = 1` (`Nat.fib`),
`|𝒞_2| = 2 ≠ 1 = F(2)`. -/
theorem erratum_lemma_4_1 :
    (compSetC 2).card = 2 ∧ Nat.fib 2 = 1 ∧ (compSetC 2).card ≠ Nat.fib 2 := by
  decide

/-- Recurrence for the cardinality of `compSetC`. -/
theorem card_compSetC_add_two (n : ℕ) :
    (compSetC (n + 2)).card = (compSetC (n + 1)).card + (compSetC n).card := by
  rw [compSetC_add_two, Finset.card_union_of_disjoint (disjoint_compSetC_branches n),
    Finset.card_map, Finset.card_map]

/-- Enumeration of `compSetC n` for all `n : ℕ`: `|𝒞_n| = F(n + 1)`. -/
theorem card_compSetC_all (n : ℕ) : (compSetC n).card = Nat.fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · rw [card_compSetC_add_two, ih (n + 1) (by omega), ih n (by omega),
        Nat.fib_add_two (n := n + 1)]
      omega

/-- Sharp repair of Lemma 4.1: `|𝒞_n| = F(n + 1)` for all `n ≥ 1`. -/
theorem card_compSetC (n : ℕ) (_hn : 1 ≤ n) : (compSetC n).card = Nat.fib (n + 1) :=
  card_compSetC_all n

/-- Table 5 checks for $\mathcal{C}_n$ (`n = 1..4`). -/
theorem table5_compSetC_checks :
    (compSetC 1).card = 1 ∧
    (compSetC 2).card = 2 ∧
    (compSetC 3).card = 3 ∧
    (compSetC 4).card = 5 ∧
    (compSetC 1).image Composition.blocks = {[1]} ∧
    (compSetC 2).image Composition.blocks = {[1, 1], [2]} ∧
    (compSetC 3).image Composition.blocks = {[1, 1, 1], [2, 1], [1, 2]} ∧
    (compSetC 4).image Composition.blocks =
      {[1, 1, 1, 1], [1, 1, 2], [1, 2, 1], [2, 1, 1], [2, 2]} := by
  decide

/-! ### Marked compositions ($\mathcal{L}_n$) and Lemma 4.4 -/

/-- Computable finset $\mathcal{L}_n$ of marked compositions of `n` of `1`s and `2`s: pairs `⟨c, i⟩`
with `c ∈ 𝒞_n` and `c.blocks[i] = c.blocks[i + 1]`. -/
def markedComps (n : ℕ) : Finset (Σ c : Composition n, Fin (c.blocks.length - 1)) :=
  (compSetC n).sigma fun c ↦
    Finset.univ.filter fun i : Fin (c.blocks.length - 1) ↦
      c.blocks[i.val]'(by have := i.isLt; omega) =
        c.blocks[i.val + 1]'(by have := i.isLt; omega)

theorem markedComps_def (n : ℕ) :
    markedComps n =
      (compSetC n).sigma fun c ↦
        Finset.univ.filter fun i : Fin (c.blocks.length - 1) ↦
          c.blocks[i.val]'(by have := i.isLt; omega) =
            c.blocks[i.val + 1]'(by have := i.isLt; omega) := by rfl

@[simp, grind =] theorem mem_markedComps {n : ℕ}
    {m : Σ c : Composition n, Fin (c.blocks.length - 1)} :
    m ∈ markedComps n ↔
      IsOneTwoComp m.1 ∧
        m.1.blocks[m.2.val]'(by have := m.2.isLt; omega) =
          m.1.blocks[m.2.val + 1]'(by have := m.2.isLt; omega) := by
  rw [markedComps_def, Finset.mem_sigma, Finset.mem_filter, mem_compSetC]
  simp

/-- Extensionality helper for elements of `(c : Composition n) × Fin (c.blocks.length - 1)`. -/
theorem markedSigma_ext {n : ℕ} {c₁ c₂ : Composition n}
    {i₁ : Fin (c₁.blocks.length - 1)} {i₂ : Fin (c₂.blocks.length - 1)}
    (hc : c₁ = c₂) (hi : i₁.val = i₂.val) :
    (⟨c₁, i₁⟩ : Σ c : Composition n, Fin (c.blocks.length - 1)) = ⟨c₂, i₂⟩ := by
  subst hc
  exact congrArg (Sigma.mk c₁) (Fin.ext hi)

/-- Append an unmarked `1` to the right of a marked composition. -/
def markAppendOne {n : ℕ} (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    Σ c : Composition (n + 1), Fin (c.blocks.length - 1) :=
  ⟨appendOne m.1, ⟨m.2.val, by simp only [appendOne_length]; have := m.2.isLt; omega⟩⟩

theorem markAppendOne_def {n : ℕ} (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    markAppendOne m =
      ⟨appendOne m.1, ⟨m.2.val, by simp only [appendOne_length]; have := m.2.isLt; omega⟩⟩ :=
  by rfl

@[simp, grind =] theorem markAppendOne_fst {n : ℕ}
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    (markAppendOne m).1 = appendOne m.1 := by rfl

@[simp, grind =] theorem markAppendOne_snd_val {n : ℕ}
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    (markAppendOne m).2.val = m.2.val := by rfl

theorem markAppendOne_injective {n : ℕ} : Function.Injective (@markAppendOne n) :=
  fun m₁ m₂ h ↦ by
    have hf : appendOne m₁.1 = appendOne m₂.1 := congrArg Sigma.fst h
    have hc : m₁.1 = m₂.1 := appendOne_injective hf
    have hi : m₁.2.val = m₂.2.val := by
      have h1 := markAppendOne_snd_val m₁
      have h2 := markAppendOne_snd_val m₂
      have hv : (markAppendOne m₁).2.val = (markAppendOne m₂).2.val := by rw [h]
      omega
    exact markedSigma_ext hc hi

/-- Embedding appending an unmarked `1` to a marked composition. -/
def markAppendOneEmb (n : ℕ) :
    (Σ c : Composition n, Fin (c.blocks.length - 1)) ↪
      (Σ c : Composition (n + 1), Fin (c.blocks.length - 1)) where
  toFun := markAppendOne
  inj' := markAppendOne_injective

@[simp, grind =] theorem markAppendOneEmb_apply (n : ℕ)
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    markAppendOneEmb n m = markAppendOne m := by rfl

theorem mem_markedComps_markAppendOne {n : ℕ}
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    markAppendOne m ∈ markedComps (n + 1) ↔ m ∈ markedComps n := by
  simp only [mem_markedComps, markAppendOne_fst, markAppendOne_snd_val, isOneTwoComp_appendOne,
    appendOne_blocks]
  have h1 : m.2.val < m.1.blocks.length := by have := m.2.isLt; omega
  have h2 : m.2.val + 1 < m.1.blocks.length := by have := m.2.isLt; omega
  simp [List.getElem_append_left, h1, h2]

/-- Append an unmarked `2` to the right of a marked composition. -/
def markAppendTwo {n : ℕ} (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    Σ c : Composition (n + 2), Fin (c.blocks.length - 1) :=
  ⟨appendTwo m.1, ⟨m.2.val, by simp only [appendTwo_length]; have := m.2.isLt; omega⟩⟩

theorem markAppendTwo_def {n : ℕ} (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    markAppendTwo m =
      ⟨appendTwo m.1, ⟨m.2.val, by simp only [appendTwo_length]; have := m.2.isLt; omega⟩⟩ :=
  by rfl

@[simp, grind =] theorem markAppendTwo_fst {n : ℕ}
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    (markAppendTwo m).1 = appendTwo m.1 := by rfl

@[simp, grind =] theorem markAppendTwo_snd_val {n : ℕ}
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    (markAppendTwo m).2.val = m.2.val := by rfl

theorem markAppendTwo_injective {n : ℕ} : Function.Injective (@markAppendTwo n) :=
  fun m₁ m₂ h ↦ by
    have hf : appendTwo m₁.1 = appendTwo m₂.1 := congrArg Sigma.fst h
    have hc : m₁.1 = m₂.1 := appendTwo_injective hf
    have hi : m₁.2.val = m₂.2.val := by
      have h1 := markAppendTwo_snd_val m₁
      have h2 := markAppendTwo_snd_val m₂
      have hv : (markAppendTwo m₁).2.val = (markAppendTwo m₂).2.val := by rw [h]
      omega
    exact markedSigma_ext hc hi

/-- Embedding appending an unmarked `2` to a marked composition. -/
def markAppendTwoEmb (n : ℕ) :
    (Σ c : Composition n, Fin (c.blocks.length - 1)) ↪
      (Σ c : Composition (n + 2), Fin (c.blocks.length - 1)) where
  toFun := markAppendTwo
  inj' := markAppendTwo_injective

@[simp, grind =] theorem markAppendTwoEmb_apply (n : ℕ)
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    markAppendTwoEmb n m = markAppendTwo m := by rfl

theorem mem_markedComps_markAppendTwo {n : ℕ}
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) :
    markAppendTwo m ∈ markedComps (n + 2) ↔ m ∈ markedComps n := by
  simp only [mem_markedComps, markAppendTwo_fst, markAppendTwo_snd_val, isOneTwoComp_appendTwo,
    appendTwo_blocks]
  have h1 : m.2.val < m.1.blocks.length := by have := m.2.isLt; omega
  have h2 : m.2.val + 1 < m.1.blocks.length := by have := m.2.isLt; omega
  simp [List.getElem_append_left, h1, h2]

/-- Append a marked level $\overline{1+1}$ to the right of a composition `c`. -/
def markLevelOne {n : ℕ} (c : Composition n) :
    Σ c' : Composition (n + 2), Fin (c'.blocks.length - 1) :=
  ⟨appendOne (appendOne c), ⟨c.blocks.length, by simp only [appendOne_length]; omega⟩⟩

theorem markLevelOne_def {n : ℕ} (c : Composition n) :
    markLevelOne c =
      ⟨appendOne (appendOne c), ⟨c.blocks.length, by simp only [appendOne_length]; omega⟩⟩ :=
  by rfl

@[simp, grind =] theorem markLevelOne_fst {n : ℕ} (c : Composition n) :
    (markLevelOne c).1 = appendOne (appendOne c) := by rfl

@[simp, grind =] theorem markLevelOne_snd_val {n : ℕ} (c : Composition n) :
    (markLevelOne c).2.val = c.blocks.length := by rfl

theorem markLevelOne_injective {n : ℕ} : Function.Injective (@markLevelOne n) :=
  fun _ _ h ↦ appendOne_injective (appendOne_injective (congrArg Sigma.fst h))

/-- Embedding appending a marked level $\overline{1+1}$ to a composition. -/
def markLevelOneEmb (n : ℕ) :
    Composition n ↪ (Σ c' : Composition (n + 2), Fin (c'.blocks.length - 1)) where
  toFun := markLevelOne
  inj' := markLevelOne_injective

@[simp, grind =] theorem markLevelOneEmb_apply (n : ℕ) (c : Composition n) :
    markLevelOneEmb n c = markLevelOne c := by rfl

theorem mem_markedComps_markLevelOne {n : ℕ} (c : Composition n) :
    markLevelOne c ∈ markedComps (n + 2) ↔ c ∈ compSetC n := by
  simp only [mem_markedComps, mem_compSetC, markLevelOne_fst, markLevelOne_snd_val,
    isOneTwoComp_appendOne, appendOne_blocks, List.append_assoc]
  simp [List.getElem_append_right]

/-- Append a marked level $\overline{2+2}$ to the right of a composition `c`. -/
def markLevelTwo {n : ℕ} (c : Composition n) :
    Σ c' : Composition (n + 4), Fin (c'.blocks.length - 1) :=
  ⟨appendTwo (appendTwo c), ⟨c.blocks.length, by simp only [appendTwo_length]; omega⟩⟩

theorem markLevelTwo_def {n : ℕ} (c : Composition n) :
    markLevelTwo c =
      ⟨appendTwo (appendTwo c), ⟨c.blocks.length, by simp only [appendTwo_length]; omega⟩⟩ :=
  by rfl

@[simp, grind =] theorem markLevelTwo_fst {n : ℕ} (c : Composition n) :
    (markLevelTwo c).1 = appendTwo (appendTwo c) := by rfl

@[simp, grind =] theorem markLevelTwo_snd_val {n : ℕ} (c : Composition n) :
    (markLevelTwo c).2.val = c.blocks.length := by rfl

theorem markLevelTwo_injective {n : ℕ} : Function.Injective (@markLevelTwo n) :=
  fun _ _ h ↦ appendTwo_injective (appendTwo_injective (congrArg Sigma.fst h))

/-- Embedding appending a marked level $\overline{2+2}$ to a composition. -/
def markLevelTwoEmb (n : ℕ) :
    Composition n ↪ (Σ c' : Composition (n + 4), Fin (c'.blocks.length - 1)) where
  toFun := markLevelTwo
  inj' := markLevelTwo_injective

@[simp, grind =] theorem markLevelTwoEmb_apply (n : ℕ) (c : Composition n) :
    markLevelTwoEmb n c = markLevelTwo c := by rfl

theorem mem_markedComps_markLevelTwo {n : ℕ} (c : Composition n) :
    markLevelTwo c ∈ markedComps (n + 4) ↔ c ∈ compSetC n := by
  simp only [mem_markedComps, mem_compSetC, markLevelTwo_fst, markLevelTwo_snd_val,
    isOneTwoComp_appendTwo, appendTwo_blocks, List.append_assoc]
  simp [List.getElem_append_right]

/-- Marked compositions of `n` ending with an unmarked `1` (`A'_n` in Lemma 4.4). -/
def markedSetA (n : ℕ) : Finset (Σ c : Composition n, Fin (c.blocks.length - 1)) :=
  (markedComps n).filter fun m ↦
    m.2.val + 2 < m.1.blocks.length ∧ m.1.blocks.getLast? = some 1

/-- Marked compositions of `n` ending with an unmarked `2` (`B'_n` in Lemma 4.4). -/
def markedSetB (n : ℕ) : Finset (Σ c : Composition n, Fin (c.blocks.length - 1)) :=
  (markedComps n).filter fun m ↦
    m.2.val + 2 < m.1.blocks.length ∧ m.1.blocks.getLast? = some 2

/-- Marked compositions of `n` ending with $\overline{1+1}$ (`C'_n` in Lemma 4.4). -/
def markedSetC (n : ℕ) : Finset (Σ c : Composition n, Fin (c.blocks.length - 1)) :=
  (markedComps n).filter fun m ↦
    m.2.val + 2 = m.1.blocks.length ∧ m.1.blocks.getLast? = some 1

/-- Marked compositions of `n` ending with $\overline{2+2}$ (`D'_n` in Lemma 4.4). -/
def markedSetD (n : ℕ) : Finset (Σ c : Composition n, Fin (c.blocks.length - 1)) :=
  (markedComps n).filter fun m ↦
    m.2.val + 2 = m.1.blocks.length ∧ m.1.blocks.getLast? = some 2

theorem markedSetA_def (n : ℕ) :
    markedSetA n = (markedComps n).filter fun m ↦
      m.2.val + 2 < m.1.blocks.length ∧ m.1.blocks.getLast? = some 1 := by rfl

theorem markedSetB_def (n : ℕ) :
    markedSetB n = (markedComps n).filter fun m ↦
      m.2.val + 2 < m.1.blocks.length ∧ m.1.blocks.getLast? = some 2 := by rfl

theorem markedSetC_def (n : ℕ) :
    markedSetC n = (markedComps n).filter fun m ↦
      m.2.val + 2 = m.1.blocks.length ∧ m.1.blocks.getLast? = some 1 := by rfl

theorem markedSetD_def (n : ℕ) :
    markedSetD n = (markedComps n).filter fun m ↦
      m.2.val + 2 = m.1.blocks.length ∧ m.1.blocks.getLast? = some 2 := by rfl

@[simp, grind =] theorem mem_markedSetA {n : ℕ}
    {m : Σ c : Composition n, Fin (c.blocks.length - 1)} :
    m ∈ markedSetA n ↔
      m ∈ markedComps n ∧ m.2.val + 2 < m.1.blocks.length ∧ m.1.blocks.getLast? = some 1 := by
  rw [markedSetA_def, Finset.mem_filter]

@[simp, grind =] theorem mem_markedSetB {n : ℕ}
    {m : Σ c : Composition n, Fin (c.blocks.length - 1)} :
    m ∈ markedSetB n ↔
      m ∈ markedComps n ∧ m.2.val + 2 < m.1.blocks.length ∧ m.1.blocks.getLast? = some 2 := by
  rw [markedSetB_def, Finset.mem_filter]

@[simp, grind =] theorem mem_markedSetC {n : ℕ}
    {m : Σ c : Composition n, Fin (c.blocks.length - 1)} :
    m ∈ markedSetC n ↔
      m ∈ markedComps n ∧ m.2.val + 2 = m.1.blocks.length ∧ m.1.blocks.getLast? = some 1 := by
  rw [markedSetC_def, Finset.mem_filter]

@[simp, grind =] theorem mem_markedSetD {n : ℕ}
    {m : Σ c : Composition n, Fin (c.blocks.length - 1)} :
    m ∈ markedSetD n ↔
      m ∈ markedComps n ∧ m.2.val + 2 = m.1.blocks.length ∧ m.1.blocks.getLast? = some 2 := by
  rw [markedSetD_def, Finset.mem_filter]

private lemma markedComps_split_last {n : ℕ}
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) (hm : m ∈ markedComps n) :
    ∃ (pref : List ℕ) (x : ℕ),
      m.1.blocks = pref ++ [x] ∧ (∀ y ∈ pref, 0 < y) ∧ pref.sum + x = n ∧ (x = 1 ∨ x = 2) := by
  obtain ⟨hc, _⟩ := mem_markedComps.mp hm
  have hne : m.1.blocks ≠ [] := by have := m.2.isLt; intro he; simp [he] at this
  refine ⟨m.1.blocks.dropLast, m.1.blocks.getLast hne, (List.dropLast_append_getLast hne).symm,
    fun y hy ↦ m.1.blocks_pos (by
      rw [← List.dropLast_append_getLast hne]; exact List.mem_append_left _ hy),
    ?_, hc _ (List.getLast_mem hne)⟩
  have := congrArg List.sum (List.dropLast_append_getLast hne)
  simpa [m.1.blocks_sum] using this

private lemma markedComps_split_last_two {n : ℕ}
    (m : Σ c : Composition n, Fin (c.blocks.length - 1)) (hm : m ∈ markedComps n)
    (hlast : m.2.val + 2 = m.1.blocks.length) :
    ∃ (pref : List ℕ) (x : ℕ),
      m.1.blocks = pref ++ [x, x] ∧ (∀ y ∈ pref, 0 < y) ∧ pref.sum + 2 * x = n ∧
        (x = 1 ∨ x = 2) := by
  obtain ⟨hc, hblk⟩ := mem_markedComps.mp hm
  have hlen : 2 ≤ m.1.blocks.length := by omega
  have hne1 : m.1.blocks ≠ [] := by intro h; simp [h] at hlen
  let b1 := m.1.blocks.dropLast
  let x := m.1.blocks.getLast hne1
  have hs1 : b1 ++ [x] = m.1.blocks := List.dropLast_append_getLast hne1
  have hb1_len : b1.length + 1 = m.1.blocks.length := by
    have := congrArg List.length hs1; simpa using this
  have hne2 : b1 ≠ [] := by intro h; simp [h] at hb1_len; omega
  let pref := b1.dropLast
  let y := b1.getLast hne2
  have hs2 : pref ++ [y] = b1 := List.dropLast_append_getLast hne2
  have hsplit : pref ++ [y, x] = m.1.blocks := by
    have htmp : (pref ++ [y]) ++ [x] = m.1.blocks := (congrArg (· ++ [x]) hs2).trans hs1
    rwa [List.append_assoc] at htmp
  have hpref_len : pref.length = m.2.val := by
    have := congrArg List.length hsplit; simp only [List.length_append, List.length_cons,
      List.length_nil] at this; omega
  have hy_eq : y = x := by
    have hy' : m.1.blocks[m.2.val]'(by omega) = y := by
      simp [← hsplit, List.getElem_append_right, hpref_len]
    have hx' : m.1.blocks[m.2.val + 1]'(by omega) = x := by
      simp [← hsplit, List.getElem_append_right, hpref_len]
    rw [← hy', ← hx', hblk]
  rw [hy_eq] at hsplit
  refine ⟨pref, x, hsplit.symm, fun z hz ↦ m.1.blocks_pos (by
    rw [← hsplit]; exact List.mem_append_left _ hz), ?_, hc x (List.getLast_mem hne1)⟩
  have hsum := congrArg List.sum hsplit
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, m.1.blocks_sum] at hsum
  omega

/-- Every `m ∈ markedSetA (n + 1)` is `markAppendOne` of a unique `m' ∈ markedComps n`. -/
theorem markedSetA_eq_map (n : ℕ) :
    markedSetA (n + 1) = (markedComps n).map (markAppendOneEmb n) := by
  ext m
  rw [mem_markedSetA, Finset.mem_map]
  constructor
  · rintro ⟨hm, hlt, hlast⟩
    obtain ⟨pref, x, hblks, hpos, hsum, _⟩ := markedComps_split_last m hm
    have hx : x = 1 := by
      have : m.1.blocks.getLast? = some x := by simp [hblks]
      rw [hlast] at this; exact Option.some.inj this.symm
    subst hx
    let c' : Composition n := ⟨pref, fun hy ↦ hpos _ hy, by omega⟩
    have hc' : m.1 = appendOne c' := Composition.ext (by simp [c', appendOne_blocks, hblks])
    have hi_lt : m.2.val < c'.blocks.length - 1 := by
      have := congrArg List.length hblks; simp only [List.length_append, List.length_cons,
        List.length_nil] at this; simp only [c']; omega
    let m' : Σ c : Composition n, Fin (c.blocks.length - 1) := ⟨c', ⟨m.2.val, hi_lt⟩⟩
    have hm_eq : markAppendOne m' = m := markedSigma_ext hc'.symm rfl
    refine ⟨m', ?_, by simp [hm_eq]⟩
    exact (mem_markedComps_markAppendOne m').mp (hm_eq.symm ▸ hm)
  · rintro ⟨m', hm', rfl⟩
    refine ⟨(mem_markedComps_markAppendOne m').mpr hm', ?_, ?_⟩
    · have h1 : (markAppendOneEmb n m').2.val = m'.2.val := rfl
      have h2 : (markAppendOneEmb n m').1.blocks.length = m'.1.blocks.length + 1 :=
        appendOne_length m'.1
      have hlen := m'.2.isLt
      omega
    · simp [markAppendOneEmb_apply, appendOne_blocks]

/-- Every `m ∈ markedSetB (n + 2)` is `markAppendTwo` of a unique `m' ∈ markedComps n`. -/
theorem markedSetB_eq_map (n : ℕ) :
    markedSetB (n + 2) = (markedComps n).map (markAppendTwoEmb n) := by
  ext m
  rw [mem_markedSetB, Finset.mem_map]
  constructor
  · rintro ⟨hm, hlt, hlast⟩
    obtain ⟨pref, x, hblks, hpos, hsum, _⟩ := markedComps_split_last m hm
    have hx : x = 2 := by
      have : m.1.blocks.getLast? = some x := by simp [hblks]
      rw [hlast] at this; exact Option.some.inj this.symm
    subst hx
    let c' : Composition n := ⟨pref, fun hy ↦ hpos _ hy, by omega⟩
    have hc' : m.1 = appendTwo c' := Composition.ext (by simp [c', appendTwo_blocks, hblks])
    have hi_lt : m.2.val < c'.blocks.length - 1 := by
      have := congrArg List.length hblks; simp only [List.length_append, List.length_cons,
        List.length_nil] at this; simp only [c']; omega
    let m' : Σ c : Composition n, Fin (c.blocks.length - 1) := ⟨c', ⟨m.2.val, hi_lt⟩⟩
    have hm_eq : markAppendTwo m' = m := markedSigma_ext hc'.symm rfl
    refine ⟨m', ?_, by simp [hm_eq]⟩
    exact (mem_markedComps_markAppendTwo m').mp (hm_eq.symm ▸ hm)
  · rintro ⟨m', hm', rfl⟩
    refine ⟨(mem_markedComps_markAppendTwo m').mpr hm', ?_, ?_⟩
    · have h1 : (markAppendTwoEmb n m').2.val = m'.2.val := rfl
      have h2 : (markAppendTwoEmb n m').1.blocks.length = m'.1.blocks.length + 1 :=
        appendTwo_length m'.1
      have hlen := m'.2.isLt
      omega
    · simp [markAppendTwoEmb_apply, appendTwo_blocks]

/-- Every `m ∈ markedSetC (n + 2)` is `markLevelOne` of a unique `c ∈ compSetC n`. -/
theorem markedSetC_eq_map (n : ℕ) :
    markedSetC (n + 2) = (compSetC n).map (markLevelOneEmb n) := by
  ext m
  rw [mem_markedSetC, Finset.mem_map]
  constructor
  · rintro ⟨hm, heq, hlast⟩
    obtain ⟨pref, x, hblks, hpos, hsum, _⟩ := markedComps_split_last_two m hm heq
    have hx : x = 1 := by
      have : m.1.blocks.getLast? = some x := by simp [hblks]
      rw [hlast] at this; exact Option.some.inj this.symm
    subst hx
    let c : Composition n := ⟨pref, fun hy ↦ hpos _ hy, by omega⟩
    have hc_eq : m.1 = appendOne (appendOne c) := Composition.ext (by
      simp only [appendOne_blocks, List.append_assoc, List.cons_append, List.nil_append, c]
      exact hblks)
    have hpref_len : c.blocks.length = m.2.val := by
      have := congrArg List.length hblks; simp only [List.length_append, List.length_cons,
        List.length_nil] at this; simp only [c]; omega
    have hm_eq : markLevelOne c = m := markedSigma_ext hc_eq.symm hpref_len
    refine ⟨c, ?_, by simp [hm_eq]⟩
    exact (mem_markedComps_markLevelOne c).mp (hm_eq.symm ▸ hm)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(mem_markedComps_markLevelOne c).mpr hc, ?_, ?_⟩
    · have h1 : (markLevelOneEmb n c).2.val = c.blocks.length := rfl
      have h2 : (markLevelOneEmb n c).1.blocks.length = c.blocks.length + 2 := by
        change (appendOne (appendOne c)).blocks.length = c.blocks.length + 2
        simp
      omega
    · simp [markLevelOneEmb_apply, appendOne_blocks]

/-- Every `m ∈ markedSetD (n + 4)` is `markLevelTwo` of a unique `c ∈ compSetC n`. -/
theorem markedSetD_eq_map (n : ℕ) :
    markedSetD (n + 4) = (compSetC n).map (markLevelTwoEmb n) := by
  ext m
  rw [mem_markedSetD, Finset.mem_map]
  constructor
  · rintro ⟨hm, heq, hlast⟩
    obtain ⟨pref, x, hblks, hpos, hsum, _⟩ := markedComps_split_last_two m hm heq
    have hx : x = 2 := by
      have : m.1.blocks.getLast? = some x := by simp [hblks]
      rw [hlast] at this; exact Option.some.inj this.symm
    subst hx
    let c : Composition n := ⟨pref, fun hy ↦ hpos _ hy, by omega⟩
    have hc_eq : m.1 = appendTwo (appendTwo c) := Composition.ext (by
      simp only [appendTwo_blocks, List.append_assoc, List.cons_append, List.nil_append, c]
      exact hblks)
    have hpref_len : c.blocks.length = m.2.val := by
      have := congrArg List.length hblks; simp only [List.length_append, List.length_cons,
        List.length_nil] at this; simp only [c]; omega
    have hm_eq : markLevelTwo c = m := markedSigma_ext hc_eq.symm hpref_len
    refine ⟨c, ?_, by simp [hm_eq]⟩
    exact (mem_markedComps_markLevelTwo c).mp (hm_eq.symm ▸ hm)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(mem_markedComps_markLevelTwo c).mpr hc, ?_, ?_⟩
    · have h1 : (markLevelTwoEmb n c).2.val = c.blocks.length := rfl
      have h2 : (markLevelTwoEmb n c).1.blocks.length = c.blocks.length + 2 := by
        change (appendTwo (appendTwo c)).blocks.length = c.blocks.length + 2
        simp
      omega
    · simp [markLevelTwoEmb_apply, appendTwo_blocks]

/-- For `n = 3`, `markedSetD 3` is empty since a composition of `3` cannot contain `2 + 2`. -/
theorem markedSetD_three : markedSetD 3 = ∅ := by decide

/-- For `n ≤ 2`, `markedSetB n` and `markedSetD n` are empty. -/
theorem markedSet_small_empty :
    markedComps 0 = ∅ ∧ markedComps 1 = ∅ ∧ markedSetA 2 = ∅ ∧
      markedSetB 2 = ∅ ∧ markedSetB 3 = ∅ ∧ markedSetD 2 = ∅ := by
  decide

/-- Pairwise disjointness and exhaustion of the four-way partition
$\mathcal{L}_n = A'_n \sqcup B'_n \sqcup C'_n \sqcup D'_n$ (Lemma 4.4). -/
theorem markedComps_partition (n : ℕ) :
    markedComps n = markedSetA n ∪ markedSetB n ∪ markedSetC n ∪ markedSetD n ∧
      Disjoint (markedSetA n) (markedSetB n) ∧
      Disjoint (markedSetA n) (markedSetC n) ∧
      Disjoint (markedSetA n) (markedSetD n) ∧
      Disjoint (markedSetB n) (markedSetC n) ∧
      Disjoint (markedSetB n) (markedSetD n) ∧
      Disjoint (markedSetC n) (markedSetD n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m
    simp only [Finset.mem_union, mem_markedSetA, mem_markedSetB, mem_markedSetC, mem_markedSetD]
    constructor
    · intro hm
      obtain ⟨pref, x, hblks, _, _, hx⟩ := markedComps_split_last m hm
      have hlast : m.1.blocks.getLast? = some x := by simp [hblks]
      have hle : m.2.val + 2 ≤ m.1.blocks.length := by have := m.2.isLt; omega
      rcases lt_or_eq_of_le hle with hlt | heq <;> rcases hx with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl ⟨hm, hlt, hlast⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hm, hlt, hlast⟩))
      · exact Or.inl (Or.inr ⟨hm, heq, hlast⟩)
      · exact Or.inr ⟨hm, heq, hlast⟩
    · rintro (((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
  all_goals
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [mem_markedSetA, mem_markedSetB, mem_markedSetC, mem_markedSetD] at h1 h2
    rcases h1 with ⟨_, h1a, h1b⟩
    rcases h2 with ⟨_, h2a, h2b⟩
    (rw [h1b] at h2b; injection h2b); omega

/-- Cardinality of `markedComps n` as the sum of the four parts `A'_n..D'_n`. -/
theorem card_markedComps_eq_sum_parts (n : ℕ) :
    (markedComps n).card =
      (markedSetA n).card + (markedSetB n).card + (markedSetC n).card + (markedSetD n).card := by
  obtain ⟨hunion, hAB, hAC, hAD, hBC, hBD, hCD⟩ := markedComps_partition n
  rw [hunion]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)]
  rw [Finset.card_union_of_disjoint hAB]

/-- Lemma 4.4 (`\label{lemma:av9-levels}`): `|ℒ_n| = (n - 1) * F(n - 1)` for all `n : ℕ`. -/
theorem card_markedComps_all (n : ℕ) : (markedComps n).card = (n - 1) * Nat.fib (n - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · rw [card_markedComps_eq_sum_parts (k + 4),
        markedSetA_eq_map (k + 3), Finset.card_map,
        markedSetB_eq_map (k + 2), Finset.card_map,
        markedSetC_eq_map (k + 2), Finset.card_map,
        markedSetD_eq_map k, Finset.card_map,
        ih (k + 3) (by omega), ih (k + 2) (by omega),
        card_compSetC_all (k + 2), card_compSetC_all k,
        show k + 1 + 1 + 1 + 1 - 1 = k + 3 by omega,
        show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
        show k + 2 + 1 = k + 3 by omega, show k + 1 + 1 + 1 = k + 3 by omega,
        Nat.fib_add_two (n := k + 1)]
      ring

/-- Lemma 4.4 (`\label{lemma:av9-levels}`): `|ℒ_n| = (n - 1) * F(n - 1)` for all `n ≥ 1`. -/
theorem card_markedComps (n : ℕ) (_hn : 1 ≤ n) :
    (markedComps n).card = (n - 1) * Nat.fib (n - 1) :=
  card_markedComps_all n

/-- Table 5 checks for $\mathcal{L}_n$ (`n = 1..4`: sizes `0, 1, 2, 6`). -/
theorem table5_markedComps_checks :
    (markedComps 1).card = 0 ∧
    (markedComps 2).card = 1 ∧
    (markedComps 3).card = 2 ∧
    (markedComps 4).card = 6 ∧
    (markedComps 2).image (fun m ↦ (m.1.blocks, m.2.val)) = {([1, 1], 0)} ∧
    (markedComps 3).image (fun m ↦ (m.1.blocks, m.2.val)) = {([1, 1, 1], 0), ([1, 1, 1], 1)} ∧
    (markedComps 4).image (fun m ↦ (m.1.blocks, m.2.val)) =
      {([1, 1, 1, 1], 0), ([1, 1, 1, 1], 1), ([1, 1, 1, 1], 2),
       ([1, 1, 2], 0), ([2, 1, 1], 1), ([2, 2], 0)} := by
  decide

/-- Table `table:av9-seqs-levels` general formulas for `n ≥ 1`: marked compositions of `n + 1`
with last summand unmarked vs. last two terms marked. -/
theorem table_seqs_levels_formulas (n : ℕ) (hn : 1 ≤ n) :
    (markedSetA (n + 1) ∪ markedSetB (n + 1)).card =
      (n - 1) * Nat.fib (n - 1) + (n - 2) * Nat.fib (n - 2) ∧
    (markedSetC (n + 1) ∪ markedSetD (n + 1)).card = Nat.fib (n - 2) + Nat.fib n := by
  obtain ⟨_, _, _, _, _, _, hCD⟩ := markedComps_partition (n + 1)
  have hAB : Disjoint (markedSetA (n + 1)) (markedSetB (n + 1)) :=
    (markedComps_partition (n + 1)).2.1
  rw [Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hCD]
  rcases n with _ | _ | _ | m
  · omega
  · decide
  · decide
  · rw [markedSetA_eq_map (m + 3), Finset.card_map,
      markedSetB_eq_map (m + 2), Finset.card_map,
      markedSetC_eq_map (m + 2), Finset.card_map,
      markedSetD_eq_map m, Finset.card_map,
      card_markedComps_all (m + 3), card_markedComps_all (m + 2),
      card_compSetC_all (m + 2), card_compSetC_all m,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 2 - 1 = m + 1 by omega, show m + 1 + 1 = m + 2 by omega,
      show m + 2 + 1 = m + 3 by omega]
    omega

end Papers.arxiv_2101_12061
