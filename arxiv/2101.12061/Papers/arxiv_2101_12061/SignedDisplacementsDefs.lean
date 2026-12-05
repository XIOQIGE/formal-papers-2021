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

public import PaperLib.Combinatorics.PermutationPattern.PartiallyOrderedPattern
public import PaperLib.Combinatorics.PermutationPattern.Simple
import PaperLib.Combinatorics.PermutationPattern.Inflation

/-!
# Partial Sums of Signed Displacements and Avoidance of $R_k$: Analysis of $Av_n(R_4)$

Formalization of the first half of Section 5 (`\label{chap:av10}`) of Yap, Wehlau, and Zaguia,
*Permutations Avoiding Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`), developed under
standard Lean axioms:

- **Partially ordered patterns $R_k$ (`Rk.tikz`, `Av10.tikz`)**: `popRk`, `popR2`, `popR3`,
  `popR4`, avoidance equivalences (`avoidsPOP_popRk_iff`, `avoidsPOP_popR2_iff`,
  `avoidsPOP_popR3_iff`, `avoidsPOP_popR4_iff`), and direct-sum closure
  (`avoidsPOP_popR4_directSum_iff`).
- **Subsection 5.1 (Theorem 5.1 `\label{thm:av10-an}` and Corollary 5.2 `\label{cor:av10-an}`)**:
  classification of simple `R_4`-avoiders (`isSimplePerm_avoidsPOP_popR4_iff`), sum decomposability
  for `n ≥ 5` (`isSumDecomposable_of_avoids_popR4`), left sum-indecomposable factor classification
  (`isSumIndecomposable_avoidsPOP_popR4_iff`, `left_factor_of_avoids_popR4`), and exact recurrence
  enumeration (`card_avoids_popR4_le_three`, `card_avoids_popR4_four`, `card_avoids_popR4_rec`).
- **Subsection 5.2 definitions, figures, and Lemma 5.3 (`\label{lemma:av10-0}`)**: signed
  displacements (`signedDisp`), partial sums (`partialSignedDisp`), conforming permutations
  (`IsConformingPerm`, `conformingSet`), figure witnesses (`fig_conforming_perm3142`,
  `fig_nonconforming_perm4132`), nonnegativity and zero characterization
  (`partialSignedDisp_nonneg`, `partialSignedDisp_eq_zero_iff`).

See `SignedDisplacementsBij` for Theorem 5.4, Corollary 5.5, and the Subsection 5.3 bijection.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### 1. Partially ordered patterns $R_k$, $R_2$, $R_3$, and $R_4$ -/

/-- The partially ordered pattern $R_k$ of size `k ≥ 2` with the single order relation requiring the
first position (`0`) to exceed the last position (`k - 1`) in value. -/
def popRk (k : ℕ) (hk : 2 ≤ k) : PartiallyOrderedPattern where
  size := k
  size_pos := Nat.lt_of_lt_of_le (by decide) hk
  lt i j := i.val = k - 1 ∧ j.val = 0
  irrefl := ⟨fun _ h ↦ by have := h.1; have := h.2; omega⟩
  trans := ⟨fun _ _ _ h1 h2 ↦ by have := h1.2; have := h2.1; omega⟩

theorem popRk_def (k : ℕ) (hk : 2 ≤ k) :
    popRk k hk =
      { size := k
        size_pos := Nat.lt_of_lt_of_le (by decide) hk
        lt := fun i j ↦ i.val = k - 1 ∧ j.val = 0
        irrefl := ⟨fun _ h ↦ by have := h.1; have := h.2; omega⟩
        trans := ⟨fun _ _ _ h1 h2 ↦ by have := h1.2; have := h2.1; omega⟩ } := by rfl

@[simp, grind =]
theorem size_popRk (k : ℕ) (hk : 2 ≤ k) : (popRk k hk).size = k := by rfl

@[simp, grind =]
theorem lt_popRk_iff (k : ℕ) (hk : 2 ≤ k) (i j : Fin (popRk k hk).size) :
    (popRk k hk).lt i j ↔ i.val = k - 1 ∧ j.val = 0 := by rfl

/-- The partially ordered pattern $R_2 = 21$. -/
def popR2 : PartiallyOrderedPattern := popRk 2 (by decide)

/-- The partially ordered pattern $R_3$ (`0 > 2` in 0-indexed positions `0, 1, 2`). -/
def popR3 : PartiallyOrderedPattern := popRk 3 (by decide)

/-- The partially ordered pattern $R_4$ (`0 > 3` in 0-indexed positions `0, 1, 2, 3`). -/
def popR4 : PartiallyOrderedPattern := popRk 4 (by decide)

theorem popR2_def : popR2 = popRk 2 (by decide) := by rfl
theorem popR3_def : popR3 = popRk 3 (by decide) := by rfl
theorem popR4_def : popR4 = popRk 4 (by decide) := by rfl

@[simp, grind =] theorem size_popR2 : popR2.size = 2 := by rfl
@[simp, grind =] theorem size_popR3 : popR3.size = 3 := by rfl
@[simp, grind =] theorem size_popR4 : popR4.size = 4 := by rfl

@[simp, grind =]
theorem lt_popR2_iff (i j : Fin popR2.size) : popR2.lt i j ↔ i.val = 1 ∧ j.val = 0 := by rfl

@[simp, grind =]
theorem lt_popR3_iff (i j : Fin popR3.size) : popR3.lt i j ↔ i.val = 2 ∧ j.val = 0 := by rfl

@[simp, grind =]
theorem lt_popR4_iff (i j : Fin popR4.size) : popR4.lt i j ↔ i.val = 3 ∧ j.val = 0 := by rfl

/-- $R_3$ coincides with the canonical POP `PatternPerm.popThreeLastLtFirst`. -/
theorem popR3_eq_popThreeLastLtFirst : popR3 = popThreeLastLtFirst :=
  PartiallyOrderedPattern.ext rfl fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide

/-- A permutation `π` avoids `popRk k hk` iff whenever two positions are separated by at least
`k - 1` steps (`i.val + (k - 1) ≤ j.val`), their values increase (`π.perm i < π.perm j`). -/
theorem avoidsPOP_popRk_iff (k : ℕ) (hk : 2 ≤ k) (π : PatternPerm) :
    π.AvoidsPOP (popRk k hk) ↔
      ∀ i j : Fin π.size, i.val + (k - 1) ≤ j.val → π.perm i < π.perm j := by
  rw [avoidsPOP_iff, containsPOP_iff]
  constructor
  · intro hnot i j hij
    by_contra hge
    have hne : i ≠ j := fun h ↦ by subst h; omega
    have hlt : π.perm j < π.perm i := lt_of_le_of_ne (not_lt.mp hge) (π.perm.injective.ne hne.symm)
    let fFun : Fin (popRk k hk).size → Fin π.size := fun r ↦
      if hr : r.val < k - 1 then ⟨i.val + r.val, by omega⟩ else j
    have hfMono : StrictMono fFun := by
      intro a b hab
      dsimp only [fFun]
      have ha_lt : a.val < k := a.isLt
      have hb_lt : b.val < k := b.isLt
      have hab_lt : a.val < b.val := hab
      split_ifs with ha hb hb
      · exact Fin.lt_def.mpr (by dsimp; omega)
      · exact Fin.lt_def.mpr (by dsimp; omega)
      · omega
      · omega
    refine hnot ⟨OrderEmbedding.ofStrictMono fFun hfMono, fun a b hab ↦ ?_⟩
    rcases (lt_popRk_iff k hk a b).mp hab with ⟨ha, hb⟩
    have ha' : ¬ a.val < k - 1 := by omega
    have hb' : b.val < k - 1 := by omega
    change π.perm (fFun a) < π.perm (fFun b)
    dsimp only [fFun]
    rw [dite_eq_right_of_eq_false (eq_false ha'), dite_eq_left_of_eq_true (eq_true hb')]
    simpa [hb] using hlt
  · rintro hall ⟨f, hf⟩
    let i0 : Fin (popRk k hk).size := ⟨0, by simp; omega⟩
    let ilast : Fin (popRk k hk).size := ⟨k - 1, by simp; omega⟩
    have hlt : (popRk k hk).lt ilast i0 := (lt_popRk_iff k hk ilast i0).mpr ⟨rfl, rfl⟩
    have hperm := hf ilast i0 hlt
    have hsub : ∀ m (hm : m < (popRk k hk).size),
        (f i0).val + m ≤ (f ⟨m, hm⟩).val := by
      intro m
      induction m with
      | zero =>
        intro hm
        have : (⟨0, hm⟩ : Fin (popRk k hk).size) = i0 := Fin.ext rfl
        rw [this]; omega
      | succ m ihm =>
        intro hm
        have hstep : (f ⟨m, Nat.lt_of_succ_lt hm⟩).val < (f ⟨m + 1, hm⟩).val :=
          f.strictMono (Fin.lt_def.mpr (by dsimp; omega))
        have h1 := ihm (Nat.lt_of_succ_lt hm)
        omega
    have hdiff : (f i0).val + (k - 1) ≤ (f ilast).val := hsub (k - 1) ilast.isLt
    exact absurd (hall (f i0) (f ilast) hdiff) (not_lt_of_gt hperm)

/-- A permutation avoids $R_2$ iff it is the increasing identity permutation. -/
theorem avoidsPOP_popR2_iff (π : PatternPerm) :
    π.AvoidsPOP popR2 ↔ π = increasingPerm π.size π.size_pos := by
  rw [popR2_def, avoidsPOP_popRk_iff]
  constructor
  · intro h
    have hsm : StrictMono π.perm := fun i j hij ↦ h i j (by simpa using hij)
    refine eq_of_size_eq rfl fun i ↦ ?_
    change (π.perm i).val = i.val
    rw [congrFun hsm.eq_id i]; rfl
  · rintro heq i j hij
    obtain ⟨hsz, hval⟩ := ext_iff.mp heq
    have hi := hval i
    have hj := hval j
    simp only [perm_increasingPerm, Equiv.Perm.one_apply, Fin.val_cast] at hi hj
    rw [Fin.lt_def, hi, hj]; omega

/-- A permutation avoids $R_3$ iff `i < j < m` implies `π.perm i < π.perm m`. -/
theorem avoidsPOP_popR3_iff (π : PatternPerm) :
    π.AvoidsPOP popR3 ↔ ∀ i j m : Fin π.size, i < j → j < m → π.perm i < π.perm m := by
  rw [popR3_def, avoidsPOP_popRk_iff]
  refine ⟨fun h i j m hij hjm ↦
      h i m (by have := Fin.lt_def.mp hij; have := Fin.lt_def.mp hjm; omega),
    fun h i m him ↦ ?_⟩
  have hj_lt : i.val + 1 < π.size := by have := m.isLt; omega
  exact h i ⟨i.val + 1, hj_lt⟩ m
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))

/-- Avoidance of $R_3$ coincides with avoidance of `PatternPerm.popThreeLastLtFirst`. -/
theorem avoidsPOP_popR3_iff_popThreeLastLtFirst (π : PatternPerm) :
    π.AvoidsPOP popR3 ↔ π.AvoidsPOP popThreeLastLtFirst := by
  rw [popR3_eq_popThreeLastLtFirst]

/-- A permutation `π` avoids $R_4$ iff `i.val + 3 ≤ j.val` implies `π.perm i < π.perm j`. -/
theorem avoidsPOP_popR4_iff (π : PatternPerm) :
    π.AvoidsPOP popR4 ↔ ∀ i j : Fin π.size, i.val + 3 ≤ j.val → π.perm i < π.perm j :=
  avoidsPOP_popRk_iff 4 (by decide) π

/-- Four-index characterization of avoiding $R_4$: `i < j < m < r` implies `π.perm i < π.perm r`. -/
theorem avoidsPOP_popR4_iff_quad (π : PatternPerm) :
    π.AvoidsPOP popR4 ↔
      ∀ i j m r : Fin π.size, i < j → j < m → m < r → π.perm i < π.perm r := by
  rw [avoidsPOP_popR4_iff]
  refine ⟨fun h i j m r hij hjm hmr ↦ h i r (by
      have := Fin.lt_def.mp hij; have := Fin.lt_def.mp hjm; have := Fin.lt_def.mp hmr; omega),
    fun h i r hir ↦ ?_⟩
  have hj_lt : i.val + 1 < π.size := by have := r.isLt; omega
  have hm_lt : i.val + 2 < π.size := by have := r.isLt; omega
  exact h i ⟨i.val + 1, hj_lt⟩ ⟨i.val + 2, hm_lt⟩ r
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
    (Fin.lt_def.mpr (by dsimp; omega))

/-- Direct sum preserves and reflects avoidance of $R_4$. -/
theorem avoidsPOP_popR4_directSum_iff (α β : PatternPerm) :
    (α.directSum β).AvoidsPOP popR4 ↔ α.AvoidsPOP popR4 ∧ β.AvoidsPOP popR4 :=
  avoidsPOP_directSum_iff_of_last_lt_first
    ((lt_popR4_iff ⟨3, by simp⟩ ⟨0, by simp⟩).mpr ⟨rfl, rfl⟩) α β

/-! ### 2. Subsection 5.1: Analyzing $Av_n(R_4)$ -/

private lemma sumDecomposable_of_isSimplePerm_avoids_popR4_of_five_le {π : PatternPerm}
    (hsimp : π.IsSimplePerm) (hR4 : π.AvoidsPOP popR4) (h5 : 5 ≤ π.size) :
    π.IsSumReducible := by
  have h312 : perm312 ≤ π := hsimp.perm312_le (by omega)
  rcases (perm312_le_iff π).mp h312 with ⟨p, q, r, hpq, hqr, hqr_v, hrp_v⟩
  have hR4' := (avoidsPOP_popR4_iff π).mp hR4
  have hpr_lt : r.val < p.val + 3 := by
    by_contra hge
    exact absurd (hR4' p r (not_lt.mp hge)) (not_lt_of_gt hrp_v)
  have hp_lt : p.val < q.val := hpq
  have hq_lt : q.val < r.val := hqr
  have hq_eq : q.val = p.val + 1 := by omega
  have hr_eq : r.val = p.val + 2 := by omega
  by_cases hr1 : r.val + 1 < π.size
  · refine (isSumReducible_iff π).mpr
      ⟨r.val + 1, by omega, hr1, fun u v hu hv ↦ ?_⟩
    rcases (by omega : u.val ≤ p.val ∨ u.val = q.val ∨ u.val = r.val) with hup | huq | hur
    · exact hR4' u v (by omega)
    · have : u = q := Fin.ext huq
      subst this
      exact hqr_v.trans (hrp_v.trans (hR4' p v (by omega)))
    · have : u = r := Fin.ext hur
      subst this
      exact hrp_v.trans (hR4' p v (by omega))
  · have hr_last : r.val + 1 = π.size := by have := r.isLt; omega
    have hp_ge : 2 ≤ p.val := by omega
    let pPrev : Fin π.size := ⟨p.val - 1, by omega⟩
    have hq_le_pqr : ∀ v : Fin π.size, p.val ≤ v.val → π.perm q ≤ π.perm v := by
      intro v hv
      rcases (by omega : v.val = p.val ∨ v.val = q.val ∨ v.val = r.val) with hvp | hvq | hvr
      · have : v = p := Fin.ext hvp
        subst this; exact le_of_lt (hqr_v.trans hrp_v)
      · have : v = q := Fin.ext hvq
        subst this; exact le_rfl
      · have : v = r := Fin.ext hvr
        subst this; exact le_of_lt hqr_v
    have hlt_q_of_lt : ∀ u : Fin π.size, u.val < p.val - 1 → π.perm u < π.perm q := by
      intro u hu; exact hR4' u q (by omega)
    by_cases hpqPrev : π.perm pPrev < π.perm q
    · refine (isSumReducible_iff π).mpr
        ⟨p.val, by omega, by omega, fun u v hu hv ↦ ?_⟩
      have huq : π.perm u < π.perm q := by
        rcases (by omega : u.val < p.val - 1 ∨ u.val = p.val - 1) with hlt | heq
        · exact hlt_q_of_lt u hlt
        · have : u = pPrev := Fin.ext heq
          subst this; exact hpqPrev
      exact lt_of_lt_of_le huq (hq_le_pqr v hv)
    · have hne : q ≠ pPrev := Fin.ne_of_val_ne (by dsimp [pPrev]; omega)
      have hqpPrev : π.perm q < π.perm pPrev :=
        lt_of_le_of_ne (not_lt.mp hpqPrev) (π.perm.injective.ne hne)
      refine (isSumReducible_iff π).mpr
        ⟨p.val - 1, by omega, by omega, fun u v hu hv ↦ ?_⟩
      have hqv : π.perm q ≤ π.perm v := by
        rcases (by omega : v.val = p.val - 1 ∨ p.val ≤ v.val) with hvp | hge
        · have : v = pPrev := Fin.ext hvp
          subst this; exact le_of_lt hqpPrev
        · exact hq_le_pqr v hge
      exact lt_of_lt_of_le (hlt_q_of_lt u hu) hqv

/-- A permutation is both simple and $R_4$-avoiding iff it is one of `1`, `12`, `21`, or `2413`. -/
theorem isSimplePerm_avoidsPOP_popR4_iff (π : PatternPerm) :
    π.IsSimplePerm ∧ π.AvoidsPOP popR4 ↔
      π = perm1 ∨ π = perm12 ∨ π = perm21 ∨ π = perm2413 := by
  constructor
  · rintro ⟨hsimp, hR4⟩
    by_cases h5 : 5 ≤ π.size
    · exact absurd (sumDecomposable_of_isSimplePerm_avoids_popR4_of_five_le hsimp hR4 h5)
        ((isSumIrreducible_iff π).mp (hsimp.isSumIrreducible (by omega)))
    · have hle4 : π.size ≤ 4 := by omega
      have hpos : 0 < π.size := π.size_pos
      rcases (by omega : π.size = 1 ∨ π.size = 2 ∨ π.size = 3 ∨ π.size = 4) with h1 | h2 | h3 | h4
      · exact Or.inl (eq_perm1_of_size_eq_one h1)
      · rcases eq_of_size_eq_two h2 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hsimp (not_isSimplePerm_of_size_eq_three h3)
      · rcases (isSimplePerm_iff_of_size_eq_four h4).mp hsimp with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso; exact absurd hR4 (by decide)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨isSimplePerm_perm1, avoidsPOP_of_size_lt (by decide)⟩
    · exact ⟨isSimplePerm_perm12, avoidsPOP_of_size_lt (by decide)⟩
    · exact ⟨isSimplePerm_perm21, avoidsPOP_of_size_lt (by decide)⟩
    · exact ⟨isSimplePerm_perm2413, by decide⟩

private lemma size_add_le_three_of_skewSumPerm_avoids_popR4 {α β : PatternPerm}
    (h : (α.skewSum β).AvoidsPOP popR4) : α.size + β.size ≤ 3 := by
  by_contra hge
  have h4 : 4 ≤ α.size + β.size := by omega
  have h' := (avoidsPOP_popR4_iff _).mp h
  let i : Fin (α.skewSum β).size := ⟨0, by simp; omega⟩
  let j : Fin (α.skewSum β).size := ⟨α.size + β.size - 1, by simp; omega⟩
  have hij : i.val + 3 ≤ j.val := by dsimp [i, j]; omega
  have hlt := h' i j hij
  have hi_lt : i.val < α.size := by dsimp [i]; exact α.size_pos
  have hj_nlt : ¬ j.val < α.size := by dsimp [j]; have := β.size_pos; omega
  have hj_lt : j.val < α.size + β.size := by simpa only [size_skewSum] using j.isLt
  have hlt_val : ((α.skewSum β).perm i).val < ((α.skewSum β).perm j).val := hlt
  rw [val_perm_skewSum, val_perm_skewSum, dite_eq_left_of_eq_true (eq_true hi_lt),
    dite_eq_right_of_eq_false (eq_false hj_nlt)] at hlt_val
  have hj_perm_lt : (β.perm ⟨j.val - α.size, by omega⟩).val < β.size := (β.perm _).isLt
  omega

private lemma inflate_perm2413_size_eq_one {α : Fin perm2413.size → PatternPerm}
    (h : (perm2413.inflate α).AvoidsPOP popR4) (r : Fin perm2413.size) : (α r).size = 1 := by
  have h' := (avoidsPOP_popR4_iff _).mp h
  have hpos0 : inflatePosOffset perm2413 α 0 = 0 := inflatePosOffset_zero perm2413 α
  have hpos1 : inflatePosOffset perm2413 α 1 = (α 0).size := by
    rw [inflatePosOffset_eq_sum,
      show Finset.univ.filter (· < (1 : Fin perm2413.size)) = {0} from by decide,
      Finset.sum_singleton]
  have hpos2 : inflatePosOffset perm2413 α 2 = (α 0).size + (α 1).size := by
    rw [inflatePosOffset_eq_sum,
      show Finset.univ.filter (· < (2 : Fin perm2413.size)) = {0, 1} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have hpos3 : inflatePosOffset perm2413 α 3 = (α 0).size + (α 1).size + (α 2).size := by
    rw [inflatePosOffset_eq_sum,
      show Finset.univ.filter (· < (3 : Fin perm2413.size)) = {0, 1, 2} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hlt02 :
      (perm2413.inflate α).perm
          (inflateBlockEmb perm2413 α 2 ⟨(α 2).size - 1, Nat.sub_lt (α 2).size_pos one_pos⟩) <
        (perm2413.inflate α).perm (inflateBlockEmb perm2413 α 0 0) :=
    (perm_inflate_block_lt_iff (by decide : (2 : Fin perm2413.size) ≠ 0) _ _).mpr (by decide)
  have hge02 :
      ¬ (inflateBlockEmb perm2413 α 0 0).val + 3 ≤
        (inflateBlockEmb perm2413 α 2 ⟨(α 2).size - 1, Nat.sub_lt (α 2).size_pos one_pos⟩).val :=
    fun hle ↦ absurd (h' _ _ hle) (not_lt_of_gt hlt02)
  rw [val_inflateBlockEmb, val_inflateBlockEmb, hpos0, hpos2] at hge02
  simp only [Fin.val_zero] at hge02
  have hlt13 :
      (perm2413.inflate α).perm
          (inflateBlockEmb perm2413 α 3 ⟨(α 3).size - 1, Nat.sub_lt (α 3).size_pos one_pos⟩) <
        (perm2413.inflate α).perm (inflateBlockEmb perm2413 α 1 0) :=
    (perm_inflate_block_lt_iff (by decide : (3 : Fin perm2413.size) ≠ 1) _ _).mpr (by decide)
  have hge13 :
      ¬ (inflateBlockEmb perm2413 α 1 0).val + 3 ≤
        (inflateBlockEmb perm2413 α 3 ⟨(α 3).size - 1, Nat.sub_lt (α 3).size_pos one_pos⟩).val :=
    fun hle ↦ absurd (h' _ _ hle) (not_lt_of_gt hlt13)
  rw [val_inflateBlockEmb, val_inflateBlockEmb, hpos1, hpos3] at hge13
  simp only [Fin.val_zero] at hge13
  have hs0 := (α 0).size_pos
  have hs1 := (α 1).size_pos
  have hs2 := (α 2).size_pos
  have hs3 := (α 3).size_pos
  fin_cases r
  · change (α 0).size = 1; omega
  · change (α 1).size = 1; omega
  · change (α 2).size = 1; omega
  · change (α 3).size = 1; omega

/-- Every $R_4$-avoiding permutation of size `≥ 5` is sum decomposable. -/
theorem isSumDecomposable_of_avoids_popR4 {π : PatternPerm} (h5 : 5 ≤ π.size)
    (hR4 : π.AvoidsPOP popR4) : π.IsSumReducible := by
  obtain ⟨σ, hσsimp, hσ2, α, rfl⟩ := exists_inflate_isSimplePerm_of_two_le (by omega : 2 ≤ π.size)
  have hσR4 : σ.AvoidsPOP popR4 := hR4.anti_left (le_inflate_base σ α)
  rcases (isSimplePerm_avoidsPOP_popR4_iff σ).mp ⟨hσsimp, hσR4⟩ with rfl | rfl | rfl | rfl
  · simp at hσ2
  · rw [perm12_inflate]
    exact (isSumReducible_iff_exists_directSum _).mpr ⟨α 0, α 1, rfl⟩
  · rw [perm21_inflate] at h5 hR4
    have hle := size_add_le_three_of_skewSumPerm_avoids_popR4 hR4
    rw [size_skewSum] at h5; omega
  · have hall1 : ∀ r, (α r).size = 1 := inflate_perm2413_size_eq_one hR4
    rw [size_inflate] at h5
    have hsum : ∑ r : Fin perm2413.size, (α r).size = 4 := by
      simp_rw [hall1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, size_perm2413]
      rfl
    omega

/-- The canonical six sum-indecomposable permutations avoiding $R_4$. -/
def leftR4Factors : Finset PatternPerm :=
  {perm1, perm21, perm231, perm321, perm312, perm2413}

theorem leftR4Factors_def :
    leftR4Factors = {perm1, perm21, perm231, perm321, perm312, perm2413} := by rfl

theorem mem_leftR4Factors_props {α : PatternPerm} (h : α ∈ leftR4Factors) :
    α.IsSumIrreducible ∧ α.AvoidsPOP popR4 ∧ α.size ≤ 4 := by
  rw [leftR4Factors_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma filter_four_sumIndec_avoids_popR4 :
    (permsOfSize 4).filter (fun α ↦ α.IsSumIrreducible ∧ α.AvoidsPOP popR4) = {perm2413} := by
  decide

/-- A permutation is both sum indecomposable and $R_4$-avoiding iff it lies in
`{perm1, perm21, perm231, perm321, perm312, perm2413}`. -/
theorem isSumIndecomposable_avoidsPOP_popR4_iff (α : PatternPerm) :
    α.IsSumIrreducible ∧ α.AvoidsPOP popR4 ↔ α ∈ leftR4Factors := by
  constructor
  · rintro ⟨hind, hR4⟩
    have hle4 : α.size ≤ 4 := by
      by_contra h5
      exact (isSumIrreducible_iff _).mp hind
        (isSumDecomposable_of_avoids_popR4 (Nat.lt_of_not_le h5) hR4)
    have hpos := α.size_pos
    rcases (by omega : α.size = 1 ∨ α.size = 2 ∨ α.size = 3 ∨ α.size = 4) with
      h1 | h2 | h3 | h4
    · rw [eq_perm1_of_size_eq_one h1, leftR4Factors_def]; simp
    · rcases eq_of_size_eq_two h2 with rfl | rfl
      · exfalso; exact (isSumIrreducible_iff _).mp hind isSumReducible_perm12
      · rw [leftR4Factors_def]; simp
    · rcases eq_of_size_eq_three h3 with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact absurd hind (by decide)
      · exfalso; exact absurd hind (by decide)
      · exfalso; exact absurd hind (by decide)
      · rw [leftR4Factors_def]; simp
      · rw [leftR4Factors_def]; simp
      · rw [leftR4Factors_def]; simp
    · have hmem : α ∈ (permsOfSize 4).filter
          (fun x ↦ x.IsSumIrreducible ∧ x.AvoidsPOP popR4) :=
        Finset.mem_filter.mpr ⟨mem_permsOfSize.mpr h4, hind, hR4⟩
      rw [filter_four_sumIndec_avoids_popR4, Finset.mem_singleton] at hmem
      subst hmem; rw [leftR4Factors_def]; simp
  · intro h
    have hp := mem_leftR4Factors_props h
    exact ⟨hp.1, hp.2.1⟩

/-- If `α ⊕ β` avoids $R_4$ and `α` is sum indecomposable, then `α` belongs to
`{perm1, perm21, perm231, perm321, perm312, perm2413}`. -/
theorem left_factor_of_avoids_popR4 {α β : PatternPerm} (hR4 : (α.directSum β).AvoidsPOP popR4)
    (hind : α.IsSumIrreducible) : α ∈ leftR4Factors :=
  (isSumIndecomposable_avoidsPOP_popR4_iff α).mp
    ⟨hind, ((avoidsPOP_popR4_directSum_iff α β).mp hR4).1⟩

/-- Exact characterization of $Av_n(R_4)$ for `n ≥ 5` by unique left sum-indecomposable
decomposition. -/
theorem avoidsPOP_popR4_decomp_iff {n : ℕ} (hn : 5 ≤ n) (π : PatternPerm) :
    π ∈ avoidsPOPOfSize n popR4 ↔
      ∃ α ∈ leftR4Factors, ∃ β ∈ avoidsPOPOfSize (n - α.size) popR4, π = α.directSum β := by
  constructor
  · intro hmem
    rcases mem_avoidsPOPOfSize.mp hmem with ⟨hsz, hR4⟩
    have hdec := isSumDecomposable_of_avoids_popR4 (hsz ▸ hn) hR4
    obtain ⟨p, ⟨hind, hpi⟩, _⟩ := existsUnique_directSum_left_irreducible hdec
    rcases p with ⟨α, β⟩
    dsimp only at hind hpi
    subst hpi
    have hα : α ∈ leftR4Factors := left_factor_of_avoids_popR4 hR4 hind
    have hβR4 : β.AvoidsPOP popR4 := ((avoidsPOP_popR4_directSum_iff α β).mp hR4).2
    have hβsz : β.size = n - α.size := by rw [size_directSum] at hsz; omega
    exact ⟨α, hα, β, mem_avoidsPOPOfSize.mpr ⟨hβsz, hβR4⟩, rfl⟩
  · rintro ⟨α, hα, β, hβ, rfl⟩
    rcases mem_avoidsPOPOfSize.mp hβ with ⟨hβsz, hβR4⟩
    have hp := mem_leftR4Factors_props hα
    refine mem_avoidsPOPOfSize.mpr ⟨?_, (avoidsPOP_popR4_directSum_iff α β).mpr ⟨hp.2.1, hβR4⟩⟩
    rw [size_directSum, hβsz]; have := hp.2.2; omega

/-- Base enumeration of $Av_n(R_4)$ for `1 ≤ n ≤ 3`: `a_n = n!`. -/
theorem card_avoids_popR4_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    (avoidsPOPOfSize n popR4).card = n.factorial :=
  card_avoidsPOPOfSize_of_lt hn1 (by rw [size_popR4]; omega)

private lemma card_linearExtensions_popR4 : popR4.linearExtensions.card = 12 := by decide

/-- Base enumeration of $Av_4(R_4)$: `a_4 = 12`. -/
theorem card_avoids_popR4_four : (avoidsPOPOfSize 4 popR4).card = 12 := by
  have h := card_avoidsPOPOfSize_of_eq popR4
  rw [size_popR4, card_linearExtensions_popR4] at h
  exact h.trans (by decide)

/-- Recurrence enumeration of $Av_n(R_4)$ for `n ≥ 5`:
`a_n = a_{n-1} + a_{n-2} + 3 a_{n-3} + a_{n-4}`. -/
theorem card_avoids_popR4_rec {n : ℕ} (hn : 5 ≤ n) :
    (avoidsPOPOfSize n popR4).card =
      (avoidsPOPOfSize (n - 1) popR4).card +
      (avoidsPOPOfSize (n - 2) popR4).card +
      3 * (avoidsPOPOfSize (n - 3) popR4).card +
      (avoidsPOPOfSize (n - 4) popR4).card := by
  have hset : avoidsPOPOfSize n popR4 =
      leftR4Factors.biUnion
        (fun α ↦ (avoidsPOPOfSize (n - α.size) popR4).image (fun β ↦ α.directSum β)) := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_image]
    rw [avoidsPOP_popR4_decomp_iff hn π]
    exact ⟨fun ⟨α, hα, β, hβ, hpi⟩ ↦ ⟨α, hα, β, hβ, hpi.symm⟩,
      fun ⟨α, hα, β, hβ, hpi⟩ ↦ ⟨α, hα, β, hβ, hpi.symm⟩⟩
  rw [hset, Finset.card_biUnion]
  · have hsum_each : ∀ α ∈ leftR4Factors,
        ((avoidsPOPOfSize (n - α.size) popR4).image (fun β ↦ α.directSum β)).card =
          (avoidsPOPOfSize (n - α.size) popR4).card := fun α _ ↦
      Finset.card_image_of_injective _ fun β₁ β₂ h ↦ (directSum_inj_of_size_eq rfl h).2
    rw [Finset.sum_congr rfl hsum_each, leftR4Factors_def]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [size_perm1, size_perm21, size_perm231, size_perm321, size_perm312, size_perm2413]
    ring
  · intro α₁ hα₁ α₂ hα₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    rcases Finset.mem_image.mp h1 with ⟨β₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨β₂, _, heq⟩
    have hi1 := (mem_leftR4Factors_props hα₁).1
    have hi2 := (mem_leftR4Factors_props hα₂).1
    exact hne (directSum_inj_of_isSumIrreducible_left hi2 hi1 heq).1.symm

/-! ### 3. Subsection 5.2: Signed displacements, conforming permutations, and Lemma 5.3 -/

/-- The `j`-th signed displacement `π_j - j` of `π` (0-indexed; returning `0` when `j ≥ π.size`). -/
def signedDisp (π : PatternPerm) (j : ℕ) : ℤ :=
  if hj : j < π.size then ((π.perm ⟨j, hj⟩).val : ℤ) - (j : ℤ) else 0

theorem signedDisp_def (π : PatternPerm) (j : ℕ) :
    signedDisp π j =
      if hj : j < π.size then ((π.perm ⟨j, hj⟩).val : ℤ) - (j : ℤ) else 0 := by rfl

@[simp, grind =]
theorem signedDisp_of_lt {π : PatternPerm} {j : ℕ} (hj : j < π.size) :
    signedDisp π j = ((π.perm ⟨j, hj⟩).val : ℤ) - (j : ℤ) := by
  dsimp only [signedDisp]; rw [dite_eq_left_of_eq_true (eq_true hj)]

@[simp, grind =]
theorem signedDisp_of_ge {π : PatternPerm} {j : ℕ} (hj : π.size ≤ j) :
    signedDisp π j = 0 := by
  dsimp only [signedDisp]; rw [dite_eq_right_of_eq_false (eq_false (not_lt.mpr hj))]

/-- The `k`-th partial sum of signed displacements `∑_{j=0}^{k-1} (π_j - j)` of `π`. -/
def partialSignedDisp (π : PatternPerm) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, signedDisp π j

theorem partialSignedDisp_def (π : PatternPerm) (k : ℕ) :
    partialSignedDisp π k = ∑ j ∈ Finset.range k, signedDisp π j := by rfl

@[simp, grind =]
theorem partialSignedDisp_zero (π : PatternPerm) : partialSignedDisp π 0 = 0 := by
  simp [partialSignedDisp]

theorem partialSignedDisp_succ (π : PatternPerm) (k : ℕ) :
    partialSignedDisp π (k + 1) = partialSignedDisp π k + signedDisp π k := by
  simp [partialSignedDisp, Finset.sum_range_succ]

theorem partialSignedDisp_succ_of_lt {π : PatternPerm} {k : ℕ} (hk : k < π.size) :
    partialSignedDisp π (k + 1) =
      partialSignedDisp π k + (((π.perm ⟨k, hk⟩).val : ℤ) - (k : ℤ)) := by
  rw [partialSignedDisp_succ, signedDisp_of_lt hk]

/-- A permutation `π` is conforming (`π ∈ 𝔖_{|π|}`) if every partial sum of signed displacements
is at most `2`. -/
def IsConformingPerm (π : PatternPerm) : Prop :=
  ∀ k ≤ π.size, partialSignedDisp π k ≤ 2

theorem isConformingPerm_def (π : PatternPerm) :
    IsConformingPerm π ↔ ∀ k ≤ π.size, partialSignedDisp π k ≤ 2 := by rfl

theorem IsConformingPerm.le {π : PatternPerm} (h : IsConformingPerm π) {k : ℕ}
    (hk : k ≤ π.size) : partialSignedDisp π k ≤ 2 :=
  (isConformingPerm_def π).mp h k hk

/-- Computable decidability of `IsConformingPerm`. -/
instance instDecidableIsConformingPerm (π : PatternPerm) : Decidable (IsConformingPerm π) :=
  decidable_of_iff (∀ k : Fin (π.size + 1), partialSignedDisp π k.val ≤ 2)
    (by
      rw [isConformingPerm_def]
      exact ⟨fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩,
        fun h k ↦ h k.val (Nat.lt_succ_iff.mp k.isLt)⟩)

/-- The finite set `𝔖_n` of conforming permutations of length `n`. -/
def conformingSet (n : ℕ) : Finset PatternPerm :=
  (permsOfSize n).filter IsConformingPerm

theorem conformingSet_def (n : ℕ) :
    conformingSet n = (permsOfSize n).filter IsConformingPerm := by rfl

@[simp, grind =]
theorem mem_conformingSet {n : ℕ} {π : PatternPerm} :
    π ∈ conformingSet n ↔ π.size = n ∧ IsConformingPerm π := by
  simp [conformingSet, mem_permsOfSize]

@[simp, grind =]
theorem conformingSet_zero : conformingSet 0 = ∅ := by
  simp [conformingSet]

/-- Verification of Figure `conforming`: `3142 ∈ 𝔖_4` with signed displacements `[2, -1, 1, -2]`
and partial sums `[2, 1, 2, 0]`. -/
theorem fig_conforming_perm3142 :
    perm3142 ∈ conformingSet 4 ∧
      signedDisp perm3142 0 = 2 ∧ signedDisp perm3142 1 = -1 ∧
      signedDisp perm3142 2 = 1 ∧ signedDisp perm3142 3 = -2 ∧
      partialSignedDisp perm3142 1 = 2 ∧ partialSignedDisp perm3142 2 = 1 ∧
      partialSignedDisp perm3142 3 = 2 ∧ partialSignedDisp perm3142 4 = 0 := by
  decide

/-- Verification of Figure `non-conforming`: `4132 ∉ 𝔖_4` with signed displacements
`[3, -1, 0, -2]` and partial sums `[3, 2, 2, 0]`. -/
theorem fig_nonconforming_perm4132 :
    perm4132 ∉ conformingSet 4 ∧
      signedDisp perm4132 0 = 3 ∧ signedDisp perm4132 1 = -1 ∧
      signedDisp perm4132 2 = 0 ∧ signedDisp perm4132 3 = -2 ∧
      partialSignedDisp perm4132 1 = 3 ∧ partialSignedDisp perm4132 2 = 2 ∧
      partialSignedDisp perm4132 3 = 2 ∧ partialSignedDisp perm4132 4 = 0 := by
  decide

/-- Every permutation of length `≤ 3` is conforming. -/
theorem isConformingPerm_of_size_le_three {π : PatternPerm} (h3 : π.size ≤ 3) :
    IsConformingPerm π := by
  have hpos := π.size_pos
  rcases (by omega : π.size = 1 ∨ π.size = 2 ∨ π.size = 3) with h1 | h2 | h3'
  · rw [eq_perm1_of_size_eq_one h1]; decide
  · rcases eq_of_size_eq_two h2 with rfl | rfl <;> decide
  · rcases eq_of_size_eq_three h3' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The full sum of signed displacements of any permutation vanishes. -/
@[simp, grind =]
theorem partialSignedDisp_size (π : PatternPerm) : partialSignedDisp π π.size = 0 := by
  rw [partialSignedDisp_def, ← Fin.sum_univ_eq_sum_range]
  have hterm : (fun i : Fin π.size ↦ signedDisp π i.val) =
      fun i ↦ ((π.perm i).val : ℤ) - (i.val : ℤ) := by
    ext i; rw [signedDisp_of_lt i.isLt]
  rw [hterm, Finset.sum_sub_distrib]
  have hperm : (∑ i : Fin π.size, ((π.perm i).val : ℤ)) = ∑ i : Fin π.size, (i.val : ℤ) :=
    Equiv.sum_comp π.perm (fun x : Fin π.size ↦ (x.val : ℤ))
  omega

/-- Partial sums of `α ⊕ β` on prefixes of `α` agree with `α`. -/
theorem partialSignedDisp_directSum_le (α β : PatternPerm) {k : ℕ} (hk : k ≤ α.size) :
    partialSignedDisp (α.directSum β) k = partialSignedDisp α k := by
  simp only [partialSignedDisp_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_α : j < α.size := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  have hj_ab : j < (α.directSum β).size := by rw [size_directSum]; omega
  rw [signedDisp_of_lt hj_ab, signedDisp_of_lt hj_α, val_perm_directSum,
    dite_eq_left_of_eq_true (eq_true hj_α)]

/-- Partial sums of `α ⊕ β` past `α.size` agree with the shifted partial sum of `β`. -/
theorem partialSignedDisp_directSum_ge (α β : PatternPerm) {k : ℕ} (hk1 : α.size ≤ k)
    (hk2 : k ≤ (α.directSum β).size) :
    partialSignedDisp (α.directSum β) k = partialSignedDisp β (k - α.size) := by
  have hk_eq : k = α.size + (k - α.size) := (Nat.add_sub_cancel' hk1).symm
  conv_lhs => rw [hk_eq]
  rw [partialSignedDisp_def, Finset.sum_range_add,
    ← partialSignedDisp_def (α.directSum β) α.size, partialSignedDisp_directSum_le α β le_rfl,
    partialSignedDisp_size, zero_add, partialSignedDisp_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k - α.size := Finset.mem_range.mp hj
  have hj_β : j < β.size := by rw [size_directSum] at hk2; omega
  have hj_ab : α.size + j < (α.directSum β).size := by rw [size_directSum]; omega
  rw [signedDisp_of_lt hj_ab, signedDisp_of_lt hj_β, val_perm_directSum,
    dite_eq_right_of_eq_false (eq_false (by dsimp; omega))]
  have hsub : (⟨α.size + j - α.size, by
      have : α.size + j < (α.directSum β).size := hj_ab
      rw [size_directSum] at this; omega⟩ : Fin β.size) = ⟨j, hj_β⟩ := Fin.ext (by simp)
  rw [hsub]
  push_cast
  ring

/-- Direct sum preserves and reflects the conforming condition `IsConformingPerm`. -/
@[simp, grind =]
theorem isConformingPerm_directSum_iff (α β : PatternPerm) :
    IsConformingPerm (α.directSum β) ↔ IsConformingPerm α ∧ IsConformingPerm β := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [← partialSignedDisp_directSum_le α β hk]
      exact h k (by rw [size_directSum]; omega)
    · have h1 : α.size ≤ α.size + k := Nat.le_add_right _ _
      have h2 : α.size + k ≤ (α.directSum β).size := by rw [size_directSum]; omega
      have hge := partialSignedDisp_directSum_ge α β h1 h2
      rw [Nat.add_sub_cancel_left] at hge
      rw [← hge]
      exact h (α.size + k) h2
  · rintro ⟨hα, hβ⟩ k hk
    by_cases hle : k ≤ α.size
    · rw [partialSignedDisp_directSum_le α β hle]; exact hα k hle
    · rw [partialSignedDisp_directSum_ge α β (le_of_not_ge hle) hk]
      exact hβ (k - α.size) (by rw [size_directSum] at hk; omega)

private lemma le_val_of_strictMono {k n : ℕ} (f : Fin k → Fin n) (hf : StrictMono f)
    (i : Fin k) : i.val ≤ (f i).val := by
  have h : ∀ m (hm : m < k), m ≤ (f ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ihm =>
      intro hm
      have hlt : (f ⟨m, Nat.lt_of_succ_lt hm⟩).val < (f ⟨m + 1, hm⟩).val :=
        hf (Fin.lt_def.mpr (by dsimp; omega))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ihm (Nat.lt_of_succ_lt hm)) hlt)
  exact h i.val i.isLt

private def prefixPosFinset (π : PatternPerm) {k : ℕ} (hk : k ≤ π.size) : Finset (Fin π.size) :=
  (Finset.univ : Finset (Fin k)).map
    ⟨fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma card_prefixPosFinset (π : PatternPerm) {k : ℕ} (hk : k ≤ π.size) :
    (prefixPosFinset π hk).card = k := by
  simp [prefixPosFinset]

private lemma card_image_prefixPosFinset (π : PatternPerm) {k : ℕ} (hk : k ≤ π.size) :
    ((prefixPosFinset π hk).image π.perm).card = k := by
  rw [Finset.card_image_of_injective _ π.perm.injective, card_prefixPosFinset]

private lemma partialSignedDisp_eq_sorted_sum (π : PatternPerm) {k : ℕ} (hk : k ≤ π.size) :
    partialSignedDisp π k =
      ∑ r : Fin k,
        (((((prefixPosFinset π hk).image π.perm).orderEmbOfFin
          (card_image_prefixPosFinset π hk) r).val : ℤ) - (r.val : ℤ)) := by
  rw [partialSignedDisp_def, ← Fin.sum_univ_eq_sum_range]
  have hterm : (fun r : Fin k ↦ signedDisp π r.val) =
      fun r ↦ ((π.perm ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val : ℤ) - (r.val : ℤ) := by
    ext r; rw [signedDisp_of_lt (lt_of_lt_of_le r.isLt hk)]
  rw [hterm, Finset.sum_sub_distrib]
  have hS : (∑ r : Fin k, ((π.perm ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val : ℤ)) =
      ∑ j ∈ prefixPosFinset π hk, ((π.perm j).val : ℤ) := by
    dsimp only [prefixPosFinset]; rw [Finset.sum_map]; rfl
  have hV : (∑ j ∈ prefixPosFinset π hk, ((π.perm j).val : ℤ)) =
      ∑ v ∈ (prefixPosFinset π hk).image π.perm, (v.val : ℤ) := by
    rw [Finset.sum_image]; intro a _ b _ hab; exact π.perm.injective hab
  have hE : (∑ v ∈ (prefixPosFinset π hk).image π.perm, (v.val : ℤ)) =
      ∑ r : Fin k,
        ((((prefixPosFinset π hk).image π.perm).orderEmbOfFin
          (card_image_prefixPosFinset π hk) r).val : ℤ) := by
    conv_lhs =>
      rw [← Finset.map_orderEmbOfFin_univ ((prefixPosFinset π hk).image π.perm)
        (card_image_prefixPosFinset π hk)]
    rw [Finset.sum_map]; rfl
  rw [hS, hV, hE, ← Finset.sum_sub_distrib]

/-- Every partial sum of signed displacements on `0 ≤ k ≤ π.size` is nonnegative. -/
theorem partialSignedDisp_nonneg (π : PatternPerm) {k : ℕ} (hk : k ≤ π.size) :
    0 ≤ partialSignedDisp π k := by
  rw [partialSignedDisp_eq_sorted_sum π hk]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have hle := le_val_of_strictMono _
    (((prefixPosFinset π hk).image π.perm).orderEmbOfFin
      (card_image_prefixPosFinset π hk)).strictMono r
  omega

/-- Zero partial-sum characterization: for `k ≤ π.size`, `partialSignedDisp π k = 0` iff `π`
maps `{0, ..., k - 1}` into `{0, ..., k - 1}`. -/
theorem partialSignedDisp_eq_zero_iff (π : PatternPerm) {k : ℕ} (hk : k ≤ π.size) :
    partialSignedDisp π k = 0 ↔ ∀ j : Fin π.size, j.val < k → (π.perm j).val < k := by
  let S := prefixPosFinset π hk
  let V := S.image π.perm
  have hVcard : V.card = k := card_image_prefixPosFinset π hk
  constructor
  · intro hzero j hj
    rw [partialSignedDisp_eq_sorted_sum π hk] at hzero
    have hall : ∀ r ∈ (Finset.univ : Finset (Fin k)),
        ((V.orderEmbOfFin hVcard r).val : ℤ) - (r.val : ℤ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ by
        have hle := le_val_of_strictMono _ (V.orderEmbOfFin hVcard).strictMono r
        omega).mp hzero
    have hjS : j ∈ S := by
      simp only [S, prefixPosFinset, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    have hvV : π.perm j ∈ V := Finset.mem_image_of_mem π.perm hjS
    rw [← Finset.map_orderEmbOfFin_univ V hVcard, Finset.mem_map] at hvV
    rcases hvV with ⟨r, _, hr⟩
    have hr0 := hall r (Finset.mem_univ r)
    have hrval : (V.orderEmbOfFin hVcard r).val = r.val := by omega
    change (π.perm j).val < k
    have hr' : V.orderEmbOfFin hVcard r = π.perm j := hr
    rw [← hr', hrval]
    exact r.isLt
  · intro hlt
    have hVsub : V ⊆ S := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      simp only [S, prefixPosFinset, Finset.mem_map, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with ⟨r, rfl⟩
      exact ⟨⟨(π.perm ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val, hlt _ r.isLt⟩, Fin.ext rfl⟩
    have hVS : V = S := Finset.eq_of_subset_of_card_le hVsub (by rw [hVcard, card_prefixPosFinset])
    rw [partialSignedDisp_def, ← Fin.sum_univ_eq_sum_range]
    have hterm : (fun r : Fin k ↦ signedDisp π r.val) =
        fun r ↦ ((π.perm ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val : ℤ) - (r.val : ℤ) := by
      ext r; rw [signedDisp_of_lt (lt_of_lt_of_le r.isLt hk)]
    rw [hterm, Finset.sum_sub_distrib]
    have h1 : (∑ r : Fin k, ((π.perm ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).val : ℤ)) =
        ∑ j ∈ S, ((π.perm j).val : ℤ) := by
      dsimp only [S, prefixPosFinset]; rw [Finset.sum_map]; rfl
    have h2 : (∑ j ∈ S, ((π.perm j).val : ℤ)) = ∑ v ∈ V, (v.val : ℤ) := by
      dsimp only [V]; rw [Finset.sum_image]; intro a _ b _ hab; exact π.perm.injective hab
    have h3 : (∑ v ∈ V, (v.val : ℤ)) = ∑ r : Fin k, (r.val : ℤ) := by
      rw [hVS]; dsimp only [S, prefixPosFinset]; rw [Finset.sum_map]; rfl
    rw [h1, h2, h3, sub_self]

/-- The canonical six right sum-indecomposable factors of conforming permutations. -/
def rightConformingFactors : Finset PatternPerm :=
  {perm1, perm21, perm231, perm312, perm321, perm3142}

theorem rightConformingFactors_def :
    rightConformingFactors = {perm1, perm21, perm231, perm312, perm321, perm3142} := by rfl

theorem mem_rightConformingFactors_props {β : PatternPerm} (h : β ∈ rightConformingFactors) :
    β.IsSumIrreducible ∧ IsConformingPerm β ∧ β.size ≤ 4 := by
  rw [rightConformingFactors_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The exact 12 conforming permutations of length `4`. -/
theorem conformingSet_four :
    conformingSet 4 =
      {perm1234, perm1243, perm1324, perm1342, perm1423, perm1432,
       perm2134, perm2143, perm2314, perm3124, perm3142, perm3214} := by
  rw [conformingSet_def, permsOfSize_four_eq]
  decide

/-- Base enumeration of `𝔖_4`: `b_4 = 12`. -/
theorem card_conformingSet_four : (conformingSet 4).card = 12 := by
  rw [conformingSet_four]; decide

theorem isConformingPerm_perm3142 : IsConformingPerm perm3142 := by decide
theorem not_isConformingPerm_perm2413 : ¬ IsConformingPerm perm2413 := by decide
theorem avoidsPOP_popR4_perm2413 : perm2413.AvoidsPOP popR4 := by decide
theorem not_avoidsPOP_popR4_perm3142 : ¬ perm3142.AvoidsPOP popR4 := by decide

theorem isConformingPerm_swapLeft_of_size_four {π : PatternPerm} (h4 : π.size = 4)
    (hR4 : π.AvoidsPOP popR4) :
    IsConformingPerm (if π = perm2413 then perm3142 else π) := by
  have h24 : π ∈ permsOfSize 4 := mem_permsOfSize.mpr h4
  rw [permsOfSize_four_eq] at h24
  simp only [Finset.mem_insert, Finset.mem_singleton] at h24
  rcases h24 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hR4 (by decide) | decide

theorem avoidsPOP_swapRight_of_size_four {π : PatternPerm} (h4 : π.size = 4)
    (hc : IsConformingPerm π) :
    (if π = perm3142 then perm2413 else π).AvoidsPOP popR4 := by
  have h12 : π ∈ conformingSet 4 := mem_conformingSet.mpr ⟨h4, hc⟩
  rw [conformingSet_four] at h12
  simp only [Finset.mem_insert, Finset.mem_singleton] at h12
  rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

end Papers.arxiv_2101_12061
