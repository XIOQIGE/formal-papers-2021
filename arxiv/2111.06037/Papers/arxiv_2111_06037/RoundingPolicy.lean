module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Constrained Stochastic
   Submodular Maximization with State-Dependent Costs", arXiv:2111.06037 (v1),
   https://arxiv.org/abs/2111.06037. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06037.ContinuousGreedy
public import Papers.arxiv_2111_06037.ContentionResolution
public import Papers.arxiv_2111_06037.MultilinearExtension

/-!
# Rounding Schemes and Expected Utility Lower Bounds

This module formalizes the contention resolution schemes $\psi^a$, $\psi^b$, and $\psi^c$
for `arXiv:2111.06037v1` (Section 4.1–4.3) under standard Lean axioms:

1. **Support sets, outer-constraint CRS $\psi^a$, and Lemma 2**:
   `supportSet`, `maskVec`, `outerVecFamily`, `psiA`, and `psiA_isMonotoneAlphaCRS` showing that
   applying a monotone $(\beta, \gamma)$-balanced CRS $\chi^{io}$ to $R(v) = \{i \mid v(i) \neq 0\}$
   yields a monotone $\gamma$-CRS with regards to $h$.
2. **Start-time CRS $\psi^b$ and Lemma 3**: `extItemCost`, `startTimePMF`,
   `psiBDet`, `psiB`, and `psiB_isMonotoneAlphaCRS` showing via Markov's inequality on the
   truncated cost constraint `(C1)` that $\psi^b$ is a monotone $(1 - \min\{2\beta, 1/2\})$-CRS.
3. **Combined CRS $\psi^c$ and Lemma 4**: `psiC` and `psiC_isMonotoneAlphaCRS`
   combining $\psi^a$ and $\psi^b$ via `isMonotoneAlphaCRS_combineCRS₂`.
4. **Fukunaga et al. (2019) Theorem 4 and Lemma 5**:
   `monotoneAlphaCRS_expectation_ge` via finite-product FKG (`prodTypeDist_sum_mul_ge_of_antitone`)
   and diminishing returns, yielding `psiC_expectation_ge`:
   $\mathbb{E}_{v \sim h}[f(\psi^c(v))] \ge (1 - \min\{2\beta, 1/2\})\gamma F(\bar{y})$.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2111_06037

/-! ### Support sets, outer CRS $\psi^a$, and Lemma 2 -/

section OuterCRS

variable {I : Type*} {B : ℕ}

/-- Active support set $R(v) = \{i \in I \mid v(i) \neq 0\}$ of a state vector `v`. -/
def supportSet [Fintype I] (v : I → Fin (B + 1)) : Finset I :=
  Finset.univ.filter (fun i ↦ v i ≠ 0)

/-- Unfolding formula for `supportSet`. -/
lemma supportSet_def [Fintype I] (v : I → Fin (B + 1)) :
    supportSet v = Finset.univ.filter (fun i ↦ v i ≠ 0) := by
  unfold supportSet
  rfl

/-- Membership characterization for `supportSet`. -/
@[simp, grind =]
lemma mem_supportSet [Fintype I] (v : I → Fin (B + 1)) (i : I) :
    i ∈ supportSet v ↔ v i ≠ 0 := by
  simp [supportSet_def]

/-- `supportSet` is monotone with respect to the coordinatewise order on `[0; B]^I`. -/
lemma supportSet_mono [Fintype I] :
    Monotone (supportSet (I := I) (B := B)) := by
  intro u v huv i hi
  rw [mem_supportSet] at hi ⊢
  intro hvi
  apply hi
  have hle : u i ≤ v i := huv i
  rw [hvi] at hle
  exact Fin.le_zero_iff.mp hle

/-- Zero out coordinates of `v` outside `S`. -/
def maskVec [DecidableEq I] (v : I → Fin (B + 1)) (S : Finset I) : I → Fin (B + 1) :=
  fun i ↦ if i ∈ S then v i else 0

/-- Unfolding formula for `maskVec`. -/
lemma maskVec_def [DecidableEq I] (v : I → Fin (B + 1)) (S : Finset I) :
    maskVec v S = fun i ↦ if i ∈ S then v i else 0 := by
  unfold maskVec
  rfl

/-- Evaluating `maskVec v S` on `i ∈ S`. -/
@[simp, grind =]
lemma maskVec_apply_of_mem [DecidableEq I] (v : I → Fin (B + 1)) {S : Finset I} {i : I}
    (hi : i ∈ S) : maskVec v S i = v i := by
  simp [maskVec_def, hi]

/-- Evaluating `maskVec v S` on `i ∉ S`. -/
@[simp, grind =]
lemma maskVec_apply_of_notMem [DecidableEq I] (v : I → Fin (B + 1)) {S : Finset I} {i : I}
    (hi : i ∉ S) : maskVec v S i = 0 := by
  simp [maskVec_def, hi]

/-- `maskVec v S` is always bounded coordinatewise by `v`. -/
lemma maskVec_le [DecidableEq I] (v : I → Fin (B + 1)) (S : Finset I) :
    maskVec v S ≤ v := by
  intro i
  rw [maskVec_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact Fin.zero_le _

/-- Lifting of `outerFamily ⊆ 2^I` to state vectors `{z | supportSet z ∈ outerFamily}`. -/
def outerVecFamily [Fintype I] (outerFamily : Set (Finset I)) : Set (I → Fin (B + 1)) :=
  {z | supportSet z ∈ outerFamily}

/-- Unfolding formula for `outerVecFamily`. -/
lemma outerVecFamily_def [Fintype I] (outerFamily : Set (Finset I)) :
    outerVecFamily (B := B) outerFamily = {z | supportSet z ∈ outerFamily} := by
  unfold outerVecFamily
  rfl

/-- `outerVecFamily` is downward-closed whenever `outerFamily` is downward-closed. -/
lemma isLowerSet_outerVecFamily [Fintype I] {outerFamily : Set (Finset I)}
    (hOuter : IsLowerSet outerFamily) :
    IsLowerSet (outerVecFamily (B := B) outerFamily) := by
  intro u v huv hv
  exact hOuter (supportSet_mono huv) hv

/-- Outer-constraint CRS $\psi^a$ applying a balanced CRS $\chi$ to `supportSet v` and masking
`v` to the resulting subset. -/
noncomputable def psiA [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (v : I → Fin (B + 1)) : PMF (I → Fin (B + 1)) :=
  (χ (supportSet v)).map (maskVec v)

/-- Unfolding formula for `psiA`. -/
lemma psiA_def [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (v : I → Fin (B + 1)) :
    psiA χ v = (χ (supportSet v)).map (maskVec v) := by
  unfold psiA
  rfl

private lemma sum_pmf_map_toReal {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (h : β → ℝ) :
    (∑ z : β, (μ.map g z).toReal * h z) = ∑ a : α, (μ a).toReal * h (g a) := by
  classical
  have hmap : ∀ z : β, (μ.map g z).toReal = ∑ a : α, if z = g a then (μ a).toReal else 0 := by
    intro z
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs
      · exact μ.apply_ne_top a
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

private lemma alphaCRSCoordProb_psiA_of_ne_zero [Fintype I] [DecidableEq I]
    {χ : Finset I → PMF (Finset I)}
    {v : I → Fin (B + 1)} {i : I} (hvi : v i ≠ 0) :
    alphaCRSCoordProb (psiA χ) v i = crsMemProb χ (supportSet v) i := by
  rw [alphaCRSCoordProb_def, psiA_def, crsMemProb_def]
  have h1 : (∑ z : I → Fin (B + 1), if z i = v i then ((χ (supportSet v)).map (maskVec v) z).toReal
      else 0) =
      ∑ z : I → Fin (B + 1), ((χ (supportSet v)).map (maskVec v) z).toReal *
        (if z i = v i then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> ring
  rw [h1, sum_pmf_map_toReal]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S ∈ (χ (supportSet v)).support
  · have hiff : maskVec v S i = v i ↔ i ∈ S := by
      refine ⟨fun hm ↦ ?_, fun hi ↦ maskVec_apply_of_mem v hi⟩
      by_contra hni
      rw [maskVec_apply_of_notMem v hni] at hm
      exact hvi hm.symm
    by_cases hi : i ∈ S
    · have hm : maskVec v S i = v i := hiff.mpr hi
      simp only [hi, hm, ↓reduceIte, mul_one]
    · have hm : maskVec v S i ≠ v i := fun h ↦ hi (hiff.mp h)
      simp only [hi, hm, ↓reduceIte, mul_zero]
  · rw [PMF.mem_support_iff, not_not] at hS
    simp [hS]

private lemma sum_mixedCoord_decide_ne_zero (pi : PMF (Fin B)) (yi : ℝ)
    (hy0 : 0 ≤ yi) (hy1 : yi ≤ 1) (b : Bool) :
    (∑ a : Fin (B + 1),
      if decide (a ≠ 0) = b then (mixedCoordPMF pi yi hy0 hy1 a).toReal else 0) =
      (bernoulliBoolPMF yi hy0 hy1 b).toReal := by
  cases b
  · rw [Finset.sum_eq_single 0]
    · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hy1)]
    · intro a _ ha
      simp [ha]
    · simp
  · rw [Fin.sum_univ_succ]
    have h0 : (if decide ((0 : Fin (B + 1)) ≠ 0) = true then
        (mixedCoordPMF pi yi hy0 hy1 0).toReal else 0) = 0 := by simp
    have hs : ∀ s : Fin B,
        (if decide (s.succ ≠ 0) = true then
          (mixedCoordPMF pi yi hy0 hy1 s.succ).toReal else 0) =
        yi * (pi s).toReal := fun s ↦ by
      simp [Fin.succ_ne_zero, ENNReal.toReal_ofReal hy0]
    simp_rw [h0, hs, zero_add, ← Finset.mul_sum, bernoulliBoolPMF_true,
      ENNReal.toReal_ofReal hy0]
    have hpi : (∑ s : Fin B, (pi s).toReal) = 1 := pi.isProbDist_toProbDist.sum_eq_one
    rw [hpi, mul_one]

private lemma otherTypeDist_mixed_collapse [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (y : I → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (i : I) (g : ProbabilityTheory.OtherTypes (fun _ : I ↦ Bool) i → ℝ) :
    (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
      ProbabilityTheory.otherTypeDist
        (fun j a ↦ (mixedCoordPMF (p j) (y j) (hy0 j) (hy1 j) a).toReal) i vo *
        g (fun j ↦ decide (vo j ≠ 0))) =
      ∑ wo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Bool) i,
        ProbabilityTheory.otherTypeDist
          (fun j b ↦ (bernoulliBoolPMF (y j) (hy0 j) (hy1 j) b).toReal) i wo * g wo := by
  have h1 : (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
      ProbabilityTheory.otherTypeDist
        (fun j a ↦ (mixedCoordPMF (p j) (y j) (hy0 j) (hy1 j) a).toReal) i vo *
        g (fun j ↦ decide (vo j ≠ 0))) =
      ∑ wo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Bool) i,
        (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
          if (fun j ↦ decide (vo j ≠ 0)) = wo then
            ProbabilityTheory.otherTypeDist
              (fun j a ↦ (mixedCoordPMF (p j) (y j) (hy0 j) (hy1 j) a).toReal) i vo
          else 0) * g wo := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun vo _ ↦ ?_
    rw [Finset.sum_eq_single (fun j ↦ decide (vo j ≠ 0))]
    · simp only [↓reduceIte]
    · intro wo _ hwo
      simp only [Ne.symm hwo, ↓reduceIte, zero_mul]
    · simp
  rw [h1]
  refine Finset.sum_congr rfl fun wo _ ↦ ?_
  congr 1
  let f : ∀ j : {j : I // j ≠ i}, Fin (B + 1) → ℝ := fun j a ↦
    if decide (a ≠ 0) = wo j then
      (mixedCoordPMF (p j.1) (y j.1) (hy0 j.1) (hy1 j.1) a).toReal
    else 0
  have hprod_eq : ∀ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
      (if (fun j ↦ decide (vo j ≠ 0)) = wo then
        ProbabilityTheory.otherTypeDist
          (fun j a ↦ (mixedCoordPMF (p j) (y j) (hy0 j) (hy1 j) a).toReal) i vo
      else 0) = ∏ j : {j : I // j ≠ i}, f j (vo j) := by
    intro vo
    by_cases hvo : (fun j ↦ decide (vo j ≠ 0)) = wo
    · simp only [hvo, ↓reduceIte, ProbabilityTheory.otherTypeDist_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : decide (vo j ≠ 0) = wo j := congr_fun hvo j
      simp only [f, hj, ↓reduceIte]
    · simp only [hvo, ↓reduceIte]
      have hex : ∃ j : {j : I // j ≠ i}, decide (vo j ≠ 0) ≠ wo j := by
        by_contra h
        push Not at h
        exact hvo (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [f, hj₀, ↓reduceIte])).symm
  simp_rw [hprod_eq, ← Fintype.prod_sum f]
  rw [ProbabilityTheory.otherTypeDist_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact sum_mixedCoord_decide_ne_zero (p j.1) (y j.1) (hy0 j.1) (hy1 j.1) (wo j)

/-- **Lemma 2**: If `χ` is a monotone `(β, γ)`-balanced CRS with regards to
`y`, then `psiA χ` is a monotone `γ`-CRS on `outerVecFamily outerFamily` with regards to
`fun i ↦ mixedCoordPMF (p i) (y i) (hy0 i) (hy1 i)`. -/
theorem psiA_isMonotoneAlphaCRS [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (p : I → PMF (Fin B))
    {y : I → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    {γ : ℝ} {χ : Finset I → PMF (Finset I)}
    (hχ : IsMonotoneBalancedCRS outerFamily y hy0 hy1 γ χ) :
    IsMonotoneAlphaCRS (outerVecFamily (B := B) outerFamily)
      (fun i ↦ mixedCoordPMF (p i) (y i) (hy0 i) (hy1 i)) γ (psiA χ) := by
  rw [isMonotoneBalancedCRS_iff, isBalancedCRS_iff] at hχ
  rcases hχ with ⟨⟨hγ, hsupp, hcond⟩, hmono⟩
  rw [isMonotoneAlphaCRS_iff, isAlphaCRS_iff]
  refine ⟨⟨hγ, ?_, ?_, ?_⟩, ?_⟩
  · intro v z hz
    rw [psiA_def, PMF.mem_support_map_iff] at hz
    rcases hz with ⟨S, hS, rfl⟩
    have hsub : supportSet (maskVec v S) ⊆ S := by
      intro i hi
      rw [mem_supportSet] at hi
      by_contra hni
      exact hi (maskVec_apply_of_notMem v hni)
    have heq : supportSet (maskVec v S) = S := by
      refine Finset.Subset.antisymm hsub fun i hi ↦ ?_
      rw [mem_supportSet, maskVec_apply_of_mem v hi]
      exact (mem_supportSet v i).mp ((hsupp (supportSet v) S hS).1 hi)
    rw [outerVecFamily_def, Set.mem_ofPred_eq, heq]
    exact (hsupp (supportSet v) S hS).2
  · intro v z hz i
    rw [psiA_def, PMF.mem_support_map_iff] at hz
    rcases hz with ⟨S, _, rfl⟩
    rw [maskVec_def]
    dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro i s hs
    obtain ⟨s₀, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hs
    refine (hcond i).trans ?_
    rw [alphaCRSCondSelectProb_def, crsCondMemProb_def]
    have hcoord_eq : ∀ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
        alphaCRSCoordProb (psiA χ) (ProbabilityTheory.extendProfile i s₀.succ vo) i =
          crsMemProb χ (boolVecToFinset
            (ProbabilityTheory.extendProfile i true (fun j ↦ decide (vo j ≠ 0)))) i := by
      intro vo
      rw [alphaCRSCoordProb_psiA_of_ne_zero (by simp)]
      congr 1
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    simp_rw [hcoord_eq]
    rw [otherTypeDist_mixed_collapse p y hy0 hy1 i
      (fun wo ↦ crsMemProb χ (boolVecToFinset (ProbabilityTheory.extendProfile i true wo)) i)]
  · intro u v huv i hi
    by_cases hvi : v i = 0
    · have hui : u i = 0 := hi.trans hvi
      have hcoord_supp : ∀ w : I → Fin (B + 1), ∀ z ∈ (psiA χ w).support,
          z i = 0 ∨ z i = w i := by
        intro w z hz
        rw [psiA_def, PMF.mem_support_map_iff] at hz
        rcases hz with ⟨S, _, rfl⟩
        rw [maskVec_def]
        dsimp only
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      rw [alphaCRSCoordProb_zero_eq_one (psiA χ) v i (hcoord_supp v) hvi,
        alphaCRSCoordProb_zero_eq_one (psiA χ) u i (hcoord_supp u) hui]
    · have hui : u i ≠ 0 := by rwa [hi]
      rw [alphaCRSCoordProb_psiA_of_ne_zero hvi,
        alphaCRSCoordProb_psiA_of_ne_zero hui]
      exact hmono (supportSet_mono huv) i ((mem_supportSet u i).mpr hui)

end OuterCRS

/-! ### Start-time CRS $\psi^b$ and Lemma 3 -/

section StartTimeCRS

variable {I : Type*} {B C : ℕ}

/-- Extended item cost on `[0; B] = Fin (B + 1)`: `0` when unselected (`s = 0`) and `c i s'`
when `s = s'.succ`. -/
def extItemCost (c : I → Fin B → ℕ) (i : I) (s : Fin (B + 1)) : ℕ :=
  Fin.cases 0 (c i) s

/-- Unfolding formula for `extItemCost`. -/
lemma extItemCost_def (c : I → Fin B → ℕ) (i : I) (s : Fin (B + 1)) :
    extItemCost c i s = Fin.cases 0 (c i) s := by
  unfold extItemCost
  rfl

/-- Evaluating `extItemCost` at `0` gives `0`. -/
@[simp, grind =]
lemma extItemCost_zero (c : I → Fin B → ℕ) (i : I) :
    extItemCost c i 0 = 0 := by
  rw [extItemCost_def]
  rfl

/-- Evaluating `extItemCost` at `s.succ` gives `c i s`. -/
@[simp, grind =]
lemma extItemCost_succ (c : I → Fin B → ℕ) (i : I) (s : Fin B) :
    extItemCost c i s.succ = c i s := by
  rw [extItemCost_def]
  rfl

/-- `extItemCost c i` is monotone under Assumption 1 (`Monotone (c i)`). -/
lemma extItemCost_mono {c : I → Fin B → ℕ} {i : I} (hc : Monotone (c i)) :
    Monotone (extItemCost c i) := by
  intro s₁ s₂ hs
  revert hs
  refine Fin.cases ?_ (fun a₁ ↦ ?_) s₁
  · intro _; simp
  · refine Fin.cases ?_ (fun a₂ ↦ ?_) s₂
    · intro hs; exact absurd hs (not_le_of_gt (Fin.succ_pos a₁))
    · intro hs
      simp only [extItemCost_succ]
      exact hc (Fin.succ_le_succ_iff.mp hs)

/-- Conditional starting-time distribution `t(i)` drawing `t` with probability `y(i, t) / ȳ(i)`
when `0 < ȳ(i)` and defaulting to `C` when `ȳ(i) = 0`. -/
noncomputable def startTimePMF (y : I → Fin (C + 1) → ℝ)
    (hy0 : ∀ i t, 0 ≤ y i t) (i : I) : PMF (Fin (C + 1)) :=
  if hpos : 0 < scheduleMarginal y i then
    PMF.ofFintype (fun t : Fin (C + 1) ↦ ENNReal.ofReal (y i t / scheduleMarginal y i)) (by
      have hnn : ∀ t : Fin (C + 1), 0 ≤ y i t / scheduleMarginal y i :=
        fun t ↦ div_nonneg (hy0 i t) hpos.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hnn t), ← Finset.sum_div,
        ← scheduleMarginal_def, div_self hpos.ne', ENNReal.ofReal_one])
  else
    PMF.pure ⟨C, Nat.lt_succ_self C⟩

/-- Unfolding formula for `startTimePMF`. -/
lemma startTimePMF_def (y : I → Fin (C + 1) → ℝ)
    (hy0 : ∀ i t, 0 ≤ y i t) (i : I) :
    startTimePMF y hy0 i =
      if hpos : 0 < scheduleMarginal y i then
        PMF.ofFintype (fun t : Fin (C + 1) ↦ ENNReal.ofReal (y i t / scheduleMarginal y i)) (by
          have hnn : ∀ t : Fin (C + 1), 0 ≤ y i t / scheduleMarginal y i :=
            fun t ↦ div_nonneg (hy0 i t) hpos.le
          rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hnn t), ← Finset.sum_div,
            ← scheduleMarginal_def, div_self hpos.ne', ENNReal.ofReal_one])
      else
        PMF.pure ⟨C, Nat.lt_succ_self C⟩ := by
  unfold startTimePMF
  rfl

private lemma scheduleMarginal_mul_startTimeProb_le
    (y : I → Fin (C + 1) → ℝ) (hy0 : ∀ i t, 0 ≤ y i t) (i : I) (k : ℕ) :
    scheduleMarginal y i *
      (∑ t : Fin (C + 1), if t.val ≤ k then (startTimePMF y hy0 i t).toReal else 0) =
      schedulePrefixSum y i k := by
  rw [startTimePMF_def, schedulePrefixSum_def]
  by_cases hpos : 0 < scheduleMarginal y i
  · simp only [hpos, ↓reduceDIte, PMF.ofFintype_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases htk : t.val ≤ k
    · simp only [htk, ↓reduceIte,
        ENNReal.toReal_ofReal (div_nonneg (hy0 i t) hpos.le)]
      exact mul_div_cancel₀ _ hpos.ne'
    · simp [htk]
  · simp only [hpos, ↓reduceDIte]
    have hzero : scheduleMarginal y i = 0 :=
      le_antisymm (not_lt.mp hpos) (scheduleMarginal_nonneg hy0 i)
    rw [hzero, zero_mul]
    rw [scheduleMarginal_def, Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ hy0 i t)] at hzero
    refine (Finset.sum_eq_zero fun t _ ↦ ?_).symm
    simp [hzero t (Finset.mem_univ t)]

/-- Deterministic start-time threshold selection given start-time vector `t : I → Fin (C + 1)`. -/
def psiBDet [Fintype I] [DecidableEq I] (c : I → Fin B → ℕ)
    (v : I → Fin (B + 1)) (t : I → Fin (C + 1)) : I → Fin (B + 1) :=
  fun i ↦
    if v i ≠ 0 ∧
        (∑ i' ∈ Finset.univ.erase i,
          if (t i').val ≤ (t i).val then extItemCost c i' (v i') else 0) ≤ (t i).val then
      v i
    else
      0

/-- Unfolding formula for `psiBDet`. -/
lemma psiBDet_def [Fintype I] [DecidableEq I] (c : I → Fin B → ℕ)
    (v : I → Fin (B + 1)) (t : I → Fin (C + 1)) :
    psiBDet c v t = fun i ↦
      if v i ≠ 0 ∧
          (∑ i' ∈ Finset.univ.erase i,
            if (t i').val ≤ (t i).val then extItemCost c i' (v i') else 0) ≤ (t i).val then
        v i
      else
        0 := by
  unfold psiBDet
  rfl

/-- Start-time contention resolution scheme $\psi^b$ sampling independent start times
`t ~ prodPMF (startTimePMF y hy0)` and applying `psiBDet c v t`. -/
noncomputable def psiB [Fintype I] [DecidableEq I] (c : I → Fin B → ℕ)
    (y : I → Fin (C + 1) → ℝ) (hy0 : ∀ i t, 0 ≤ y i t)
    (v : I → Fin (B + 1)) : PMF (I → Fin (B + 1)) :=
  (ProbabilityTheory.prodPMF (startTimePMF y hy0)).map (psiBDet c v)

/-- Unfolding formula for `psiB`. -/
lemma psiB_def [Fintype I] [DecidableEq I] (c : I → Fin B → ℕ)
    (y : I → Fin (C + 1) → ℝ) (hy0 : ∀ i t, 0 ≤ y i t)
    (v : I → Fin (B + 1)) :
    psiB c y hy0 v = (ProbabilityTheory.prodPMF (startTimePMF y hy0)).map (psiBDet c v) := by
  unfold psiB
  rfl

private lemma markov_nat_sum_gt {α : Type*} [Fintype α] {q : α → ℝ} (hq : ∀ a, 0 ≤ q a)
    {X : α → ℝ} (hX : ∀ a, 0 ≤ X a) {thresh : ℝ}
    {E : α → Prop} [DecidablePred E] (himp : ∀ a, E a → thresh ≤ X a) :
    thresh * (∑ a : α, if E a then q a else 0) ≤ ∑ a : α, q a * X a := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases hEa : E a
  · simp only [hEa, ↓reduceIte]
    rw [mul_comm thresh]
    exact mul_le_mul_of_nonneg_left (himp a hEa) (hq a)
  · simp only [hEa, ↓reduceIte, mul_zero]
    exact mul_nonneg (hq a) (hX a)

private lemma trunc_sum_ge_of_sum_gt {ι : Type*} (S : Finset ι) (a : ι → ℕ) {k : ℕ}
    (hgt : k < ∑ j ∈ S, a j) :
    (k : ℝ) ≤ ∑ j ∈ S, (min (a j) k : ℝ) := by
  by_cases hex : ∃ j ∈ S, k < a j
  · obtain ⟨j₀, hj₀, hgt₀⟩ := hex
    have hle : (k : ℝ) ≤ (min (a j₀) k : ℝ) := by
      have hm : min (a j₀) k = k := min_eq_right (le_of_lt hgt₀)
      exact_mod_cast hm.ge
    exact hle.trans (Finset.single_le_sum (fun _ _ ↦ le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hj₀)
  · push Not at hex
    have hmin_eq : ∑ j ∈ S, (min (a j) k : ℝ) = ((∑ j ∈ S, a j : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hm : min (a j) k = a j := min_eq_left (hex j hj)
      exact_mod_cast hm
    rw [hmin_eq]
    exact_mod_cast le_of_lt hgt

private lemma expect_min_extItemCost_eq (p : I → PMF (Fin B))
    (c : I → Fin B → ℕ) (yi : ℝ) (hy0 : 0 ≤ yi) (hy1 : yi ≤ 1) (i : I) (k : ℕ) :
    (∑ a : Fin (B + 1),
      (mixedCoordPMF (p i) yi hy0 hy1 a).toReal * (min (extItemCost c i a) k : ℝ)) =
      yi * expectedTruncCost p c i k := by
  rw [Fin.sum_univ_succ, expectedTruncCost_def, Finset.mul_sum]
  simp only [extItemCost_zero, Nat.cast_zero, min_eq_left (Nat.cast_nonneg k), mul_zero,
    zero_add, extItemCost_succ, mixedCoordPMF_succ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hy0]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

private def psiBBad [Fintype I] [DecidableEq I] (c : I → Fin B → ℕ)
    (i : I) (s₀ : Fin B)
    (vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i)
    (t : I → Fin (C + 1)) : Prop :=
  (t i).val < ∑ i' ∈ Finset.univ.erase i,
    if (t i').val ≤ (t i).val then
      extItemCost c i' (ProbabilityTheory.extendProfile i s₀.succ vo i')
    else 0

private instance instDecidablePsiBBad [Fintype I] [DecidableEq I] (c : I → Fin B → ℕ)
    (i : I) (s₀ : Fin B)
    (vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i)
    (t : I → Fin (C + 1)) : Decidable (psiBBad c i s₀ vo t) :=
  inferInstanceAs (Decidable (_ < _))

private lemma sum_otherTypeDist_mul_single [Fintype I] [DecidableEq I] {α : Type*} [Fintype α]
    (q : I → PMF α) (i i' : I) (hne : i' ≠ i) (g : α → ℝ) :
    (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ α) i,
      ProbabilityTheory.otherTypeDist (fun j a ↦ (q j a).toReal) i vo *
        g (vo ⟨i', hne⟩)) =
      ∑ a : α, (q i' a).toReal * g a := by
  let j' : {j : I // j ≠ i} := ⟨i', hne⟩
  let f : {j : I // j ≠ i} → α → ℝ :=
    fun j a ↦ if j = j' then (q i' a).toReal * g a else (q j.1 a).toReal
  have hterm : ∀ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ α) i,
      ProbabilityTheory.otherTypeDist (fun j a ↦ (q j a).toReal) i vo * g (vo j') =
        ∏ j : {j : I // j ≠ i}, f j (vo j) := by
    intro vo
    simp only [ProbabilityTheory.otherTypeDist_apply, f]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j')]
    have herase : (∏ j ∈ Finset.univ.erase j',
        if j = j' then (q i' (vo j)).toReal * g (vo j) else (q j.1 (vo j)).toReal) =
        ∏ j ∈ Finset.univ.erase j', (q j.1 (vo j)).toReal := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ j' := (Finset.mem_erase.mp hj).1
      simp only [hjne, ↓reduceIte]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j')]
    rw [herase]
    dsimp only [j']
    simp only [↓reduceIte]
    ring
  rw [Finset.sum_congr rfl fun vo _ ↦ hterm vo]
  have hprod : (∑ vo : ∀ j : {j : I // j ≠ i}, α, ∏ j : {j : I // j ≠ i}, f j (vo j)) =
      ∏ j : {j : I // j ≠ i}, ∑ a : α, f j a := (Fintype.prod_sum f).symm
  change (∑ vo : ∀ j : {j : I // j ≠ i}, α, ∏ j : {j : I // j ≠ i}, f j (vo j)) = _
  rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j')]
  have hrest : (∏ j ∈ Finset.univ.erase j', ∑ a : α, f j a) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hjne : j ≠ j' := (Finset.mem_erase.mp hj).1
    simp only [f, hjne, ↓reduceIte]
    exact (q j.1).isProbDist_toProbDist.sum_eq_one
  rw [hrest, mul_one]
  simp [f]

private noncomputable def psiBBadCond [Fintype I] [DecidableEq I]
    (q : I → PMF (Fin (B + 1))) (pt : I → PMF (Fin (C + 1)))
    (c : I → Fin B → ℕ) (i : I) (s₀ : Fin B) (kFin : Fin (C + 1)) : ℝ :=
  ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
    ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
      (∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
        if psiBBad c i s₀ vo (ProbabilityTheory.extendProfile i kFin tOther) then
          ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther
        else 0)

private noncomputable def psiBExpTruncAt [Fintype I] [DecidableEq I]
    (q : I → PMF (Fin (B + 1))) (pt : I → PMF (Fin (C + 1)))
    (c : I → Fin B → ℕ) (i : I) (s₀ : Fin B) (kFin : Fin (C + 1)) (T : ℕ) : ℝ :=
  ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
    ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
      (∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
        ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther *
          (∑ i' ∈ Finset.univ.erase i,
            if (ProbabilityTheory.extendProfile i kFin tOther i').val ≤ T then
              (min (extItemCost c i'
                (ProbabilityTheory.extendProfile i s₀.succ vo i')) T : ℝ)
            else 0))

private lemma psiB_expTruncAt_le [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) {C : ℕ} {β : ℝ}
    {y : I → Fin (C + 1) → ℝ} (hy0 : ∀ i t, 0 ≤ y i t)
    (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
    (hy_c1 : ∀ t : Fin (C + 1),
      ∑ i, expectedTruncCost p c i t.val * schedulePrefixSum y i t.val ≤
        min β (1 / 4) * (2 * (t.val : ℝ)))
    (q : I → PMF (Fin (B + 1)))
    (hq : ∀ j, q j = mixedCoordPMF (p j) (scheduleMarginal y j)
      (scheduleMarginal_nonneg hy0 j) (hy_marg1 j))
    (pt : I → PMF (Fin (C + 1))) (hpt : pt = startTimePMF y hy0)
    (i : I) (s₀ : Fin B) (kFin T : Fin (C + 1)) :
    psiBExpTruncAt q pt c i s₀ kFin T.val ≤ min (2 * β) (1 / 2) * (T.val : ℝ) := by
  dsimp only [psiBExpTruncAt]
  have hswap : (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
      ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
        (∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
          ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther *
            (∑ i' ∈ Finset.univ.erase i,
              if (ProbabilityTheory.extendProfile i kFin tOther i').val ≤ T.val then
                (min (extItemCost c i'
                  (ProbabilityTheory.extendProfile i s₀.succ vo i')) T.val : ℝ)
              else 0))) =
      ∑ i' ∈ Finset.univ.erase i,
        (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
          ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
            (min (extItemCost c i'
              (ProbabilityTheory.extendProfile i s₀.succ vo i')) T.val : ℝ)) *
        (∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
          ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther *
            (if (ProbabilityTheory.extendProfile i kFin tOther i').val ≤ T.val then
              (1 : ℝ) else 0)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, tOther]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun i' _ ↦ ?_
    refine Finset.sum_congr (M := ℝ) rfl fun tOther _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr (M := ℝ) rfl fun vo _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  have hmarg_vo : ∀ i' ∈ Finset.univ.erase i,
      (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
        ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
          (min (extItemCost c i'
            (ProbabilityTheory.extendProfile i s₀.succ vo i')) T.val : ℝ)) =
        scheduleMarginal y i' * expectedTruncCost p c i' T.val := by
    intro i' hi'
    have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
    have h1 : (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
        ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
          (min (extItemCost c i'
            (ProbabilityTheory.extendProfile i s₀.succ vo i')) T.val : ℝ)) =
        ∑ a : Fin (B + 1), (q i' a).toReal * (min (extItemCost c i' a) T.val : ℝ) := by
      have hrew := sum_otherTypeDist_mul_single q i i' hne
        (fun a : Fin (B + 1) ↦ (min (extItemCost c i' a) T.val : ℝ))
      simpa only [ProbabilityTheory.extendProfile_ne hne] using hrew
    rw [h1, hq i']
    exact expect_min_extItemCost_eq p c (scheduleMarginal y i')
      (scheduleMarginal_nonneg hy0 i') (hy_marg1 i') i' T.val
  have hmarg_to : ∀ i' ∈ Finset.univ.erase i,
      (∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
        ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther *
          (if (ProbabilityTheory.extendProfile i kFin tOther i').val ≤ T.val then
            (1 : ℝ) else 0)) =
        ∑ t' : Fin (C + 1),
          if t'.val ≤ T.val then (pt i' t').toReal else 0 := by
    intro i' hi'
    have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
    have h1 := sum_otherTypeDist_mul_single pt i i' hne
      (fun t' : Fin (C + 1) ↦ if t'.val ≤ T.val then (1 : ℝ) else 0)
    simp_rw [ProbabilityTheory.extendProfile_ne hne]
    rw [h1]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    split_ifs <;> ring
  have hsum_erase : (∑ i' ∈ Finset.univ.erase i,
      (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
        ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
          (min (extItemCost c i'
            (ProbabilityTheory.extendProfile i s₀.succ vo i')) T.val : ℝ)) *
      (∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
        ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther *
          (if (ProbabilityTheory.extendProfile i kFin tOther i').val ≤ T.val then
            (1 : ℝ) else 0))) ≤
      ∑ i' : I, expectedTruncCost p c i' T.val * schedulePrefixSum y i' T.val := by
    have hrew : ∀ i' ∈ Finset.univ.erase i,
        (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
          ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
            (min (extItemCost c i'
              (ProbabilityTheory.extendProfile i s₀.succ vo i')) T.val : ℝ)) *
        (∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
          ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther *
            (if (ProbabilityTheory.extendProfile i kFin tOther i').val ≤ T.val then
              (1 : ℝ) else 0)) =
          expectedTruncCost p c i' T.val * schedulePrefixSum y i' T.val := by
      intro i' hi'
      rw [hmarg_vo i' hi', hmarg_to i' hi', hpt,
        ← scheduleMarginal_mul_startTimeProb_le y hy0 i' T.val]
      ring
    rw [Finset.sum_congr rfl hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ ↦ ?_
    refine mul_nonneg (expectedTruncCost_nonneg p c j T.val) ?_
    rw [schedulePrefixSum_def]
    exact Finset.sum_nonneg fun t' _ ↦ by split_ifs; exacts [hy0 j t', le_rfl]
  have hc1T := hy_c1 T
  have h2min : min β (1 / 4) * (2 * (T.val : ℝ)) =
      min (2 * β) (1 / 2) * (T.val : ℝ) := by
    rcases le_total β (1 / 4) with hle | hge
    · rw [min_eq_left hle, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right hge, min_eq_right (by linarith)]
      ring
  linarith

private lemma psiB_pointwise_markov [Fintype I] [DecidableEq I]
    (c : I → Fin B → ℕ) (i : I) (s₀ : Fin B)
    (vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i)
    (t : I → Fin (C + 1)) :
    ((t i).val : ℝ) * (if psiBBad c i s₀ vo t then (1 : ℝ) else 0) ≤
      ∑ i' ∈ Finset.univ.erase i,
        if (t i').val ≤ (t i).val then
          (min (extItemCost c i'
            (ProbabilityTheory.extendProfile i s₀.succ vo i')) (t i).val : ℝ)
        else 0 := by
  by_cases hbad : psiBBad c i s₀ vo t
  · simp only [hbad, ↓reduceIte, mul_one]
    have hgt : (t i).val < ∑ i' ∈ Finset.univ.erase i,
        if (t i').val ≤ (t i).val then
          extItemCost c i' (ProbabilityTheory.extendProfile i s₀.succ vo i')
        else 0 := hbad
    have htr := trunc_sum_ge_of_sum_gt (Finset.univ.erase i)
      (fun i' ↦ if (t i').val ≤ (t i).val then
        extItemCost c i' (ProbabilityTheory.extendProfile i s₀.succ vo i')
      else 0) hgt
    refine htr.trans_eq (Finset.sum_congr rfl fun i' _ ↦ ?_)
    split_ifs <;> simp
  · simp only [hbad, ↓reduceIte, mul_zero]
    exact Finset.sum_nonneg fun i' _ ↦ by
      split_ifs; exacts [le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _), le_rfl]

private lemma psiB_pointwise_zero_le [Fintype I] [DecidableEq I]
    (c : I → Fin B → ℕ) (i : I) (s₀ : Fin B)
    (vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i)
    (t : I → Fin (C + 1)) (hti : (t i).val = 0) :
    (if psiBBad c i s₀ vo t then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.univ.erase i,
        if (t j).val ≤ 1 then
          (min (extItemCost c j
            (ProbabilityTheory.extendProfile i s₀.succ vo j)) (1 : ℕ) : ℝ)
        else 0 := by
  by_cases hbad : psiBBad c i s₀ vo t
  · simp only [hbad, ↓reduceIte]
    have hgt : 0 < ∑ i' ∈ Finset.univ.erase i,
        if (t i').val ≤ 0 then
          extItemCost c i' (ProbabilityTheory.extendProfile i s₀.succ vo i')
        else 0 := by
      simpa only [psiBBad, hti] using hbad
    obtain ⟨i', hi', hpos'⟩ :=
      (Finset.sum_pos_iff_of_nonneg fun x _ ↦ Nat.zero_le _).mp hgt
    have hle' : (t i').val ≤ 0 := by
      by_contra h
      simp [h] at hpos'
    simp only [hle', ↓reduceIte] at hpos'
    have hle1 : (t i').val ≤ 1 := by omega
    have h1 : (1 : ℝ) ≤ (min (extItemCost c i'
        (ProbabilityTheory.extendProfile i s₀.succ vo i')) (1 : ℕ) : ℝ) := by
      have hm : min (extItemCost c i'
          (ProbabilityTheory.extendProfile i s₀.succ vo i')) 1 = 1 :=
        min_eq_right hpos'
      exact_mod_cast hm.ge
    have hterm1 : (1 : ℝ) ≤ if (t i').val ≤ 1 then
        (min (extItemCost c i'
          (ProbabilityTheory.extendProfile i s₀.succ vo i')) (1 : ℕ) : ℝ)
      else 0 := by
      simp only [hle1, ↓reduceIte]
      exact h1
    have hnonneg : ∀ j ∈ Finset.univ.erase i, (0 : ℝ) ≤
        if (t j).val ≤ 1 then
          (min (extItemCost c j
            (ProbabilityTheory.extendProfile i s₀.succ vo j)) (1 : ℕ) : ℝ)
        else 0 := fun j _ ↦ by
      split_ifs
      · exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact le_rfl
    exact hterm1.trans (Finset.single_le_sum hnonneg hi')
  · simp only [hbad, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ ↦ by
      split_ifs; exacts [le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _), le_rfl]

private lemma psiB_badCond_zero_le [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) {C : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {y : I → Fin (C + 1) → ℝ} (hy0 : ∀ i t, 0 ≤ y i t)
    (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
    (hy_hor : ∀ i t, C < t.val + maxItemCost c i → y i t = 0)
    (hy_c1 : ∀ t : Fin (C + 1),
      ∑ i, expectedTruncCost p c i t.val * schedulePrefixSum y i t.val ≤
        min β (1 / 4) * (2 * (t.val : ℝ)))
    (q : I → PMF (Fin (B + 1)))
    (hq : ∀ j, q j = mixedCoordPMF (p j) (scheduleMarginal y j)
      (scheduleMarginal_nonneg hy0 j) (hy_marg1 j))
    (pt : I → PMF (Fin (C + 1))) (hpt : pt = startTimePMF y hy0)
    (i : I) (s₀ : Fin B) (kFin : Fin (C + 1)) (hk0 : kFin.val = 0) :
    psiBBadCond q pt c i s₀ kFin ≤ min (2 * β) (1 / 2) := by
  rcases Nat.eq_zero_or_pos C with hC0 | hCpos
  · dsimp only [psiBBadCond]
    have hzero_bad : ∀ (vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i)
        (tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i),
        ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
          (if psiBBad c i s₀ vo (ProbabilityTheory.extendProfile i kFin tOther) then
            ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther
          else 0) = 0 := by
      intro vo tOther
      by_cases hbad : psiBBad c i s₀ vo (ProbabilityTheory.extendProfile i kFin tOther)
      · simp only [hbad, ↓reduceIte]
        have hgt : 0 < ∑ i' ∈ Finset.univ.erase i,
            if (ProbabilityTheory.extendProfile i kFin tOther i').val ≤ 0 then
              extItemCost c i' (ProbabilityTheory.extendProfile i s₀.succ vo i')
            else 0 := by
          simpa only [psiBBad, ProbabilityTheory.extendProfile_self, hk0] using hbad
        obtain ⟨i', hi', hpos'⟩ :=
          (Finset.sum_pos_iff_of_nonneg fun x _ ↦ Nat.zero_le _).mp hgt
        have hne' : i' ≠ i := (Finset.mem_erase.mp hi').1
        have hle' : (ProbabilityTheory.extendProfile i kFin tOther i').val ≤ 0 := by
          by_contra h
          simp [h] at hpos'
        simp only [hle', ↓reduceIte] at hpos'
        have hv_ne : vo ⟨i', hne'⟩ ≠ 0 := by
          intro hv0
          rw [ProbabilityTheory.extendProfile_ne hne'] at hpos'
          simp [hv0] at hpos'
        have hy_eq0 : scheduleMarginal y i' = 0 := by
          rw [scheduleMarginal_def]
          refine Finset.sum_eq_zero fun t _ ↦ hy_hor i' t ?_
          obtain ⟨s', hs'⟩ := Fin.exists_succ_eq_of_ne_zero hv_ne
          rw [ProbabilityTheory.extendProfile_ne hne', ← hs', extItemCost_succ] at hpos'
          have hle_max : c i' s' ≤ maxItemCost c i' := by
            rw [maxItemCost_def]
            exact Finset.le_sup (Finset.mem_univ s')
          omega
        have hq0 : (q i' (vo ⟨i', hne'⟩)).toReal = 0 := by
          obtain ⟨s', hs'⟩ := Fin.exists_succ_eq_of_ne_zero hv_ne
          simp [hq i', ← hs', hy_eq0]
        have hother0 : ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨i', hne'⟩) hq0
        rw [hother0, zero_mul]
      · simp [hbad]
    simp_rw [Finset.mul_sum, hzero_bad, Finset.sum_const_zero]
    exact le_min (by linarith) (by norm_num)
  · let oneFin : Fin (C + 1) := ⟨1, Nat.succ_lt_succ hCpos⟩
    have hle_exp1 : psiBBadCond q pt c i s₀ kFin ≤ psiBExpTruncAt q pt c i s₀ kFin 1 := by
      dsimp only [psiBBadCond, psiBExpTruncAt]
      refine Finset.sum_le_sum fun vo _ ↦ mul_le_mul_of_nonneg_left ?_
        (ProbabilityTheory.otherTypeDist_nonneg (fun j _ ↦ ENNReal.toReal_nonneg) i vo)
      refine Finset.sum_le_sum fun tOther _ ↦ ?_
      have hpt_nn : 0 ≤ ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther :=
        ProbabilityTheory.otherTypeDist_nonneg (fun j _ ↦ ENNReal.toReal_nonneg) i tOther
      have hpw := psiB_pointwise_zero_le c i s₀ vo
        (ProbabilityTheory.extendProfile i kFin tOther)
        (by simp [hk0])
      have hmul := mul_le_mul_of_nonneg_left hpw hpt_nn
      by_cases hbad : psiBBad c i s₀ vo (ProbabilityTheory.extendProfile i kFin tOther)
      · simp only [hbad, ↓reduceIte, mul_one] at hmul ⊢
        exact hmul
      · simp only [hbad, ↓reduceIte, mul_zero] at hmul ⊢
        exact hmul
    have hc1_1 := psiB_expTruncAt_le p c hy0 hy_marg1 hy_c1 q hq pt hpt i s₀ kFin oneFin
    simpa [oneFin] using hle_exp1.trans hc1_1

private lemma psiB_badCond_pos_le [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) {C : ℕ} {β : ℝ}
    {y : I → Fin (C + 1) → ℝ} (hy0 : ∀ i t, 0 ≤ y i t)
    (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
    (hy_c1 : ∀ t : Fin (C + 1),
      ∑ i, expectedTruncCost p c i t.val * schedulePrefixSum y i t.val ≤
        min β (1 / 4) * (2 * (t.val : ℝ)))
    (q : I → PMF (Fin (B + 1)))
    (hq : ∀ j, q j = mixedCoordPMF (p j) (scheduleMarginal y j)
      (scheduleMarginal_nonneg hy0 j) (hy_marg1 j))
    (pt : I → PMF (Fin (C + 1))) (hpt : pt = startTimePMF y hy0)
    (i : I) (s₀ : Fin B) (kFin : Fin (C + 1)) (hkpos : 0 < kFin.val) :
    psiBBadCond q pt c i s₀ kFin ≤ min (2 * β) (1 / 2) := by
  have hk_real_pos : (0 : ℝ) < (kFin.val : ℝ) := Nat.cast_pos.mpr hkpos
  have hinner : ∀ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
      (kFin.val : ℝ) *
        (∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
          if psiBBad c i s₀ vo (ProbabilityTheory.extendProfile i kFin tOther) then
            ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther
          else 0) ≤
      ∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
        ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther *
          (∑ i' ∈ Finset.univ.erase i,
            if (ProbabilityTheory.extendProfile i kFin tOther i').val ≤ kFin.val then
              (min (extItemCost c i'
                (ProbabilityTheory.extendProfile i s₀.succ vo i')) kFin.val : ℝ)
            else 0) := by
    intro vo
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun tOther _ ↦ ?_
    have hpt_nn : 0 ≤ ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther :=
      ProbabilityTheory.otherTypeDist_nonneg (fun j _ ↦ ENNReal.toReal_nonneg) i tOther
    have hpw := psiB_pointwise_markov c i s₀ vo (ProbabilityTheory.extendProfile i kFin tOther)
    simp only [ProbabilityTheory.extendProfile_self] at hpw
    have hmul := mul_le_mul_of_nonneg_left hpw hpt_nn
    by_cases hbad : psiBBad c i s₀ vo (ProbabilityTheory.extendProfile i kFin tOther)
    · simp only [hbad, ↓reduceIte, mul_one] at hmul ⊢
      linarith
    · simp only [hbad, ↓reduceIte, mul_zero] at hmul ⊢
      exact hmul
  have hmul_le : (kFin.val : ℝ) * psiBBadCond q pt c i s₀ kFin ≤
      psiBExpTruncAt q pt c i s₀ kFin kFin.val := by
    dsimp only [psiBBadCond, psiBExpTruncAt]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun vo _ ↦ ?_
    rw [← mul_assoc, mul_comm (kFin.val : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hinner vo)
      (ProbabilityTheory.otherTypeDist_nonneg (fun j _ ↦ ENNReal.toReal_nonneg) i vo)
  have hc1k := psiB_expTruncAt_le p c hy0 hy_marg1 hy_c1 q hq pt hpt i s₀ kFin kFin
  have hmul_le' : (kFin.val : ℝ) * psiBBadCond q pt c i s₀ kFin ≤
      (kFin.val : ℝ) * min (2 * β) (1 / 2) := by linarith
  exact le_of_mul_le_mul_left hmul_le' hk_real_pos

private lemma psiB_badCond_le [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) {C : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {y : I → Fin (C + 1) → ℝ} (hy0 : ∀ i t, 0 ≤ y i t)
    (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
    (hy_hor : ∀ i t, C < t.val + maxItemCost c i → y i t = 0)
    (hy_c1 : ∀ t : Fin (C + 1),
      ∑ i, expectedTruncCost p c i t.val * schedulePrefixSum y i t.val ≤
        min β (1 / 4) * (2 * (t.val : ℝ)))
    (q : I → PMF (Fin (B + 1)))
    (hq : ∀ j, q j = mixedCoordPMF (p j) (scheduleMarginal y j)
      (scheduleMarginal_nonneg hy0 j) (hy_marg1 j))
    (pt : I → PMF (Fin (C + 1))) (hpt : pt = startTimePMF y hy0)
    (i : I) (s₀ : Fin B) (kFin : Fin (C + 1)) :
    psiBBadCond q pt c i s₀ kFin ≤ min (2 * β) (1 / 2) := by
  rcases Nat.eq_zero_or_pos kFin.val with hk0 | hkpos
  · exact psiB_badCond_zero_le p c hβ hy0 hy_marg1 hy_hor hy_c1 q hq pt hpt i s₀ kFin hk0
  · exact psiB_badCond_pos_le p c hy0 hy_marg1 hy_c1 q hq pt hpt i s₀ kFin hkpos

private lemma psiB_condSelectProb_ge [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (p : I → PMF (Fin B))
    (c : I → Fin B → ℕ) {C : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {y : I → Fin (C + 1) → ℝ}
    (hy : IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y)
    (hy0 : ∀ i t, 0 ≤ y i t) (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
    (i : I) (s₀ : Fin B) :
    1 - min (2 * β) (1 / 2) ≤
      alphaCRSCondSelectProb (psiB c y hy0)
        (fun j ↦ mixedCoordPMF (p j) (scheduleMarginal y j)
          (scheduleMarginal_nonneg hy0 j) (hy_marg1 j))
        i s₀.succ := by
  rw [isScaledP1Feasible_def] at hy
  have hy_hor : ∀ i t, C < t.val + maxItemCost c i → y i t = 0 := hy.2.1
  have hy_c1 := hy.2.2.2.2
  generalize hq : (fun j ↦ mixedCoordPMF (p j) (scheduleMarginal y j)
    (scheduleMarginal_nonneg hy0 j) (hy_marg1 j)) = q
  generalize hpt : startTimePMF y hy0 = pt
  have hq_apply : ∀ j, q j = mixedCoordPMF (p j) (scheduleMarginal y j)
      (scheduleMarginal_nonneg hy0 j) (hy_marg1 j) := fun j ↦ by rw [← hq]
  have hcoord_ge : ∀ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
      1 - (∑ t : I → Fin (C + 1),
        if psiBBad c i s₀ vo t then (ProbabilityTheory.prodPMF pt t).toReal else 0) ≤
        alphaCRSCoordProb (psiB c y hy0) (ProbabilityTheory.extendProfile i s₀.succ vo) i := by
    intro vo
    rw [alphaCRSCoordProb_def, psiB_def, hpt]
    have h1 : (∑ z : I → Fin (B + 1),
        if z i = ProbabilityTheory.extendProfile i s₀.succ vo i then
          ((ProbabilityTheory.prodPMF pt).map
            (psiBDet c (ProbabilityTheory.extendProfile i s₀.succ vo)) z).toReal
        else 0) =
        ∑ z : I → Fin (B + 1),
          ((ProbabilityTheory.prodPMF pt).map
            (psiBDet c (ProbabilityTheory.extendProfile i s₀.succ vo)) z).toReal *
            (if z i = s₀.succ then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [ProbabilityTheory.extendProfile_self]
      split_ifs <;> ring
    rw [h1, sum_pmf_map_toReal]
    have hsum1 : (∑ t : I → Fin (C + 1), (ProbabilityTheory.prodPMF pt t).toReal) = 1 :=
      (ProbabilityTheory.prodPMF pt).isProbDist_toProbDist.sum_eq_one
    have hcomp : (∑ t : I → Fin (C + 1),
        (ProbabilityTheory.prodPMF pt t).toReal *
          (if psiBDet c (ProbabilityTheory.extendProfile i s₀.succ vo) t i = s₀.succ then
            (1 : ℝ) else 0)) +
        (∑ t : I → Fin (C + 1),
          if psiBBad c i s₀ vo t then (ProbabilityTheory.prodPMF pt t).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      conv_rhs => rw [← hsum1]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hbad : psiBBad c i s₀ vo t
      · have hnot : ¬ (∑ i' ∈ Finset.univ.erase i,
            if (t i').val ≤ (t i).val then
              extItemCost c i' (ProbabilityTheory.extendProfile i s₀.succ vo i')
            else 0) ≤ (t i).val := Nat.not_le.mpr hbad
        simp only [hbad, psiBDet_def, ProbabilityTheory.extendProfile_self,
          hnot, and_false, ↓reduceIte, (Fin.succ_ne_zero s₀).symm, mul_zero, zero_add]
      · have hok : (∑ i' ∈ Finset.univ.erase i,
            if (t i').val ≤ (t i).val then
              extItemCost c i' (ProbabilityTheory.extendProfile i s₀.succ vo i')
            else 0) ≤ (t i).val := Nat.le_of_not_lt hbad
        simp only [hbad, psiBDet_def, ProbabilityTheory.extendProfile_self,
          Fin.succ_ne_zero s₀, ne_eq, not_false_eq_true, hok, and_true, ↓reduceIte,
          mul_one, add_zero]
    linarith
  have hother_sum1 : (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
      ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo) = 1 := by
    simpa [PMF.toProbDist_apply] using
      ProbabilityTheory.sum_otherTypeDist (fun j ↦ (q j).isProbDist_toProbDist) i
  let badProb : ℝ :=
    ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
      ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
        (∑ t : I → Fin (C + 1),
          if psiBBad c i s₀ vo t then (ProbabilityTheory.prodPMF pt t).toReal else 0)
  have hcond_ge : 1 - badProb ≤ alphaCRSCondSelectProb (psiB c y hy0) q i s₀.succ := by
    rw [alphaCRSCondSelectProb_def]
    have h1 : 1 - badProb =
        ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
          ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
            (1 - (∑ t : I → Fin (C + 1),
              if psiBBad c i s₀ vo t then (ProbabilityTheory.prodPMF pt t).toReal else 0)) := by
      calc 1 - badProb
          = (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
              ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo) - badProb := by
            rw [hother_sum1]
        _ = _ := by
            dsimp only [badProb]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun vo _ ↦ by ring
    rw [h1]
    refine Finset.sum_le_sum fun vo _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hcoord_ge vo)
      (ProbabilityTheory.otherTypeDist_nonneg (fun j _ ↦ ENNReal.toReal_nonneg) i vo)
  have hbad_le : badProb ≤ min (2 * β) (1 / 2) := by
    have hbad_eq : badProb =
        ∑ kFin : Fin (C + 1), (pt i kFin).toReal * psiBBadCond q pt c i s₀ kFin := by
      dsimp only [badProb, psiBBadCond]
      have hsplit : ∀ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
          (∑ t : I → Fin (C + 1),
            if psiBBad c i s₀ vo t then (ProbabilityTheory.prodPMF pt t).toReal else 0) =
          ∑ kFin : Fin (C + 1), (pt i kFin).toReal *
            (∑ tOther : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (C + 1)) i,
              if psiBBad c i s₀ vo (ProbabilityTheory.extendProfile i kFin tOther) then
                ProbabilityTheory.otherTypeDist (fun j a ↦ (pt j a).toReal) i tOther
              else 0) := by
        intro vo
        rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes
          (Θ := fun _ : I ↦ Fin (C + 1)) i]
        refine Finset.sum_congr rfl fun kFin _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tOther _ ↦ ?_
        rw [ProbabilityTheory.toReal_prodPMF_apply]
        have hfac := ProbabilityTheory.prodTypeDist_extendProfile
          (fun j a ↦ (pt j a).toReal) i kFin tOther
        rw [ProbabilityTheory.prodTypeDist_apply] at hfac
        rw [hfac]
        split_ifs <;> ring
      simp_rw [hsplit, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun kFin _ ↦ ?_
      simp_rw [← Finset.mul_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun vo _ ↦ by ring
    rw [hbad_eq]
    have hpt1 : (∑ kFin : Fin (C + 1), (pt i kFin).toReal) = 1 :=
      (pt i).isProbDist_toProbDist.sum_eq_one
    calc (∑ kFin : Fin (C + 1), (pt i kFin).toReal * psiBBadCond q pt c i s₀ kFin)
        ≤ ∑ kFin : Fin (C + 1), (pt i kFin).toReal * min (2 * β) (1 / 2) :=
          Finset.sum_le_sum fun kFin _ ↦
            mul_le_mul_of_nonneg_left
              (psiB_badCond_le p c hβ hy0 hy_marg1 hy_hor hy_c1 q hq_apply pt hpt.symm i s₀ kFin)
              ENNReal.toReal_nonneg
      _ = min (2 * β) (1 / 2) := by rw [← Finset.sum_mul, hpt1, one_mul]
  linarith

/-- **Lemma 3**: Under Assumption 1 (`∀ i, Monotone (c i)`) and a feasible
schedule `y` for `IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y` with `0 ≤ β`, `psiB`
is a monotone `(1 - min (2 * β) (1 / 2))`-CRS on `Set.univ` with regards to
`fun i ↦ mixedCoordPMF (p i) (scheduleMarginal y i) ...`. -/
theorem psiB_isMonotoneAlphaCRS [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (p : I → PMF (Fin B))
    (c : I → Fin B → ℕ) (hc : ∀ i, Monotone (c i))
    {C : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {y : I → Fin (C + 1) → ℝ}
    (hy : IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y)
    (hy0 : ∀ i t, 0 ≤ y i t) (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1) :
    IsMonotoneAlphaCRS Set.univ
      (fun i ↦ mixedCoordPMF (p i) (scheduleMarginal y i)
        (scheduleMarginal_nonneg hy0 i) (hy_marg1 i))
      (1 - min (2 * β) (1 / 2))
      (psiB c y hy0) := by
  have hα0 : 0 ≤ 1 - min (2 * β) (1 / 2) := by
    linarith [min_le_right (2 * β) (1 / 2)]
  have hα1 : 1 - min (2 * β) (1 / 2) ≤ 1 := by
    have : 0 ≤ min (2 * β) (1 / 2) := le_min (by linarith) (by norm_num)
    linarith
  rw [isMonotoneAlphaCRS_iff, isAlphaCRS_iff]
  refine ⟨⟨⟨hα0, hα1⟩, fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩, ?_⟩
  · intro v z hz i
    rw [psiB_def, PMF.mem_support_map_iff] at hz
    rcases hz with ⟨t, _, rfl⟩
    rw [psiBDet_def]
    dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro i s hs
    obtain ⟨s₀, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hs
    exact psiB_condSelectProb_ge p c hβ hy hy0 hy_marg1 i s₀
  · intro u v huv i hi
    rw [alphaCRSCoordProb_def, alphaCRSCoordProb_def, psiB_def, psiB_def]
    have hrew : ∀ w : I → Fin (B + 1),
        (∑ z : I → Fin (B + 1),
          if z i = w i then ((ProbabilityTheory.prodPMF (startTimePMF y hy0)).map
            (psiBDet c w) z).toReal else 0) =
          ∑ t : I → Fin (C + 1),
            (ProbabilityTheory.prodPMF (startTimePMF y hy0) t).toReal *
              (if psiBDet c w t i = w i then (1 : ℝ) else 0) := by
      intro w
      have h1 : (∑ z : I → Fin (B + 1),
          if z i = w i then ((ProbabilityTheory.prodPMF (startTimePMF y hy0)).map
            (psiBDet c w) z).toReal else 0) =
          ∑ z : I → Fin (B + 1),
            ((ProbabilityTheory.prodPMF (startTimePMF y hy0)).map
              (psiBDet c w) z).toReal * (if z i = w i then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs <;> ring
      rw [h1, sum_pmf_map_toReal]
    rw [hrew v, hrew u]
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hvi : v i = 0
    · have hui : u i = 0 := hi.trans hvi
      simp [psiBDet_def, hvi, hui]
    · have hui : u i ≠ 0 := by rwa [hi]
      by_cases hselv : psiBDet c v t i = v i
      · have hsum_v : (∑ i' ∈ Finset.univ.erase i,
            if (t i').val ≤ (t i).val then extItemCost c i' (v i') else 0) ≤ (t i).val := by
          rw [psiBDet_def] at hselv
          dsimp only at hselv
          split_ifs at hselv with hcond
          · exact hcond.2
          · exact absurd hselv (Ne.symm hvi)
        have hsum_u : (∑ i' ∈ Finset.univ.erase i,
            if (t i').val ≤ (t i).val then extItemCost c i' (u i') else 0) ≤ (t i).val := by
          refine (Finset.sum_le_sum fun i' _ ↦ ?_).trans hsum_v
          split_ifs
          · exact extItemCost_mono (hc i') (huv i')
          · exact le_rfl
        have hselu : psiBDet c u t i = u i := by
          rw [psiBDet_def]
          dsimp only
          simp only [hui, hsum_u, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        simp only [hselv, hselu, ↓reduceIte, le_rfl]
      · simp only [hselv, ↓reduceIte]
        split_ifs <;> norm_num

end StartTimeCRS

/-! ### Combined CRS $\psi^c$ -/

section CombinedCRS

variable {I : Type*} {B C : ℕ}

/-- Combined contention resolution scheme $\psi^c = \text{combineCRS}_2(\psi^a, \psi^b)$ taking
the coordinatewise intersection of $\psi^a$ and $\psi^b$. -/
noncomputable def psiC [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (c : I → Fin B → ℕ)
    (y : I → Fin (C + 1) → ℝ) (hy0 : ∀ i t, 0 ≤ y i t) :
    (I → Fin (B + 1)) → PMF (I → Fin (B + 1)) :=
  combineCRS₂ (psiA χ) (psiB c y hy0)

/-- Unfolding formula for `psiC`. -/
lemma psiC_def [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (c : I → Fin B → ℕ)
    (y : I → Fin (C + 1) → ℝ) (hy0 : ∀ i t, 0 ≤ y i t) :
    psiC χ c y hy0 = combineCRS₂ (psiA χ) (psiB c y hy0) := by
  unfold psiC
  rfl

/-- **Lemma 4**: $\psi^c$ is a monotone $(1 - \min\{2\beta, 1/2\})\gamma$-CRS
on `outerVecFamily outerFamily` with regards to $h$. -/
theorem psiC_isMonotoneAlphaCRS [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (hc : ∀ i, Monotone (c i))
    {β γ : ℝ} (hβ : 0 ≤ β)
    {y : I → Fin (C + 1) → ℝ}
    (hy : IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y)
    (hy0 : ∀ i t, 0 ≤ y i t) (hy_marg1 : ∀ i, scheduleMarginal y i ≤ 1)
    {χ : Finset I → PMF (Finset I)}
    (hχ : IsMonotoneBalancedCRS outerFamily (scheduleMarginal y)
      (scheduleMarginal_nonneg hy0) hy_marg1 γ χ) :
    IsMonotoneAlphaCRS (outerVecFamily (B := B) outerFamily)
      (fun i ↦ mixedCoordPMF (p i) (scheduleMarginal y i)
        (scheduleMarginal_nonneg hy0 i) (hy_marg1 i))
      ((1 - min (2 * β) (1 / 2)) * γ)
      (psiC χ c y hy0) := by
  have ha := psiA_isMonotoneAlphaCRS p (scheduleMarginal_nonneg hy0) hy_marg1 hχ
  have hb := psiB_isMonotoneAlphaCRS p c hc hβ hy hy0 hy_marg1
  have hcomb := isMonotoneAlphaCRS_combineCRS₂ (isLowerSet_outerVecFamily hOuter)
    isLowerSet_univ ha hb
  rw [Set.inter_univ, mul_comm] at hcomb
  exact hcomb

end CombinedCRS

end Papers.arxiv_2111_06037
