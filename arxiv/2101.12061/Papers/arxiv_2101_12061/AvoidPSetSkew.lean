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

public import Papers.arxiv_2101_12061.AvoidLambdaEnum
public import Papers.arxiv_2101_12061.AvoidPSetSimple

/-!
# Section 2.2 (Part 2a): Skew-Decomposable Permutations Avoiding $\mathcal{P}$

Formalization of the `312` and `231` inflation-sum identities and Lemma 2.6 (`\label{Av1(P):21}`,
including the `n = 3` erratum disproof and sharp `n ≥ 4` classification) from Yap, Wehlau, and
Zaguia, *Permutations Avoiding Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

private lemma fin3_eq_cases {n : ℕ} (hn : n = 3) (s : Fin n) :
    s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ ∨ s = ⟨2, by omega⟩ := by
  have hs := Nat.lt_of_lt_of_eq s.isLt hn
  rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2) with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private lemma increasingPerm_congr {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (hab : a = b) :
    increasingPerm a ha = increasingPerm b hb := by
  subst hab; rfl

private lemma inflate_congr_base {σ₁ σ₂ : PatternPerm} (h : σ₁ = σ₂)
    (α : Fin σ₁.size → PatternPerm) :
    σ₁.inflate α = σ₂.inflate (fun r ↦ α (r.cast (congrArg PatternPerm.size h).symm)) := by
  subst h; rfl

private lemma patternPerm_perm_val_at_eq {π₁ π₂ : PatternPerm} (h : π₁ = π₂)
    {n i v₁ v₂ : ℕ} (hi : i < n) (hs₁ : π₁.size = n) (hs₂ : π₂.size = n)
    (h1 : ∀ x : Fin π₁.size, x.val = i → (π₁.perm x).val = v₁)
    (h2 : ∀ x : Fin π₂.size, x.val = i → (π₂.perm x).val = v₂) : v₁ = v₂ := by
  subst h
  have := h1 ⟨i, hs₁ ▸ hi⟩ rfl
  have := h2 ⟨i, hs₂ ▸ hi⟩ rfl
  omega

/-- `312[a, b, c]` equals `a ⊖ (b ⊕ c)`. -/
theorem inflate_perm312_eq_skewSum_directSum (a b c : PatternPerm) :
    (perm312.inflate (![a, b, c] : Fin perm312.size → PatternPerm)) =
      a.skewSum (b.directSum c) := by
  let γ : Fin perm21.size → PatternPerm := ![perm1, perm12]
  have h312 : perm312 = perm21.inflate γ := by
    rw [← skewSumPerm_eq_perm21_inflate]; decide
  let f : Fin perm312.size → PatternPerm := ![a, b, c]
  change perm312.inflate f = _
  rw [inflate_congr_base h312 f, inflate_assoc, perm21_inflate]
  have hγ0 : γ 0 = perm1 := rfl
  have hγ1 : γ 1 = perm12 := rfl
  have hp0 : inflatePosOffset perm21 γ 0 = 0 := inflatePosOffset_zero _ _
  have hp1 : inflatePosOffset perm21 γ 1 = 1 := by
    rw [show (1 : Fin perm21.size) = ⟨(0 : Fin perm21.size).val + 1, by decide⟩ from rfl,
      inflatePosOffset_succ, hp0]; decide
  congr 1
  · rw [inflate_congr_base hγ0, perm1_inflate]
    have hidx : (((inflateBlockEmb perm21 γ 0
        ((0 : Fin perm1.size).cast (congrArg PatternPerm.size hγ0).symm)).cast
        (congrArg PatternPerm.size h312).symm) : Fin perm312.size) = ⟨0, by decide⟩ := by
      ext; rw [Fin.val_cast, val_inflateBlockEmb, hp0]; rfl
    rw [hidx]; rfl
  · rw [inflate_congr_base hγ1, perm12_inflate]
    congr 1
    · have hidx : (((inflateBlockEmb perm21 γ 1
          ((0 : Fin perm12.size).cast (congrArg PatternPerm.size hγ1).symm)).cast
          (congrArg PatternPerm.size h312).symm) : Fin perm312.size) = ⟨1, by decide⟩ := by
        ext; rw [Fin.val_cast, val_inflateBlockEmb, hp1]; rfl
      rw [hidx]; rfl
    · have hidx : (((inflateBlockEmb perm21 γ 1
          ((1 : Fin perm12.size).cast (congrArg PatternPerm.size hγ1).symm)).cast
          (congrArg PatternPerm.size h312).symm) : Fin perm312.size) = ⟨2, by decide⟩ := by
        ext; rw [Fin.val_cast, val_inflateBlockEmb, hp1]; rfl
      rw [hidx]; rfl

/-- `231[a, b, c]` equals `(a ⊕ b) ⊖ c`. -/
theorem inflate_perm231_eq_directSum_skewSum (a b c : PatternPerm) :
    (perm231.inflate (![a, b, c] : Fin perm231.size → PatternPerm)) =
      (a.directSum b).skewSum c := by
  let γ : Fin perm21.size → PatternPerm := ![perm12, perm1]
  have h231 : perm231 = perm21.inflate γ := by
    rw [← skewSumPerm_eq_perm21_inflate]; decide
  let f : Fin perm231.size → PatternPerm := ![a, b, c]
  change perm231.inflate f = _
  rw [inflate_congr_base h231 f, inflate_assoc, perm21_inflate]
  have hγ0 : γ 0 = perm12 := rfl
  have hγ1 : γ 1 = perm1 := rfl
  have hp0 : inflatePosOffset perm21 γ 0 = 0 := inflatePosOffset_zero _ _
  have hp1 : inflatePosOffset perm21 γ 1 = 2 := by
    rw [show (1 : Fin perm21.size) = ⟨(0 : Fin perm21.size).val + 1, by decide⟩ from rfl,
      inflatePosOffset_succ, hp0]; decide
  congr 1
  · rw [inflate_congr_base hγ0, perm12_inflate]
    congr 1
    · have hidx : (((inflateBlockEmb perm21 γ 0
          ((0 : Fin perm12.size).cast (congrArg PatternPerm.size hγ0).symm)).cast
          (congrArg PatternPerm.size h231).symm) : Fin perm231.size) = ⟨0, by decide⟩ := by
        ext; rw [Fin.val_cast, val_inflateBlockEmb, hp0]; rfl
      rw [hidx]; rfl
    · have hidx : (((inflateBlockEmb perm21 γ 0
          ((1 : Fin perm12.size).cast (congrArg PatternPerm.size hγ0).symm)).cast
          (congrArg PatternPerm.size h231).symm) : Fin perm231.size) = ⟨1, by decide⟩ := by
        ext; rw [Fin.val_cast, val_inflateBlockEmb, hp0]; rfl
      rw [hidx]; rfl
  · rw [inflate_congr_base hγ1, perm1_inflate]
    have hidx : (((inflateBlockEmb perm21 γ 1
        ((0 : Fin perm1.size).cast (congrArg PatternPerm.size hγ1).symm)).cast
        (congrArg PatternPerm.size h231).symm) : Fin perm231.size) = ⟨2, by decide⟩ := by
      ext; rw [Fin.val_cast, val_inflateBlockEmb, hp1]; rfl
    rw [hidx]; rfl

/-! ### Lemma 2.6: Skew-Sum Decomposable Permutations Avoiding $\mathcal{P}$ -/

/-- Erratum for Lemma 2.6 (`\label{Av1(P):21}`): at `n = 3` there are only `3` skew-sum
decomposable permutations in `Av(\mathcal{P})` (`231, 312, 321`), not `4`, and the paper's
formula `312[1, I_{n-3}, 21]` / `231[21, I_{n-3}, 1]` requires `n ≥ 4`. -/
theorem erratum_lem2_6_size_three :
    ((permsOfSize 3).filter fun π ↦ π.IsSkewReducible ∧ π.AvoidsFinset basisP) =
      {perm231, perm312, perm321} ∧
      ((permsOfSize 3).filter fun π ↦ π.IsSkewReducible ∧ π.AvoidsFinset basisP).card = 3 ∧
      ((permsOfSize 3).filter fun π ↦ π.IsSkewReducible ∧ π.AvoidsFinset basisP).card ≠ 4 := by
  have heq : ((permsOfSize 3).filter fun π ↦ π.IsSkewReducible ∧ π.AvoidsFinset basisP) =
      {perm231, perm312, perm321} := by
    ext π
    simp only [Finset.mem_filter, mem_permsOfSize, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h3, hskew, _⟩
      rcases eq_of_size_eq_three h3 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hskew (by decide)
      · exact absurd hskew (by decide)
      · exact absurd hskew (by decide)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨size_perm231, by decide, avoidsFinset_of_size_lt (fun σ hσ ↦ ?_)⟩
        rw [mem_basisP_iff] at hσ
        rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · refine ⟨size_perm312, by decide, avoidsFinset_of_size_lt (fun σ hσ ↦ ?_)⟩
        rw [mem_basisP_iff] at hσ
        rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · refine ⟨size_perm321, by decide, avoidsFinset_of_size_lt (fun σ hσ ↦ ?_)⟩
        rw [mem_basisP_iff] at hσ
        rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc : ({perm231, perm312, perm321} : Finset PatternPerm).card = 3 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_singleton]
  exact ⟨heq, by rw [heq, hc], by rw [heq, hc]; decide⟩

/-- The finset of skew-sum decomposable permutations of size `n` avoiding $\mathcal{P}$ (`4 ≤ n`),
containing `21[1, I_{n-1}]`, `312[1, I_{n-3}, 21]`, `21[I_{n-1}, 1]`, and
`231[21, I_{n-3}, 1]`. -/
def skewDecompBasisPFinset (n : ℕ) : Finset PatternPerm :=
  if 4 ≤ n then
    { perm21.inflate (![perm1, increasingPerm (max 1 (n - 1)) (by omega)] :
        Fin perm21.size → PatternPerm),
      perm312.inflate (![perm1, increasingPerm (max 1 (n - 3)) (by omega), perm21] :
        Fin perm312.size → PatternPerm),
      perm21.inflate (![increasingPerm (max 1 (n - 1)) (by omega), perm1] :
        Fin perm21.size → PatternPerm),
      perm231.inflate (![perm21, increasingPerm (max 1 (n - 3)) (by omega), perm1] :
        Fin perm231.size → PatternPerm) }
  else ∅

theorem skewDecompBasisPFinset_def (n : ℕ) :
    skewDecompBasisPFinset n =
      if 4 ≤ n then
        { perm21.inflate (![perm1, increasingPerm (max 1 (n - 1)) (by omega)] :
            Fin perm21.size → PatternPerm),
          perm312.inflate (![perm1, increasingPerm (max 1 (n - 3)) (by omega), perm21] :
            Fin perm312.size → PatternPerm),
          perm21.inflate (![increasingPerm (max 1 (n - 1)) (by omega), perm1] :
            Fin perm21.size → PatternPerm),
          perm231.inflate (![perm21, increasingPerm (max 1 (n - 3)) (by omega), perm1] :
            Fin perm231.size → PatternPerm) }
      else ∅ := by rfl

theorem mem_skewDecompBasisPFinset_iff {n : ℕ} (hn : 4 ≤ n) (π : PatternPerm) :
    π ∈ skewDecompBasisPFinset n ↔
      π = perm21.inflate (![perm1, increasingPerm (n - 1) (by omega)] :
          Fin perm21.size → PatternPerm) ∨
      π = perm312.inflate (![perm1, increasingPerm (n - 3) (by omega), perm21] :
          Fin perm312.size → PatternPerm) ∨
      π = perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
          Fin perm21.size → PatternPerm) ∨
      π = perm231.inflate (![perm21, increasingPerm (n - 3) (by omega), perm1] :
          Fin perm231.size → PatternPerm) := by
  rw [skewDecompBasisPFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  have hn1 : increasingPerm (max 1 (n - 1)) (by omega) = increasingPerm (n - 1) (by omega) :=
    increasingPerm_congr (by omega)
  have hn3 : increasingPerm (max 1 (n - 3)) (by omega) = increasingPerm (n - 3) (by omega) :=
    increasingPerm_congr (by omega)
  have h2 : perm312.inflate (![perm1, increasingPerm (max 1 (n - 3)) (by omega), perm21] :
        Fin perm312.size → PatternPerm) =
      perm312.inflate (![perm1, increasingPerm (n - 3) (by omega), perm21] :
        Fin perm312.size → PatternPerm) := by
    refine congrArg perm312.inflate ?_
    funext r; rcases fin3_eq_cases size_perm312 r with rfl | rfl | rfl
    · rfl
    · exact hn3
    · rfl
  have h4 : perm231.inflate (![perm21, increasingPerm (max 1 (n - 3)) (by omega), perm1] :
        Fin perm231.size → PatternPerm) =
      perm231.inflate (![perm21, increasingPerm (n - 3) (by omega), perm1] :
        Fin perm231.size → PatternPerm) := by
    refine congrArg perm231.inflate ?_
    funext r; rcases fin3_eq_cases size_perm231 r with rfl | rfl | rfl
    · rfl
    · exact hn3
    · rfl
  simp only [Finset.mem_insert, Finset.mem_singleton, ← skewSumPerm_eq_perm21_inflate, hn1] at *
  rw [h2, h4]

private lemma ends_p1 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![perm1, increasingPerm (n - 1) (by omega)] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧
      (∀ x : Fin p.size, x.val = 0 → (p.perm x).val = n - 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = n - 2) := by
  have hp' : p = perm1.skewSum (increasingPerm (n - 1) (by omega)) :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  have hsz : (perm1.skewSum (increasingPerm (n - 1) (by omega))).size = n := by
    rw [size_skewSum, size_perm1, size_increasingPerm]; omega
  refine ⟨hsz, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum]
    have hx1 : x.val < perm1.size := by rw [size_perm1]; omega
    rw [dite_eq_left hx1, size_increasingPerm]
    have h0 : (perm1.perm ⟨x.val, hx1⟩).val = 0 := by
      have hlt := (perm1.perm ⟨x.val, hx1⟩).isLt
      have hs := size_perm1; omega
    omega
  · rw [val_perm_skewSum]
    have hx1 : ¬ x.val < perm1.size := by rw [size_perm1]; omega
    rw [dite_eq_right hx1, val_perm_increasingPerm]
    have hs := size_perm1; dsimp only; omega

private lemma ends_p2 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm312.inflate (![perm1, increasingPerm (n - 3) (by omega), perm21] :
      Fin perm312.size → PatternPerm)) :
    p.size = n ∧
      (∀ x : Fin p.size, x.val = 0 → (p.perm x).val = n - 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = n - 3) := by
  let β := (increasingPerm (n - 3) (by omega)).directSum perm21
  have hp' : p = perm1.skewSum β := hp.trans (inflate_perm312_eq_skewSum_directSum _ _ _)
  subst hp'
  have hβ_sz : β.size = n - 1 := by
    dsimp only [β]; rw [size_directSum, size_increasingPerm, size_perm21]; omega
  have hsz : (perm1.skewSum β).size = n := by
    rw [size_skewSum, size_perm1, hβ_sz]; omega
  refine ⟨hsz, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum]
    have hx1 : x.val < perm1.size := by rw [size_perm1]; omega
    rw [dite_eq_left hx1, hβ_sz]
    have h0 : (perm1.perm ⟨x.val, hx1⟩).val = 0 := by
      have hlt := (perm1.perm ⟨x.val, hx1⟩).isLt
      have hs := size_perm1; omega
    omega
  · rw [val_perm_skewSum]
    have hx1 : ¬ x.val < perm1.size := by rw [size_perm1]; omega
    rw [dite_eq_right hx1]
    dsimp only [β]; rw [val_perm_directSum]
    have hx3 : ¬ x.val - perm1.size < (increasingPerm (n - 3) (by omega)).size := by
      rw [size_perm1, size_increasingPerm]; omega
    rw [dite_eq_right hx3]
    have hs1 := size_perm1
    have hs3 := size_increasingPerm (n - 3) (by omega)
    have hp21 : ∀ z : Fin perm21.size, z.val = 1 → (perm21.perm z).val = 0 := fun z hz ↦ by
      rw [show z = ⟨1, by decide⟩ from Fin.ext hz]; decide
    rw [hp21 _ (by dsimp only; omega)]; omega

private lemma ends_p3 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧
      (∀ x : Fin p.size, x.val = 0 → (p.perm x).val = 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 0) := by
  have hp' : p = (increasingPerm (n - 1) (by omega)).skewSum perm1 :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  have hsz : ((increasingPerm (n - 1) (by omega)).skewSum perm1).size = n := by
    rw [size_skewSum, size_increasingPerm, size_perm1]; omega
  refine ⟨hsz, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum]
    have hx1 : x.val < (increasingPerm (n - 1) (by omega)).size := by
      rw [size_increasingPerm]; omega
    rw [dite_eq_left hx1, size_perm1, val_perm_increasingPerm]
    dsimp only; omega
  · rw [val_perm_skewSum]
    have hx1 : ¬ x.val < (increasingPerm (n - 1) (by omega)).size := by
      rw [size_increasingPerm]; omega
    rw [dite_eq_right hx1]
    have h0 : ∀ z : Fin perm1.size, (perm1.perm z).val = 0 := fun z ↦
      Nat.lt_one_iff.mp (size_perm1 ▸ (perm1.perm z).isLt)
    exact h0 _

private lemma ends_p4 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm231.inflate (![perm21, increasingPerm (n - 3) (by omega), perm1] :
      Fin perm231.size → PatternPerm)) :
    p.size = n ∧
      (∀ x : Fin p.size, x.val = 0 → (p.perm x).val = 2) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 0) := by
  let α := perm21.directSum (increasingPerm (n - 3) (by omega))
  have hp' : p = α.skewSum perm1 := hp.trans (inflate_perm231_eq_directSum_skewSum _ _ _)
  subst hp'
  have hα_sz : α.size = n - 1 := by
    dsimp only [α]; rw [size_directSum, size_perm21, size_increasingPerm]; omega
  have hsz : (α.skewSum perm1).size = n := by
    rw [size_skewSum, hα_sz, size_perm1]; omega
  refine ⟨hsz, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum]
    have hx1 : x.val < α.size := by omega
    rw [dite_eq_left hx1, size_perm1]
    dsimp only [α]; rw [val_perm_directSum]
    have hx2 : x.val < perm21.size := by rw [size_perm21]; omega
    rw [dite_eq_left hx2]
    have hp21 : ∀ z : Fin perm21.size, z.val = 0 → (perm21.perm z).val = 1 := fun z hz ↦ by
      rw [show z = ⟨0, by decide⟩ from Fin.ext hz]; decide
    rw [hp21 _ (by dsimp only; omega)]
  · rw [val_perm_skewSum]
    have hx1 : ¬ x.val < α.size := by omega
    rw [dite_eq_right hx1]
    have h0 : ∀ z : Fin perm1.size, (perm1.perm z).val = 0 := fun z ↦
      Nat.lt_one_iff.mp (size_perm1 ▸ (perm1.perm z).isLt)
    exact h0 _

/-- Cardinality of `skewDecompBasisPFinset n` is `4` for all `4 ≤ n`. -/
theorem card_skewDecompBasisPFinset {n : ℕ} (hn : 4 ≤ n) :
    (skewDecompBasisPFinset n).card = 4 := by
  rw [skewDecompBasisPFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  have hn1 : increasingPerm (max 1 (n - 1)) (by omega) = increasingPerm (n - 1) (by omega) :=
    increasingPerm_congr (by omega)
  have hn3 : increasingPerm (max 1 (n - 3)) (by omega) = increasingPerm (n - 3) (by omega) :=
    increasingPerm_congr (by omega)
  let p1 := perm21.inflate (![perm1, increasingPerm (n - 1) (by omega)] :
    Fin perm21.size → PatternPerm)
  let p2 := perm312.inflate (![perm1, increasingPerm (n - 3) (by omega), perm21] :
    Fin perm312.size → PatternPerm)
  let p3 := perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
    Fin perm21.size → PatternPerm)
  let p4 := perm231.inflate (![perm21, increasingPerm (n - 3) (by omega), perm1] :
    Fin perm231.size → PatternPerm)
  have hset : ({perm21.inflate (![perm1, increasingPerm (max 1 (n - 1)) (by omega)] :
          Fin perm21.size → PatternPerm),
        perm312.inflate (![perm1, increasingPerm (max 1 (n - 3)) (by omega), perm21] :
          Fin perm312.size → PatternPerm),
        perm21.inflate (![increasingPerm (max 1 (n - 1)) (by omega), perm1] :
          Fin perm21.size → PatternPerm),
        perm231.inflate (![perm21, increasingPerm (max 1 (n - 3)) (by omega), perm1] :
          Fin perm231.size → PatternPerm)} : Finset PatternPerm) = {p1, p2, p3, p4} := by
    have ha : perm21.inflate (![perm1, increasingPerm (max 1 (n - 1)) (by omega)] :
        Fin perm21.size → PatternPerm) = p1 := by simp_rw [hn1]; rfl
    have hb : perm312.inflate (![perm1, increasingPerm (max 1 (n - 3)) (by omega), perm21] :
        Fin perm312.size → PatternPerm) = p2 := by
      refine congrArg perm312.inflate ?_; funext r
      rcases fin3_eq_cases size_perm312 r with rfl | rfl | rfl <;> simp [hn3]
    have hc : perm21.inflate (![increasingPerm (max 1 (n - 1)) (by omega), perm1] :
        Fin perm21.size → PatternPerm) = p3 := by simp_rw [hn1]; rfl
    have hd : perm231.inflate (![perm21, increasingPerm (max 1 (n - 3)) (by omega), perm1] :
        Fin perm231.size → PatternPerm) = p4 := by
      refine congrArg perm231.inflate ?_; funext r
      rcases fin3_eq_cases size_perm231 r with rfl | rfl | rfl <;> simp [hn3]
    rw [ha, hb, hc, hd]
  change ({_, _, _, _} : Finset PatternPerm).card = 4
  rw [hset]
  obtain ⟨hs1, h10, h1l⟩ := ends_p1 hn p1 rfl
  obtain ⟨hs2, h20, h2l⟩ := ends_p2 hn p2 rfl
  obtain ⟨hs3, h30, h3l⟩ := ends_p3 hn p3 rfl
  obtain ⟨hs4, h40, h4l⟩ := ends_p4 hn p4 rfl
  have h12 : p1 ≠ p2 := fun h ↦ by
    have := patternPerm_perm_val_at_eq h (by omega : n - 1 < n) hs1 hs2 h1l h2l; omega
  have h13 : p1 ≠ p3 := fun h ↦ by
    have := patternPerm_perm_val_at_eq h (by omega : 0 < n) hs1 hs3 h10 h30; omega
  have h14 : p1 ≠ p4 := fun h ↦ by
    have := patternPerm_perm_val_at_eq h (by omega : 0 < n) hs1 hs4 h10 h40; omega
  have h23 : p2 ≠ p3 := fun h ↦ by
    have := patternPerm_perm_val_at_eq h (by omega : 0 < n) hs2 hs3 h20 h30; omega
  have h24 : p2 ≠ p4 := fun h ↦ by
    have := patternPerm_perm_val_at_eq h (by omega : 0 < n) hs2 hs4 h20 h40; omega
  have h34 : p3 ≠ p4 := fun h ↦ by
    have := patternPerm_perm_val_at_eq h (by omega : 0 < n) hs3 hs4 h30 h40; omega
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]

private lemma avoidsBasisP_perm1_skewSum_of_init_mono {β : PatternPerm}
    (hinit : ∀ u x : Fin β.size, u < x → u.val + 2 < β.size → β.perm u < β.perm x) :
    (perm1.skewSum β).AvoidsFinset basisP := by
  rw [avoidsFinset_basisP_iff]
  rintro i j k l hij hjk hkl ⟨_, hmin⟩
  have hlt_l : l.val < 1 + β.size := by simpa [size_skewSum, size_perm1] using l.isLt
  have hj1 : 1 ≤ j.val := by have := Fin.lt_def.mp hij; omega
  have hk1 : 1 ≤ k.val := by have := Fin.lt_def.mp hjk; omega
  have hl1 : 1 ≤ l.val := by have := Fin.lt_def.mp hkl; omega
  let uj : Fin β.size := ⟨j.val - 1, by omega⟩
  let uk : Fin β.size := ⟨k.val - 1, by omega⟩
  let ul : Fin β.size := ⟨l.val - 1, by omega⟩
  have huj_lt_k : uj < uk := Fin.lt_def.mpr (by have := Fin.lt_def.mp hjk; dsimp [uj, uk]; omega)
  have huj_lt_l : uj < ul := Fin.lt_def.mpr
    (by have := Fin.lt_def.mp (lt_trans hjk hkl); dsimp [uj, ul]; omega)
  have huj_bound : uj.val + 2 < β.size := by
    have := Fin.lt_def.mp hjk; have := Fin.lt_def.mp hkl; dsimp [uj]; omega
  have hjk_val : (perm1.skewSum β).perm j < (perm1.skewSum β).perm k := by
    rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
    simp only [size_perm1, show ¬ j.val < 1 by omega, show ¬ k.val < 1 by omega, ↓reduceDIte]
    exact hinit uj uk huj_lt_k huj_bound
  have hjl_val : (perm1.skewSum β).perm j < (perm1.skewSum β).perm l := by
    rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
    simp only [size_perm1, show ¬ j.val < 1 by omega, show ¬ l.val < 1 by omega, ↓reduceDIte]
    exact hinit uj ul huj_lt_l huj_bound
  have hjk_le : (perm1.skewSum β).perm j <
      min ((perm1.skewSum β).perm k) ((perm1.skewSum β).perm l) :=
    lt_min hjk_val hjl_val
  exact not_lt_of_ge (le_trans (min_le_right _ _) (le_of_lt hjk_le)) hmin

private lemma avoidsBasisP_skewSum_perm1_of_tail_mono {α : PatternPerm}
    (htail : ∀ x w : Fin α.size, x < w → 2 ≤ w.val → α.perm x < α.perm w) :
    (α.skewSum perm1).AvoidsFinset basisP := by
  rw [avoidsFinset_basisP_iff]
  rintro i j k l hij hjk hkl ⟨hmax, _⟩
  have hlt_l : l.val < α.size + 1 := by simpa [size_skewSum, size_perm1] using l.isLt
  have hk_lt : k.val < α.size := by have := Fin.lt_def.mp hkl; omega
  have hj_lt : j.val < α.size := lt_trans (Fin.lt_def.mp hjk) hk_lt
  have hi_lt : i.val < α.size := lt_trans (Fin.lt_def.mp hij) hj_lt
  have hk2 : 2 ≤ k.val := by
    have := Fin.lt_def.mp hij; have := Fin.lt_def.mp hjk; omega
  have hik_val : (α.skewSum perm1).perm i < (α.skewSum perm1).perm k := by
    rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
    simp only [hi_lt, hk_lt, ↓reduceDIte, size_perm1]
    have hlt : α.perm ⟨i.val, hi_lt⟩ < α.perm ⟨k.val, hk_lt⟩ :=
      htail ⟨i.val, hi_lt⟩ ⟨k.val, hk_lt⟩ (Fin.lt_def.mpr (lt_trans hij hjk)) hk2
    have : (α.perm ⟨i.val, hi_lt⟩).val < (α.perm ⟨k.val, hk_lt⟩).val := hlt
    omega
  have hjk_val : (α.skewSum perm1).perm j < (α.skewSum perm1).perm k := by
    rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
    simp only [hj_lt, hk_lt, ↓reduceDIte, size_perm1]
    have hlt : α.perm ⟨j.val, hj_lt⟩ < α.perm ⟨k.val, hk_lt⟩ :=
      htail ⟨j.val, hj_lt⟩ ⟨k.val, hk_lt⟩ (Fin.lt_def.mpr hjk) hk2
    have : (α.perm ⟨j.val, hj_lt⟩).val < (α.perm ⟨k.val, hk_lt⟩).val := hlt
    omega
  exact not_lt_of_ge (le_trans (le_of_lt (max_lt hik_val hjk_val)) (le_max_left _ _)) hmax

/-- **Lemma 2.6 (`\label{Av1(P):21}`)**: A skew-sum decomposable permutation of size `n ≥ 4`
avoids $\mathcal{P}$ if and only if it belongs to `skewDecompBasisPFinset n` (of size `4`). -/
theorem skewDecomposable_avoids_basisP_iff {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hsz : π.size = n) :
    (π.IsSkewReducible ∧ π.AvoidsFinset basisP) ↔ π ∈ skewDecompBasisPFinset n := by
  constructor
  · rintro ⟨hskew, hπ⟩
    obtain ⟨⟨α, β⟩, ⟨_hα_ind, hπ_eq⟩, _⟩ :=
      existsUnique_skewSum_left_irreducible hskew
    dsimp only at hπ_eq
    have hsz_sum : α.size + β.size = n := by rw [← hsz, hπ_eq, size_skewSum]
    have hnot_both : ¬ (2 ≤ α.size ∧ 2 ≤ β.size) := by
      rintro ⟨ha2, hb2⟩
      have hbas := (avoidsFinset_basisP_iff _).mp (hπ_eq ▸ hπ)
      let i0 : Fin (α.skewSum β).size := ⟨0, by rw [size_skewSum]; omega⟩
      let j0 : Fin (α.skewSum β).size := ⟨1, by rw [size_skewSum]; omega⟩
      let k0 : Fin (α.skewSum β).size := ⟨α.size, by rw [size_skewSum]; omega⟩
      let l0 : Fin (α.skewSum β).size := ⟨α.size + 1, by rw [size_skewSum]; omega⟩
      refine hbas i0 j0 k0 l0 (Fin.lt_def.mpr (by dsimp [i0, j0]; omega))
        (Fin.lt_def.mpr (by dsimp [j0, k0]; omega))
        (Fin.lt_def.mpr (by dsimp [k0, l0]; omega)) ⟨?_, ?_⟩
      · have hk_lt : (α.skewSum β).perm k0 < (α.skewSum β).perm i0 := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [i0, k0, show (0 : ℕ) < α.size by omega, lt_self_iff_false, ↓reduceDIte]
          have := (β.perm ⟨0, by omega⟩).isLt; omega
        have hl_lt : (α.skewSum β).perm l0 < (α.skewSum β).perm i0 := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [i0, l0, show (0 : ℕ) < α.size by omega,
            show ¬ α.size + 1 < α.size by omega, ↓reduceDIte]
          have := (β.perm ⟨1, by omega⟩).isLt; omega
        exact lt_of_lt_of_le (max_lt hk_lt hl_lt) (le_max_left _ _)
      · have hk_lt_i : (α.skewSum β).perm k0 < (α.skewSum β).perm i0 := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [i0, k0, show (0 : ℕ) < α.size by omega, lt_self_iff_false, ↓reduceDIte]
          have := (β.perm ⟨0, by omega⟩).isLt; omega
        have hk_lt_j : (α.skewSum β).perm k0 < (α.skewSum β).perm j0 := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [j0, k0, show 1 < α.size by omega, lt_self_iff_false, ↓reduceDIte]
          have := (β.perm ⟨0, by omega⟩).isLt; omega
        exact lt_of_le_of_lt (min_le_left _ _) (lt_min hk_lt_i hk_lt_j)
    rw [mem_skewDecompBasisPFinset_iff hn]
    have hα_pos := α.size_pos; have hβ_pos := β.size_pos
    rcases (by omega : α.size = 1 ∨ β.size = 1) with hα1 | hβ1
    · obtain rfl := eq_perm1_of_size_eq_one hα1
      have hβ_sz : β.size = n - 1 := by omega
      have hbas := (avoidsFinset_basisP_iff _).mp (hπ_eq ▸ hπ)
      have hβ_triple : ∀ u v w : Fin β.size, u < v → v < w →
          β.perm u < β.perm v ∧ β.perm u < β.perm w := by
        intro u v w huv hvw
        let i0 : Fin (perm1.skewSum β).size :=
          ⟨0, by rw [size_skewSum, size_perm1]; omega⟩
        let iu : Fin (perm1.skewSum β).size :=
          ⟨u.val + 1, by rw [size_skewSum, size_perm1]; omega⟩
        let iv : Fin (perm1.skewSum β).size :=
          ⟨v.val + 1, by rw [size_skewSum, size_perm1]; omega⟩
        let iw : Fin (perm1.skewSum β).size :=
          ⟨w.val + 1, by rw [size_skewSum, size_perm1]; omega⟩
        have hnot := hbas i0 iu iv iw (Fin.lt_def.mpr (by dsimp [i0, iu]; omega))
          (Fin.lt_def.mpr (by have := Fin.lt_def.mp huv; dsimp [iu, iv]; omega))
          (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvw; dsimp [iv, iw]; omega))
        have hlt_v : (perm1.skewSum β).perm iv < (perm1.skewSum β).perm i0 := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [i0, iv, size_perm1, Nat.zero_lt_one, ↓reduceDIte,
            show ¬ v.val + 1 < 1 by omega]
          have := (β.perm v).isLt; omega
        have hlt_w : (perm1.skewSum β).perm iw < (perm1.skewSum β).perm i0 := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [i0, iw, size_perm1, Nat.zero_lt_one, ↓reduceDIte,
            show ¬ w.val + 1 < 1 by omega]
          have := (β.perm w).isLt; omega
        have hlt_u : (perm1.skewSum β).perm iu < (perm1.skewSum β).perm i0 := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [i0, iu, size_perm1, Nat.zero_lt_one, ↓reduceDIte,
            show ¬ u.val + 1 < 1 by omega]
          have := (β.perm u).isLt; omega
        have hmax' : max ((perm1.skewSum β).perm iv) ((perm1.skewSum β).perm iw) <
            max ((perm1.skewSum β).perm i0) ((perm1.skewSum β).perm iu) :=
          lt_of_lt_of_le (max_lt hlt_v hlt_w) (le_max_left _ _)
        have hmin_ge : min ((perm1.skewSum β).perm i0) ((perm1.skewSum β).perm iu) ≤
            min ((perm1.skewSum β).perm iv) ((perm1.skewSum β).perm iw) :=
          not_lt.mp (fun hmin' ↦ hnot ⟨hmax', hmin'⟩)
        have hmin_eq : min ((perm1.skewSum β).perm i0) ((perm1.skewSum β).perm iu) =
            (perm1.skewSum β).perm iu := min_eq_right (le_of_lt hlt_u)
        rw [hmin_eq, le_min_iff] at hmin_ge
        have hvu : ¬ β.perm v < β.perm u := by
          intro hlt; refine not_le_of_gt hlt ?_
          have h1 := hmin_ge.1
          rw [Fin.le_def, val_perm_skewSum, val_perm_skewSum] at h1
          simp only [iu, iv, size_perm1, show ¬ u.val + 1 < 1 by omega,
            show ¬ v.val + 1 < 1 by omega, ↓reduceDIte] at h1
          exact Fin.le_def.mpr (by simpa using h1)
        have hwu : ¬ β.perm w < β.perm u := by
          intro hlt; refine not_le_of_gt hlt ?_
          have h2 := hmin_ge.2
          rw [Fin.le_def, val_perm_skewSum, val_perm_skewSum] at h2
          simp only [iu, iw, size_perm1, show ¬ u.val + 1 < 1 by omega,
            show ¬ w.val + 1 < 1 by omega, ↓reduceDIte] at h2
          exact Fin.le_def.mpr (by simpa using h2)
        exact ⟨lt_of_le_of_ne (not_lt.mp hvu) (fun h ↦ huv.ne (β.perm.injective h)),
          lt_of_le_of_ne (not_lt.mp hwu) (fun h ↦ (lt_trans huv hvw).ne (β.perm.injective h))⟩
      have hinit : ∀ u x : Fin β.size, u < x → u.val + 2 < β.size → β.perm u < β.perm x := by
        intro u x hux hu_bound
        by_cases hx1 : x.val = u.val + 1
        · let last : Fin β.size := ⟨β.size - 1, by omega⟩
          exact (hβ_triple u x last hux (Fin.lt_def.mpr (by dsimp [last]; omega))).1
        · let v : Fin β.size := ⟨u.val + 1, by omega⟩
          have huv : u < v := Fin.lt_def.mpr (by dsimp [v]; omega)
          have hvx : v < x := Fin.lt_def.mpr (by have := Fin.lt_def.mp hux; dsimp [v]; omega)
          exact (hβ_triple u v x huv hvx).2
      have hval_lt : ∀ u : Fin β.size, u.val < β.size - 2 → (β.perm u).val = u.val := by
        intro u hu
        have hcard : (Finset.Iio u).card = (Finset.Iio (β.perm u)).card := by
          refine Finset.card_bij (fun x _ ↦ β.perm x) (fun x hx ↦ ?_)
            (fun _ _ _ _ h ↦ β.perm.injective h) (fun y hy ↦ ?_)
          · rw [Finset.mem_Iio] at hx ⊢
            exact hinit x u hx (by have := Fin.lt_def.mp hx; omega)
          · refine ⟨β.perm.symm y, Finset.mem_Iio.mpr ?_, by simp⟩
            rw [Finset.mem_Iio] at hy
            refine lt_of_not_ge fun hge ↦ ?_
            rcases eq_or_lt_of_le hge with rfl | hlt
            · simp at hy
            · exact absurd (lt_trans (hinit u (β.perm.symm y) hlt (by omega))
                (by simpa using hy)) (lt_irrefl _)
        simpa [Fin.card_Iio] using hcard.symm
      let a : Fin β.size := ⟨β.size - 2, by omega⟩
      let b : Fin β.size := ⟨β.size - 1, by omega⟩
      have ha_ge : β.size - 2 ≤ (β.perm a).val := by
        by_contra hlt; have hlt' : (β.perm a).val < β.size - 2 := by omega
        let u : Fin β.size := ⟨(β.perm a).val, by omega⟩
        have hpu := hval_lt u hlt'
        have heq : β.perm a = β.perm u := Fin.ext hpu.symm
        have hval : a.val = (β.perm a).val := congrArg Fin.val (β.perm.injective heq)
        have hav : a.val = β.size - 2 := rfl
        omega
      have hb_ge : β.size - 2 ≤ (β.perm b).val := by
        by_contra hlt; have hlt' : (β.perm b).val < β.size - 2 := by omega
        let u : Fin β.size := ⟨(β.perm b).val, by omega⟩
        have hpu := hval_lt u hlt'
        have heq : β.perm b = β.perm u := Fin.ext hpu.symm
        have hval : b.val = (β.perm b).val := congrArg Fin.val (β.perm.injective heq)
        have hbv : b.val = β.size - 1 := rfl
        omega
      have hab_ne : (β.perm a).val ≠ (β.perm b).val := fun h ↦ by
        have hval := congrArg Fin.val (β.perm.injective (Fin.ext h)); dsimp [a, b] at hval; omega
      have ha_lt := (β.perm a).isLt
      have hb_lt := (β.perm b).isLt
      rcases (by omega : (β.perm a).val = β.size - 2 ∨ (β.perm a).val = β.size - 1) with
        ha0 | ha1
      · have hβ_inc : β = increasingPerm (n - 1) (by omega) := by
          refine eq_of_size_eq (by rw [hβ_sz, size_increasingPerm]) fun x ↦ ?_
          rw [val_perm_increasingPerm]
          by_cases hx : x.val < β.size - 2
          · rw [hval_lt x hx, Fin.val_cast]
          · rcases (by omega : x.val = β.size - 2 ∨ x.val = β.size - 1) with hx0 | hx1
            · have hpx : (β.perm x).val = (β.perm a).val :=
                congrArg (fun z ↦ (β.perm z).val) (Fin.ext hx0)
              rw [hpx, ha0, Fin.val_cast]; omega
            · have hpx : (β.perm x).val = (β.perm b).val :=
                congrArg (fun z ↦ (β.perm z).val) (Fin.ext hx1)
              rw [hpx, Fin.val_cast]; omega
        exact Or.inl (by rw [hπ_eq, hβ_inc, skewSumPerm_eq_perm21_inflate])
      · have hb0 : (β.perm b).val = β.size - 2 := by omega
        let rhs := (increasingPerm (n - 3) (by omega)).directSum perm21
        have hrhs_sz : rhs.size = n - 1 := by
          dsimp only [rhs]; rw [size_directSum, size_increasingPerm, size_perm21]; omega
        have hp21_0 : ∀ z : Fin perm21.size, z.val = 0 → (perm21.perm z).val = 1 := fun z hz ↦ by
          rw [show z = ⟨0, by decide⟩ from Fin.ext hz]; decide
        have hp21_1 : ∀ z : Fin perm21.size, z.val = 1 → (perm21.perm z).val = 0 := fun z hz ↦ by
          rw [show z = ⟨1, by decide⟩ from Fin.ext hz]; decide
        have hβ_eq : β = rhs := by
          refine eq_of_size_eq (by rw [hβ_sz, hrhs_sz]) fun x ↦ ?_
          dsimp only [rhs]; rw [val_perm_directSum]
          by_cases hx : x.val < β.size - 2
          · have hx3 : (x.cast (hβ_sz.trans hrhs_sz.symm)).val <
                (increasingPerm (n - 3) (by omega)).size := by
              rw [size_increasingPerm, Fin.val_cast]; omega
            rw [dite_eq_left hx3, val_perm_increasingPerm, Fin.val_cast]
            exact hval_lt x hx
          · have hx3 : ¬ (x.cast (hβ_sz.trans hrhs_sz.symm)).val <
                (increasingPerm (n - 3) (by omega)).size := by
              rw [size_increasingPerm, Fin.val_cast]; omega
            rw [dite_eq_right hx3]
            have hs3 := size_increasingPerm (n - 3) (by omega)
            rcases (by omega : x.val = β.size - 2 ∨ x.val = β.size - 1) with hx0 | hx1
            · have hpx : (β.perm x).val = (β.perm a).val :=
                congrArg (fun z ↦ (β.perm z).val) (Fin.ext hx0)
              rw [hpx, ha1, hp21_0 _ (by simp only [Fin.val_cast]; omega)]; omega
            · have hpx : (β.perm x).val = (β.perm b).val :=
                congrArg (fun z ↦ (β.perm z).val) (Fin.ext hx1)
              rw [hpx, hb0, hp21_1 _ (by simp only [Fin.val_cast]; omega)]; omega
        exact Or.inr (Or.inl (by rw [hπ_eq, hβ_eq, inflate_perm312_eq_skewSum_directSum]))
    · obtain rfl := eq_perm1_of_size_eq_one hβ1
      have hα_sz : α.size = n - 1 := by omega
      have hbas := (avoidsFinset_basisP_iff _).mp (hπ_eq ▸ hπ)
      have hp1_zero : ∀ z : Fin perm1.size, (perm1.perm z).val = 0 := fun z ↦
        Nat.lt_one_iff.mp (size_perm1 ▸ (perm1.perm z).isLt)
      have hα_triple : ∀ u v w : Fin α.size, u < v → v < w →
          α.perm u < α.perm w ∧ α.perm v < α.perm w := by
        intro u v w huv hvw
        let iu : Fin (α.skewSum perm1).size := ⟨u.val, by rw [size_skewSum]; omega⟩
        let iv : Fin (α.skewSum perm1).size := ⟨v.val, by rw [size_skewSum]; omega⟩
        let iw : Fin (α.skewSum perm1).size := ⟨w.val, by rw [size_skewSum]; omega⟩
        let il : Fin (α.skewSum perm1).size :=
          ⟨α.size, by rw [size_skewSum, size_perm1]; omega⟩
        have hnot := hbas iu iv iw il (Fin.lt_def.mpr huv) (Fin.lt_def.mpr hvw)
          (Fin.lt_def.mpr w.isLt)
        have hlt_u : (α.skewSum perm1).perm il < (α.skewSum perm1).perm iu := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [iu, il, u.isLt, lt_self_iff_false, ↓reduceDIte]
          rw [hp1_zero]; have := size_perm1; omega
        have hlt_v : (α.skewSum perm1).perm il < (α.skewSum perm1).perm iv := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [iv, il, v.isLt, lt_self_iff_false, ↓reduceDIte]
          rw [hp1_zero]; have := size_perm1; omega
        have hlt_w : (α.skewSum perm1).perm il < (α.skewSum perm1).perm iw := by
          rw [Fin.lt_def, val_perm_skewSum, val_perm_skewSum]
          simp only [iw, il, w.isLt, lt_self_iff_false, ↓reduceDIte]
          rw [hp1_zero]; have := size_perm1; omega
        have hmin' : min ((α.skewSum perm1).perm iw) ((α.skewSum perm1).perm il) <
            min ((α.skewSum perm1).perm iu) ((α.skewSum perm1).perm iv) := by
          rw [min_eq_right (le_of_lt hlt_w)]; exact lt_min hlt_u hlt_v
        have hmax_ge : max ((α.skewSum perm1).perm iu) ((α.skewSum perm1).perm iv) ≤
            max ((α.skewSum perm1).perm iw) ((α.skewSum perm1).perm il) :=
          not_lt.mp (fun hmax' ↦ hnot ⟨hmax', hmin'⟩)
        rw [max_eq_left (le_of_lt hlt_w), max_le_iff] at hmax_ge
        have hwu : ¬ α.perm w < α.perm u := by
          intro hlt; refine not_le_of_gt hlt ?_
          have h1 := hmax_ge.1
          rw [Fin.le_def, val_perm_skewSum, val_perm_skewSum] at h1
          simp only [iu, iw, u.isLt, w.isLt, ↓reduceDIte, Fin.eta] at h1
          exact Fin.le_def.mpr (by omega)
        have hwv : ¬ α.perm w < α.perm v := by
          intro hlt; refine not_le_of_gt hlt ?_
          have h2 := hmax_ge.2
          rw [Fin.le_def, val_perm_skewSum, val_perm_skewSum] at h2
          simp only [iv, iw, v.isLt, w.isLt, ↓reduceDIte, Fin.eta] at h2
          exact Fin.le_def.mpr (by omega)
        exact ⟨lt_of_le_of_ne (not_lt.mp hwu) (fun h ↦ (lt_trans huv hvw).ne (α.perm.injective h)),
          lt_of_le_of_ne (not_lt.mp hwv) (fun h ↦ hvw.ne (α.perm.injective h))⟩
      have htail : ∀ x w : Fin α.size, x < w → 2 ≤ w.val → α.perm x < α.perm w := by
        intro x w hxw hw2
        by_cases hx0 : x.val = 0
        · let v : Fin α.size := ⟨1, by omega⟩
          exact (hα_triple x v w (Fin.lt_def.mpr (by dsimp [v]; omega))
            (Fin.lt_def.mpr (by dsimp [v]; omega))).1
        · let u : Fin α.size := ⟨0, by omega⟩
          exact (hα_triple u x w (Fin.lt_def.mpr (by dsimp [u]; omega)) hxw).2
      have hval_ge : ∀ w : Fin α.size, 2 ≤ w.val → (α.perm w).val = w.val := by
        intro w hw
        have hcard : (Finset.Iio w).card = (Finset.Iio (α.perm w)).card := by
          refine Finset.card_bij (fun x _ ↦ α.perm x) (fun x hx ↦ ?_)
            (fun _ _ _ _ h ↦ α.perm.injective h) (fun y hy ↦ ?_)
          · rw [Finset.mem_Iio] at hx ⊢; exact htail x w hx hw
          · refine ⟨α.perm.symm y, Finset.mem_Iio.mpr ?_, by simp⟩
            rw [Finset.mem_Iio] at hy
            refine lt_of_not_ge fun hge ↦ ?_
            rcases eq_or_lt_of_le hge with rfl | hlt
            · simp at hy
            · exact absurd (lt_trans (htail w (α.perm.symm y) hlt
                (by have := Fin.lt_def.mp hlt; omega)) (by simpa using hy)) (lt_irrefl _)
        simpa [Fin.card_Iio] using hcard.symm
      let a : Fin α.size := ⟨0, by omega⟩
      let b : Fin α.size := ⟨1, by omega⟩
      have ha_lt2 : (α.perm a).val < 2 := by
        by_contra hge
        let w : Fin α.size := ⟨(α.perm a).val, (α.perm a).isLt⟩
        have hpw := hval_ge w (by dsimp [w]; omega)
        have heq : α.perm a = α.perm w := Fin.ext hpw.symm
        have hval : a.val = (α.perm a).val := congrArg Fin.val (α.perm.injective heq)
        have hav : a.val = 0 := rfl
        omega
      have hb_lt2 : (α.perm b).val < 2 := by
        by_contra hge
        let w : Fin α.size := ⟨(α.perm b).val, (α.perm b).isLt⟩
        have hpw := hval_ge w (by dsimp [w]; omega)
        have heq : α.perm b = α.perm w := Fin.ext hpw.symm
        have hval : b.val = (α.perm b).val := congrArg Fin.val (α.perm.injective heq)
        have hbv : b.val = 1 := rfl
        omega
      have hab_ne : (α.perm a).val ≠ (α.perm b).val := fun h ↦ by
        have hval := congrArg Fin.val (α.perm.injective (Fin.ext h)); dsimp [a, b] at hval; omega
      rcases (by omega : (α.perm a).val = 0 ∨ (α.perm a).val = 1) with ha0 | ha1
      · have hα_inc : α = increasingPerm (n - 1) (by omega) := by
          refine eq_of_size_eq (by rw [hα_sz, size_increasingPerm]) fun x ↦ ?_
          rw [val_perm_increasingPerm]
          by_cases hx : 2 ≤ x.val
          · rw [hval_ge x hx, Fin.val_cast]
          · rcases (by omega : x.val = 0 ∨ x.val = 1) with hx0 | hx1
            · have hpx : (α.perm x).val = (α.perm a).val :=
                congrArg (fun z ↦ (α.perm z).val) (Fin.ext hx0)
              rw [hpx, ha0, Fin.val_cast]; omega
            · have hpx : (α.perm x).val = (α.perm b).val :=
                congrArg (fun z ↦ (α.perm z).val) (Fin.ext hx1)
              rw [hpx, Fin.val_cast]; omega
        exact Or.inr (Or.inr (Or.inl (by rw [hπ_eq, hα_inc, skewSumPerm_eq_perm21_inflate])))
      · have hb0 : (α.perm b).val = 0 := by omega
        let rhs := perm21.directSum (increasingPerm (n - 3) (by omega))
        have hrhs_sz : rhs.size = n - 1 := by
          dsimp only [rhs]; rw [size_directSum, size_perm21, size_increasingPerm]; omega
        have hp21_0 : ∀ z : Fin perm21.size, z.val = 0 → (perm21.perm z).val = 1 := fun z hz ↦ by
          rw [show z = ⟨0, by decide⟩ from Fin.ext hz]; decide
        have hp21_1 : ∀ z : Fin perm21.size, z.val = 1 → (perm21.perm z).val = 0 := fun z hz ↦ by
          rw [show z = ⟨1, by decide⟩ from Fin.ext hz]; decide
        have hα_eq : α = rhs := by
          refine eq_of_size_eq (by rw [hα_sz, hrhs_sz]) fun x ↦ ?_
          dsimp only [rhs]; rw [val_perm_directSum]
          by_cases hx : 2 ≤ x.val
          · have hx2 : ¬ (x.cast (hα_sz.trans hrhs_sz.symm)).val < perm21.size := by
              rw [size_perm21, Fin.val_cast]; omega
            rw [dite_eq_right hx2, val_perm_increasingPerm]
            simp only [Fin.val_cast]; rw [hval_ge x hx]
            have hsp := size_perm21; omega
          · have hx2 : (x.cast (hα_sz.trans hrhs_sz.symm)).val < perm21.size := by
              rw [size_perm21, Fin.val_cast]; omega
            rw [dite_eq_left hx2]
            rcases (by omega : x.val = 0 ∨ x.val = 1) with hx0 | hx1
            · have hpx : (α.perm x).val = (α.perm a).val :=
                congrArg (fun z ↦ (α.perm z).val) (Fin.ext hx0)
              rw [hpx, ha1, hp21_0 _ (by simp only [Fin.val_cast]; omega)]
            · have hpx : (α.perm x).val = (α.perm b).val :=
                congrArg (fun z ↦ (α.perm z).val) (Fin.ext hx1)
              rw [hpx, hb0, hp21_1 _ (by simp only [Fin.val_cast]; omega)]
        exact Or.inr (Or.inr (Or.inr (by rw [hπ_eq, hα_eq, inflate_perm231_eq_directSum_skewSum])))
  · intro hmem
    rw [mem_skewDecompBasisPFinset_iff hn] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨isSkewDecomposable_perm21_inflate _ _, ?_⟩
      rw [← skewSumPerm_eq_perm21_inflate]
      refine avoidsBasisP_perm1_skewSum_of_init_mono ?_
      intro u x hux _; rw [Fin.lt_def, val_perm_increasingPerm, val_perm_increasingPerm]; exact hux
    · rw [inflate_perm312_eq_skewSum_directSum]
      refine ⟨(isSkewReducible_iff_exists_skewSum _).mpr ⟨_, _, rfl⟩,
        avoidsBasisP_perm1_skewSum_of_init_mono ?_⟩
      intro u x hux hu_bound
      have hsz' : ((increasingPerm (n - 3) (by omega)).directSum perm21).size = n - 1 := by
        rw [size_directSum, size_increasingPerm, size_perm21]; omega
      have hu3 : u.val < (increasingPerm (n - 3) (by omega)).size := by
        rw [size_increasingPerm]; omega
      rw [Fin.lt_def, val_perm_directSum, val_perm_directSum, dite_eq_left hu3,
        val_perm_increasingPerm]
      split_ifs with hx3
      · rw [val_perm_increasingPerm]; exact hux
      · have his := size_increasingPerm (n - 3) (by omega); omega
    · refine ⟨isSkewDecomposable_perm21_inflate _ _, ?_⟩
      rw [← skewSumPerm_eq_perm21_inflate]
      refine avoidsBasisP_skewSum_perm1_of_tail_mono ?_
      intro x w hxw _; rw [Fin.lt_def, val_perm_increasingPerm, val_perm_increasingPerm]; exact hxw
    · rw [inflate_perm231_eq_directSum_skewSum]
      refine ⟨(isSkewReducible_iff_exists_skewSum _).mpr ⟨_, _, rfl⟩,
        avoidsBasisP_skewSum_perm1_of_tail_mono ?_⟩
      intro x w hxw hw2
      have hw2' : ¬ w.val < perm21.size := by rw [size_perm21]; omega
      rw [Fin.lt_def, val_perm_directSum, val_perm_directSum, dite_eq_right hw2']
      split_ifs with hx2
      · rw [val_perm_increasingPerm]
        have hlt := (perm21.perm ⟨x.val, hx2⟩).isLt; have hsp := size_perm21; omega
      · rw [val_perm_increasingPerm, val_perm_increasingPerm]
        have hsp := size_perm21; have := Fin.lt_def.mp hxw; dsimp only; omega

end Papers.arxiv_2101_12061
