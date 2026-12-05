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

public import Papers.arxiv_2101_12061.AvoidPSet

/-!
# Section 2.3: Recursive Bijection Between $Av(\lambda)$ and $Av(\mathcal{P})$

Formalization of Subsection 2.3 (Theorem 2.10) of Yap, Wehlau, and Zaguia, *Permutations Avoiding
Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`), including:
- `erratum_thm2_10_literal`: proof that the literal clause `312 ↦ 231` omits `21[I_k, 12]`
  (witnessed at `n = 4` by `3412 ∈ Av_4(\lambda)`) on the domain and omits `21[I_{k+1}, 1]`
  (witnessed at `n = 4` by `2341 ∈ Av_4(\mathcal{P})`) on the codomain for all `k ≥ 2`;
- the sharp repaired base map `gSumIndecomp` (replacing `312 ↦ 231` by
  `21[I_k, 12] ↦ 21[I_{k+1}, 1]` for all `k ≥ 1`) and the recursive bijection `fLambdaToP`,
  yielding `lambdaToPEquiv` and `lambdaToPEquivAll` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Block-Size, Value, and Inflation Identities -/

private lemma fin3_eq_cases {n : ℕ} (hn : n = 3) (s : Fin n) :
    s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ ∨ s = ⟨2, by omega⟩ := by
  subst hn; fin_cases s <;> simp
private lemma fin4_eq_cases {n : ℕ} (hn : n = 4) (s : Fin n) :
    s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ ∨ s = ⟨2, by omega⟩ ∨ s = ⟨3, by omega⟩ := by
  subst hn; fin_cases s <;> simp
private lemma fin5_eq_cases {n : ℕ} (hn : n = 5) (s : Fin n) :
    s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ ∨ s = ⟨2, by omega⟩ ∨
      s = ⟨3, by omega⟩ ∨ s = ⟨4, by omega⟩ := by
  subst hn; fin_cases s <;> simp
private lemma increasingPerm_congr {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (hab : a = b) :
    increasingPerm a ha = increasingPerm b hb := by
  subst hab; rfl
private lemma inflate_congr_base {σ₁ σ₂ : PatternPerm} (h : σ₁ = σ₂)
    (α : Fin σ₁.size → PatternPerm) :
    σ₁.inflate α = σ₂.inflate (fun r ↦ α (r.cast (congrArg PatternPerm.size h).symm)) := by
  subst h; rfl
private lemma val_perm_perm1 (x : Fin perm1.size) : (perm1.perm x).val = 0 :=
  Nat.lt_one_iff.mp (size_perm1 ▸ (perm1.perm x).isLt)
private lemma inflate_eq_self_of_perm1 {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    (hα : ∀ r : Fin σ.size, α r = perm1) : σ.inflate α = σ := by
  rw [show α = (fun _ : Fin σ.size ↦ perm1) from funext hα, inflate_perm1]
private lemma perm_val_at_eq {π₁ π₂ : PatternPerm} (h : π₁ = π₂)
    {n i v₁ v₂ : ℕ} (hi : i < n) (hs₁ : π₁.size = n) (hs₂ : π₂.size = n)
    (h1 : ∀ x : Fin π₁.size, x.val = i → (π₁.perm x).val = v₁)
    (h2 : ∀ x : Fin π₂.size, x.val = i → (π₂.perm x).val = v₂) : v₁ = v₂ := by
  subst h
  have := h1 ⟨i, hs₁ ▸ hi⟩ rfl
  have := h2 ⟨i, hs₂ ▸ hi⟩ rfl
  omega
private lemma size_perm231_inflate (a b c : PatternPerm) :
    (perm231.inflate (![a, b, c] : Fin perm231.size → PatternPerm)).size =
      a.size + b.size + c.size := by
  rw [inflate_perm231_eq_directSum_skewSum, size_skewSum, size_directSum]
private lemma size_perm312_inflate (a b c : PatternPerm) :
    (perm312.inflate (![a, b, c] : Fin perm312.size → PatternPerm)).size =
      a.size + b.size + c.size := by
  rw [inflate_perm312_eq_skewSum_directSum, size_skewSum, size_directSum, add_assoc]
private lemma size_inflate_four {σ : PatternPerm} (hs : σ.size = 4)
    (f : Fin σ.size → PatternPerm) : (σ.inflate f).size =
      (f ⟨0, by omega⟩).size + (f ⟨1, by omega⟩).size +
      (f ⟨2, by omega⟩).size + (f ⟨3, by omega⟩).size := by
  rw [size_inflate, Fintype.sum_equiv (finCongr hs) (fun r : Fin σ.size ↦ (f r).size)
    (fun r : Fin 4 ↦ (f (r.cast hs.symm)).size)
    (fun _ ↦ congrArg (fun u ↦ (f u).size) (Fin.ext rfl)), Fin.sum_univ_four]
  rfl
private lemma size_perm2431_inflate (a b c d : PatternPerm) :
    (perm2431.inflate (![a, b, c, d] : Fin perm2431.size → PatternPerm)).size =
      a.size + b.size + c.size + d.size :=
  size_inflate_four size_perm2431 _
private lemma size_perm2413_inflate (a b c d : PatternPerm) :
    (perm2413.inflate (![a, b, c, d] : Fin perm2413.size → PatternPerm)).size =
      a.size + b.size + c.size + d.size :=
  size_inflate_four size_perm2413 _
private lemma size_perm3142_inflate (a b c d : PatternPerm) :
    (perm3142.inflate (![a, b, c, d] : Fin perm3142.size → PatternPerm)).size =
      a.size + b.size + c.size + d.size :=
  size_inflate_four size_perm3142 _
private lemma size_perm41352_inflate (a b c d e : PatternPerm) :
    (perm41352.inflate (![a, b, c, d, e] : Fin perm41352.size → PatternPerm)).size =
      a.size + b.size + c.size + d.size + e.size := by
  let f : Fin perm41352.size → PatternPerm := ![a, b, c, d, e]
  change (perm41352.inflate f).size = _
  rw [size_inflate, Fintype.sum_equiv (finCongr size_perm41352)
    (fun r : Fin perm41352.size ↦ (f r).size)
    (fun r : Fin 5 ↦ (f (r.cast size_perm41352.symm)).size)
    (fun _ ↦ congrArg (fun u ↦ (f u).size) (Fin.ext rfl)), Fin.sum_univ_five]
  rfl
/-- The block inflation `231[α, 21, 1]` coincides with `2431[α, 1, 1, 1]` for every permutation
`α`. -/
theorem perm231_inflate_21_1_eq_perm2431 (α : PatternPerm) :
    perm231.inflate (![α, perm21, perm1] : Fin perm231.size → PatternPerm) =
      perm2431.inflate (![α, perm1, perm1, perm1] : Fin perm2431.size → PatternPerm) := by
  rw [inflate_perm231_eq_directSum_skewSum, inflate_perm2431_eq_skewSum]
  congr 1
  let γ : Fin perm12.size → PatternPerm := ![perm1, perm21]
  have h132 : perm132 = perm12.inflate γ := by rw [perm12_inflate]; decide
  let f : Fin perm132.size → PatternPerm := ![α, perm1, perm1]
  change α.directSum perm21 = perm132.inflate f
  rw [inflate_congr_base h132 f, inflate_assoc, perm12_inflate]
  have hγ0 : γ 0 = perm1 := rfl
  have hγ1 : γ 1 = perm21 := rfl
  have hp0 : inflatePosOffset perm12 γ 0 = 0 := inflatePosOffset_zero _ _
  have hp1 : inflatePosOffset perm12 γ 1 = 1 := by
    rw [show (1 : Fin perm12.size) = ⟨(0 : Fin perm12.size).val + 1, by decide⟩ from rfl,
      inflatePosOffset_succ, hp0]; decide
  congr 1
  · rw [inflate_congr_base hγ0, perm1_inflate]
    have hidx : (((inflateBlockEmb perm12 γ 0
        ((0 : Fin perm1.size).cast (congrArg PatternPerm.size hγ0).symm)).cast
        (congrArg PatternPerm.size h132).symm) : Fin perm132.size) = ⟨0, by decide⟩ := by
      ext; rw [Fin.val_cast, val_inflateBlockEmb, hp0]; rfl
    rw [hidx]; rfl
  · rw [inflate_congr_base hγ1, perm21_inflate]
    have hidx0 : (((inflateBlockEmb perm12 γ 1
        ((0 : Fin perm21.size).cast (congrArg PatternPerm.size hγ1).symm)).cast
        (congrArg PatternPerm.size h132).symm) : Fin perm132.size) = ⟨1, by decide⟩ := by
      ext; rw [Fin.val_cast, val_inflateBlockEmb, hp1]; rfl
    have hidx1 : (((inflateBlockEmb perm12 γ 1
        ((1 : Fin perm21.size).cast (congrArg PatternPerm.size hγ1).symm)).cast
        (congrArg PatternPerm.size h132).symm) : Fin perm132.size) = ⟨2, by decide⟩ := by
      ext; rw [Fin.val_cast, val_inflateBlockEmb, hp1]; rfl
    rw [hidx0, hidx1]; change perm21 = perm1.skewSum perm1; decide

/-! ### Endpoint Values Distinguishing `Av(\lambda)` and `Av(\mathcal{P})` Classes -/

private lemma lambda_vals_p1 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![increasingPerm (n - 2) (by omega), perm12] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧ (∀ x : Fin p.size, x.val = n - 2 → (p.perm x).val = 0) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 1) := by
  have hp' : p = (increasingPerm (n - 2) (by omega)).skewSum perm12 :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  refine ⟨by rw [size_skewSum, size_increasingPerm, size_perm12]; omega, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 2 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 2), _⟩ : Fin perm12.size) = ⟨0, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide
  · rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 2 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 2), _⟩ : Fin perm12.size) = ⟨1, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide
private lemma lambda_vals_p2 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![increasingPerm (n - 2) (by omega), perm21] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧ (∀ x : Fin p.size, x.val = n - 2 → (p.perm x).val = 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 0) := by
  have hp' : p = (increasingPerm (n - 2) (by omega)).skewSum perm21 :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  refine ⟨by rw [size_skewSum, size_increasingPerm, size_perm21]; omega, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 2 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 2), _⟩ : Fin perm21.size) = ⟨0, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide
  · rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 2 by omega, ↓reduceDIte]
    rw [show (⟨x.val - (n - 2), _⟩ : Fin perm21.size) = ⟨1, by decide⟩ from
      Fin.ext (by dsimp only; omega)]; decide
private lemma lambda_vals_p3 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧ (∀ x : Fin p.size, x.val = n - 2 → (p.perm x).val = n - 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 0) := by
  have hp' : p = (increasingPerm (n - 1) (by omega)).skewSum perm1 :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  refine ⟨by rw [size_skewSum, size_increasingPerm, size_perm1]; omega, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hlt : x.val < (increasingPerm (n - 1) (by omega)).size := by
      rw [size_increasingPerm]; omega
    rw [val_perm_skewSum]; simp only [hlt, ↓reduceDIte, val_perm_increasingPerm, size_perm1]
    omega
  · rw [val_perm_skewSum]
    simp only [size_increasingPerm, show ¬ x.val < n - 1 by omega, ↓reduceDIte]
    exact val_perm_perm1 _
private lemma lambda_vals_q {n ℓ : ℕ} (hn : 4 ≤ n) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 3)
    (q : PatternPerm)
    (hq : q = perm2431.inflate (![increasingPerm ℓ h1, increasingPerm (n - ℓ - 2) (by omega),
      perm1, perm1] : Fin perm2431.size → PatternPerm)) :
    q.size = n ∧ (∀ x : Fin q.size, x.val = n - 2 → (q.perm x).val = ℓ + 1) ∧
      (∀ x : Fin q.size, x.val = n - 1 → (q.perm x).val = 0) := by
  let k := n - ℓ - 2
  have hk : 0 < k := by omega
  let f132 : Fin perm132.size → PatternPerm := ![increasingPerm ℓ h1, increasingPerm k hk, perm1]
  let α := perm132.inflate f132
  have hvals := perm_perm132_inflate_values h1 hk f132 rfl
  have hα_sz : α.size = n - 1 := by dsimp [α]; rw [hvals.1]; omega
  have hq' : q = α.skewSum perm1 := hq.trans (inflate_perm2431_eq_skewSum _ _)
  subst hq'
  refine ⟨by rw [size_skewSum, hα_sz, size_perm1]; omega, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum]
    simp only [hα_sz, show x.val < n - 1 by omega, ↓reduceDIte, size_perm1]
    have hxval := hvals.2.2.2 ⟨x.val, by rw [hvals.1]; omega⟩ (by dsimp only; omega)
    dsimp [α] at hxval ⊢; omega
  · rw [val_perm_skewSum]
    simp only [hα_sz, show ¬ x.val < n - 1 by omega, ↓reduceDIte]
    exact val_perm_perm1 _
private lemma lambda_val_last_perm2413 {n ℓ : ℕ} (hn : 4 ≤ n) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 3)
    (p : PatternPerm)
    (hp : p = perm2413.inflate (![increasingPerm ℓ h1, increasingPerm (n - ℓ - 2) (by omega),
      perm1, perm1] : Fin perm2413.size → PatternPerm)) :
    p.size = n ∧ (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = ℓ + 1) := by
  let f : Fin perm2413.size → PatternPerm :=
    ![increasingPerm ℓ h1, increasingPerm (n - ℓ - 2) (by omega), perm1, perm1]
  have hp' : p = perm2413.inflate f := hp
  subst hp'
  have hsz : (perm2413.inflate f).size = n := by
    rw [size_perm2413_inflate, size_increasingPerm, size_increasingPerm, size_perm1]; omega
  refine ⟨hsz, fun x hx ↦ ?_⟩
  have hf3_eq : f ⟨3, by decide⟩ = perm1 := rfl
  have hlast_pos : inflatePosOffset perm2413 f ⟨3, by decide⟩ + 1 = n := by
    have hla := inflatePosOffset_last_add perm2413 f
    have hidx : (⟨perm2413.size - 1, Nat.sub_lt perm2413.size_pos Nat.one_pos⟩ :
        Fin perm2413.size) = ⟨3, by decide⟩ := Fin.ext rfl
    rw [hidx] at hla
    have hf3 : (f ⟨3, by decide⟩).size = 1 := by rw [hf3_eq, size_perm1]
    have hsum : ∑ u : Fin perm2413.size, (f u).size = n := by rw [← size_inflate]; exact hsz
    omega
  have hx_eq : x = inflateBlockEmb perm2413 f ⟨3, by decide⟩ ⟨0, (f _).size_pos⟩ :=
    Fin.ext (by rw [val_inflateBlockEmb]; dsimp only; omega)
  rw [hx_eq, val_perm_inflate_block]
  have hv3 : inflateValOffset perm2413 f ⟨3, by decide⟩ = ℓ + 1 := by
    rw [inflateValOffset_def]
    have hfilt : (Finset.univ.filter fun u : Fin perm2413.size ↦
        perm2413.perm u < perm2413.perm ⟨3, by decide⟩) =
        {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hf0 : (f ⟨0, by decide⟩).size = ℓ := size_increasingPerm _ _
    have hf2 : (f ⟨2, by decide⟩).size = 1 := size_perm1
    omega
  have hp0 : ((f ⟨3, by decide⟩).perm ⟨0, (f _).size_pos⟩).val = 0 := by
    have hlt := ((f ⟨3, by decide⟩).perm ⟨0, (f _).size_pos⟩).isLt
    have hs : (f ⟨3, by decide⟩).size = 1 := by rw [hf3_eq, size_perm1]
    omega
  omega
private lemma basisP_ends_p1 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![perm1, increasingPerm (n - 1) (by omega)] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧ (∀ x : Fin p.size, x.val = 0 → (p.perm x).val = n - 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = n - 2) := by
  have hp' : p = perm1.skewSum (increasingPerm (n - 1) (by omega)) :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  refine ⟨by rw [size_skewSum, size_perm1, size_increasingPerm]; omega, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum, dite_eq_left (by rw [size_perm1]; omega), size_increasingPerm,
      val_perm_perm1]; omega
  · rw [val_perm_skewSum, dite_eq_right (by rw [size_perm1]; omega), val_perm_increasingPerm]
    have hs := size_perm1; dsimp only; omega
private lemma basisP_ends_p2 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm312.inflate (![perm1, increasingPerm (n - 3) (by omega), perm21] :
      Fin perm312.size → PatternPerm)) :
    p.size = n ∧ (∀ x : Fin p.size, x.val = 0 → (p.perm x).val = n - 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = n - 3) := by
  let β := (increasingPerm (n - 3) (by omega)).directSum perm21
  have hp' : p = perm1.skewSum β := hp.trans (inflate_perm312_eq_skewSum_directSum _ _ _)
  subst hp'
  have hβ_sz : β.size = n - 1 := by
    dsimp only [β]; rw [size_directSum, size_increasingPerm, size_perm21]; omega
  refine ⟨by rw [size_skewSum, size_perm1, hβ_sz]; omega, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum, dite_eq_left (by rw [size_perm1]; omega), hβ_sz, val_perm_perm1]
    omega
  · rw [val_perm_skewSum, dite_eq_right (by rw [size_perm1]; omega)]
    dsimp only [β]
    rw [val_perm_directSum, dite_eq_right
      (by simp only [size_perm1, size_increasingPerm]; omega)]
    have hs1 := size_perm1; have hs3 := size_increasingPerm (n - 3) (by omega)
    have hp21 : ∀ z : Fin perm21.size, z.val = 1 → (perm21.perm z).val = 0 := fun z hz ↦ by
      rw [show z = ⟨1, by decide⟩ from Fin.ext hz]; decide
    rw [hp21 _ (by dsimp only; omega)]; omega
private lemma basisP_ends_p3 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
      Fin perm21.size → PatternPerm)) :
    p.size = n ∧ (∀ x : Fin p.size, x.val = 0 → (p.perm x).val = 1) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 0) := by
  have hp' : p = (increasingPerm (n - 1) (by omega)).skewSum perm1 :=
    hp.trans (skewSumPerm_eq_perm21_inflate _ _).symm
  subst hp'
  refine ⟨by rw [size_skewSum, size_increasingPerm, size_perm1]; omega, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum, dite_eq_left (by rw [size_increasingPerm]; omega), size_perm1,
      val_perm_increasingPerm]; dsimp only; omega
  · rw [val_perm_skewSum, dite_eq_right (by rw [size_increasingPerm]; omega)]
    exact val_perm_perm1 _
private lemma basisP_ends_p4 {n : ℕ} (hn : 4 ≤ n) (p : PatternPerm)
    (hp : p = perm231.inflate (![perm21, increasingPerm (n - 3) (by omega), perm1] :
      Fin perm231.size → PatternPerm)) :
    p.size = n ∧ (∀ x : Fin p.size, x.val = 0 → (p.perm x).val = 2) ∧
      (∀ x : Fin p.size, x.val = n - 1 → (p.perm x).val = 0) := by
  let α := perm21.directSum (increasingPerm (n - 3) (by omega))
  have hp' : p = α.skewSum perm1 := hp.trans (inflate_perm231_eq_directSum_skewSum _ _ _)
  subst hp'
  have hα_sz : α.size = n - 1 := by
    dsimp only [α]; rw [size_directSum, size_perm21, size_increasingPerm]; omega
  refine ⟨by rw [size_skewSum, hα_sz, size_perm1]; omega, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [val_perm_skewSum, dite_eq_left (by omega), size_perm1]
    dsimp only [α]; rw [val_perm_directSum, dite_eq_left
      (by simp only [size_perm21]; omega)]
    have hp21 : ∀ z : Fin perm21.size, z.val = 0 → (perm21.perm z).val = 1 := fun z hz ↦ by
      rw [show z = ⟨0, by decide⟩ from Fin.ext hz]; decide
    rw [hp21 _ (by dsimp only; omega)]
  · rw [val_perm_skewSum, dite_eq_right (by omega)]; exact val_perm_perm1 _

/-! ### Erratum for Literal Theorem 2.10 -/

private lemma perm2341_ne_of_val0 {q : PatternPerm} {v : ℕ} {P : Prop}
    (hq : q.size = 4 ∧ (∀ x : Fin q.size, x.val = 0 → (q.perm x).val = v) ∧ P)
    (hv : v ≠ 1) : perm2341 ≠ q := fun heq ↦ by
  have := perm_val_at_eq (v₁ := 1) heq (by decide : 0 < 4) size_perm2341 hq.1
    (fun x hx ↦ by rw [show x = ⟨0, by decide⟩ from Fin.ext hx]; decide) hq.2.1
  omega
/-- **Erratum for Theorem 2.10**: the paper's literal function `g` with `312 ↦ 231` omits all
`21[I_k, 12]` for `k ≥ 2` on the domain `Av(\lambda)` (witnessed at `n = 4` by `3412 = 21[I_2, 12]`)
and omits all `21[I_{k+1}, 1]` for `k ≥ 2` on the codomain `Av(\mathcal{P})` (witnessed at
`n = 4` by `2341 = 21[I_3, 1]`). Replacing `312 ↦ 231` by `21[I_k, 12] ↦ 21[I_{k+1}, 1]` for all
`k ≥ 1` repairs the bijection completely. -/
theorem erratum_thm2_10_literal :
    perm3412 ∈ avoidsPOPOfSize 4 popLambda ∧ perm3412.IsSumIrreducible ∧
      perm3412 = perm21.inflate (![increasingPerm 2 (by decide), perm12] :
        Fin perm21.size → PatternPerm) ∧
      perm3412 ≠ perm1 ∧ perm3412 ≠ perm321 ∧ perm3412 ≠ perm312 ∧
      (∀ (k : ℕ) (hk : 1 ≤ k), perm3412 ≠ perm21.inflate (![increasingPerm k hk, perm1] :
        Fin perm21.size → PatternPerm)) ∧
      (∀ (k : ℕ) (hk : 1 ≤ k), perm3412 ≠ perm231.inflate (![increasingPerm k hk, perm21, perm1] :
        Fin perm231.size → PatternPerm)) ∧
      (∀ (k : ℕ) (hk : 1 ≤ k),
        perm3412 ≠ perm21.inflate (![increasingPerm (k + 1) (by omega), perm21] :
          Fin perm21.size → PatternPerm)) ∧
      (∀ (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j),
        perm3412 ≠ perm2431.inflate (![increasingPerm k hk, increasingPerm (j + 1) (by omega),
          perm1, perm1] : Fin perm2431.size → PatternPerm)) ∧
      (∀ (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j),
        perm3412 ≠ perm2413.inflate (![increasingPerm k hk, increasingPerm j hj, perm1, perm1] :
          Fin perm2413.size → PatternPerm)) ∧
      perm2341 ∈ avoidsFinsetOfSize 4 basisP ∧ perm2341.IsSumIrreducible ∧
      perm2341 = perm21.inflate (![increasingPerm 3 (by decide), perm1] :
        Fin perm21.size → PatternPerm) ∧
      perm2341 ≠ perm1 ∧ perm2341 ≠ perm321 ∧ perm2341 ≠ perm231 ∧
      (∀ (k : ℕ) (hk : 1 ≤ k), perm2341 ≠ perm21.inflate (![perm1, increasingPerm k hk] :
        Fin perm21.size → PatternPerm)) ∧
      (∀ (k : ℕ) (hk : 1 ≤ k), perm2341 ≠ perm312.inflate (![perm1, increasingPerm k hk, perm21] :
        Fin perm312.size → PatternPerm)) ∧
      (∀ (k : ℕ) (hk : 1 ≤ k), perm2341 ≠ perm231.inflate (![perm21, increasingPerm k hk, perm1] :
        Fin perm231.size → PatternPerm)) ∧
      (∀ (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j),
        perm2341 ≠ perm41352.inflate (![perm1, increasingPerm k hk, perm1, increasingPerm j hj,
          perm1] : Fin perm41352.size → PatternPerm)) ∧
      (∀ (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j),
        perm2341 ≠ perm3142.inflate (![perm1, increasingPerm k hk, increasingPerm j hj, perm1] :
          Fin perm3142.size → PatternPerm)) := by
  have h3412_mem : perm3412 ∈ avoidsPOPOfSize 4 popLambda := by
    rw [mem_avoidsPOPOfSize, avoidsPOP_popLambda_iff]; exact ⟨size_perm3412, by decide⟩
  have h3412_eq : perm3412 = perm21.inflate (![increasingPerm 2 (by decide), perm12] :
      Fin perm21.size → PatternPerm) := by
    rw [← skewSumPerm_eq_perm21_inflate]
    refine @eq_of_size_eq perm3412 _ (by decide) fun x ↦ ?_
    fin_cases x <;>
      (simp only [val_perm_skewSum, size_increasingPerm, size_perm12]; decide)
  have h2341_mem : perm2341 ∈ avoidsFinsetOfSize 4 basisP := by
    rw [mem_avoidsFinsetOfSize, avoidsFinset_iff]
    refine ⟨by decide, fun σ hσ ↦ ?_⟩
    rw [mem_basisP_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2341_eq : perm2341 = perm21.inflate (![increasingPerm 3 (by decide), perm1] :
      Fin perm21.size → PatternPerm) := by
    rw [← skewSumPerm_eq_perm21_inflate]
    refine @eq_of_size_eq perm2341 _ (by decide) fun x ↦ ?_
    fin_cases x <;>
      (simp only [val_perm_skewSum, size_increasingPerm, size_perm1]; decide)
  refine ⟨h3412_mem, by decide, h3412_eq, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_,
    h2341_mem, by decide, h2341_eq, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm3412, ← skewSumPerm_eq_perm21_inflate, size_skewSum, size_increasingPerm,
      size_perm1] at hsz
    obtain rfl : k = 3 := by omega
    rw [← h2341_eq] at heq; exact (by decide : perm3412 ≠ perm2341) heq
  · intro k hk heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm3412, size_perm231_inflate, size_increasingPerm, size_perm21, size_perm1] at hsz
    obtain rfl : k = 1 := by omega
    rw [perm231_inflate_21_1_eq_perm2431] at heq
    exact (by decide : perm3412 ≠ perm2431) (heq.trans (inflate_eq_self_of_perm1 fun r ↦ by
      rcases fin4_eq_cases size_perm2431 r with rfl | rfl | rfl | rfl <;> rfl))
  · intro k hk heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm3412, ← skewSumPerm_eq_perm21_inflate, size_skewSum, size_increasingPerm,
      size_perm21] at hsz
    obtain rfl : k = 1 := by omega
    obtain ⟨h4, h2, _⟩ := lambda_vals_p2 (n := 4) (by decide) _ rfl
    have := perm_val_at_eq (v₁ := 0) heq (by decide : 2 < 4) size_perm3412 h4
      (fun x hx ↦ by rw [show x = ⟨2, by decide⟩ from Fin.ext hx]; decide) h2
    omega
  · intro k j hk hj heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm3412, size_perm2431_inflate, size_increasingPerm, size_increasingPerm,
      size_perm1] at hsz; omega
  · intro k j hk hj heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm3412, size_perm2413_inflate, size_increasingPerm, size_increasingPerm,
      size_perm1] at hsz
    obtain ⟨rfl, rfl⟩ : k = 1 ∧ j = 1 := by omega
    exact (by decide : perm3412 ≠ perm2413) (heq.trans (inflate_eq_self_of_perm1 fun r ↦ by
      rcases fin4_eq_cases size_perm2413 r with rfl | rfl | rfl | rfl <;> rfl))
  · intro k hk heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm2341, ← skewSumPerm_eq_perm21_inflate, size_skewSum, size_perm1,
      size_increasingPerm] at hsz
    obtain rfl : k = 3 := by omega
    exact perm2341_ne_of_val0 (basisP_ends_p1 (n := 4) (by decide) _ rfl) (by decide) heq
  · intro k hk heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm2341, size_perm312_inflate, size_perm1, size_increasingPerm, size_perm21] at hsz
    obtain rfl : k = 1 := by omega
    exact perm2341_ne_of_val0 (basisP_ends_p2 (n := 4) (by decide) _ rfl) (by decide) heq
  · intro k hk heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm2341, size_perm231_inflate, size_perm21, size_increasingPerm, size_perm1] at hsz
    obtain rfl : k = 1 := by omega
    exact perm2341_ne_of_val0 (basisP_ends_p4 (n := 4) (by decide) _ rfl) (by decide) heq
  · intro k j hk hj heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm2341, size_perm41352_inflate, size_perm1, size_increasingPerm,
      size_increasingPerm] at hsz; omega
  · intro k j hk hj heq
    have hsz := congrArg PatternPerm.size heq
    rw [size_perm2341, size_perm3142_inflate, size_perm1, size_increasingPerm,
      size_increasingPerm] at hsz
    obtain ⟨rfl, rfl⟩ : k = 1 ∧ j = 1 := by omega
    exact (by decide : perm2341 ≠ perm3142) (heq.trans (inflate_eq_self_of_perm1 fun r ↦ by
      rcases fin4_eq_cases size_perm3142 r with rfl | rfl | rfl | rfl <;> rfl))

/-! ### Sharp Repaired Sum-Indecomposable Bijection `gSumIndecomp` -/

/-- The sharp repaired bijection `g` on sum-indecomposable permutations from Theorem 2.10,
replacing `312 ↦ 231` by `21[I_k, 12] ↦ 21[I_{k+1}, 1]` for all `k ≥ 1` (`π` unchanged outside
the sum-indecomposable domain of `Av(\lambda)`). -/
def gSumIndecomp (π : PatternPerm) : PatternPerm :=
  if _ : π.size = 1 then perm1
  else if _ : π.size = 2 then perm21
  else if _ : π.size = 3 then
    if π = perm231 then perm312
    else if π = perm312 then perm231
    else if π = perm321 then perm321
    else π
  else if hn4 : 4 ≤ π.size then
    let ℓ₂ := (π.perm ⟨π.size - 1, by omega⟩).val - 1
    let fallback2413 : PatternPerm :=
      if hℓ₂ : 1 ≤ ℓ₂ ∧ ℓ₂ ≤ π.size - 3 then
        if π = perm2413.inflate (![increasingPerm ℓ₂ hℓ₂.1,
            increasingPerm (π.size - ℓ₂ - 2) (by omega), perm1, perm1] :
            Fin perm2413.size → PatternPerm) then
          perm3142.inflate (![perm1, increasingPerm ℓ₂ hℓ₂.1,
            increasingPerm (π.size - ℓ₂ - 2) (by omega), perm1] :
            Fin perm3142.size → PatternPerm)
        else π
      else π
    if π = perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm12] :
        Fin perm21.size → PatternPerm) then
      perm21.inflate (![increasingPerm (π.size - 1) (by omega), perm1] :
        Fin perm21.size → PatternPerm)
    else if π = perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm21] :
        Fin perm21.size → PatternPerm) then
      perm231.inflate (![perm21, increasingPerm (π.size - 3) (by omega), perm1] :
        Fin perm231.size → PatternPerm)
    else if π = perm21.inflate (![increasingPerm (π.size - 1) (by omega), perm1] :
        Fin perm21.size → PatternPerm) then
      perm21.inflate (![perm1, increasingPerm (π.size - 1) (by omega)] :
        Fin perm21.size → PatternPerm)
    else if π = perm2431.inflate (![increasingPerm (π.size - 3) (by omega), perm1, perm1, perm1] :
        Fin perm2431.size → PatternPerm) then
      perm312.inflate (![perm1, increasingPerm (π.size - 3) (by omega), perm21] :
        Fin perm312.size → PatternPerm)
    else
      let ℓ₁ := (π.perm ⟨π.size - 2, by omega⟩).val - 1
      if hℓ₁ : 1 ≤ ℓ₁ ∧ ℓ₁ ≤ π.size - 4 then
        if π = perm2431.inflate (![increasingPerm ℓ₁ hℓ₁.1,
            increasingPerm (π.size - ℓ₁ - 2) (by omega), perm1, perm1] :
            Fin perm2431.size → PatternPerm) then
          perm41352.inflate (![perm1, increasingPerm ℓ₁ hℓ₁.1, perm1,
            increasingPerm (π.size - ℓ₁ - 3) (by omega), perm1] :
            Fin perm41352.size → PatternPerm)
        else fallback2413
      else fallback2413
  else π
/-- Definitional equation for `gSumIndecomp`. -/
theorem gSumIndecomp_def (π : PatternPerm) :
    gSumIndecomp π =
      if _ : π.size = 1 then perm1
      else if _ : π.size = 2 then perm21
      else if _ : π.size = 3 then
        if π = perm231 then perm312
        else if π = perm312 then perm231
        else if π = perm321 then perm321
        else π
      else if hn4 : 4 ≤ π.size then
        let ℓ₂ := (π.perm ⟨π.size - 1, by omega⟩).val - 1
        let fallback2413 : PatternPerm :=
          if hℓ₂ : 1 ≤ ℓ₂ ∧ ℓ₂ ≤ π.size - 3 then
            if π = perm2413.inflate (![increasingPerm ℓ₂ hℓ₂.1,
                increasingPerm (π.size - ℓ₂ - 2) (by omega), perm1, perm1] :
                Fin perm2413.size → PatternPerm) then
              perm3142.inflate (![perm1, increasingPerm ℓ₂ hℓ₂.1,
                increasingPerm (π.size - ℓ₂ - 2) (by omega), perm1] :
                Fin perm3142.size → PatternPerm)
            else π
          else π
        if π = perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm12] :
            Fin perm21.size → PatternPerm) then
          perm21.inflate (![increasingPerm (π.size - 1) (by omega), perm1] :
            Fin perm21.size → PatternPerm)
        else if π = perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm21] :
            Fin perm21.size → PatternPerm) then
          perm231.inflate (![perm21, increasingPerm (π.size - 3) (by omega), perm1] :
            Fin perm231.size → PatternPerm)
        else if π = perm21.inflate (![increasingPerm (π.size - 1) (by omega), perm1] :
            Fin perm21.size → PatternPerm) then
          perm21.inflate (![perm1, increasingPerm (π.size - 1) (by omega)] :
            Fin perm21.size → PatternPerm)
        else if π = perm2431.inflate (![increasingPerm (π.size - 3) (by omega),
            perm1, perm1, perm1] : Fin perm2431.size → PatternPerm) then
          perm312.inflate (![perm1, increasingPerm (π.size - 3) (by omega), perm21] :
            Fin perm312.size → PatternPerm)
        else
          let ℓ₁ := (π.perm ⟨π.size - 2, by omega⟩).val - 1
          if hℓ₁ : 1 ≤ ℓ₁ ∧ ℓ₁ ≤ π.size - 4 then
            if π = perm2431.inflate (![increasingPerm ℓ₁ hℓ₁.1,
                increasingPerm (π.size - ℓ₁ - 2) (by omega), perm1, perm1] :
                Fin perm2431.size → PatternPerm) then
              perm41352.inflate (![perm1, increasingPerm ℓ₁ hℓ₁.1, perm1,
                increasingPerm (π.size - ℓ₁ - 3) (by omega), perm1] :
                Fin perm41352.size → PatternPerm)
            else fallback2413
          else fallback2413
      else π := by
  rfl
@[simp, grind =] theorem gSumIndecomp_perm1 : gSumIndecomp perm1 = perm1 := by
  rw [gSumIndecomp_def]; simp [size_perm1]
@[simp, grind =] theorem gSumIndecomp_perm21 : gSumIndecomp perm21 = perm21 := by
  rw [gSumIndecomp_def]; simp [size_perm21]
@[simp, grind =] theorem gSumIndecomp_perm231 : gSumIndecomp perm231 = perm312 := by
  rw [gSumIndecomp_def]; simp [size_perm231]
@[simp, grind =] theorem gSumIndecomp_perm312 : gSumIndecomp perm312 = perm231 := by
  rw [gSumIndecomp_def]; simp [size_perm312]
@[simp, grind =] theorem gSumIndecomp_perm321 : gSumIndecomp perm321 = perm321 := by
  rw [gSumIndecomp_def]
  simp only [size_perm321, OfNat.ofNat_ne_one, ↓reduceDIte, Nat.succ_ne_self, ↓reduceIte]
  decide
private lemma size_perm21_inc_one (k : ℕ) (hk : 1 ≤ k) :
    (perm21.inflate (![increasingPerm k hk, perm1] : Fin perm21.size → PatternPerm)).size =
      k + 1 := by
  rw [← skewSumPerm_eq_perm21_inflate, size_skewSum, size_increasingPerm, size_perm1]
private lemma size_perm21_inc_12 (k : ℕ) (hk : 1 ≤ k) :
    (perm21.inflate (![increasingPerm k hk, perm12] : Fin perm21.size → PatternPerm)).size =
      k + 2 := by
  rw [← skewSumPerm_eq_perm21_inflate, size_skewSum, size_increasingPerm, size_perm12]

private lemma size_perm21_inc_21 (k : ℕ) (hk : 1 ≤ k) :
    (perm21.inflate (![increasingPerm (k + 1) (by omega), perm21] :
      Fin perm21.size → PatternPerm)).size = k + 3 := by
  rw [← skewSumPerm_eq_perm21_inflate, size_skewSum, size_increasingPerm, size_perm21]

private lemma skewSum_inc2_perm1 :
    (increasingPerm 2 (by decide)).skewSum perm1 = perm231 := by
  refine eq_of_size_eq (by decide) fun x ↦ ?_
  fin_cases x <;>
    (simp only [val_perm_skewSum, size_increasingPerm, size_perm1]; decide)

private lemma lambda_q_ne_p1_p2_p3 {π : PatternPerm} (hn4 : 4 ≤ π.size) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ π.size - 3)
    (h_eq : π = perm2431.inflate (![increasingPerm k hk1,
      increasingPerm (π.size - k - 2) (by omega), perm1, perm1] :
      Fin perm2431.size → PatternPerm)) :
    π ≠ perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm12] :
        Fin perm21.size → PatternPerm) ∧
      π ≠ perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm21] :
        Fin perm21.size → PatternPerm) ∧
      π ≠ perm21.inflate (![increasingPerm (π.size - 1) (by omega), perm1] :
        Fin perm21.size → PatternPerm) := by
  obtain ⟨hsq, hqa, hqb⟩ := lambda_vals_q hn4 hk1 hk2 π h_eq
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨hs1, _, h1b⟩ := lambda_vals_p1 hn4 _ rfl
    have := perm_val_at_eq heq (by omega : π.size - 1 < π.size) hsq hs1 hqb h1b; omega
  · obtain ⟨hs2, h2a, _⟩ := lambda_vals_p2 hn4 _ rfl
    have := perm_val_at_eq heq (by omega : π.size - 2 < π.size) hsq hs2 hqa h2a; omega
  · obtain ⟨hs3, h3a, _⟩ := lambda_vals_p3 hn4 _ rfl
    have := perm_val_at_eq heq (by omega : π.size - 2 < π.size) hsq hs3 hqa h3a; omega

private lemma gSumIndecomp_of_four_le {π : PatternPerm} (hn4 : 4 ≤ π.size) :
    gSumIndecomp π =
      let ℓ₂ := (π.perm ⟨π.size - 1, by omega⟩).val - 1
      let fallback2413 : PatternPerm :=
        if hℓ₂ : 1 ≤ ℓ₂ ∧ ℓ₂ ≤ π.size - 3 then
          if π = perm2413.inflate (![increasingPerm ℓ₂ hℓ₂.1,
              increasingPerm (π.size - ℓ₂ - 2) (by omega), perm1, perm1] :
              Fin perm2413.size → PatternPerm) then
            perm3142.inflate (![perm1, increasingPerm ℓ₂ hℓ₂.1,
              increasingPerm (π.size - ℓ₂ - 2) (by omega), perm1] :
              Fin perm3142.size → PatternPerm)
          else π
        else π
      if π = perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm12] :
          Fin perm21.size → PatternPerm) then
        perm21.inflate (![increasingPerm (π.size - 1) (by omega), perm1] :
          Fin perm21.size → PatternPerm)
      else if π = perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm21] :
          Fin perm21.size → PatternPerm) then
        perm231.inflate (![perm21, increasingPerm (π.size - 3) (by omega), perm1] :
          Fin perm231.size → PatternPerm)
      else if π = perm21.inflate (![increasingPerm (π.size - 1) (by omega), perm1] :
          Fin perm21.size → PatternPerm) then
        perm21.inflate (![perm1, increasingPerm (π.size - 1) (by omega)] :
          Fin perm21.size → PatternPerm)
      else if π = perm2431.inflate (![increasingPerm (π.size - 3) (by omega),
          perm1, perm1, perm1] : Fin perm2431.size → PatternPerm) then
        perm312.inflate (![perm1, increasingPerm (π.size - 3) (by omega), perm21] :
          Fin perm312.size → PatternPerm)
      else
        let ℓ₁ := (π.perm ⟨π.size - 2, by omega⟩).val - 1
        if hℓ₁ : 1 ≤ ℓ₁ ∧ ℓ₁ ≤ π.size - 4 then
          if π = perm2431.inflate (![increasingPerm ℓ₁ hℓ₁.1,
              increasingPerm (π.size - ℓ₁ - 2) (by omega), perm1, perm1] :
              Fin perm2431.size → PatternPerm) then
            perm41352.inflate (![perm1, increasingPerm ℓ₁ hℓ₁.1, perm1,
              increasingPerm (π.size - ℓ₁ - 3) (by omega), perm1] :
              Fin perm41352.size → PatternPerm)
          else fallback2413
        else fallback2413 := by
  rw [gSumIndecomp_def]
  simp only [dite_eq_right (by omega : π.size ≠ 1), dite_eq_right (by omega : π.size ≠ 2),
    dite_eq_right (by omega : π.size ≠ 3), dite_eq_left hn4]

private lemma perm2431_inc_top_eq {n : ℕ} (hn : 4 ≤ n) (h1 : 0 < n - 3) :
    perm2431.inflate (![increasingPerm (n - 3) h1, perm1, perm1, perm1] :
      Fin perm2431.size → PatternPerm) =
    perm2431.inflate (![increasingPerm (n - 3) h1,
      increasingPerm (n - (n - 3) - 2) (by omega), perm1, perm1] :
      Fin perm2431.size → PatternPerm) := by
  congr 1; funext r; rcases fin4_eq_cases size_perm2431 r with rfl | rfl | rfl | rfl <;>
    (first | rfl | exact (eq_perm1_of_size_eq_one (size_increasingPerm _ _ ▸ by omega)).symm)

/-- Evaluation of `gSumIndecomp` on `21[I_k, 1]` for all `k ≥ 1`. -/
theorem gSumIndecomp_perm21_inc_one {k : ℕ} (hk : 1 ≤ k) :
    gSumIndecomp (perm21.inflate (![increasingPerm k hk, perm1] : Fin perm21.size → PatternPerm)) =
      perm21.inflate (![perm1, increasingPerm k hk] : Fin perm21.size → PatternPerm) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · have hi : increasingPerm 1 hk = perm1 := eq_perm1_of_size_eq_one (by simp)
    rw [← skewSumPerm_eq_perm21_inflate, ← skewSumPerm_eq_perm21_inflate, hi]
    have h21 : perm1.skewSum perm1 = perm21 := by decide
    rw [h21]; exact gSumIndecomp_perm21
  · have hi2 : increasingPerm 2 hk = increasingPerm 2 (by decide) := increasingPerm_congr rfl
    rw [← skewSumPerm_eq_perm21_inflate, ← skewSumPerm_eq_perm21_inflate, hi2]
    have h312 : perm1.skewSum (increasingPerm 2 (by decide)) = perm312 := by
      refine eq_of_size_eq (by decide) fun x ↦ ?_
      fin_cases x <;>
        (simp only [val_perm_skewSum, size_perm1, size_increasingPerm]; decide)
    rw [skewSum_inc2_perm1, h312]; exact gSumIndecomp_perm231
  · let π := perm21.inflate (![increasingPerm k hk, perm1] : Fin perm21.size → PatternPerm)
    have hsz : π.size = k + 1 := size_perm21_inc_one k hk
    have hn4 : 4 ≤ π.size := by omega
    have h_eq3 : π = perm21.inflate (![increasingPerm (π.size - 1) (by omega), perm1] :
        Fin perm21.size → PatternPerm) := by
      refine (skewSumPerm_eq_perm21_inflate _ _).symm.trans ?_
      rw [← skewSumPerm_eq_perm21_inflate]
      congr 1; exact increasingPerm_congr (by omega)
    have hp1_ne : π ≠ perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm12] :
        Fin perm21.size → PatternPerm) := fun heq ↦ by
      obtain ⟨hs3, _, h3b⟩ := lambda_vals_p3 hn4 π h_eq3
      obtain ⟨hs1, _, h1b⟩ := lambda_vals_p1 hn4 _ rfl
      have := perm_val_at_eq heq (by omega : π.size - 1 < π.size) hs3 hs1 h3b h1b; omega
    have hp2_ne : π ≠ perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm21] :
        Fin perm21.size → PatternPerm) := fun heq ↦ by
      obtain ⟨hs3, h3a, _⟩ := lambda_vals_p3 hn4 π h_eq3
      obtain ⟨hs2, h2a, _⟩ := lambda_vals_p2 hn4 _ rfl
      have := perm_val_at_eq heq (by omega : π.size - 2 < π.size) hs3 hs2 h3a h2a; omega
    change gSumIndecomp π = _
    rw [gSumIndecomp_of_four_le hn4, ite_eq_right_iff.mpr fun h ↦ absurd h hp1_ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hp2_ne, ite_eq_left_iff.mpr fun h ↦ absurd h_eq3 h,
      ← skewSumPerm_eq_perm21_inflate, ← skewSumPerm_eq_perm21_inflate]
    congr 1; exact increasingPerm_congr (by omega)

/-- Evaluation of `gSumIndecomp` on `21[I_k, 12]` for all `k ≥ 1` (covering `312 ↦ 231` at
`k = 1` and repairing the omission for `k ≥ 2`). -/
theorem gSumIndecomp_perm21_inc_12 {k : ℕ} (hk : 1 ≤ k) :
    gSumIndecomp (perm21.inflate (![increasingPerm k hk, perm12] : Fin perm21.size → PatternPerm)) =
      perm21.inflate (![increasingPerm (k + 1) (by omega), perm1] :
        Fin perm21.size → PatternPerm) := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · have hi1 : increasingPerm 1 hk = perm1 := eq_perm1_of_size_eq_one (by simp)
    have hi2 : increasingPerm (1 + 1) (by omega) = increasingPerm 2 (by decide) :=
      increasingPerm_congr rfl
    rw [← skewSumPerm_eq_perm21_inflate, ← skewSumPerm_eq_perm21_inflate, hi1, hi2]
    have h312 : perm1.skewSum perm12 = perm312 := by decide
    rw [h312, skewSum_inc2_perm1]; exact gSumIndecomp_perm312
  · let π := perm21.inflate (![increasingPerm k hk, perm12] : Fin perm21.size → PatternPerm)
    have hsz : π.size = k + 2 := size_perm21_inc_12 k hk
    have hn4 : 4 ≤ π.size := by omega
    have h_eq1 : π = perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm12] :
        Fin perm21.size → PatternPerm) := by
      refine (skewSumPerm_eq_perm21_inflate _ _).symm.trans ?_
      rw [← skewSumPerm_eq_perm21_inflate]
      congr 1; exact increasingPerm_congr (by omega)
    change gSumIndecomp π = _
    rw [gSumIndecomp_of_four_le hn4, ite_eq_left_iff.mpr fun h ↦ absurd h_eq1 h,
      ← skewSumPerm_eq_perm21_inflate, ← skewSumPerm_eq_perm21_inflate]
    congr 1; exact increasingPerm_congr (by omega)

/-- Evaluation of `gSumIndecomp` on `21[I_{k+1}, 21]` for all `k ≥ 1`. -/
theorem gSumIndecomp_perm21_inc_21 {k : ℕ} (hk : 1 ≤ k) :
    gSumIndecomp (perm21.inflate (![increasingPerm (k + 1) (by omega), perm21] :
        Fin perm21.size → PatternPerm)) =
      perm231.inflate (![perm21, increasingPerm k hk, perm1] : Fin perm231.size → PatternPerm) := by
  let π := perm21.inflate (![increasingPerm (k + 1) (by omega), perm21] :
    Fin perm21.size → PatternPerm)
  have hsz : π.size = k + 3 := size_perm21_inc_21 k hk
  have hn4 : 4 ≤ π.size := by omega
  have h_eq2 : π = perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm21] :
      Fin perm21.size → PatternPerm) := by
    refine (skewSumPerm_eq_perm21_inflate _ _).symm.trans ?_
    rw [← skewSumPerm_eq_perm21_inflate]
    congr 1; exact increasingPerm_congr (by omega)
  have hp1_ne : π ≠ perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm12] :
      Fin perm21.size → PatternPerm) := fun heq ↦ by
    obtain ⟨hs2, _, h2b⟩ := lambda_vals_p2 hn4 π h_eq2
    obtain ⟨hs1, _, h1b⟩ := lambda_vals_p1 hn4 _ rfl
    have := perm_val_at_eq heq (by omega : π.size - 1 < π.size) hs2 hs1 h2b h1b; omega
  change gSumIndecomp π = _
  rw [gSumIndecomp_of_four_le hn4, ite_eq_right_iff.mpr fun h ↦ absurd h hp1_ne,
    ite_eq_left_iff.mpr fun h ↦ absurd h_eq2 h]
  congr 1; funext r
  rcases fin3_eq_cases size_perm231 r with rfl | rfl | rfl <;>
    (first | rfl | exact increasingPerm_congr (by omega))

/-- Evaluation of `gSumIndecomp` on `231[I_k, 21, 1]` for all `k ≥ 1`. -/
theorem gSumIndecomp_perm231_inc_21_1 {k : ℕ} (hk : 1 ≤ k) :
    gSumIndecomp (perm231.inflate (![increasingPerm k hk, perm21, perm1] :
        Fin perm231.size → PatternPerm)) =
      perm312.inflate (![perm1, increasingPerm k hk, perm21] : Fin perm312.size → PatternPerm) := by
  let π := perm231.inflate (![increasingPerm k hk, perm21, perm1] :
    Fin perm231.size → PatternPerm)
  have hsz : π.size = k + 3 := by
    dsimp only [π]; rw [size_perm231_inflate, size_increasingPerm, size_perm21, size_perm1]
  have hn4 : 4 ≤ π.size := by omega
  have h_eq4 : π = perm2431.inflate (![increasingPerm (π.size - 3) (by omega),
      perm1, perm1, perm1] : Fin perm2431.size → PatternPerm) := by
    refine (perm231_inflate_21_1_eq_perm2431 _).trans ?_
    congr 1; funext r; rcases fin4_eq_cases size_perm2431 r with rfl | rfl | rfl | rfl <;>
      (first | rfl | exact increasingPerm_congr (by omega))
  have h_eq4' := h_eq4.trans (perm2431_inc_top_eq hn4 (by omega))
  obtain ⟨hp1_ne, hp2_ne, hp3_ne⟩ := lambda_q_ne_p1_p2_p3 hn4 (by omega) (by omega) h_eq4'
  change gSumIndecomp π = _
  rw [gSumIndecomp_of_four_le hn4, ite_eq_right_iff.mpr fun h ↦ absurd h hp1_ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hp2_ne, ite_eq_right_iff.mpr fun h ↦ absurd h hp3_ne,
    ite_eq_left_iff.mpr fun h ↦ absurd h_eq4 h]
  congr 1; funext r; rcases fin3_eq_cases size_perm312 r with rfl | rfl | rfl <;>
    (first | rfl | exact increasingPerm_congr (by omega))

/-- Evaluation of `gSumIndecomp` on `2431[I_k, I_{j+1}, 1, 1]` for all `k, j ≥ 1`. -/
theorem gSumIndecomp_perm2431_inc {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    gSumIndecomp (perm2431.inflate (![increasingPerm k hk, increasingPerm (j + 1) (by omega),
        perm1, perm1] : Fin perm2431.size → PatternPerm)) =
      perm41352.inflate (![perm1, increasingPerm k hk, perm1, increasingPerm j hj, perm1] :
        Fin perm41352.size → PatternPerm) := by
  let π := perm2431.inflate (![increasingPerm k hk, increasingPerm (j + 1) (by omega),
    perm1, perm1] : Fin perm2431.size → PatternPerm)
  have hsz : π.size = k + j + 3 := by
    dsimp only [π]
    rw [size_perm2431_inflate, size_increasingPerm, size_increasingPerm, size_perm1]; omega
  have hn4 : 4 ≤ π.size := by omega
  have h_eq : π = perm2431.inflate (![increasingPerm k hk,
      increasingPerm (π.size - k - 2) (by omega), perm1, perm1] :
      Fin perm2431.size → PatternPerm) := by
    conv_lhs => dsimp only [π]
    congr 1; funext r; rcases fin4_eq_cases size_perm2431 r with rfl | rfl | rfl | rfl <;>
      (first | rfl | exact increasingPerm_congr (by omega))
  obtain ⟨hsq, hqa, _⟩ := lambda_vals_q hn4 hk (by omega : k ≤ π.size - 3) π h_eq
  have hval : (π.perm ⟨π.size - 2, by omega⟩).val - 1 = k := by
    have := hqa ⟨π.size - 2, by omega⟩ rfl; omega
  obtain ⟨hp1_ne, hp2_ne, hp3_ne⟩ := lambda_q_ne_p1_p2_p3 hn4 hk (by omega) h_eq
  have hq4_ne : π ≠ perm2431.inflate (![increasingPerm (π.size - 3) (by omega),
      perm1, perm1, perm1] : Fin perm2431.size → PatternPerm) := fun heq ↦ by
    obtain ⟨hs4, h4a, _⟩ := lambda_vals_q hn4 (by omega) (by omega) _
      (perm2431_inc_top_eq hn4 (by omega))
    have := perm_val_at_eq heq (by omega : π.size - 2 < π.size) hsq hs4 hqa h4a; omega
  have hk_range : 1 ≤ (π.perm ⟨π.size - 2, by omega⟩).val - 1 ∧
      (π.perm ⟨π.size - 2, by omega⟩).val - 1 ≤ π.size - 4 := by rw [hval]; omega
  have hinner : π = perm2431.inflate (![increasingPerm
      ((π.perm ⟨π.size - 2, by omega⟩).val - 1) hk_range.1,
      increasingPerm (π.size - ((π.perm ⟨π.size - 2, by omega⟩).val - 1) - 2) (by omega),
      perm1, perm1] : Fin perm2431.size → PatternPerm) := by
    refine h_eq.trans ?_
    congr 1; funext r; rcases fin4_eq_cases size_perm2431 r with rfl | rfl | rfl | rfl <;>
      (first
        | rfl
        | exact increasingPerm_congr hval.symm
        | exact increasingPerm_congr (by rw [hval]))
  change gSumIndecomp π = _
  rw [gSumIndecomp_of_four_le hn4, ite_eq_right_iff.mpr fun h ↦ absurd h hp1_ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hp2_ne, ite_eq_right_iff.mpr fun h ↦ absurd h hp3_ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hq4_ne, dite_eq_left hk_range,
    ite_eq_left_iff.mpr fun h ↦ absurd hinner h]
  congr 1; funext r; rcases fin5_eq_cases size_perm41352 r with rfl | rfl | rfl | rfl | rfl <;>
    (first | rfl | exact increasingPerm_congr hval | exact increasingPerm_congr (by omega))

/-- Evaluation of `gSumIndecomp` on `2413[I_k, I_j, 1, 1]` for all `k, j ≥ 1`. -/
theorem gSumIndecomp_perm2413_inc {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    gSumIndecomp (perm2413.inflate (![increasingPerm k hk, increasingPerm j hj, perm1, perm1] :
        Fin perm2413.size → PatternPerm)) =
      perm3142.inflate (![perm1, increasingPerm k hk, increasingPerm j hj, perm1] :
        Fin perm3142.size → PatternPerm) := by
  let π := perm2413.inflate (![increasingPerm k hk, increasingPerm j hj, perm1, perm1] :
    Fin perm2413.size → PatternPerm)
  have hsz : π.size = k + j + 2 := by
    dsimp only [π]; rw [size_perm2413_inflate, size_increasingPerm, size_increasingPerm, size_perm1]
  have hn4 : 4 ≤ π.size := by omega
  have h_eq : π = perm2413.inflate (![increasingPerm k hk,
      increasingPerm (π.size - k - 2) (by omega), perm1, perm1] :
      Fin perm2413.size → PatternPerm) := by
    conv_lhs => dsimp only [π]
    congr 1; funext r; rcases fin4_eq_cases size_perm2413 r with rfl | rfl | rfl | rfl <;>
      (first | rfl | exact increasingPerm_congr (by omega))
  have hmem2413 : π ∈ inflate2413LambdaFinset π.size :=
    (mem_inflate2413LambdaFinset_iff hn4 π).mpr ⟨k, hk, by omega, h_eq⟩
  have hnot_skew : π ∉ skewDecompLambdaFinset π.size :=
    Finset.disjoint_right.mp (disjoint_skewDecompLambdaFinset_inflate2413 hn4) hmem2413
  have hp1_ne : π ≠ perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm12] :
      Fin perm21.size → PatternPerm) :=
    fun h ↦ hnot_skew ((mem_skewDecompLambdaFinset_iff hn4 π).mpr (Or.inl h))
  have hp2_ne : π ≠ perm21.inflate (![increasingPerm (π.size - 2) (by omega), perm21] :
      Fin perm21.size → PatternPerm) :=
    fun h ↦ hnot_skew ((mem_skewDecompLambdaFinset_iff hn4 π).mpr (Or.inr (Or.inl h)))
  have hp3_ne : π ≠ perm21.inflate (![increasingPerm (π.size - 1) (by omega), perm1] :
      Fin perm21.size → PatternPerm) :=
    fun h ↦ hnot_skew ((mem_skewDecompLambdaFinset_iff hn4 π).mpr (Or.inr (Or.inr (Or.inl h))))
  have hq4_ne : π ≠ perm2431.inflate (![increasingPerm (π.size - 3) (by omega),
      perm1, perm1, perm1] : Fin perm2431.size → PatternPerm) := fun h ↦
    hnot_skew ((mem_skewDecompLambdaFinset_iff hn4 π).mpr (Or.inr (Or.inr (Or.inr
      ⟨π.size - 3, by omega, le_rfl, h.trans (perm2431_inc_top_eq hn4 (by omega))⟩))))
  obtain ⟨_, hval2413⟩ := lambda_val_last_perm2413 hn4 hk (by omega : k ≤ π.size - 3) π h_eq
  have hℓ₂_val : (π.perm ⟨π.size - 1, by omega⟩).val - 1 = k := by
    have := hval2413 ⟨π.size - 1, by omega⟩ rfl; omega
  have hℓ₂_range : 1 ≤ (π.perm ⟨π.size - 1, by omega⟩).val - 1 ∧
      (π.perm ⟨π.size - 1, by omega⟩).val - 1 ≤ π.size - 3 := by rw [hℓ₂_val]; omega
  have hinner2413 : π = perm2413.inflate (![increasingPerm
      ((π.perm ⟨π.size - 1, by omega⟩).val - 1) hℓ₂_range.1,
      increasingPerm (π.size - ((π.perm ⟨π.size - 1, by omega⟩).val - 1) - 2) (by omega),
      perm1, perm1] : Fin perm2413.size → PatternPerm) := by
    refine h_eq.trans ?_
    congr 1; funext r; rcases fin4_eq_cases size_perm2413 r with rfl | rfl | rfl | rfl <;>
      (first
        | rfl
        | exact increasingPerm_congr hℓ₂_val.symm
        | exact increasingPerm_congr (by rw [hℓ₂_val]))
  change gSumIndecomp π = _
  rw [gSumIndecomp_of_four_le hn4]
  simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hp1_ne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hp2_ne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hp3_ne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hq4_ne)]
  by_cases hℓ₁ : 1 ≤ (π.perm ⟨π.size - 2, by omega⟩).val - 1 ∧
      (π.perm ⟨π.size - 2, by omega⟩).val - 1 ≤ π.size - 4
  · rw [dite_eq_left hℓ₁]
    have hq5_ne : π ≠ perm2431.inflate (![increasingPerm
        ((π.perm ⟨π.size - 2, by omega⟩).val - 1) hℓ₁.1,
        increasingPerm (π.size - ((π.perm ⟨π.size - 2, by omega⟩).val - 1) - 2) (by omega),
        perm1, perm1] : Fin perm2431.size → PatternPerm) := fun h ↦
      hnot_skew ((mem_skewDecompLambdaFinset_iff hn4 π).mpr (Or.inr (Or.inr (Or.inr
        ⟨(π.perm ⟨π.size - 2, by omega⟩).val - 1, hℓ₁.1, by omega, h⟩))))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq5_ne, dite_eq_left hℓ₂_range,
      ite_eq_left_iff.mpr fun h ↦ absurd hinner2413 h]
    congr 1; funext r; rcases fin4_eq_cases size_perm3142 r with rfl | rfl | rfl | rfl <;>
      (first | rfl | exact increasingPerm_congr hℓ₂_val | exact increasingPerm_congr (by omega))
  · rw [dite_eq_right hℓ₁, dite_eq_left hℓ₂_range, ite_eq_left_iff.mpr fun h ↦ absurd hinner2413 h]
    congr 1; funext r; rcases fin4_eq_cases size_perm3142 r with rfl | rfl | rfl | rfl <;>
      (first | rfl | exact increasingPerm_congr hℓ₂_val | exact increasingPerm_congr (by omega))

private lemma size_ite {c : Prop} [Decidable c] {a b : PatternPerm} {n : ℕ}
    (ha : a.size = n) (hb : b.size = n) : (if c then a else b).size = n := by
  by_cases h : c
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]; exact ha
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]; exact hb

private lemma size_dite {c : Prop} [Decidable c] {a : c → PatternPerm} {b : ¬ c → PatternPerm}
    {n : ℕ} (ha : ∀ h, (a h).size = n) (hb : ∀ h, (b h).size = n) :
    (if h : c then a h else b h).size = n := by
  by_cases h : c
  · rw [dite_eq_left h]; exact ha h
  · rw [dite_eq_right h]; exact hb h

/-- `gSumIndecomp` preserves permutation size for every `π : PatternPerm`. -/
theorem gSumIndecomp_size (π : PatternPerm) : (gSumIndecomp π).size = π.size := by
  have hpos := π.size_pos
  by_cases h1 : π.size = 1
  · rw [gSumIndecomp_def, dite_eq_left h1, size_perm1, h1]
  · by_cases h2 : π.size = 2
    · rw [gSumIndecomp_def, dite_eq_right h1, dite_eq_left h2, size_perm21, h2]
    · by_cases h3 : π.size = 3
      · rw [gSumIndecomp_def, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        exact size_ite (by rw [size_perm312, h3])
          (size_ite (by rw [size_perm231, h3]) (size_ite (by rw [size_perm321, h3]) rfl))
      · have hn4 : 4 ≤ π.size := by omega
        rw [gSumIndecomp_of_four_le hn4]
        dsimp only
        have hfb : (if hℓ₂ : 1 ≤ (π.perm ⟨π.size - 1, by omega⟩).val - 1 ∧
            (π.perm ⟨π.size - 1, by omega⟩).val - 1 ≤ π.size - 3 then
              if π = perm2413.inflate (![increasingPerm
                  ((π.perm ⟨π.size - 1, by omega⟩).val - 1) hℓ₂.1,
                  increasingPerm (π.size - ((π.perm ⟨π.size - 1, by omega⟩).val - 1) - 2)
                    (by omega), perm1, perm1] : Fin perm2413.size → PatternPerm) then
                perm3142.inflate (![perm1, increasingPerm
                  ((π.perm ⟨π.size - 1, by omega⟩).val - 1) hℓ₂.1,
                  increasingPerm (π.size - ((π.perm ⟨π.size - 1, by omega⟩).val - 1) - 2)
                    (by omega), perm1] : Fin perm3142.size → PatternPerm)
              else π else π).size = π.size :=
          size_dite (fun hℓ₂ ↦ size_ite (by
            rw [size_perm3142_inflate, size_perm1, size_increasingPerm, size_increasingPerm]
            omega) rfl) (fun _ ↦ rfl)
        exact size_ite (by rw [← skewSumPerm_eq_perm21_inflate, size_skewSum,
            size_increasingPerm, size_perm1]; omega)
          (size_ite (by
              rw [size_perm231_inflate, size_perm21, size_increasingPerm, size_perm1]; omega)
            (size_ite (by
                rw [← skewSumPerm_eq_perm21_inflate, size_skewSum, size_perm1,
                  size_increasingPerm]; omega)
              (size_ite (by
                  rw [size_perm312_inflate, size_perm1, size_increasingPerm, size_perm21]; omega)
                (size_dite (fun hℓ₁ ↦ size_ite (by
                    rw [size_perm41352_inflate, size_perm1, size_increasingPerm,
                      size_increasingPerm]; omega) hfb)
                  (fun _ ↦ hfb)))))

private lemma lambda_four_le_decomp {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hπ : π ∈ sumIndecompLambdaFinset n) :
    (π = perm21.inflate (![increasingPerm (n - 2) (by omega), perm12] :
        Fin perm21.size → PatternPerm) ∧
      gSumIndecomp π = perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
        Fin perm21.size → PatternPerm)) ∨
    (π = perm21.inflate (![increasingPerm (n - 2) (by omega), perm21] :
        Fin perm21.size → PatternPerm) ∧
      gSumIndecomp π = perm231.inflate (![perm21, increasingPerm (n - 3) (by omega), perm1] :
        Fin perm231.size → PatternPerm)) ∨
    (π = perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
        Fin perm21.size → PatternPerm) ∧
      gSumIndecomp π = perm21.inflate (![perm1, increasingPerm (n - 1) (by omega)] :
        Fin perm21.size → PatternPerm)) ∨
    (π = perm2431.inflate (![increasingPerm (n - 3) (by omega), perm1, perm1, perm1] :
        Fin perm2431.size → PatternPerm) ∧
      gSumIndecomp π = perm312.inflate (![perm1, increasingPerm (n - 3) (by omega), perm21] :
        Fin perm312.size → PatternPerm)) ∨
    (∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 4),
      π = perm2431.inflate (![increasingPerm k hk1, increasingPerm (n - k - 2) (by omega),
        perm1, perm1] : Fin perm2431.size → PatternPerm) ∧
      gSumIndecomp π = perm41352.inflate (![perm1, increasingPerm k hk1, perm1,
        increasingPerm (n - k - 3) (by omega), perm1] : Fin perm41352.size → PatternPerm)) ∨
    (∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 3),
      π = perm2413.inflate (![increasingPerm k hk1, increasingPerm (n - k - 2) (by omega),
        perm1, perm1] : Fin perm2413.size → PatternPerm) ∧
      gSumIndecomp π = perm3142.inflate (![perm1, increasingPerm k hk1,
        increasingPerm (n - k - 2) (by omega), perm1] : Fin perm3142.size → PatternPerm)) := by
  rw [sumIndecompLambdaFinset_eq_union hn, Finset.mem_union] at hπ
  rcases hπ with hskew | h2413
  · rw [mem_skewDecompLambdaFinset_iff hn] at hskew
    rcases hskew with rfl | rfl | rfl | ⟨ℓ, h1, h2, rfl⟩
    · refine Or.inl ⟨rfl, ?_⟩
      rw [gSumIndecomp_perm21_inc_12 (by omega : 1 ≤ n - 2), ← skewSumPerm_eq_perm21_inflate,
        ← skewSumPerm_eq_perm21_inflate]
      congr 1; exact increasingPerm_congr (by omega)
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      have hsub : perm21.inflate (![increasingPerm (n - 2) (by omega), perm21] :
            Fin perm21.size → PatternPerm) =
          perm21.inflate (![increasingPerm ((n - 3) + 1) (by omega), perm21] :
            Fin perm21.size → PatternPerm) := by
        rw [← skewSumPerm_eq_perm21_inflate, ← skewSumPerm_eq_perm21_inflate]
        congr 1; exact increasingPerm_congr (by omega)
      rw [hsub, gSumIndecomp_perm21_inc_21 (by omega : 1 ≤ n - 3)]
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, gSumIndecomp_perm21_inc_one (by omega : 1 ≤ n - 1)⟩))
    · by_cases htop : ℓ = n - 3
      · subst htop
        have hperm := (perm2431_inc_top_eq hn (by omega)).symm
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hperm, ?_⟩)))
        rw [hperm, ← perm231_inflate_21_1_eq_perm2431, gSumIndecomp_perm231_inc_21_1 h1]
      · have hj : 1 ≤ n - ℓ - 3 := by omega
        have hsub : perm2431.inflate (![increasingPerm ℓ h1,
              increasingPerm (n - ℓ - 2) (by omega), perm1, perm1] :
              Fin perm2431.size → PatternPerm) =
            perm2431.inflate (![increasingPerm ℓ h1,
              increasingPerm ((n - ℓ - 3) + 1) (by omega), perm1, perm1] :
              Fin perm2431.size → PatternPerm) := by
          congr 1; funext r; rcases fin4_eq_cases size_perm2431 r with rfl | rfl | rfl | rfl <;>
            (first | rfl | exact increasingPerm_congr (by omega))
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ, h1, by omega, rfl, ?_⟩))))
        rw [hsub, gSumIndecomp_perm2431_inc h1 hj]
  · rw [mem_inflate2413LambdaFinset_iff hn] at h2413
    rcases h2413 with ⟨ℓ, h1, h2, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ℓ, h1, h2, rfl, gSumIndecomp_perm2413_inc h1 (by omega)⟩))))

/-- `gSumIndecomp` maps `sumIndecompLambdaFinset n` into `sumIndecompBasisPFinset n` for all `n`. -/
theorem gSumIndecomp_mem_sumIndecompBasisPFinset {n : ℕ} {π : PatternPerm}
    (hπ : π ∈ sumIndecompLambdaFinset n) : gSumIndecomp π ∈ sumIndecompBasisPFinset n := by
  have hsz := (mem_sumIndecompLambdaFinset_iff.mp hπ).1
  have hpos := π.size_pos
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
  · obtain rfl := eq_perm1_of_size_eq_one hsz
    rw [gSumIndecomp_perm1, mem_sumIndecompBasisPFinset_iff]
    exact ⟨size_perm1, erratum_lem2_5_perm1.2.1, isSumIrreducible_perm1⟩
  · have hind := (mem_sumIndecompLambdaFinset_iff.mp hπ).2.2
    rcases eq_of_size_eq_two hsz with rfl | rfl
    · exact absurd isSumReducible_perm12 ((isSumIrreducible_iff _).mp hind)
    · rw [gSumIndecomp_perm21, mem_sumIndecompBasisPFinset_iff]
      refine ⟨size_perm21, avoidsFinset_of_size_lt (fun σ hσ ↦ ?_), isSumIrreducible_perm21⟩
      rw [mem_basisP_iff] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hind := (mem_sumIndecompLambdaFinset_iff.mp hπ).2.2
    have hbas : ∀ σ : PatternPerm, σ.size = 3 → σ.AvoidsFinset basisP := fun σ h3 ↦
      avoidsFinset_of_size_lt fun τ hτ ↦ by
        rw [mem_basisP_iff] at hτ
        have h4 : τ.size = 4 := by
          rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        omega
    rcases eq_of_size_eq_three hsz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [gSumIndecomp_perm231, gSumIndecomp_perm312, gSumIndecomp_perm321,
        mem_sumIndecompBasisPFinset_iff] <;>
      first
      | exact absurd (by decide) ((isSumIrreducible_iff _).mp hind)
      | exact ⟨by decide, hbas _ (by decide), by decide⟩
  · rw [sumIndecompBasisPFinset_eq_union hn4]; simp only [Finset.mem_union]
    rcases lambda_four_le_decomp hn4 hπ with
      ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨k, hk1, hk2, _, hq⟩ | ⟨k, hk1, hk2, _, hq⟩
    · exact Or.inl (Or.inl ((mem_skewDecompBasisPFinset_iff hn4 _).mpr
        (Or.inr (Or.inr (Or.inl hq)))))
    · exact Or.inl (Or.inl ((mem_skewDecompBasisPFinset_iff hn4 _).mpr
        (Or.inr (Or.inr (Or.inr hq)))))
    · exact Or.inl (Or.inl ((mem_skewDecompBasisPFinset_iff hn4 _).mpr (Or.inl hq)))
    · exact Or.inl (Or.inl ((mem_skewDecompBasisPFinset_iff hn4 _).mpr (Or.inr (Or.inl hq))))
    · exact Or.inr ((mem_inflate41352BasisPFinset_iff hn4 _).mpr ⟨k, hk1, hk2, hq⟩)
    · exact Or.inl (Or.inr ((mem_inflate3142BasisPFinset_iff hn4 _).mpr ⟨k, hk1, hk2, hq⟩))

private lemma gSumIndecomp_skew_recover {n : ℕ} (hn : 4 ≤ n) {π q : PatternPerm}
    (hπ : π ∈ sumIndecompLambdaFinset n) (hq : gSumIndecomp π = q)
    (hskew : q ∈ skewDecompBasisPFinset n) :
    ((∀ x : Fin q.size, x.val = 0 → (q.perm x).val = 1) →
      π = perm21.inflate (![increasingPerm (n - 2) (by omega), perm12] :
        Fin perm21.size → PatternPerm)) ∧
    ((∀ x : Fin q.size, x.val = 0 → (q.perm x).val = 2) →
      π = perm21.inflate (![increasingPerm (n - 2) (by omega), perm21] :
        Fin perm21.size → PatternPerm)) ∧
    ((∀ x : Fin q.size, x.val = 0 → (q.perm x).val = n - 1) →
      (∀ x : Fin q.size, x.val = n - 1 → (q.perm x).val = n - 2) →
      π = perm21.inflate (![increasingPerm (n - 1) (by omega), perm1] :
        Fin perm21.size → PatternPerm)) ∧
    ((∀ x : Fin q.size, x.val = 0 → (q.perm x).val = n - 1) →
      (∀ x : Fin q.size, x.val = n - 1 → (q.perm x).val = n - 3) →
      π = perm2431.inflate (![increasingPerm (n - 3) (by omega), perm1, perm1, perm1] :
        Fin perm2431.size → PatternPerm)) := by
  rcases lambda_four_le_decomp hn hπ with
    ⟨hp, hgp⟩ | ⟨hp, hgp⟩ | ⟨hp, hgp⟩ | ⟨hp, hgp⟩ |
    ⟨k, hk1, hk2, _, hgp⟩ | ⟨k, hk1, hk2, _, hgp⟩
  · obtain ⟨hsz, h0, _⟩ := basisP_ends_p3 hn q (hq.symm.trans hgp)
    have hv0 := h0 ⟨0, by omega⟩ rfl
    exact ⟨fun _ ↦ hp, fun h ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega),
      fun h _ ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega),
      fun h _ ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega)⟩
  · obtain ⟨hsz, h0, _⟩ := basisP_ends_p4 hn q (hq.symm.trans hgp)
    have hv0 := h0 ⟨0, by omega⟩ rfl
    exact ⟨fun h ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega), fun _ ↦ hp,
      fun h _ ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega),
      fun h _ ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega)⟩
  · obtain ⟨hsz, h0, hlast⟩ := basisP_ends_p1 hn q (hq.symm.trans hgp)
    have hv0 := h0 ⟨0, by omega⟩ rfl; have hvn := hlast ⟨n - 1, by omega⟩ rfl
    exact ⟨fun h ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega),
      fun h ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega), fun _ _ ↦ hp,
      fun _ h ↦ absurd (hvn.symm.trans (h ⟨n - 1, by omega⟩ rfl)) (by omega)⟩
  · obtain ⟨hsz, h0, hlast⟩ := basisP_ends_p2 hn q (hq.symm.trans hgp)
    have hv0 := h0 ⟨0, by omega⟩ rfl; have hvn := hlast ⟨n - 1, by omega⟩ rfl
    exact ⟨fun h ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega),
      fun h ↦ absurd (hv0.symm.trans (h ⟨0, by omega⟩ rfl)) (by omega),
      fun _ h ↦ absurd (hvn.symm.trans (h ⟨n - 1, by omega⟩ rfl)) (by omega), fun _ _ ↦ hp⟩
  · exact absurd ((mem_inflate41352BasisPFinset_iff hn q).mpr ⟨k, hk1, hk2, hq.symm.trans hgp⟩)
      (Finset.disjoint_left.mp (disjoint_skewDecompBasisPFinset_inflate41352 hn) hskew)
  · exact absurd ((mem_inflate3142BasisPFinset_iff hn q).mpr ⟨k, hk1, hk2, hq.symm.trans hgp⟩)
      (Finset.disjoint_left.mp (disjoint_skewDecompBasisPFinset_inflate3142 hn) hskew)

private lemma gSumIndecomp_inflate41352_recover {n : ℕ} (hn : 4 ≤ n) {π q : PatternPerm}
    (hπ : π ∈ sumIndecompLambdaFinset n) (hq : gSumIndecomp π = q)
    (hmem : q ∈ inflate41352BasisPFinset n) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 4),
      π = perm2431.inflate (![increasingPerm k hk1, increasingPerm (n - k - 2) (by omega),
        perm1, perm1] : Fin perm2431.size → PatternPerm) ∧
      q = perm41352.inflate (![perm1, increasingPerm k hk1, perm1,
        increasingPerm (n - k - 3) (by omega), perm1] : Fin perm41352.size → PatternPerm) := by
  have hns := Finset.disjoint_right.mp (disjoint_skewDecompBasisPFinset_inflate41352 hn) hmem
  rw [mem_skewDecompBasisPFinset_iff hn q] at hns
  have hni := Finset.disjoint_right.mp (disjoint_inflate3142_inflate41352 hn) hmem
  rcases lambda_four_le_decomp hn hπ with
    ⟨_, hgp⟩ | ⟨_, hgp⟩ | ⟨_, hgp⟩ | ⟨_, hgp⟩ |
    ⟨k, hk1, hk2, hp, hgp⟩ | ⟨k, hk1, hk2, _, hgp⟩ <;>
    first
    | exact absurd (Or.inl (hq.symm.trans hgp)) hns
    | exact absurd (Or.inr (Or.inl (hq.symm.trans hgp))) hns
    | exact absurd (Or.inr (Or.inr (Or.inl (hq.symm.trans hgp)))) hns
    | exact absurd (Or.inr (Or.inr (Or.inr (hq.symm.trans hgp)))) hns
    | exact ⟨k, hk1, hk2, hp, hq.symm.trans hgp⟩
    | exact absurd ((mem_inflate3142BasisPFinset_iff hn q).mpr ⟨k, hk1, hk2, hq.symm.trans hgp⟩)
        hni

private lemma gSumIndecomp_inflate3142_recover {n : ℕ} (hn : 4 ≤ n) {π q : PatternPerm}
    (hπ : π ∈ sumIndecompLambdaFinset n) (hq : gSumIndecomp π = q)
    (hmem : q ∈ inflate3142BasisPFinset n) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 3),
      π = perm2413.inflate (![increasingPerm k hk1, increasingPerm (n - k - 2) (by omega),
        perm1, perm1] : Fin perm2413.size → PatternPerm) ∧
      q = perm3142.inflate (![perm1, increasingPerm k hk1,
        increasingPerm (n - k - 2) (by omega), perm1] : Fin perm3142.size → PatternPerm) := by
  have hns := Finset.disjoint_right.mp (disjoint_skewDecompBasisPFinset_inflate3142 hn) hmem
  rw [mem_skewDecompBasisPFinset_iff hn q] at hns
  have hni := Finset.disjoint_left.mp (disjoint_inflate3142_inflate41352 hn) hmem
  rcases lambda_four_le_decomp hn hπ with
    ⟨_, hgp⟩ | ⟨_, hgp⟩ | ⟨_, hgp⟩ | ⟨_, hgp⟩ |
    ⟨k, hk1, hk2, _, hgp⟩ | ⟨k, hk1, hk2, hp, hgp⟩ <;>
    first
    | exact absurd (Or.inl (hq.symm.trans hgp)) hns
    | exact absurd (Or.inr (Or.inl (hq.symm.trans hgp))) hns
    | exact absurd (Or.inr (Or.inr (Or.inl (hq.symm.trans hgp)))) hns
    | exact absurd (Or.inr (Or.inr (Or.inr (hq.symm.trans hgp)))) hns
    | exact absurd ((mem_inflate41352BasisPFinset_iff hn q).mpr ⟨k, hk1, hk2, hq.symm.trans hgp⟩)
        hni
    | exact ⟨k, hk1, hk2, hp, hq.symm.trans hgp⟩

/-- `gSumIndecomp` is injective on `sumIndecompLambdaFinset n` for every `n`. -/
theorem gSumIndecomp_injOn (n : ℕ) :
    Set.InjOn gSumIndecomp (sumIndecompLambdaFinset n : Set PatternPerm) := by
  intro π₁ h₁ π₂ h₂ heq
  have hsz₁ := (mem_sumIndecompLambdaFinset_iff.mp h₁).1
  have hsz₂ := (mem_sumIndecompLambdaFinset_iff.mp h₂).1
  have hpos := π₁.size_pos
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
  · exact (eq_perm1_of_size_eq_one hsz₁).trans (eq_perm1_of_size_eq_one hsz₂).symm
  · have hi₁ := (mem_sumIndecompLambdaFinset_iff.mp h₁).2.2
    have hi₂ := (mem_sumIndecompLambdaFinset_iff.mp h₂).2.2
    rcases eq_of_size_eq_two hsz₁ with rfl | rfl
    · exact absurd isSumReducible_perm12 ((isSumIrreducible_iff _).mp hi₁)
    · rcases eq_of_size_eq_two hsz₂ with rfl | rfl
      · exact absurd isSumReducible_perm12 ((isSumIrreducible_iff _).mp hi₂)
      · rfl
  · have hi₁ := (mem_sumIndecompLambdaFinset_iff.mp h₁).2.2
    have hi₂ := (mem_sumIndecompLambdaFinset_iff.mp h₂).2.2
    rcases eq_of_size_eq_three hsz₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd (by decide : perm123.IsSumReducible) ((isSumIrreducible_iff _).mp hi₁)
      | exact absurd (by decide : perm132.IsSumReducible) ((isSumIrreducible_iff _).mp hi₁)
      | exact absurd (by decide : perm213.IsSumReducible) ((isSumIrreducible_iff _).mp hi₁)
      | rcases eq_of_size_eq_three hsz₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd (by decide : perm123.IsSumReducible) ((isSumIrreducible_iff _).mp hi₂)
        | exact absurd (by decide : perm132.IsSumReducible) ((isSumIrreducible_iff _).mp hi₂)
        | exact absurd (by decide : perm213.IsSumReducible) ((isSumIrreducible_iff _).mp hi₂)
        | rfl
        | (simp only [gSumIndecomp_perm231, gSumIndecomp_perm312, gSumIndecomp_perm321] at heq;
            exact absurd heq (by decide))
  · rcases lambda_four_le_decomp hn4 h₁ with
      ⟨hp₁, hq₁⟩ | ⟨hp₁, hq₁⟩ | ⟨hp₁, hq₁⟩ | ⟨hp₁, hq₁⟩ |
      ⟨k₁, hk₁1, hk₁2, hp₁, hq₁⟩ | ⟨k₁, hk₁1, hk₁2, hp₁, hq₁⟩
    · obtain ⟨_, h0, _⟩ := basisP_ends_p3 hn4 _ rfl
      have hskew := (mem_skewDecompBasisPFinset_iff hn4 _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      exact hp₁.trans ((gSumIndecomp_skew_recover hn4 h₂ (heq.symm.trans hq₁) hskew).1 h0).symm
    · obtain ⟨_, h0, _⟩ := basisP_ends_p4 hn4 _ rfl
      have hskew := (mem_skewDecompBasisPFinset_iff hn4 _).mpr (Or.inr (Or.inr (Or.inr rfl)))
      exact hp₁.trans ((gSumIndecomp_skew_recover hn4 h₂ (heq.symm.trans hq₁) hskew).2.1 h0).symm
    · obtain ⟨_, h0, hlast⟩ := basisP_ends_p1 hn4 _ rfl
      have hskew := (mem_skewDecompBasisPFinset_iff hn4 _).mpr (Or.inl rfl)
      exact hp₁.trans
        ((gSumIndecomp_skew_recover hn4 h₂ (heq.symm.trans hq₁) hskew).2.2.1 h0 hlast).symm
    · obtain ⟨_, h0, hlast⟩ := basisP_ends_p2 hn4 _ rfl
      have hskew := (mem_skewDecompBasisPFinset_iff hn4 _).mpr (Or.inr (Or.inl rfl))
      exact hp₁.trans
        ((gSumIndecomp_skew_recover hn4 h₂ (heq.symm.trans hq₁) hskew).2.2.2 h0 hlast).symm
    · have hmem : gSumIndecomp π₁ ∈ inflate41352BasisPFinset n :=
        (mem_inflate41352BasisPFinset_iff hn4 _).mpr ⟨k₁, hk₁1, hk₁2, hq₁⟩
      obtain ⟨k₂, hk₂1, _, hp₂, hq₂⟩ :=
        gSumIndecomp_inflate41352_recover hn4 h₂ heq.symm hmem
      have hfun := inflate_blocks_unique_of_four_le isSimplePerm_perm41352 (by decide)
        (hq₁.symm.trans hq₂)
      have hblk := congrArg PatternPerm.size (congrFun hfun ⟨1, by decide⟩)
      change (increasingPerm k₁ hk₁1).size = (increasingPerm k₂ hk₂1).size at hblk
      rw [size_increasingPerm, size_increasingPerm] at hblk
      subst hblk; rw [hp₁, hp₂]
    · have hmem : gSumIndecomp π₁ ∈ inflate3142BasisPFinset n :=
        (mem_inflate3142BasisPFinset_iff hn4 _).mpr ⟨k₁, hk₁1, hk₁2, hq₁⟩
      obtain ⟨k₂, hk₂1, _, hp₂, hq₂⟩ :=
        gSumIndecomp_inflate3142_recover hn4 h₂ heq.symm hmem
      have hfun := inflate_blocks_unique_of_four_le isSimplePerm_perm3142 (by decide)
        (hq₁.symm.trans hq₂)
      have hblk := congrArg PatternPerm.size (congrFun hfun ⟨1, by decide⟩)
      change (increasingPerm k₁ hk₁1).size = (increasingPerm k₂ hk₂1).size at hblk
      rw [size_increasingPerm, size_increasingPerm] at hblk
      subst hblk; rw [hp₁, hp₂]

/-- Injectivity of `gSumIndecomp` across all sizes on sum-indecomposable elements of
`Av(\lambda)`. -/
theorem gSumIndecomp_inj_of_avoidsPOP_of_isSumIndecomposable {π₁ π₂ : PatternPerm}
    (h₁ : π₁.AvoidsPOP popLambda) (hi₁ : π₁.IsSumIrreducible)
    (h₂ : π₂.AvoidsPOP popLambda) (hi₂ : π₂.IsSumIrreducible)
    (heq : gSumIndecomp π₁ = gSumIndecomp π₂) : π₁ = π₂ := by
  have hsz : π₁.size = π₂.size := by
    rw [← gSumIndecomp_size π₁, heq, gSumIndecomp_size π₂]
  exact gSumIndecomp_injOn π₁.size (mem_sumIndecompLambdaFinset_iff.mpr ⟨rfl, h₁, hi₁⟩)
    (mem_sumIndecompLambdaFinset_iff.mpr ⟨hsz.symm, h₂, hi₂⟩) heq

/-- `gSumIndecomp` restricts to a bijection from `sumIndecompLambdaFinset n` to
`sumIndecompBasisPFinset n` for every `n`. -/
theorem gSumIndecomp_bijOn (n : ℕ) :
    Set.BijOn gSumIndecomp (sumIndecompLambdaFinset n : Set PatternPerm)
      (sumIndecompBasisPFinset n : Set PatternPerm) := by
  have hmaps : Set.MapsTo gSumIndecomp (sumIndecompLambdaFinset n : Set PatternPerm)
      (sumIndecompBasisPFinset n : Set PatternPerm) :=
    fun _ hπ ↦ gSumIndecomp_mem_sumIndecompBasisPFinset hπ
  have hinj := gSumIndecomp_injOn n
  have hcard : (sumIndecompLambdaFinset n).card = (sumIndecompBasisPFinset n).card := by
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · rw [(Finset.eq_empty_iff_forall_notMem (s := sumIndecompLambdaFinset 0)).mpr fun π h ↦ by
          have := (mem_sumIndecompLambdaFinset_iff.mp h).1; have := π.size_pos; omega,
        (Finset.eq_empty_iff_forall_notMem (s := sumIndecompBasisPFinset 0)).mpr fun π h ↦ by
          have := (mem_sumIndecompBasisPFinset_iff.mp h).1; have := π.size_pos; omega]
    · rw [card_sumIndecompLambdaFinset_one, card_sumIndecompBasisPFinset_one]
    · rw [card_sumIndecompLambdaFinset hn2, card_sumIndecompBasisPFinset hn2]
  have himg_eq : (sumIndecompLambdaFinset n).image gSumIndecomp = sumIndecompBasisPFinset n :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun x hx ↦ hmaps hx)
      (by rw [Finset.card_image_of_injOn hinj, hcard])
  refine ⟨hmaps, hinj, fun y hy ↦ ?_⟩
  rw [← himg_eq, Finset.mem_coe, Finset.mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

/-! ### Theorem 2.10: Recursive Bijection `fLambdaToP` and `lambdaToPEquiv` -/

private lemma not_ind_to_dec {π : PatternPerm} (h : ¬ π.IsSumIrreducible) :
    π.IsSumReducible := by
  rw [isSumIrreducible_iff] at h; exact Classical.not_not.mp h

private lemma avoidsBasisP_gSumIndecomp {π : PatternPerm} (hπ : π.AvoidsPOP popLambda)
    (hi : π.IsSumIrreducible) : (gSumIndecomp π).AvoidsFinset basisP :=
  (mem_sumIndecompBasisPFinset_iff.mp (gSumIndecomp_mem_sumIndecompBasisPFinset
    (mem_sumIndecompLambdaFinset_iff.mpr ⟨rfl, hπ, hi⟩))).2.1

private lemma isSumIndecomposable_gSumIndecomp {π : PatternPerm} (hπ : π.AvoidsPOP popLambda)
    (hi : π.IsSumIrreducible) : (gSumIndecomp π).IsSumIrreducible :=
  (mem_sumIndecompBasisPFinset_iff.mp (gSumIndecomp_mem_sumIndecompBasisPFinset
    (mem_sumIndecompLambdaFinset_iff.mpr ⟨rfl, hπ, hi⟩))).2.2

/-- Recursive bijection `f : Av(\lambda) → Av(\mathcal{P})` of Theorem 2.10:
- `f(π) = g(π)` when `π` is sum-indecomposable,
- `f(12[α, β]) = 12[g(α), f(β)]` when `π = α ⊕ β` with `α` sum-indecomposable. -/
noncomputable def fLambdaToP (π : PatternPerm) : PatternPerm :=
  if h : π.IsSumIrreducible then
    gSumIndecomp π
  else
    have hdec : π.IsSumReducible := not_ind_to_dec h
    let p := Classical.choose (existsUnique_directSum_left_irreducible hdec).exists
    (gSumIndecomp p.1).directSum (fLambdaToP p.2)
termination_by π.size
decreasing_by
  have hp := Classical.choose_spec (existsUnique_directSum_left_irreducible hdec).exists
  have hsz : π.size = p.1.size + p.2.size := by rw [hp.2, size_directSum]
  have hp1 : 0 < p.1.size := p.1.size_pos
  change p.2.size < π.size
  omega

/-- On sum-indecomposable permutations, `fLambdaToP` agrees with `gSumIndecomp`. -/
theorem fLambdaToP_of_isSumIndecomposable {π : PatternPerm} (h : π.IsSumIrreducible) :
    fLambdaToP π = gSumIndecomp π := by
  rw [fLambdaToP, dite_eq_left h]

/-- Recursive equation for `fLambdaToP` on `α ⊕ β` with `α` sum-indecomposable. -/
theorem fLambdaToP_directSum {α β : PatternPerm} (hα : α.IsSumIrreducible) :
    fLambdaToP (α.directSum β) = (gSumIndecomp α).directSum (fLambdaToP β) := by
  have hdec : (α.directSum β).IsSumReducible := isSumReducible_directSum α β
  have hnot : ¬ (α.directSum β).IsSumIrreducible := fun h ↦
    (isSumIrreducible_iff (α.directSum β)).mp h hdec
  rw [fLambdaToP, dite_eq_right hnot]
  have hp := Classical.choose_spec (existsUnique_directSum_left_irreducible hdec).exists
  obtain ⟨h1, h2⟩ := directSum_inj_of_isSumIrreducible_left hα hp.1 hp.2
  exact congrArg₂ PatternPerm.directSum (congrArg gSumIndecomp h1.symm)
    (congrArg fLambdaToP h2.symm)

@[simp, grind =] theorem fLambdaToP_perm1 : fLambdaToP perm1 = perm1 := by
  rw [fLambdaToP_of_isSumIndecomposable isSumIrreducible_perm1, gSumIndecomp_perm1]

/-- `fLambdaToP` preserves permutation size for every `π : PatternPerm`. -/
theorem fLambdaToP_size (π : PatternPerm) : (fLambdaToP π).size = π.size := by
  have hind : ∀ n : ℕ, ∀ σ : PatternPerm, σ.size = n → (fLambdaToP σ).size = σ.size := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ hsz
      by_cases h : σ.IsSumIrreducible
      · rw [fLambdaToP_of_isSumIndecomposable h, gSumIndecomp_size]
      · obtain ⟨⟨α, β⟩, ⟨hα, rfl⟩, _⟩ :=
          existsUnique_directSum_left_irreducible (not_ind_to_dec h)
        dsimp only at hα
        rw [fLambdaToP_directSum hα, size_directSum, size_directSum, gSumIndecomp_size,
          ih β.size (by rw [← hsz, size_directSum]; exact Nat.lt_add_of_pos_left α.size_pos) β rfl]
  exact hind π.size π rfl

/-- `fLambdaToP` maps `Av(\lambda)` into `Av(\mathcal{P})`. -/
theorem fLambdaToP_avoidsBasisP {π : PatternPerm} (hπ : π.AvoidsPOP popLambda) :
    (fLambdaToP π).AvoidsFinset basisP := by
  have hind : ∀ n : ℕ, ∀ σ : PatternPerm, σ.size = n → σ.AvoidsPOP popLambda →
      (fLambdaToP σ).AvoidsFinset basisP := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ hsz hσ
      by_cases h : σ.IsSumIrreducible
      · rw [fLambdaToP_of_isSumIndecomposable h]
        exact avoidsBasisP_gSumIndecomp hσ h
      · obtain ⟨⟨α, β⟩, ⟨hα, rfl⟩, _⟩ :=
          existsUnique_directSum_left_irreducible (not_ind_to_dec h)
        dsimp only at hα
        obtain ⟨hα_av, hβ_av⟩ := (avoidsPOP_popLambda_directSum_iff α β).mp hσ
        rw [fLambdaToP_directSum hα, avoidsFinset_basisP_directSum_iff]
        exact ⟨avoidsBasisP_gSumIndecomp hα_av hα,
          ih β.size (by rw [← hsz, size_directSum]; exact Nat.lt_add_of_pos_left α.size_pos)
            β rfl hβ_av⟩
  exact hind π.size π rfl hπ

/-- `fLambdaToP` is injective on `Av(\lambda)`. -/
theorem fLambdaToP_inj_of_avoidsPOP {π₁ π₂ : PatternPerm}
    (h₁ : π₁.AvoidsPOP popLambda) (h₂ : π₂.AvoidsPOP popLambda)
    (heq : fLambdaToP π₁ = fLambdaToP π₂) : π₁ = π₂ := by
  have hind : ∀ n : ℕ, ∀ σ₁ σ₂ : PatternPerm, σ₁.size = n →
      σ₁.AvoidsPOP popLambda → σ₂.AvoidsPOP popLambda →
      fLambdaToP σ₁ = fLambdaToP σ₂ → σ₁ = σ₂ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro σ₁ σ₂ hsz hσ₁ hσ₂ hfeq
      by_cases hi₁ : σ₁.IsSumIrreducible
      · have hg₁_ind := isSumIndecomposable_gSumIndecomp hσ₁ hi₁
        have hi₂ : σ₂.IsSumIrreducible := by
          by_contra hnot
          obtain ⟨⟨α₂, β₂⟩, ⟨hα₂, rfl⟩, _⟩ :=
            existsUnique_directSum_left_irreducible (not_ind_to_dec hnot)
          dsimp only at hα₂
          rw [fLambdaToP_of_isSumIndecomposable hi₁, fLambdaToP_directSum hα₂] at hfeq
          exact (isSumIrreducible_iff _).mp hg₁_ind
            ((isSumReducible_iff_exists_directSum _).mpr ⟨_, _, hfeq⟩)
        rw [fLambdaToP_of_isSumIndecomposable hi₁, fLambdaToP_of_isSumIndecomposable hi₂] at hfeq
        exact gSumIndecomp_inj_of_avoidsPOP_of_isSumIndecomposable hσ₁ hi₁ hσ₂ hi₂ hfeq
      · obtain ⟨⟨α₁, β₁⟩, ⟨hα₁, rfl⟩, _⟩ :=
          existsUnique_directSum_left_irreducible (not_ind_to_dec hi₁)
        dsimp only at hα₁
        have hnot₂ : ¬ σ₂.IsSumIrreducible := by
          intro hi₂
          have hg₂_ind := isSumIndecomposable_gSumIndecomp hσ₂ hi₂
          rw [fLambdaToP_directSum hα₁, fLambdaToP_of_isSumIndecomposable hi₂] at hfeq
          exact (isSumIrreducible_iff _).mp hg₂_ind
            ((isSumReducible_iff_exists_directSum _).mpr ⟨_, _, hfeq.symm⟩)
        obtain ⟨⟨α₂, β₂⟩, ⟨hα₂, rfl⟩, _⟩ :=
          existsUnique_directSum_left_irreducible (not_ind_to_dec hnot₂)
        dsimp only at hα₂
        obtain ⟨hα₁_av, hβ₁_av⟩ := (avoidsPOP_popLambda_directSum_iff α₁ β₁).mp hσ₁
        obtain ⟨hα₂_av, hβ₂_av⟩ := (avoidsPOP_popLambda_directSum_iff α₂ β₂).mp hσ₂
        rw [fLambdaToP_directSum hα₁, fLambdaToP_directSum hα₂] at hfeq
        obtain ⟨hg_eq, hf_eq⟩ := directSum_inj_of_isSumIrreducible_left
          (isSumIndecomposable_gSumIndecomp hα₁_av hα₁)
          (isSumIndecomposable_gSumIndecomp hα₂_av hα₂) hfeq
        have hα_eq := gSumIndecomp_inj_of_avoidsPOP_of_isSumIndecomposable hα₁_av hα₁ hα₂_av hα₂
          hg_eq
        have hβ_eq := ih β₁.size
          (by rw [← hsz, size_directSum]; exact Nat.lt_add_of_pos_left α₁.size_pos)
          β₁ β₂ rfl hβ₁_av hβ₂_av hf_eq
        rw [hα_eq, hβ_eq]
  exact hind π₁.size π₁ π₂ rfl h₁ h₂ heq

/-- **Theorem 2.10 (`\label{lambda to P}`, size-graded bijection)**: for every `n : ℕ`, the sharp
repaired recursive map `fLambdaToP` induces a bijection `Av_n(\lambda) ≃ Av_n(\mathcal{P})`. -/
noncomputable def lambdaToPEquiv (n : ℕ) :
    avoidsPOPOfSize n popLambda ≃ avoidsFinsetOfSize n basisP :=
  Equiv.ofBijective
    (fun π ↦ ⟨fLambdaToP π.1, mem_avoidsFinsetOfSize.mpr
      ⟨(fLambdaToP_size π.1).trans (mem_avoidsPOPOfSize.mp π.2).1,
        fLambdaToP_avoidsBasisP (mem_avoidsPOPOfSize.mp π.2).2⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun π₁ π₂ h ↦ Subtype.ext (fLambdaToP_inj_of_avoidsPOP
          (mem_avoidsPOPOfSize.mp π₁.2).2 (mem_avoidsPOPOfSize.mp π₂.2).2
          (congrArg Subtype.val h)),
        by simp only [Fintype.card_coe]
           exact (isWilfEquivalentPOPFinset_iff_forall _ _).mp wilfEquiv_popLambda_basisP n⟩)

@[simp, grind =] theorem lambdaToPEquiv_apply (n : ℕ) (π : avoidsPOPOfSize n popLambda) :
    (lambdaToPEquiv n π).1 = fLambdaToP π.1 := by
  rfl

/-- **Theorem 2.10 (global recursive bijection)**: the sharp repaired bijection between all
permutations avoiding $\lambda$ and all permutations avoiding $\mathcal{P}$. -/
noncomputable def lambdaToPEquivAll :
    {π : PatternPerm // π.AvoidsPOP popLambda} ≃ {π : PatternPerm // π.AvoidsFinset basisP} :=
  Equiv.ofBijective
    (fun π ↦ ⟨fLambdaToP π.1, fLambdaToP_avoidsBasisP π.2⟩)
    ⟨fun π₁ π₂ h ↦ Subtype.ext (fLambdaToP_inj_of_avoidsPOP π₁.2 π₂.2 (congrArg Subtype.val h)),
      fun σ ↦ by
        let σ' : avoidsFinsetOfSize σ.1.size basisP :=
          ⟨σ.1, mem_avoidsFinsetOfSize.mpr ⟨rfl, σ.2⟩⟩
        let π' := (lambdaToPEquiv σ.1.size).symm σ'
        refine ⟨⟨π'.1, (mem_avoidsPOPOfSize.mp π'.2).2⟩, Subtype.ext ?_⟩
        exact (lambdaToPEquiv_apply σ.1.size π').symm.trans
          (congrArg Subtype.val ((lambdaToPEquiv σ.1.size).apply_symm_apply σ'))⟩

@[simp, grind =] theorem lambdaToPEquivAll_apply
    (π : {π : PatternPerm // π.AvoidsPOP popLambda}) :
    (lambdaToPEquivAll π).1 = fLambdaToP π.1 := by
  rfl

/-- Bijective proof of Wilf equivalence between $\lambda$ and $\mathcal{P}$ deduced directly
from `lambdaToPEquiv`. -/
theorem isWilfEquivalentPOPFinset_of_lambdaToPEquiv :
    IsWilfEquivalentPOPFinset popLambda basisP :=
  isWilfEquivalentPOPFinset_of_equiv fun n _ ↦ lambdaToPEquiv n

end Papers.arxiv_2101_12061
