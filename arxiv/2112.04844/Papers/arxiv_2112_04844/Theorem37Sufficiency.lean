module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04844.ConcreteGraphs
public import Papers.arxiv_2112_04844.OneDimPowerIdeal

/-!
# Theorem 3.7 Sufficiency Constructions (`\mathbb{G}'_1` and `\mathbb{F}_k`)

Formalizes the sufficiency direction of Theorem 3.7 (`\label{3n-2}`) of Chu–Lu
(`arXiv:2112.04844`), constructing `0`-th critical exponents of degree `3 * n - 2` when `\Delta`
contains an induced copy of `\mathbb{G}'_1` or `\mathbb{F}_k` (`2 \le k \le n - 1`).

## Main declarations

* `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_three_mul_sub_two_of_embedding_G1Prime`:
  degree `3 * n - 2` critical exponent from an induced copy of `\mathbb{G}'_1` when
  `\Delta.cliqueNum \le 3` and `3 \le n`.
* `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_three_mul_sub_two_of_embedding_Fk`:
  degree `3 * n - 2` critical exponent from an induced copy of `\mathbb{F}_k`
  (`2 \le k \le n - 1`, `3 \le n`).

## Source correspondence

`main.tex` (`arXiv:2112.04844`, lines 693–702):
* Theorem 3.7 (`\label{3n-2}`, sufficiency):
  `exists_isZeroCriticalExponent_three_mul_sub_two_of_embedding_G1Prime`,
  `exists_isZeroCriticalExponent_three_mul_sub_two_of_embedding_Fk`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04844

open MvPolynomial SimpleGraph

private lemma deg_add_suff {V : Type*} (a b : V →₀ ℕ) :
    (a + b).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) + b.sum (fun _ c ↦ c) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma deg_mono_suff {V : Type*} {a b : V →₀ ℕ} (h : a ≤ b) :
    a.sum (fun _ c ↦ c) ≤ b.sum (fun _ c ↦ c) :=
  let ⟨_, hd⟩ := exists_add_of_le h; hd ▸ (deg_add_suff _ _ ▸ Nat.le_add_right _ _)

section Theorem37Sufficiency

/-- **Theorem 3.7, `\mathbb{G}'_1` sufficiency**: if `Δ.cliqueNum ≤ 3`, `3 ≤ n`, and `Δ` contains
an induced copy of `graphG1Prime`, then `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` admits a
`0`-th critical exponent of degree `3 * n - 2` (`x_0^{n-1} x_1^{n-1} x_2^{n-1} x_3`). -/
theorem exists_isZeroCriticalExponent_three_mul_sub_two_of_embedding_G1Prime {V K : Type*}
    [Finite V] [CommRing K] [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V}
    (hcl : Δ.cliqueNum ≤ 3) {n : ℕ} (hn : 3 ≤ n) (hemb : Nonempty (graphG1Prime ↪g Δ)) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 3 * n - 2 := by
  classical
  obtain ⟨f⟩ := hemb
  let v₀ := f 0; let v₁ := f 1; let v₂ := f 2; let v₃ := f 3
  have h01 : v₀ ≠ v₁ := f.injective.ne (by decide)
  have h02 : v₀ ≠ v₂ := f.injective.ne (by decide)
  have h12 : v₁ ≠ v₂ := f.injective.ne (by decide)
  have h03 : v₀ ≠ v₃ := f.injective.ne (by decide)
  have h13 : v₁ ≠ v₃ := f.injective.ne (by decide)
  have h23 : v₂ ≠ v₃ := f.injective.ne (by decide)
  have hadj01 : Δ.Adj v₀ v₁ := f.map_rel_iff.mpr (by decide)
  have hadj12 : Δ.Adj v₁ v₂ := f.map_rel_iff.mpr (by decide)
  have hadj02 : Δ.Adj v₀ v₂ := f.map_rel_iff.mpr (by decide)
  have hn03 : ¬ Δ.Adj v₀ v₃ := fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hn13 : ¬ Δ.Adj v₁ v₃ := fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  have hn23 : ¬ Δ.Adj v₂ v₃ := fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
  let a : V →₀ ℕ := Finsupp.single v₀ (n - 1) + Finsupp.single v₁ (n - 1) +
    Finsupp.single v₂ (n - 1) + Finsupp.single v₃ 1
  have hadeg : a.sum (fun _ c ↦ c) = 3 * n - 2 := by
    simp only [a, deg_add_suff, Finsupp.sum_single_index]; omega
  refine ⟨a, (isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim Δ).pow n)).mpr
    ⟨fun ha_mem ↦ ?_, fun j ↦ ⟨1, ?_⟩⟩, hadeg⟩
  · obtain ⟨l, hlen, hmin, hle⟩ :=
      (monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim Δ)).mp ha_mem
    let w : (V →₀ ℕ) → ℕ := fun g ↦ g.sum (fun _ c ↦ c) + g v₃
    have hw_add : ∀ g₁ g₂, w (g₁ + g₂) = w g₁ + w g₂ := fun g₁ g₂ ↦ by
      simp only [w, deg_add_suff, Finsupp.add_apply]; omega
    have hw3 : ∀ m ∈ l, 3 ≤ w m := fun m hm ↦ by
      have hmle : m ≤ a := (mem_list_le_sum hm).trans hle
      rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
          ⟨x, y, hxy, hnadj, rfl⟩ | ⟨x, y, z, _, _, _, rfl⟩
      · have hdeg2 : (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ).sum (fun _ c ↦ c) = 2 := by
          simp [deg_add_suff, Finsupp.sum_single_index]
        have hmem4 : ∀ u, 1 ≤ (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) u →
            u = v₀ ∨ u = v₁ ∨ u = v₂ ∨ u = v₃ := fun u hu ↦ by
          have hau : 1 ≤ a u := hu.trans (hmle u)
          by_contra hnot; push Not at hnot
          simp [a, Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2.1,
            Finsupp.single_eq_of_ne hnot.2.2.1, Finsupp.single_eq_of_ne hnot.2.2.2] at hau
        have hv3_pos : 1 ≤ (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) v₃ := by
          rcases hmem4 x (by simp) with rfl | rfl | rfl | rfl <;>
            rcases hmem4 y (by simp) with rfl | rfl | rfl | rfl
          all_goals first
            | exact (hxy rfl).elim
            | exact (hnadj hadj01).elim | exact (hnadj hadj01.symm).elim
            | exact (hnadj hadj02).elim | exact (hnadj hadj02.symm).elim
            | exact (hnadj hadj12).elim | exact (hnadj hadj12.symm).elim
            | simp
        dsimp only [w]; omega
      · dsimp only [w]; simp only [deg_add_suff, Finsupp.sum_single_index]; omega
    have hwa : w a = 3 * n - 1 := by
      dsimp only [w]; rw [hadeg]
      simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h03.symm, Finsupp.single_eq_of_ne h13.symm,
        Finsupp.single_eq_of_ne h23.symm]; omega
    have hbound := (list_weighted_sum_ge w hw_add 3 l hw3).trans
      (Nat.add_le_add (deg_mono_suff hle) (hle v₃))
    rw [hlen] at hbound; dsimp only [w] at hwa; omega
  · let t012 : V →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single v₁ 1 + Finsupp.single v₂ 1
    have ht012 : monomial t012 (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K :=
      monomial_triple_mem_oneDim Δ h01 h02 h12
    by_cases hj3 : j = v₃
    · subst hj3
      let l : List (V →₀ ℕ) := (Finsupp.single v₀ 1 + Finsupp.single v₃ 1) ::
        (Finsupp.single v₁ 1 + Finsupp.single v₃ 1) :: List.replicate (n - 2) t012
      refine monomial_one_mem_of_le (α := l.sum) (fun z ↦ ?_)
        ((show l.length = n by simp [l]; omega) ▸ monomial_list_sum_mem_pow l fun m hm ↦ ?_)
      · simp only [l, List.sum_cons, Finsupp.add_apply, list_sum_replicate_apply, a, t012]
        by_cases h0 : z = v₀
        · subst h0; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
            Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h03]; omega
        · by_cases h1 : z = v₁
          · subst h1; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm,
              Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h13]; omega
          · by_cases h2 : z = v₂
            · subst h2; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h02.symm,
                Finsupp.single_eq_of_ne h12.symm, Finsupp.single_eq_of_ne h23]; omega
            · by_cases h3 : z = v₃
              · subst h3; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h03.symm,
                  Finsupp.single_eq_of_ne h13.symm, Finsupp.single_eq_of_ne h23.symm]; omega
              · simp [Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1,
                  Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3]
      · simp only [l, List.mem_cons, List.mem_replicate] at hm
        rcases hm with rfl | rfl | ⟨_, rfl⟩
        · exact monomial_single_add_single_mem_oneDim h03 hn03
        · exact monomial_single_add_single_mem_oneDim h13 hn13
        · exact ht012
    · by_cases hj012 : j = v₀ ∨ j = v₁ ∨ j = v₂
      · have hne3 : j ≠ v₃ := hj3
        have hnj3 : ¬ Δ.Adj j v₃ := by rcases hj012 with rfl | rfl | rfl <;> assumption
        let l : List (V →₀ ℕ) := (Finsupp.single j 1 + Finsupp.single v₃ 1) ::
          List.replicate (n - 1) t012
        refine monomial_one_mem_of_le (α := l.sum) (fun z ↦ ?_)
          ((show l.length = n by simp [l]; omega) ▸ monomial_list_sum_mem_pow l fun m hm ↦ ?_)
        · simp only [l, List.sum_cons, Finsupp.add_apply, list_sum_replicate_apply, a, t012]
          by_cases h0 : z = v₀
          · subst h0; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
              Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h03]; omega
          · by_cases h1 : z = v₁
            · subst h1; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm,
                Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h13]; omega
            · by_cases h2 : z = v₂
              · subst h2; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h02.symm,
                  Finsupp.single_eq_of_ne h12.symm, Finsupp.single_eq_of_ne h23]; omega
              · by_cases h3 : z = v₃
                · subst h3; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h03.symm,
                    Finsupp.single_eq_of_ne h13.symm, Finsupp.single_eq_of_ne h23.symm,
                    Finsupp.single_eq_of_ne hne3.symm]; omega
                · simp [Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1,
                    Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3]
        · simp only [l, List.mem_cons, List.mem_replicate] at hm
          rcases hm with rfl | ⟨_, rfl⟩
          · exact monomial_single_add_single_mem_oneDim hne3 hnj3
          · exact ht012
      · push Not at hj012
        obtain ⟨hj0, hj1, hj2⟩ := hj012
        have hnot_all : ¬ (Δ.Adj j v₀ ∧ Δ.Adj j v₁ ∧ Δ.Adj j v₂) := fun ⟨hja0, hja1, hja2⟩ ↦ by
          have hcl4 : Δ.IsClique (({j, v₀, v₁, v₂} : Finset V) : Set V) := by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
            all_goals first
              | exact (hxy rfl).elim
              | exact hja0 | exact hja0.symm | exact hja1 | exact hja1.symm
              | exact hja2 | exact hja2.symm | exact hadj01 | exact hadj01.symm
              | exact hadj02 | exact hadj02.symm | exact hadj12 | exact hadj12.symm
          have hcard4 : ({j, v₀, v₁, v₂} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hj0, hj1, hj2]),
              Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
          have := hcard4 ▸ hcl4.card_le_cliqueNum; omega
        have hex : ∃ r r' : V, r ≠ r' ∧ j ≠ r ∧ ¬ Δ.Adj j r ∧ r' ≠ v₃ ∧ ¬ Δ.Adj r' v₃ ∧
            (r = v₀ ∨ r = v₁ ∨ r = v₂) ∧ (r' = v₀ ∨ r' = v₁ ∨ r' = v₂) := by
          by_cases hja0 : Δ.Adj j v₀
          · by_cases hja1 : Δ.Adj j v₁
            · exact ⟨v₂, v₀, h02.symm, hj2, fun h ↦ hnot_all ⟨hja0, hja1, h⟩, h03, hn03,
                Or.inr (Or.inr rfl), Or.inl rfl⟩
            · exact ⟨v₁, v₀, h01.symm, hj1, hja1, h03, hn03, Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact ⟨v₀, v₁, h01, hj0, hja0, h13, hn13, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        obtain ⟨r, r', hrr', hjr, hnjr, hr'3, hnr'3, hr_in, hr'_in⟩ := hex
        let l : List (V →₀ ℕ) := (Finsupp.single j 1 + Finsupp.single r 1) ::
          (Finsupp.single r' 1 + Finsupp.single v₃ 1) :: List.replicate (n - 2) t012
        refine monomial_one_mem_of_le (α := l.sum) (fun z ↦ ?_)
          ((show l.length = n by simp [l]; omega) ▸ monomial_list_sum_mem_pow l fun m hm ↦ ?_)
        · simp only [l, List.sum_cons, Finsupp.add_apply, list_sum_replicate_apply, a, t012]
          have hrr'_le : (Finsupp.single r 1 : V →₀ ℕ) z + (Finsupp.single r' 1) z ≤ 1 := by
            by_cases hzr : z = r
            · subst hzr; simp [Finsupp.single_eq_of_ne hrr']
            · by_cases hzr' : z = r'
              · subst hzr'; simp [Finsupp.single_eq_of_ne hzr]
              · simp [Finsupp.single_eq_of_ne hzr, Finsupp.single_eq_of_ne hzr']
          by_cases h0 : z = v₀
          · subst h0; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
              Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h03,
              Finsupp.single_eq_of_ne hj0.symm]; omega
          · by_cases h1 : z = v₁
            · subst h1; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm,
                Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h13,
                Finsupp.single_eq_of_ne hj1.symm]; omega
            · by_cases h2 : z = v₂
              · subst h2; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h02.symm,
                  Finsupp.single_eq_of_ne h12.symm, Finsupp.single_eq_of_ne h23,
                  Finsupp.single_eq_of_ne hj2.symm]; omega
              · have hzr : z ≠ r := fun h ↦ by
                  rcases hr_in with rfl | rfl | rfl <;> [exact h0 h; exact h1 h; exact h2 h]
                have hzr' : z ≠ r' := fun h ↦ by
                  rcases hr'_in with rfl | rfl | rfl <;> [exact h0 h; exact h1 h; exact h2 h]
                simp only [Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1,
                  Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne hzr,
                  Finsupp.single_eq_of_ne hzr']; omega
        · simp only [l, List.mem_cons, List.mem_replicate] at hm
          rcases hm with rfl | rfl | ⟨_, rfl⟩
          · exact monomial_single_add_single_mem_oneDim hjr hnjr
          · exact monomial_single_add_single_mem_oneDim hr'3 hnr'3
          · exact ht012

private lemma monomial_Fk_bulk_mem_pow {V K : Type*} [CommSemiring K] {Δ : SimpleGraph V}
    {w₀ w₁ : V} (hw01 : w₀ ≠ w₁) :
    ∀ (r : ℕ) (d : V →₀ ℕ), w₀ ∉ d.support → w₁ ∉ d.support → d.sum (fun _ c ↦ c) = r →
      monomial (d + Finsupp.single w₀ r + Finsupp.single w₁ r) (1 : K) ∈
        (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ r
  | 0, d, _, _, hd => by
    rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | r + 1, d, hw0, hw1, hd => by
    classical
    have hne : d.support.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [Finsupp.sum, hemp, Finset.sum_empty] at hd; omega
    obtain ⟨x, hx⟩ := hne
    have hxw0 : x ≠ w₀ := fun h ↦ hw0 (h ▸ hx)
    have hxw1 : x ≠ w₁ := fun h ↦ hw1 (h ▸ hx)
    let d' : V →₀ ℕ := d - Finsupp.single x 1
    have hd_eq : d = d' + Finsupp.single x 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)))).symm
    have hd'_sub : d'.support ⊆ d.support := fun z hz ↦ by
      rw [Finsupp.mem_support_iff] at hz ⊢
      have : d' z ≤ d z := (tsub_le_self : d' ≤ d) z; omega
    have hd'_deg : d'.sum (fun _ c ↦ c) = r := by
      have h := congrArg (fun f : V →₀ ℕ ↦ f.sum fun _ c ↦ c) hd_eq
      rw [deg_add_suff, Finsupp.sum_single_index rfl] at h; omega
    have ih := monomial_Fk_bulk_mem_pow (K := K) (Δ := Δ) hw01 r d'
      (fun h ↦ hw0 (hd'_sub h)) (fun h ↦ hw1 (hd'_sub h)) hd'_deg
    have htri := monomial_triple_mem_oneDim (R := K) Δ hxw0 hxw1 hw01
    have hexp : d' + Finsupp.single x 1 + Finsupp.single w₀ (r + 1) + Finsupp.single w₁ (r + 1) =
        (d' + Finsupp.single w₀ r + Finsupp.single w₁ r) +
          (Finsupp.single x 1 + Finsupp.single w₀ 1 + Finsupp.single w₁ 1) := by
      have hw0 : Finsupp.single w₀ (r + 1) = Finsupp.single w₀ r + Finsupp.single w₀ 1 :=
        Finsupp.single_add w₀ r 1
      have hw1 : Finsupp.single w₁ (r + 1) = Finsupp.single w₁ r + Finsupp.single w₁ 1 :=
        Finsupp.single_add w₁ r 1
      rw [hw0, hw1]; ac_rfl
    rw [← hd_eq] at hexp
    rw [pow_succ, hexp, show monomial (_ + _) (1 : K) = monomial _ 1 * monomial _ 1 by
      rw [monomial_mul_monomial, mul_one]]
    exact Ideal.mul_mem_mul ih htri

/-- **Theorem 3.7, `\mathbb{F}_k` sufficiency**: if `3 ≤ n`, `2 ≤ k ≤ n - 1`, and `Δ` contains an
induced copy of `graphFk k`, then `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` admits a `0`-th
critical exponent of degree `3 * n - 2`. -/
theorem exists_isZeroCriticalExponent_three_mul_sub_two_of_embedding_Fk {V K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 1) (hemb : Nonempty (graphFk k ↪g Δ)) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 3 * n - 2 := by
  classical
  obtain ⟨f⟩ := hemb
  let i0 : Fin (k + 3) := ⟨0, by omega⟩
  let i1 : Fin (k + 3) := ⟨1, by omega⟩
  let ik0 : Fin (k + 3) := ⟨k, by omega⟩
  let ik1 : Fin (k + 3) := ⟨k + 1, by omega⟩
  let ik2 : Fin (k + 3) := ⟨k + 2, by omega⟩
  let w₀ := f ik0; let w₁ := f ik1; let w₂ := f ik2
  have hw01 : w₀ ≠ w₁ := f.injective.ne (by simp [ik0, ik1, Fin.ext_iff])
  have hw02 : w₀ ≠ w₂ := f.injective.ne (by simp [ik0, ik2, Fin.ext_iff])
  have hw12 : w₁ ≠ w₂ := f.injective.ne (by simp [ik1, ik2, Fin.ext_iff])
  have hnw02 : ¬ Δ.Adj w₀ w₂ := fun h ↦ by
    have := f.map_rel_iff.mp h; simp [graphFk_adj, ik0, ik2] at this
  have hnw12 : ¬ Δ.Adj w₁ w₂ := fun h ↦ by
    have := f.map_rel_iff.mp h; simp [graphFk_adj, ik1, ik2] at this
  let c : Fin (k + 3) → ℕ := fun i ↦ if i.val = 0 then n - k else if i.val < k then 1 else 0
  let b₀ : V →₀ ℕ := ∑ i : Fin (k + 3), Finsupp.single (f i) (c i)
  have hb₀_apply : ∀ z : V, b₀ z = if h : ∃ i : Fin (k + 3), f i = z then c h.choose else 0 := by
    intro z
    rw [show b₀ z = ∑ i : Fin (k + 3), (Finsupp.single (f i) (c i) : V →₀ ℕ) z from
      map_sum (Finsupp.lapply z : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ]
    split_ifs with h
    · obtain ⟨i, rfl⟩ := h
      have hch : (⟨i, rfl⟩ : ∃ j, f j = f i).choose = i :=
        f.injective (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, f j = f i))
      rw [hch, Finset.sum_eq_single i
        (fun j _ hji ↦ Finsupp.single_eq_of_ne (f.injective.ne hji.symm))
        (fun hi ↦ absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same]
    · exact Finset.sum_eq_zero fun i _ ↦
        Finsupp.single_eq_of_ne (fun hiz ↦ h ⟨i, hiz.symm⟩)
  have hb₀_f : ∀ i : Fin (k + 3), b₀ (f i) = c i := fun i ↦ by
    rw [hb₀_apply]
    split_ifs with h
    · exact congrArg c (f.injective h.choose_spec)
    · exact absurd ⟨i, rfl⟩ h
  have hb₀_deg : b₀.sum (fun _ m ↦ m) = n - 1 := by
    have hsum : ∀ s : Finset (Fin (k + 3)),
        (∑ i ∈ s, (Finsupp.single (f i) (c i) : V →₀ ℕ)).sum (fun _ m ↦ m) = ∑ i ∈ s, c i := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, deg_add_suff, Finsupp.sum_single_index rfl, ih,
          Finset.sum_insert hi]
    rw [hsum]
    have hsplit : ∑ i : Fin (k + 3), c i = c i0 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 3) ↦ 1 ≤ i.val ∧ i.val < k), c i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (k + 3) ↦ i.val < k)]
      have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 3) ↦ ¬ i.val < k), c i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have := (Finset.mem_filter.mp hi).2; simp only [c]; split_ifs <;> omega
      rw [hrest, add_zero]
      have hpart : Finset.univ.filter (fun i : Fin (k + 3) ↦ i.val < k) =
          insert i0 (Finset.univ.filter (fun i : Fin (k + 3) ↦ 1 ≤ i.val ∧ i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i0]; omega
      rw [hpart, Finset.sum_insert (by simp [i0])]
    have hcard : (Finset.univ.filter (fun i : Fin (k + 3) ↦ 1 ≤ i.val ∧ i.val < k)).card =
        k - 1 := by
      have hbij : Finset.univ.filter (fun i : Fin (k + 3) ↦ 1 ≤ i.val ∧ i.val < k) =
          (Finset.Ico 1 k).attach.image fun j ↦
            (⟨j.1, by have := (Finset.mem_Ico.mp j.2).2; omega⟩ : Fin (k + 3)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i.val, ⟨h1, h2⟩, Fin.ext rfl⟩,
          fun ⟨m, ⟨h1, h2⟩, hm⟩ ↦ hm ▸ ⟨h1, h2⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico]
    have hones : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 3) ↦ 1 ≤ i.val ∧ i.val < k), c i =
        k - 1 := by
      calc _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin (k + 3) ↦ 1 ≤ i.val ∧ i.val < k), 1 :=
            Finset.sum_congr rfl fun i hi ↦ by
              have := (Finset.mem_filter.mp hi).2; simp only [c]; split_ifs <;> omega
        _ = k - 1 := by simp [hcard]
    have hc0 : c i0 = n - k := by simp [c, i0]
    rw [hsplit, hc0, hones]; omega
  have hb₀_nw0 : w₀ ∉ b₀.support := by
    rw [Finsupp.notMem_support_iff, hb₀_f]; simp only [c, ik0]; split_ifs <;> omega
  have hb₀_nw1 : w₁ ∉ b₀.support := by
    rw [Finsupp.notMem_support_iff, hb₀_f]; simp [c, ik1]
  let a : V →₀ ℕ := b₀ + Finsupp.single w₀ (n - 1) + Finsupp.single w₁ (n - 1) + Finsupp.single w₂ 1
  have hadeg : a.sum (fun _ m ↦ m) = 3 * n - 2 := by
    simp only [a, deg_add_suff, hb₀_deg, Finsupp.sum_single_index]; omega
  refine ⟨a, (isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim Δ).pow n)).mpr
    ⟨fun ha_mem ↦ ?_, fun j ↦ ⟨1, ?_⟩⟩, hadeg⟩
  · obtain ⟨l, hlen, hmin, hle⟩ :=
      (monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim Δ)).mp ha_mem
    let S : Finset V :=
      (Finset.univ.filter (fun i : Fin (k + 3) ↦ i.val < k ∨ i.val = k + 2)).image f
    let wS : (V →₀ ℕ) → ℕ := fun g ↦ ∑ x ∈ S, g x
    have hwS_add : ∀ g₁ g₂, wS (g₁ + g₂) = wS g₁ + wS g₂ := fun g₁ g₂ ↦ by
      simp only [wS, Finsupp.add_apply, Finset.sum_add_distrib]
    have ha_supp : ∀ x, 1 ≤ a x → x ∈ S ∨ x = w₀ ∨ x = w₁ := fun x hx ↦ by
      by_cases hx0 : x = w₀
      · exact Or.inr (Or.inl hx0)
      · by_cases hx1 : x = w₁
        · exact Or.inr (Or.inr hx1)
        · by_cases hx2 : x = w₂
          · subst hx2; exact Or.inl (Finset.mem_image.mpr ⟨ik2, by simp [ik2], rfl⟩)
          · simp only [a, Finsupp.add_apply, Finsupp.single_eq_of_ne hx0,
              Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hx2, add_zero] at hx
            rw [hb₀_apply] at hx
            split_ifs at hx with hex
            · obtain ⟨i, rfl⟩ := hex
              have hch : (⟨i, rfl⟩ : ∃ j, f j = f i).choose = i :=
                f.injective (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, f j = f i))
              rw [hch] at hx
              have hik : i.val < k := by simp only [c] at hx; split_ifs at hx <;> omega
              exact Or.inl (Finset.mem_image.mpr ⟨i, by simp [hik], rfl⟩)
            · omega
    have hwS_ge1 : ∀ m ∈ l, 1 ≤ wS m := fun m hm ↦ by
      have hmle : m ≤ a := (mem_list_le_sum hm).trans hle
      by_contra h0
      have hmS : ∀ x ∈ S, m x = 0 := fun x hx ↦ by
        have := Finset.single_le_sum (f := fun y ↦ m y) (fun _ _ ↦ Nat.zero_le _) hx
        change m x ≤ wS m at this; omega
      rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
          ⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, x, huv, hvx, hux, rfl⟩
      · have hu : u = w₀ ∨ u = w₁ := (ha_supp u (hmle u |> le_trans (by simp))).resolve_left
          fun h ↦ by have := hmS u h; simp at this
        have hv : v = w₀ ∨ v = w₁ := (ha_supp v (hmle v |> le_trans (by simp))).resolve_left
          fun h ↦ by have := hmS v h; simp at this
        have hadj01 : Δ.Adj w₀ w₁ := f.map_rel_iff.mpr (by simp [graphFk_adj, ik0, ik1])
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact hnadj hadj01
        · exact hnadj hadj01.symm
        · exact huv rfl
      · have hzero : ∀ y : V, (Finsupp.single u 1 + Finsupp.single v 1 +
            Finsupp.single x 1 : V →₀ ℕ) y = 0 → y ≠ u ∧ y ≠ v ∧ y ≠ x := fun y hy ↦ by
          simp only [Finsupp.add_apply] at hy
          refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
          · subst h; rw [Finsupp.single_eq_same] at hy; omega
          · subst h; rw [Finsupp.single_eq_same] at hy; omega
          · subst h; rw [Finsupp.single_eq_same] at hy; omega
        have h1 : ∀ y : V, 1 ≤ (Finsupp.single u 1 + Finsupp.single v 1 +
            Finsupp.single x 1 : V →₀ ℕ) y → y = w₀ ∨ y = w₁ := fun y hy ↦
          (ha_supp y (hy.trans (hmle y))).resolve_left fun h ↦ by have := hmS y h; omega
        have hpos : ∀ t ∈ [u, v, x],
            1 ≤ (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single x 1 : V →₀ ℕ) t := by
          intro t ht
          by_contra h0
          have h0' : (Finsupp.single u 1 + Finsupp.single v 1 +
              Finsupp.single x 1 : V →₀ ℕ) t = 0 := by omega
          have hz := hzero t h0'
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hz.1 rfl
          · rcases List.mem_cons.mp ht with rfl | ht
            · exact hz.2.1 rfl
            · rcases List.mem_singleton.mp ht with rfl
              exact hz.2.2 rfl
        have hu1 := hpos u (by simp)
        have hv1 := hpos v (by simp)
        have hx1 := hpos x (by simp)
        rcases h1 u hu1 with rfl | rfl <;> rcases h1 v hv1 with rfl | rfl <;>
          rcases h1 x hx1 with rfl | rfl
        all_goals first | exact huv.ne rfl | exact hvx.ne rfl | exact hux.ne rfl
    have hwS_a : wS a = n := by
      have hS_sum : ∀ g : V →₀ ℕ, wS g = ∑ i ∈ Finset.univ.filter
          (fun i : Fin (k + 3) ↦ i.val < k ∨ i.val = k + 2), g (f i) := fun g ↦ by
        simp only [wS, S, Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
      rw [hS_sum]
      have hpt : ∀ i ∈ Finset.univ.filter (fun i : Fin (k + 3) ↦ i.val < k ∨ i.val = k + 2),
          a (f i) = c i + if i = ik2 then 1 else 0 := fun i hi ↦ by
        have hcond := (Finset.mem_filter.mp hi).2
        have hne0 : f i ≠ w₀ := f.injective.ne (by simp [ik0, Fin.ext_iff]; omega)
        have hne1 : f i ≠ w₁ := f.injective.ne (by simp [ik1, Fin.ext_iff]; omega)
        simp only [a, Finsupp.add_apply, hb₀_f, Finsupp.single_eq_of_ne hne0,
          Finsupp.single_eq_of_ne hne1, Finsupp.single_apply, add_zero]
        by_cases hi2 : i = ik2
        · subst hi2; simp [w₂]
        · have hne2 : w₂ ≠ f i := (f.injective.ne (Ne.symm hi2))
          simp [hne2, hi2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      have hsumc : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 3) ↦ i.val < k ∨ i.val = k + 2),
          c i = n - 1 := by
        rw [← hb₀_deg]
        have htot : b₀.sum (fun _ m ↦ m) = ∑ i : Fin (k + 3), c i := by
          have hsum : ∀ s : Finset (Fin (k + 3)),
              (∑ i ∈ s, (Finsupp.single (f i) (c i) : V →₀ ℕ)).sum (fun _ m ↦ m) =
                ∑ i ∈ s, c i := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ih =>
              rw [Finset.sum_insert hi, deg_add_suff, Finsupp.sum_single_index rfl, ih,
                Finset.sum_insert hi]
          exact hsum Finset.univ
        rw [htot, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (k + 3) ↦ i.val < k ∨ i.val = k + 2)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 3) ↦ ¬ (i.val < k ∨ i.val = k + 2)),
            c i = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have := (Finset.mem_filter.mp hi).2; simp only [c]; split_ifs <;> omega
        rw [hz, add_zero]
      have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 3) ↦ i.val < k ∨ i.val = k + 2),
          (if i = ik2 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ik2 (fun i _ hne ↦ by simp [hne])
          (fun h ↦ absurd (by simp [ik2]) h), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      rw [hsumc, hsum1]; omega
    have hwS_eq1 : ∀ m ∈ l, wS m = 1 := by
      have htot := list_weighted_sum_ge wS hwS_add 1 l hwS_ge1
      have hleS : wS l.sum ≤ wS a := Finset.sum_le_sum fun x _ ↦ hle x
      have hsum_eq : wS l.sum = l.length := by
        have : l.length = n := hlen
        have : wS a = n := hwS_a
        omega
      have hlist_eq1 : ∀ xs : List (V →₀ ℕ), (∀ m ∈ xs, 1 ≤ wS m) → wS xs.sum = xs.length →
          ∀ m ∈ xs, wS m = 1 := fun xs ↦ by
        induction xs with
        | nil => intro _ _ _ h; simp at h
        | cons x xs ih =>
          intro hge heq m hm
          rw [List.sum_cons, hwS_add, List.length_cons] at heq
          have hx := hge x List.mem_cons_self
          have hxs := list_weighted_sum_ge wS hwS_add 1 xs
            fun y hy ↦ hge y (List.mem_cons_of_mem _ hy)
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · exact ih (fun y hy ↦ hge y (List.mem_cons_of_mem _ hy)) (by omega) m hm'
      exact hlist_eq1 l hwS_ge1 hsum_eq
    let wW : (V →₀ ℕ) → ℕ := fun g ↦ g w₀ + g w₁ + g w₂
    have hwW_add : ∀ g₁ g₂, wW (g₁ + g₂) = wW g₁ + wW g₂ := fun g₁ g₂ ↦ by
      simp only [wW, Finsupp.add_apply]; omega
    have hwW_ge2 : ∀ m ∈ l, 2 ≤ wW m := fun m hm ↦ by
      have hmle : m ≤ a := (mem_list_le_sum hm).trans hle
      have hm1 : wS m = 1 := hwS_eq1 m hm
      rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
          ⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, x, huv, hvx, hux, rfl⟩
      · have hnot_both : ¬ (u ∈ S ∧ v ∈ S) := fun ⟨huS, hvS⟩ ↦ by
          let f2 : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
          have hsum2 : f2 u + f2 v ≤ wS f2 := by
            calc f2 u + f2 v = ∑ y ∈ ({u, v} : Finset V), f2 y := (Finset.sum_pair huv).symm
              _ ≤ ∑ y ∈ S, f2 y := Finset.sum_le_sum_of_subset
                  (Finset.insert_subset_iff.mpr ⟨huS, Finset.singleton_subset_iff.mpr hvS⟩)
          have : 1 ≤ f2 u := by simp [f2]
          have : 1 ≤ f2 v := by simp [f2]
          have : wS f2 = 1 := hm1
          omega
        have hcheck : ∀ p q : V, p ∈ S → (q = w₀ ∨ q = w₁) → ¬ Δ.Adj p q →
            p = w₂ := fun p q hpS hq hnpq ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpS
          rcases (Finset.mem_filter.mp hi).2 with hik | hi2
          · exfalso; rcases hq with rfl | rfl
            · exact hnpq (f.map_rel_iff.mpr (by simp [graphFk_adj, ik0, hik]))
            · exact hnpq (f.map_rel_iff.mpr (by simp [graphFk_adj, ik1, hik]))
          · exact congrArg f (Fin.ext hi2)
        have hu_mem := ha_supp u (hmle u |> le_trans (by simp))
        have hv_mem := ha_supp v (hmle v |> le_trans (by simp))
        rcases hu_mem with huS | huW
        · rcases hv_mem with hvS | hvW
          · exact (hnot_both ⟨huS, hvS⟩).elim
          · obtain rfl := hcheck u v huS hvW hnadj
            dsimp only [wW]; rcases hvW with rfl | rfl <;>
              (simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega)
        · rcases hv_mem with hvS | hvW
          · obtain rfl := hcheck v u hvS huW (fun h ↦ hnadj h.symm)
            dsimp only [wW]; rcases huW with rfl | rfl <;>
              (simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega)
          · exfalso
            have hadj01 : Δ.Adj w₀ w₁ := f.map_rel_iff.mpr (by simp [graphFk_adj, ik0, ik1])
            rcases huW with rfl | rfl <;> rcases hvW with rfl | rfl
            · exact huv rfl
            · exact hnadj hadj01
            · exact hnadj hadj01.symm
            · exact huv rfl
      · have hnot2 : ∀ p q : V, p ≠ q → p ∈ S → q ∈ S →
            1 ≤ (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single x 1 : V →₀ ℕ) p →
            1 ≤ (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single x 1 : V →₀ ℕ) q →
            False := fun p q hpq hpS hqS hp hq ↦ by
          let f3 : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single x 1
          have hsub : ({p, q} : Finset V) ⊆ S :=
            Finset.insert_subset_iff.mpr ⟨hpS, Finset.singleton_subset_iff.mpr hqS⟩
          have hsum2 : f3 p + f3 q ≤ wS f3 := by
            calc f3 p + f3 q = ∑ y ∈ ({p, q} : Finset V), f3 y := (Finset.sum_pair hpq).symm
              _ ≤ ∑ y ∈ S, f3 y := Finset.sum_le_sum_of_subset hsub
          change f3 p + f3 q ≤ wS f3 at hsum2
          change 1 ≤ f3 p at hp; change 1 ≤ f3 q at hq
          have : wS f3 = 1 := hm1
          omega
        have hpos : ∀ t ∈ [u, v, x],
            1 ≤ (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single x 1 : V →₀ ℕ) t := by
          intro t ht
          by_contra h0
          have h0' : (Finsupp.single u 1 + Finsupp.single v 1 +
              Finsupp.single x 1 : V →₀ ℕ) t = 0 := by omega
          simp only [Finsupp.add_apply] at h0'
          rcases List.mem_cons.mp ht with rfl | ht
          · rw [Finsupp.single_eq_same] at h0'; omega
          · rcases List.mem_cons.mp ht with rfl | ht
            · rw [Finsupp.single_eq_same] at h0'; omega
            · rcases List.mem_singleton.mp ht with rfl
              rw [Finsupp.single_eq_same] at h0'; omega
        have hu1 := hpos u (by simp)
        have hv1 := hpos v (by simp)
        have hx1 := hpos x (by simp)
        have hu_mem := ha_supp u (hu1.trans (hmle u))
        have hv_mem := ha_supp v (hv1.trans (hmle v))
        have hx_mem := ha_supp x (hx1.trans (hmle x))
        rcases hu_mem with huS | huW <;> rcases hv_mem with hvS | hvW <;>
          rcases hx_mem with hxS | hxW
        · exact (hnot2 u v huv.ne huS hvS hu1 hv1).elim
        · exact (hnot2 u v huv.ne huS hvS hu1 hv1).elim
        · exact (hnot2 u x hux.ne huS hxS hu1 hx1).elim
        · dsimp only [wW]; rcases hvW with rfl | rfl <;> rcases hxW with rfl | rfl
          · exact (hvx.ne rfl).elim
          · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · exact (hvx.ne rfl).elim
        · exact (hnot2 v x hvx.ne hvS hxS hv1 hx1).elim
        · dsimp only [wW]; rcases huW with rfl | rfl <;> rcases hxW with rfl | rfl
          · exact (hux.ne rfl).elim
          · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · exact (hux.ne rfl).elim
        · dsimp only [wW]; rcases huW with rfl | rfl <;> rcases hvW with rfl | rfl
          · exact (huv.ne rfl).elim
          · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · exact (huv.ne rfl).elim
        · rcases huW with rfl | rfl <;> rcases hvW with rfl | rfl <;>
            rcases hxW with rfl | rfl
          all_goals first | exact (huv.ne rfl).elim | exact (hvx.ne rfl).elim |
            exact (hux.ne rfl).elim
    have hwW_a : wW a = 2 * n - 1 := by
      dsimp only [wW]
      simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hw01, Finsupp.single_eq_of_ne hw01.symm,
        Finsupp.single_eq_of_ne hw02, Finsupp.single_eq_of_ne hw02.symm,
        Finsupp.single_eq_of_ne hw12, Finsupp.single_eq_of_ne hw12.symm]
      have hbw0 : b₀ w₀ = 0 := by
        rw [hb₀_f]; simp only [c, ik0]; split_ifs <;> omega
      have hbw1 : b₀ w₁ = 0 := by rw [hb₀_f]; simp [c, ik1]
      have hbw2 : b₀ w₂ = 0 := by rw [hb₀_f]; simp [c, ik2]
      rw [hbw0, hbw1, hbw2]; omega
    have hbound := (list_weighted_sum_ge wW hwW_add 2 l hwW_ge2).trans
      (Nat.add_le_add (Nat.add_le_add (hle w₀) (hle w₁)) (hle w₂))
    rw [hlen] at hbound; dsimp only [wW] at hwW_a; omega
  · have hbulk : ∀ (x : V), 1 ≤ b₀ x →
        monomial ((b₀ - Finsupp.single x 1) + Finsupp.single w₀ (n - 2) +
          Finsupp.single w₁ (n - 2)) (1 : K) ∈
          (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ (n - 2) := fun x hx ↦ by
      let d' : V →₀ ℕ := b₀ - Finsupp.single x 1
      have hsub : d'.support ⊆ b₀.support := fun z hz ↦ by
        rw [Finsupp.mem_support_iff] at hz ⊢
        have : d' z ≤ b₀ z := (tsub_le_self : d' ≤ b₀) z; omega
      have hdeg : d'.sum (fun _ m ↦ m) = n - 2 := by
        have heq : b₀ = d' + Finsupp.single x 1 :=
          (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx)).symm
        have h := congrArg (fun g : V →₀ ℕ ↦ g.sum fun _ m ↦ m) heq
        rw [deg_add_suff, Finsupp.sum_single_index rfl, hb₀_deg] at h; omega
      exact monomial_Fk_bulk_mem_pow hw01 (n - 2) d'
        (fun h ↦ hb₀_nw0 (hsub h)) (fun h ↦ hb₀_nw1 (hsub h)) hdeg
    have hb0_i0 : 1 ≤ b₀ (f i0) := by rw [hb₀_f]; simp [c, i0]; omega
    have hb0_i1 : 1 ≤ b₀ (f i1) := by
      rw [hb₀_f]; simp only [c, i1]; split_ifs <;> omega
    by_cases hj_range : ∃ i : Fin (k + 3), f i = j
    · obtain ⟨i, rfl⟩ := hj_range
      by_cases hik : i.val < k
      · let i' : Fin (k + 3) := if i.val = 0 then i1 else i0
        have hii' : i ≠ i' := by
          have hi0v : i0.val = 0 := rfl
          have hi1v : i1.val = 1 := rfl
          simp only [i', ne_eq, Fin.ext_iff]; split_ifs <;> omega
        have hi'k : i'.val < k := by simp only [i']; split_ifs <;> simp [i0, i1] <;> omega
        have hbi' : 1 ≤ b₀ (f i') := by
          simp only [i']; split_ifs
          · exact hb0_i1
          · exact hb0_i0
        have hnadj_ii' : ¬ Δ.Adj (f i) (f i') := fun h ↦ by
          have := f.map_rel_iff.mp h; simp only [graphFk_adj] at this; omega
        have h1 := monomial_single_add_single_mem_oneDim (R := K) (f.injective.ne hii') hnadj_ii'
        have h2 := monomial_triple_mem_oneDim (R := K) Δ hw01 hw02 hw12
        have h3 := hbulk (f i') hbi'
        have hexp : a + Finsupp.single (f i) 1 =
            ((b₀ - Finsupp.single (f i') 1) + Finsupp.single w₀ (n - 2) +
              Finsupp.single w₁ (n - 2)) +
              (Finsupp.single w₀ 1 + Finsupp.single w₁ 1 + Finsupp.single w₂ 1) +
              (Finsupp.single (f i) 1 + Finsupp.single (f i') 1) := by
          have hcancel : b₀ = (b₀ - Finsupp.single (f i') 1) + Finsupp.single (f i') 1 :=
            (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hbi')).symm
          have hw0_eq : Finsupp.single w₀ (n - 1) = Finsupp.single w₀ (n - 2) +
              Finsupp.single w₀ 1 := by rw [← Finsupp.single_add]; congr 1; omega
          have hw1_eq : Finsupp.single w₁ (n - 1) = Finsupp.single w₁ (n - 2) +
              Finsupp.single w₁ 1 := by rw [← Finsupp.single_add]; congr 1; omega
          simp only [a]; nth_rw 1 [hcancel]; rw [hw0_eq, hw1_eq]; ac_rfl
        rw [show n = (n - 2) + 1 + 1 by omega, pow_succ, pow_succ, hexp,
          show monomial (_ + _ + _) (1 : K) = monomial _ 1 * monomial _ 1 * monomial _ 1 by
            rw [monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h3 h2) h1
      · by_cases hi_w0 : i = ik0
        · subst hi_w0
          have h1 := monomial_single_add_single_mem_oneDim (R := K) hw02 hnw02
          have h2 := monomial_Fk_bulk_mem_pow (K := K) (Δ := Δ) hw01 (n - 1) b₀
            hb₀_nw0 hb₀_nw1 hb₀_deg
          have hexp : a + Finsupp.single w₀ 1 =
              (b₀ + Finsupp.single w₀ (n - 1) + Finsupp.single w₁ (n - 1)) +
                (Finsupp.single w₀ 1 + Finsupp.single w₂ 1) := by simp only [a]; ac_rfl
          rw [show n = (n - 1) + 1 by omega, pow_succ, hexp,
            show monomial (_ + _) (1 : K) = monomial _ 1 * monomial _ 1 by
              rw [monomial_mul_monomial, mul_one]]
          exact Ideal.mul_mem_mul h2 h1
        · by_cases hi_w1 : i = ik1
          · subst hi_w1
            have h1 := monomial_single_add_single_mem_oneDim (R := K) hw12 hnw12
            have h2 := monomial_Fk_bulk_mem_pow (K := K) (Δ := Δ) hw01 (n - 1) b₀
              hb₀_nw0 hb₀_nw1 hb₀_deg
            have hexp : a + Finsupp.single w₁ 1 =
                (b₀ + Finsupp.single w₀ (n - 1) + Finsupp.single w₁ (n - 1)) +
                  (Finsupp.single w₁ 1 + Finsupp.single w₂ 1) := by simp only [a]; ac_rfl
            rw [show n = (n - 1) + 1 by omega, pow_succ, hexp,
              show monomial (_ + _) (1 : K) = monomial _ 1 * monomial _ 1 by
                rw [monomial_mul_monomial, mul_one]]
            exact Ideal.mul_mem_mul h2 h1
          · have hi_w2 : i = ik2 := Fin.ext (by
              have hne0 : i.val ≠ k := fun h ↦ hi_w0 (Fin.ext (by simpa [ik0] using h))
              have hne1 : i.val ≠ k + 1 := fun h ↦ hi_w1 (Fin.ext (by simpa [ik1] using h))
              have hlt : i.val < k + 3 := i.isLt
              simp only [ik2]; omega)
            subst hi_w2
            have h1 := monomial_single_add_single_mem_oneDim (R := K) hw02 hnw02
            have h2 := monomial_single_add_single_mem_oneDim (R := K) hw12 hnw12
            have h3 := hbulk (f i0) hb0_i0
            have hle_exp : ((b₀ - Finsupp.single (f i0) 1) + Finsupp.single w₀ (n - 2) +
                Finsupp.single w₁ (n - 2)) + (Finsupp.single w₀ 1 + Finsupp.single w₂ 1) +
                (Finsupp.single w₁ 1 + Finsupp.single w₂ 1) ≤ a + Finsupp.single w₂ 1 := by
              have hsub : b₀ - Finsupp.single (f i0) 1 ≤ b₀ := tsub_le_self
              have hw0_eq : Finsupp.single w₀ (n - 2) + Finsupp.single w₀ 1 =
                  Finsupp.single w₀ (n - 1) := by rw [← Finsupp.single_add]; congr 1; omega
              have hw1_eq : Finsupp.single w₁ (n - 2) + Finsupp.single w₁ 1 =
                  Finsupp.single w₁ (n - 1) := by rw [← Finsupp.single_add]; congr 1; omega
              intro z; simp only [a, Finsupp.add_apply]
              have hz := hsub z
              have h0 := congrArg (fun g : V →₀ ℕ ↦ g z) hw0_eq
              have h1' := congrArg (fun g : V →₀ ℕ ↦ g z) hw1_eq
              simp only [Finsupp.add_apply] at h0 h1'; omega
            refine monomial_one_mem_of_le hle_exp ?_
            rw [show n = (n - 2) + 1 + 1 by omega, pow_succ, pow_succ,
              show monomial (_ + _ + _) (1 : K) = monomial _ 1 * monomial _ 1 * monomial _ 1 by
                rw [monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]]
            exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h3 h1) h2
    · have hjw0 : j ≠ w₀ := fun h ↦ hj_range ⟨ik0, h.symm⟩
      have hji0 : j ≠ f i0 := fun h ↦ hj_range ⟨i0, h.symm⟩
      have hw0i0 : w₀ ≠ f i0 := f.injective.ne (by simp [ik0, i0, Fin.ext_iff]; omega)
      have h1 := monomial_triple_mem_oneDim (R := K) Δ hjw0 hji0 hw0i0
      have h2 := monomial_single_add_single_mem_oneDim (R := K) hw12 hnw12
      have h3 := hbulk (f i0) hb0_i0
      have hexp : a + Finsupp.single j 1 =
          ((b₀ - Finsupp.single (f i0) 1) + Finsupp.single w₀ (n - 2) +
            Finsupp.single w₁ (n - 2)) +
            (Finsupp.single j 1 + Finsupp.single w₀ 1 + Finsupp.single (f i0) 1) +
            (Finsupp.single w₁ 1 + Finsupp.single w₂ 1) := by
        have hcancel : b₀ = (b₀ - Finsupp.single (f i0) 1) + Finsupp.single (f i0) 1 :=
          (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hb0_i0)).symm
        have hw0_eq : Finsupp.single w₀ (n - 1) = Finsupp.single w₀ (n - 2) +
            Finsupp.single w₀ 1 := by rw [← Finsupp.single_add]; congr 1; omega
        have hw1_eq : Finsupp.single w₁ (n - 1) = Finsupp.single w₁ (n - 2) +
            Finsupp.single w₁ 1 := by rw [← Finsupp.single_add]; congr 1; omega
        simp only [a]; nth_rw 1 [hcancel]; rw [hw0_eq, hw1_eq]; ac_rfl
      rw [show n = (n - 2) + 1 + 1 by omega, pow_succ, pow_succ, hexp,
        show monomial (_ + _ + _) (1 : K) = monomial _ 1 * monomial _ 1 * monomial _ 1 by
          rw [monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h3 h1) h2

end Theorem37Sufficiency

end Papers.arxiv_2112_04844
