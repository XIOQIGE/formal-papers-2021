module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Kharaghani, Sho Suda, Vlad Zaitsev,
   "On a class of optimal constant weight ternary codes", arXiv:2109.14995,
   https://arxiv.org/abs/2109.14995. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14995.Defs

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Projective Orthogonal Arrays over Finite Fields

This module formalizes the projective construction of strength-2 orthogonal arrays over a finite
field `F` of cardinality `p` and dimension parameter `m`: a
`p ^ (m + 1) × ((p ^ (m + 1) - 1) / (p - 1))` array over `F` which is
`OA_{p ^ (m - 1)}(p ^ (m + 1), (p ^ (m + 1) - 1) / (p - 1), p, 2)` for `1 ≤ m` and in which any two
distinct rows agree in `(p ^ m - 1) / (p - 1)` columns.

## Main declarations

* `ProjectiveCol`: normalized nonzero vectors in `Fin (m + 1) → F` whose first nonzero coordinate
  is `1`.
* `projectiveOA`, `projectiveOA_apply`, `card_projectiveCol`, `projectiveOA_row_agree_card`,
  `projectiveOA_isOrthogonalArray`, `exists_projective_orthogonal_array`.

## Source correspondence

* `main.tex` (`arXiv:2109.14995`):
  * Section 2, Theorem `\ref{oa}` (`main.tex:195-200`): projective array $\mathbf{O}$ of size
    $p^{m+1} \times \frac{p^{m+1}-1}{p-1}$ over $p$ symbols with pairwise row agreement
    $\frac{p^m-1}{p-1}$ and orthogonal array property `OA_{p^{m-1}}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_14995

open Finset Function Matrix

section ProjectiveOA

/-- A normalized nonzero vector in `Fin (m + 1) → F` whose leading (first nonzero) coordinate
equals `1`. -/
structure ProjectiveCol (F : Type*) [Zero F] [One F] (m : ℕ) where
  /-- Underlying coordinate vector. -/
  vec : Fin (m + 1) → F
  /-- Index of the leading `1`. -/
  lead : Fin (m + 1)
  /-- The leading coordinate equals `1`. -/
  lead_eq_one : vec lead = 1
  /-- All strictly earlier coordinates vanish. -/
  lt_lead_eq_zero : ∀ j : Fin (m + 1), j < lead → vec j = 0

/-- Two normalized projective column representatives over a nontrivial ring (`1 ≠ 0`) are equal
iff their underlying vectors are equal. -/
@[ext]
theorem ProjectiveCol.ext {F : Type*} [Zero F] [One F] [NeZero (1 : F)] {m : ℕ}
    {p₁ p₂ : ProjectiveCol F m} (h : p₁.vec = p₂.vec) : p₁ = p₂ := by
  have hlead : p₁.lead = p₂.lead := by
    rcases lt_trichotomy p₁.lead p₂.lead with hlt | heq | hgt
    · have h0 : p₂.vec p₁.lead = 0 := p₂.lt_lead_eq_zero p₁.lead hlt
      have h1 : p₁.vec p₁.lead = 1 := p₁.lead_eq_one
      rw [h] at h1
      exact absurd (h1.symm.trans h0) one_ne_zero
    · exact heq
    · have h0 : p₁.vec p₂.lead = 0 := p₁.lt_lead_eq_zero p₂.lead hgt
      have h1 : p₂.vec p₂.lead = 1 := p₂.lead_eq_one
      rw [← h] at h1
      exact absurd (h1.symm.trans h0) one_ne_zero
  cases p₁; cases p₂
  simp only [mk.injEq]
  exact ⟨h, hlead⟩

/-- Equivalence decomposing `ProjectiveCol F m` by the index `i` of its leading `1` and the
`m - i` trailing coordinates. -/
def projectiveColEquivSigma (F : Type*) [Zero F] [One F] [NeZero (1 : F)] (m : ℕ) :
    ProjectiveCol F m ≃ Σ i : Fin (m + 1), (Fin (m - i.val) → F) where
  toFun p := ⟨p.lead, fun k ↦ p.vec ⟨p.lead.val + 1 + k.val, by omega⟩⟩
  invFun s :=
    { vec := fun j ↦
        if hlt : j < s.1 then 0
        else if heq : j = s.1 then 1
        else s.2 ⟨j.val - (s.1.val + 1), by omega⟩
      lead := s.1
      lead_eq_one := by simp
      lt_lead_eq_zero := fun j hj ↦ by simp [hj] }
  left_inv p := by
    ext1
    funext j
    dsimp
    rcases lt_trichotomy j p.lead with hlt | rfl | hgt
    · simp [hlt, p.lt_lead_eq_zero j hlt]
    · simp [p.lead_eq_one]
    · have hnotlt : ¬ j < p.lead := not_lt.mpr hgt.le
      have hne : j ≠ p.lead := hgt.ne'
      simp only [hnotlt, ↓reduceDIte, hne]
      congr 1; ext; dsimp; omega
  right_inv s := by
    rcases s with ⟨i, tail⟩
    ext1
    · rfl
    · refine heq_of_eq (funext fun k ↦ ?_)
      have hk : k.val < m - i.val := by convert k.isLt
      have hnotlt : ¬ (⟨i.val + 1 + k.val, by omega⟩ : Fin (m + 1)) < i := by
        rw [Fin.lt_def]; dsimp; omega
      have hne : (⟨i.val + 1 + k.val, by omega⟩ : Fin (m + 1)) ≠ i := by
        intro h
        have hv : i.val + 1 + k.val = i.val := congrArg Fin.val h
        omega
      simp only [hnotlt, ↓reduceDIte, hne]
      congr 1; ext; dsimp; omega

instance instFintypeProjectiveCol (F : Type*) [Zero F] [One F] [NeZero (1 : F)] [Fintype F]
    (m : ℕ) : Fintype (ProjectiveCol F m) :=
  Fintype.ofEquiv _ (projectiveColEquivSigma F m).symm

instance instDecidableEqProjectiveCol (F : Type*) [Zero F] [One F] [NeZero (1 : F)]
    [DecidableEq F] (m : ℕ) : DecidableEq (ProjectiveCol F m) :=
  fun p₁ p₂ ↦ decidable_of_iff (p₁.vec = p₂.vec) ProjectiveCol.ext_iff.symm

private lemma geom_sum_mul_pred (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * ∑ k ∈ Finset.range n, p ^ k = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_sub_right_distrib, one_mul, pow_succ]
    have hk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have hle : p ^ k ≤ p * p ^ k := Nat.le_mul_of_pos_left _ hp
    rw [mul_comm (p ^ k) p]
    omega

/-- The number of projective columns in dimension `m + 1` over a finite field `F` of size `p`
satisfies `(p - 1) * |ProjectiveCol F m| = p ^ (m + 1) - 1`. -/
theorem mul_card_projectiveCol (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (Fintype.card F - 1) * Fintype.card (ProjectiveCol F m) =
      Fintype.card F ^ (m + 1) - 1 := by
  rw [Fintype.card_congr (projectiveColEquivSigma F m), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hsum : (∑ i : Fin (m + 1), Fintype.card F ^ (m - i.val)) =
      ∑ k ∈ Finset.range (m + 1), Fintype.card F ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card F ^ (m - i))]
    refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_range] at hi₁ hi₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hsum]
  exact geom_sum_mul_pred (Fintype.card F) Fintype.card_pos (m + 1)

/-- Explicit formula `|ProjectiveCol F m| = (p ^ (m + 1) - 1) / (p - 1)` for a finite field
`F` (`2 ≤ |F|`). -/
theorem card_projectiveCol (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype.card (ProjectiveCol F m) =
      (Fintype.card F ^ (m + 1) - 1) / (Fintype.card F - 1) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  rw [← mul_card_projectiveCol F m, Nat.mul_div_cancel_left _ (by omega)]

/-- Projective array `O` over a field `F`: row `x : Fin (m + 1) → F` and column
`v : ProjectiveCol F m` has entry `x ⬝ᵥ v.vec`. -/
def projectiveOA (F : Type*) [Field F] (m : ℕ) :
    Matrix (Fin (m + 1) → F) (ProjectiveCol F m) F :=
  Matrix.of fun x v ↦ x ⬝ᵥ v.vec

/-- Definitional unfolding of `projectiveOA`. -/
theorem projectiveOA_def (F : Type*) [Field F] (m : ℕ) :
    projectiveOA F m = Matrix.of fun x v ↦ x ⬝ᵥ v.vec := by
  rw [projectiveOA.eq_1]

@[simp]
theorem projectiveOA_apply (F : Type*) [Field F] (m : ℕ) (x : Fin (m + 1) → F)
    (v : ProjectiveCol F m) : projectiveOA F m x v = x ⬝ᵥ v.vec := by
  rw [projectiveOA_def]; rfl

/-- Any two distinct rows of `projectiveOA F m` agree in `(p ^ m - 1) / (p - 1)` columns. -/
theorem projectiveOA_row_agree_card (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {x y : Fin (m + 1) → F} (hxy : x ≠ y) :
    (Finset.univ.filter fun v : ProjectiveCol F m ↦
      projectiveOA F m x v = projectiveOA F m y v).card =
      (Fintype.card F ^ m - 1) / (Fintype.card F - 1) := by
  classical
  let d : Fin (m + 1) → F := x - y
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hxy
  have hi0_ex : ∃ i : Fin (m + 1), d i ≠ 0 := by
    by_contra h0; push Not at h0; exact hd_ne (funext h0)
  obtain ⟨i₀, hi₀⟩ := hi0_ex
  let K : Finset (Fin (m + 1) → F) := Finset.univ.filter fun u ↦ d ⬝ᵥ u = 0
  have hK_card : K.card = Fintype.card F ^ m := by
    have hbij : K.card = (Finset.univ : Finset (Fin m → F)).card := by
      refine Finset.card_bij (fun u _ k ↦ u (i₀.succAbove k)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ heq
        have hdot₁ : d ⬝ᵥ u₁ = 0 := (Finset.mem_filter.mp hu₁).2
        have hdot₂ : d ⬝ᵥ u₂ = 0 := (Finset.mem_filter.mp hu₂).2
        have hrest : ∀ j : Fin (m + 1), j ≠ i₀ → u₁ j = u₂ j := fun j hj ↦ by
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          exact congrFun heq k
        have hsum1 : d ⬝ᵥ u₁ =
            d i₀ * u₁ i₀ + ∑ k : Fin m, d (i₀.succAbove k) * u₁ (i₀.succAbove k) :=
          Fin.sum_univ_succAbove (fun j ↦ d j * u₁ j) i₀
        have hsum2 : d ⬝ᵥ u₂ =
            d i₀ * u₂ i₀ + ∑ k : Fin m, d (i₀.succAbove k) * u₂ (i₀.succAbove k) :=
          Fin.sum_univ_succAbove (fun j ↦ d j * u₂ j) i₀
        have hsum_eq : ∑ k : Fin m, d (i₀.succAbove k) * u₁ (i₀.succAbove k) =
            ∑ k : Fin m, d (i₀.succAbove k) * u₂ (i₀.succAbove k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [congrFun heq k]
        have h1 : d i₀ * u₁ i₀ + ∑ k : Fin m, d (i₀.succAbove k) * u₁ (i₀.succAbove k) = 0 :=
          hsum1.symm.trans hdot₁
        have h2 : d i₀ * u₂ i₀ + ∑ k : Fin m, d (i₀.succAbove k) * u₂ (i₀.succAbove k) = 0 :=
          hsum2.symm.trans hdot₂
        have hi0_eq : u₁ i₀ = u₂ i₀ := by
          apply mul_left_cancel₀ hi₀
          linear_combination h1 - h2 - hsum_eq
        funext j
        rcases eq_or_ne j i₀ with rfl | hj
        · exact hi0_eq
        · exact hrest j hj
      · intro w _
        let u' : Fin (m + 1) → F :=
          i₀.insertNth (-(d i₀)⁻¹ * ∑ k : Fin m, d (i₀.succAbove k) * w k) w
        refine ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [dotProduct, Fin.sum_univ_succAbove _ i₀]
          simp only [u', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          field_simp [hi₀]
          ring
        · funext k; simp [u']
    simpa [Fintype.card_fun, Fintype.card_fin] using hbij
  let V : Finset (ProjectiveCol F m) :=
    Finset.univ.filter fun v ↦ projectiveOA F m x v = projectiveOA F m y v
  have hV_mem (v : ProjectiveCol F m) : v ∈ V ↔ d ⬝ᵥ v.vec = 0 := by
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, projectiveOA_apply]
    have hsub : d ⬝ᵥ v.vec = x ⬝ᵥ v.vec - y ⬝ᵥ v.vec := by
      simp [d, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, sub_eq_zero]
  have h0_mem : (0 : Fin (m + 1) → F) ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hK_erase : (K.erase 0).card + 1 = Fintype.card F ^ m := by
    rw [Finset.card_erase_of_mem h0_mem, hK_card]
    have hpos : 0 < Fintype.card F ^ m := pow_pos Fintype.card_pos m
    omega
  have hK_erase_eq : (K.erase 0).card = (Fintype.card F - 1) * V.card := by
    rw [← Fintype.card_units (α := F), ← Finset.card_univ (α := Fˣ), ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ ↦ p.1.1 • p.2.vec) ?_ ?_ ?_
    · rintro ⟨c, v⟩ hcv
      have hv : v ∈ V := (Finset.mem_product.mp hcv).2
      have hdv : d ⬝ᵥ v.vec = 0 := (hV_mem v).mp hv
      have hne0 : c.1 • v.vec ≠ 0 := by
        intro h0
        have h1 : (c.1 • v.vec) v.lead = 0 := congrFun h0 v.lead
        simp only [Pi.smul_apply, smul_eq_mul, v.lead_eq_one, mul_one] at h1
        exact c.ne_zero h1
      refine Finset.mem_erase.mpr ⟨hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin (m + 1), d i * (c.1 * v.vec i)
          = c.1 * ∑ i : Fin (m + 1), d i * v.vec i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = c.1 * 0 := by rw [← dotProduct, hdv]
        _ = 0 := mul_zero c.1
    · rintro ⟨c₁, v₁⟩ _ ⟨c₂, v₂⟩ _ heq
      have hlead : v₁.lead = v₂.lead := by
        rcases lt_trichotomy v₁.lead v₂.lead with hlt | heqL | hgt
        · have h1 := congrFun heq v₁.lead
          simp only [Pi.smul_apply, smul_eq_mul, v₁.lead_eq_one, mul_one,
            v₂.lt_lead_eq_zero v₁.lead hlt, mul_zero] at h1
          exact absurd h1 c₁.ne_zero
        · exact heqL
        · have h1 := congrFun heq v₂.lead
          simp only [Pi.smul_apply, smul_eq_mul, v₂.lead_eq_one, mul_one,
            v₁.lt_lead_eq_zero v₂.lead hgt, mul_zero] at h1
          exact absurd h1.symm c₂.ne_zero
      have hc : c₁ = c₂ := by
        apply Units.ext
        have h1 := congrFun heq v₁.lead
        simp only [Pi.smul_apply, smul_eq_mul, v₁.lead_eq_one, mul_one,
          hlead ▸ v₂.lead_eq_one] at h1
        exact h1
      subst hc
      have hv : v₁ = v₂ := ProjectiveCol.ext (smul_right_injective _ c₁.ne_zero heq)
      simp [hv]
    · intro u hu
      obtain ⟨hu0, hdu⟩ := Finset.mem_erase.mp hu
      have hdu0 : d ⬝ᵥ u = 0 := (Finset.mem_filter.mp hdu).2
      let supp : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ u j ≠ 0
      have hsupp : supp.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hu0; funext j; by_contra hj
        have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        rw [hempty] at this; exact Finset.notMem_empty j this
      let i := supp.min' hsupp
      have hi_mem : i ∈ supp := Finset.min'_mem supp hsupp
      have hui : u i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
      let c : Fˣ := Units.mk0 (u i) hui
      let v : ProjectiveCol F m :=
        { vec := c⁻¹.1 • u
          lead := i
          lead_eq_one := by simp [c, hui]
          lt_lead_eq_zero := fun j hj ↦ by
            have hj_not : j ∉ supp := fun hmem ↦ not_lt_of_ge (Finset.min'_le supp j hmem) hj
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj_not
            simp [hj_not] }
      refine ⟨(c, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, (hV_mem v).mpr ?_⟩, ?_⟩
      · simp only [dotProduct, v, Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin (m + 1), d j * (c⁻¹.1 * u j)
            = c⁻¹.1 * ∑ j : Fin (m + 1), d j * u j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = c⁻¹.1 * (d ⬝ᵥ u) := rfl
          _ = 0 := by rw [hdu0, mul_zero]
      · ext j; simp [v, c, hui]
  have hcard1 : 1 < Fintype.card F := Fintype.one_lt_card
  rw [hK_erase_eq] at hK_erase
  have hmul : (Fintype.card F - 1) * V.card = Fintype.card F ^ m - 1 := by omega
  rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]

/-- For `1 ≤ m`, `projectiveOA F m` is an orthogonal array of strength `2` and index
`|F| ^ (m - 1)`. -/
theorem projectiveOA_isOrthogonalArray (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) :
    IsOrthogonalArray (Fintype.card F ^ (m - 1)) 2 (projectiveOA F m) := by
  rw [isOrthogonalArray_iff]
  intro f a
  let v₁ := (f 0).vec
  let v₂ := (f 1).vec
  have hne : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have hv_li : ∀ c₁ c₂ : F, c₁ • v₁ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hsum
    have hlt_zero : ∀ j : Fin (m + 1), ∀ (p : ProjectiveCol F m), j < p.lead → p.vec j = 0 :=
      fun j p hj ↦ p.lt_lead_eq_zero j hj
    have hc12 : c₁ = 0 := by
      rcases lt_trichotomy (f 0).lead (f 1).lead with hlt | heq | hgt
      · have h0 := congrFun hsum (f 0).lead
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂,
          (f 0).lead_eq_one, mul_one, hlt_zero (f 0).lead (f 1) hlt, mul_zero, add_zero] at h0
        exact h0
      · by_contra hc₁
        have hc₂ : c₂ = -c₁ := by
          have h0 := congrFun hsum (f 0).lead
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂,
            (f 0).lead_eq_one, mul_one, heq ▸ (f 1).lead_eq_one] at h0
          exact eq_neg_of_add_eq_zero_right h0
        have hvec : v₁ = v₂ := by
          funext j
          have h0 := congrFun hsum j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc₂] at h0
          apply mul_left_cancel₀ hc₁
          linear_combination h0
        exact hne (ProjectiveCol.ext hvec)
      · have h0 := congrFun hsum (f 1).lead
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁, v₂,
          (f 1).lead_eq_one, mul_one, hlt_zero (f 1).lead (f 0) hgt, mul_zero, zero_add] at h0
        have h0' := congrFun hsum (f 0).lead
        simp only [h0, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₁,
          (f 0).lead_eq_one, mul_one] at h0'
        exact h0'
    have hc2 : c₂ = 0 := by
      have h0 := congrFun hsum (f 1).lead
      simp only [hc12, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v₂,
        (f 1).lead_eq_one, mul_one] at h0
      exact h0
    exact ⟨hc12, hc2⟩
  let T : (Fin (m + 1) → F) →+ (Fin 2 → F) :=
    { toFun := fun x i ↦ x ⬝ᵥ (f i).vec
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by
        ext i; simp only [Pi.add_apply, dotProduct, add_mul, Finset.sum_add_distrib] }
  have hdot_smul : ∀ (α : F) (u v : Fin (m + 1) → F), (α • u) ⬝ᵥ v = α * (u ⬝ᵥ v) := by
    intro α u v
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdot_sub : ∀ u₁ u₂ v : Fin (m + 1) → F, (u₁ - u₂) ⬝ᵥ v = u₁ ⬝ᵥ v - u₂ ⬝ᵥ v := by
    intro u₁ u₂ v
    simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hT_surj : Function.Surjective T := by
    have hx0_ex : ∃ x : Fin (m + 1) → F, x ⬝ᵥ v₁ ≠ 0 := by
      by_contra h0; push Not at h0
      have hv1 : v₁ = 0 := funext fun j ↦ by
        have h0j := h0 (Pi.single j 1)
        simpa [dotProduct, Pi.single_apply] using h0j
      have h1 : v₁ (f 0).lead = 1 := (f 0).lead_eq_one
      rw [hv1] at h1; exact one_ne_zero h1.symm
    obtain ⟨x₀', hx₀'⟩ := hx0_ex
    let x₀ : Fin (m + 1) → F := (x₀' ⬝ᵥ v₁)⁻¹ • x₀'
    have hx₀_v1 : x₀ ⬝ᵥ v₁ = 1 := by
      rw [hdot_smul, inv_mul_cancel₀ hx₀']
    let c := x₀ ⬝ᵥ v₂
    have hy_ex : ∃ y : Fin (m + 1) → F, y ⬝ᵥ v₂ - c * (y ⬝ᵥ v₁) ≠ 0 := by
      by_contra h0; push Not at h0
      have hlin : (-c) • v₁ + (1 : F) • v₂ = 0 := funext fun j ↦ by
        have h := h0 (Pi.single j 1)
        simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, one_mul]
        linear_combination h
      have hzero := (hv_li (-c) 1 hlin).2
      exact one_ne_zero hzero
    obtain ⟨y', hy'⟩ := hy_ex
    let y₀ : Fin (m + 1) → F := y' - (y' ⬝ᵥ v₁) • x₀
    have hy₀_v1 : y₀ ⬝ᵥ v₁ = 0 := by
      rw [hdot_sub, hdot_smul, hx₀_v1, mul_one, sub_self]
    have hy₀_v2 : y₀ ⬝ᵥ v₂ ≠ 0 := by
      rw [hdot_sub, hdot_smul, mul_comm]; exact hy'
    let y : Fin (m + 1) → F := (y₀ ⬝ᵥ v₂)⁻¹ • y₀
    have hy_v1 : y ⬝ᵥ v₁ = 0 := by
      rw [hdot_smul, hy₀_v1, mul_zero]
    have hy_v2 : y ⬝ᵥ v₂ = 1 := by
      rw [hdot_smul, inv_mul_cancel₀ hy₀_v2]
    intro b
    refine ⟨b 0 • x₀ + (b 1 - b 0 * c) • y, ?_⟩
    ext i
    have hdot_lin : ∀ α β : F, ∀ u₁ u₂ v : Fin (m + 1) → F,
        (α • u₁ + β • u₂) ⬝ᵥ v = α * (u₁ ⬝ᵥ v) + β * (u₂ ⬝ᵥ v) := fun α β u₁ u₂ v ↦ by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    fin_cases i
    · change (b 0 • x₀ + (b 1 - b 0 * c) • y) ⬝ᵥ v₁ = b 0
      rw [hdot_lin, hx₀_v1, hy_v1]; ring
    · change (b 0 • x₀ + (b 1 - b 0 * c) • y) ⬝ᵥ v₂ = b 1
      rw [hdot_lin, show x₀ ⬝ᵥ v₂ = c from rfl, hy_v2]; ring
  have hfiber : ∀ b : Fin 2 → F,
      (Finset.univ.filter fun x ↦ T x = b).card =
        (Finset.univ.filter fun x ↦ T x = 0).card := by
    intro b
    obtain ⟨xb, hxb⟩ := hT_surj b
    refine Finset.card_bij (fun x _ ↦ x - xb) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, hxb, sub_self]
    · intro x₁ _ x₂ _ heq; exact sub_left_injective heq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨k + xb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right k xb⟩
      rw [map_add, hk, hxb, zero_add]
  have hpart : (∑ b : Fin 2 → F, (Finset.univ.filter fun x ↦ T x = b).card) =
      Fintype.card (Fin (m + 1) → F) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro b₁ _ b₂ _ hb
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact hb (hx₁.2.symm.trans hx₂.2)
  rw [Finset.sum_congr rfl fun b _ ↦ hfiber b, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hpart
  simp only [Fintype.card_fun, Fintype.card_fin] at hpart
  have hmul_ker : Fintype.card F ^ 2 * (Finset.univ.filter fun x ↦ T x = 0).card =
      Fintype.card F ^ (m + 1) := hpart
  have heq_pow : Fintype.card F ^ (m + 1) = Fintype.card F ^ 2 * Fintype.card F ^ (m - 1) := by
    rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
  rw [heq_pow] at hmul_ker
  have hker : (Finset.univ.filter fun x ↦ T x = 0).card = Fintype.card F ^ (m - 1) :=
    Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos 2) hmul_ker
  have hgoal : (Finset.univ.filter fun x ↦ (fun i ↦ projectiveOA F m x (f i)) = a).card =
      (Finset.univ.filter fun x ↦ T x = a).card := by
    simp [T, projectiveOA_apply]
  rw [hgoal, hfiber a, hker]

/-- For every prime power `p` and `m ≥ 1`, there exists a
`p ^ (m + 1) × ((p ^ (m + 1) - 1) / (p - 1))` orthogonal array `O` over `Fin p` of strength `2`
and index `p ^ (m - 1)` such that any two distinct rows agree in `(p ^ m - 1) / (p - 1)` columns. -/
theorem exists_projective_orthogonal_array {p m : ℕ} (hp : IsPrimePow p) (hm : 1 ≤ m) :
    ∃ O : Matrix (Fin (p ^ (m + 1))) (Fin ((p ^ (m + 1) - 1) / (p - 1))) (Fin p),
      IsOrthogonalArray (p ^ (m - 1)) 2 O ∧
      ∀ r₁ r₂ : Fin (p ^ (m + 1)), r₁ ≠ r₂ →
        (Finset.univ.filter fun c ↦ O r₁ c = O r₂ c).card = (p ^ m - 1) / (p - 1) := by
  classical
  rw [isPrimePow_def] at hp
  rcases hp with ⟨q, k, hq, hk, hqk⟩
  have : Fact (Nat.Prime q) := ⟨Nat.prime_iff.mpr hq⟩
  let F := GaloisField q k
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q k (by omega), hqk]
  let eR : Fin (p ^ (m + 1)) ≃ (Fin (m + 1) → F) :=
    (Fintype.equivFinOfCardEq (by simp [hcardF])).symm
  let eC : Fin ((p ^ (m + 1) - 1) / (p - 1)) ≃ ProjectiveCol F m :=
    (Fintype.equivFinOfCardEq (by rw [card_projectiveCol, hcardF])).symm
  let eS : F ≃ Fin p := Fintype.equivFinOfCardEq hcardF
  let O : Matrix (Fin (p ^ (m + 1))) (Fin ((p ^ (m + 1) - 1) / (p - 1))) (Fin p) :=
    Matrix.of fun r c ↦ eS (projectiveOA F m (eR r) (eC c))
  refine ⟨O, ?_, ?_⟩
  · rw [isOrthogonalArray_iff]
    intro f x
    have hoa := (isOrthogonalArray_iff.mp (projectiveOA_isOrthogonalArray F hm))
      (f.trans eC.toEmbedding) (eS.symm ∘ x)
    rw [hcardF] at hoa
    rw [← hoa]
    refine Finset.card_bij (fun r _ ↦ eR r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      funext i
      have hi := congrFun hr i
      simpa [O] using congrArg eS.symm hi
    · intro r₁ _ r₂ _ heq; exact eR.injective heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨eR.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eR.apply_symm_apply y⟩
      funext i
      have hi := congrFun hy i
      simpa [O] using congrArg eS hi
  · intro r₁ r₂ hr
    have hagree := projectiveOA_row_agree_card F m (x := eR r₁) (y := eR r₂) (eR.injective.ne hr)
    rw [hcardF] at hagree
    rw [← hagree]
    refine Finset.card_bij (fun c _ ↦ eC c) ?_ ?_ ?_
    · intro c hc
      have hce : O r₁ c = O r₂ c := (Finset.mem_filter.mp hc).2
      simp only [O, Matrix.of_apply] at hce
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eS.injective hce⟩
    · intro c₁ _ c₂ _ heq; exact eC.injective heq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨eC.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eC.apply_symm_apply v⟩
      simp only [O, Matrix.of_apply, eC.apply_symm_apply]
      exact congrArg eS hv

end ProjectiveOA

end Papers.arxiv_2109_14995
