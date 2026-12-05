module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2112_15063.BirkhoffNormalForm

/-!
# Formal Laurent Residue Invariance under Birkhoff Conjugation

Formal Laurent polynomials `Laurent2 := AddMonoidAlgebra ℂ (ℤ × ℤ)` with bracket
`laurentBracket` whose `(-1, -1)` coefficient vanishes identically, commutation of `toLaurent2`
with `expAdTrunc`, and invariance of `negPowApprox` residues under Birkhoff conjugation
`expLaurentTrunc`, proved under standard Lean axioms for §2.6 of D. Treschev,
*Isochronicity in 1 DOF* (`arXiv:2112.15063v1`).

## Main declarations

- `Papers.arxiv_2112_15063.Laurent2`, `Papers.arxiv_2112_15063.toLaurent2`,
  `Papers.arxiv_2112_15063.HasLaurentWeight`
- `Papers.arxiv_2112_15063.expLaurentTrunc`,
  `Papers.arxiv_2112_15063.toLaurent2_expAdTrunc_eq`,
  `Papers.arxiv_2112_15063.negPowApprox`,
  `Papers.arxiv_2112_15063.coeff_neg_one_neg_one_expLaurentTrunc_negPowApprox`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §2.6 (lines 576–645): formal Laurent residue invariance under Birkhoff normal-form conjugation.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_15063

open Finset

/-! ### 1. Formal Laurent Polynomials `ℂ[ℤ × ℤ]` and Bracket Residue Vanishing -/

/-- Formal Laurent polynomials `∑ c_α z^{α_1} z̄^{α_2}` on `ℤ × ℤ`. -/
abbrev Laurent2 : Type := AddMonoidAlgebra ℂ (ℤ × ℤ)

private noncomputable def laurentBracket (f g : Laurent2) : Laurent2 :=
  f.coeff.sum fun α c ↦ g.coeff.sum fun β d ↦
    AddMonoidAlgebra.single (α.1 + β.1 - 1, α.2 + β.2 - 1)
      (Complex.I * (c * d * (((α.2 : ℂ) * (β.1 : ℂ) - (α.1 : ℂ) * (β.2 : ℂ)))))

private lemma laurentBracket_single_single (α β : ℤ × ℤ) (c d : ℂ) :
    laurentBracket (AddMonoidAlgebra.single α c) (AddMonoidAlgebra.single β d) =
      AddMonoidAlgebra.single (α.1 + β.1 - 1, α.2 + β.2 - 1)
        (Complex.I * (c * d * (((α.2 : ℂ) * (β.1 : ℂ) - (α.1 : ℂ) * (β.2 : ℂ))))) := by
  by_cases hc : c = 0
  · subst hc; simp [laurentBracket]
  by_cases hd : d = 0
  · subst hd; simp [laurentBracket]
  simp only [laurentBracket]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
    simp
  · simp

private lemma laurentBracket_add_left (f₁ f₂ g : Laurent2) :
    laurentBracket (f₁ + f₂) g = laurentBracket f₁ g + laurentBracket f₂ g := by
  classical
  simp only [laurentBracket, AddMonoidAlgebra.coeff_add]
  rw [Finsupp.sum_add_index]
  · intro _; simp
  · intro _ _ _; simp [add_mul, mul_add, Finsupp.sum_add]

private lemma laurentBracket_add_right (f g₁ g₂ : Laurent2) :
    laurentBracket f (g₁ + g₂) = laurentBracket f g₁ + laurentBracket f g₂ := by
  classical
  simp only [laurentBracket, AddMonoidAlgebra.coeff_add]
  have hinner : ∀ (α : ℤ × ℤ) (c : ℂ), (g₁.coeff + g₂.coeff).sum (fun β d ↦
      AddMonoidAlgebra.single (α.1 + β.1 - 1, α.2 + β.2 - 1)
        (Complex.I * (c * d * (((α.2 : ℂ) * (β.1 : ℂ) - (α.1 : ℂ) * (β.2 : ℂ)))))) =
      (g₁.coeff.sum fun β d ↦ AddMonoidAlgebra.single (α.1 + β.1 - 1, α.2 + β.2 - 1)
        (Complex.I * (c * d * (((α.2 : ℂ) * (β.1 : ℂ) - (α.1 : ℂ) * (β.2 : ℂ)))))) +
      (g₂.coeff.sum fun β d ↦ AddMonoidAlgebra.single (α.1 + β.1 - 1, α.2 + β.2 - 1)
        (Complex.I * (c * d * (((α.2 : ℂ) * (β.1 : ℂ) - (α.1 : ℂ) * (β.2 : ℂ)))))) := by
    intro α c
    rw [Finsupp.sum_add_index] <;> simp [mul_add, add_mul]
  simp_rw [hinner]
  rw [Finsupp.sum_add]

private lemma laurentBracket_smul_left (c : ℂ) (f g : Laurent2) :
    laurentBracket (c • f) g = c • laurentBracket f g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [laurentBracket]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [smul_add, laurentBracket_add_left, laurentBracket_add_left, smul_add, ih₁, ih₂]
  | single α a =>
    rw [AddMonoidAlgebra.smul_single]
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [laurentBracket]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [laurentBracket_add_right, laurentBracket_add_right, smul_add, ih₁, ih₂]
    | single β b =>
      simp only [laurentBracket_single_single, AddMonoidAlgebra.smul_single, smul_eq_mul]
      congr 1; ring

private lemma laurentBracket_smul_right (c : ℂ) (f g : Laurent2) :
    laurentBracket f (c • g) = c • laurentBracket f g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [laurentBracket]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [laurentBracket_add_left, laurentBracket_add_left, smul_add, ih₁, ih₂]
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [laurentBracket]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [smul_add, laurentBracket_add_right, laurentBracket_add_right, smul_add, ih₁, ih₂]
    | single β b =>
      simp only [laurentBracket_single_single, AddMonoidAlgebra.smul_single, smul_eq_mul]
      congr 1; ring

private lemma laurentBracket_neg_one_neg_one (f g : Laurent2) :
    (laurentBracket f g).coeff (-1, -1) = 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [laurentBracket]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [laurentBracket_add_left, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂,
      add_zero]
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [laurentBracket]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [laurentBracket_add_right, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂,
        add_zero]
    | single β b =>
      rw [laurentBracket_single_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · have h1 : α.1 + β.1 - 1 = -1 := congrArg Prod.fst h
        have h2 : α.2 + β.2 - 1 = -1 := congrArg Prod.snd h
        have ha1 : (α.1 : ℂ) = -(β.1 : ℂ) := by exact_mod_cast (show α.1 = -β.1 by lia)
        have ha2 : (α.2 : ℂ) = -(β.2 : ℂ) := by exact_mod_cast (show α.2 = -β.2 by lia)
        rw [ha1, ha2]
        ring
      · rfl

private lemma laurentBracket_leibniz (f g₁ g₂ : Laurent2) :
    laurentBracket f (g₁ * g₂) = g₁ * laurentBracket f g₂ + g₂ * laurentBracket f g₁ := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [laurentBracket]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [laurentBracket_add_left, laurentBracket_add_left, laurentBracket_add_left, ih₁, ih₂]
    ring
  | single α a =>
    induction g₁ using AddMonoidAlgebra.induction_linear with
    | zero => simp [laurentBracket]
    | add u v ihu ihv =>
      rw [add_mul, laurentBracket_add_right, laurentBracket_add_right, add_mul, ihu, ihv]
      ring
    | single β b =>
      induction g₂ using AddMonoidAlgebra.induction_linear with
      | zero => simp [laurentBracket]
      | add u v ihu ihv =>
        rw [mul_add, laurentBracket_add_right, laurentBracket_add_right, mul_add, ihu, ihv]
        ring
      | single γ c =>
        rw [AddMonoidAlgebra.single_mul_single, laurentBracket_single_single,
          laurentBracket_single_single, laurentBracket_single_single,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
        have hexp1 : β + (α.1 + γ.1 - 1, α.2 + γ.2 - 1) =
            (α.1 + (β + γ).1 - 1, α.2 + (β + γ).2 - 1) := by
          ext <;> dsimp <;> lia
        have hexp2 : γ + (α.1 + β.1 - 1, α.2 + β.2 - 1) =
            (α.1 + (β + γ).1 - 1, α.2 + (β + γ).2 - 1) := by
          ext <;> dsimp <;> lia
        rw [hexp1, hexp2, ← AddMonoidAlgebra.single_add]
        congr 1
        simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
        ring

private noncomputable def adLaurent (f : Laurent2) : Laurent2 →ₗ[ℂ] Laurent2 where
  toFun := laurentBracket f
  map_add' := laurentBracket_add_right f
  map_smul' c g := laurentBracket_smul_right c f g

/-- Embedded polynomial truncation `toLaurent2 K F` keeping total degree `≤ K`. -/
noncomputable def toLaurent2 (K : ℕ) (F : MvPowerSeries (Fin 2) ℂ) : Laurent2 :=
  ∑ α ∈ jetFinset K, AddMonoidAlgebra.single ((α.1 : ℤ), (α.2 : ℤ))
    (MvPowerSeries.coeff (toFinsupp α) F)

/-- Definitional equation for `toLaurent2`. -/
theorem toLaurent2_def (K : ℕ) (F : MvPowerSeries (Fin 2) ℂ) :
    toLaurent2 K F =
      ∑ α ∈ jetFinset K, AddMonoidAlgebra.single ((α.1 : ℤ), (α.2 : ℤ))
        (MvPowerSeries.coeff (toFinsupp α) F) := by
  unfold toLaurent2
  rfl

private lemma coeff_toLaurent2 (K : ℕ) (F : MvPowerSeries (Fin 2) ℂ) (u : ℤ × ℤ) :
    (toLaurent2 K F).coeff u =
      if 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1.toNat + u.2.toNat ≤ K then
        MvPowerSeries.coeff (toFinsupp (u.1.toNat, u.2.toNat)) F
      else 0 := by
  rw [toLaurent2, AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single, Finset.sum_apply']
  split_ifs with h
  · have hmem : (u.1.toNat, u.2.toNat) ∈ jetFinset K := mem_jetFinset_iff.mpr h.2.2
    rw [Finset.sum_eq_single (u.1.toNat, u.2.toNat)]
    · rw [Finsupp.single_apply, ite_eq_left_iff.mpr fun hne ↦ by
        exfalso; apply hne; exact Prod.ext (Int.toNat_of_nonneg h.1) (Int.toNat_of_nonneg h.2.1)]
    · intro α _ hne
      rw [Finsupp.single_apply, ite_eq_right_iff]
      intro heq
      exfalso
      apply hne
      have h1 : (α.1 : ℤ) = u.1 := congrArg Prod.fst heq
      have h2 : (α.2 : ℤ) = u.2 := congrArg Prod.snd heq
      exact Prod.ext (by lia) (by lia)
    · intro hm; exact absurd hmem hm
  · refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right_iff]
    intro heq
    have h1 : (α.1 : ℤ) = u.1 := congrArg Prod.fst heq
    have h2 : (α.2 : ℤ) = u.2 := congrArg Prod.snd heq
    have hαK := mem_jetFinset_iff.mp hα
    exact absurd ⟨by lia, by lia, by lia⟩ h

private lemma laurent2_order_bound (K : ℕ) (F : MvPowerSeries (Fin 2) ℂ)
    {p : ℕ} (hp : HasOrder p F) (u : ℤ × ℤ) (hu : (toLaurent2 K F).coeff u ≠ 0) :
    (p : ℤ) ≤ u.1 + u.2 ∧ u.1 + u.2 ≤ (K : ℤ) ∧ 0 ≤ u.1 ∧ 0 ≤ u.2 := by
  rw [coeff_toLaurent2] at hu
  split_ifs at hu with h
  · have hge : p ≤ u.1.toNat + u.2.toNat := by
      by_contra hlt
      exact hu (hasOrder_iff.mp hp _ (by lia))
    lia
  · exact absurd rfl hu

/-- Integer total weight `u.1 + u.2` lower bound for `Laurent2`. -/
def HasLaurentWeight (w : ℤ) (f : Laurent2) : Prop :=
  ∀ u : ℤ × ℤ, u.1 + u.2 < w → f.coeff u = 0

/-- Characterization of `HasLaurentWeight`. -/
theorem hasLaurentWeight_iff {w : ℤ} {f : Laurent2} :
    HasLaurentWeight w f ↔ ∀ u : ℤ × ℤ, u.1 + u.2 < w → f.coeff u = 0 := by
  unfold HasLaurentWeight
  rfl

/-- Monotonicity of `HasLaurentWeight`. -/
theorem hasLaurentWeight_mono {w₁ w₂ : ℤ} (h : w₁ ≤ w₂) {f : Laurent2}
    (hf : HasLaurentWeight w₂ f) : HasLaurentWeight w₁ f :=
  fun u hu ↦ hf u (lt_of_lt_of_le hu h)

private lemma hasLaurentWeight_one : HasLaurentWeight 0 (1 : Laurent2) := fun u hu ↦ by
  change (AddMonoidAlgebra.single (0, 0) (1 : ℂ)).coeff u = 0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
  intro h; subst h; simp at hu

/-- Weight lower bound on `AddMonoidAlgebra.single`. -/
theorem hasLaurentWeight_single (u₀ : ℤ × ℤ) (c : ℂ) :
    HasLaurentWeight (u₀.1 + u₀.2) (AddMonoidAlgebra.single u₀ c) := fun u hu ↦ by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
  intro h; subst h; lia

/-- `HasLaurentWeight` is closed under addition. -/
theorem hasLaurentWeight_add {w : ℤ} {f g : Laurent2}
    (hf : HasLaurentWeight w f) (hg : HasLaurentWeight w g) : HasLaurentWeight w (f + g) :=
  fun u hu ↦ by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf u hu, hg u hu, add_zero]

/-- `HasLaurentWeight` is closed under subtraction. -/
theorem hasLaurentWeight_sub {w : ℤ} {f g : Laurent2}
    (hf : HasLaurentWeight w f) (hg : HasLaurentWeight w g) : HasLaurentWeight w (f - g) :=
  fun u hu ↦ by rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf u hu, hg u hu, sub_zero]

/-- `HasLaurentWeight` is closed under scalar multiplication. -/
theorem hasLaurentWeight_smul {w : ℤ} (c : ℂ) {f : Laurent2}
    (hf : HasLaurentWeight w f) : HasLaurentWeight w (c • f) :=
  fun u hu ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, hf u hu, smul_zero]

/-- `HasLaurentWeight` is closed under finite sums. -/
theorem hasLaurentWeight_sum {w : ℤ} {ι : Type*} (s : Finset ι) (f : ι → Laurent2)
    (hf : ∀ i ∈ s, HasLaurentWeight w (f i)) : HasLaurentWeight w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fun _ _ ↦ rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hasLaurentWeight_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `HasLaurentWeight` adds under multiplication. -/
theorem hasLaurentWeight_mul {w₁ w₂ : ℤ} {f g : Laurent2}
    (hf : HasLaurentWeight w₁ f) (hg : HasLaurentWeight w₂ g) :
    HasLaurentWeight (w₁ + w₂) (f * g) := by
  intro u hu
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  dsimp only
  split_ifs with heq
  · have hu1 : α.1 + α.2 < w₁ ∨ β.1 + β.2 < w₂ := by
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [Prod.fst_add, Prod.snd_add] at h1 h2
      lia
    rcases hu1 with ha | hb
    · rw [hf α ha, zero_mul]
    · rw [hg β hb, mul_zero]
  · rfl

/-- `HasLaurentWeight` scales under powers. -/
theorem hasLaurentWeight_pow {w : ℤ} {f : Laurent2} (hf : HasLaurentWeight w f) (n : ℕ) :
    HasLaurentWeight ((n : ℤ) * w) (f ^ n) := by
  induction n with
  | zero => simpa using hasLaurentWeight_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact hasLaurentWeight_mul ih hf

private lemma hasLaurentWeight_laurentBracket {w₁ w₂ : ℤ} {f g : Laurent2}
    (hf : HasLaurentWeight w₁ f) (hg : HasLaurentWeight w₂ g) :
    HasLaurentWeight (w₁ + w₂ - 2) (laurentBracket f g) := by
  intro u hu
  rw [laurentBracket]
  simp only [AddMonoidAlgebra.coeff_finsuppSum, AddMonoidAlgebra.coeff_single, Finsupp.sum_apply,
    Finsupp.single_apply]
  refine Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun β hβ ↦ ?_
  dsimp only
  split_ifs with heq
  · have hu1 : α.1 + α.2 < w₁ ∨ β.1 + β.2 < w₂ := by
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      lia
    rcases hu1 with ha | hb
    · rw [Finsupp.mem_support_iff] at hα
      exact absurd (hf α ha) hα
    · rw [Finsupp.mem_support_iff] at hβ
      exact absurd (hg β hb) hβ
  · rfl

/-- `toLaurent2 K F` inherits `HasLaurentWeight p` from `HasOrder p F`. -/
theorem hasLaurentWeight_toLaurent2 (K : ℕ) {p : ℕ} {F : MvPowerSeries (Fin 2) ℂ}
    (hp : HasOrder p F) : HasLaurentWeight (p : ℤ) (toLaurent2 K F) := fun u hu ↦ by
  by_contra hne
  have := laurent2_order_bound K F hp u hne
  lia

private lemma toLaurent2_add (K : ℕ) (F G : MvPowerSeries (Fin 2) ℂ) :
    toLaurent2 K (F + G) = toLaurent2 K F + toLaurent2 K G := by
  simp only [toLaurent2, map_add, AddMonoidAlgebra.single_add, Finset.sum_add_distrib]

private lemma toLaurent2_smul (K : ℕ) (c : ℂ) (F : MvPowerSeries (Fin 2) ℂ) :
    toLaurent2 K (c • F) = c • toLaurent2 K F := by
  simp only [toLaurent2, MvPowerSeries.coeff_smul, smul_eq_mul, Finset.smul_sum,
    AddMonoidAlgebra.smul_single]

private lemma coeff_toLaurent2_mul (K₁ K₂ : ℕ) (F G : MvPowerSeries (Fin 2) ℂ)
    {γ : ℕ × ℕ} (hγ1 : γ.1 + γ.2 ≤ K₁) (hγ2 : γ.1 + γ.2 ≤ K₂) :
    (toLaurent2 K₁ F * toLaurent2 K₂ G).coeff ((γ.1 : ℤ), (γ.2 : ℤ)) =
      MvPowerSeries.coeff (toFinsupp γ) (F * G) := by
  have hmulL : toLaurent2 K₁ F * toLaurent2 K₂ G =
      ∑ α ∈ jetFinset K₁, ∑ β ∈ jetFinset K₂,
        AddMonoidAlgebra.single ((α.1 : ℤ) + (β.1 : ℤ), (α.2 : ℤ) + (β.2 : ℤ))
          (MvPowerSeries.coeff (toFinsupp α) F * MvPowerSeries.coeff (toFinsupp β) G) := by
    simp only [toLaurent2, Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
    rw [Finset.sum_comm]
    rfl
  rw [hmulL, AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finset.sum_apply',
    Finsupp.single_apply]
  rw [← Finset.sum_product']
  let S_L := (jetFinset K₁ ×ˢ jetFinset K₂).filter
    (fun p ↦ ((p.1.1 : ℤ) + (p.2.1 : ℤ), (p.1.2 : ℤ) + (p.2.2 : ℤ)) =
      ((γ.1 : ℤ), (γ.2 : ℤ)))
  have hL : (∑ p ∈ jetFinset K₁ ×ˢ jetFinset K₂,
      if ((p.1.1 : ℤ) + (p.2.1 : ℤ), (p.1.2 : ℤ) + (p.2.2 : ℤ)) = ((γ.1 : ℤ), (γ.2 : ℤ)) then
        MvPowerSeries.coeff (toFinsupp p.1) F * MvPowerSeries.coeff (toFinsupp p.2) G
      else 0) =
      ∑ p ∈ S_L, MvPowerSeries.coeff (toFinsupp p.1) F * MvPowerSeries.coeff (toFinsupp p.2) G :=
    (Finset.sum_filter _ _).symm
  rw [hL, MvPowerSeries.coeff_mul]
  refine Finset.sum_bij (fun p _ ↦ (toFinsupp p.1, toFinsupp p.2)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ ?_) (fun ab hab ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter] at hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← toFinsupp_add]
    congr 1
    have h1 := congrArg Prod.fst hp.2
    have h2 := congrArg Prod.snd hp.2
    exact Prod.ext (by lia) (by lia)
  · exact Prod.ext (toFinsupp_injective (congrArg Prod.fst h))
      (toFinsupp_injective (congrArg Prod.snd h))
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have h0 := DFunLike.congr_fun hab 0
    have h1 := DFunLike.congr_fun hab 1
    simp only [Finsupp.add_apply, toFinsupp_apply_zero, toFinsupp_apply_one] at h0 h1
    refine ⟨((ab.1 0, ab.1 1), (ab.2 0, ab.2 1)), ?_, ?_⟩
    · simp only [S_L, Finset.mem_filter, Finset.mem_product, mem_jetFinset_iff]
      exact ⟨⟨by lia, by lia⟩, Prod.ext (by lia) (by lia)⟩
    · exact Prod.ext (toFinsupp_of_apply ab.1) (toFinsupp_of_apply ab.2)

private noncomputable def pderivL0 (f : Laurent2) : Laurent2 :=
  f.coeff.sum fun u c ↦ AddMonoidAlgebra.single (u.1 - 1, u.2) ((u.1 : ℂ) * c)

private noncomputable def pderivL1 (f : Laurent2) : Laurent2 :=
  f.coeff.sum fun u c ↦ AddMonoidAlgebra.single (u.1, u.2 - 1) ((u.2 : ℂ) * c)

private lemma pderivL0_single (u : ℤ × ℤ) (c : ℂ) :
    pderivL0 (AddMonoidAlgebra.single u c) =
      AddMonoidAlgebra.single (u.1 - 1, u.2) ((u.1 : ℂ) * c) := by
  by_cases hc : c = 0
  · subst hc; simp [pderivL0]
  · simp [pderivL0]

private lemma pderivL1_single (u : ℤ × ℤ) (c : ℂ) :
    pderivL1 (AddMonoidAlgebra.single u c) =
      AddMonoidAlgebra.single (u.1, u.2 - 1) ((u.2 : ℂ) * c) := by
  by_cases hc : c = 0
  · subst hc; simp [pderivL1]
  · simp [pderivL1]

private lemma pderivL0_add (f g : Laurent2) : pderivL0 (f + g) = pderivL0 f + pderivL0 g := by
  classical
  simp only [pderivL0, AddMonoidAlgebra.coeff_add]
  rw [Finsupp.sum_add_index] <;> simp [mul_add]

private lemma pderivL1_add (f g : Laurent2) : pderivL1 (f + g) = pderivL1 f + pderivL1 g := by
  classical
  simp only [pderivL1, AddMonoidAlgebra.coeff_add]
  rw [Finsupp.sum_add_index] <;> simp [mul_add]

private lemma laurentBracket_eq_pderivL (f g : Laurent2) :
    laurentBracket f g = Complex.I • (pderivL1 f * pderivL0 g - pderivL0 f * pderivL1 g) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [laurentBracket, pderivL0, pderivL1]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [laurentBracket_add_left, pderivL0_add, pderivL1_add, add_mul, add_mul, ih₁, ih₂,
      ← smul_add]
    congr 1; abel
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [laurentBracket, pderivL0, pderivL1]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [laurentBracket_add_right, pderivL0_add, pderivL1_add, mul_add, mul_add, ih₁, ih₂,
        ← smul_add]
      congr 1; abel
    | single β b =>
      rw [laurentBracket_single_single, pderivL0_single, pderivL1_single, pderivL0_single,
        pderivL1_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      have h1 : (α.1, α.2 - 1) + (β.1 - 1, β.2) = (α.1 + β.1 - 1, α.2 + β.2 - 1) := by
        ext <;> dsimp <;> ring
      have h2 : (α.1 - 1, α.2) + (β.1, β.2 - 1) = (α.1 + β.1 - 1, α.2 + β.2 - 1) := by
        ext <;> dsimp <;> ring
      rw [h1, h2, ← AddMonoidAlgebra.single_sub, AddMonoidAlgebra.smul_single]
      congr 1
      ring

private lemma coeff_pderivL0 (f : Laurent2) (u : ℤ × ℤ) :
    (pderivL0 f).coeff u = ((u.1 + 1 : ℤ) : ℂ) * f.coeff (u.1 + 1, u.2) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [pderivL0]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [pderivL0_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, ih₁, ih₂, mul_add]
  | single α c =>
    rw [pderivL0_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · have h11 : α.1 - 1 = u.1 := congrArg Prod.fst h1
      have ha1 : α.1 = u.1 + 1 := by lia
      rw [ha1]
    · exfalso; apply h2
      rcases Prod.ext_iff.mp h1 with ⟨h11, h12⟩
      exact Prod.ext (by dsimp at h11 ⊢; lia) (by dsimp at h12 ⊢; exact h12)
    · exfalso; apply h1
      rcases Prod.ext_iff.mp h2 with ⟨h21, h22⟩
      exact Prod.ext (by dsimp at h21 ⊢; lia) (by dsimp at h22 ⊢; exact h22)
    · rw [mul_zero]

private lemma coeff_pderivL1 (f : Laurent2) (u : ℤ × ℤ) :
    (pderivL1 f).coeff u = ((u.2 + 1 : ℤ) : ℂ) * f.coeff (u.1, u.2 + 1) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [pderivL1]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [pderivL1_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, ih₁, ih₂, mul_add]
  | single α c =>
    rw [pderivL1_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · have h12 : α.2 - 1 = u.2 := congrArg Prod.snd h1
      have ha2 : α.2 = u.2 + 1 := by lia
      rw [ha2]
    · exfalso; apply h2
      rcases Prod.ext_iff.mp h1 with ⟨h11, h12⟩
      exact Prod.ext (by dsimp at h11 ⊢; exact h11) (by dsimp at h12 ⊢; lia)
    · exfalso; apply h1
      rcases Prod.ext_iff.mp h2 with ⟨h21, h22⟩
      exact Prod.ext (by dsimp at h21 ⊢; exact h21) (by dsimp at h22 ⊢; lia)
    · rw [mul_zero]

private lemma pderivL0_toLaurent2_eq (K : ℕ) (F : MvPowerSeries (Fin 2) ℂ) :
    ∀ u : ℤ × ℤ, u.1 + u.2 < (K : ℤ) →
      (pderivL0 (toLaurent2 K F)).coeff u =
        (toLaurent2 (K - 1) (MvPowerSeries.pderiv 0 F)).coeff u := by
  intro u hu
  rw [coeff_pderivL0, coeff_toLaurent2, coeff_toLaurent2]
  by_cases hnonneg : 0 ≤ u.1 ∧ 0 ≤ u.2
  · have hpos : u.1.toNat + u.2.toNat ≤ K - 1 := by lia
    have heq : (((u.1 + 1).toNat), u.2.toNat) = (u.1.toNat + 1, u.2.toNat) :=
      Prod.ext (by lia) rfl
    have heq2 : toFinsupp (u.1.toNat, u.2.toNat) + Finsupp.single (0 : Fin 2) 1 =
        toFinsupp (u.1.toNat + 1, u.2.toNat) := by
      ext j; fin_cases j <;> simp [toFinsupp_apply_zero, toFinsupp_apply_one]
    have hmem1 : 0 ≤ u.1 + 1 ∧ 0 ≤ u.2 ∧ (u.1 + 1).toNat + u.2.toNat ≤ K :=
      ⟨by lia, hnonneg.2, by lia⟩
    have hmem2 : 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1.toNat + u.2.toNat ≤ K - 1 :=
      ⟨hnonneg.1, hnonneg.2, hpos⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hmem2 h,
      heq, MvPowerSeries.coeff_pderiv, heq2, toFinsupp_apply_zero]
    have hc : ((u.1 + 1 : ℤ) : ℂ) = ((u.1.toNat : ℂ) + 1) := by
      have hu1 : (u.1.toNat : ℤ) + 1 = u.1 + 1 := by rw [Int.toNat_of_nonneg hnonneg.1]
      rw [← hu1]; push_cast; rfl
    rw [hc, mul_comm]
  · have hneg1 : ¬ (0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1.toNat + u.2.toNat ≤ K - 1) :=
      fun h ↦ hnonneg ⟨h.1, h.2.1⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg1]
    by_cases hu1 : u.1 = -1 ∧ 0 ≤ u.2
    · have hc : ((u.1 + 1 : ℤ) : ℂ) = 0 := by rw [hu1.1]; simp
      rw [hc, zero_mul]
    · have hneg2 : ¬ (0 ≤ u.1 + 1 ∧ 0 ≤ u.2 ∧ (u.1 + 1).toNat + u.2.toNat ≤ K) := by
        rintro ⟨h1, h2, _⟩
        apply hnonneg
        have hlt : ¬ (0 ≤ u.1) := fun h ↦ hnonneg ⟨h, h2⟩
        exact absurd ⟨by lia, h2⟩ hu1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg2, mul_zero]

private lemma pderivL1_toLaurent2_eq (K : ℕ) (F : MvPowerSeries (Fin 2) ℂ) :
    ∀ u : ℤ × ℤ, u.1 + u.2 < (K : ℤ) →
      (pderivL1 (toLaurent2 K F)).coeff u =
        (toLaurent2 (K - 1) (MvPowerSeries.pderiv 1 F)).coeff u := by
  intro u hu
  rw [coeff_pderivL1, coeff_toLaurent2, coeff_toLaurent2]
  by_cases hnonneg : 0 ≤ u.1 ∧ 0 ≤ u.2
  · have hpos : u.1.toNat + u.2.toNat ≤ K - 1 := by lia
    have heq : (u.1.toNat, ((u.2 + 1).toNat)) = (u.1.toNat, u.2.toNat + 1) :=
      Prod.ext rfl (by lia)
    have heq2 : toFinsupp (u.1.toNat, u.2.toNat) + Finsupp.single (1 : Fin 2) 1 =
        toFinsupp (u.1.toNat, u.2.toNat + 1) := by
      ext j; fin_cases j <;> simp [toFinsupp_apply_zero, toFinsupp_apply_one]
    have hmem1 : 0 ≤ u.1 ∧ 0 ≤ u.2 + 1 ∧ u.1.toNat + (u.2 + 1).toNat ≤ K :=
      ⟨hnonneg.1, by lia, by lia⟩
    have hmem2 : 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1.toNat + u.2.toNat ≤ K - 1 :=
      ⟨hnonneg.1, hnonneg.2, hpos⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hmem2 h,
      heq, MvPowerSeries.coeff_pderiv, heq2, toFinsupp_apply_one]
    have hc : ((u.2 + 1 : ℤ) : ℂ) = ((u.2.toNat : ℂ) + 1) := by
      have hu2 : (u.2.toNat : ℤ) + 1 = u.2 + 1 := by rw [Int.toNat_of_nonneg hnonneg.2]
      rw [← hu2]; push_cast; rfl
    rw [hc, mul_comm]
  · have hneg1 : ¬ (0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1.toNat + u.2.toNat ≤ K - 1) :=
      fun h ↦ hnonneg ⟨h.1, h.2.1⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg1]
    by_cases hu2 : u.2 = -1 ∧ 0 ≤ u.1
    · have hc : ((u.2 + 1 : ℤ) : ℂ) = 0 := by rw [hu2.1]; simp
      rw [hc, zero_mul]
    · have hneg2 : ¬ (0 ≤ u.1 ∧ 0 ≤ u.2 + 1 ∧ u.1.toNat + (u.2 + 1).toNat ≤ K) := by
        rintro ⟨h1, h2, _⟩
        apply hnonneg
        have hlt : ¬ (0 ≤ u.2) := fun h ↦ hnonneg ⟨h1, h⟩
        exact absurd ⟨by lia, h1⟩ hu2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg2, mul_zero]

private lemma coeff_laurentBracket_toLaurent2 (K₁ K₂ : ℕ) (F G : MvPowerSeries (Fin 2) ℂ)
    {γ : ℕ × ℕ} (hγ1 : γ.1 + γ.2 + 2 ≤ K₁) (hγ2 : γ.1 + γ.2 + 2 ≤ K₂) :
    (laurentBracket (toLaurent2 K₁ F) (toLaurent2 K₂ G)).coeff ((γ.1 : ℤ), (γ.2 : ℤ)) =
      MvPowerSeries.coeff (toFinsupp γ) (poissonBracket F G) := by
  rw [laurentBracket_eq_pderivL, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, smul_eq_mul, poissonBracket_def, MvPowerSeries.coeff_smul, map_sub]
  congr 1
  have hw1 : HasLaurentWeight (K₁ : ℤ)
      (pderivL1 (toLaurent2 K₁ F) - toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 1 F)) := by
    intro u hu
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, pderivL1_toLaurent2_eq K₁ F u hu, sub_self]
  have hw2 : HasLaurentWeight (K₂ : ℤ)
      (pderivL0 (toLaurent2 K₂ G) - toLaurent2 (K₂ - 1) (MvPowerSeries.pderiv 0 G)) := by
    intro u hu
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, pderivL0_toLaurent2_eq K₂ G u hu, sub_self]
  have hw3 : HasLaurentWeight (K₁ : ℤ)
      (pderivL0 (toLaurent2 K₁ F) - toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 0 F)) := by
    intro u hu
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, pderivL0_toLaurent2_eq K₁ F u hu, sub_self]
  have hw4 : HasLaurentWeight (K₂ : ℤ)
      (pderivL1 (toLaurent2 K₂ G) - toLaurent2 (K₂ - 1) (MvPowerSeries.pderiv 1 G)) := by
    intro u hu
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, pderivL1_toLaurent2_eq K₂ G u hu, sub_self]
  have hw_pderiv : ∀ (i : Fin 2) (K : ℕ) (S : MvPowerSeries (Fin 2) ℂ),
      HasLaurentWeight 0 (toLaurent2 K (MvPowerSeries.pderiv i S)) :=
    fun i K S ↦ hasLaurentWeight_toLaurent2 K (hasOrder_zero _)
  have hwL0 : ∀ K S, HasLaurentWeight 0 (pderivL0 (toLaurent2 K S)) := fun K S u hu ↦ by
    rw [pderivL0_toLaurent2_eq K S u (by lia)]
    exact hasLaurentWeight_toLaurent2 (K - 1) (hasOrder_zero _) u hu
  have hwL1 : ∀ K S, HasLaurentWeight 0 (pderivL1 (toLaurent2 K S)) := fun K S u hu ↦ by
    rw [pderivL1_toLaurent2_eq K S u (by lia)]
    exact hasLaurentWeight_toLaurent2 (K - 1) (hasOrder_zero _) u hu
  have heq10 :
      (pderivL1 (toLaurent2 K₁ F) * pderivL0 (toLaurent2 K₂ G)).coeff ((γ.1 : ℤ), (γ.2 : ℤ)) =
      (toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 1 F) *
        toLaurent2 (K₂ - 1) (MvPowerSeries.pderiv 0 G)).coeff ((γ.1 : ℤ), (γ.2 : ℤ)) := by
    rw [← sub_eq_zero, ← Finsupp.sub_apply, ← AddMonoidAlgebra.coeff_sub]
    have hsplit : pderivL1 (toLaurent2 K₁ F) * pderivL0 (toLaurent2 K₂ G) -
        toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 1 F) *
          toLaurent2 (K₂ - 1) (MvPowerSeries.pderiv 0 G) =
        (pderivL1 (toLaurent2 K₁ F) - toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 1 F)) *
          pderivL0 (toLaurent2 K₂ G) +
        toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 1 F) *
          (pderivL0 (toLaurent2 K₂ G) - toLaurent2 (K₂ - 1) (MvPowerSeries.pderiv 0 G)) := by ring
    rw [hsplit]
    have hwA := hasLaurentWeight_mono (w₁ := (γ.1 : ℤ) + (γ.2 : ℤ) + 1) (by lia)
      (hasLaurentWeight_mul hw1 (hwL0 K₂ G))
    have hwB := hasLaurentWeight_mono (w₁ := (γ.1 : ℤ) + (γ.2 : ℤ) + 1) (by lia)
      (hasLaurentWeight_mul (hw_pderiv 1 (K₁ - 1) F) hw2)
    exact hasLaurentWeight_add hwA hwB _ (by lia)
  have heq01 :
      (pderivL0 (toLaurent2 K₁ F) * pderivL1 (toLaurent2 K₂ G)).coeff ((γ.1 : ℤ), (γ.2 : ℤ)) =
      (toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 0 F) *
        toLaurent2 (K₂ - 1) (MvPowerSeries.pderiv 1 G)).coeff ((γ.1 : ℤ), (γ.2 : ℤ)) := by
    rw [← sub_eq_zero, ← Finsupp.sub_apply, ← AddMonoidAlgebra.coeff_sub]
    have hsplit : pderivL0 (toLaurent2 K₁ F) * pderivL1 (toLaurent2 K₂ G) -
        toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 0 F) *
          toLaurent2 (K₂ - 1) (MvPowerSeries.pderiv 1 G) =
        (pderivL0 (toLaurent2 K₁ F) - toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 0 F)) *
          pderivL1 (toLaurent2 K₂ G) +
        toLaurent2 (K₁ - 1) (MvPowerSeries.pderiv 0 F) *
          (pderivL1 (toLaurent2 K₂ G) - toLaurent2 (K₂ - 1) (MvPowerSeries.pderiv 1 G)) := by ring
    rw [hsplit]
    have hwA := hasLaurentWeight_mono (w₁ := (γ.1 : ℤ) + (γ.2 : ℤ) + 1) (by lia)
      (hasLaurentWeight_mul hw3 (hwL1 K₂ G))
    have hwB := hasLaurentWeight_mono (w₁ := (γ.1 : ℤ) + (γ.2 : ℤ) + 1) (by lia)
      (hasLaurentWeight_mul (hw_pderiv 0 (K₁ - 1) F) hw4)
    exact hasLaurentWeight_add hwA hwB _ (by lia)
  rw [heq10, heq01, coeff_toLaurent2_mul (K₁ - 1) (K₂ - 1) _ _ (by lia) (by lia),
    coeff_toLaurent2_mul (K₁ - 1) (K₂ - 1) _ _ (by lia) (by lia)]

/-! ### 2. Residue Invariance under `expLaurentTrunc` and Inverse Power Series -/

/-- Truncated Lie exponential on `Laurent2`. -/
noncomputable def expLaurentTrunc (m : ℕ) (f g : Laurent2) : Laurent2 :=
  ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℂ)⁻¹) • (adLaurent f)^[j] g

private lemma expLaurentTrunc_neg_one_neg_one (m : ℕ) (f g : Laurent2) :
    (expLaurentTrunc m f g).coeff (-1, -1) = g.coeff (-1, -1) := by
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]; lia
  rw [expLaurentTrunc, hsplit, Finset.sum_insert (by simp), Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, Function.iterate_zero_apply, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_sum, Finsupp.add_apply, Finset.sum_apply']
  suffices h0 : ∑ x ∈ Finset.Ico 1 (m + 1),
      (((x.factorial : ℂ)⁻¹) • (adLaurent f)^[x] g).coeff (-1, -1) = 0 by
    rw [h0, add_zero]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_Ico] at hx
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by lia⟩
  rw [AddMonoidAlgebra.coeff_smul_apply, Function.iterate_succ_apply']
  change ((x' + 1).factorial : ℂ)⁻¹ *
    (laurentBracket f ((adLaurent f)^[x'] g)).coeff (-1, -1) = 0
  rw [laurentBracket_neg_one_neg_one, mul_zero]

private lemma iterate_adLaurent_sub (f g₁ g₂ : Laurent2) :
    ∀ j : ℕ, (adLaurent f)^[j] (g₁ - g₂) = (adLaurent f)^[j] g₁ - (adLaurent f)^[j] g₂
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_adLaurent_sub f g₁ g₂ j, map_sub]

private lemma expLaurentTrunc_sub (m : ℕ) (f g₁ g₂ : Laurent2) :
    expLaurentTrunc m f (g₁ - g₂) = expLaurentTrunc m f g₁ - expLaurentTrunc m f g₂ := by
  simp only [expLaurentTrunc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterate_adLaurent_sub, smul_sub]

private lemma hasLaurentWeight_iterate_adLaurent {f g : Laurent2}
    (hf : HasLaurentWeight 3 f) {w : ℤ} (hg : HasLaurentWeight w g) (j : ℕ) :
    HasLaurentWeight (w + (j : ℤ)) ((adLaurent f)^[j] g) := by
  induction j generalizing g w with
  | zero => simpa using hg
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have h1 : HasLaurentWeight (w + 1) (adLaurent f g) :=
      hasLaurentWeight_mono (by lia) (hasLaurentWeight_laurentBracket hf hg)
    have hih := ih h1
    rwa [show w + 1 + (j : ℤ) = w + ((j + 1 : ℕ) : ℤ) by push_cast; ring] at hih

private lemma hasLaurentWeight_expLaurentTrunc_sub (m : ℕ) {f g₁ g₂ : Laurent2}
    (hf : HasLaurentWeight 3 f) {w : ℤ} (hg : HasLaurentWeight w (g₁ - g₂)) :
    HasLaurentWeight w (expLaurentTrunc m f g₁ - expLaurentTrunc m f g₂) := by
  rw [← expLaurentTrunc_sub]
  refine hasLaurentWeight_sum _ _ fun j _ ↦ hasLaurentWeight_smul _ ?_
  exact hasLaurentWeight_mono (by lia) (hasLaurentWeight_iterate_adLaurent hf hg j)

private lemma iterate_adLaurent_mul (f g₁ g₂ : Laurent2) (n : ℕ) :
    (adLaurent f)^[n] (g₁ * g₂) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • ((adLaurent f)^[j] g₁ * (adLaurent f)^[n - j] g₂) := by
  have hleib : ∀ A B : Laurent2,
      adLaurent f (A * B) = A * adLaurent f B + B * adLaurent f A :=
    fun A B ↦ laurentBracket_leibniz f A B
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hsplit : ∀ j ∈ Finset.range (n + 1),
        adLaurent f ((n.choose j : ℂ) • ((adLaurent f)^[j] g₁ * (adLaurent f)^[n - j] g₂)) =
        (n.choose j : ℂ) • ((adLaurent f)^[j] g₁ * (adLaurent f)^[n + 1 - j] g₂) +
        (n.choose j : ℂ) • ((adLaurent f)^[j + 1] g₁ * (adLaurent f)^[n - j] g₂) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hs : n + 1 - j = (n - j) + 1 := by lia
      rw [map_smul, hleib, hs, Function.iterate_succ_apply', Function.iterate_succ_apply',
        mul_comm ((adLaurent f)^[n - j] g₂), smul_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hr1 : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • ((adLaurent f)^[j] g₁ * (adLaurent f)^[n + 1 - j] g₂) =
        ∑ j ∈ Finset.range (n + 2),
          (n.choose j : ℂ) • ((adLaurent f)^[j] g₁ * (adLaurent f)^[n + 1 - j] g₂) := by
      rw [Finset.sum_range_succ (n := n + 1),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_smul, add_zero]
    have hr2 : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • ((adLaurent f)^[j + 1] g₁ * (adLaurent f)^[n - j] g₂) =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then (0 : ℂ) else (n.choose (j - 1) : ℂ)) •
            ((adLaurent f)^[j] g₁ * (adLaurent f)^[n + 1 - j] g₂) := by
      rw [Finset.sum_range_succ' (n := n + 1)]
      simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj0 : ¬ (j + 1 = 0) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), Nat.add_sub_cancel, Nat.succ_sub_succ]
    rw [hr1, hr2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul]
    rcases j with _ | j
    · simp
    · simp [Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma expLaurentTrunc_mul_mod (M : ℕ) {f g₁ g₂ : Laurent2}
    (hf : HasLaurentWeight 3 f) {w₁ w₂ : ℤ}
    (hg₁ : HasLaurentWeight w₁ g₁) (hg₂ : HasLaurentWeight w₂ g₂) :
    HasLaurentWeight (w₁ + w₂ + (M : ℤ) + 1)
      (expLaurentTrunc M f (g₁ * g₂) - expLaurentTrunc M f g₁ * expLaurentTrunc M f g₂) := by
  have hexp1 : expLaurentTrunc M f (g₁ * g₂) =
      ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1),
        ((j.factorial : ℂ)⁻¹ * ((n - j).factorial : ℂ)⁻¹) •
          ((adLaurent f)^[j] g₁ * (adLaurent f)^[n - j] g₂) := by
    rw [expLaurentTrunc]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [iterate_adLaurent_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [smul_smul]
    congr 1
    have hdvd : j.factorial * (n - j).factorial ∣ n.factorial :=
      Nat.factorial_mul_factorial_dvd_factorial hjle
    have hcast : ((n.choose j : ℕ) : ℂ) =
        (n.factorial : ℂ) / ((j.factorial : ℂ) * ((n - j).factorial : ℂ)) := by
      rw [Nat.choose_eq_factorial_div_factorial hjle, Nat.cast_div hdvd, Nat.cast_mul]
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n - j))).ne'
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : ((n - j).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    rw [hcast]
    field_simp [hnf, hjf, hnjf]
  let term : ℕ × ℕ → Laurent2 := fun ab ↦
    ((ab.1.factorial : ℂ)⁻¹ * (ab.2.factorial : ℂ)⁻¹) •
      ((adLaurent f)^[ab.1] g₁ * (adLaurent f)^[ab.2] g₂)
  have hprod : expLaurentTrunc M f g₁ * expLaurentTrunc M f g₂ =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), term (a, b) := by
    simp only [expLaurentTrunc, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, term]
    rw [Finset.sum_comm]
  have hbox1 : ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1), term (j, n - j) =
      ∑ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ab ↦ ab.1 + ab.2 ≤ M),
        term ab := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun ab hab ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by lia, by lia⟩, by lia⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
      have hfst : p₁.2 = p₂.2 := congrArg Prod.fst h
      have hsnd : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd h
      ext <;> lia
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      refine ⟨⟨ab.1 + ab.2, ab.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by lia),
        Finset.mem_range.mpr (by lia)⟩, ?_⟩
      ext <;> lia
  have hbox2 : expLaurentTrunc M f g₁ * expLaurentTrunc M f g₂ =
      (∑ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ab ↦ ab.1 + ab.2 ≤ M),
        term ab) +
      ∑ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ab ↦ ¬ ab.1 + ab.2 ≤ M),
        term ab := by
    rw [hprod, ← Finset.sum_product']
    exact (Finset.sum_filter_add_sum_filter_not _ _ term).symm
  have hres : HasLaurentWeight (w₁ + w₂ + (M : ℤ) + 1)
      (expLaurentTrunc M f (g₁ * g₂) - expLaurentTrunc M f g₁ * expLaurentTrunc M f g₂) := by
    rw [hexp1, show (∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1),
        ((j.factorial : ℂ)⁻¹ * ((n - j).factorial : ℂ)⁻¹) •
          ((adLaurent f)^[j] g₁ * (adLaurent f)^[n - j] g₂)) =
        ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1), term (j, n - j) from rfl,
      hbox1, hbox2, sub_add_eq_sub_sub, sub_self, zero_sub]
    intro u hu
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
    have hs : HasLaurentWeight (w₁ + w₂ + (M : ℤ) + 1)
        (∑ ab ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun ab ↦ ¬ ab.1 + ab.2 ≤ M), term ab) := by
      refine hasLaurentWeight_sum _ _ fun ab hab ↦ ?_
      rw [Finset.mem_filter] at hab
      have h1 := hasLaurentWeight_iterate_adLaurent hf hg₁ ab.1
      have h2 := hasLaurentWeight_iterate_adLaurent hf hg₂ ab.2
      exact hasLaurentWeight_smul _ (hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul h1 h2))
    rw [hs u hu, neg_zero]
  exact hres

private lemma expLaurentTrunc_one (m : ℕ) (f : Laurent2) : expLaurentTrunc m f 1 = 1 := by
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]; lia
  rw [expLaurentTrunc, hsplit, Finset.sum_insert (by simp), Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, Function.iterate_zero_apply]
  suffices h0 : ∑ x ∈ Finset.Ico 1 (m + 1), ((x.factorial : ℂ)⁻¹) • (adLaurent f)^[x] 1 = 0 by
    rw [h0, add_zero]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_Ico] at hx
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by lia⟩
  rw [Function.iterate_succ_apply]
  have h1 : adLaurent f 1 = 0 := by
    change laurentBracket f (AddMonoidAlgebra.single (0, 0) 1) = 0
    rw [laurentBracket_eq_pderivL]
    have h00 : pderivL0 (AddMonoidAlgebra.single (0, 0) 1) = 0 := by simp [pderivL0_single]
    have h01 : pderivL1 (AddMonoidAlgebra.single (0, 0) 1) = 0 := by simp [pderivL1_single]
    simp [h00, h01]
  rw [h1]
  have hz : ∀ k : ℕ, (adLaurent f)^[k] 0 = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]
  rw [hz, smul_zero]

private lemma expLaurentTrunc_pow_mod (M : ℕ) {f g : Laurent2}
    (hf : HasLaurentWeight 3 f) {w : ℤ} (hw : 0 ≤ w) (hg : HasLaurentWeight w g) (n : ℕ) :
    HasLaurentWeight (w + (M : ℤ) + 1)
      (expLaurentTrunc M f (g ^ n) - (expLaurentTrunc M f g) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, expLaurentTrunc_one, sub_self]
    exact fun _ _ ↦ rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hgn : HasLaurentWeight ((n : ℤ) * w) (g ^ n) := hasLaurentWeight_pow hg n
    have hm1 := expLaurentTrunc_mul_mod M hf hgn hg
    have hpow_exp : HasLaurentWeight w (expLaurentTrunc M f g) :=
      hasLaurentWeight_sum _ _ fun j _ ↦
        hasLaurentWeight_smul _ (hasLaurentWeight_mono (by lia)
          (hasLaurentWeight_iterate_adLaurent hf hg j))
    have hmul1 : HasLaurentWeight (w + (M : ℤ) + 1)
        (expLaurentTrunc M f (g ^ n) * expLaurentTrunc M f g -
          (expLaurentTrunc M f g) ^ n * expLaurentTrunc M f g) := by
      rw [← sub_mul]
      exact hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul ih hpow_exp)
    have hnw : 0 ≤ (n : ℤ) * w := mul_nonneg (Int.natCast_nonneg n) hw
    have hsum := hasLaurentWeight_add (hasLaurentWeight_mono (by lia) hm1) hmul1
    have heq : (expLaurentTrunc M f (g ^ n * g) -
          expLaurentTrunc M f (g ^ n) * expLaurentTrunc M f g) +
        (expLaurentTrunc M f (g ^ n) * expLaurentTrunc M f g -
          (expLaurentTrunc M f g) ^ n * expLaurentTrunc M f g) =
        expLaurentTrunc M f (g ^ n * g) -
          (expLaurentTrunc M f g) ^ n * expLaurentTrunc M f g := by
      ring
    rwa [heq] at hsum

private lemma laurentBracket_toLaurent2_coeff_neg (K₁ K₂ : ℕ) (F G : MvPowerSeries (Fin 2) ℂ)
    {u : ℤ × ℤ} (hu : u.1 < 0 ∨ u.2 < 0) :
    (laurentBracket (toLaurent2 K₁ F) (toLaurent2 K₂ G)).coeff u = 0 := by
  rw [laurentBracket_eq_pderivL, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, smul_eq_mul]
  have hp0 : ∀ K S (v : ℤ × ℤ), (pderivL0 (toLaurent2 K S)).coeff v ≠ 0 → 0 ≤ v.1 ∧ 0 ≤ v.2 := by
    intro K S v hv
    rw [coeff_pderivL0, coeff_toLaurent2] at hv
    split_ifs at hv with h
    · by_cases hv1 : v.1 = -1
      · rw [hv1] at hv; simp at hv
      · exact ⟨by lia, h.2.1⟩
    · simp at hv
  have hp1 : ∀ K S (v : ℤ × ℤ), (pderivL1 (toLaurent2 K S)).coeff v ≠ 0 → 0 ≤ v.1 ∧ 0 ≤ v.2 := by
    intro K S v hv
    rw [coeff_pderivL1, coeff_toLaurent2] at hv
    split_ifs at hv with h
    · by_cases hv2 : v.2 = -1
      · rw [hv2] at hv; simp at hv
      · exact ⟨h.1, by lia⟩
    · simp at hv
  have hzero_mul : ∀ (A B : Laurent2),
      (∀ v, A.coeff v ≠ 0 → 0 ≤ v.1 ∧ 0 ≤ v.2) →
      (∀ v, B.coeff v ≠ 0 → 0 ≤ v.1 ∧ 0 ≤ v.2) →
      (A * B).coeff u = 0 := fun A B hA hB ↦ by
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun β hβ ↦ ?_
    dsimp only
    split_ifs with heq
    · have ha := hA α (Finsupp.mem_support_iff.mp hα)
      have hb := hB β (Finsupp.mem_support_iff.mp hβ)
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      simp only [Prod.fst_add, Prod.snd_add] at h1 h2
      exfalso
      rcases hu with hu1 | hu2 <;> lia
    · rfl
  rw [hzero_mul _ _ (hp1 K₁ F) (hp0 K₂ G), hzero_mul _ _ (hp0 K₁ F) (hp1 K₂ G), sub_self,
    mul_zero]

private lemma toLaurent2_adHam_eq (K₁ K₂ W : ℕ) (h1 : W + 2 ≤ K₁) (h2 : W + 2 ≤ K₂)
    (F G : MvPowerSeries (Fin 2) ℂ) (u : ℤ × ℤ) (hu : u.1 + u.2 ≤ (W : ℤ)) :
    (toLaurent2 W (adHam F G)).coeff u =
      (laurentBracket (toLaurent2 K₁ F) (toLaurent2 K₂ G)).coeff u := by
  by_cases hnonneg : 0 ≤ u.1 ∧ 0 ≤ u.2
  · rw [coeff_toLaurent2]
    have hmem : 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1.toNat + u.2.toNat ≤ W :=
      ⟨hnonneg.1, hnonneg.2, by lia⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    have heq : u = (((u.1.toNat : ℕ) : ℤ), ((u.2.toNat : ℕ) : ℤ)) :=
      Prod.ext (by lia) (by lia)
    have hb := coeff_laurentBracket_toLaurent2 K₁ K₂ F G (γ := (u.1.toNat, u.2.toNat))
      (by lia) (by lia)
    rw [← heq] at hb
    rw [hb, adHam_apply]
  · have hneg : ¬ (0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1.toNat + u.2.toNat ≤ W) :=
      fun h ↦ hnonneg ⟨h.1, h.2.1⟩
    rw [coeff_toLaurent2, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
    have hor : u.1 < 0 ∨ u.2 < 0 := by lia
    exact (laurentBracket_toLaurent2_coeff_neg K₁ K₂ F G hor).symm

private lemma toLaurent2_iterate_adHam_eq (K : ℕ) {F G : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder 3 F) (j : ℕ) (hj : 2 * j ≤ K) :
    ∀ u : ℤ × ℤ, u.1 + u.2 ≤ (K : ℤ) - 2 * (j : ℤ) →
      (toLaurent2 (K - 2 * j) ((adHam F)^[j] G)).coeff u =
        ((adLaurent (toLaurent2 K F))^[j] (toLaurent2 K G)).coeff u := by
  induction j with
  | zero =>
    intro u _
    simp
  | succ j ih =>
    intro u hu
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change (toLaurent2 (K - 2 * (j + 1)) (adHam F ((adHam F)^[j] G))).coeff u =
      (laurentBracket (toLaurent2 K F)
        ((adLaurent (toLaurent2 K F))^[j] (toLaurent2 K G))).coeff u
    have hK1 : (K - 2 * (j + 1)) + 2 ≤ K := by lia
    have hK2 : (K - 2 * (j + 1)) + 2 ≤ K - 2 * j := by lia
    rw [toLaurent2_adHam_eq K (K - 2 * j) (K - 2 * (j + 1)) hK1 hK2 F ((adHam F)^[j] G) u
      (by lia)]
    have hdiff : HasLaurentWeight ((K : ℤ) - 2 * (j : ℤ) + 1)
        (toLaurent2 (K - 2 * j) ((adHam F)^[j] G) -
          (adLaurent (toLaurent2 K F))^[j] (toLaurent2 K G)) := by
      intro v hv
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ih (by lia) v (by lia), sub_self]
    have hwF : HasLaurentWeight 3 (toLaurent2 K F) := hasLaurentWeight_toLaurent2 K hF
    have hbr := hasLaurentWeight_mono (w₁ := (K : ℤ) - 2 * (j : ℤ) + 2)
      (by lia) (hasLaurentWeight_laurentBracket hwF hdiff)
    have heq_sub : laurentBracket (toLaurent2 K F) (toLaurent2 (K - 2 * j) ((adHam F)^[j] G)) -
        laurentBracket (toLaurent2 K F) ((adLaurent (toLaurent2 K F))^[j] (toLaurent2 K G)) =
        laurentBracket (toLaurent2 K F)
          (toLaurent2 (K - 2 * j) ((adHam F)^[j] G) -
            (adLaurent (toLaurent2 K F))^[j] (toLaurent2 K G)) := by
      have h := laurentBracket_add_right (toLaurent2 K F)
        (toLaurent2 (K - 2 * j) ((adHam F)^[j] G) -
          (adLaurent (toLaurent2 K F))^[j] (toLaurent2 K G))
        ((adLaurent (toLaurent2 K F))^[j] (toLaurent2 K G))
      rw [sub_add_cancel] at h
      exact sub_eq_iff_eq_add.mpr h
    rw [← sub_eq_zero, ← Finsupp.sub_apply, ← AddMonoidAlgebra.coeff_sub, heq_sub]
    exact hbr u (by lia)

/-- Commutation of `toLaurent2` and `expAdTrunc` modulo high Laurent weight. -/
theorem toLaurent2_expAdTrunc_eq (K M : ℕ) {F G : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder 3 F) (hKM : 2 * M ≤ K) :
    HasLaurentWeight ((K : ℤ) + 1 - 2 * (M : ℤ))
      (toLaurent2 (K - 2 * M) (expAdTrunc M F G) -
        expLaurentTrunc M (toLaurent2 K F) (toLaurent2 K G)) := by
  intro u hu
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, expAdTrunc_def, expLaurentTrunc]
  have hsumL : ∀ (s : Finset ℕ) (f : ℕ → MvPowerSeries (Fin 2) ℂ),
      toLaurent2 (K - 2 * M) (∑ j ∈ s, f j) = ∑ j ∈ s, toLaurent2 (K - 2 * M) (f j) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [toLaurent2]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toLaurent2_add, ih]
  rw [hsumL, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_apply']
  simp only [toLaurent2_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h1 : (toLaurent2 (K - 2 * M) ((adHam F)^[j] G)).coeff u =
      (toLaurent2 (K - 2 * j) ((adHam F)^[j] G)).coeff u := by
    rw [coeff_toLaurent2, coeff_toLaurent2]
    split_ifs with ha hb hb
    · rfl
    · exfalso; apply hb; exact ⟨ha.1, ha.2.1, by lia⟩
    · exfalso; apply ha; exact ⟨hb.1, hb.2.1, by lia⟩
    · rfl
  rw [h1, toLaurent2_iterate_adHam_eq K hF j (by lia) u (by lia), sub_self]

private lemma one_add_mul_invSeries_step (d K : ℕ) {R : Type*} [CommRing R] (w : R) :
    (1 + w) * ∑ s ∈ Finset.range (K + 1), ((-1 : R) ^ s * ((d + 1 + s).choose s : R)) * w ^ s =
      (∑ s ∈ Finset.range (K + 1), ((-1 : R) ^ s * ((d + s).choose s : R)) * w ^ s) +
        ((-1 : R) ^ K * ((d + 1 + K).choose K : R)) * w ^ (K + 1) := by
  have h1 : ∀ s : ℕ, ((-1 : R) ^ (s + 1) * ((d + 1 + (s + 1)).choose (s + 1) : R)) * w ^ (s + 1) +
      ((-1 : R) ^ s * ((d + 1 + s).choose s : R)) * w ^ (s + 1) =
      ((-1 : R) ^ (s + 1) * ((d + (s + 1)).choose (s + 1) : R)) * w ^ (s + 1) := by
    intro s
    have hch : (d + 1 + (s + 1)).choose (s + 1) =
        (d + (s + 1)).choose (s + 1) + (d + 1 + s).choose s := by
      have h1' : d + 1 + (s + 1) = (d + s + 1) + 1 := by lia
      have h2' : d + s + 1 = d + (s + 1) := by lia
      rw [h1', Nat.choose_succ_succ, h2']
      rw [show d + (s + 1) = d + 1 + s by lia, add_comm ((d + 1 + s).choose s)]
    rw [hch, Nat.cast_add, pow_succ]
    ring
  rw [add_mul, one_mul, Finset.mul_sum]
  simp_rw [mul_left_comm w _ (w ^ _), ← pow_succ']
  rw [Finset.sum_range_succ' _ K, Finset.sum_range_succ _ K]
  simp only [pow_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hre : (∑ s ∈ Finset.range K,
        (-1 : R) ^ (s + 1) * ((d + 1 + (s + 1)).choose (s + 1) : R) * w ^ (s + 1)) + 1 +
      ((∑ x ∈ Finset.range K, (-1 : R) ^ x * ((d + 1 + x).choose x : R) * w ^ (x + 1)) +
        (-1 : R) ^ K * ((d + 1 + K).choose K : R) * w ^ (K + 1)) =
      1 + (∑ s ∈ Finset.range K,
        (((-1 : R) ^ (s + 1) * ((d + 1 + (s + 1)).choose (s + 1) : R)) * w ^ (s + 1) +
          ((-1 : R) ^ s * ((d + 1 + s).choose s : R)) * w ^ (s + 1))) +
        (-1 : R) ^ K * ((d + 1 + K).choose K : R) * w ^ (K + 1) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [hre]
  simp_rw [h1]
  have hrhs : (∑ s ∈ Finset.range (K + 1), ((-1 : R) ^ s * ((d + s).choose s : R)) * w ^ s) =
      1 + ∑ s ∈ Finset.range K,
        ((-1 : R) ^ (s + 1) * ((d + (s + 1)).choose (s + 1) : R)) * w ^ (s + 1) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_comm]
  rw [hrhs]

private lemma single_zero_mul_eq_smul' (c : ℂ) (f : Laurent2) :
    AddMonoidAlgebra.single (0, 0) c * f = c • f := by
  ext u
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
  | single β b =>
    have h0b : (0, 0) + β = β := Prod.ext (zero_add β.1) (zero_add β.2)
    rw [AddMonoidAlgebra.single_mul_single, h0b, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> ring

private lemma one_add_pow_succ_mul_invSeries (d K : ℕ)
    {w : Laurent2} (hw : HasLaurentWeight 0 w) :
    ∃ Q : Laurent2, HasLaurentWeight 0 Q ∧
      (1 + w) ^ (d + 1) *
        (∑ s ∈ Finset.range (K + 1), ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) • w ^ s) =
        1 + w ^ (K + 1) * Q := by
  have hw1w : HasLaurentWeight 0 (1 + w) := hasLaurentWeight_add hasLaurentWeight_one hw
  have hw_pow : ∀ m : ℕ, HasLaurentWeight 0 ((1 + w) ^ m) :=
    fun m ↦ by simpa using hasLaurentWeight_pow hw1w m
  have hsmul_eq : ∀ (m : ℕ),
      (∑ s ∈ Finset.range (K + 1), ((-1 : ℂ) ^ s * ((m + s).choose s : ℂ)) • w ^ s) =
      ∑ s ∈ Finset.range (K + 1),
        (AddMonoidAlgebra.single (0, 0) ((-1 : ℂ) ^ s * ((m + s).choose s : ℂ))) * w ^ s := by
    intro m
    refine Finset.sum_congr rfl fun s _ ↦ (single_zero_mul_eq_smul' _ _).symm
  induction d with
  | zero =>
    refine ⟨AddMonoidAlgebra.single (0, 0) ((-1 : ℂ) ^ K),
      hasLaurentWeight_single (0, 0) _, ?_⟩
    rw [hsmul_eq 0, pow_one, add_mul, one_mul, Finset.mul_sum]
    have hterm : ∀ s : ℕ,
        AddMonoidAlgebra.single (0, 0) ((-1 : ℂ) ^ s * ((0 + s).choose s : ℂ)) * w ^ s =
        (-w) ^ s := fun s ↦ by
      rw [Nat.zero_add, Nat.choose_self, Nat.cast_one, mul_one,
        single_zero_mul_eq_smul', ← neg_one_smul ℂ w, smul_pow]
    simp_rw [hterm]
    have hmul : ∀ s : ℕ, w * (-w) ^ s = -((-w) ^ (s + 1)) := fun s ↦ by rw [pow_succ']; ring
    simp_rw [hmul, Finset.sum_neg_distrib]
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero]
    rw [← neg_one_smul ℂ w, smul_pow]
    rw [mul_comm (w ^ (K + 1)), single_zero_mul_eq_smul']
    have hpow_neg1 : (-1 : ℂ) ^ (K + 1) • w ^ (K + 1) = -((-1 : ℂ) ^ K • w ^ (K + 1)) := by
      rw [pow_succ', neg_one_mul, neg_smul]
    rw [hpow_neg1]
    abel
  | succ d ih =>
    obtain ⟨Q, hQw, hQ⟩ := ih
    let Ck : Laurent2 :=
      AddMonoidAlgebra.single (0, 0) ((-1 : ℂ) ^ K * ((d + 1 + K).choose K : ℂ))
    have hCk : HasLaurentWeight 0 Ck := hasLaurentWeight_single (0, 0) _
    refine ⟨Q + (1 + w) ^ (d + 1) * Ck,
      hasLaurentWeight_add hQw (by simpa using hasLaurentWeight_mul (hw_pow (d + 1)) hCk), ?_⟩
    rw [hsmul_eq (d + 1)]
    have hstep := one_add_mul_invSeries_step d K w
    have hcast_step : (1 + w) *
        ∑ s ∈ Finset.range (K + 1),
          AddMonoidAlgebra.single (0, 0) ((-1 : ℂ) ^ s * ((d + 1 + s).choose s : ℂ)) * w ^ s =
        (∑ s ∈ Finset.range (K + 1),
          AddMonoidAlgebra.single (0, 0) ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) * w ^ s) +
        Ck * w ^ (K + 1) := by
      have hmul_c : ∀ (c : ℂ) (x : Laurent2),
          AddMonoidAlgebra.single (0, 0) c * x = algebraMap ℂ Laurent2 c * x := fun c x ↦ by
        rw [single_zero_mul_eq_smul', Algebra.smul_def]
      simp_rw [hmul_c]
      have hstep' : (1 + w) *
          ∑ s ∈ Finset.range (K + 1),
            algebraMap ℂ Laurent2 ((-1 : ℂ) ^ s * ((d + 1 + s).choose s : ℂ)) * w ^ s =
          (∑ s ∈ Finset.range (K + 1),
            algebraMap ℂ Laurent2 ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) * w ^ s) +
          algebraMap ℂ Laurent2 ((-1 : ℂ) ^ K * ((d + 1 + K).choose K : ℂ)) * w ^ (K + 1) := by
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        exact hstep
      simpa only [Ck, single_zero_mul_eq_smul', Algebra.smul_def] using hstep'
    rw [pow_succ, mul_assoc]
    calc
      (1 + w) ^ (d + 1) * ((1 + w) *
          ∑ s ∈ Finset.range (K + 1),
            AddMonoidAlgebra.single (0, 0) ((-1 : ℂ) ^ s * ((d + 1 + s).choose s : ℂ)) * w ^ s)
        = (1 + w) ^ (d + 1) *
            ((∑ s ∈ Finset.range (K + 1),
              AddMonoidAlgebra.single (0, 0) ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) * w ^ s) +
            Ck * w ^ (K + 1)) := by rw [hcast_step]
      _ = (1 + w) ^ (d + 1) *
            (∑ s ∈ Finset.range (K + 1),
              ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) • w ^ s) +
            (1 + w) ^ (d + 1) * (Ck * w ^ (K + 1)) := by rw [mul_add, ← hsmul_eq d]
      _ = 1 + w ^ (K + 1) * Q + (1 + w) ^ (d + 1) * (Ck * w ^ (K + 1)) := by rw [hQ]
      _ = 1 + w ^ (K + 1) * (Q + (1 + w) ^ (d + 1) * Ck) := by ring

/-- Explicit Laurent polynomial inverse approximation of `((H2 + R) / (2π))^{-(d + 1)}`. -/
noncomputable def negPowApprox (d K : ℕ) (R : Laurent2) : Laurent2 :=
  AddMonoidAlgebra.single (-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)) 1 *
    ∑ s ∈ Finset.range (K + 1),
      ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) •
        (AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * R) ^ s

/-- Definitional equation for `negPowApprox`. -/
theorem negPowApprox_def (d K : ℕ) (R : Laurent2) :
    negPowApprox d K R =
      AddMonoidAlgebra.single (-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)) 1 *
        ∑ s ∈ Finset.range (K + 1),
          ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) •
            (AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * R) ^ s := by
  unfold negPowApprox
  rfl

/-- Weight lower bound for `negPowApprox d K R`. -/
theorem hasLaurentWeight_negPowApprox (d K : ℕ) {R : Laurent2} (hR : HasLaurentWeight 3 R) :
    HasLaurentWeight (-2 * ((d + 1 : ℕ) : ℤ)) (negPowApprox d K R) := by
  have hz : HasLaurentWeight (-2 * ((d + 1 : ℕ) : ℤ))
      (AddMonoidAlgebra.single (-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)) (1 : ℂ)) :=
    hasLaurentWeight_mono (by lia) (hasLaurentWeight_single _ 1)
  have hw1 : HasLaurentWeight (-2)
      (AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹)) :=
    hasLaurentWeight_mono (by decide) (hasLaurentWeight_single (-1, -1) _)
  have hwW : HasLaurentWeight 1
      (AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * R) :=
    hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul hw1 hR)
  have hsum : HasLaurentWeight 0
      (∑ s ∈ Finset.range (K + 1), ((-1 : ℂ) ^ s * ((d + s).choose s : ℂ)) •
        (AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * R) ^ s) :=
    hasLaurentWeight_sum _ _ fun s _ ↦ hasLaurentWeight_smul _
      (hasLaurentWeight_mono (by lia) (hasLaurentWeight_pow hwW s))
  exact hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul hz hsum)

private lemma negPowApprox_mul_eq (d K : ℕ) {R : Laurent2} (hR : HasLaurentWeight 3 R) :
    let E : Laurent2 := AddMonoidAlgebra.single (1, 1) 1 +
      AddMonoidAlgebra.single (0, 0) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * R
    HasLaurentWeight ((K : ℤ) + 1) (E ^ (d + 1) * negPowApprox d K R - 1) := by
  intro E
  let w : Laurent2 := AddMonoidAlgebra.single (-1, -1) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * R
  have hwW : HasLaurentWeight 1 w :=
    hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul (hasLaurentWeight_single (-1, -1) _) hR)
  have hz_mul : AddMonoidAlgebra.single (1, 1) (1 : ℂ) * w =
      AddMonoidAlgebra.single (0, 0) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * R := by
    dsimp [w]
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul]
    simp
  have hE_eq : E = AddMonoidAlgebra.single (1, 1) (1 : ℂ) * (1 + w) := by
    rw [mul_add, mul_one, hz_mul]
  have hpow_z : (AddMonoidAlgebra.single (1, 1) (1 : ℂ)) ^ (d + 1) *
      AddMonoidAlgebra.single (-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)) 1 = 1 := by
    have hp : ∀ n : ℕ, (AddMonoidAlgebra.single (1, 1) (1 : ℂ)) ^ n =
        AddMonoidAlgebra.single ((n : ℤ), (n : ℤ)) 1 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [pow_succ, ihn, AddMonoidAlgebra.single_mul_single, one_mul]
        have hnp : ((n : ℤ), (n : ℤ)) + (1, 1) = (((n + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ)) := by
          ext <;> simp
        rw [hnp]
    rw [hp (d + 1), AddMonoidAlgebra.single_mul_single, one_mul]
    have hzpair : (((d + 1 : ℕ) : ℤ), ((d + 1 : ℕ) : ℤ)) +
        (-((d + 1 : ℕ) : ℤ), -((d + 1 : ℕ) : ℤ)) = (0, 0) := by
      ext <;> dsimp <;> ring
    rw [hzpair]
    rfl
  obtain ⟨Q, hQw, hQ⟩ := one_add_pow_succ_mul_invSeries d K (hasLaurentWeight_mono (by lia) hwW)
  have hprod : E ^ (d + 1) * negPowApprox d K R = 1 + w ^ (K + 1) * Q := by
    rw [hE_eq, mul_pow]
    dsimp only [negPowApprox, w]
    rw [mul_assoc ((AddMonoidAlgebra.single (1, 1) (1 : ℂ)) ^ (d + 1)) ((1 + w) ^ (d + 1)),
      mul_left_comm ((1 + w) ^ (d + 1)) (AddMonoidAlgebra.single _ 1),
      ← mul_assoc ((AddMonoidAlgebra.single (1, 1) (1 : ℂ)) ^ (d + 1)), hpow_z, one_mul, hQ]
  rw [hprod, add_sub_cancel_left]
  simpa using hasLaurentWeight_mul (hasLaurentWeight_pow hwW (K + 1)) hQw

/-- Conjugation by `expLaurentTrunc M f` preserves the `(-1, -1)` residue of `negPowApprox`. -/
theorem coeff_neg_one_neg_one_expLaurentTrunc_negPowApprox (M d K : ℕ)
    {f E₁ E₂ R₁ R₂ : Laurent2} (hf : HasLaurentWeight 3 f)
    (hR₁ : HasLaurentWeight 3 R₁) (hR₂ : HasLaurentWeight 3 R₂)
    (hE1_eq : E₁ = AddMonoidAlgebra.single (1, 1) 1 +
      AddMonoidAlgebra.single (0, 0) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * R₁)
    (hE2_eq : E₂ = AddMonoidAlgebra.single (1, 1) 1 +
      AddMonoidAlgebra.single (0, 0) (((2 * Real.pi : ℝ) : ℂ)⁻¹) * R₂)
    (hconj : HasLaurentWeight (4 * ((d + 1 : ℕ) : ℤ) - 1) (expLaurentTrunc M f E₁ - E₂))
    (hKM : 4 * ((d + 1 : ℕ) : ℤ) ≤ M + 2)
    (hKK : 2 * ((d + 1 : ℕ) : ℤ) ≤ K + 2) :
    (negPowApprox d K R₁).coeff (-1, -1) = (negPowApprox d K R₂).coeff (-1, -1) := by
  have h1 := (expLaurentTrunc_neg_one_neg_one M f (negPowApprox d K R₁)).symm
  rw [h1, ← sub_eq_zero, ← Finsupp.sub_apply, ← AddMonoidAlgebra.coeff_sub]
  suffices hw : HasLaurentWeight (-1)
      (expLaurentTrunc M f (negPowApprox d K R₁) - negPowApprox d K R₂) from
    hw (-1, -1) (by decide)
  let N₁ := negPowApprox d K R₁
  let N₂ := negPowApprox d K R₂
  have hN₁ : HasLaurentWeight (-2 * ((d + 1 : ℕ) : ℤ)) N₁ := hasLaurentWeight_negPowApprox d K hR₁
  have hN₂ : HasLaurentWeight (-2 * ((d + 1 : ℕ) : ℤ)) N₂ := hasLaurentWeight_negPowApprox d K hR₂
  have hE1_w : HasLaurentWeight 2 E₁ := by
    rw [hE1_eq]
    exact hasLaurentWeight_add (hasLaurentWeight_single (1, 1) 1)
      (hasLaurentWeight_mono (by lia)
        (hasLaurentWeight_mul (hasLaurentWeight_single (0, 0) _) hR₁))
  have hE2_w : HasLaurentWeight 2 E₂ := by
    rw [hE2_eq]
    exact hasLaurentWeight_add (hasLaurentWeight_single (1, 1) 1)
      (hasLaurentWeight_mono (by lia)
        (hasLaurentWeight_mul (hasLaurentWeight_single (0, 0) _) hR₂))
  have hE1_pow_w : HasLaurentWeight (2 * ((d + 1 : ℕ) : ℤ)) (E₁ ^ (d + 1)) := by
    simpa [mul_comm] using hasLaurentWeight_pow hE1_w (d + 1)
  have hm_prod1 :
      HasLaurentWeight ((K : ℤ) + 1) (expLaurentTrunc M f (E₁ ^ (d + 1) * N₁) - 1) := by
    have hdiff := hE1_eq ▸ negPowApprox_mul_eq d K hR₁
    have hexp := hasLaurentWeight_expLaurentTrunc_sub M hf hdiff
    rwa [expLaurentTrunc_one] at hexp
  have hm_mul2 : HasLaurentWeight (-2 * ((d + 1 : ℕ) : ℤ) + (M : ℤ) + 1)
      (expLaurentTrunc M f (E₁ ^ (d + 1) * N₁) -
        expLaurentTrunc M f (E₁ ^ (d + 1)) * expLaurentTrunc M f N₁) :=
    hasLaurentWeight_mono (by lia) (expLaurentTrunc_mul_mod M hf hE1_pow_w hN₁)
  have hpow_diff : HasLaurentWeight (2 + (M : ℤ) + 1)
      (expLaurentTrunc M f (E₁ ^ (d + 1)) - (expLaurentTrunc M f E₁) ^ (d + 1)) :=
    expLaurentTrunc_pow_mod M hf (by lia) hE1_w (d + 1)
  have hpow_E2 : HasLaurentWeight (4 * ((d + 1 : ℕ) : ℤ) - 1)
      ((expLaurentTrunc M f E₁) ^ (d + 1) - E₂ ^ (d + 1)) := by
    have hA : HasLaurentWeight 2 (expLaurentTrunc M f E₁) :=
      hasLaurentWeight_sum _ _ fun j _ ↦ hasLaurentWeight_smul _
        (hasLaurentWeight_mono (by lia) (hasLaurentWeight_iterate_adLaurent hf hE1_w j))
    have h_ind : ∀ m : ℕ, 1 ≤ m →
        HasLaurentWeight (4 * ((d + 1 : ℕ) : ℤ) - 1)
          ((expLaurentTrunc M f E₁) ^ m - E₂ ^ m) := fun m hm1 ↦ by
      induction m with
      | zero => lia
      | succ m ihm =>
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa using hconj
        · have hsplit : (expLaurentTrunc M f E₁) ^ (m + 1) - E₂ ^ (m + 1) =
              ((expLaurentTrunc M f E₁) ^ m - E₂ ^ m) * expLaurentTrunc M f E₁ +
                E₂ ^ m * (expLaurentTrunc M f E₁ - E₂) := by ring
          rw [hsplit]
          have hE2m : HasLaurentWeight 0 (E₂ ^ m) :=
            hasLaurentWeight_mono (by lia) (hasLaurentWeight_pow hE2_w m)
          exact hasLaurentWeight_add
            (hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul (ihm (by lia)) hA))
            (hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul hE2m hconj))
    exact h_ind (d + 1) (by lia)
  have hN1_w : HasLaurentWeight (-2 * ((d + 1 : ℕ) : ℤ)) (expLaurentTrunc M f N₁) :=
    hasLaurentWeight_sum (Finset.range (M + 1)) _ fun j _ ↦
      hasLaurentWeight_smul _ (hasLaurentWeight_mono (by lia)
        (hasLaurentWeight_iterate_adLaurent hf hN₁ j))
  have hE2_N1 : HasLaurentWeight (2 * ((d + 1 : ℕ) : ℤ) - 1)
      (E₂ ^ (d + 1) * expLaurentTrunc M f N₁ - 1) := by
    have hdecomp : E₂ ^ (d + 1) * expLaurentTrunc M f N₁ - 1 =
        (expLaurentTrunc M f (E₁ ^ (d + 1) * N₁) - 1) -
        (expLaurentTrunc M f (E₁ ^ (d + 1) * N₁) -
          expLaurentTrunc M f (E₁ ^ (d + 1)) * expLaurentTrunc M f N₁) -
        (expLaurentTrunc M f (E₁ ^ (d + 1)) -
          (expLaurentTrunc M f E₁) ^ (d + 1)) * expLaurentTrunc M f N₁ -
        ((expLaurentTrunc M f E₁) ^ (d + 1) - E₂ ^ (d + 1)) * expLaurentTrunc M f N₁ := by ring
    rw [hdecomp]
    refine hasLaurentWeight_sub (hasLaurentWeight_sub (hasLaurentWeight_sub ?_ ?_) ?_) ?_
    · exact hasLaurentWeight_mono (by lia) hm_prod1
    · exact hasLaurentWeight_mono (by lia) hm_mul2
    · exact hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul hpow_diff hN1_w)
    · exact hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul hpow_E2 hN1_w)
  have hN2_E2 : HasLaurentWeight ((K : ℤ) + 1) (N₂ * E₂ ^ (d + 1) - 1) := by
    rw [mul_comm N₂]
    exact hE2_eq ▸ negPowApprox_mul_eq d K hR₂
  have hfinal_eq : expLaurentTrunc M f N₁ - N₂ =
      N₂ * (E₂ ^ (d + 1) * expLaurentTrunc M f N₁ - 1) -
        (N₂ * E₂ ^ (d + 1) - 1) * expLaurentTrunc M f N₁ := by ring
  rw [hfinal_eq]
  exact hasLaurentWeight_sub
    (hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul hN₂ hE2_N1))
    (hasLaurentWeight_mono (by lia) (hasLaurentWeight_mul hN2_E2 hN1_w))

end Papers.arxiv_2112_15063
