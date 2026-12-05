module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti and Víctor Dalmau, "Fractional
   Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint
   Satisfaction Problem", lipics-mfcs-2021-27, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.27.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_27.Defs
public import Papers.lipics_mfcs_2021_27.RationalLP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Blow-Up Construction for Theorem 5 (Claims 6, 7, and 8)

Given an integer-scaled rational solution `sol : SA1IntSolution A B` with common positive
denominator `m`, constructs the paired blow-up structures `X₁, X₂` on `α × YType β m` and proves:
- **Claim 6**: `IsHomomorphic A X₁`;
- **Claim 7**: `IsHomomorphic X₂ B`;
- **Claim 8**: `HasCommonEquitablePartition X₁ X₂`.
-/

public section

open scoped BigOperators

namespace Papers.lipics_mfcs_2021_27

universe u v w

private theorem cast_symm_cast_bu {σ : RelSignature.{u}} {R₁ R₂ : σ.Rel}
    (h : R₁ = R₂) (i : Fin (σ.arity R₂)) :
    (h ▸ (h.symm ▸ i : Fin (σ.arity R₁)) : Fin (σ.arity R₂)) = i := by
  subst h; rfl

/-- Multiplicity of `b` in a tuple `t : Fin m → β`. -/
private def tupMult {β : Type w} [DecidableEq β] {m : ℕ} (t : Fin m → β) (b : β) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ t i = b)).card

private theorem tupMult_comp_perm {β : Type w} [DecidableEq β] {m : ℕ}
    (t : Fin m → β) (τ : Equiv.Perm (Fin m)) (b : β) :
    tupMult (t ∘ τ) b = tupMult t b := by
  unfold tupMult
  refine Finset.card_bij (fun i _ ↦ τ i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
  · intro i₁ _ i₂ _ heq; exact τ.injective heq
  · intro j hj
    exact ⟨τ.symm j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.1 hj).2⟩, τ.apply_symm_apply j⟩

/-- The finite type `Y` of indexed copies of `m`-tuples from `β` (Butti–Dalmau §3). -/
abbrev BlowUpYType (β : Type w) [DecidableEq β] (m : ℕ) :=
  { y : Fin m → β × Fin m //
      Function.Injective y ∧
      ∀ i : Fin m, (y i).2.1 < (Finset.univ.filter (fun j : Fin m ↦ (y j).1 = (y i).1)).card }

/-- Carrier of the paired blow-up structures `X₁, X₂`. -/
abbrev BlowUpCarrier (α : Type v) (β : Type w) [DecidableEq β] (m : ℕ) :=
  α × BlowUpYType β m

private def projB {β : Type w} [DecidableEq β] {m : ℕ} (y : BlowUpYType β m) : Fin m → β :=
  fun i ↦ (y.1 i).1

private def yPerm {β : Type w} [DecidableEq β] {m : ℕ}
    (y : BlowUpYType β m) (τ : Equiv.Perm (Fin m)) : BlowUpYType β m :=
  ⟨y.1 ∘ τ, y.2.1.comp τ.injective, fun i ↦ by
    have h1 := y.2.2 (τ i)
    have h2 : tupMult (fun j ↦ (y.1 (τ j)).1) (y.1 (τ i)).1 =
        tupMult (fun j ↦ (y.1 j).1) (y.1 (τ i)).1 :=
      tupMult_comp_perm (fun j ↦ (y.1 j).1) τ (y.1 (τ i)).1
    dsimp only [tupMult] at h2
    simpa [h2] using h1⟩

private theorem yPerm_one {β : Type w} [DecidableEq β] {m : ℕ} (y : BlowUpYType β m) :
    yPerm y 1 = y := by
  apply Subtype.ext; rfl

private theorem yPerm_mul {β : Type w} [DecidableEq β] {m : ℕ}
    (y : BlowUpYType β m) (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    yPerm (yPerm y τ₁) τ₂ = yPerm y (τ₁ * τ₂) := by
  apply Subtype.ext; rfl

private theorem yPerm_injective {β : Type w} [DecidableEq β] {m : ℕ} (y : BlowUpYType β m) :
    Function.Injective (fun τ : Equiv.Perm (Fin m) ↦ yPerm y τ) := by
  intro τ₁ τ₂ h
  exact Equiv.ext fun i ↦ y.2.1 (congrFun (congrArg Subtype.val h) i)

/-- Canonical element `y^b` associated to a tuple `b : Fin m → β`. -/
private def canonY {β : Type w} [DecidableEq β] {m : ℕ} (b : Fin m → β) : BlowUpYType β m :=
  ⟨fun i ↦ (b i, ⟨(Finset.univ.filter (fun j : Fin m ↦ j < i ∧ b j = b i)).card,
    lt_of_lt_of_le (Finset.card_lt_card ⟨fun j _ ↦ Finset.mem_univ j, fun hnot ↦ by
      have hi : i ∈ Finset.univ.filter (fun j : Fin m ↦ j < i ∧ b j = b i) :=
        hnot (Finset.mem_univ i)
      exact lt_irrefl i (Finset.mem_filter.1 hi).2.1⟩) (by rw [Finset.card_fin])⟩),
   by
     intro i₁ i₂ heq
     have hb : b i₁ = b i₂ := congrArg Prod.fst heq
     have hc : (Finset.univ.filter (fun j : Fin m ↦ j < i₁ ∧ b j = b i₁)).card =
         (Finset.univ.filter (fun j : Fin m ↦ j < i₂ ∧ b j = b i₂)).card :=
       congrArg (fun p : β × Fin m ↦ p.2.1) heq
     rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
     · exfalso
       have hss : Finset.univ.filter (fun j : Fin m ↦ j < i₁ ∧ b j = b i₁) ⊂
           Finset.univ.filter (fun j : Fin m ↦ j < i₂ ∧ b j = b i₂) := by
         refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj ↦ ?_, fun hEq ↦ ?_⟩
         · rcases (Finset.mem_filter.1 hj).2 with ⟨hji, hbj⟩
           exact Finset.mem_filter.2 ⟨Finset.mem_univ j, lt_trans hji hlt, hbj.trans hb⟩
         · have hi₁ : i₁ ∈ Finset.univ.filter (fun j : Fin m ↦ j < i₂ ∧ b j = b i₂) :=
             Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hlt, hb⟩
           rw [← hEq] at hi₁
           exact lt_irrefl i₁ (Finset.mem_filter.1 hi₁).2.1
       exact ne_of_lt (Finset.card_lt_card hss) hc
     · rfl
     · exfalso
       have hss : Finset.univ.filter (fun j : Fin m ↦ j < i₂ ∧ b j = b i₂) ⊂
           Finset.univ.filter (fun j : Fin m ↦ j < i₁ ∧ b j = b i₁) := by
         refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj ↦ ?_, fun hEq ↦ ?_⟩
         · rcases (Finset.mem_filter.1 hj).2 with ⟨hji, hbj⟩
           exact Finset.mem_filter.2 ⟨Finset.mem_univ j, lt_trans hji hgt, hbj.trans hb.symm⟩
         · have hi₂ : i₂ ∈ Finset.univ.filter (fun j : Fin m ↦ j < i₁ ∧ b j = b i₁) :=
             Finset.mem_filter.2 ⟨Finset.mem_univ i₂, hgt, hb.symm⟩
           rw [← hEq] at hi₂
           exact lt_irrefl i₂ (Finset.mem_filter.1 hi₂).2.1
       exact ne_of_lt (Finset.card_lt_card hss) hc.symm,
   by
     intro i
     dsimp only [tupMult]
     refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj ↦ ?_, fun hEq ↦ ?_⟩)
     · exact Finset.mem_filter.2 ⟨Finset.mem_univ j, (Finset.mem_filter.1 hj).2.2⟩
     · have hi : i ∈ Finset.univ.filter (fun j : Fin m ↦ b j = b i) :=
         Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩
       rw [← hEq] at hi
       exact lt_irrefl i (Finset.mem_filter.1 hi).2.1⟩

private theorem projB_canonY {β : Type w} [DecidableEq β] {m : ℕ} (b : Fin m → β) :
    projB (canonY b) = b := rfl

private theorem canonY_eq_iff {β : Type w} [DecidableEq β] {m : ℕ} (b₁ b₂ : Fin m → β) :
    canonY b₁ = canonY b₂ ↔ b₁ = b₂ :=
  ⟨fun h ↦ congrArg projB h, fun h ↦ h ▸ rfl⟩

private theorem image_yType_eq {β : Type w} [Fintype β] [DecidableEq β] {m : ℕ}
    (y : BlowUpYType β m) :
    Finset.univ.image y.1 =
      (Finset.univ : Finset (β × Fin m)).filter (fun p ↦ p.2.1 < tupMult (projB y) p.1) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    rcases Finset.mem_image.1 hp with ⟨i, _, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2.2 i⟩
  · rw [Finset.card_image_of_injective _ y.2.1, Finset.card_fin]
    have hcard : ((Finset.univ : Finset (β × Fin m)).filter
        (fun p ↦ p.2.1 < tupMult (projB y) p.1)).card =
        ∑ b : β, tupMult (projB y) b := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (β × Fin m)).filter (fun p ↦ p.2.1 < tupMult (projB y) p.1))
        (t := (Finset.univ : Finset β)) (f := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hle : tupMult (projB y) b ≤ m := by
        calc tupMult (projB y) b ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := Finset.card_fin m
      have hbij : ((Finset.univ.filter (fun p : β × Fin m ↦ p.2.1 < tupMult (projB y) p.1)).filter
          (fun p ↦ p.1 = b)).card =
          (Finset.univ.filter (fun c : Fin m ↦ c.1 < tupMult (projB y) b)).card := by
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.1 hp with ⟨hp1, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp1).2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm) heq
        · intro c hc
          exact ⟨(b, c), Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩, rfl⟩, rfl⟩
      rw [hbij]
      have hfin : (Finset.univ.filter (fun c : Fin m ↦ c.1 < tupMult (projB y) b)).card =
          (Finset.range (tupMult (projB y) b)).card := by
        refine Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_
        · intro c hc; exact Finset.mem_range.2 (Finset.mem_filter.1 hc).2
        · intro c₁ _ c₂ _ heq; exact Fin.ext heq
        · intro k hk
          have hk' := Finset.mem_range.1 hk
          exact ⟨⟨k, lt_of_lt_of_le hk' hle⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      rw [hfin, Finset.card_range]
    rw [hcard]
    unfold tupMult
    rw [← Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (t := Finset.univ) (f := projB y) (fun _ _ ↦ Finset.mem_univ _), Finset.card_fin]

private theorem exists_perm_yType_iff {β : Type w} [Finite β] [DecidableEq β] {m : ℕ}
    (y₁ y₂ : BlowUpYType β m) :
    (∃ τ : Equiv.Perm (Fin m), y₂ = yPerm y₁ τ) ↔ tupMult (projB y₁) = tupMult (projB y₂) := by
  have : Fintype β := Fintype.ofFinite β
  constructor
  · rintro ⟨τ, rfl⟩
    funext b
    exact (tupMult_comp_perm (projB y₁) τ b).symm
  · intro hmult
    have himg : Finset.univ.image y₁.1 = Finset.univ.image y₂.1 := by
      rw [image_yType_eq y₁, image_yType_eq y₂, hmult]
    have hmem : ∀ i : Fin m, ∃ j : Fin m, y₁.1 j = y₂.1 i := by
      intro i
      have h1 : y₂.1 i ∈ Finset.univ.image y₁.1 := by
        rw [himg]; exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
      rcases Finset.mem_image.1 h1 with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    let f : Fin m → Fin m := fun i ↦ (hmem i).choose
    have hf_spec : ∀ i, y₁.1 (f i) = y₂.1 i := fun i ↦ (hmem i).choose_spec
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
      y₂.2.1 ((hf_spec i₁).symm.trans ((congrArg y₁.1 heq).trans (hf_spec i₂)))
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
    exact ⟨τ, Subtype.ext (funext fun i ↦ (hf_spec i).symm)⟩

private theorem natCard_zero_of_not {γ : Type*} (h : γ → False) : Nat.card γ = 0 := by
  rw [Nat.card_congr
    { toFun := fun a ↦ (h a).elim
      invFun := fun x : PEmpty.{1} ↦ x.elim
      left_inv := fun a ↦ (h a).elim
      right_inv := fun x : PEmpty.{1} ↦ x.elim }]
  simp

private theorem exists_tuple_of_counts {γ : Type*} [Fintype γ] [DecidableEq γ]
    {m : ℕ} (cnt : γ → ℕ) (hsum : ∑ x : γ, cnt x = m) :
    ∃ t : Fin m → γ, ∀ x : γ, (Finset.univ.filter (fun i : Fin m ↦ t i = x)).card = cnt x := by
  have hcard : Fintype.card (Σ x : γ, Fin (cnt x)) = Fintype.card (Fin m) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa [Fintype.card_fin] using hsum
  let e : Fin m ≃ (Σ x : γ, Fin (cnt x)) := (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).1, fun x ↦ ?_⟩
  symm
  calc cnt x = (Finset.univ : Finset (Fin (cnt x))).card := (Finset.card_fin _).symm
    _ = (Finset.univ.filter (fun i : Fin m ↦ (e i).1 = x)).card := by
        refine Finset.card_bij (fun k _ ↦ e.symm ⟨x, k⟩) ?_ ?_ ?_
        · intro k _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩
        · intro k₁ _ k₂ _ heq
          have h1 := e.symm.injective heq
          exact eq_of_heq (Sigma.mk.inj h1).2
        · intro i hi
          have hx : (e i).1 = x := (Finset.mem_filter.1 hi).2
          have hpair : (⟨x, hx ▸ (e i).2⟩ : Σ y : γ, Fin (cnt y)) = e i := by
            generalize (e i) = p at hx ⊢
            rcases p with ⟨x', k'⟩
            dsimp only at hx
            subst hx
            rfl
          refine ⟨hx ▸ (e i).2, Finset.mem_univ _, ?_⟩
          apply e.injective
          rw [e.apply_symm_apply]
          exact hpair

private noncomputable def bracketY {β : Type w} [DecidableEq β] {m : ℕ} (b : Fin m → β) :
    BlowUpYType β m :=
  canonY (Classical.choose (show ∃ b' : Fin m → β, tupMult b' = tupMult b from ⟨b, rfl⟩))

private theorem tupMult_projB_bracketY {β : Type w} [DecidableEq β] {m : ℕ} (b : Fin m → β) :
    tupMult (projB (bracketY b)) = tupMult b := by
  unfold bracketY
  rw [projB_canonY]
  exact Classical.choose_spec (show ∃ b' : Fin m → β, tupMult b' = tupMult b from ⟨b, rfl⟩)

private theorem bracketY_congr {β : Type w} [DecidableEq β] {m : ℕ} {b₁ b₂ : Fin m → β}
    (h : tupMult b₁ = tupMult b₂) : bracketY b₁ = bracketY b₂ := by
  unfold bracketY
  congr 1
  simp only [h]

private def xPerm {α : Type v} {β : Type w} [DecidableEq β] {m : ℕ}
    (x : BlowUpCarrier α β m) (τ : Equiv.Perm (Fin m)) : BlowUpCarrier α β m :=
  (x.1, yPerm x.2 τ)

private theorem xPerm_one {α : Type v} {β : Type w} [DecidableEq β] {m : ℕ}
    (x : BlowUpCarrier α β m) : xPerm x 1 = x :=
  Prod.ext rfl (yPerm_one x.2)

private theorem xPerm_mul {α : Type v} {β : Type w} [DecidableEq β] {m : ℕ}
    (x : BlowUpCarrier α β m) (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    xPerm (xPerm x τ₁) τ₂ = xPerm x (τ₁ * τ₂) :=
  Prod.ext rfl (yPerm_mul x.2 τ₁ τ₂)

private theorem xPerm_injective {α : Type v} {β : Type w} [DecidableEq β] {m : ℕ}
    (x : BlowUpCarrier α β m) :
    Function.Injective (fun τ : Equiv.Perm (Fin m) ↦ xPerm x τ) := fun _ _ h ↦
  yPerm_injective x.2 (congrArg Prod.snd h)

/-- **Claims 6, 7, 8** (Butti–Dalmau §3): given an integer-scaled rational solution of `SA¹(A, B)`,
construct structures `X₁, X₂` on `BlowUpCarrier α β sol.den` such that `A → X₁`, `X₂ → B`, and
`X₁, X₂` admit a common equitable partition. -/
theorem claims_6_7_8 {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Finite α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : RelStructure σ α} {B : RelStructure σ β} (sol : SA1IntSolution A B) :
    ∃ (X₁ X₂ : RelStructure σ (BlowUpCarrier α β sol.den)),
      IsHomomorphic A X₁ ∧ HasCommonEquitablePartition X₁ X₂ ∧ IsHomomorphic X₂ B := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let m := sol.den
  have hm : 0 < m := sol.den_pos
  have hsum_nCon : ∀ c : Constraint A, ∑ g : ↥(constraintVars c) → β, sol.nCon c g = m := by
    intro c
    obtain ⟨a₀, ha₀⟩ := constraintVars_nonempty c
    have hfib : ∑ b : β, ∑ g ∈ (Finset.univ : Finset (↥(constraintVars c) → β)).filter
        (fun g ↦ g ⟨a₀, ha₀⟩ = b), sol.nCon c g =
        ∑ g : ↥(constraintVars c) → β, sol.nCon c g :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [← hfib]
    dsimp only [m]
    rw [← sol.sum_nVar a₀]
    exact Finset.sum_congr rfl fun b _ ↦ (sol.marginal c a₀ ha₀ b).symm
  let ordG : ∀ c : Constraint A, Fin m → (↥(constraintVars c) → β) :=
    fun c ↦ Classical.choose (exists_tuple_of_counts (sol.nCon c) (hsum_nCon c))
  have hordG_cnt : ∀ (c : Constraint A) (g : ↥(constraintVars c) → β),
      (Finset.univ.filter (fun i : Fin m ↦ ordG c i = g)).card = sol.nCon c g :=
    fun c ↦ Classical.choose_spec (exists_tuple_of_counts (sol.nCon c) (hsum_nCon c))
  have hordG_valid : ∀ (c : Constraint A) (i : Fin m),
      (fun s ↦ ordG c i ⟨c.tuple s, tuple_mem_constraintVars c s⟩) ∈ B.rel c.rel := by
    intro c i
    by_contra hbad
    have h0 := sol.zero_invalid c (ordG c i) hbad
    have hpos : 0 < (Finset.univ.filter (fun j : Fin m ↦ ordG c j = ordG c i)).card :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
    rw [hordG_cnt c (ordG c i)] at hpos
    omega
  let bMat : ∀ (c : Constraint A), Fin (σ.arity c.rel) → Fin m → β :=
    fun c s i ↦ ordG c i ⟨c.tuple s, tuple_mem_constraintVars c s⟩
  let base₁ : ∀ c : Constraint A, Fin (σ.arity c.rel) → BlowUpCarrier α β m :=
    fun c s ↦ (c.tuple s, bracketY (bMat c s))
  let base₂ : ∀ c : Constraint A, Fin (σ.arity c.rel) → BlowUpCarrier α β m :=
    fun c s ↦ (c.tuple s, canonY (bMat c s))
  let X₁ : RelStructure σ (BlowUpCarrier α β m) :=
    { rel := fun R ↦
        ((Finset.univ : Finset (Constraint A)).filter (fun c ↦ c.rel = R)).biUnion fun c ↦
          (Finset.univ : Finset (Equiv.Perm (Fin m))).image fun τ ↦
            fun s : Fin (σ.arity R) ↦ xPerm (base₁ c (if h : c.rel = R then h.symm ▸ s else
              ⟨0, σ.arity_pos c.rel⟩)) τ }
  let X₂ : RelStructure σ (BlowUpCarrier α β m) :=
    { rel := fun R ↦
        ((Finset.univ : Finset (Constraint A)).filter (fun c ↦ c.rel = R)).biUnion fun c ↦
          (Finset.univ : Finset (Equiv.Perm (Fin m))).image fun τ ↦
            fun s : Fin (σ.arity R) ↦ xPerm (base₂ c (if h : c.rel = R then h.symm ▸ s else
              ⟨0, σ.arity_pos c.rel⟩)) τ }
  have hmem₁ : ∀ (R : σ.Rel) (t : Fin (σ.arity R) → BlowUpCarrier α β m),
      t ∈ X₁.rel R ↔ ∃ (c : Constraint A) (hR : c.rel = R) (τ : Equiv.Perm (Fin m)),
        t = fun s ↦ xPerm (base₁ c (hR.symm ▸ s)) τ := by
    intro R t
    simp only [X₁, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨c, hR, τ, rfl⟩
      exact ⟨c, hR, τ, funext fun s ↦ by simp [hR]⟩
    · rintro ⟨c, hR, τ, rfl⟩
      exact ⟨c, hR, τ, funext fun s ↦ by simp [hR]⟩
  have hmem₂ : ∀ (R : σ.Rel) (t : Fin (σ.arity R) → BlowUpCarrier α β m),
      t ∈ X₂.rel R ↔ ∃ (c : Constraint A) (hR : c.rel = R) (τ : Equiv.Perm (Fin m)),
        t = fun s ↦ xPerm (base₂ c (hR.symm ▸ s)) τ := by
    intro R t
    simp only [X₂, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨c, hR, τ, rfl⟩
      exact ⟨c, hR, τ, funext fun s ↦ by simp [hR]⟩
    · rintro ⟨c, hR, τ, rfl⟩
      exact ⟨c, hR, τ, funext fun s ↦ by simp [hR]⟩
  have hbMat_mult : ∀ (c : Constraint A) (s : Fin (σ.arity c.rel)) (b : β),
      tupMult (bMat c s) b = sol.nVar (c.tuple s) b := by
    intro c s b
    rw [sol.marginal c (c.tuple s) (tuple_mem_constraintVars c s) b]
    unfold tupMult bMat
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter
        (fun i : Fin m ↦ ordG c i ⟨c.tuple s, tuple_mem_constraintVars c s⟩ = b))
      (t := (Finset.univ : Finset (↥(constraintVars c) → β)).filter
        (fun g ↦ g ⟨c.tuple s, tuple_mem_constraintVars c s⟩ = b))
      (f := ordG c)
      (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [← hordG_cnt c g]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_filter.1 hg).2, h⟩⟩
  -- Claim 6: A → X₁
  have hClaim6 : IsHomomorphic A X₁ := by
    let cVar : α → Fin m → β := fun a ↦
      Classical.choose (exists_tuple_of_counts (sol.nVar a) (sol.sum_nVar a))
    have hcVar_mult : ∀ (a : α) (b : β), tupMult (cVar a) b = sol.nVar a b :=
      fun a ↦ Classical.choose_spec (exists_tuple_of_counts (sol.nVar a) (sol.sum_nVar a))
    refine isHomomorphic_iff.2 ⟨{
      toFun := fun a ↦ (a, bracketY (cVar a))
      map_rel := fun {R} {t} ht ↦ by
        let c : Constraint A := ⟨R, t, ht⟩
        refine (hmem₁ R _).2 ⟨c, rfl, 1, funext fun s ↦ ?_⟩
        rw [xPerm_one]
        dsimp only [base₁, Function.comp_apply, c]
        congr 1
        exact bracketY_congr (funext fun b ↦ (hcVar_mult (t s) b).trans (hbMat_mult c s b).symm)
    }⟩
  -- Claim 7: X₂ → B
  have hClaim7 : IsHomomorphic X₂ B := by
    refine isHomomorphic_iff.2 ⟨{
      toFun := fun x ↦ (x.2.1 ⟨0, hm⟩).1
      map_rel := fun {R} {t} ht ↦ by
        rcases (hmem₂ R t).1 ht with ⟨c, hR, τ, rfl⟩
        cases hR
        change (fun s ↦ ((yPerm (canonY (bMat c s)) τ).1 ⟨0, hm⟩).1) ∈ B.rel c.rel
        have heq : (fun s ↦ ((yPerm (canonY (bMat c s)) τ).1 ⟨0, hm⟩).1) =
            (fun s ↦ ordG c (τ ⟨0, hm⟩) ⟨c.tuple s, tuple_mem_constraintVars c s⟩) := rfl
        rw [heq]
        exact hordG_valid c (τ ⟨0, hm⟩)
    }⟩
  -- Claim 8: X₁ and X₂ have a common equitable partition
  have hClaim8 : HasCommonEquitablePartition X₁ X₂ := by
    let Prof := α × (β → Fin (m + 1))
    let pMap : BlowUpCarrier α β m → Prof := fun x ↦
      (x.1, fun b ↦ ⟨tupMult (projB x.2) b, Nat.lt_succ_of_le (by
        calc tupMult (projB x.2) b
            ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := Finset.card_fin m)⟩)
    have hpMap_eq : ∀ x₁ x₂ : BlowUpCarrier α β m,
        pMap x₁ = pMap x₂ ↔ ∃ τ : Equiv.Perm (Fin m), x₂ = xPerm x₁ τ := by
      intro x₁ x₂
      constructor
      · intro h
        have ha : x₁.1 = x₂.1 := congrArg (Prod.fst : Prof → α) h
        have hmult : tupMult (projB x₁.2) = tupMult (projB x₂.2) :=
          funext fun b ↦ congrArg Fin.val
            (congrFun (congrArg (Prod.snd : Prof → β → Fin (m + 1)) h) b)
        rcases (exists_perm_yType_iff x₁.2 x₂.2).2 hmult with ⟨τ, hτ⟩
        exact ⟨τ, Prod.ext ha.symm hτ⟩
      · rintro ⟨τ, rfl⟩
        refine Prod.ext rfl (funext fun b ↦ Fin.ext ?_)
        exact (tupMult_comp_perm (projB x₁.2) τ b).symm
    let eP := Fintype.equivFin Prof
    let eQ := Fintype.equivFin (Constraint A)
    let mkC₁ : Constraint A × Equiv.Perm (Fin m) → Constraint X₁ := fun p ↦
      ⟨p.1.rel, fun s ↦ xPerm (base₁ p.1 s) p.2, (hmem₁ p.1.rel _).2 ⟨p.1, rfl, p.2, rfl⟩⟩
    let mkC₂ : Constraint A × Equiv.Perm (Fin m) → Constraint X₂ := fun p ↦
      ⟨p.1.rel, fun s ↦ xPerm (base₂ p.1 s) p.2, (hmem₂ p.1.rel _).2 ⟨p.1, rfl, p.2, rfl⟩⟩
    have hmkC₁_inj : Function.Injective mkC₁ := by
      rintro ⟨c₁, τ₁⟩ ⟨c₂, τ₂⟩ heq
      have hR : c₁.rel = c₂.rel := congrArg (Constraint.rel (A := X₁)) heq
      cases c₁ with | mk R₁ t₁ m₁ =>
      cases c₂ with | mk R₂ t₂ m₂ =>
      dsimp only at hR; subst hR
      have ht' : (fun s ↦ xPerm (base₁ ⟨R₁, t₁, m₁⟩ s) τ₁) =
          (fun s ↦ xPerm (base₁ ⟨R₁, t₂, m₂⟩ s) τ₂) := eq_of_heq (Constraint.mk.inj heq).2
      have htu : t₁ = t₂ := funext fun s ↦ congrArg Prod.fst (congrFun ht' s)
      subst htu
      have hτ : τ₁ = τ₂ :=
        xPerm_injective (base₁ ⟨R₁, t₁, m₁⟩ ⟨0, σ.arity_pos R₁⟩) (congrFun ht' ⟨0, σ.arity_pos R₁⟩)
      rw [hτ]
    have hmkC₂_inj : Function.Injective mkC₂ := by
      rintro ⟨c₁, τ₁⟩ ⟨c₂, τ₂⟩ heq
      have hR : c₁.rel = c₂.rel := congrArg (Constraint.rel (A := X₂)) heq
      cases c₁ with | mk R₁ t₁ m₁ =>
      cases c₂ with | mk R₂ t₂ m₂ =>
      dsimp only at hR; subst hR
      have ht' : (fun s ↦ xPerm (base₂ ⟨R₁, t₁, m₁⟩ s) τ₁) =
          (fun s ↦ xPerm (base₂ ⟨R₁, t₂, m₂⟩ s) τ₂) := eq_of_heq (Constraint.mk.inj heq).2
      have htu : t₁ = t₂ := funext fun s ↦ congrArg Prod.fst (congrFun ht' s)
      subst htu
      have hτ : τ₁ = τ₂ :=
        xPerm_injective (base₂ ⟨R₁, t₁, m₁⟩ ⟨0, σ.arity_pos R₁⟩) (congrFun ht' ⟨0, σ.arity_pos R₁⟩)
      rw [hτ]
    have hmkC₁_surj : Function.Surjective mkC₁ := by
      rintro ⟨R, t, mt⟩
      rcases (hmem₁ R t).1 mt with ⟨c, hR, τ, rfl⟩
      cases hR; exact ⟨(c, τ), rfl⟩
    have hmkC₂_surj : Function.Surjective mkC₂ := by
      rintro ⟨R, t, mt⟩
      rcases (hmem₂ R t).1 mt with ⟨c, hR, τ, rfl⟩
      cases hR; exact ⟨(c, τ), rfl⟩
    let eqC₁ : Constraint A × Equiv.Perm (Fin m) ≃ Constraint X₁ :=
      Equiv.ofBijective mkC₁ ⟨hmkC₁_inj, hmkC₁_surj⟩
    let eqC₂ : Constraint A × Equiv.Perm (Fin m) ≃ Constraint X₂ :=
      Equiv.ofBijective mkC₂ ⟨hmkC₂_inj, hmkC₂_surj⟩
    have hbase_same_orbit : ∀ (c : Constraint A) (s : Fin (σ.arity c.rel)),
        pMap (base₁ c s) = pMap (base₂ c s) := by
      intro c s
      refine Prod.ext rfl (funext fun b ↦ Fin.ext ?_)
      dsimp only [pMap, base₁, base₂]
      rw [tupMult_projB_bracketY, projB_canonY]
    have hbase_eq_iff : ∀ (c : Constraint A) (s₁ s₂ : Fin (σ.arity c.rel)),
        base₁ c s₁ = base₁ c s₂ ↔ base₂ c s₁ = base₂ c s₂ := by
      intro c s₁ s₂
      constructor
      · intro h
        have ha : c.tuple s₁ = c.tuple s₂ := congrArg Prod.fst h
        have hb : bMat c s₁ = bMat c s₂ := funext fun i ↦ by
          dsimp only [bMat]; congr 1; exact Subtype.ext ha
        exact Prod.ext ha (congrArg canonY hb)
      · intro h
        have ha : c.tuple s₁ = c.tuple s₂ := congrArg Prod.fst h
        have hb : bMat c s₁ = bMat c s₂ := (canonY_eq_iff _ _).1 (congrArg Prod.snd h)
        exact Prod.ext ha (congrArg bracketY hb)
    have hbase_same_of_pMap : ∀ (c : Constraint A) (s₁ s₂ : Fin (σ.arity c.rel)),
        pMap (base₁ c s₁) = pMap (base₁ c s₂) → base₁ c s₁ = base₁ c s₂ := by
      intro c s₁ s₂ h
      have ha : c.tuple s₁ = c.tuple s₂ := congrArg Prod.fst h
      have hb : bMat c s₁ = bMat c s₂ := funext fun i ↦ by
        dsimp only [bMat]; congr 1; exact Subtype.ext ha
      exact Prod.ext ha (congrArg bracketY hb)
    let pA : BlowUpCarrier α β m → Fin (Fintype.card Prof) := fun x ↦ eP (pMap x)
    let q₁ : Constraint X₁ → Fin (Fintype.card (Constraint A)) := fun C ↦ eQ (eqC₁.symm C).1
    let q₂ : Constraint X₂ → Fin (Fintype.card (Constraint A)) := fun C ↦ eQ (eqC₂.symm C).1
    let cParam : Fin (Fintype.card Prof) → Fin (Fintype.card (Constraint A)) → Label σ → ℕ :=
      fun i j l ↦
        let c := eQ.symm j
        if hR : c.rel = l.rel then
          if hS : l.pos.Nonempty then
            if pMap (base₁ c (hR.symm ▸ hS.choose)) = eP.symm i ∧
                ∀ s : Fin (σ.arity c.rel),
                  base₁ c s = base₁ c (hR.symm ▸ hS.choose) ↔ (hR ▸ s) ∈ l.pos then
              1
            else 0
          else
            if ∃ s : Fin (σ.arity c.rel), pMap (base₁ c s) = eP.symm i then
              Fintype.card (Equiv.Perm (Fin m)) - 1
            else
              Fintype.card (Equiv.Perm (Fin m))
        else 0
    have hcount_base : ∀ (c : Constraint A)
        (bF : Fin (σ.arity c.rel) → BlowUpCarrier α β m)
        (horb : ∀ s, pMap (bF s) = pMap (base₁ c s))
        (hker : ∀ s₁ s₂, bF s₁ = bF s₂ ↔ base₁ c s₁ = base₁ c s₂)
        (i : Fin (Fintype.card Prof)) (l : Label σ),
        (∀ x : BlowUpCarrier α β m, pA x = i →
          Nat.card {τ : Equiv.Perm (Fin m) //
            ∃ hR : c.rel = l.rel,
              ∀ s : Fin (σ.arity c.rel), xPerm (bF s) τ = x ↔ (hR ▸ s) ∈ l.pos} =
            cParam i (eQ c) l) ∧
        (∀ τ : Equiv.Perm (Fin m),
          Nat.card {x : BlowUpCarrier α β m // pA x = i ∧
            ∃ hR : c.rel = l.rel,
              ∀ s : Fin (σ.arity c.rel), xPerm (bF s) τ = x ↔ (hR ▸ s) ∈ l.pos} =
            if ∃ x : BlowUpCarrier α β m, pA x = i then cParam i (eQ c) l else 0) := by
      intro c bF horb hker i l
      dsimp only [cParam]
      rw [Equiv.symm_apply_apply]
      constructor
      · intro x hx
        have hpx : pMap x = eP.symm i := (eP.eq_symm_apply).2 hx
        by_cases hR : c.rel = l.rel
        · conv_rhs => simp only [hR, dite_true]
          by_cases hS : l.pos.Nonempty
          · conv_rhs => simp only [hS, dite_true]
            let s₀ : Fin (σ.arity c.rel) := hR.symm ▸ hS.choose
            have hs₀_mem : (hR ▸ s₀) ∈ l.pos := by
              rw [cast_symm_cast_bu]; exact hS.choose_spec
            by_cases hcond : pMap (base₁ c s₀) = eP.symm i ∧
                ∀ s : Fin (σ.arity c.rel), base₁ c s = base₁ c s₀ ↔ (hR ▸ s) ∈ l.pos
            · have hcond' : pMap (base₁ c (hR.symm ▸ hS.choose)) = eP.symm i ∧
                  ∀ s : Fin (σ.arity c.rel),
                    base₁ c s = base₁ c (hR.symm ▸ hS.choose) ↔ (hR ▸ s) ∈ l.pos := hcond
              conv_rhs => rw [ite_eq_left_of_eq_true _ _ (eq_true hcond')]
              have hsame : pMap (bF s₀) = pMap x := (horb s₀).trans (hcond.1.trans hpx.symm)
              rcases (hpMap_eq (bF s₀) x).1 hsame with ⟨τ₀, hτ₀⟩
              have huniq : ∀ y : {τ : Equiv.Perm (Fin m) //
                  ∃ hR' : c.rel = l.rel,
                    ∀ s : Fin (σ.arity c.rel), xPerm (bF s) τ = x ↔ (hR' ▸ s) ∈ l.pos},
                  y = ⟨τ₀, hR, fun s ↦ by
                    rw [hτ₀]
                    constructor
                    · intro h
                      have hbf : bF s = bF s₀ := by
                        have h1 := congrArg (fun z ↦ xPerm z τ₀⁻¹) h
                        simp only [xPerm_mul, mul_inv_cancel, xPerm_one] at h1
                        exact h1
                      exact (hcond.2 s).1 ((hker s s₀).1 hbf)
                    · intro hs
                      rw [(hker s s₀).2 ((hcond.2 s).2 hs)]⟩ := by
                rintro ⟨τ, _, hall⟩
                apply Subtype.ext
                exact xPerm_injective (bF s₀) (((hall s₀).2 hs₀_mem).trans hτ₀)
              rw [Nat.card_congr
                { toFun := fun _ ↦ Unit.unit
                  invFun := fun _ ↦ ⟨τ₀, hR, fun s ↦ by
                    rw [hτ₀]
                    constructor
                    · intro h
                      have hbf : bF s = bF s₀ := by
                        have h1 := congrArg (fun z ↦ xPerm z τ₀⁻¹) h
                        simp only [xPerm_mul, mul_inv_cancel, xPerm_one] at h1
                        exact h1
                      exact (hcond.2 s).1 ((hker s s₀).1 hbf)
                    · intro hs
                      rw [(hker s s₀).2 ((hcond.2 s).2 hs)]⟩
                  left_inv := fun y ↦ (huniq y).symm
                  right_inv := fun _ ↦ rfl }]
              exact Nat.card_unique
            · have hcond' : ¬(pMap (base₁ c (hR.symm ▸ hS.choose)) = eP.symm i ∧
                  ∀ s : Fin (σ.arity c.rel),
                    base₁ c s = base₁ c (hR.symm ▸ hS.choose) ↔ (hR ▸ s) ∈ l.pos) := hcond
              conv_rhs => rw [ite_eq_right_of_eq_false _ _ (eq_false hcond')]
              refine natCard_zero_of_not fun ⟨τ, _, hall⟩ ↦ hcond ⟨?_, fun s ↦ ?_⟩
              · have h0 := (hall s₀).2 hs₀_mem
                have hpm : pMap (bF s₀) = pMap x := (hpMap_eq _ _).2 ⟨τ, h0.symm⟩
                exact (horb s₀).symm.trans (hpm.trans hpx)
              · rw [← hker s s₀]
                constructor
                · intro heq; exact (hall s).1 (heq ▸ (hall s₀).2 hs₀_mem)
                · intro hs
                  have h1 := (hall s).2 hs
                  have h2 := (hall s₀).2 hs₀_mem
                  have h3 := congrArg (fun z ↦ xPerm z τ⁻¹) (h1.trans h2.symm)
                  simp only [xPerm_mul, mul_inv_cancel, xPerm_one] at h3
                  exact h3
          · conv_rhs => simp only [hS, dite_false]
            have hEmpty : l.pos = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
            by_cases hex : ∃ s : Fin (σ.arity c.rel), pMap (base₁ c s) = eP.symm i
            · conv_rhs => rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
              rcases hex with ⟨s₀, hs₀⟩
              have hsame : pMap (bF s₀) = pMap x := (horb s₀).trans (hs₀.trans hpx.symm)
              rcases (hpMap_eq (bF s₀) x).1 hsame with ⟨τ₀, hτ₀⟩
              have hpred : ∀ τ : Equiv.Perm (Fin m),
                  (∃ hR' : c.rel = l.rel,
                    ∀ s : Fin (σ.arity c.rel), xPerm (bF s) τ = x ↔ (hR' ▸ s) ∈ l.pos) ↔
                  τ ≠ τ₀ := by
                intro τ
                constructor
                · rintro ⟨_, hall⟩ rfl
                  have hmem := (hall s₀).1 hτ₀.symm
                  rw [hEmpty] at hmem; exact Finset.notMem_empty _ hmem
                · intro hne
                  refine ⟨hR, fun s ↦ ?_⟩
                  rw [hEmpty]
                  refine ⟨fun heq ↦ ?_, fun h ↦ (Finset.notMem_empty _ h).elim⟩
                  have hpm : pMap (base₁ c s) = pMap (base₁ c s₀) := by
                    have h1 : pMap (bF s) = pMap x := (hpMap_eq _ _).2 ⟨τ, heq.symm⟩
                    exact (horb s).symm.trans (h1.trans (hpx.trans hs₀.symm))
                  have hbf : bF s = bF s₀ := (hker s s₀).2 (hbase_same_of_pMap c s s₀ hpm)
                  rw [hbf] at heq
                  exact (hne (xPerm_injective (bF s₀) (heq.trans hτ₀))).elim
              rw [Nat.card_congr (Equiv.subtypeEquivRight hpred), Nat.card_eq_fintype_card,
                Fintype.card_subtype_compl, Fintype.card_subtype_eq]
            · conv_rhs => rw [ite_eq_right_of_eq_false _ _ (eq_false hex)]
              rw [Nat.card_congr
                { toFun := Subtype.val
                  invFun := fun τ ↦ ⟨τ, hR, fun s ↦ by
                    rw [hEmpty]
                    refine ⟨fun heq ↦ ?_, fun h ↦ (Finset.notMem_empty _ h).elim⟩
                    have h1 : pMap (bF s) = pMap x := (hpMap_eq _ _).2 ⟨τ, heq.symm⟩
                    exact (hex ⟨s, (horb s).symm.trans (h1.trans hpx)⟩).elim⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }, Nat.card_eq_fintype_card]
        · conv_rhs => simp only [hR, dite_false]
          exact natCard_zero_of_not fun ⟨_, hR', _⟩ ↦ hR hR'
      · intro τ
        by_cases hnon : ∃ x : BlowUpCarrier α β m, pA x = i
        · conv_rhs => rw [ite_eq_left_of_eq_true _ _ (eq_true hnon)]
          rcases hnon with ⟨x₀, hx₀⟩
          have hpx₀ : pMap x₀ = eP.symm i := (eP.eq_symm_apply).2 hx₀
          let eO : Equiv.Perm (Fin m) ≃ {x : BlowUpCarrier α β m // pA x = i} :=
            { toFun := fun ρ ↦ ⟨xPerm x₀ ρ, by
                dsimp only [pA]
                rw [← (hpMap_eq x₀ (xPerm x₀ ρ)).2 ⟨ρ, rfl⟩]; exact hx₀⟩
              invFun := fun x ↦ Classical.choose ((hpMap_eq x₀ x.1).1
                (hpx₀.trans ((eP.eq_symm_apply).2 x.2).symm))
              left_inv := fun ρ ↦ xPerm_injective x₀
                (Classical.choose_spec ((hpMap_eq x₀ (xPerm x₀ ρ)).1
                  (hpx₀.trans ((eP.eq_symm_apply).2 (by
                    change eP (pMap (xPerm x₀ ρ)) = i
                    rw [← (hpMap_eq x₀ (xPerm x₀ ρ)).2 ⟨ρ, rfl⟩]; exact hx₀)).symm))).symm
              right_inv := fun x ↦ Subtype.ext
                (Classical.choose_spec ((hpMap_eq x₀ x.1).1
                  (hpx₀.trans ((eP.eq_symm_apply).2 x.2).symm))).symm }
          by_cases hR : c.rel = l.rel
          · conv_rhs => simp only [hR, dite_true]
            by_cases hS : l.pos.Nonempty
            · conv_rhs => simp only [hS, dite_true]
              let s₀ : Fin (σ.arity c.rel) := hR.symm ▸ hS.choose
              have hs₀_mem : (hR ▸ s₀) ∈ l.pos := by
                rw [cast_symm_cast_bu]; exact hS.choose_spec
              by_cases hcond : pMap (base₁ c s₀) = eP.symm i ∧
                  ∀ s : Fin (σ.arity c.rel), base₁ c s = base₁ c s₀ ↔ (hR ▸ s) ∈ l.pos
              · have hcond' : pMap (base₁ c (hR.symm ▸ hS.choose)) = eP.symm i ∧
                    ∀ s : Fin (σ.arity c.rel),
                      base₁ c s = base₁ c (hR.symm ▸ hS.choose) ↔ (hR ▸ s) ∈ l.pos := hcond
                conv_rhs => rw [ite_eq_left_of_eq_true _ _ (eq_true hcond')]
                have hx1 : pA (xPerm (bF s₀) τ) = i := by
                  dsimp only [pA]
                  rw [← (hpMap_eq (bF s₀) (xPerm (bF s₀) τ)).2 ⟨τ, rfl⟩, horb s₀, hcond.1]
                  exact eP.apply_symm_apply i
                have hgood : ∀ s : Fin (σ.arity c.rel),
                    xPerm (bF s) τ = xPerm (bF s₀) τ ↔ (hR ▸ s) ∈ l.pos := fun s ↦ by
                  constructor
                  · intro h
                    have hbf : bF s = bF s₀ := by
                      have h1 := congrArg (fun z ↦ xPerm z τ⁻¹) h
                      simp only [xPerm_mul, mul_inv_cancel, xPerm_one] at h1
                      exact h1
                    exact (hcond.2 s).1 ((hker s s₀).1 hbf)
                  · intro hs
                    rw [(hker s s₀).2 ((hcond.2 s).2 hs)]
                rw [Nat.card_congr
                  { toFun := fun _ ↦ Unit.unit
                    invFun := fun _ ↦ ⟨xPerm (bF s₀) τ, hx1, hR, hgood⟩
                    left_inv := fun ⟨x, _, _, hall⟩ ↦ Subtype.ext ((hall s₀).2 hs₀_mem)
                    right_inv := fun _ ↦ rfl }]
                exact Nat.card_unique
              · have hcond' : ¬(pMap (base₁ c (hR.symm ▸ hS.choose)) = eP.symm i ∧
                    ∀ s : Fin (σ.arity c.rel),
                      base₁ c s = base₁ c (hR.symm ▸ hS.choose) ↔ (hR ▸ s) ∈ l.pos) := hcond
                conv_rhs => rw [ite_eq_right_of_eq_false _ _ (eq_false hcond')]
                refine natCard_zero_of_not fun ⟨x, hx, _, hall⟩ ↦ hcond ⟨?_, fun s ↦ ?_⟩
                · have h0 := (hall s₀).2 hs₀_mem
                  have hpm : pMap (bF s₀) = pMap x := (hpMap_eq _ _).2 ⟨τ, h0.symm⟩
                  exact (horb s₀).symm.trans (hpm.trans ((eP.eq_symm_apply).2 hx))
                · rw [← hker s s₀]
                  constructor
                  · intro heq; exact (hall s).1 (heq ▸ (hall s₀).2 hs₀_mem)
                  · intro hs
                    have h1 := (hall s).2 hs
                    have h2 := (hall s₀).2 hs₀_mem
                    have h3 := congrArg (fun z ↦ xPerm z τ⁻¹) (h1.trans h2.symm)
                    simp only [xPerm_mul, mul_inv_cancel, xPerm_one] at h3
                    exact h3
            · conv_rhs => simp only [hS, dite_false]
              have hEmpty : l.pos = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
              by_cases hex : ∃ s : Fin (σ.arity c.rel), pMap (base₁ c s) = eP.symm i
              · conv_rhs => rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
                rcases hex with ⟨s₀, hs₀⟩
                let x_bad : {x : BlowUpCarrier α β m // pA x = i} :=
                  ⟨xPerm (bF s₀) τ, by
                    dsimp only [pA]
                    rw [← (hpMap_eq (bF s₀) (xPerm (bF s₀) τ)).2 ⟨τ, rfl⟩, horb s₀, hs₀]
                    exact eP.apply_symm_apply i⟩
                have hcard_eq : Nat.card {x : BlowUpCarrier α β m // pA x = i ∧
                    ∃ hR' : c.rel = l.rel,
                      ∀ s : Fin (σ.arity c.rel), xPerm (bF s) τ = x ↔ (hR' ▸ s) ∈ l.pos} =
                    Nat.card {y : {x : BlowUpCarrier α β m // pA x = i} // y ≠ x_bad} :=
                  Nat.card_congr
                    { toFun := fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, fun heq ↦ by
                        rcases h with ⟨_, hall⟩
                        have hmem := (hall s₀).1 (congrArg Subtype.val heq).symm
                        rw [hEmpty] at hmem; exact Finset.notMem_empty _ hmem⟩
                      invFun := fun ⟨⟨x, hx⟩, hne⟩ ↦ ⟨x, hx, hR, fun s ↦ by
                        rw [hEmpty]
                        refine ⟨fun heq ↦ ?_, fun h ↦ (Finset.notMem_empty _ h).elim⟩
                        have hpm : pMap (base₁ c s) = pMap (base₁ c s₀) := by
                          have h1 : pMap (bF s) = pMap x := (hpMap_eq _ _).2 ⟨τ, heq.symm⟩
                          exact (horb s).symm.trans (h1.trans
                            (((eP.eq_symm_apply).2 hx).trans hs₀.symm))
                        have hbf : bF s = bF s₀ := (hker s s₀).2 (hbase_same_of_pMap c s s₀ hpm)
                        exact (hne (Subtype.ext (heq.symm.trans (hbf ▸ rfl)))).elim⟩
                      left_inv := fun _ ↦ rfl
                      right_inv := fun _ ↦ rfl }
                have hcard_perm :
                    Nat.card {y : {x : BlowUpCarrier α β m // pA x = i} // y ≠ x_bad} =
                    Nat.card {ρ : Equiv.Perm (Fin m) // ρ ≠ eO.symm x_bad} :=
                  Nat.card_congr
                    { toFun := fun ⟨y, hy⟩ ↦ ⟨eO.symm y, fun h ↦ hy (eO.symm.injective h)⟩
                      invFun := fun ⟨ρ, hρ⟩ ↦ ⟨eO ρ, fun h ↦ hρ (by rw [← h, eO.symm_apply_apply])⟩
                      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eO.apply_symm_apply y)
                      right_inv := fun ⟨ρ, _⟩ ↦ Subtype.ext (eO.symm_apply_apply ρ) }
                rw [hcard_eq, hcard_perm, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
                  Fintype.card_subtype_eq]
              · conv_rhs => rw [ite_eq_right_of_eq_false _ _ (eq_false hex)]
                have hcard_eq : Nat.card {x : BlowUpCarrier α β m // pA x = i ∧
                    ∃ hR' : c.rel = l.rel,
                      ∀ s : Fin (σ.arity c.rel), xPerm (bF s) τ = x ↔ (hR' ▸ s) ∈ l.pos} =
                    Nat.card {x : BlowUpCarrier α β m // pA x = i} :=
                  Nat.card_congr
                    { toFun := fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩
                      invFun := fun ⟨x, hx⟩ ↦ ⟨x, hx, hR, fun s ↦ by
                        rw [hEmpty]
                        refine ⟨fun heq ↦ ?_, fun h ↦ (Finset.notMem_empty _ h).elim⟩
                        have h1 : pMap (bF s) = pMap x := (hpMap_eq _ _).2 ⟨τ, heq.symm⟩
                        exact (hex ⟨s, (horb s).symm.trans
                          (h1.trans ((eP.eq_symm_apply).2 hx))⟩).elim⟩
                      left_inv := fun _ ↦ rfl
                      right_inv := fun _ ↦ rfl }
                rw [hcard_eq, Nat.card_congr eO.symm, Nat.card_eq_fintype_card]
          · conv_rhs => simp only [hR, dite_false]
            exact natCard_zero_of_not fun ⟨_, _, hR', _⟩ ↦ hR hR'
        · conv_rhs => rw [ite_eq_right_of_eq_false _ _ (eq_false hnon)]
          exact natCard_zero_of_not fun ⟨x, hx, _⟩ ↦ hnon ⟨x, hx⟩
    refine hasCommonEquitablePartition_iff.2 ⟨Fintype.card Prof, Fintype.card (Constraint A),
      pA, pA, q₁, q₂, cParam,
      fun j i l ↦ if ∃ x : BlowUpCarrier α β m, pA x = i then cParam i j l else 0,
      fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Nat.card_congr
        { toFun := fun ⟨C, hC⟩ ↦ ⟨eqC₂ (eqC₁.symm C), by
            dsimp only [q₁, q₂] at hC ⊢; simpa using hC⟩
          invFun := fun ⟨C, hC⟩ ↦ ⟨eqC₁ (eqC₂.symm C), by
            dsimp only [q₁, q₂] at hC ⊢; simpa using hC⟩
          left_inv := fun ⟨C, _⟩ ↦ Subtype.ext (by simp)
          right_inv := fun ⟨C, _⟩ ↦ Subtype.ext (by simp) }
    · intro i x j l hx
      let c := eQ.symm j
      have hj : j = eQ c := (eQ.apply_symm_apply j).symm
      rw [hj, ← (hcount_base c (base₁ c) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) i l).1 x hx]
      refine Nat.card_congr
        { toFun := fun ⟨C, hq, hlab⟩ ↦ ⟨(eqC₁.symm C).2, by
            have hc_eq : (eqC₁.symm C).1 = c := eQ.injective hq
            have hC_eq : C = mkC₁ (c, (eqC₁.symm C).2) := by
              conv_lhs => rw [← eqC₁.apply_symm_apply C]
              exact congrArg mkC₁ (Prod.ext hc_eq rfl)
            rw [hC_eq, hasLabel_iff] at hlab; exact hlab⟩
          invFun := fun ⟨τ, hlab⟩ ↦ ⟨mkC₁ (c, τ), by
            dsimp only [q₁]; change eQ (eqC₁.symm (eqC₁ (c, τ))).1 = eQ c; simp,
            hasLabel_iff.2 hlab⟩
          left_inv := fun ⟨C, hq, _⟩ ↦ Subtype.ext (by
            dsimp only
            have hc_eq : (eqC₁.symm C).1 = c := eQ.injective hq
            conv_rhs => rw [← eqC₁.apply_symm_apply C]
            exact congrArg mkC₁ (Prod.ext hc_eq.symm rfl))
          right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by
            change (eqC₁.symm (eqC₁ (c, τ))).2 = τ; simp) }
    · intro i x j l hx
      let c := eQ.symm j
      have hj : j = eQ c := (eQ.apply_symm_apply j).symm
      rw [hj, ← (hcount_base c (base₂ c) (fun s ↦ (hbase_same_orbit c s).symm)
        (fun s₁ s₂ ↦ (hbase_eq_iff c s₁ s₂).symm) i l).1 x hx]
      refine Nat.card_congr
        { toFun := fun ⟨C, hq, hlab⟩ ↦ ⟨(eqC₂.symm C).2, by
            have hc_eq : (eqC₂.symm C).1 = c := eQ.injective hq
            have hC_eq : C = mkC₂ (c, (eqC₂.symm C).2) := by
              conv_lhs => rw [← eqC₂.apply_symm_apply C]
              exact congrArg mkC₂ (Prod.ext hc_eq rfl)
            rw [hC_eq, hasLabel_iff] at hlab; exact hlab⟩
          invFun := fun ⟨τ, hlab⟩ ↦ ⟨mkC₂ (c, τ), by
            dsimp only [q₂]; change eQ (eqC₂.symm (eqC₂ (c, τ))).1 = eQ c; simp,
            hasLabel_iff.2 hlab⟩
          left_inv := fun ⟨C, hq, _⟩ ↦ Subtype.ext (by
            dsimp only
            have hc_eq : (eqC₂.symm C).1 = c := eQ.injective hq
            conv_rhs => rw [← eqC₂.apply_symm_apply C]
            exact congrArg mkC₂ (Prod.ext hc_eq.symm rfl))
          right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by
            change (eqC₂.symm (eqC₂ (c, τ))).2 = τ; simp) }
    · intro j C i l hq
      let c := eQ.symm j
      have hj : j = eQ c := (eQ.apply_symm_apply j).symm
      have hc_eq : (eqC₁.symm C).1 = c := eQ.injective (hq.trans hj)
      have hC_eq : C = mkC₁ (c, (eqC₁.symm C).2) := by
        conv_lhs => rw [← eqC₁.apply_symm_apply C]
        exact congrArg mkC₁ (Prod.ext hc_eq rfl)
      rw [hj, hC_eq]
      simpa only [hasLabel_iff] using
        (hcount_base c (base₁ c) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) i l).2 (eqC₁.symm C).2
    · intro j C i l hq
      let c := eQ.symm j
      have hj : j = eQ c := (eQ.apply_symm_apply j).symm
      have hc_eq : (eqC₂.symm C).1 = c := eQ.injective (hq.trans hj)
      have hC_eq : C = mkC₂ (c, (eqC₂.symm C).2) := by
        conv_lhs => rw [← eqC₂.apply_symm_apply C]
        exact congrArg mkC₂ (Prod.ext hc_eq rfl)
      rw [hj, hC_eq]
      simpa only [hasLabel_iff] using
        (hcount_base c (base₂ c) (fun s ↦ (hbase_same_orbit c s).symm)
          (fun s₁ s₂ ↦ (hbase_eq_iff c s₁ s₂).symm) i l).2 (eqC₂.symm C).2
  exact ⟨X₁, X₂, hClaim6, hClaim8, hClaim7⟩

end Papers.lipics_mfcs_2021_27
