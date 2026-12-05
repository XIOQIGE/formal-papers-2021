module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Mathlib.Data.Fintype.Quotient

/-!
# Cyclic Permutations and Cyclic Pinnacle Sets

Cyclic permutations modulo index rotation and their 1-based cyclic pinnacle sets under standard
Lean axioms:

- Cyclic shifts `cyclicShift` and `cyclicShiftPerm`, the rotation equivalence relation
  `CyclicShiftRel`, and the quotient `CyclicPerm m`.
- Canonical rotational gauge equivalence `CyclicPerm.equivPermInit` between `CyclicPerm (n + 1)`
  and `Equiv.Perm (Fin n)` fixing the maximum value at the final index, yielding
  `Fintype.card (CyclicPerm (n + 1)) = n.factorial`.
- Cyclic predecessor/successor indices `cyclicPrev` and `cyclicNext`, cyclic peak positions
  `IsCyclicPeakAt`, and cyclic pinnacle sets `cyclicPinnacleSet`.

## Main declarations

- `Papers.arxiv_2105_10388.CyclicShiftRel`, `Papers.arxiv_2105_10388.cyclicPermSetoid`,
  `Papers.arxiv_2105_10388.CyclicPerm`, `Papers.arxiv_2105_10388.CyclicPerm.mk`,
  `Papers.arxiv_2105_10388.extendPermLast`, `Papers.arxiv_2105_10388.CyclicPerm.equivPermInit`,
  `Papers.arxiv_2105_10388.card_cyclicPerm`.
- `Papers.arxiv_2105_10388.cyclicPrev`, `Papers.arxiv_2105_10388.cyclicNext`,
  `Papers.arxiv_2105_10388.IsCyclicPeakAt`, `Papers.arxiv_2105_10388.cyclicPinnacleSet`,
  `Papers.arxiv_2105_10388.max_mem_cyclicPinnacleSet`,
  `Papers.arxiv_2105_10388.cyclicPinnacleSet_equivPermInit_symm`.

## Source correspondence

`main.tex` (``):
- Cyclic permutations `[\mathfrak{S}_m]` and cyclic pinnacle sets `\mathrm{Pin}[\pi]`
  (Section 4, lines 1049–1084, ``): `CyclicPerm`, `CyclicPerm.equivPermInit`,
  `card_cyclicPerm`, `cyclicPinnacleSet`, `max_mem_cyclicPinnacleSet`,
  `cyclicPinnacleSet_one_fin_two`, `cyclicPinnacleSet_perm1324`, and
  `cyclicPinnacleSet_equivPermInit_symm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

section CyclicPerm

/-- Cyclic index shift `(i + k) mod m` on `Fin m`. -/
def cyclicShift {m : ℕ} (k : ℕ) (i : Fin m) : Fin m :=
  ⟨(i.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp, grind =]
theorem val_cyclicShift {m : ℕ} (k : ℕ) (i : Fin m) :
    (cyclicShift k i).val = (i.val + k) % m := rfl

@[simp, grind =]
theorem cyclicShift_zero {m : ℕ} (i : Fin m) : cyclicShift 0 i = i :=
  Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

/-- Composing two cyclic index shifts adds their shift amounts. -/
theorem cyclicShift_cyclicShift {m : ℕ} (k₁ k₂ : ℕ) (i : Fin m) :
    cyclicShift k₁ (cyclicShift k₂ i) = cyclicShift (k₂ + k₁) i := by
  ext
  simp [Nat.add_assoc]

/-- The permutation of `Fin m` given by cyclic shift `i ↦ (i + k) mod m`. -/
def cyclicShiftPerm {m : ℕ} (k : ℕ) : Equiv.Perm (Fin m) where
  toFun := cyclicShift k
  invFun := cyclicShift (m - k % m)
  left_inv i := by
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    have hk : k % m ≤ m := Nat.le_of_lt (Nat.mod_lt k hm)
    ext
    simp only [val_cyclicShift]
    rw [Nat.add_mod i.val k m, Nat.mod_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.add_assoc,
      Nat.add_sub_of_le hk, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    have hk : k % m ≤ m := Nat.le_of_lt (Nat.mod_lt k hm)
    ext
    simp only [val_cyclicShift]
    rw [Nat.mod_add_mod, Nat.add_mod (i.val + (m - k % m)) k m, Nat.mod_add_mod, Nat.add_assoc,
      Nat.sub_add_cancel hk, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp, grind =]
theorem cyclicShiftPerm_apply {m : ℕ} (k : ℕ) (i : Fin m) :
    cyclicShiftPerm k i = cyclicShift k i := rfl

/-- Cyclic shift equivalence on `Equiv.Perm (Fin m)`: `ρ` is obtained from `π` by rotating
positions by some shift `k : ℕ`. -/
def CyclicShiftRel {m : ℕ} (π ρ : Equiv.Perm (Fin m)) : Prop :=
  ∃ k : ℕ, ∀ i : Fin m,
    ρ i = π ⟨(i.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem cyclicShiftRel_def {m : ℕ} (π ρ : Equiv.Perm (Fin m)) :
    CyclicShiftRel π ρ ↔
      ∃ k : ℕ, ∀ i : Fin m,
        ρ i = π ⟨(i.val + k) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := Iff.rfl

theorem cyclicShiftRel_iff_exists_perm {m : ℕ} (π ρ : Equiv.Perm (Fin m)) :
    CyclicShiftRel π ρ ↔ ∃ k : ℕ, ρ = π * cyclicShiftPerm k := by
  rw [cyclicShiftRel_def]
  exact exists_congr fun k ↦ ⟨fun h ↦ Equiv.ext h, fun h i ↦ congr($h i)⟩

/-- Computable decidability of `CyclicShiftRel` by checking shifts `k < m`. -/
instance instDecidableRelCyclicShiftRel (m : ℕ) : DecidableRel (CyclicShiftRel (m := m)) :=
  fun π ρ ↦
    if hm : 0 < m then
      decidable_of_iff
        (∃ k ∈ Finset.range m, ∀ i : Fin m, ρ i = π (cyclicShift k i))
        ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦
          ⟨k % m, Finset.mem_range.mpr (Nat.mod_lt k hm), fun i ↦ by
            rw [hk i]
            congr 1
            ext
            simp [Nat.add_mod]⟩⟩
    else
      isTrue ⟨0, fun i ↦ absurd (Nat.zero_lt_of_lt i.isLt) hm⟩

@[refl]
theorem CyclicShiftRel.refl {m : ℕ} (π : Equiv.Perm (Fin m)) : CyclicShiftRel π π :=
  ⟨0, fun i ↦ by simp [Nat.mod_eq_of_lt i.isLt]⟩

@[symm]
theorem CyclicShiftRel.symm {m : ℕ} {π ρ : Equiv.Perm (Fin m)} (h : CyclicShiftRel π ρ) :
    CyclicShiftRel ρ π := by
  rw [cyclicShiftRel_iff_exists_perm] at h ⊢
  rcases h with ⟨k, rfl⟩
  refine ⟨m - k % m, Equiv.ext fun i ↦ ?_⟩
  simp only [Equiv.Perm.mul_apply, cyclicShiftPerm_apply]
  congr 1
  exact ((cyclicShiftPerm k).right_inv i).symm

@[trans]
theorem CyclicShiftRel.trans {m : ℕ} {π ρ σ : Equiv.Perm (Fin m)}
    (h₁ : CyclicShiftRel π ρ) (h₂ : CyclicShiftRel ρ σ) : CyclicShiftRel π σ := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  exact ⟨k₂ + k₁, fun i ↦ (hk₂ i).trans ((hk₁ (cyclicShift k₂ i)).trans
    (congrArg π (cyclicShift_cyclicShift k₁ k₂ i)))⟩

/-- The setoid on `Equiv.Perm (Fin m)` identifying permutations related by cyclic rotation. -/
def cyclicPermSetoid (m : ℕ) : Setoid (Equiv.Perm (Fin m)) where
  r := CyclicShiftRel
  iseqv := ⟨CyclicShiftRel.refl, CyclicShiftRel.symm, CyclicShiftRel.trans⟩

@[simp, grind =]
theorem cyclicPermSetoid_rel_iff {m : ℕ} (π ρ : Equiv.Perm (Fin m)) :
    (cyclicPermSetoid m).r π ρ ↔ CyclicShiftRel π ρ := Iff.rfl

/-- Cyclic permutations of size `m`, defined as the quotient of `Equiv.Perm (Fin m)` modulo
cyclic rotation. -/
def CyclicPerm (m : ℕ) : Type := Quotient (cyclicPermSetoid m)

/-- Computable `Fintype` instance on `CyclicPerm m`. -/
instance instFintypeCyclicPerm (m : ℕ) : Fintype (CyclicPerm m) :=
  @Quotient.fintype _ _ (cyclicPermSetoid m) (instDecidableRelCyclicShiftRel m)

/-- Computable `DecidableEq` instance on `CyclicPerm m`. -/
instance instDecidableEqCyclicPerm (m : ℕ) : DecidableEq (CyclicPerm m) :=
  @Quotient.decidableEq _ (cyclicPermSetoid m) (instDecidableRelCyclicShiftRel m)

/-- The cyclic permutation `[π]` represented by a linear permutation `π : Equiv.Perm (Fin m)`. -/
def CyclicPerm.mk {m : ℕ} (π : Equiv.Perm (Fin m)) : CyclicPerm m :=
  Quotient.mk (cyclicPermSetoid m) π

@[simp, grind =]
theorem CyclicPerm.mk_eq_mk_iff {m : ℕ} {π ρ : Equiv.Perm (Fin m)} :
    CyclicPerm.mk π = CyclicPerm.mk ρ ↔ CyclicShiftRel π ρ := Quotient.eq

/-- Induction principle for `CyclicPerm m`. -/
theorem CyclicPerm.ind {m : ℕ} {P : CyclicPerm m → Prop}
    (h : ∀ π : Equiv.Perm (Fin m), P (CyclicPerm.mk π)) (c : CyclicPerm m) : P c :=
  Quotient.ind h c

/-- Lift a rotation-invariant function on `Equiv.Perm (Fin m)` to `CyclicPerm m`. -/
def CyclicPerm.lift {m : ℕ} {α : Sort*} (f : Equiv.Perm (Fin m) → α)
    (hf : ∀ π ρ : Equiv.Perm (Fin m), CyclicShiftRel π ρ → f π = f ρ) : CyclicPerm m → α :=
  Quotient.lift f hf

@[simp, grind =]
theorem CyclicPerm.lift_mk {m : ℕ} {α : Sort*} (f : Equiv.Perm (Fin m) → α)
    (hf : ∀ π ρ : Equiv.Perm (Fin m), CyclicShiftRel π ρ → f π = f ρ)
    (π : Equiv.Perm (Fin m)) :
    CyclicPerm.lift f hf (CyclicPerm.mk π) = f π := rfl

/-- Extend `π : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` by fixing `Fin.last n` at
the final position `Fin.last n`. -/
def extendPermLast {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (π.symm i).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun i ↦ by simp)

@[simp, grind =]
theorem extendPermLast_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermLast π i.castSucc = (π i).castSucc := by simp [extendPermLast]

@[simp, grind =]
theorem extendPermLast_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    extendPermLast π (Fin.last n) = Fin.last n := by simp [extendPermLast]

@[simp, grind =]
theorem extendPermLast_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (extendPermLast π).symm = extendPermLast π.symm := rfl

/-- Restrict `σ : Equiv.Perm (Fin (n + 1))` fixing `Fin.last n` to `Equiv.Perm (Fin n)`. -/
def restrictPermLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : σ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun i := (σ i.castSucc).castPred fun h ↦
    Fin.castSucc_ne_last i (σ.injective (h.trans hσ.symm))
  invFun i := (σ.symm i.castSucc).castPred fun h ↦
    Fin.castSucc_ne_last i (σ.symm.injective (h.trans (σ.symm_apply_eq.mpr hσ.symm).symm))
  left_inv i := by simp
  right_inv i := by simp

private lemma extendPermLast_restrictPermLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : σ (Fin.last n) = Fin.last n) :
    extendPermLast (restrictPermLast σ hσ) = σ := by
  ext j
  refine Fin.lastCases (by simp [hσ]) (fun i ↦ by simp [restrictPermLast]) j

/-- Rotate `σ : Equiv.Perm (Fin (n + 1))` so that `Fin.last n` sits at `Fin.last n`, and restrict
to `Equiv.Perm (Fin n)`. -/
def normalizePermLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  let k := (σ.symm (Fin.last n)).val + 1
  have hlast : (σ * cyclicShiftPerm k : Equiv.Perm (Fin (n + 1))) (Fin.last n) = Fin.last n := by
    have hk : cyclicShift k (Fin.last n) = σ.symm (Fin.last n) := by
      ext
      simp only [val_cyclicShift, Fin.val_last]
      have hlt : (σ.symm (Fin.last n)).val < n + 1 := (σ.symm (Fin.last n)).isLt
      have heq : n + ((σ.symm (Fin.last n)).val + 1) = (σ.symm (Fin.last n)).val + (n + 1) := by
        omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    simp [Equiv.Perm.mul_apply, hk]
  restrictPermLast (σ * cyclicShiftPerm k) hlast

/-- `normalizePermLast` is invariant under `CyclicShiftRel`. -/
theorem normalizePermLast_eq_of_rel {n : ℕ} (π ρ : Equiv.Perm (Fin (n + 1)))
    (h : CyclicShiftRel π ρ) : normalizePermLast π = normalizePermLast ρ := by
  let k₁ := (π.symm (Fin.last n)).val + 1
  let k₂ := (ρ.symm (Fin.last n)).val + 1
  have h₁ : extendPermLast (normalizePermLast π) = π * cyclicShiftPerm k₁ := by
    dsimp only [normalizePermLast]; exact extendPermLast_restrictPermLast _ _
  have h₂ : extendPermLast (normalizePermLast ρ) = ρ * cyclicShiftPerm k₂ := by
    dsimp only [normalizePermLast]; exact extendPermLast_restrictPermLast _ _
  have hrel : CyclicShiftRel (extendPermLast (normalizePermLast π))
      (extendPermLast (normalizePermLast ρ)) := by
    rw [h₁, h₂]
    exact (CyclicShiftRel.symm ⟨k₁, fun _ ↦ rfl⟩).trans (h.trans ⟨k₂, fun _ ↦ rfl⟩)
  rcases (cyclicShiftRel_iff_exists_perm _ _).mp hrel with ⟨k, hk⟩
  have hlast := congr($hk (Fin.last n))
  simp only [extendPermLast_last, Equiv.Perm.mul_apply, cyclicShiftPerm_apply] at hlast
  have hklast : cyclicShift k (Fin.last n) = Fin.last n :=
    (extendPermLast (normalizePermLast π)).injective
      (hlast.symm.trans (extendPermLast_last (normalizePermLast π)).symm)
  have hkmod : k % (n + 1) = 0 := by
    have hv : (n + k) % (n + 1) = n := congrArg Fin.val hklast
    have hadd : (n + k % (n + 1)) % (n + 1) = n := by
      rwa [Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self n)] at hv
    have hlt : k % (n + 1) < n + 1 := Nat.mod_lt k (Nat.succ_pos n)
    by_contra hne
    have hge : n + 1 ≤ n + k % (n + 1) := by omega
    have hsub : n + k % (n + 1) - (n + 1) < n + 1 := by omega
    have hm : (n + k % (n + 1)) % (n + 1) = n + k % (n + 1) - (n + 1) := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    omega
  have hid : cyclicShiftPerm (m := n + 1) k = 1 := by
    ext i; simp [cyclicShiftPerm, cyclicShift, Nat.add_mod, hkmod, Nat.mod_eq_of_lt i.isLt]
  rw [hid, mul_one] at hk
  refine Equiv.ext fun i ↦ ?_
  exact Fin.castSucc_inj.mp (by simpa using congr($hk.symm i.castSucc))

/-- Canonical bijection between `CyclicPerm (n + 1)` and `Equiv.Perm (Fin n)` obtained by rotating
each cyclic permutation so that `Fin.last n` sits at the final position `Fin.last n`. -/
def CyclicPerm.equivPermInit (n : ℕ) : CyclicPerm (n + 1) ≃ Equiv.Perm (Fin n) where
  toFun := CyclicPerm.lift normalizePermLast normalizePermLast_eq_of_rel
  invFun π := CyclicPerm.mk (extendPermLast π)
  left_inv := CyclicPerm.ind fun σ ↦ by
    simp only [CyclicPerm.lift_mk, CyclicPerm.mk_eq_mk_iff]
    apply CyclicShiftRel.symm
    rw [cyclicShiftRel_iff_exists_perm]
    refine ⟨(σ.symm (Fin.last n)).val + 1, ?_⟩
    dsimp only [normalizePermLast]
    exact extendPermLast_restrictPermLast _ _
  right_inv π := by
    simp only [CyclicPerm.lift_mk]
    have hk : (extendPermLast π).symm (Fin.last n) = Fin.last n := by simp
    refine Equiv.ext fun i ↦ ?_
    simp only [normalizePermLast, hk, Fin.val_last, restrictPermLast, Equiv.coe_fn_mk]
    have hshift : cyclicShift (n + 1) i.castSucc = i.castSucc := by
      ext; simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt)]
    apply Fin.castSucc_inj.mp
    simp [hshift]

@[simp, grind =]
theorem CyclicPerm.equivPermInit_symm_apply (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (CyclicPerm.equivPermInit n).symm π = CyclicPerm.mk (extendPermLast π) := rfl

@[simp, grind =]
theorem CyclicPerm.equivPermInit_mk_extendPermLast (n : ℕ) (π : Equiv.Perm (Fin n)) :
    CyclicPerm.equivPermInit n (CyclicPerm.mk (extendPermLast π)) = π :=
  (CyclicPerm.equivPermInit n).apply_symm_apply π

/-- The number of cyclic permutations of `n + 1` elements is `n!`. -/
theorem card_cyclicPerm (n : ℕ) : Fintype.card (CyclicPerm (n + 1)) = n.factorial := by
  rw [Fintype.card_congr (CyclicPerm.equivPermInit n), Fintype.card_perm, Fintype.card_fin]

/-- Cyclic predecessor `(i - 1) mod m` on `Fin m`. -/
def cyclicPrev {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic successor `(i + 1) mod m` on `Fin m`. -/
def cyclicNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp, grind =]
theorem val_cyclicPrev {m : ℕ} (i : Fin m) : (cyclicPrev i).val = (i.val + m - 1) % m := rfl

@[simp, grind =]
theorem val_cyclicNext {m : ℕ} (i : Fin m) : (cyclicNext i).val = (i.val + 1) % m := rfl

@[simp, grind =]
theorem cyclicNext_cyclicPrev {m : ℕ} (i : Fin m) : cyclicNext (cyclicPrev i) = i := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  ext
  simp only [val_cyclicNext, val_cyclicPrev, Nat.mod_add_mod]
  have hsub : i.val + m - 1 + 1 = i.val + m := by omega
  rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp, grind =]
theorem cyclicPrev_cyclicNext {m : ℕ} (i : Fin m) : cyclicPrev (cyclicNext i) = i := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  ext
  simp only [val_cyclicPrev, val_cyclicNext]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    have hsub : i.val + 1 + m - 1 = i.val + m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have heq : i.val + 1 = m := by omega
    rw [heq, Nat.mod_self, Nat.zero_add]
    have hlt : m - 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- `cyclicNext` is injective on `Fin m`. -/
theorem cyclicNext_injective {m : ℕ} : Function.Injective (cyclicNext (m := m)) :=
  Function.LeftInverse.injective cyclicPrev_cyclicNext

/-- `cyclicPrev` is injective on `Fin m`. -/
theorem cyclicPrev_injective {m : ℕ} : Function.Injective (cyclicPrev (m := m)) :=
  Function.LeftInverse.injective cyclicNext_cyclicPrev

/-- `cyclicNext` commutes with `cyclicShift`. -/
theorem cyclicNext_cyclicShift {m : ℕ} (k : ℕ) (i : Fin m) :
    cyclicNext (cyclicShift k i) = cyclicShift k (cyclicNext i) := by
  ext
  simp only [val_cyclicNext, val_cyclicShift, Nat.mod_add_mod]
  congr 1
  omega

/-- `cyclicPrev` commutes with `cyclicShift`. -/
theorem cyclicPrev_cyclicShift {m : ℕ} (k : ℕ) (i : Fin m) :
    cyclicPrev (cyclicShift k i) = cyclicShift k (cyclicPrev i) := by
  apply cyclicNext_injective
  rw [cyclicNext_cyclicPrev, cyclicNext_cyclicShift, cyclicNext_cyclicPrev]

/-- For `2 ≤ m`, `cyclicNext` has no fixed points on `Fin m`. -/
theorem cyclicNext_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : cyclicNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_cyclicNext] at hv
  by_cases hlt : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have heq : i.val + 1 = m := by omega
    rw [heq, Nat.mod_self] at hv
    omega

/-- For `2 ≤ m`, `cyclicPrev` has no fixed points on `Fin m`. -/
theorem cyclicPrev_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : cyclicPrev i ≠ i := by
  intro h
  exact cyclicNext_ne_self hm (cyclicPrev i) (by rw [cyclicNext_cyclicPrev, h])

/-- Position `i` is a cyclic peak of `π : Equiv.Perm (Fin m)` when `π i` strictly exceeds both
its cyclic predecessor `π (cyclicPrev i)` and its cyclic successor `π (cyclicNext i)`. -/
def IsCyclicPeakAt {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) : Prop :=
  π (cyclicPrev i) < π i ∧ π (cyclicNext i) < π i

@[simp, grind =]
theorem isCyclicPeakAt_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    IsCyclicPeakAt π i ↔ π (cyclicPrev i) < π i ∧ π (cyclicNext i) < π i := Iff.rfl

/-- Computable decidability of `IsCyclicPeakAt`. -/
instance instDecidableIsCyclicPeakAt {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    Decidable (IsCyclicPeakAt π i) :=
  inferInstanceAs (Decidable (π (cyclicPrev i) < π i ∧ π (cyclicNext i) < π i))

private lemma isCyclicPeakAt_of_shift {m : ℕ} {π ρ : Equiv.Perm (Fin m)} {k : ℕ}
    (hk : ∀ i : Fin m, ρ i = π (cyclicShift k i)) (i : Fin m) :
    IsCyclicPeakAt ρ i ↔ IsCyclicPeakAt π (cyclicShift k i) := by
  simp only [isCyclicPeakAt_iff, hk, cyclicPrev_cyclicShift, cyclicNext_cyclicShift]

/-- The 1-based cyclic pinnacle set `\mathrm{Pin}[π] ⊆ {1, …, m}` of a cyclic permutation
`c : CyclicPerm m`. -/
def cyclicPinnacleSet {m : ℕ} (c : CyclicPerm m) : Finset ℕ :=
  CyclicPerm.lift
    (fun π ↦ (Finset.univ.filter (IsCyclicPeakAt π)).image (fun i ↦ (π i).val + 1))
    (fun π ρ ⟨k, hk⟩ ↦ by
      have hk' : ∀ i : Fin m, ρ i = π (cyclicShift k i) := hk
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj, hv⟩ ↦ ?_, fun ⟨i, hi, hv⟩ ↦ ?_⟩
      · refine ⟨(cyclicShiftPerm k).symm j, ?_, ?_⟩
        · rwa [isCyclicPeakAt_of_shift hk, ← cyclicShiftPerm_apply, Equiv.apply_symm_apply]
        · rwa [hk', ← cyclicShiftPerm_apply, Equiv.apply_symm_apply]
      · exact ⟨cyclicShift k i, (isCyclicPeakAt_of_shift hk i).mp hi, by rwa [← hk' i]⟩)
    c

@[simp, grind =]
theorem cyclicPinnacleSet_mk {m : ℕ} (π : Equiv.Perm (Fin m)) :
    cyclicPinnacleSet (CyclicPerm.mk π) =
      (Finset.univ.filter (IsCyclicPeakAt π)).image (fun i ↦ (π i).val + 1) := rfl

theorem mem_cyclicPinnacleSet_mk_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (v : ℕ) :
    v ∈ cyclicPinnacleSet (CyclicPerm.mk π) ↔
      ∃ i : Fin m, IsCyclicPeakAt π i ∧ (π i).val + 1 = v := by
  simp

/-- For `2 ≤ m`, the maximum value `m` lies in `cyclicPinnacleSet c` for every
`c : CyclicPerm m`. -/
theorem max_mem_cyclicPinnacleSet {m : ℕ} (hm : 2 ≤ m) (c : CyclicPerm m) :
    m ∈ cyclicPinnacleSet c := by
  induction c using CyclicPerm.ind with
  | h π =>
    rw [mem_cyclicPinnacleSet_mk_iff]
    let top : Fin m := ⟨m - 1, by omega⟩
    refine ⟨π.symm top, ?_, ?_⟩
    · rw [isCyclicPeakAt_iff, π.apply_symm_apply]
      have hne₁ : π (cyclicPrev (π.symm top)) ≠ top := fun h ↦
        cyclicPrev_ne_self hm (π.symm top) (π.injective (h.trans (π.apply_symm_apply top).symm))
      have hne₂ : π (cyclicNext (π.symm top)) ≠ top := fun h ↦
        cyclicNext_ne_self hm (π.symm top) (π.injective (h.trans (π.apply_symm_apply top).symm))
      refine ⟨lt_of_le_of_ne ?_ hne₁, lt_of_le_of_ne ?_ hne₂⟩
      · exact Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (π _).isLt)
      · exact Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (π _).isLt)
    · rw [π.apply_symm_apply]
      change m - 1 + 1 = m
      omega

/-- Concrete benchmark `\mathrm{Pin}[12] = {2}`. -/
theorem cyclicPinnacleSet_one_fin_two :
    cyclicPinnacleSet (CyclicPerm.mk (1 : Equiv.Perm (Fin 2))) = {2} := by
  decide

/-- Concrete benchmark `\mathrm{Pin}[1324] = {3, 4}`. -/
theorem cyclicPinnacleSet_perm1324 :
    cyclicPinnacleSet
      (CyclicPerm.mk (Equiv.Perm.ofWord ([0, 2, 1, 3] : List (Fin 4)) (by decide))) = {3, 4} := by
  decide

private lemma isCyclicPeakAt_extendPermLast_castSucc {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    IsCyclicPeakAt (extendPermLast π) j.castSucc ↔ π.IsPeakAt j := by
  rw [isCyclicPeakAt_iff, Equiv.Perm.isPeakAt_iff, extendPermLast_castSucc]
  by_cases hj0 : 0 < j.val
  · have hprev : cyclicPrev j.castSucc =
        (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin n).castSucc := by
      ext
      simp only [val_cyclicPrev, Fin.val_castSucc]
      have heq : j.val + (n + 1) - 1 = j.val - 1 + (n + 1) := by omega
      have hlt : j.val - 1 < n + 1 := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    by_cases hj1 : j.val + 1 < n
    · have hnext : cyclicNext j.castSucc = (⟨j.val + 1, hj1⟩ : Fin n).castSucc := by
        ext
        simp only [val_cyclicNext, Fin.val_castSucc]
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hj1)
      rw [hprev, hnext, extendPermLast_castSucc, extendPermLast_castSucc,
        Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_castSucc_iff]
      exact ⟨fun h ↦ ⟨hj0, hj1, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    · have hnext : cyclicNext j.castSucc = Fin.last n := by
        ext
        simp only [val_cyclicNext, Fin.val_castSucc, Fin.val_last]
        have heq : j.val + 1 = n := by omega
        rw [heq, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
      rw [hnext, extendPermLast_last]
      refine ⟨fun ⟨_, hlt⟩ ↦ absurd hlt (not_lt_of_ge (Fin.le_last _)),
        fun ⟨_, hj1', _⟩ ↦ absurd hj1' hj1⟩
  · have hprev : cyclicPrev j.castSucc = Fin.last n := by
      ext
      simp only [val_cyclicPrev, Fin.val_castSucc, Fin.val_last]
      have heq : j.val = 0 := by omega
      rw [heq, Nat.zero_add, Nat.add_sub_cancel, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
    rw [hprev, extendPermLast_last]
    refine ⟨fun ⟨hlt, _⟩ ↦ absurd hlt (not_lt_of_ge (Fin.le_last _)),
      fun ⟨hj0', _⟩ ↦ absurd hj0' hj0⟩

/-- Appending `n + 1` and passing to `CyclicPerm (n + 1)` adjoins `n + 1` to the 1-based linear
pinnacle set of `π` when `1 ≤ n`. -/
theorem cyclicPinnacleSet_equivPermInit_symm {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    cyclicPinnacleSet ((CyclicPerm.equivPermInit n).symm π) =
      insert (n + 1) (π.peakValSet.image (fun v ↦ v.val + 1)) := by
  ext x
  simp only [CyclicPerm.equivPermInit_symm_apply, mem_cyclicPinnacleSet_mk_iff,
    Finset.mem_insert, Finset.mem_image, Equiv.Perm.mem_peakValSet_iff]
  constructor
  · rintro ⟨i, hpeak, rfl⟩
    revert hpeak
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro _
      left
      simp
    · intro hj
      right
      refine ⟨π j, ⟨j, (isCyclicPeakAt_extendPermLast_castSucc hn π j).mp hj, rfl⟩, ?_⟩
      simp
  · rintro (rfl | ⟨v, ⟨j, hj, rfl⟩, rfl⟩)
    · have hm : 2 ≤ n + 1 := by omega
      have hmem := max_mem_cyclicPinnacleSet hm (CyclicPerm.mk (extendPermLast π))
      rcases (mem_cyclicPinnacleSet_mk_iff _ _).mp hmem with ⟨i, hi, hval⟩
      exact ⟨i, hi, hval⟩
    · exact ⟨j.castSucc, (isCyclicPeakAt_extendPermLast_castSucc hn π j).mpr hj, by simp⟩

end CyclicPerm

end Papers.arxiv_2105_10388
