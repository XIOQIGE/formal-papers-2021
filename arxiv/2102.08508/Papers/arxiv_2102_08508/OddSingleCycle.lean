module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_08508.EulerianEGF

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Data.Fin.Basic

/-!
# Single Odd-Length Cycles, Spiro Statistic Enumeration, and Cyclic Factor Counts

This module formalizes the single-cycle enumeration formulas in Section 3.3 of Tongyuan Zhao,
Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot permutations* (`arXiv:2102.08508v1`)
under standard Lean axioms: $l(n, d) = 2 A(n - 1, d - 1)$ for odd $n \ge 3$ and the single-cycle
$1 n j$ count $U(n - 2, d - 1, j - 1)$.

## Main declarations

* `Papers.«arxiv-2102.08508».liftFixLast`: extension of a permutation on `Fin m` to `Fin (m + 1)`
  fixing `Fin.last m`.
* `Papers.«arxiv-2102.08508».oddCyclicSpiroCount_eq_two_mul_eulerianSeq`: single-cycle Spiro
  formula $l(n, d) = 2 A(n - 1, d - 1)$ for odd $n \ge 3$ and $0 \le 2 d \le n - 1$.
* `Papers.«arxiv-2102.08508».card_oddSingleCycle_hasCyclicFactor_eq_symmRefinedEulerian`:
  single-cycle $1 n j$ count $U(n - 2, d - 1, j - 1)$.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 3.3, lines 692–719):
  single-cycle Spiro formula $l(n, d)$ and single-cycle $1 n j$ cyclic factor count.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries Equiv Equiv.Perm

/-! ### 1. Full-cycle bijection, `l(n, d) = 2 A(n - 1, d - 1)`, and single-cycle `1nj` count -/

/-- Extend `τ : Perm (Fin m)` to `Perm (Fin (m + 1))` by fixing `Fin.last m`. -/
def liftFixLast {m : ℕ} (τ : Perm (Fin m)) : Perm (Fin (m + 1)) :=
  finSuccEquivLast.symm.permCongr (Equiv.optionCongr τ)

@[simp]
theorem liftFixLast_last {m : ℕ} (τ : Perm (Fin m)) :
    liftFixLast τ (Fin.last m) = Fin.last m := by
  simp [liftFixLast]

@[simp]
theorem liftFixLast_castSucc {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    liftFixLast τ i.castSucc = (τ i).castSucc := by
  simp [liftFixLast]

theorem liftFixLast_mul {m : ℕ} (τ₁ τ₂ : Perm (Fin m)) :
    liftFixLast (τ₁ * τ₂) = liftFixLast τ₁ * liftFixLast τ₂ :=
  Perm.ext fun x ↦ Fin.lastCases (by simp) (fun i ↦ by simp) x

@[simp]
theorem liftFixLast_one {m : ℕ} : liftFixLast (1 : Perm (Fin m)) = 1 :=
  Perm.ext fun x ↦ Fin.lastCases (by simp) (fun i ↦ by simp) x

@[simp]
theorem liftFixLast_inv {m : ℕ} (τ : Perm (Fin m)) :
    (liftFixLast τ)⁻¹ = liftFixLast τ⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← liftFixLast_mul, mul_inv_cancel, liftFixLast_one]

theorem liftFixLast_injective {m : ℕ} : Function.Injective (liftFixLast (m := m)) := by
  intro τ₁ τ₂ h
  refine Perm.ext fun i ↦ Fin.castSucc_injective m ?_
  simpa using congr_arg (fun ρ : Perm (Fin (m + 1)) ↦ ρ i.castSucc) h

theorem exists_liftFixLast_eq {m : ℕ} {ρ : Perm (Fin (m + 1))}
    (hρ : ρ (Fin.last m) = Fin.last m) : ∃ τ : Perm (Fin m), liftFixLast τ = ρ := by
  have hρ' : ρ⁻¹ (Fin.last m) = Fin.last m := Perm.inv_eq_iff_eq.mpr hρ.symm
  have hlt : ∀ i : Fin m, (ρ i.castSucc : ℕ) < m := fun i ↦
    Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last i (ρ.injective (h.trans hρ.symm))
  have hlt' : ∀ i : Fin m, (ρ⁻¹ i.castSucc : ℕ) < m := fun i ↦
    Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last i (ρ⁻¹.injective (h.trans hρ'.symm))
  let τ : Perm (Fin m) :=
    { toFun := fun i ↦ ⟨(ρ i.castSucc : ℕ), hlt i⟩
      invFun := fun i ↦ ⟨(ρ⁻¹ i.castSucc : ℕ), hlt' i⟩
      left_inv := fun i ↦ by
        rw [Fin.ext_iff]; simp [Perm.inv_def]
      right_inv := fun i ↦ by
        rw [Fin.ext_iff]; simp [Perm.inv_def] }
  refine ⟨τ, Perm.ext fun x ↦ Fin.lastCases (by simp [hρ]) (fun i ↦ ?_) x⟩
  ext; simp [τ]

theorem conj_pow_perm {α : Type*} (g h : Perm α) (k : ℕ) :
    (g * h * g⁻¹) ^ k = g * h ^ k * g⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp [mul_assoc]

private def fullCycleOfPerm {m : ℕ} (τ : Perm (Fin m)) : Perm (Fin (m + 1)) :=
  liftFixLast τ * finRotate (m + 1) * (liftFixLast τ)⁻¹

private lemma fullCycleOfPerm_apply_liftFixLast {m : ℕ} (τ : Perm (Fin m)) (y : Fin (m + 1)) :
    fullCycleOfPerm τ (liftFixLast τ y) = liftFixLast τ (finRotate (m + 1) y) := by
  simp [fullCycleOfPerm, Perm.inv_def]

private lemma finRotate_pow_zero_castSucc {m : ℕ} (i : Fin m) :
    (finRotate (m + 1) ^ (i : ℕ)) 0 = i.castSucc := by
  ext
  rw [Fin.coe_finRotate_pow, Fin.val_zero, zero_add, Fin.val_castSucc,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt)]

private lemma fullCycleOfPerm_pow_last {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    (fullCycleOfPerm τ ^ ((i : ℕ) + 1)) (Fin.last m) = (τ i).castSucc := by
  rw [fullCycleOfPerm, conj_pow_perm, Perm.mul_apply, Perm.mul_apply, liftFixLast_inv,
    liftFixLast_last, pow_succ, Perm.mul_apply, finRotate_last, finRotate_pow_zero_castSucc,
    liftFixLast_castSucc]

private lemma fullCycleOfPerm_apply_last {m : ℕ} (τ : Perm (Fin (m + 1))) :
    fullCycleOfPerm τ (Fin.last (m + 1)) = (τ 0).castSucc := by
  simpa using fullCycleOfPerm_pow_last τ 0

private lemma fullCycleOfPerm_apply_castSucc_last {m : ℕ} (τ : Perm (Fin (m + 1))) :
    fullCycleOfPerm τ (τ (Fin.last m)).castSucc = Fin.last (m + 1) := by
  have h := fullCycleOfPerm_apply_liftFixLast τ (Fin.last m).castSucc
  rw [liftFixLast_castSucc, Fin.finRotate_castSucc, Fin.succ_last, liftFixLast_last] at h
  exact h

private lemma fullCycleOfPerm_injective {m : ℕ} :
    Function.Injective (fullCycleOfPerm (m := m)) := by
  intro τ₁ τ₂ h
  refine Perm.ext fun i ↦ Fin.castSucc_injective m ?_
  have hi := congr_arg (fun σ : Perm (Fin (m + 1)) ↦ (σ ^ ((i : ℕ) + 1)) (Fin.last m)) h
  rwa [fullCycleOfPerm_pow_last, fullCycleOfPerm_pow_last] at hi

private lemma orbitFinset_fullCycleOfPerm {m : ℕ} (τ : Perm (Fin m)) (x : Fin (m + 1)) :
    orbitFinset (fullCycleOfPerm τ) x = Finset.univ := by
  have hrot0 : ∀ z : Fin (m + 1), (finRotate (m + 1)).SameCycle 0 z := fun z ↦
    ⟨(z : ℕ), by
      rw [zpow_natCast]
      ext
      rw [Fin.coe_finRotate_pow, Fin.val_zero, zero_add, Nat.mod_eq_of_lt z.isLt]⟩
  ext y
  simp only [mem_orbitFinset_iff, Finset.mem_univ, iff_true]
  obtain ⟨k, hk⟩ := ((hrot0 ((liftFixLast τ)⁻¹ x)).symm.trans
    (hrot0 ((liftFixLast τ)⁻¹ y))).exists_nat_pow_eq
  refine ⟨k, ?_⟩
  rw [zpow_natCast, fullCycleOfPerm, conj_pow_perm, Perm.mul_apply, Perm.mul_apply, hk]
  simp [Perm.inv_def]

private lemma orbitSet_fullCycleOfPerm {m : ℕ} (τ : Perm (Fin m)) :
    orbitSet (fullCycleOfPerm τ) = {Finset.univ} := by
  ext c
  simp only [mem_orbitSet_iff, Finset.mem_singleton]
  exact ⟨fun ⟨x, hx⟩ ↦ hx.symm.trans (orbitFinset_fullCycleOfPerm τ x),
    fun hc ↦ ⟨0, hc ▸ orbitFinset_fullCycleOfPerm τ 0⟩⟩

private lemma exists_fullCycleOfPerm_eq {m : ℕ} {σ : Perm (Fin (m + 1))}
    (hcard : (orbitFinset σ 0).card = m + 1) : ∃ τ : Perm (Fin m), fullCycleOfPerm τ = σ := by
  have huniv0 : orbitFinset σ 0 = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard])
  have hunivL : orbitFinset σ (Fin.last m) = Finset.univ := by
    have hmem : Fin.last m ∈ orbitFinset σ 0 := by rw [huniv0]; exact Finset.mem_univ _
    exact ((orbitFinset_eq_iff σ 0 (Fin.last m)).mpr
      ((mem_orbitFinset_iff σ 0 _).mp hmem)).symm.trans huniv0
  let g : Fin (m + 1) → Fin (m + 1) := fun k ↦ (σ ^ (k : ℕ)) (Fin.last m)
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ heq
    by_contra hne
    have hwlog : ∀ a b : Fin (m + 1), (a : ℕ) < (b : ℕ) → g a = g b → False := by
      intro a b hab hg
      set p := (b : ℕ) - (a : ℕ)
      have hp0 : 0 < p := by omega
      have hpm : p < m + 1 := by omega
      have hba : (b : ℕ) = (a : ℕ) + p := by omega
      have hfix : (σ ^ p) (Fin.last m) = Fin.last m := by
        apply (σ ^ (a : ℕ)).injective
        have h1 : (σ ^ (a : ℕ)) ((σ ^ p) (Fin.last m)) = (σ ^ (b : ℕ)) (Fin.last m) := by
          rw [hba, pow_add, Perm.mul_apply]
        exact h1.trans hg.symm
      have hpowq : ∀ q : ℕ, ((σ ^ p) ^ q) (Fin.last m) = Fin.last m := fun q ↦ by
        induction q with
        | zero => rfl
        | succ q ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
      have hsub : orbitFinset σ (Fin.last m) ⊆
          (Finset.range p).image (fun r ↦ (σ ^ r) (Fin.last m)) := fun y hy ↦ by
        obtain ⟨r, rfl⟩ := ((mem_orbitFinset_iff σ _ y).mp hy).exists_nat_pow_eq
        refine Finset.mem_image.mpr ⟨r % p, Finset.mem_range.mpr (Nat.mod_lt r hp0), ?_⟩
        symm
        calc (σ ^ r) (Fin.last m)
            = (σ ^ (r % p + p * (r / p))) (Fin.last m) := by rw [Nat.mod_add_div]
          _ = (σ ^ (r % p)) (((σ ^ p) ^ (r / p)) (Fin.last m)) := by
                rw [pow_add, pow_mul, Perm.mul_apply]
          _ = (σ ^ (r % p)) (Fin.last m) := by rw [hpowq]
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [hunivL, Finset.card_univ, Fintype.card_fin, Finset.card_range] at hle
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hwlog k₁ k₂ hlt heq
    · exact hwlog k₂ k₁ hgt heq.symm
  let G : Perm (Fin (m + 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hG_apply : ∀ k : Fin (m + 1), G k = g k := fun _ ↦ rfl
  have hcomm_cs : ∀ j : Fin m, (σ * G) j.castSucc = (G * finRotate (m + 1)) j.castSucc := fun j ↦ by
    rw [Perm.mul_apply, Perm.mul_apply, Fin.finRotate_castSucc, hG_apply, hG_apply]
    simp only [g, Fin.val_castSucc, Fin.val_succ, pow_succ', Perm.mul_apply]
  have hcomm : σ * G = G * finRotate (m + 1) := by
    let δ : Perm (Fin (m + 1)) := (G * finRotate (m + 1))⁻¹ * (σ * G)
    have hfix_cs : ∀ j : Fin m, δ j.castSucc = j.castSucc := fun j ↦ by
      change (G * finRotate (m + 1)).symm ((σ * G) j.castSucc) = j.castSucc
      rw [hcomm_cs]
      exact (G * finRotate (m + 1)).symm_apply_apply j.castSucc
    have hδ : δ = 1 := Perm.ext fun x ↦ Fin.lastCases
      (by
        by_contra hne
        let j : Fin m := ⟨(δ (Fin.last m) : ℕ), Fin.val_lt_last hne⟩
        have hj : δ (Fin.last m) = δ j.castSucc := by rw [hfix_cs]; ext; rfl
        exact Fin.castSucc_ne_last j (δ.injective hj).symm)
      (fun j ↦ by rw [hfix_cs]; rfl) x
    calc σ * G = (G * finRotate (m + 1)) * δ := by simp [δ, mul_assoc]
      _ = G * finRotate (m + 1) := by rw [hδ, mul_one]
  let ρ : Perm (Fin (m + 1)) := G * finRotate (m + 1)
  have hρL : ρ (Fin.last m) = Fin.last m := by
    rw [Perm.mul_apply, finRotate_last, hG_apply]
    rfl
  obtain ⟨τ, hτ⟩ := exists_liftFixLast_eq hρL
  refine ⟨τ, ?_⟩
  rw [fullCycleOfPerm, hτ]
  calc ρ * finRotate (m + 1) * ρ⁻¹
      = G * finRotate (m + 1) * finRotate (m + 1) * ((finRotate (m + 1))⁻¹ * G⁻¹) := by
          simp [ρ, mul_assoc]
    _ = (G * finRotate (m + 1)) * G⁻¹ := by simp [mul_assoc]
    _ = σ * G * G⁻¹ := by rw [← hcomm]
    _ = σ := by simp

private lemma orbitDescentCount_fullCycleOfPerm {m : ℕ} (τ : Perm (Fin (m + 1))) :
    orbitDescentCount (fullCycleOfPerm τ) Finset.univ = τ.descentCount + 1 := by
  rw [orbitDescentCount_def, descentCount_succ_eq_card_filter]
  have hbij : (Finset.univ.filter fun x : Fin (m + 2) ↦ fullCycleOfPerm τ x < x).card =
      (Finset.univ.filter fun y : Fin (m + 2) ↦
        liftFixLast τ (finRotate (m + 2) y) < liftFixLast τ y).card := by
    refine Finset.card_bij (fun x _ ↦ (liftFixLast τ)⁻¹ x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hx' := hx.2
      have h1 : fullCycleOfPerm τ x =
          liftFixLast τ (finRotate (m + 2) ((liftFixLast τ)⁻¹ x)) := by
        conv_lhs => rw [show x = liftFixLast τ ((liftFixLast τ)⁻¹ x) by simp [Perm.inv_def]]
        exact fullCycleOfPerm_apply_liftFixLast τ _
      have h2 : liftFixLast τ ((liftFixLast τ)⁻¹ x) = x := by simp [Perm.inv_def]
      rwa [← h1, h2]
    · intro x₁ _ x₂ _ h
      exact (liftFixLast τ)⁻¹.injective h
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨liftFixLast τ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simp [Perm.inv_def]⟩
      rw [fullCycleOfPerm_apply_liftFixLast]
      exact hy.2
  rw [hbij]
  let emb : Fin m ↪ Fin (m + 2) := Fin.castSuccEmb.trans Fin.castSuccEmb
  have hset : (Finset.univ.filter fun y : Fin (m + 2) ↦
      liftFixLast τ (finRotate (m + 2) y) < liftFixLast τ y) =
      insert (Fin.last (m + 1))
        ((Finset.univ.filter fun k : Fin m ↦ τ k.succ < τ k.castSucc).map emb) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      emb, Function.Embedding.trans_apply, Fin.coe_castSuccEmb]
    refine Fin.lastCases ?_ (fun z ↦ ?_) y
    · simp only [finRotate_last, show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
        liftFixLast_castSucc, liftFixLast_last, Fin.castSucc_lt_last, true_or]
    · refine Fin.lastCases ?_ (fun k ↦ ?_) z
      · have hrot : finRotate (m + 2) (Fin.last m).castSucc = Fin.last (m + 1) := by
          rw [Fin.finRotate_castSucc, Fin.succ_last]
        simp only [hrot, liftFixLast_last, liftFixLast_castSucc,
          not_lt_of_gt (Fin.castSucc_lt_last _), Fin.castSucc_ne_last, false_or, false_iff,
          not_exists, not_and]
        intro k _ hk
        exact Fin.castSucc_ne_last k (Fin.castSucc_injective (m + 1) hk)
      · have hrot : finRotate (m + 2) k.castSucc.castSucc = k.succ.castSucc := by
          rw [Fin.finRotate_castSucc]; rfl
        simp only [hrot, liftFixLast_castSucc, Fin.castSucc_lt_castSucc_iff,
          Fin.castSucc_ne_last, false_or]
        refine ⟨fun h ↦ ⟨k, h, rfl⟩, fun ⟨k', hk', heq⟩ ↦ ?_⟩
        obtain rfl := Fin.castSucc_injective m (Fin.castSucc_injective (m + 1) heq)
        exact hk'
  have hnotMem : Fin.last (m + 1) ∉
      (Finset.univ.filter fun k : Fin m ↦ τ k.succ < τ k.castSucc).map emb := by
    simp [emb]
  rw [hset, Finset.card_insert_of_notMem hnotMem, Finset.card_map, add_comm]

private lemma spiroStat_fullCycleOfPerm {m : ℕ} (τ : Perm (Fin (m + 1))) :
    spiroStat (fullCycleOfPerm τ) = min (τ.descentCount + 1) (m + 1 - τ.descentCount) := by
  rw [spiroStat_def, orbitSet_fullCycleOfPerm, Finset.sum_singleton]
  have hsum := orbitDescentCount_add_orbitAscentCount_eq (σ := fullCycleOfPerm τ)
    (c := Finset.univ) (by rw [orbitSet_fullCycleOfPerm]; simp)
    (by simp)
  rw [orbitDescentCount_fullCycleOfPerm, Finset.card_univ, Fintype.card_fin] at hsum
  have hle := τ.descentCount_le_pred
  have hasc : orbitAscentCount (fullCycleOfPerm τ) Finset.univ = m + 1 - τ.descentCount := by
    omega
  rw [orbitDescentCount_fullCycleOfPerm, hasc]

/-- Single-cycle Spiro formula: for odd $n \ge 3$ and $0 \le 2 d \le n - 1$,
$l(n, d) = 2 A(n - 1, d - 1)$. -/
theorem oddCyclicSpiroCount_eq_two_mul_eulerianSeq {n d : ℤ} (hn : 3 ≤ n) (hodd : Odd n)
    (hd0 : 0 ≤ d) (hd : 2 * d ≤ n - 1) :
    oddCyclicSpiroCount n d = 2 * eulerianSeq (n - 1) (d - 1) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  lift k to ℕ using (by omega)
  lift d to ℕ using hd0
  set m : ℕ := 2 * k - 1
  have hm_odd : Odd m := ⟨k - 1, by omega⟩
  have hnm : (2 * (k : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) := by omega
  rw [hnm, oddCyclicSpiroCount_natCast ⟨k, by omega⟩ (by omega),
    show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega]
  have hbij : (Finset.univ.filter fun σ : Perm (Fin (m + 2)) ↦
      (orbitFinset σ ⟨0, by omega⟩).card = m + 2 ∧ spiroStat σ = d).card =
      (Finset.univ.filter fun τ : Perm (Fin (m + 1)) ↦
        min (τ.descentCount + 1) (m + 1 - τ.descentCount) = d).card := by
    symm
    refine Finset.card_bij (fun τ _ ↦ fullCycleOfPerm τ) ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_filter] at hτ ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from rfl, orbitFinset_fullCycleOfPerm]
        simp
      · rw [spiroStat_fullCycleOfPerm, hτ.2]
    · intro τ₁ _ τ₂ _ h
      exact fullCycleOfPerm_injective h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨τ, rfl⟩ := exists_fullCycleOfPerm_eq (by simpa using hσ.2.1)
      refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← spiroStat_fullCycleOfPerm]
      exact hσ.2.2
  rw [hbij]
  rcases d with _ | d'
  · rw [Finset.card_eq_zero.mpr, eulerianSeq_eq_zero_of_lt_zero_right _ (by omega), mul_zero]
    rw [Finset.filter_eq_empty_iff]
    intro τ _
    have hle := τ.descentCount_le_pred
    omega
  · have hiff : ∀ τ : Perm (Fin (m + 1)),
        min (τ.descentCount + 1) (m + 1 - τ.descentCount) = d' + 1 ↔
          τ.descentCount = d' ∨ τ.descentCount = m - d' := fun τ ↦ by
      have hle := τ.descentCount_le_pred
      omega
    have hne : d' ≠ m - d' := by
      obtain ⟨r, hr⟩ := hm_odd
      omega
    have hsplit : (Finset.univ.filter fun τ : Perm (Fin (m + 1)) ↦
        min (τ.descentCount + 1) (m + 1 - τ.descentCount) = d' + 1) =
        (Finset.univ.filter fun τ : Perm (Fin (m + 1)) ↦ τ.descentCount = d') ∪
          (Finset.univ.filter fun τ : Perm (Fin (m + 1)) ↦ τ.descentCount = m - d') := by
      ext τ; simp [hiff]
    have hdisj : _root_.Disjoint
        (Finset.univ.filter fun τ : Perm (Fin (m + 1)) ↦ τ.descentCount = d')
        (Finset.univ.filter fun τ : Perm (Fin (m + 1)) ↦ τ.descentCount = m - d') :=
      Finset.disjoint_left.mpr fun τ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hd'_le : d' ≤ m := by omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      card_filter_descentCount_eq_eulerianNumber, card_filter_descentCount_eq_eulerianNumber,
      show (((d' + 1 : ℕ) : ℤ) - 1) = ((d' : ℕ) : ℤ) by omega, eulerianSeq_natCast,
      show m - d' = (m + 1) - 1 - d' by omega,
      Nat.eulerianNumber_sub (Nat.succ_pos m) (by omega), two_mul]

private def snocZero {r : ℕ} (π : Perm (Fin (r + 1))) : Perm (Fin (r + 2)) :=
  finRotate (r + 2) * liftFixLast π

@[simp]
private lemma snocZero_last {r : ℕ} (π : Perm (Fin (r + 1))) :
    snocZero π (Fin.last (r + 1)) = 0 := by
  rw [snocZero, Perm.mul_apply, liftFixLast_last, finRotate_last]

@[simp]
private lemma snocZero_castSucc {r : ℕ} (π : Perm (Fin (r + 1))) (i : Fin (r + 1)) :
    snocZero π i.castSucc = (π i).succ := by
  rw [snocZero, Perm.mul_apply, liftFixLast_castSucc, Fin.finRotate_castSucc]

private lemma snocZero_injective {r : ℕ} : Function.Injective (snocZero (r := r)) := by
  intro π₁ π₂ h
  exact liftFixLast_injective (mul_left_cancel h)

private lemma exists_snocZero_eq {r : ℕ} {τ : Perm (Fin (r + 2))}
    (hτ : τ (Fin.last (r + 1)) = 0) : ∃ π : Perm (Fin (r + 1)), snocZero π = τ := by
  let ρ : Perm (Fin (r + 2)) := (finRotate (r + 2))⁻¹ * τ
  have hρ : ρ (Fin.last (r + 1)) = Fin.last (r + 1) := by
    rw [Perm.mul_apply, hτ, Perm.inv_def, Fin.finRotate_symm_zero]
  obtain ⟨π, hπ⟩ := exists_liftFixLast_eq hρ
  exact ⟨π, by rw [snocZero, hπ]; simp [ρ, ← mul_assoc]⟩

private lemma descentCount_snocZero {r : ℕ} (π : Perm (Fin (r + 1))) :
    (snocZero π).descentCount = π.descentCount + 1 := by
  rw [descentCount_succ_eq_card_filter, descentCount_succ_eq_card_filter]
  have hset : (Finset.univ.filter fun i : Fin (r + 1) ↦
      snocZero π i.succ < snocZero π i.castSucc) =
      insert (Fin.last r)
        ((Finset.univ.filter fun k : Fin r ↦ π k.succ < π k.castSucc).map Fin.castSuccEmb) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Fin.coe_castSuccEmb]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [Fin.succ_last, Fin.succ_pos]
    · have hs : k.castSucc.succ = k.succ.castSucc := rfl
      simp only [hs, snocZero_castSucc, Fin.succ_lt_succ_iff, Fin.castSucc_ne_last, false_or]
      exact ⟨fun h ↦ ⟨k, h, rfl⟩, fun ⟨k', hk', heq⟩ ↦ Fin.castSucc_injective r heq ▸ hk'⟩
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]

private lemma hasCyclicFactor_fullCycleOfPerm_iff {m j : ℕ} (τ : Perm (Fin (m + 1)))
    (hj2 : 2 ≤ j) (hjm : j ≤ m + 1) :
    HasCyclicFactor (fullCycleOfPerm τ) [⟨0, by omega⟩, ⟨m + 1, by omega⟩, ⟨j - 1, by omega⟩] ↔
      τ (Fin.last m) = 0 ∧ τ 0 = ⟨j - 1, by omega⟩ := by
  rw [hasCyclicFactor_triple_iff]
  have hne1 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hne2 : (⟨m + 1, by omega⟩ : Fin (m + 2)) ≠ ⟨j - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  have hne3 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨j - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hlast : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
  refine ⟨fun ⟨_, _, _, h0, hL⟩ ↦ ?_, fun ⟨hL, h0⟩ ↦ ⟨hne1, hne2, hne3, ?_, ?_⟩⟩
  · rw [hlast] at h0 hL
    rw [fullCycleOfPerm_apply_last] at hL
    have h0' : (⟨0, by omega⟩ : Fin (m + 2)) = (τ (Fin.last m)).castSucc :=
      (fullCycleOfPerm τ).injective (h0.trans (fullCycleOfPerm_apply_castSucc_last τ).symm)
    refine ⟨Fin.ext (by simpa using congr_arg Fin.val h0'.symm),
      Fin.ext (by simpa using congr_arg Fin.val hL)⟩
  · have hc : (τ (Fin.last m)).castSucc = (⟨0, by omega⟩ : Fin (m + 2)) :=
      Fin.ext (by simpa using congr_arg Fin.val hL)
    rw [hlast, ← hc, fullCycleOfPerm_apply_castSucc_last]
  · rw [hlast, fullCycleOfPerm_apply_last]
    exact Fin.ext (by simpa using congr_arg Fin.val h0)

/-- Single-cycle $1 n j$ count: for odd $n \ge 3$, $2 \le j \le n - 1$, and $2 d < n$, the number of
full-length cycles $\sigma \in \mathfrak{S}_n$ with $M(\sigma) = d$ and cyclic factor $1 n j$ equals
$U(n - 2, d - 1, j - 1)$. -/
theorem card_oddSingleCycle_hasCyclicFactor_eq_symmRefinedEulerian {n d j : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) (hd : 2 * d < n) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦
      (orbitFinset σ ⟨0, by omega⟩).card = n ∧ spiroStat σ = d ∧
        HasCyclicFactor σ [⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨j - 1, by omega⟩]).card =
      symmRefinedEulerian ((n : ℤ) - 2) ((d : ℤ) - 1) ((j : ℤ) - 1) := by
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hm_odd : Odd m := ⟨k - 1, by omega⟩
  have hbij : (Finset.univ.filter fun σ : Perm (Fin (m + 2)) ↦
      (orbitFinset σ ⟨0, by omega⟩).card = m + 2 ∧ spiroStat σ = d ∧
        HasCyclicFactor σ [⟨0, by omega⟩, ⟨m + 2 - 1, by omega⟩, ⟨j - 1, by omega⟩]).card =
      (Finset.univ.filter fun τ : Perm (Fin (m + 1)) ↦
        min (τ.descentCount + 1) (m + 1 - τ.descentCount) = d ∧
          τ (Fin.last m) = 0 ∧ τ 0 = ⟨j - 1, by omega⟩).card := by
    symm
    refine Finset.card_bij (fun τ _ ↦ fullCycleOfPerm τ) ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_filter] at hτ ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from rfl, orbitFinset_fullCycleOfPerm]
        simp
      · rw [spiroStat_fullCycleOfPerm, hτ.2.1]
      · exact (hasCyclicFactor_fullCycleOfPerm_iff τ hj2 (by omega)).mpr hτ.2.2
    · intro τ₁ _ τ₂ _ h
      exact fullCycleOfPerm_injective h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨τ, rfl⟩ := exists_fullCycleOfPerm_eq (by simpa using hσ.2.1)
      refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · rw [← spiroStat_fullCycleOfPerm]; exact hσ.2.2.1
      · exact (hasCyclicFactor_fullCycleOfPerm_iff τ hj2 (by omega)).mp hσ.2.2.2
  rw [hbij]
  obtain ⟨q, rfl⟩ := hm_odd
  rcases q with _ | q'
  · have hj_eq : j = 2 := by omega
    subst hj_eq
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have h0 : (Finset.univ.filter fun τ : Perm (Fin 2) ↦
          min (τ.descentCount + 1) (2 - τ.descentCount) = 0 ∧
            τ (Fin.last 1) = 0 ∧ τ 0 = 1).card = 0 := by decide
      exact h0.trans (symmRefinedEulerian_eq_zero_of_not_bounds (by omega)).symm
    · have h1 : (Finset.univ.filter fun τ : Perm (Fin 2) ↦
          min (τ.descentCount + 1) (2 - τ.descentCount) = 1 ∧
            τ (Fin.last 1) = 0 ∧ τ 0 = 1).card = 1 := by decide
      exact h1.trans symmRefinedEulerian_one_zero_one.symm
  · set r : ℕ := 2 * (q' + 1)
    have hr_pos : 1 ≤ r := by omega
    have hr_even : Even r := ⟨q' + 1, by omega⟩
    change (Finset.univ.filter fun τ : Perm (Fin (r + 2)) ↦
        min (τ.descentCount + 1) (r + 2 - τ.descentCount) = d ∧
          τ (Fin.last (r + 1)) = 0 ∧ τ 0 = ⟨j - 1, by omega⟩).card =
        symmRefinedEulerian (((r + 1 + 2 : ℕ) : ℤ) - 2) ((d : ℤ) - 1) ((j : ℤ) - 1)
    have hbij2 : (Finset.univ.filter fun τ : Perm (Fin (r + 2)) ↦
        min (τ.descentCount + 1) (r + 2 - τ.descentCount) = d ∧
          τ (Fin.last (r + 1)) = 0 ∧ τ 0 = ⟨j - 1, by omega⟩).card =
        (Finset.univ.filter fun π : Perm (Fin (r + 1)) ↦
          min (π.descentCount + 2) (r + 1 - π.descentCount) = d ∧
            (π ⟨0, by omega⟩ : ℕ) + 1 = j - 1).card := by
      symm
      refine Finset.card_bij (fun π _ ↦ snocZero π) ?_ ?_ ?_
      · intro π hπ
        rw [Finset.mem_filter] at hπ ⊢
        refine ⟨Finset.mem_univ _, ?_, snocZero_last π, ?_⟩
        · rw [descentCount_snocZero]
          have hle := π.descentCount_le_pred
          have : r + 2 - (π.descentCount + 1) = r + 1 - π.descentCount := by omega
          rw [this, hπ.2.1]
        · change snocZero π (0 : Fin (r + 1)).castSucc = _
          rw [snocZero_castSucc]
          ext; simpa using hπ.2.2
      · intro π₁ _ π₂ _ h
        exact snocZero_injective h
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        obtain ⟨π, rfl⟩ := exists_snocZero_eq hτ.2.2.1
        refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · have h1 := hτ.2.1
          rw [descentCount_snocZero] at h1
          have hle := π.descentCount_le_pred
          rwa [show r + 2 - (π.descentCount + 1) = r + 1 - π.descentCount by omega] at h1
        · have h0 : snocZero π (0 : Fin (r + 1)).castSucc = ⟨j - 1, by omega⟩ := hτ.2.2.2
          rw [snocZero_castSucc, Fin.ext_iff] at h0
          simpa using h0
    rw [hbij2, show (((r + 1 + 2 : ℕ) : ℤ) - 2) = ((r + 1 : ℕ) : ℤ) by omega,
      show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega, symmRefinedEulerian_def]
    rcases d with _ | _ | d''
    · rw [Finset.card_eq_zero.mpr, refinedEulerian_eq_zero_of_not_bounds (by omega),
        refinedEulerian_eq_zero_of_not_bounds (by omega)]
      rw [Finset.filter_eq_empty_iff]
      intro π _ ⟨hmin, _⟩
      have hle := π.descentCount_le_pred
      omega
    · rw [show ((r + 1 : ℕ) : ℤ) - (((0 + 1 : ℕ) : ℤ) - 1) - 1 = (r : ℤ) by omega,
        show (((0 + 1 : ℕ) : ℤ) - 1 - 1) = -1 by omega,
        refinedEulerian_eq_zero_of_not_bounds (d := -1) (by omega), add_zero,
        refinedEulerian_natCast (Nat.succ_pos r) r (by omega) (by omega)]
      congr 1; ext π
      have hle := π.descentCount_le_pred
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hm, h0⟩ ↦ ⟨by omega, h0⟩, fun ⟨hdes, h0⟩ ↦ ⟨by omega, h0⟩⟩
    · have hiff : ∀ π : Perm (Fin (r + 1)),
          min (π.descentCount + 2) (r + 1 - π.descentCount) = d'' + 2 ↔
            π.descentCount = r - 1 - d'' ∨ π.descentCount = d'' := fun π ↦ by
        have hle := π.descentCount_le_pred
        omega
      have hne : r - 1 - d'' ≠ d'' := by
        obtain ⟨s, hs⟩ := hr_even
        omega
      have hsplit : (Finset.univ.filter fun π : Perm (Fin (r + 1)) ↦
          min (π.descentCount + 2) (r + 1 - π.descentCount) = d'' + 2 ∧
            (π ⟨0, by omega⟩ : ℕ) + 1 = j - 1) =
          (Finset.univ.filter fun π : Perm (Fin (r + 1)) ↦
            π.descentCount = r - 1 - d'' ∧ (π ⟨0, by omega⟩ : ℕ) + 1 = j - 1) ∪
          (Finset.univ.filter fun π : Perm (Fin (r + 1)) ↦
            π.descentCount = d'' ∧ (π ⟨0, by omega⟩ : ℕ) + 1 = j - 1) := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hiff]
        tauto
      have hdisj : _root_.Disjoint
          (Finset.univ.filter fun π : Perm (Fin (r + 1)) ↦
            π.descentCount = r - 1 - d'' ∧ (π ⟨0, by omega⟩ : ℕ) + 1 = j - 1)
          (Finset.univ.filter fun π : Perm (Fin (r + 1)) ↦
            π.descentCount = d'' ∧ (π ⟨0, by omega⟩ : ℕ) + 1 = j - 1) :=
        Finset.disjoint_left.mpr fun π h₁ h₂ ↦
          hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        show ((r + 1 : ℕ) : ℤ) - (((d'' + 2 : ℕ) : ℤ) - 1) - 1 =
          ((r - 1 - d'' : ℕ) : ℤ) by omega,
        show (((d'' + 2 : ℕ) : ℤ) - 1 - 1) = ((d'' : ℕ) : ℤ) by omega,
        refinedEulerian_natCast (Nat.succ_pos r) (r - 1 - d'') (by omega) (by omega),
        refinedEulerian_natCast (Nat.succ_pos r) d'' (by omega) (by omega)]


end Papers.arxiv_2102_08508

end
