module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, "Connecting two types of
   representations of a permutation of Fq", arXiv:2103.09064, https://arxiv.org/abs/2103.09064,
   DOI: https://doi.org/10.1016/j.disc.2019.111793. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09064.Basic

import Mathlib.Data.Fintype.Card

/-!
# Connecting Two Types of Representations of a Permutation of `𝔽_q`: The Main Bijection

This file proves Section 3 and Theorem `` of Zhiguo Ding,
*Connecting two types of representations of a permutation of `𝔽_q`* (`arXiv:2103.09064`,
DOI `10.1016/j.disc.2019.111793`).

## Main declarations

- `mapG_comp_mapF`, `mapF_comp_mapG`, `mapEquiv` (``): the maps
  `mapF, mapG : (Fin k → F) → (Fin k → F)` are inverse bijections.
- `algWord_eq_combMobius_mul_combWord` (``):
  `x^{q - 2} ∘ (x - a_k) ∘ ⋯ ∘ x^{q - 2} ∘ (x - a_1) = ν(x) ∘ (b_1, ∞) ∘ ⋯ ∘ (b_k, ∞)`
  where `b = mapF a` and `ν = combMobius a`.
- `combWord_eq_algMobius_mul_algWord` (``):
  `(b_1, ∞) ∘ ⋯ ∘ (b_k, ∞) = μ(x) ∘ x^{q - 2} ∘ (x - a_k) ∘ ⋯ ∘ x^{q - 2} ∘ (x - a_1)`
  where `a = mapG b` and `μ = algMobius a`.
- `repMapF`, `repMapG`, `repEquiv`, `card_algRep_eq_card_combRep` (``): natural
  inverse bijections `𝒜_{σ, k} ≃ 𝒞_{σ, k}` and equality of cardinalities.

## Source correspondence

- Theorem `` (`main.tex:192-220`): `mapG_comp_mapF`, `mapF_comp_mapG`, `mapEquiv`.
- Theorem `` (`main.tex:222-277`): `algWord_eq_combMobius_mul_combWord`.
- Theorem `` (`main.tex:279-335`): `combWord_eq_algMobius_mul_algWord`.
- Theorem `` (`main.tex:93-102, 357-383`): `repEquiv`,
  `card_algRep_eq_card_combRep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_09064

open scoped MatrixGroups
open OnePoint

section InverseMaps

variable {F : Type*} [Field F] [Fintype F]

/-- Key induction in the proof of Theorem ``: for `b = mapF a`,
`Φ^j(b)_i = c_{i + j, i + 1}` (0-indexed: `phiIter j hj (mapF a) i = cCoeff a ⟨i + j, _⟩ (i + 1)`).
-/
private theorem phiIter_mapF_eq_cCoeff (hq : 2 < Fintype.card F) {k : ℕ} (a : Fin k → F) :
    ∀ (j : ℕ) (hj : j ≤ k) (i : Fin (k - j)),
      phiIter j hj (mapF a) i = cCoeff a ⟨i.1 + j, by omega⟩ (i.1 + 1) := by
  intro j
  induction j with
  | zero =>
    intro hj i
    rw [phiIter_zero, mapF_def]
    congr 1
  | succ j ih =>
    intro hj i
    rw [phiIter_succ_apply]
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    rw [ih hj' ⟨i.1 + 1, by omega⟩, ih hj' ⟨0, by omega⟩]
    have hidx : (⟨i.1 + 1 + j, by omega⟩ : Fin k) = ⟨i.1 + (j + 1), by omega⟩ := by
      ext; dsimp; omega
    have h1 : cCoeff a ⟨0 + j, by omega⟩ (0 + 1) = a ⟨j, by omega⟩ := by
      simpa using cCoeff_one a hq ⟨j, by omega⟩
    rw [h1, hidx]
    have hstep := cCoeff_succ a ⟨i.1 + (j + 1), by omega⟩ (j := i.1 + 1) (by dsimp; omega)
    have hsub : (⟨i.1 + (j + 1) - (i.1 + 1), by omega⟩ : Fin k) = ⟨j, by omega⟩ := by
      ext; dsimp; omega
    rw [hsub] at hstep
    have hdiff : cCoeff a ⟨i.1 + (j + 1), by omega⟩ (i.1 + 2) - a ⟨j, by omega⟩ =
        (cCoeff a ⟨i.1 + (j + 1), by omega⟩ (i.1 + 1)) ^ (Fintype.card F - 2) := by
      rw [hstep, add_sub_cancel_right]
    rw [show i.1 + 1 + 1 = i.1 + 2 by omega, hdiff,
      pow_card_sub_two_eq_inv hq, pow_card_sub_two_eq_inv hq, inv_inv]

/-- Theorem `` (left inverse): `G ∘ F = id` on `𝔽_q^k`. -/
theorem mapG_comp_mapF (hq : 2 < Fintype.card F) {k : ℕ} (a : Fin k → F) :
    mapG (mapF a) = a := by
  ext i
  rw [mapG_def, phiIter_mapF_eq_cCoeff hq a i.1 (Nat.le_of_lt i.2) ⟨0, by omega⟩]
  simpa using cCoeff_one a hq i

/-- Theorem `` (right inverse): `F ∘ G = id` on `𝔽_q^k`. -/
theorem mapF_comp_mapG (hq : 2 < Fintype.card F) {k : ℕ} (b : Fin k → F) :
    mapF (mapG b) = b := by
  have hF_inj : Function.Injective (mapF (F := F) (k := k)) :=
    Function.LeftInverse.injective (mapG_comp_mapF hq)
  have hF_surj : Function.Surjective (mapF (F := F) (k := k)) :=
    Finite.injective_iff_surjective.mp hF_inj
  obtain ⟨a, rfl⟩ := hF_surj b
  rw [mapG_comp_mapF hq]

/-- Theorem ``: `F` and `G` form inverse bijections on `𝔽_q^k`. -/
def mapEquiv (hq : 2 < Fintype.card F) (k : ℕ) : (Fin k → F) ≃ (Fin k → F) where
  toFun := mapF
  invFun := mapG
  left_inv := mapG_comp_mapF hq
  right_inv := mapF_comp_mapG hq

@[simp]
theorem mapEquiv_apply (hq : 2 < Fintype.card F) {k : ℕ} (a : Fin k → F) :
    mapEquiv hq k a = mapF a := by
  rfl

@[simp]
theorem mapEquiv_symm_apply (hq : 2 < Fintype.card F) {k : ℕ} (b : Fin k → F) :
    (mapEquiv hq k).symm b = mapG b := by
  rfl

/-- `cCoeff` depends only on the prefix of `a` up to index `i`. -/
private theorem cCoeff_castSucc {k : ℕ} (a : Fin (k + 1) → F) (i : Fin k) :
    ∀ j : ℕ, cCoeff (fun m ↦ a m.castSucc) i j = cCoeff a i.castSucc j := by
  intro j
  induction j with
  | zero =>
    rw [cCoeff_zero, cCoeff_zero]
  | succ j ih =>
    by_cases hj : j ≤ i.1
    · rw [cCoeff_succ _ _ hj, cCoeff_succ _ _ (by simpa using hj), ih]
      rfl
    · have hj' : i.1 < j := Nat.lt_of_not_le hj
      rw [cCoeff_succ_of_gt _ _ hj', cCoeff_succ_of_gt _ _ (by simpa using hj')]

/-- Restriction of `mapF` to the prefix `fun i ↦ a i.castSucc`. -/
private theorem mapF_castSucc {k : ℕ} (a : Fin (k + 1) → F) (i : Fin k) :
    mapF (fun m ↦ a m.castSucc) i = mapF a i.castSucc := by
  rw [mapF_def, mapF_def, cCoeff_castSucc]
  rfl

/-- Shift property of `phiIter`: `Φ^j(Φ(b)) = Φ^{j+1}(b)`. -/
private theorem phiIter_phiStep {k : ℕ} (b : Fin (k + 1) → F) :
    ∀ (j : ℕ) (hj : j ≤ k) (i : Fin (k - j)),
      phiIter j hj (phiStep b) i =
        phiIter (j + 1) (Nat.succ_le_succ hj) b ⟨i.1, by omega⟩ := by
  intro j
  induction j with
  | zero =>
    intro hj i
    rw [phiIter_zero, phiIter_succ_apply, phiStep_apply, phiIter_zero]
    rfl
  | succ j ih =>
    intro hj i
    rw [phiIter_succ_apply, phiIter_succ_apply]
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    rw [ih hj' ⟨i.1 + 1, by omega⟩, ih hj' ⟨0, by omega⟩]

/-- Shift property of `mapG`: `mapG (phiStep b) i = mapG b i.succ`. -/
private theorem mapG_phiStep {k : ℕ} (b : Fin (k + 1) → F) (i : Fin k) :
    mapG (phiStep b) i = mapG b i.succ := by
  rw [mapG_def, mapG_def]
  exact phiIter_phiStep b i.1 (Nat.le_of_lt i.2) ⟨0, by omega⟩

end InverseMaps

section MainRecipes

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Shifting a `2`-cycle `(c, ∞)` past `algWord` of length `m`, matching the telescoping claim
`λ_{i+1} ∘ (c_{k, k - i}, ∞) ∘ ρ_i = λ_i ∘ (c_{k, k - i + 1}, ∞) ∘ ρ_{i - 1}` in the proof of
Theorem ``. -/
private theorem swapInfty_mul_algWord_prefix (hq : 2 < Fintype.card F) {k : ℕ}
    (a : Fin (k + 1) → F) :
    ∀ (m : ℕ) (hm : m ≤ k),
      swapInfty (cCoeff a (Fin.last k) (k + 1 - m)) *
          algWord hq (fun i : Fin m ↦ a ⟨i.1, by omega⟩) =
        algWord hq (fun i : Fin m ↦ a ⟨i.1, by omega⟩) *
          swapInfty (cCoeff a (Fin.last k) (k + 1)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp
  | succ m ih =>
    intro hm
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hstep : cCoeff a (Fin.last k) (k + 1 - m) =
        (cCoeff a (Fin.last k) (k - m)) ^ (Fintype.card F - 2) + a ⟨m, by omega⟩ := by
      have heq : k + 1 - m = (k - m) + 1 := by omega
      rw [heq, cCoeff_succ a (Fin.last k) (by dsimp; omega)]
      congr 2
      ext
      dsimp
      omega
    have hswap1 :
        swapInfty (cCoeff a (Fin.last k) (k - m)) * powSubTwoPerm hq =
          powSubTwoPerm hq *
            swapInfty ((cCoeff a (Fin.last k) (k - m)) ^ (Fintype.card F - 2)) := by
      have hcomm := powSubTwoPerm_mul_swapInfty hq
        ((cCoeff a (Fin.last k) (k - m)) ^ (Fintype.card F - 2))
      have hinv :
          ((cCoeff a (Fin.last k) (k - m)) ^ (Fintype.card F - 2)) ^ (Fintype.card F - 2) =
            cCoeff a (Fin.last k) (k - m) := by
        rw [pow_card_sub_two_eq_inv hq, pow_card_sub_two_eq_inv hq, inv_inv]
      rw [hinv] at hcomm
      exact hcomm.symm
    have hswap2 :
        swapInfty ((cCoeff a (Fin.last k) (k - m)) ^ (Fintype.card F - 2)) *
            subPerm (a ⟨m, by omega⟩) =
          subPerm (a ⟨m, by omega⟩) * swapInfty (cCoeff a (Fin.last k) (k + 1 - m)) := by
      have hcomm := subPerm_mul_swapInfty (a ⟨m, by omega⟩) (cCoeff a (Fin.last k) (k + 1 - m))
      have hsub : cCoeff a (Fin.last k) (k + 1 - m) - a ⟨m, by omega⟩ =
          (cCoeff a (Fin.last k) (k - m)) ^ (Fintype.card F - 2) := by
        rw [hstep, add_sub_cancel_right]
      rw [hsub] at hcomm
      exact hcomm.symm
    have halg : algWord hq (fun i : Fin (m + 1) ↦ a ⟨i.1, by omega⟩) =
        powSubTwoPerm hq * subPerm (a ⟨m, by omega⟩) *
          algWord hq (fun i : Fin m ↦ a ⟨i.1, by omega⟩) := by
      rw [algWord_succ]
      rfl
    rw [show k + 1 - (m + 1) = k - m by omega, halg]
    calc
      swapInfty (cCoeff a (Fin.last k) (k - m)) *
          (powSubTwoPerm hq * subPerm (a ⟨m, by omega⟩) *
            algWord hq (fun i : Fin m ↦ a ⟨i.1, by omega⟩))
        = (swapInfty (cCoeff a (Fin.last k) (k - m)) * powSubTwoPerm hq) *
            subPerm (a ⟨m, by omega⟩) * algWord hq (fun i : Fin m ↦ a ⟨i.1, by omega⟩) := by group
      _ = powSubTwoPerm hq *
            (swapInfty ((cCoeff a (Fin.last k) (k - m)) ^ (Fintype.card F - 2)) *
              subPerm (a ⟨m, by omega⟩)) *
            algWord hq (fun i : Fin m ↦ a ⟨i.1, by omega⟩) := by rw [hswap1]; group
      _ = powSubTwoPerm hq * subPerm (a ⟨m, by omega⟩) *
            (swapInfty (cCoeff a (Fin.last k) (k + 1 - m)) *
              algWord hq (fun i : Fin m ↦ a ⟨i.1, by omega⟩)) := by rw [hswap2]; group
      _ = powSubTwoPerm hq * subPerm (a ⟨m, by omega⟩) *
            algWord hq (fun i : Fin m ↦ a ⟨i.1, by omega⟩) *
            swapInfty (cCoeff a (Fin.last k) (k + 1)) := by rw [ih hm']; group

/-- Theorem ``: for any `a : Fin k → F`, with `b := mapF a`,
`x^{q - 2} ∘ (x - a_k) ∘ ⋯ ∘ x^{q - 2} ∘ (x - a_1) = ν(x) ∘ (b_1, ∞) ∘ ⋯ ∘ (b_k, ∞)`
where `ν(x) = x⁻¹ ∘ (x - a_k) ∘ ⋯ ∘ x⁻¹ ∘ (x - a_1)` (`combMobius a`). -/
theorem algWord_eq_combMobius_mul_combWord (hq : 2 < Fintype.card F) :
    ∀ {k : ℕ} (a : Fin k → F),
      algWord hq a = pglPerm (combMobius a) * combWord (mapF a) := by
  intro k
  induction k with
  | zero =>
    intro a
    simp
  | succ k ih =>
    intro a
    rw [algWord_succ, combMobius_succ, combWord_snoc, map_mul, map_mul]
    have hstep1 :
        powSubTwoPerm hq * subPerm (a (Fin.last k)) =
          invPerm * subPerm (a (Fin.last k)) * swapInfty (cCoeff a (Fin.last k) 1) := by
      rw [cCoeff_one a hq (Fin.last k)]
      have hbasic : powSubTwoPerm hq = invPerm * swapInfty (0 : F) :=
        (invPerm_mul_swapInfty_zero hq).symm
      have hcomm : swapInfty (0 : F) * subPerm (a (Fin.last k)) =
          subPerm (a (Fin.last k)) * swapInfty (a (Fin.last k)) := by
        have h := subPerm_mul_swapInfty (a (Fin.last k)) (a (Fin.last k))
        rw [sub_self] at h
        exact h.symm
      rw [hbasic, mul_assoc, hcomm, ← mul_assoc]
    have hprefix :
        (fun i : Fin k ↦ a ⟨i.1, by omega⟩) = (fun i : Fin k ↦ a i.castSucc) := rfl
    have hshift := swapInfty_mul_algWord_prefix hq a k (le_refl k)
    rw [show k + 1 - k = 1 by omega, hprefix] at hshift
    have hbk : cCoeff a (Fin.last k) (k + 1) = mapF a (Fin.last k) := by
      rw [mapF_def]; rfl
    have hprefixF : (fun i : Fin k ↦ mapF a i.castSucc) = mapF (fun i : Fin k ↦ a i.castSucc) := by
      ext i
      exact (mapF_castSucc a i).symm
    calc
      powSubTwoPerm hq * subPerm (a (Fin.last k)) * algWord hq (fun i ↦ a i.castSucc)
        = (invPerm * subPerm (a (Fin.last k))) *
            (swapInfty (cCoeff a (Fin.last k) 1) * algWord hq (fun i ↦ a i.castSucc)) := by
              rw [hstep1]; group
      _ = (invPerm * subPerm (a (Fin.last k))) *
            (algWord hq (fun i ↦ a i.castSucc) * swapInfty (mapF a (Fin.last k))) := by
              rw [hshift, hbk]
      _ = (pglPerm invPGL * pglPerm (subPGL (a (Fin.last k))) *
            pglPerm (combMobius (fun i ↦ a i.castSucc))) *
            (combWord (fun i ↦ mapF a i.castSucc) * swapInfty (mapF a (Fin.last k))) := by
              rw [ih (fun i ↦ a i.castSucc), ← invPerm_def, ← subPerm_def, ← hprefixF]
              group

/-- Shifting `x^{q - 2} ∘ (x - b_0)` past a combinatorial word `(c_0, ∞) ∘ ⋯ ∘ (c_{m-1}, ∞)`,
matching the telescoping claim `γ_i ∘ θ_i = γ_{i+1} ∘ θ_{i+1}` in the proof of
Theorem ``. -/
private theorem powSubTwo_sub_mul_combWord (hq : 2 < Fintype.card F) (b0 : F) :
    ∀ {m : ℕ} (c : Fin m → F),
      powSubTwoPerm hq * subPerm b0 * combWord c =
        combWord (fun i ↦ (c i - b0) ^ (Fintype.card F - 2)) *
          (powSubTwoPerm hq * subPerm b0) := by
  intro m
  induction m with
  | zero =>
    intro c
    simp
  | succ m ih =>
    intro c
    rw [combWord_succ, combWord_succ]
    calc
      powSubTwoPerm hq * subPerm b0 * (swapInfty (c 0) * combWord (fun i ↦ c i.succ))
        = powSubTwoPerm hq * (subPerm b0 * swapInfty (c 0)) * combWord (fun i ↦ c i.succ) := by
            group
      _ = (powSubTwoPerm hq * swapInfty (c 0 - b0)) * subPerm b0 *
            combWord (fun i ↦ c i.succ) := by
            rw [subPerm_mul_swapInfty]; group
      _ = swapInfty ((c 0 - b0) ^ (Fintype.card F - 2)) *
            (powSubTwoPerm hq * subPerm b0 * combWord (fun i ↦ c i.succ)) := by
            rw [powSubTwoPerm_mul_swapInfty]; group
      _ = swapInfty ((c 0 - b0) ^ (Fintype.card F - 2)) *
            combWord (fun i ↦ (c i.succ - b0) ^ (Fintype.card F - 2)) *
            (powSubTwoPerm hq * subPerm b0) := by
            rw [ih (fun i ↦ c i.succ)]; group

/-- Helper lemma: splitting `algWord` at the right-most (first-applied) factor `a 0`. -/
private theorem algWord_cons (hq : 2 < Fintype.card F) {k : ℕ} (a : Fin (k + 1) → F) :
    algWord hq a = algWord hq (fun i ↦ a i.succ) * (powSubTwoPerm hq * subPerm (a 0)) := by
  induction k with
  | zero =>
    simp [algWord_succ]
  | succ k ih =>
    rw [algWord_succ, ih (fun i ↦ a i.castSucc), algWord_succ hq (fun j ↦ a j.succ)]
    have hsucc_cast :
        (fun i : Fin k ↦ a i.succ.castSucc) = (fun i : Fin k ↦ a i.castSucc.succ) := by
      ext i; rfl
    have hlast : a (Fin.last (k + 1)) = a (Fin.last k).succ := rfl
    have hzero : a (Fin.castSucc 0) = a 0 := rfl
    rw [hsucc_cast, hlast, hzero]
    group

/-- Theorem ``: for any `b : Fin k → F`, with `a := mapG b`,
`(b_1, ∞) ∘ ⋯ ∘ (b_k, ∞) = μ(x) ∘ x^{q - 2} ∘ (x - a_k) ∘ ⋯ ∘ x^{q - 2} ∘ (x - a_1)`
where `μ(x) = (x + a_1) ∘ x⁻¹ ∘ ⋯ ∘ (x + a_k) ∘ x⁻¹` (`algMobius a`). -/
theorem combWord_eq_algMobius_mul_algWord (hq : 2 < Fintype.card F) :
    ∀ {k : ℕ} (b : Fin k → F),
      combWord b = pglPerm (algMobius (mapG b)) * algWord hq (mapG b) := by
  intro k
  induction k with
  | zero =>
    intro b
    simp
  | succ k ih =>
    intro b
    have ha0 : mapG b 0 = b 0 := by
      rw [mapG_def]
      exact congrFun (phiIter_zero b) 0
    have hsucc : (fun i : Fin k ↦ mapG b i.succ) = mapG (phiStep b) := by
      ext i
      exact (mapG_phiStep b i).symm
    have hphi : (fun i : Fin k ↦ (b i.succ - b 0) ^ (Fintype.card F - 2)) = phiStep b := by
      ext i
      rw [phiStep_apply]
    rw [combWord_succ, swapInfty_eq_addInv_mul_powSubTwo_mul_sub hq (b 0),
      algMobius_succ, algWord_cons hq, ha0, hsucc, map_mul, map_mul]
    calc
      addPerm (b 0) * invPerm * powSubTwoPerm hq * subPerm (b 0) *
          combWord (fun i ↦ b i.succ)
        = (addPerm (b 0) * invPerm) *
            (powSubTwoPerm hq * subPerm (b 0) * combWord (fun i ↦ b i.succ)) := by group
      _ = (addPerm (b 0) * invPerm) *
            (combWord (phiStep b) * (powSubTwoPerm hq * subPerm (b 0))) := by
            rw [powSubTwo_sub_mul_combWord hq (b 0) (fun i ↦ b i.succ), hphi]
      _ = pglPerm (addPGL (b 0)) * pglPerm invPGL * pglPerm (algMobius (mapG (phiStep b))) *
            (algWord hq (mapG (phiStep b)) * (powSubTwoPerm hq * subPerm (b 0))) := by
            rw [ih (phiStep b), ← addPerm_def, ← invPerm_def]
            group

/-- Forward map `ℱ : 𝒜_{σ, k} → 𝒞_{σ, k}` induced by Theorem ``. -/
noncomputable def repMapF (hq : 2 < Fintype.card F) (σ : Equiv.Perm (OnePoint F)) (k : ℕ) :
    AlgRep hq σ k → CombRep σ k :=
  fun r ↦
    { mobius := r.mobius * combMobius r.shifts
      points := mapF r.shifts
      eq_perm := r.eq_perm.trans <| by
        rw [algWord_eq_combMobius_mul_combWord hq r.shifts, map_mul, mul_assoc] }

/-- Inverse map `𝒢 : 𝒞_{σ, k} → 𝒜_{σ, k}` induced by Theorem ``. -/
noncomputable def repMapG (hq : 2 < Fintype.card F) (σ : Equiv.Perm (OnePoint F)) (k : ℕ) :
    CombRep σ k → AlgRep hq σ k :=
  fun r ↦
    { mobius := r.mobius * algMobius (mapG r.points)
      shifts := mapG r.points
      eq_perm := r.eq_perm.trans <| by
        rw [combWord_eq_algMobius_mul_algWord hq r.points, map_mul, mul_assoc] }

/-- Theorem ``: for any `k : ℕ` (in particular any positive integer `k`) and any
permutation `σ` of `ℙ¹(𝔽_q)` (`q > 2`), `ℱ` and `𝒢` are natural inverse bijections between
`𝒜_{σ, k}` and `𝒞_{σ, k}`. -/
noncomputable def repEquiv (hq : 2 < Fintype.card F) (σ : Equiv.Perm (OnePoint F)) (k : ℕ) :
    AlgRep hq σ k ≃ CombRep σ k where
  toFun := repMapF hq σ k
  invFun := repMapG hq σ k
  left_inv := fun r ↦ by
    ext
    · dsimp [repMapF, repMapG]
      rw [mapG_comp_mapF hq, mul_assoc, combMobius_mul_algMobius, mul_one]
    · dsimp [repMapF, repMapG]
      exact congrFun (mapG_comp_mapF hq r.shifts) _
  right_inv := fun r ↦ by
    ext
    · dsimp [repMapF, repMapG]
      rw [mul_assoc, algMobius_mul_combMobius, mul_one]
    · dsimp [repMapF, repMapG]
      exact congrFun (mapF_comp_mapG hq r.points) _

@[simp]
theorem repEquiv_apply (hq : 2 < Fintype.card F) (σ : Equiv.Perm (OnePoint F)) (k : ℕ)
    (r : AlgRep hq σ k) :
    repEquiv hq σ k r = repMapF hq σ k r := by
  rfl

@[simp]
theorem repEquiv_symm_apply (hq : 2 < Fintype.card F) (σ : Equiv.Perm (OnePoint F)) (k : ℕ)
    (r : CombRep σ k) :
    (repEquiv hq σ k).symm r = repMapG hq σ k r := by
  rfl

/-- Theorem `` (cardinality corollary): the finite sets `𝒜_{σ, k}` and `𝒞_{σ, k}`
have the same cardinality. -/
theorem card_algRep_eq_card_combRep (hq : 2 < Fintype.card F)
    (σ : Equiv.Perm (OnePoint F)) (k : ℕ) :
    Fintype.card (AlgRep hq σ k) = Fintype.card (CombRep σ k) :=
  Fintype.card_congr (repEquiv hq σ k)

end MainRecipes

end Papers.arxiv_2103_09064
