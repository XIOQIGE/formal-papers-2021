module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.SymmetryFactorization

import Mathlib.Data.List.Perm.Basic

/-!
# 2×2 Primal Refinement in the Characteristic-Symbol Quotient Monoid

This module proves the 2×2 primal refinement property on `CharSymbolQuot N` for all `N : ℕ`,
supporting unconditional unique prime factorization in Section 5.6 of Seung-Yeal Ha, Dohyun Kim,
and Hansol Park, *An algebraic approach for the weak coupling of multiple Lohe tensor models*
(`arXiv:2112.14272v1`). Because `CharSymbolQuot 1` is non-cancellative, unique prime factorization
cannot be deduced directly from Johnson's cancellative Lemma 5.5; instead we decompose any index
shuffling `(A * B)^σ = C * D` into four block sectors `(X, Y, Z, W)` across size vectors, coupling
tensors, unit-norm initial tensors, and block skew-Hermitian frequency tensors.

## Main declarations

- `Papers.arxiv_2112_14272.CharSymbolQuot.primal_refinement`:
  2×2 primal refinement property
  `a * b = c * d → ∃ x y z w, a = x * y ∧ b = z * w ∧ c = x * z ∧ d = y * w`.

## Source correspondence

- `main.tex` Section 5.6 (lines 1898–1908).

## Source discrepancy notes

- Section 5.6 (`main.tex` lines 1898–1908) deduces unique factorization from Lemma 5.5, which
  assumes cancellativity, whereas `CharSymbolQuot 1` is non-cancellative;
  `primal_refinement` supplies the exact cancellation-free refinement needed for
  `FactorizationBounds`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Primal Refinement Helpers (Permutations, Coupling, Initial Tensors, Frequencies) -/

private lemma getElem_eq_of_list_eq {L₁ L₂ : List ℕ} (h : L₁ = L₂) {i₁ i₂ : ℕ}
    (hi : i₁ = i₂) (h₁ : i₁ < L₁.length) (h₂ : i₂ < L₂.length) : L₁[i₁]'h₁ = L₂[i₂]'h₂ := by
  subst h hi; rfl

private lemma length_eq_of_nodup_mem_fin {m : ℕ} (L : List (Fin m))
    (hnd : L.Nodup) (hmem : ∀ i : Fin m, i ∈ L) : L.length = m := by
  have hfs : L.toFinset = Finset.univ := Finset.ext fun i ↦ by simp [hmem i]
  rw [← List.toFinset_card_of_nodup hnd, hfs, Finset.card_fin]

@[irreducible] private def permOfList {m : ℕ} (L : List (Fin m))
    (hnd : L.Nodup) (hmem : ∀ i : Fin m, i ∈ L) : Equiv.Perm (Fin m) :=
  let hlen := length_eq_of_nodup_mem_fin L hnd hmem
  let g : Fin m → Fin m := fun k ↦ L[k.1]'(hlen.symm ▸ k.2)
  have hinj : Function.Injective g := fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)).symm

private lemma permOfList_symm_val {m : ℕ} (L : List (Fin m))
    (hnd : L.Nodup) (hmem : ∀ i : Fin m, i ∈ L) (k : Fin m) :
    ((permOfList L hnd hmem).symm k).1 =
      (L[k.1]'((length_eq_of_nodup_mem_fin L hnd hmem).symm ▸ k.2)).1 := by
  unfold permOfList; rfl

private lemma permOfList_symm_append_left {m : ℕ} (L₁ L₂ : List (Fin m))
    (hnd : (L₁ ++ L₂).Nodup) (hmem : ∀ i : Fin m, i ∈ L₁ ++ L₂)
    (k : ℕ) (hk : k < L₁.length) (hkm : k < m) :
    (permOfList (L₁ ++ L₂) hnd hmem).symm ⟨k, hkm⟩ = L₁[k]'hk := by
  apply Fin.ext; rw [permOfList_symm_val (L₁ ++ L₂) hnd hmem ⟨k, hkm⟩]
  simp [List.getElem_append_left hk]

private lemma permOfList_symm_append_right {m : ℕ} (L₁ L₂ : List (Fin m))
    (hnd : (L₁ ++ L₂).Nodup) (hmem : ∀ i : Fin m, i ∈ L₁ ++ L₂)
    (k : ℕ) (hk : k < L₂.length) (hkm : L₁.length + k < m) :
    (permOfList (L₁ ++ L₂) hnd hmem).symm ⟨L₁.length + k, hkm⟩ = L₂[k]'hk := by
  apply Fin.ext; rw [permOfList_symm_val (L₁ ++ L₂) hnd hmem ⟨L₁.length + k, hkm⟩]
  simp [List.getElem_append_right (Nat.le_add_right L₁.length k)]

private lemma shuffleSize_permOfList_append {m : ℕ} (s : List ℕ) (hs : s.length = m)
    (L₁ L₂ : List (Fin m)) (hnd : (L₁ ++ L₂).Nodup) (hmem : ∀ i : Fin m, i ∈ L₁ ++ L₂) :
    shuffleSize s (permCast hs.symm (permOfList (L₁ ++ L₂) hnd hmem)) =
      (L₁.map fun i ↦ s[i.1]'(hs.symm ▸ i.2)) ++ (L₂.map fun i ↦ s[i.1]'(hs.symm ▸ i.2)) := by
  have hlen : (L₁ ++ L₂).length = m := length_eq_of_nodup_mem_fin (L₁ ++ L₂) hnd hmem
  refine List.ext_getElem (by simpa [shuffleSize_length, hs] using hlen.symm) fun k hk₁ hk₂ ↦ ?_
  rw [shuffleSize_getElem]; simp only [permCast_symm, permCast_apply, Fin.val_cast]
  have hk_m : k < m := hs ▸ (shuffleSize_length s _ ▸ hk₁)
  simp only [← List.map_append, List.getElem_map]
  exact getElem_eq_of_list_eq rfl (permOfList_symm_val (L₁ ++ L₂) hnd hmem ⟨k, hk_m⟩) _ _

private def middleSwapPerm (a b c d : ℕ) : Equiv.Perm (Fin ((a + b) + (c + d))) where
  toFun r := ⟨if r.1 < a then r.1 else if r.1 < a + b then r.1 + c
    else if r.1 < a + b + c then r.1 - b else r.1, by split_ifs <;> omega⟩
  invFun r := ⟨if r.1 < a then r.1 else if r.1 < a + c then r.1 + b
    else if r.1 < a + c + b then r.1 - c else r.1, by split_ifs <;> omega⟩
  left_inv r := Fin.ext (by dsimp only; split_ifs <;> omega)
  right_inv r := Fin.ext (by dsimp only; split_ifs <;> omega)

private lemma middleSwapPerm_apply_val (a b c d : ℕ) (r : Fin ((a + b) + (c + d))) :
    (middleSwapPerm a b c d r).1 = if r.1 < a then r.1 else if r.1 < a + b then r.1 + c
      else if r.1 < a + b + c then r.1 - b else r.1 := rfl

private lemma middleSwapPerm_symm_val (a b c d : ℕ) (r : Fin ((a + b) + (c + d))) :
    ((middleSwapPerm a b c d).symm r).1 = if r.1 < a then r.1 else if r.1 < a + c then r.1 + b
      else if r.1 < a + c + b then r.1 - c else r.1 := rfl

private def sumLeftOf {mC mD : ℕ} : (s : Fin mC ⊕ Fin mD) → s.isLeft = true → Fin mC
  | .inl c, _ => c | .inr _, h => absurd h (by simp)

private def sumRightOf {mC mD : ℕ} : (s : Fin mC ⊕ Fin mD) → s.isRight = true → Fin mD
  | .inl _, h => absurd h (by simp) | .inr d, _ => d

private lemma sumLeftOf_inl {mC mD : ℕ} {s : Fin mC ⊕ Fin mD} (h : s.isLeft = true) :
    Sum.inl (sumLeftOf s h) = s := by
  cases s with | inl _ => rfl | inr _ => exact absurd h (by simp)

private lemma sumRightOf_inr {mC mD : ℕ} {s : Fin mC ⊕ Fin mD} (h : s.isRight = true) :
    Sum.inr (sumRightOf s h) = s := by
  cases s with | inl _ => exact absurd h (by simp) | inr _ => rfl

private lemma mem_append_filter_isLeft_isRight {m α β : ℕ} (g : Fin m → Fin α ⊕ Fin β)
    (i : Fin m) :
    i ∈ (List.finRange m).filter (fun i ↦ (g i).isLeft) ++
      (List.finRange m).filter (fun i ↦ (g i).isRight) := by
  rw [List.mem_append, List.mem_filter, List.mem_filter]; cases g i <;> simp

private lemma nodup_append_filter_sum {m α β : ℕ} (g : Fin m → Fin α ⊕ Fin β) :
    ((List.finRange m).filter (fun i ↦ (g i).isLeft) ++
      (List.finRange m).filter (fun i ↦ (g i).isRight)).Nodup :=
  ((List.nodup_finRange _).filter _).append ((List.nodup_finRange _).filter _) fun i h₁ h₂ ↦ by
    simp only [List.mem_filter, List.mem_finRange, true_and] at h₁ h₂
    cases hg : g i <;> simp [hg] at h₁ h₂

private lemma nodup_map_attach_left {m mC mD : ℕ} {L : List (Fin m)} (hnd : L.Nodup)
    (g : Fin m → Fin mC ⊕ Fin mD) (hg : Function.Injective g)
    (hl : ∀ i ∈ L, (g i).isLeft = true) :
    (L.attach.map fun p ↦ sumLeftOf (g p.1) (hl p.1 p.2)).Nodup :=
  (List.nodup_attach.mpr hnd).map_on fun _ _ _ _ hpq ↦ Subtype.ext <| hg <| by
    have h := congrArg (@Sum.inl (Fin mC) (Fin mD)) hpq
    rwa [sumLeftOf_inl, sumLeftOf_inl] at h

private lemma nodup_map_attach_right {m mC mD : ℕ} {L : List (Fin m)} (hnd : L.Nodup)
    (g : Fin m → Fin mC ⊕ Fin mD) (hg : Function.Injective g)
    (hr : ∀ i ∈ L, (g i).isRight = true) :
    (L.attach.map fun p ↦ sumRightOf (g p.1) (hr p.1 p.2)).Nodup :=
  (List.nodup_attach.mpr hnd).map_on fun _ _ _ _ hpq ↦ Subtype.ext <| hg <| by
    have h := congrArg (@Sum.inr (Fin mC) (Fin mD)) hpq
    rwa [sumRightOf_inr, sumRightOf_inr] at h

private lemma getElem_shuffleSize_apply {s d : List ℕ} {σ : Equiv.Perm (Fin s.length)}
    (hs : shuffleSize s σ = d) (i : Fin s.length) (hi : (σ i).1 < d.length) :
    s[i.1]'i.2 = d[(σ i).1]'hi := by
  have h1 : (shuffleSize s σ)[(σ i).1]'(by rw [shuffleSize_length]; exact (σ i).2) =
      d[(σ i).1]'hi := getElem_eq_of_list_eq hs rfl _ _
  rw [shuffleSize_getElem] at h1
  exact (getElem_eq_of_list_eq rfl (by simp : i.1 = (σ.symm ⟨(σ i).1, (σ i).2⟩).1) _ _).trans h1

private lemma perm_bridge_step {mA mB mC mD rAB lCD : ℕ}
    {σA0 : Equiv.Perm (Fin mA)} {σB0 : Equiv.Perm (Fin mB)}
    {σC0 : Equiv.Perm (Fin mC)} {σD0 : Equiv.Perm (Fin mD)}
    {σ : Equiv.Perm (Fin rAB)} {xa xb xc xd : ℕ}
    (hrank : (xa + xb) + (xc + xd) = rAB) (hmAB : mA + mB = rAB)
    (hrsh : mC + mD = rAB) (hlen : rAB = lCD) (hlCD : mC + mD = lCD)
    (y : Fin rAB) (p : Fin mA ⊕ Fin mB) (q : Fin mC ⊕ Fin mD)
    (hbr : (finSumFinEquiv p).1 =
      (σ.symm (Fin.cast hlen.symm (Fin.cast hlCD (finSumFinEquiv q)))).1)
    (k : ℕ) (hk : k < (xa + xb) + (xc + xd))
    (hk_tau : ((middleSwapPerm xa xb xc xd).symm (Fin.cast hrank.symm y)).1 = k)
    (hk_sum : sumPerm σA0.symm σB0.symm ⟨k, hmAB.symm ▸ (hrank ▸ hk)⟩ = finSumFinEquiv p)
    (hq_sum : sumPerm σC0.symm σD0.symm ⟨y.1, hrsh.symm ▸ y.2⟩ = finSumFinEquiv q) :
    ((permCast hrank (middleSwapPerm xa xb xc xd) * permCast hmAB (sumPerm σA0 σB0)).symm y).1 =
      ((permCast hrsh (sumPerm σC0 σD0) * σ).symm y).1 := by
  change (permCast hmAB (sumPerm σA0 σB0).symm
      (permCast hrank (middleSwapPerm xa xb xc xd).symm y)).1 =
    (σ.symm (permCast hrsh (sumPerm σC0 σD0).symm y)).1
  rw [sumPerm_symm, sumPerm_symm]; simp only [permCast_apply, Fin.val_cast]
  have hsL : Fin.cast hmAB.symm (Fin.cast hrank
      ((middleSwapPerm xa xb xc xd).symm (Fin.cast hrank.symm y))) =
      ⟨k, hmAB.symm ▸ (hrank ▸ hk)⟩ := Fin.ext hk_tau
  rw [hsL, hk_sum, show Fin.cast hrsh.symm y = ⟨y.1, hrsh.symm ▸ y.2⟩ from rfl, hq_sum]
  exact hbr.trans (congrArg (fun z ↦ (σ.symm z).1) (Fin.ext rfl))

private lemma blockPerm_pointwise (sA sB sC sD : List ℕ)
    (σAB : Equiv.Perm (Fin (sA ++ sB).length))
    (hlen_AB_CD : (sA ++ sB).length = (sC ++ sD).length)
    (f : Fin sA.length ⊕ Fin sB.length ≃ Fin sC.length ⊕ Fin sD.length)
    (hσ_br : ∀ p q, f p = q → (finSumFinEquiv p).1 = (σAB.symm (Fin.cast hlen_AB_CD.symm
      (Fin.cast List.length_append.symm (finSumFinEquiv q)))).1)
    (lX lY : List (Fin sA.length)) (lZ lW : List (Fin sB.length))
    (lXC lZC : List (Fin sC.length)) (lYD lWD : List (Fin sD.length))
    (dX dY dZ dW : List ℕ)
    (ha : lX.length = dX.length) (hb : lY.length = dY.length)
    (hc : lZ.length = dZ.length) (hd : lW.length = dW.length)
    (hlXC : lXC.length = dX.length) (hlZC : lZC.length = dZ.length)
    (hlYD : lYD.length = dY.length) (hlWD : lWD.length = dW.length)
    (hmA_eq : dX.length + dY.length = sA.length) (hmB_eq : dZ.length + dW.length = sB.length)
    (hmC_eq : dX.length + dZ.length = sC.length) (hmD_eq : dY.length + dW.length = sD.length)
    {σA0 : Equiv.Perm (Fin sA.length)} {σB0 : Equiv.Perm (Fin sB.length)}
    {σC0 : Equiv.Perm (Fin sC.length)} {σD0 : Equiv.Perm (Fin sD.length)}
    (hA0L : ∀ k (hk : k < lX.length) (hkm : k < sA.length), σA0.symm ⟨k, hkm⟩ = lX[k]'hk)
    (hA0R : ∀ k (hk : k < lY.length) (hkm : lX.length + k < sA.length),
      σA0.symm ⟨lX.length + k, hkm⟩ = lY[k]'hk)
    (hB0L : ∀ k (hk : k < lZ.length) (hkm : k < sB.length), σB0.symm ⟨k, hkm⟩ = lZ[k]'hk)
    (hB0R : ∀ k (hk : k < lW.length) (hkm : lZ.length + k < sB.length),
      σB0.symm ⟨lZ.length + k, hkm⟩ = lW[k]'hk)
    (hC0L : ∀ k (hk : k < lXC.length) (hkm : k < sC.length), σC0.symm ⟨k, hkm⟩ = lXC[k]'hk)
    (hC0R : ∀ k (hk : k < lZC.length) (hkm : lXC.length + k < sC.length),
      σC0.symm ⟨lXC.length + k, hkm⟩ = lZC[k]'hk)
    (hD0L : ∀ k (hk : k < lYD.length) (hkm : k < sD.length), σD0.symm ⟨k, hkm⟩ = lYD[k]'hk)
    (hD0R : ∀ k (hk : k < lWD.length) (hkm : lYD.length + k < sD.length),
      σD0.symm ⟨lYD.length + k, hkm⟩ = lWD[k]'hk)
    (hfpX : ∀ k (hk1 : k < lX.length) (hk2 : k < lXC.length),
      f (.inl (lX[k]'hk1)) = .inl (lXC[k]'hk2))
    (hfpZ : ∀ k (hk1 : k < lZ.length) (hk2 : k < lZC.length),
      f (.inr (lZ[k]'hk1)) = .inl (lZC[k]'hk2))
    (hfpY : ∀ k (hk1 : k < lY.length) (hk2 : k < lYD.length),
      f (.inl (lY[k]'hk1)) = .inr (lYD[k]'hk2))
    (hfpW : ∀ k (hk1 : k < lW.length) (hk2 : k < lWD.length),
      f (.inr (lW[k]'hk1)) = .inr (lWD[k]'hk2))
    (hrank_AB : (dX.length + dY.length) + (dZ.length + dW.length) = (sA ++ sB).length)
    (hmAB : sA.length + sB.length = (sA ++ sB).length)
    (hrsh : sC.length + sD.length = (sA ++ sB).length) :
    permCast hrank_AB (middleSwapPerm dX.length dY.length dZ.length dW.length) *
      permCast hmAB (sumPerm σA0 σB0) = permCast hrsh (sumPerm σC0 σD0) * σAB := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun y ↦ Fin.ext ?_)
  have hy0 : y.1 < sA.length + sB.length := lt_of_lt_of_eq y.2 hmAB.symm
  by_cases hy1 : y.1 < dX.length
  · exact perm_bridge_step hrank_AB hmAB hrsh hlen_AB_CD List.length_append.symm y
      (.inl (lX[y.1]'(ha ▸ hy1))) (.inl (lXC[y.1]'(hlXC ▸ hy1)))
      (hσ_br _ _ (hfpX y.1 (ha ▸ hy1) (hlXC ▸ hy1))) y.1 (by omega)
      (by rw [middleSwapPerm_symm_val]; simp [hy1])
      (by rw [show (⟨y.1, _⟩ : Fin (sA.length + sB.length)) = Fin.castAdd sB.length ⟨y.1, by omega⟩
            from rfl, sumPerm_castAdd, finSumFinEquiv_apply_left, hA0L y.1 (ha ▸ hy1) (by omega)])
      (by rw [show (⟨y.1, _⟩ : Fin (sC.length + sD.length)) = Fin.castAdd sD.length ⟨y.1, by omega⟩
            from rfl, sumPerm_castAdd, finSumFinEquiv_apply_left, hC0L y.1 (hlXC ▸ hy1) (by omega)])
  · by_cases hy2 : y.1 < dX.length + dZ.length
    · let k := y.1 - dX.length
      exact perm_bridge_step hrank_AB hmAB hrsh hlen_AB_CD List.length_append.symm y
        (.inr (lZ[k]'(by omega))) (.inl (lZC[k]'(by omega)))
        (hσ_br _ _ (hfpZ k (by omega) (by omega))) (y.1 + dY.length) (by omega)
        (by rw [middleSwapPerm_symm_val]; simp [hy1, hy2])
        (by rw [show (⟨y.1 + dY.length, _⟩ : Fin (sA.length + sB.length)) =
              Fin.natAdd sA.length ⟨k, by omega⟩ from Fin.ext (by simp [k]; omega),
            sumPerm_natAdd, finSumFinEquiv_apply_right, hB0L k (by omega) (by omega)])
        (by rw [show (⟨y.1, _⟩ : Fin (sC.length + sD.length)) =
              Fin.castAdd sD.length ⟨lXC.length + k, by omega⟩ from
              Fin.ext (by simp [hlXC, k]; omega),
            sumPerm_castAdd, finSumFinEquiv_apply_left, hC0R k (by omega) (by omega)])
    · by_cases hy3 : y.1 < dX.length + dZ.length + dY.length
      · let k := y.1 - (dX.length + dZ.length)
        exact perm_bridge_step hrank_AB hmAB hrsh hlen_AB_CD List.length_append.symm y
          (.inl (lY[k]'(by omega))) (.inr (lYD[k]'(by omega)))
          (hσ_br _ _ (hfpY k (by omega) (by omega))) (y.1 - dZ.length) (by omega)
          (by rw [middleSwapPerm_symm_val]; simp [hy1, hy2, hy3])
          (by rw [show (⟨y.1 - dZ.length, _⟩ : Fin (sA.length + sB.length)) =
                Fin.castAdd sB.length ⟨lX.length + k, by omega⟩ from
                Fin.ext (by simp [ha, k]; omega),
              sumPerm_castAdd, finSumFinEquiv_apply_left, hA0R k (by omega) (by omega)])
          (by rw [show (⟨y.1, _⟩ : Fin (sC.length + sD.length)) =
                Fin.natAdd sC.length ⟨k, by omega⟩ from Fin.ext (by simp [k]; omega),
              sumPerm_natAdd, finSumFinEquiv_apply_right, hD0L k (by omega) (by omega)])
      · let k := y.1 - (dX.length + dZ.length + dY.length)
        exact perm_bridge_step hrank_AB hmAB hrsh hlen_AB_CD List.length_append.symm y
          (.inr (lW[k]'(by omega))) (.inr (lWD[k]'(by omega)))
          (hσ_br _ _ (hfpW k (by omega) (by omega))) y.1 (by omega)
          (by rw [middleSwapPerm_symm_val]; simp [hy1, hy2, hy3])
          (by rw [show (⟨y.1, _⟩ : Fin (sA.length + sB.length)) =
                Fin.natAdd sA.length ⟨lZ.length + k, by omega⟩ from
                Fin.ext (by simp [hc, k]; omega),
              sumPerm_natAdd, finSumFinEquiv_apply_right, hB0R k (by omega) (by omega)])
          (by rw [show (⟨y.1, _⟩ : Fin (sC.length + sD.length)) =
                Fin.natAdd sC.length ⟨lYD.length + k, by omega⟩ from
                Fin.ext (by simp [hlYD, k]; omega),
              sumPerm_natAdd, finSumFinEquiv_apply_right, hD0R k (by omega) (by omega)])

private lemma blockPermLists {mA mB mC mD : ℕ} (f : Fin mA ⊕ Fin mB ≃ Fin mC ⊕ Fin mD) :
    ∃ (lX lY : List (Fin mA)) (lZ lW : List (Fin mB))
      (lXC lZC : List (Fin mC)) (lYD lWD : List (Fin mD)),
      (lX ++ lY).Nodup ∧ (∀ i, i ∈ lX ++ lY) ∧ (lZ ++ lW).Nodup ∧ (∀ j, j ∈ lZ ++ lW) ∧
      (lXC ++ lZC).Nodup ∧ (∀ c, c ∈ lXC ++ lZC) ∧ (lYD ++ lWD).Nodup ∧ (∀ d, d ∈ lYD ++ lWD) ∧
      lXC.length = lX.length ∧ lZC.length = lZ.length ∧
      lYD.length = lY.length ∧ lWD.length = lW.length ∧
      (∀ k (hk1 : k < lX.length) (hk2 : k < lXC.length),
        f (.inl (lX[k]'hk1)) = .inl (lXC[k]'hk2)) ∧
      (∀ k (hk1 : k < lZ.length) (hk2 : k < lZC.length),
        f (.inr (lZ[k]'hk1)) = .inl (lZC[k]'hk2)) ∧
      (∀ k (hk1 : k < lY.length) (hk2 : k < lYD.length),
        f (.inl (lY[k]'hk1)) = .inr (lYD[k]'hk2)) ∧
      (∀ k (hk1 : k < lW.length) (hk2 : k < lWD.length),
        f (.inr (lW[k]'hk1)) = .inr (lWD[k]'hk2)) := by
  let lX := (List.finRange mA).filter fun i ↦ (f (.inl i)).isLeft
  let lY := (List.finRange mA).filter fun i ↦ (f (.inl i)).isRight
  let lZ := (List.finRange mB).filter fun j ↦ (f (.inr j)).isLeft
  let lW := (List.finRange mB).filter fun j ↦ (f (.inr j)).isRight
  have hlX : ∀ i ∈ lX, (f (.inl i)).isLeft = true := fun _ h ↦ (List.mem_filter.mp h).2
  have hlY : ∀ i ∈ lY, (f (.inl i)).isRight = true := fun _ h ↦ (List.mem_filter.mp h).2
  have hlZ : ∀ j ∈ lZ, (f (.inr j)).isLeft = true := fun _ h ↦ (List.mem_filter.mp h).2
  have hlW : ∀ j ∈ lW, (f (.inr j)).isRight = true := fun _ h ↦ (List.mem_filter.mp h).2
  let lXC := lX.attach.map fun p ↦ sumLeftOf (f (.inl p.1)) (hlX p.1 p.2)
  let lZC := lZ.attach.map fun p ↦ sumLeftOf (f (.inr p.1)) (hlZ p.1 p.2)
  let lYD := lY.attach.map fun p ↦ sumRightOf (f (.inl p.1)) (hlY p.1 p.2)
  let lWD := lW.attach.map fun p ↦ sumRightOf (f (.inr p.1)) (hlW p.1 p.2)
  have hXC_ZC_nd : (lXC ++ lZC).Nodup :=
    (nodup_map_attach_left ((List.nodup_finRange _).filter _) _
      (f.injective.comp Sum.inl_injective) hlX).append
      (nodup_map_attach_left ((List.nodup_finRange _).filter _) _
        (f.injective.comp Sum.inr_injective) hlZ) fun c hc₁ hc₂ ↦ by
      dsimp only [lZC] at hc₂
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc₁ hc₂
      obtain ⟨_, _, rfl⟩ := hc₁; obtain ⟨_, _, hcj⟩ := hc₂
      have h := congrArg (@Sum.inl (Fin mC) (Fin mD)) hcj
      rw [sumLeftOf_inl, sumLeftOf_inl] at h; exact absurd (f.injective h) (by simp)
  have hXC_ZC_mem : ∀ c : Fin mC, c ∈ lXC ++ lZC := fun c ↦ by
    rcases hfc : f.symm (.inl c) with i | j <;> have hfij := f.eq_symm_apply.mp hfc.symm
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨⟨i, by simp [lX, hfij]⟩,
        List.mem_attach _ _, Sum.inl_injective (by rw [sumLeftOf_inl]; exact hfij)⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨⟨j, by simp [lZ, hfij]⟩,
        List.mem_attach _ _, Sum.inl_injective (by rw [sumLeftOf_inl]; exact hfij)⟩))
  have hYD_WD_nd : (lYD ++ lWD).Nodup :=
    (nodup_map_attach_right ((List.nodup_finRange _).filter _) _
      (f.injective.comp Sum.inl_injective) hlY).append
      (nodup_map_attach_right ((List.nodup_finRange _).filter _) _
        (f.injective.comp Sum.inr_injective) hlW) fun d hd₁ hd₂ ↦ by
      dsimp only [lWD] at hd₂
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hd₁ hd₂
      obtain ⟨_, _, rfl⟩ := hd₁; obtain ⟨_, _, hdj⟩ := hd₂
      have h := congrArg (@Sum.inr (Fin mC) (Fin mD)) hdj
      rw [sumRightOf_inr, sumRightOf_inr] at h; exact absurd (f.injective h) (by simp)
  have hYD_WD_mem : ∀ d : Fin mD, d ∈ lYD ++ lWD := fun d ↦ by
    rcases hfd : f.symm (.inr d) with i | j <;> have hfij := f.eq_symm_apply.mp hfd.symm
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨⟨i, by simp [lY, hfij]⟩,
        List.mem_attach _ _, Sum.inr_injective (by rw [sumRightOf_inr]; exact hfij)⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨⟨j, by simp [lW, hfij]⟩,
        List.mem_attach _ _, Sum.inr_injective (by rw [sumRightOf_inr]; exact hfij)⟩))
  exact ⟨lX, lY, lZ, lW, lXC, lZC, lYD, lWD,
    nodup_append_filter_sum _, mem_append_filter_isLeft_isRight _,
    nodup_append_filter_sum _, mem_append_filter_isLeft_isRight _,
    hXC_ZC_nd, hXC_ZC_mem, hYD_WD_nd, hYD_WD_mem,
    by simp [lXC], by simp [lZC], by simp [lYD], by simp [lWD],
    fun _ _ _ ↦ by
      simp only [lXC, List.getElem_map, List.getElem_attach]; exact (sumLeftOf_inl _).symm,
    fun _ _ _ ↦ by
      simp only [lZC, List.getElem_map, List.getElem_attach]; exact (sumLeftOf_inl _).symm,
    fun _ _ _ ↦ by
      simp only [lYD, List.getElem_map, List.getElem_attach]; exact (sumRightOf_inr _).symm,
    fun _ _ _ ↦ by
      simp only [lWD, List.getElem_map, List.getElem_attach]; exact (sumRightOf_inr _).symm⟩

private lemma blockPermDecomposition (sA sB sC sD : List ℕ)
    (σAB : Equiv.Perm (Fin (sA ++ sB).length))
    (hsize_AB : shuffleSize (sA ++ sB) σAB = sC ++ sD) :
    ∃ (dX dY dZ dW : List ℕ) (σA0 : Equiv.Perm (Fin sA.length)) (σB0 : Equiv.Perm (Fin sB.length))
      (σC0 : Equiv.Perm (Fin sC.length)) (σD0 : Equiv.Perm (Fin sD.length)),
      shuffleSize sA σA0 = dX ++ dY ∧ shuffleSize sB σB0 = dZ ++ dW ∧
      shuffleSize sC σC0 = dX ++ dZ ∧ shuffleSize sD σD0 = dY ++ dW ∧
      ∀ (hrank_AB : (dX.length + dY.length) + (dZ.length + dW.length) = (sA ++ sB).length)
        (hmAB : sA.length + sB.length = (sA ++ sB).length)
        (hrsh : sC.length + sD.length = (sA ++ sB).length),
        permCast hrank_AB (middleSwapPerm dX.length dY.length dZ.length dW.length) *
          permCast hmAB (sumPerm σA0 σB0) = permCast hrsh (sumPerm σC0 σD0) * σAB := by
  have hlen_AB_CD : (sA ++ sB).length = (sC ++ sD).length :=
    (shuffleSize_length _ _).symm.trans (congrArg List.length hsize_AB)
  let eAB : Fin sA.length ⊕ Fin sB.length ≃ Fin (sA ++ sB).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  let eCD : Fin sC.length ⊕ Fin sD.length ≃ Fin (sC ++ sD).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  let f : Fin sA.length ⊕ Fin sB.length ≃ Fin sC.length ⊕ Fin sD.length :=
    (eAB.trans σAB).trans ((finCongr hlen_AB_CD).trans eCD.symm)
  have hf_size : ∀ p : Fin sA.length ⊕ Fin sB.length,
      (sA ++ sB)[(eAB p).1]'(eAB p).2 = (sC ++ sD)[(eCD (f p)).1]'(eCD (f p)).2 := fun p ↦
    (getElem_shuffleSize_apply hsize_AB (eAB p) (hlen_AB_CD ▸ (σAB (eAB p)).2)).trans
      (getElem_eq_of_list_eq rfl
        (by simp [f, Equiv.trans_apply] : (σAB (eAB p)).1 = (eCD (f p)).1) _ _)
  obtain ⟨lX, lY, lZ, lW, lXC, lZC, lYD, lWD, hXY_nd, hXY_mem, hZW_nd, hZW_mem,
      hXC_ZC_nd, hXC_ZC_mem, hYD_WD_nd, hYD_WD_mem, hlXC, hlZC, hlYD, hlWD,
      hfpX, hfpZ, hfpY, hfpW⟩ := blockPermLists f
  let dX := lX.map fun i ↦ sA[i.1]; let dY := lY.map fun i ↦ sA[i.1]
  let dZ := lZ.map fun j ↦ sB[j.1]; let dW := lW.map fun j ↦ sB[j.1]
  have hC_sz : shuffleSize sC (permOfList (lXC ++ lZC) hXC_ZC_nd hXC_ZC_mem) = dX ++ dZ := by
    refine (shuffleSize_permOfList_append sC rfl lXC lZC hXC_ZC_nd hXC_ZC_mem).trans ?_
    congr 1 <;> refine List.ext_getElem (by simp [hlXC, hlZC, dX, dZ]) fun k hk1 hk2 ↦ ?_
    · have hs := hf_size (.inl (lX[k]'(by simpa [dX] using hk2)))
      rw [hfpX k _ (by simpa using hk1)] at hs
      simpa [dX, eAB, eCD, List.getElem_append_left] using hs.symm
    · have hs := hf_size (.inr (lZ[k]'(by simpa [dZ] using hk2)))
      rw [hfpZ k _ (by simpa using hk1)] at hs
      simpa [dZ, eAB, eCD, List.getElem_append_right, List.getElem_append_left] using hs.symm
  have hD_sz : shuffleSize sD (permOfList (lYD ++ lWD) hYD_WD_nd hYD_WD_mem) = dY ++ dW := by
    refine (shuffleSize_permOfList_append sD rfl lYD lWD hYD_WD_nd hYD_WD_mem).trans ?_
    congr 1 <;> refine List.ext_getElem (by simp [hlYD, hlWD, dY, dW]) fun k hk1 hk2 ↦ ?_
    · have hs := hf_size (.inl (lY[k]'(by simpa [dY] using hk2)))
      rw [hfpY k _ (by simpa using hk1)] at hs
      simpa [dY, eAB, eCD, List.getElem_append_left, List.getElem_append_right] using hs.symm
    · have hs := hf_size (.inr (lW[k]'(by simpa [dW] using hk2)))
      rw [hfpW k _ (by simpa using hk1)] at hs
      simpa [dW, eAB, eCD, List.getElem_append_right] using hs.symm
  refine ⟨dX, dY, dZ, dW,
    permOfList (lX ++ lY) hXY_nd hXY_mem, permOfList (lZ ++ lW) hZW_nd hZW_mem,
    permOfList (lXC ++ lZC) hXC_ZC_nd hXC_ZC_mem, permOfList (lYD ++ lWD) hYD_WD_nd hYD_WD_mem,
    shuffleSize_permOfList_append sA rfl lX lY hXY_nd hXY_mem,
    shuffleSize_permOfList_append sB rfl lZ lW hZW_nd hZW_mem, hC_sz, hD_sz,
    blockPerm_pointwise sA sB sC sD σAB hlen_AB_CD f (fun p q hpq ↦ ?_)
      lX lY lZ lW lXC lZC lYD lWD dX dY dZ dW
      (by simp [dX]) (by simp [dY]) (by simp [dZ]) (by simp [dW])
      (by simp [hlXC, dX]) (by simp [hlZC, dZ]) (by simp [hlYD, dY]) (by simp [hlWD, dW])
      (by simpa [List.length_append, dX, dY] using length_eq_of_nodup_mem_fin _ hXY_nd hXY_mem)
      (by simpa [List.length_append, dZ, dW] using length_eq_of_nodup_mem_fin _ hZW_nd hZW_mem)
      (by simpa [List.length_append, hlXC, hlZC, dX, dZ] using
        length_eq_of_nodup_mem_fin _ hXC_ZC_nd hXC_ZC_mem)
      (by simpa [List.length_append, hlYD, hlWD, dY, dW] using
        length_eq_of_nodup_mem_fin _ hYD_WD_nd hYD_WD_mem)
      (permOfList_symm_append_left lX lY hXY_nd hXY_mem)
      (permOfList_symm_append_right lX lY hXY_nd hXY_mem)
      (permOfList_symm_append_left lZ lW hZW_nd hZW_mem)
      (permOfList_symm_append_right lZ lW hZW_nd hZW_mem)
      (permOfList_symm_append_left lXC lZC hXC_ZC_nd hXC_ZC_mem)
      (permOfList_symm_append_right lXC lZC hXC_ZC_nd hXC_ZC_mem)
      (permOfList_symm_append_left lYD lWD hYD_WD_nd hYD_WD_mem)
      (permOfList_symm_append_right lYD lWD hYD_WD_nd hYD_WD_mem)
      hfpX hfpZ hfpY hfpW⟩
  have hpt : σAB (eAB p) = Fin.cast hlen_AB_CD.symm (eCD q) := by
    simpa [f, Equiv.trans_apply] using congrArg (fun s ↦ Fin.cast hlen_AB_CD.symm (eCD s)) hpq
  simpa [eAB, eCD] using (congrArg Fin.val ((Equiv.symm_apply_eq σAB).mpr hpt.symm)).symm

private lemma primal_shuffle_blocks {N : ℕ} (A B C D : CharSymbol N)
    {σ : Equiv.Perm (Fin (A * B).rank)} (hσ : (A * B).shuffle σ = C * D) :
    ∃ (dX dY dZ dW : List ℕ) (A' B' C' D' : CharSymbol N)
      (hA : A'.size = dX ++ dY) (hB : B'.size = dZ ++ dW)
      (τ : Equiv.Perm (Fin (A' * B').rank)),
      C'.size = dX ++ dZ ∧ D'.size = dY ++ dW ∧
      A.Equiv A' ∧ B.Equiv B' ∧ C.Equiv C' ∧ D.Equiv D' ∧
      (A' * B').shuffle τ = C' * D' ∧
      permCast (A' * B').rank_def τ =
        permCast (by rw [CharSymbol.size_mul, hA, hB, List.length_append, List.length_append,
          List.length_append]) (middleSwapPerm dX.length dY.length dZ.length dW.length) := by
  have hsize_AB : shuffleSize (A.size ++ B.size) (permCast (A * B).rank_def σ) =
      C.size ++ D.size := by
    have hs := congrArg CharSymbol.size hσ; rwa [CharSymbol.shuffle_size] at hs
  obtain ⟨dX, dY, dZ, dW, σA0, σB0, σC0, σD0, hA_sz, hB_sz, hC_sz, hD_sz, hperm⟩ :=
    blockPermDecomposition A.size B.size C.size D.size (permCast (A * B).rank_def σ) hsize_AB
  let σA := permCast A.rank_def.symm σA0; let σB := permCast B.rank_def.symm σB0
  let σC := permCast C.rank_def.symm σC0; let σD := permCast D.rank_def.symm σD0
  have hA_size : (A.shuffle σA).size = dX ++ dY := by rw [CharSymbol.shuffle_size]; simpa [σA]
  have hB_size : (B.shuffle σB).size = dZ ++ dW := by rw [CharSymbol.shuffle_size]; simpa [σB]
  have hC_size : (C.shuffle σC).size = dX ++ dZ := by rw [CharSymbol.shuffle_size]; simpa [σC]
  have hD_size : (D.shuffle σD).size = dY ++ dW := by rw [CharSymbol.shuffle_size]; simpa [σD]
  have hrank_eq : (dX.length + dY.length) + (dZ.length + dW.length) =
      (A.shuffle σA * B.shuffle σB).rank := by
    rw [CharSymbol.rank_mul, CharSymbol.rank_def, CharSymbol.rank_def, hA_size, hB_size,
      List.length_append, List.length_append]
  let τ : Equiv.Perm (Fin (A.shuffle σA * B.shuffle σB).rank) :=
    permCast hrank_eq (middleSwapPerm dX.length dY.length dZ.length dW.length)
  have hrank_len : (dX.length + dY.length) + (dZ.length + dW.length) =
      (A.size ++ B.size).length := by
    have ha := congrArg List.length hA_sz; have hb := congrArg List.length hB_sz
    rw [shuffleSize_length, List.length_append] at ha hb; rw [List.length_append, ha, hb]
  have hrsh_len : C.size.length + D.size.length = (A.size ++ B.size).length :=
    List.length_append.symm.trans
      ((shuffleSize_length _ _).symm.trans (congrArg List.length hsize_AB)).symm
  have hrank_AB : (dX.length + dY.length) + (dZ.length + dW.length) = (A * B).rank :=
    hrank_len.trans (A * B).rank_def.symm
  have hCD_len : C.size.length + D.size.length = ((A * B).shuffle σ).rank :=
    hrsh_len.trans ((A * B).rank_def.symm.trans (CharSymbol.shuffle_rank (A * B) σ).symm)
  have hsum_cast : ∀ {C₁ C₂ : CharSymbol N}
      (π₁ : Equiv.Perm (Fin C₁.size.length)) (π₂ : Equiv.Perm (Fin C₂.size.length))
      (h₁₂ : C₁.size.length + C₂.size.length = (C₁ * C₂).rank),
      permCast (CharSymbol.rank_mul C₁ C₂).symm
        (sumPerm (permCast C₁.rank_def (permCast C₁.rank_def.symm π₁))
          (permCast C₂.rank_def (permCast C₂.rank_def.symm π₂))) =
      permCast h₁₂ (sumPerm π₁ π₂) := fun π₁ π₂ _ ↦ by
    ext i; simp only [permCast_apply, Fin.val_cast]
    exact congrArg Fin.val (congrArg (sumPerm π₁ π₂) (Fin.ext rfl))
  have hAB_len : A.size.length + B.size.length = (A * B).rank := by
    rw [CharSymbol.rank_mul, CharSymbol.rank_def, CharSymbol.rank_def]
  have hCD_mul_len : C.size.length + D.size.length = (C * D).rank := by
    rw [CharSymbol.rank_mul, CharSymbol.rank_def, CharSymbol.rank_def]
  have hperm_rank :
      permCast hrank_AB (middleSwapPerm dX.length dY.length dZ.length dW.length) *
        permCast hAB_len (sumPerm σA0 σB0) =
      permCast (CharSymbol.shuffle_rank (A * B) σ) (permCast hCD_len (sumPerm σC0 σD0)) * σ := by
    ext i
    have hi := congrArg (fun p ↦ (p i).1) (congrArg (permCast (A * B).rank_def.symm)
      (hperm hrank_len List.length_append.symm hrsh_len))
    simp only [permCast_apply, Equiv.Perm.mul_apply, Fin.cast_cast, Fin.val_cast] at hi ⊢
    exact hi
  have hmid_eq : (A.shuffle σA * B.shuffle σB).shuffle τ = C.shuffle σC * D.shuffle σD := by
    have hLHS : (A.shuffle σA * B.shuffle σB).shuffle τ = (A * B).shuffle (permCast hrank_AB
        (middleSwapPerm dX.length dY.length dZ.length dW.length) *
        permCast hAB_len (sumPerm σA0 σB0)) := by
      have hmul_shuf := CharSymbol.mul_shuffle_sumPerm A B σA σB
      rw [hsum_cast σA0 σB0 hAB_len] at hmul_shuf
      have hτ_eq : ∀ (X : CharSymbol N) (hX : X = A.shuffle σA * B.shuffle σB),
          (A.shuffle σA * B.shuffle σB).shuffle τ =
            X.shuffle (permCast (congrArg CharSymbol.rank hX.symm) τ) := by rintro _ rfl; simp
      rw [hτ_eq _ hmul_shuf, CharSymbol.shuffle_shuffle]; exact congrArg _ (by simp [τ])
    have hRHS : C.shuffle σC * D.shuffle σD = (A * B).shuffle
        (permCast (CharSymbol.shuffle_rank (A * B) σ)
          (permCast hCD_len (sumPerm σC0 σD0)) * σ) := by
      have hmul_cd := CharSymbol.mul_shuffle_sumPerm C D σC σD
      rw [hsum_cast σC0 σD0 hCD_mul_len] at hmul_cd; rw [← hmul_cd]
      have hsub : ∀ (X : CharSymbol N) (_ : X = C * D)
          (hCD' : C.size.length + D.size.length = X.rank),
          X.shuffle (permCast hCD' (sumPerm σC0 σD0)) =
            (C * D).shuffle (permCast hCD_mul_len (sumPerm σC0 σD0)) := by rintro _ rfl _; rfl
      rw [← hsub ((A * B).shuffle σ) hσ hCD_len, CharSymbol.shuffle_shuffle]
    rw [hLHS, hperm_rank, ← hRHS]
  exact ⟨dX, dY, dZ, dW, A.shuffle σA, B.shuffle σB, C.shuffle σC, D.shuffle σD,
    hA_size, hB_size, τ, hC_size, hD_size, ⟨σA, rfl⟩, ⟨σB, rfl⟩, ⟨σC, rfl⟩, ⟨σD, rfl⟩, hmid_eq,
    by dsimp only [τ]; rw [permCast_trans]⟩

private lemma fuseCoupling_eq_of_append {m₁ m₂ : ℕ}
    (K₁ : CouplingTensor m₁) (K₂ : CouplingTensor m₂) (K : CouplingTensor (m₁ + m₂))
    (h : ∀ (j : Fin m₁ → Bool) (k : Fin m₂ → Bool),
      (if k = onesVec m₂ then K₁ j else 0) + (if j = onesVec m₁ then K₂ k else 0) =
        K (Fin.append j k)) : fuseCoupling K₁ K₂ = K := by
  ext i
  let j : Fin m₁ → Bool := fun a ↦ i (Fin.castAdd m₂ a)
  let k : Fin m₂ → Bool := fun b ↦ i (Fin.natAdd m₁ b)
  have hi : i = Fin.append j k := funext (Fin.addCases
    (fun a ↦ (Fin.append_left j k a).symm) (fun b ↦ (Fin.append_right j k b).symm))
  rw [hi, fuseCoupling_eq_kronecker]
  simpa only [Fin.append_left, Fin.append_right] using h j k

private lemma splitCoupling_exists {a b c d : ℕ}
    (KA : CouplingTensor (a + b)) (KB : CouplingTensor (c + d))
    (KC : CouplingTensor (a + c)) (KD : CouplingTensor (b + d))
    (hmaster : ∀ (iX : Fin a → Bool) (iY : Fin b → Bool) (iZ : Fin c → Bool) (iW : Fin d → Bool),
      (if iZ = onesVec c ∧ iW = onesVec d then KA (Fin.append iX iY) else 0) +
      (if iX = onesVec a ∧ iY = onesVec b then KB (Fin.append iZ iW) else 0) =
      (if iY = onesVec b ∧ iW = onesVec d then KC (Fin.append iX iZ) else 0) +
      (if iX = onesVec a ∧ iZ = onesVec c then KD (Fin.append iY iW) else 0)) :
    ∃ (KX : CouplingTensor a) (KY : CouplingTensor b)
      (KZ : CouplingTensor c) (KW : CouplingTensor d),
      fuseCoupling KX KY = KA ∧ fuseCoupling KZ KW = KB ∧
      fuseCoupling KX KZ = KC ∧ fuseCoupling KY KW = KD := by
  have hKA_off : ∀ iX iY, iX ≠ onesVec a → iY ≠ onesVec b → KA (Fin.append iX iY) = 0 :=
    fun iX iY hx hy ↦ by simpa [hx, hy] using hmaster iX iY (onesVec c) (onesVec d)
  have hKB_off : ∀ iZ iW, iZ ≠ onesVec c → iW ≠ onesVec d → KB (Fin.append iZ iW) = 0 :=
    fun iZ iW hz hw ↦ by simpa [hz, hw] using hmaster (onesVec a) (onesVec b) iZ iW
  have hKC_off : ∀ iX iZ, iX ≠ onesVec a → iZ ≠ onesVec c → KC (Fin.append iX iZ) = 0 :=
    fun iX iZ hx hz ↦ by simpa [hx, hz] using (hmaster iX (onesVec b) iZ (onesVec d)).symm
  have hKD_off : ∀ iY iW, iY ≠ onesVec b → iW ≠ onesVec d → KD (Fin.append iY iW) = 0 :=
    fun iY iW hy hw ↦ by simpa [hy, hw] using (hmaster (onesVec a) iY (onesVec c) iW).symm
  have hKA_KC : ∀ iX, iX ≠ onesVec a →
      KA (Fin.append iX (onesVec b)) = KC (Fin.append iX (onesVec c)) := fun iX hx ↦ by
    simpa [hx] using hmaster iX (onesVec b) (onesVec c) (onesVec d)
  have hKA_KD : ∀ iY, iY ≠ onesVec b →
      KA (Fin.append (onesVec a) iY) = KD (Fin.append iY (onesVec d)) := fun iY hy ↦ by
    simpa [hy] using hmaster (onesVec a) iY (onesVec c) (onesVec d)
  have hKB_KC : ∀ iZ, iZ ≠ onesVec c →
      KB (Fin.append iZ (onesVec d)) = KC (Fin.append (onesVec a) iZ) := fun iZ hz ↦ by
    simpa [hz] using hmaster (onesVec a) (onesVec b) iZ (onesVec d)
  have hKB_KD : ∀ iW, iW ≠ onesVec d →
      KB (Fin.append (onesVec c) iW) = KD (Fin.append (onesVec b) iW) := fun iW hw ↦ by
    simpa [hw] using hmaster (onesVec a) (onesVec b) (onesVec c) iW
  have hones_sum :
      KA (Fin.append (onesVec a) (onesVec b)) + KB (Fin.append (onesVec c) (onesVec d)) =
      KC (Fin.append (onesVec a) (onesVec c)) + KD (Fin.append (onesVec b) (onesVec d)) := by
    simpa using hmaster (onesVec a) (onesVec b) (onesVec c) (onesVec d)
  let a₁ := KA (Fin.append (onesVec a) (onesVec b))
  let c₁ := KC (Fin.append (onesVec a) (onesVec c))
  let d₁ := KD (Fin.append (onesVec b) (onesVec d))
  let KX : CouplingTensor a :=
    fun iX ↦ if iX = onesVec a then 0 else KA (Fin.append iX (onesVec b))
  let KY : CouplingTensor b :=
    fun iY ↦ if iY = onesVec b then a₁ else KA (Fin.append (onesVec a) iY)
  let KZ : CouplingTensor c :=
    fun iZ ↦ if iZ = onesVec c then c₁ else KB (Fin.append iZ (onesVec d))
  let KW : CouplingTensor d :=
    fun iW ↦ if iW = onesVec d then d₁ - a₁ else KB (Fin.append (onesVec c) iW)
  refine ⟨KX, KY, KZ, KW,
    fuseCoupling_eq_of_append KX KY KA fun iX iY ↦ by
      by_cases hx : iX = onesVec a <;> by_cases hy : iY = onesVec b <;>
        simp [KX, KY, hx, hy, a₁, hKA_off],
    fuseCoupling_eq_of_append KZ KW KB fun iZ iW ↦ by
      by_cases hz : iZ = onesVec c <;> by_cases hw : iW = onesVec d
      · simp only [KZ, KW, hz, hw, ↓reduceIte]; dsimp only [a₁, c₁, d₁]; linarith [hones_sum]
      · simp [KZ, KW, hz, hw]
      · simp [KZ, KW, hz, hw]
      · simp [hz, hw, hKB_off iZ iW hz hw],
    fuseCoupling_eq_of_append KX KZ KC fun iX iZ ↦ by
      by_cases hx : iX = onesVec a <;> by_cases hz : iZ = onesVec c <;>
        simp [KX, KZ, hx, hz, c₁, hKB_KC, hKA_KC, hKC_off],
    fuseCoupling_eq_of_append KY KW KD fun iY iW ↦ by
      by_cases hy : iY = onesVec b <;> by_cases hw : iW = onesVec d <;>
        simp [KY, KW, hy, hw, a₁, d₁, hKB_KD, hKA_KD, hKD_off]⟩

private lemma exists_ne_zero_of_norm_eq_one {d : List ℕ} {T : TensorSpace d} (hT : ‖T‖ = 1) :
    ∃ α : TensorIdx d, T α ≠ 0 := by
  by_contra h; push Not at h
  have hT0 : T = 0 := by ext α; exact h α
  rw [hT0, norm_zero] at hT; exact zero_ne_one hT

private lemma norm_inv_smul_eq_one {d : List ℕ} {v : TensorSpace d} (hv : ‖v‖ ≠ 0) :
    ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hv]

private lemma inv_norm_smul_apply {d : List ℕ} {v : TensorSpace d} (hv : ‖v‖ ≠ 0)
    (α : TensorIdx d) : v α = (‖v‖ : ℂ) * ((((‖v‖⁻¹ : ℝ) : ℂ) • v) α) := by
  rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hv,
    Complex.ofReal_one, one_mul]

private lemma norm_scalar_eq_one_of_tensorProd {d₁ d₂ : List ℕ} {T : TensorSpace (d₁ ++ d₂)}
    {u : TensorSpace d₁} {v : TensorSpace d₂} {c : ℂ}
    (hT : ‖T‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heq : ∀ α β, T (TensorIdx.appendEquiv d₁ d₂ (α, β)) = c * (u α * v β)) : ‖c‖ = 1 := by
  have hvec : T = c • TensorSpace.tensorProd u v := by
    ext γ; obtain ⟨⟨α, β⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ
    rw [heq α β, PiLp.smul_apply, smul_eq_mul, TensorSpace.tensorProd_apply_appendEquiv]
  have hn := congrArg norm hvec
  rw [hT, norm_smul, TensorSpace.norm_tensorProd, hu, hv, mul_one, mul_one] at hn; exact hn.symm

private lemma tensorProd_of_scaled {d₁ d₂ : List ℕ} {T : TensorSpace (d₁ ++ d₂)}
    {u : TensorSpace d₁} {v : TensorSpace d₂} {c₁ c₂ c : ℂ} (hc : c₁ * c₂ = c)
    (heq : ∀ α β, T (TensorIdx.appendEquiv d₁ d₂ (α, β)) = c * (u α * v β)) :
    TensorSpace.tensorProd (c₁ • u) (c₂ • v) = T := by
  ext γ; obtain ⟨⟨α, β⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ
  rw [TensorSpace.tensorProd_apply_appendEquiv, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, heq α β, ← hc]; ring

private lemma splitInit_exists {dX dY dZ dW : List ℕ}
    (TA : TensorSpace (dX ++ dY)) (TB : TensorSpace (dZ ++ dW))
    (TC : TensorSpace (dX ++ dZ)) (TD : TensorSpace (dY ++ dW))
    (hTA : ‖TA‖ = 1) (hTB : ‖TB‖ = 1) (hTC : ‖TC‖ = 1) (hTD : ‖TD‖ = 1)
    (hmaster : ∀ x y z w,
      TA (TensorIdx.appendEquiv dX dY (x, y)) * TB (TensorIdx.appendEquiv dZ dW (z, w)) =
        TC (TensorIdx.appendEquiv dX dZ (x, z)) * TD (TensorIdx.appendEquiv dY dW (y, w))) :
    ∃ (_ : TensorIdx dX × TensorIdx dY × TensorIdx dZ × TensorIdx dW)
      (TX : TensorSpace dX) (TY : TensorSpace dY) (TZ : TensorSpace dZ) (TW : TensorSpace dW),
      ‖TX‖ = 1 ∧ ‖TY‖ = 1 ∧ ‖TZ‖ = 1 ∧ ‖TW‖ = 1 ∧
      TensorSpace.tensorProd TX TY = TA ∧ TensorSpace.tensorProd TZ TW = TB ∧
      TensorSpace.tensorProd TX TZ = TC ∧ TensorSpace.tensorProd TY TW = TD := by
  obtain ⟨α₀, hα₀⟩ := exists_ne_zero_of_norm_eq_one hTA
  obtain ⟨β₀, hβ₀⟩ := exists_ne_zero_of_norm_eq_one hTB
  obtain ⟨⟨x₀, y₀⟩, rfl⟩ := (TensorIdx.appendEquiv dX dY).surjective α₀
  obtain ⟨⟨z₀, w₀⟩, rfl⟩ := (TensorIdx.appendEquiv dZ dW).surjective β₀
  have hprod0 : TC (TensorIdx.appendEquiv dX dZ (x₀, z₀)) *
      TD (TensorIdx.appendEquiv dY dW (y₀, w₀)) ≠ 0 := by
    rw [← hmaster x₀ y₀ z₀ w₀]; exact mul_ne_zero hα₀ hβ₀
  have hC0 : TC (TensorIdx.appendEquiv dX dZ (x₀, z₀)) ≠ 0 := left_ne_zero_of_mul hprod0
  have hD0 : TD (TensorIdx.appendEquiv dY dW (y₀, w₀)) ≠ 0 := right_ne_zero_of_mul hprod0
  let u₀ : TensorSpace dX := WithLp.toLp 2 fun x ↦ TC (TensorIdx.appendEquiv dX dZ (x, z₀))
  let v₀ : TensorSpace dY := WithLp.toLp 2 fun y ↦ TD (TensorIdx.appendEquiv dY dW (y, w₀))
  let w₀' : TensorSpace dZ := WithLp.toLp 2 fun z ↦ TC (TensorIdx.appendEquiv dX dZ (x₀, z))
  let t₀ : TensorSpace dW := WithLp.toLp 2 fun w ↦ TD (TensorIdx.appendEquiv dY dW (y₀, w))
  have hu₀_ne : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hC0 (congrArg (fun S ↦ S x₀) h)
  have hv₀_ne : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hD0 (congrArg (fun S ↦ S y₀) h)
  have hw₀_ne : ‖w₀'‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hC0 (congrArg (fun S ↦ S z₀) h)
  have ht₀_ne : ‖t₀‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hD0 (congrArg (fun S ↦ S w₀) h)
  let u := ((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀; let v := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
  let w_vec := ((‖w₀'‖⁻¹ : ℝ) : ℂ) • w₀'; let t := ((‖t₀‖⁻¹ : ℝ) : ℂ) • t₀
  have hu_n := norm_inv_smul_eq_one hu₀_ne; have hv_n := norm_inv_smul_eq_one hv₀_ne
  have hw_n := norm_inv_smul_eq_one hw₀_ne; have ht_n := norm_inv_smul_eq_one ht₀_ne
  let cA : ℂ := ((‖u₀‖ * ‖v₀‖ : ℝ) : ℂ) / TB (TensorIdx.appendEquiv dZ dW (z₀, w₀))
  let cB : ℂ := ((‖w₀'‖ * ‖t₀‖ : ℝ) : ℂ) / TA (TensorIdx.appendEquiv dX dY (x₀, y₀))
  let cC : ℂ := ((‖u₀‖ * ‖w₀'‖ : ℝ) : ℂ) / TC (TensorIdx.appendEquiv dX dZ (x₀, z₀))
  let cD : ℂ := ((‖v₀‖ * ‖t₀‖ : ℝ) : ℂ) / TD (TensorIdx.appendEquiv dY dW (y₀, w₀))
  have hcA_eq : ∀ x y, TA (TensorIdx.appendEquiv dX dY (x, y)) = cA * (u x * v y) := fun x y ↦ by
    have hmul : TA (TensorIdx.appendEquiv dX dY (x, y)) *
        TB (TensorIdx.appendEquiv dZ dW (z₀, w₀)) = u₀ x * v₀ y := hmaster x y z₀ w₀
    rw [inv_norm_smul_apply hu₀_ne x, inv_norm_smul_apply hv₀_ne y] at hmul
    rw [div_mul_eq_mul_div]; apply eq_div_of_mul_eq hβ₀; rw [hmul, Complex.ofReal_mul]; ring
  have hcB_eq : ∀ z w, TB (TensorIdx.appendEquiv dZ dW (z, w)) = cB * (w_vec z * t w) :=
    fun z w ↦ by
    have hmul : TA (TensorIdx.appendEquiv dX dY (x₀, y₀)) *
        TB (TensorIdx.appendEquiv dZ dW (z, w)) = w₀' z * t₀ w := hmaster x₀ y₀ z w
    rw [inv_norm_smul_apply hw₀_ne z, inv_norm_smul_apply ht₀_ne w] at hmul
    rw [div_mul_eq_mul_div]; apply eq_div_of_mul_eq hα₀
    rw [mul_comm (TB _) (TA _), hmul, Complex.ofReal_mul]; ring
  have hcC_eq : ∀ x z, TC (TensorIdx.appendEquiv dX dZ (x, z)) = cC * (u x * w_vec z) :=
    fun x z ↦ by
    have h14 := congrArg₂ (· * ·) (hmaster x y₀ z w₀) (hmaster x₀ y₀ z₀ w₀)
    have h23 := congrArg₂ (· * ·) (hmaster x y₀ z₀ w₀) (hmaster x₀ y₀ z w₀)
    have hmul : TC (TensorIdx.appendEquiv dX dZ (x, z)) *
        TC (TensorIdx.appendEquiv dX dZ (x₀, z₀)) = u₀ x * w₀' z :=
      mul_right_cancel₀ (pow_ne_zero 2 hD0) (by dsimp only [u₀, w₀']; linear_combination -h14 + h23)
    rw [inv_norm_smul_apply hu₀_ne x, inv_norm_smul_apply hw₀_ne z] at hmul
    rw [div_mul_eq_mul_div]; apply eq_div_of_mul_eq hC0; rw [hmul, Complex.ofReal_mul]; ring
  have hcD_eq : ∀ y w, TD (TensorIdx.appendEquiv dY dW (y, w)) = cD * (v y * t w) := fun y w ↦ by
    have h14 := congrArg₂ (· * ·) (hmaster x₀ y z₀ w) (hmaster x₀ y₀ z₀ w₀)
    have h23 := congrArg₂ (· * ·) (hmaster x₀ y z₀ w₀) (hmaster x₀ y₀ z₀ w)
    have hmul : TD (TensorIdx.appendEquiv dY dW (y, w)) *
        TD (TensorIdx.appendEquiv dY dW (y₀, w₀)) = v₀ y * t₀ w :=
      mul_right_cancel₀ (pow_ne_zero 2 hC0) (by dsimp only [v₀, t₀]; linear_combination -h14 + h23)
    rw [inv_norm_smul_apply hv₀_ne y, inv_norm_smul_apply ht₀_ne w] at hmul
    rw [div_mul_eq_mul_div]; apply eq_div_of_mul_eq hD0; rw [hmul, Complex.ofReal_mul]; ring
  have hcA_n := norm_scalar_eq_one_of_tensorProd hTA hu_n hv_n hcA_eq
  have hcC_n := norm_scalar_eq_one_of_tensorProd hTC hu_n hw_n hcC_eq
  have hcD_n := norm_scalar_eq_one_of_tensorProd hTD hv_n ht_n hcD_eq
  have hcA_ne : cA ≠ 0 := norm_ne_zero_iff.mp (hcA_n.symm ▸ one_ne_zero)
  have hc_rel : cA * cB = cC * cD := by
    dsimp only [cA, cB, cC, cD]
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hβ₀ hα₀)
      (mul_ne_zero hC0 hD0), mul_comm (TB _) (TA _), hmaster x₀ y₀ z₀ w₀]; push_cast; ring
  refine ⟨(x₀, y₀, z₀, w₀), cA • u, (1 : ℂ) • v, (cA⁻¹ * cC) • w_vec, cD • t,
    by rw [norm_smul, hcA_n, hu_n, mul_one], by rw [one_smul]; exact hv_n,
    by rw [norm_smul, norm_mul, norm_inv, hcA_n, hcC_n, hw_n]; norm_num,
    by rw [norm_smul, hcD_n, ht_n, mul_one],
    tensorProd_of_scaled (mul_one cA) hcA_eq,
    tensorProd_of_scaled (by rw [mul_assoc, hc_rel.symm, ← mul_assoc, inv_mul_cancel₀ hcA_ne,
      one_mul]) hcB_eq,
    tensorProd_of_scaled (by rw [← mul_assoc, mul_inv_cancel₀ hcA_ne, one_mul]) hcC_eq,
    tensorProd_of_scaled (one_mul cD) hcD_eq⟩

private def mkFreqDiagShift {d : List ℕ} (M : TensorIdx d → TensorIdx d → ℂ)
    (hskew : ∀ α β, star (M β α) = -M α β) (s : ℂ) (hs : star s = -s) : NatFreqTensor d where
  toMatrix := Matrix.of fun α β ↦ M α β + if α = β then s else 0
  skewHermitian := by
    ext α β; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, star_add,
      hskew α β]
    by_cases h : β = α
    · subst h; simp only [↓reduceIte, hs]; ring
    · simp [h, Ne.symm h]

private lemma fuseFreq_eq_of_blocks {d₁ d₂ : List ℕ}
    (M₁ : TensorIdx d₁ → TensorIdx d₁ → ℂ) (hsk₁ : ∀ α β, star (M₁ β α) = -M₁ α β)
    (s₁ : ℂ) (hs₁ : star s₁ = -s₁)
    (M₂ : TensorIdx d₂ → TensorIdx d₂ → ℂ) (hsk₂ : ∀ α β, star (M₂ β α) = -M₂ α β)
    (s₂ : ℂ) (hs₂ : star s₂ = -s₂) (F : NatFreqTensor (d₁ ++ d₂))
    (hdiag : ∀ α β, M₁ α α + s₁ + (M₂ β β + s₂) =
      F.toMatrix (TensorIdx.appendEquiv d₁ d₂ (α, β)) (TensorIdx.appendEquiv d₁ d₂ (α, β)))
    (h1 : ∀ α₁ α₂ β, α₁ ≠ α₂ → M₁ α₁ α₂ =
      F.toMatrix (TensorIdx.appendEquiv d₁ d₂ (α₁, β)) (TensorIdx.appendEquiv d₁ d₂ (α₂, β)))
    (h2 : ∀ α β₁ β₂, β₁ ≠ β₂ → M₂ β₁ β₂ =
      F.toMatrix (TensorIdx.appendEquiv d₁ d₂ (α, β₁)) (TensorIdx.appendEquiv d₁ d₂ (α, β₂)))
    (hoff : ∀ α₁ α₂ β₁ β₂, α₁ ≠ α₂ → β₁ ≠ β₂ →
      F.toMatrix (TensorIdx.appendEquiv d₁ d₂ (α₁, β₁))
        (TensorIdx.appendEquiv d₁ d₂ (α₂, β₂)) = 0) :
    NatFreqTensor.fuseFreq (mkFreqDiagShift M₁ hsk₁ s₁ hs₁) (mkFreqDiagShift M₂ hsk₂ s₂ hs₂) =
      F := by
  ext μ ν
  obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective μ
  obtain ⟨⟨α₂, β₂⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective ν
  rw [NatFreqTensor.fuseFreq_toMatrix_appendEquiv]
  rcases eq_or_ne α₁ α₂ with rfl | hα <;> rcases eq_or_ne β₁ β₂ with rfl | hβ
  · simpa [mkFreqDiagShift] using hdiag α₁ β₁
  · simp [mkFreqDiagShift, hβ, h2 α₁ β₁ β₂ hβ]
  · simp [mkFreqDiagShift, hα, h1 α₁ α₂ β₁ hα]
  · simp [hα, hβ, hoff α₁ α₂ β₁ β₂ hα hβ]

private lemma splitFreq_exists {dX dY dZ dW : List ℕ}
    (x₀ : TensorIdx dX) (y₀ : TensorIdx dY) (z₀ : TensorIdx dZ) (w₀ : TensorIdx dW)
    (FA : NatFreqTensor (dX ++ dY)) (FB : NatFreqTensor (dZ ++ dW))
    (FC : NatFreqTensor (dX ++ dZ)) (FD : NatFreqTensor (dY ++ dW))
    (hmaster : ∀ (x₁ x₂ : TensorIdx dX) (y₁ y₂ : TensorIdx dY)
      (z₁ z₂ : TensorIdx dZ) (w₁ w₂ : TensorIdx dW),
      (if z₁ = z₂ ∧ w₁ = w₂ then FA.toMatrix (TensorIdx.appendEquiv dX dY (x₁, y₁))
        (TensorIdx.appendEquiv dX dY (x₂, y₂)) else 0) +
      (if x₁ = x₂ ∧ y₁ = y₂ then FB.toMatrix (TensorIdx.appendEquiv dZ dW (z₁, w₁))
        (TensorIdx.appendEquiv dZ dW (z₂, w₂)) else 0) =
      (if y₁ = y₂ ∧ w₁ = w₂ then FC.toMatrix (TensorIdx.appendEquiv dX dZ (x₁, z₁))
        (TensorIdx.appendEquiv dX dZ (x₂, z₂)) else 0) +
      (if x₁ = x₂ ∧ z₁ = z₂ then FD.toMatrix (TensorIdx.appendEquiv dY dW (y₁, w₁))
        (TensorIdx.appendEquiv dY dW (y₂, w₂)) else 0)) :
    ∃ (FX : NatFreqTensor dX) (FY : NatFreqTensor dY)
      (FZ : NatFreqTensor dZ) (FW : NatFreqTensor dW),
      NatFreqTensor.fuseFreq FX FY = FA ∧ NatFreqTensor.fuseFreq FZ FW = FB ∧
      NatFreqTensor.fuseFreq FX FZ = FC ∧ NatFreqTensor.fuseFreq FY FW = FD := by
  let mA := fun x₁ y₁ x₂ y₂ ↦
    FA.toMatrix (TensorIdx.appendEquiv dX dY (x₁, y₁)) (TensorIdx.appendEquiv dX dY (x₂, y₂))
  let mB := fun z₁ w₁ z₂ w₂ ↦
    FB.toMatrix (TensorIdx.appendEquiv dZ dW (z₁, w₁)) (TensorIdx.appendEquiv dZ dW (z₂, w₂))
  let mC := fun x₁ z₁ x₂ z₂ ↦
    FC.toMatrix (TensorIdx.appendEquiv dX dZ (x₁, z₁)) (TensorIdx.appendEquiv dX dZ (x₂, z₂))
  let mD := fun y₁ w₁ y₂ w₂ ↦
    FD.toMatrix (TensorIdx.appendEquiv dY dW (y₁, w₁)) (TensorIdx.appendEquiv dY dW (y₂, w₂))
  let aStar := mA x₀ y₀ x₀ y₀; let bStar := mB z₀ w₀ z₀ w₀
  let cStar := mC x₀ z₀ x₀ z₀; let dStar := mD y₀ w₀ y₀ w₀
  have hbS : star bStar = -bStar := FB.skewHermitian_apply _ _
  have hcS : star cStar = -cStar := FC.skewHermitian_apply _ _
  have hdS : star dStar = -dStar := FD.skewHermitian_apply _ _
  have hmA_X : ∀ x₁ x₂ y, x₁ ≠ x₂ → mA x₁ y x₂ y = mC x₁ z₀ x₂ z₀ := fun x₁ x₂ y hx ↦ by
    simpa [mA, mC, hx] using hmaster x₁ x₂ y y z₀ z₀ w₀ w₀
  have hmA_Y : ∀ x y₁ y₂, y₁ ≠ y₂ → mA x y₁ x y₂ = mD y₁ w₀ y₂ w₀ := fun x y₁ y₂ hy ↦ by
    simpa [mA, mD, hy] using hmaster x x y₁ y₂ z₀ z₀ w₀ w₀
  have hmB_Z : ∀ z₁ z₂ w, z₁ ≠ z₂ → mB z₁ w z₂ w = mC x₀ z₁ x₀ z₂ := fun z₁ z₂ w hz ↦ by
    simpa [mB, mC, hz] using hmaster x₀ x₀ y₀ y₀ z₁ z₂ w w
  have hmB_W : ∀ z w₁ w₂, w₁ ≠ w₂ → mB z w₁ z w₂ = mD y₀ w₁ y₀ w₂ := fun z w₁ w₂ hw ↦ by
    simpa [mB, mD, hw] using hmaster x₀ x₀ y₀ y₀ z z w₁ w₂
  have hdiag_sum : aStar + bStar = cStar + dStar := by
    simpa [mA, mB, mC, mD, aStar, bStar, cStar, dStar] using hmaster x₀ x₀ y₀ y₀ z₀ z₀ w₀ w₀
  refine ⟨mkFreqDiagShift (fun x₁ x₂ ↦ mC x₁ z₀ x₂ z₀) (fun _ _ ↦ FC.skewHermitian_apply _ _)
      0 (by simp),
    mkFreqDiagShift (fun y₁ y₂ ↦ mD y₁ w₀ y₂ w₀) (fun _ _ ↦ FD.skewHermitian_apply _ _)
      (-bStar) (by simp [hbS]),
    mkFreqDiagShift (fun z₁ z₂ ↦ mC x₀ z₁ x₀ z₂) (fun _ _ ↦ FC.skewHermitian_apply _ _)
      (-cStar) (by simp [hcS]),
    mkFreqDiagShift (fun w₁ w₂ ↦ mD y₀ w₁ y₀ w₂) (fun _ _ ↦ FD.skewHermitian_apply _ _)
      (bStar - dStar) (by simp [hbS, hdS]; ring),
    fuseFreq_eq_of_blocks _ _ _ _ _ _ _ _ FA
      (fun x y ↦ by
        have hA : mA x y x y + bStar = mC x z₀ x z₀ + mD y w₀ y w₀ := by
          simpa [mA, mB, mC, mD, bStar] using hmaster x x y y z₀ z₀ w₀ w₀
        dsimp only [mA] at hA; linear_combination -hA)
      (fun x₁ x₂ y hx ↦ (hmA_X x₁ x₂ y hx).symm) (fun x y₁ y₂ hy ↦ (hmA_Y x y₁ y₂ hy).symm)
      (fun x₁ x₂ y₁ y₂ hx hy ↦ by simpa [hx, hy] using hmaster x₁ x₂ y₁ y₂ z₀ z₀ w₀ w₀),
    fuseFreq_eq_of_blocks _ _ _ _ _ _ _ _ FB
      (fun z w ↦ by
        have hB : aStar + mB z w z w = mC x₀ z x₀ z + mD y₀ w y₀ w := by
          simpa [mA, mB, mC, mD, aStar] using hmaster x₀ x₀ y₀ y₀ z z w w
        dsimp only [mB] at hB; linear_combination -hB + hdiag_sum)
      (fun z₁ z₂ w hz ↦ (hmB_Z z₁ z₂ w hz).symm) (fun z w₁ w₂ hw ↦ (hmB_W z w₁ w₂ hw).symm)
      (fun z₁ z₂ w₁ w₂ hz hw ↦ by simpa [hz, hw] using hmaster x₀ x₀ y₀ y₀ z₁ z₂ w₁ w₂),
    fuseFreq_eq_of_blocks _ _ _ _ _ _ _ _ FC
      (fun x z ↦ by
        have h1 : mA x y₀ x y₀ + bStar = mC x z₀ x z₀ + dStar := by
          simpa [mA, mB, mC, mD, bStar, dStar] using hmaster x x y₀ y₀ z₀ z₀ w₀ w₀
        have h2 : aStar + mB z w₀ z w₀ = mC x₀ z x₀ z + dStar := by
          simpa [mA, mB, mC, mD, aStar, dStar] using hmaster x₀ x₀ y₀ y₀ z z w₀ w₀
        have h3 : mA x y₀ x y₀ + mB z w₀ z w₀ = mC x z x z + dStar := by
          simpa [mA, mB, mC, mD, dStar] using hmaster x x y₀ y₀ z z w₀ w₀
        dsimp only [mC] at h3; linear_combination -h1 - h2 + h3 + hdiag_sum)
      (fun x₁ x₂ z hx ↦ (hmA_X x₁ x₂ y₀ hx).symm.trans (by
        simpa [mA, mC, hx] using hmaster x₁ x₂ y₀ y₀ z z w₀ w₀))
      (fun x z₁ z₂ hz ↦ (hmB_Z z₁ z₂ w₀ hz).symm.trans (by
        simpa [mB, mC, hz] using hmaster x x y₀ y₀ z₁ z₂ w₀ w₀))
      (fun x₁ x₂ z₁ z₂ hx hz ↦ by simpa [hx, hz] using (hmaster x₁ x₂ y₀ y₀ z₁ z₂ w₀ w₀).symm),
    fuseFreq_eq_of_blocks _ _ _ _ _ _ _ _ FD
      (fun y w ↦ by
        have h1 : mA x₀ y x₀ y + bStar = cStar + mD y w₀ y w₀ := by
          simpa [mA, mB, mC, mD, bStar, cStar] using hmaster x₀ x₀ y y z₀ z₀ w₀ w₀
        have h2 : aStar + mB z₀ w z₀ w = cStar + mD y₀ w y₀ w := by
          simpa [mA, mB, mC, mD, aStar, cStar] using hmaster x₀ x₀ y₀ y₀ z₀ z₀ w w
        have h3 : mA x₀ y x₀ y + mB z₀ w z₀ w = cStar + mD y w y w := by
          simpa [mA, mB, mC, mD, cStar] using hmaster x₀ x₀ y y z₀ z₀ w w
        dsimp only [mD] at h3; linear_combination -h1 - h2 + h3 + hdiag_sum)
      (fun y₁ y₂ w hy ↦ (hmA_Y x₀ y₁ y₂ hy).symm.trans (by
        simpa [mA, mD, hy] using hmaster x₀ x₀ y₁ y₂ z₀ z₀ w w))
      (fun y w₁ w₂ hw ↦ (hmB_W z₀ w₁ w₂ hw).symm.trans (by
        simpa [mB, mD, hw] using hmaster x₀ x₀ y y z₀ z₀ w₁ w₂))
      (fun y₁ y₂ w₁ w₂ hy hw ↦ by simpa [hy, hw] using (hmaster x₀ x₀ y₁ y₂ z₀ z₀ w₁ w₂).symm)⟩

private lemma coupling_cast_pair_eq {s₁ s₂ s : List ℕ} (hs : s₁ ++ s₂ = s)
    {K₁ : CouplingTensor s₁.length} {K₂ : CouplingTensor s₂.length} {K : CouplingTensor s.length}
    (h : fuseCoupling K₁ K₂ = CouplingTensor.cast (by rw [← hs, List.length_append]) K)
    (i : Fin s.length → Bool) :
    CouplingTensor.cast List.length_append.symm (fuseCoupling K₁ K₂)
      (fun a ↦ i (Fin.cast (congrArg List.length hs) a)) = K i := by
  subst hs
  simpa [CouplingTensor.cast_apply, Fin.cast_cast] using
    congrArg (fun M ↦ M (fun a ↦ i (Fin.cast List.length_append.symm a))) h

private lemma freq_cast_pair_eq {d₁ d₂ d : List ℕ} (hd : d₁ ++ d₂ = d)
    {F₁ : NatFreqTensor d₁} {F₂ : NatFreqTensor d₂} {F : NatFreqTensor d}
    (h : NatFreqTensor.fuseFreq F₁ F₂ = NatFreqTensor.cast hd.symm F) (α β : TensorIdx d) :
    (NatFreqTensor.fuseFreq F₁ F₂).toMatrix
      (TensorIdx.cast hd.symm α) (TensorIdx.cast hd.symm β) = F.toMatrix α β := by
  subst hd; simpa [NatFreqTensor.cast_toMatrix] using congrFun (congrFun (congrArg _ h) α) β

private lemma init_cast_pair_eq {d₁ d₂ d : List ℕ} (hd : d₁ ++ d₂ = d)
    {T₁ : TensorSpace d₁} {T₂ : TensorSpace d₂} {T : TensorSpace d}
    (h : TensorSpace.tensorProd T₁ T₂ = TensorSpace.cast hd.symm T) (α : TensorIdx d) :
    (TensorSpace.tensorProd T₁ T₂) (TensorIdx.cast hd.symm α) = T α := by
  subst hd; simpa [TensorSpace.cast_apply] using congrArg (fun S : TensorSpace _ ↦ S α) h

private lemma getElem_append4_swap (lX lY lZ lW : List ℕ) (r : ℕ)
    (hr : r < ((lX ++ lY) ++ (lZ ++ lW)).length) :
    ((lX ++ lZ) ++ (lY ++ lW))[(middleSwapPerm lX.length lY.length lZ.length lW.length
        ⟨r, by simpa only [List.length_append] using hr⟩).1]'
      (by have h := (middleSwapPerm lX.length lY.length lZ.length lW.length
            ⟨r, by simpa only [List.length_append] using hr⟩).2
          simp only [List.length_append]; omega) = ((lX ++ lY) ++ (lZ ++ lW))[r]'hr := by
  have hr_bd : r < (lX.length + lY.length) + (lZ.length + lW.length) := by
    simpa only [List.length_append] using hr
  let m := (middleSwapPerm lX.length lY.length lZ.length lW.length ⟨r, hr_bd⟩).1
  have hm_eq : m = if r < lX.length then r else if r < lX.length + lY.length then r + lZ.length
      else if r < lX.length + lY.length + lZ.length then r - lY.length else r := rfl
  change ((lX ++ lZ) ++ (lY ++ lW))[m]'_ = ((lX ++ lY) ++ (lZ ++ lW))[r]'hr
  by_cases h1 : r < lX.length
  · rw [getElem_eq_of_list_eq rfl (by simp [hm_eq, h1] : m = r) _
      (by simp only [List.length_append]; omega)]; simp [List.getElem_append_left, h1]
  · by_cases h2 : r < lX.length + lY.length
    · rw [getElem_eq_of_list_eq rfl (by simp [hm_eq, h1, h2] : m = r + lZ.length) _
          (by simp only [List.length_append]; omega),
        List.getElem_append_right (by simp only [List.length_append]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      exact getElem_eq_of_list_eq rfl (by simp only [List.length_append]; omega) _ _
    · by_cases h3 : r < lX.length + lY.length + lZ.length
      · rw [getElem_eq_of_list_eq rfl (by simp [hm_eq, h1, h2, h3] : m = r - lY.length) _
            (by simp only [List.length_append]; omega),
          List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (by omega),
          List.getElem_append_right (by simp only [List.length_append]; omega),
          List.getElem_append_left (by simp only [List.length_append]; omega)]
        exact getElem_eq_of_list_eq rfl (by simp only [List.length_append]; omega) _ _
      · rw [getElem_eq_of_list_eq rfl (by simp [hm_eq, h1, h2, h3] : m = r) _
            (by simp only [List.length_append]; omega),
          List.getElem_append_right (by simp only [List.length_append]; omega),
          List.getElem_append_right (by simp only [List.length_append]; omega),
          List.getElem_append_right (by simp only [List.length_append]; omega),
          List.getElem_append_right (by simp only [List.length_append]; omega)]
        exact getElem_eq_of_list_eq rfl (by simp only [List.length_append]; omega) _ _

private lemma quadIdx_shuffle_middle {dX dY dZ dW sA sB sC sD : List ℕ}
    (hA : sA = dX ++ dY) (hB : sB = dZ ++ dW) (hC : sC = dX ++ dZ) (hD : sD = dY ++ dW)
    (τ' : Equiv.Perm (Fin (sA ++ sB).length))
    (hτ' : τ' = permCast (by rw [hA, hB, List.length_append, List.length_append,
      List.length_append]) (middleSwapPerm dX.length dY.length dZ.length dW.length))
    (hshuf_sz : shuffleSize (sA ++ sB) τ' = sC ++ sD)
    (x : TensorIdx dX) (y : TensorIdx dY) (z : TensorIdx dZ) (w : TensorIdx dW) :
    (TensorIdx.shuffle τ').symm (TensorIdx.cast hshuf_sz.symm
        (TensorIdx.appendEquiv sC sD
          (TensorIdx.cast hC.symm (TensorIdx.appendEquiv dX dZ (x, z)),
           TensorIdx.cast hD.symm (TensorIdx.appendEquiv dY dW (y, w))))) =
      TensorIdx.appendEquiv sA sB
        (TensorIdx.cast hA.symm (TensorIdx.appendEquiv dX dY (x, y)),
         TensorIdx.cast hB.symm (TensorIdx.appendEquiv dZ dW (z, w))) := by
  apply TensorIdx.ext_getElem; intro r
  rw [TensorIdx.shuffle_symm_getElem τ' _ r.1 r.2,
    TensorIdx.cast_getElem hshuf_sz.symm _ _ (by rw [shuffleSize_length]; exact (τ' r).2)]
  have hLHS : (TensorIdx.appendEquiv sC sD
      (TensorIdx.cast hC.symm (TensorIdx.appendEquiv dX dZ (x, z)),
       TensorIdx.cast hD.symm (TensorIdx.appendEquiv dY dW (y, w)))).1 =
      (x.1 ++ z.1) ++ (y.1 ++ w.1) := by simp [TensorIdx.appendEquiv_apply_val]
  have hRHS : (TensorIdx.appendEquiv sA sB
      (TensorIdx.cast hA.symm (TensorIdx.appendEquiv dX dY (x, y)),
       TensorIdx.cast hB.symm (TensorIdx.appendEquiv dZ dW (z, w)))).1 =
      (x.1 ++ y.1) ++ (z.1 ++ w.1) := by simp [TensorIdx.appendEquiv_apply_val]
  have hr_len : r.1 < ((x.1 ++ y.1) ++ (z.1 ++ w.1)).length := by
    simpa only [List.length_append, hA, hB, x.length_val, y.length_val, z.length_val,
      w.length_val] using r.2
  have hτ_val : (τ' r).1 = (middleSwapPerm x.1.length y.1.length z.1.length w.1.length
      ⟨r.1, by simpa only [List.length_append] using hr_len⟩).1 := by
    subst hτ'; rw [permCast_apply, Fin.val_cast, middleSwapPerm_apply_val, middleSwapPerm_apply_val]
    simp only [Fin.val_cast, x.length_val, y.length_val, z.length_val]
  exact (getElem_eq_of_list_eq hLHS hτ_val _ _).trans
    ((getElem_append4_swap x.1 y.1 z.1 w.1 r.1 hr_len).trans
      (getElem_eq_of_list_eq hRHS.symm rfl hr_len _))

private lemma finAppend_eq_onesVec_iff {m₁ m₂ m : ℕ} (hm : m₁ + m₂ = m)
    (i₁ : Fin m₁ → Bool) (i₂ : Fin m₂ → Bool) :
    ((fun k : Fin m ↦ Fin.append i₁ i₂ (Fin.cast hm.symm k)) = onesVec m) ↔
      (i₁ = onesVec m₁ ∧ i₂ = onesVec m₂) := by
  subst hm; simp only [funext_iff, onesVec_apply, Fin.cast_refl, id_eq]
  refine ⟨fun h ↦ ⟨fun a ↦ by simpa only [Fin.append_left] using h (Fin.castAdd m₂ a),
    fun b ↦ by simpa only [Fin.append_right] using h (Fin.natAdd m₁ b)⟩,
    fun ⟨h₁, h₂⟩ k ↦ Fin.addCases (fun a ↦ by simp [h₁ a]) (fun b ↦ by simp [h₂ b]) k⟩

private lemma finAppend_apply_val {m₁ m₂ : ℕ} (u₁ : Fin m₁ → Bool) (u₂ : Fin m₂ → Bool)
    (r : Fin (m₁ + m₂)) :
    Fin.append u₁ u₂ r = if hr : r.1 < m₁ then u₁ ⟨r.1, hr⟩ else u₂ ⟨r.1 - m₁, by omega⟩ :=
  Fin.addCases (fun a ↦ by simp [Fin.append_left, a.2]) (fun b ↦ by
    have hlt : ¬ (Fin.natAdd m₁ b).1 < m₁ := by simp
    simp only [Fin.append_right, hlt, ↓reduceDIte]; exact congrArg u₂ (Fin.ext (by simp))) r

private lemma coupling_mul_kronecker {N : ℕ} (C₁ C₂ : CharSymbol N)
    (i : Fin (C₁ * C₂).size.length → Bool) :
    (C₁ * C₂).coupling i =
      (if (fun b ↦ i (Fin.cast (congrArg List.length (CharSymbol.size_mul C₁ C₂).symm)
          (Fin.cast List.length_append.symm (Fin.natAdd C₁.size.length b)))) =
            onesVec C₂.size.length then
        C₁.coupling (fun a ↦ i (Fin.cast (congrArg List.length (CharSymbol.size_mul C₁ C₂).symm)
          (Fin.cast List.length_append.symm (Fin.castAdd C₂.size.length a)))) else 0) +
      (if (fun a ↦ i (Fin.cast (congrArg List.length (CharSymbol.size_mul C₁ C₂).symm)
          (Fin.cast List.length_append.symm (Fin.castAdd C₂.size.length a)))) =
            onesVec C₁.size.length then
        C₂.coupling (fun b ↦ i (Fin.cast (congrArg List.length (CharSymbol.size_mul C₁ C₂).symm)
          (Fin.cast List.length_append.symm (Fin.natAdd C₁.size.length b)))) else 0) := by
  let i' : Fin (C₁.size ++ C₂.size).length → Bool :=
    fun r ↦ i (Fin.cast (congrArg List.length (CharSymbol.size_mul C₁ C₂).symm) r)
  have h1 : (C₁ * C₂).coupling i =
      CouplingTensor.cast (@List.length_append _ C₁.size C₂.size).symm
        (fuseCoupling C₁.coupling C₂.coupling) i' := by
    rw [CharSymbol.coupling_mul]; rfl
  rw [h1, CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]

private lemma primal_refinement_repr {N : ℕ} (A B C D : CharSymbol N)
    {σ : Equiv.Perm (Fin (A * B).rank)} (hσ : (A * B).shuffle σ = C * D) :
    ∃ X Y Z W : CharSymbol N,
      (X * Y).Equiv A ∧ (Z * W).Equiv B ∧ (X * Z).Equiv C ∧ (Y * W).Equiv D := by
  obtain ⟨dX, dY, dZ, dW, A', B', C', D', hA, hB, τ, hC, hD, hAA', hBB', hCC', hDD', hmid,
      hτ_cast⟩ := primal_shuffle_blocks A B C D hσ
  have hmA : dX.length + dY.length = A'.size.length := by rw [hA, List.length_append]
  have hmB : dZ.length + dW.length = B'.size.length := by rw [hB, List.length_append]
  have hmC : dX.length + dZ.length = C'.size.length := by rw [hC, List.length_append]
  have hmD : dY.length + dW.length = D'.size.length := by rw [hD, List.length_append]
  let KA : CouplingTensor (dX.length + dY.length) := CouplingTensor.cast hmA.symm A'.coupling
  let KB : CouplingTensor (dZ.length + dW.length) := CouplingTensor.cast hmB.symm B'.coupling
  let KC : CouplingTensor (dX.length + dZ.length) := CouplingTensor.cast hmC.symm C'.coupling
  let KD : CouplingTensor (dY.length + dW.length) := CouplingTensor.cast hmD.symm D'.coupling
  let τ' : Equiv.Perm (Fin (A' * B').size.length) := permCast (A' * B').rank_def τ
  have hshuf_sz : shuffleSize (A' * B').size τ' = (C' * D').size := by
    have hs := congrArg CharSymbol.size hmid; rwa [CharSymbol.shuffle_size] at hs
  have hK_master : ∀ iX iY iZ iW,
      (if iZ = onesVec dZ.length ∧ iW = onesVec dW.length then KA (Fin.append iX iY) else 0) +
      (if iX = onesVec dX.length ∧ iY = onesVec dY.length then KB (Fin.append iZ iW) else 0) =
      (if iY = onesVec dY.length ∧ iW = onesVec dW.length then KC (Fin.append iX iZ) else 0) +
      (if iX = onesVec dX.length ∧ iZ = onesVec dZ.length then KD (Fin.append iY iW) else 0) := by
    intro iX iY iZ iW
    have hmCD : (C' * D').size.length = (dX.length + dZ.length) + (dY.length + dW.length) := by
      rw [CharSymbol.size_mul, List.length_append, ← hmC, ← hmD]
    let iCD : Fin (C' * D').size.length → Bool :=
      fun r ↦ Fin.append (Fin.append iX iZ) (Fin.append iY iW) (Fin.cast hmCD r)
    have hiCD_val : ∀ (r : Fin (C' * D').size.length),
        iCD r = if hr1 : r.1 < dX.length + dZ.length then
            if hr0 : r.1 < dX.length then iX ⟨r.1, hr0⟩ else iZ ⟨r.1 - dX.length, by omega⟩
          else if hr2 : r.1 - (dX.length + dZ.length) < dY.length then
            iY ⟨r.1 - (dX.length + dZ.length), hr2⟩
          else iW ⟨(r.1 - (dX.length + dZ.length)) - dY.length,
            by have := lt_of_lt_of_eq r.2 hmCD; omega⟩ := fun r ↦ by
      have := lt_of_lt_of_eq r.2 hmCD; dsimp only [iCD]; rw [finAppend_apply_val]
      simp only [Fin.val_cast]
      by_cases hr1 : r.1 < dX.length + dZ.length <;> simp only [hr1, ↓reduceDIte]
      · exact finAppend_apply_val iX iZ ⟨r.1, hr1⟩
      · exact finAppend_apply_val iY iW ⟨r.1 - (dX.length + dZ.length), by omega⟩
    have hlen_shuf : (A' * B').size.length = (C' * D').size.length :=
      (shuffleSize_length _ τ').symm.trans (congrArg List.length hshuf_sz)
    have hsmAB : (A'.size ++ B'.size).length = (A' * B').size.length :=
      congrArg List.length (CharSymbol.size_mul A' B').symm
    have hsmCD : (C'.size ++ D'.size).length = (C' * D').size.length :=
      congrArg List.length (CharSymbol.size_mul C' D').symm
    have hc_L : (A' * B').coupling (fun r ↦ iCD (Fin.cast hlen_shuf (τ' r))) =
        (if iZ = onesVec dZ.length ∧ iW = onesVec dW.length then KA (Fin.append iX iY) else 0) +
          (if iX = onesVec dX.length ∧ iY = onesVec dY.length then
            KB (Fin.append iZ iW) else 0) := by
      rw [coupling_mul_kronecker]
      have harg_fst : (fun a : Fin A'.size.length ↦ iCD (Fin.cast hlen_shuf (τ'
          (Fin.cast hsmAB (Fin.cast List.length_append.symm (Fin.castAdd B'.size.length a)))))) =
          fun a ↦ Fin.append iX iY (Fin.cast hmA.symm a) := by
        ext a
        have hτa : (τ' (Fin.cast hsmAB (Fin.cast List.length_append.symm
            (Fin.castAdd B'.size.length a)))).1 =
            if a.1 < dX.length then a.1 else a.1 + dZ.length := by
          dsimp only [τ']; rw [hτ_cast]
          simp only [permCast_apply, Fin.val_cast, Fin.val_castAdd, middleSwapPerm_apply_val]
          split_ifs <;> omega
        rw [hiCD_val, finAppend_apply_val]; simp only [Fin.val_cast, hτa]
        by_cases ha : a.1 < dX.length
        · simp [ha, show a.1 < dX.length + dZ.length by omega]
        · have h1 : ¬ (a.1 + dZ.length < dX.length + dZ.length) := by omega
          have h2 : a.1 + dZ.length - (dX.length + dZ.length) < dY.length := by omega
          simp only [ha, ↓reduceIte, h1, ↓reduceDIte, h2]
          exact congrArg iY (Fin.ext (by simp; omega))
      have harg_snd : (fun b : Fin B'.size.length ↦ iCD (Fin.cast hlen_shuf (τ'
          (Fin.cast hsmAB (Fin.cast List.length_append.symm (Fin.natAdd A'.size.length b)))))) =
          fun b ↦ Fin.append iZ iW (Fin.cast hmB.symm b) := by
        ext b
        have hτb : (τ' (Fin.cast hsmAB (Fin.cast List.length_append.symm
            (Fin.natAdd A'.size.length b)))).1 =
            if b.1 < dZ.length then dX.length + b.1 else A'.size.length + b.1 := by
          dsimp only [τ']; rw [hτ_cast]
          simp only [permCast_apply, Fin.val_cast, Fin.val_natAdd, middleSwapPerm_apply_val]
          split_ifs <;> omega
        rw [hiCD_val, finAppend_apply_val]; simp only [Fin.val_cast, hτb]
        by_cases hb : b.1 < dZ.length
        · simp [hb, show dX.length + b.1 < dX.length + dZ.length by omega,
            show ¬ (dX.length + b.1 < dX.length) by omega]
        · have h1 : ¬ (A'.size.length + b.1 < dX.length + dZ.length) := by omega
          have h2 : ¬ (A'.size.length + b.1 - (dX.length + dZ.length) < dY.length) := by omega
          simp only [hb, ↓reduceIte, h1, ↓reduceDIte, h2]
          exact congrArg iW (Fin.ext (by simp; omega))
      rw [harg_fst, harg_snd]
      simp only [finAppend_eq_onesVec_iff hmB iZ iW, finAppend_eq_onesVec_iff hmA iX iY]; rfl
    have hc_R : (C' * D').coupling iCD =
        (if iY = onesVec dY.length ∧ iW = onesVec dW.length then KC (Fin.append iX iZ) else 0) +
          (if iX = onesVec dX.length ∧ iZ = onesVec dZ.length then
            KD (Fin.append iY iW) else 0) := by
      rw [coupling_mul_kronecker]
      have harg_fst : (fun a : Fin C'.size.length ↦ iCD (Fin.cast hsmCD
          (Fin.cast List.length_append.symm (Fin.castAdd D'.size.length a)))) =
          fun a ↦ Fin.append iX iZ (Fin.cast hmC.symm a) := by
        ext a; rw [hiCD_val, finAppend_apply_val]; simp [show a.1 < dX.length + dZ.length by omega]
      have harg_snd : (fun b : Fin D'.size.length ↦ iCD (Fin.cast hsmCD
          (Fin.cast List.length_append.symm (Fin.natAdd C'.size.length b)))) =
          fun b ↦ Fin.append iY iW (Fin.cast hmD.symm b) := by
        ext b; rw [hiCD_val, finAppend_apply_val]
        have hlt1 : ¬ (dX.length + dZ.length + b.1 < dX.length + dZ.length) := by omega
        simp only [Fin.val_cast, Fin.val_natAdd, ← hmC, hlt1, ↓reduceDIte,
          Nat.add_sub_cancel_left]
      rw [harg_fst, harg_snd]
      simp only [finAppend_eq_onesVec_iff hmD iY iW, finAppend_eq_onesVec_iff hmC iX iZ]; rfl
    exact hc_L.symm.trans ((CharSymbol.coupling_of_shuffle_eq τ' rfl hmid hshuf_sz iCD).trans hc_R)
  obtain ⟨KX, KY, KZ, KW, hKXY, hKZW, hKXZ, hKYW⟩ := splitCoupling_exists KA KB KC KD hK_master
  have hfull_split : ∀ j : Fin N,
      ∃ (pT : TensorSpace dX × TensorSpace dY × TensorSpace dZ × TensorSpace dW)
        (pF : NatFreqTensor dX × NatFreqTensor dY × NatFreqTensor dZ × NatFreqTensor dW),
        (‖pT.1‖ = 1 ∧ ‖pT.2.1‖ = 1 ∧ ‖pT.2.2.1‖ = 1 ∧ ‖pT.2.2.2‖ = 1) ∧
        (TensorSpace.tensorProd pT.1 pT.2.1 = TensorSpace.cast hA (A'.init j) ∧
         TensorSpace.tensorProd pT.2.2.1 pT.2.2.2 = TensorSpace.cast hB (B'.init j) ∧
         TensorSpace.tensorProd pT.1 pT.2.2.1 = TensorSpace.cast hC (C'.init j) ∧
         TensorSpace.tensorProd pT.2.1 pT.2.2.2 = TensorSpace.cast hD (D'.init j)) ∧
        (NatFreqTensor.fuseFreq pF.1 pF.2.1 = NatFreqTensor.cast hA (A'.freq j) ∧
         NatFreqTensor.fuseFreq pF.2.2.1 pF.2.2.2 = NatFreqTensor.cast hB (B'.freq j) ∧
         NatFreqTensor.fuseFreq pF.1 pF.2.2.1 = NatFreqTensor.cast hC (C'.freq j) ∧
         NatFreqTensor.fuseFreq pF.2.1 pF.2.2.2 = NatFreqTensor.cast hD (D'.freq j)) := by
    intro j
    let TA := TensorSpace.cast hA (A'.init j); let TB := TensorSpace.cast hB (B'.init j)
    let TC := TensorSpace.cast hC (C'.init j); let TD := TensorSpace.cast hD (D'.init j)
    have hshuf_sz' : shuffleSize (A'.size ++ B'.size) τ' = C'.size ++ D'.size := hshuf_sz
    have hmaster_init : ∀ x y z w,
        TA (TensorIdx.appendEquiv dX dY (x, y)) * TB (TensorIdx.appendEquiv dZ dW (z, w)) =
          TC (TensorIdx.appendEquiv dX dZ (x, z)) * TD (TensorIdx.appendEquiv dY dW (y, w)) := by
      intro x y z w
      let αCD : TensorIdx (C' * D').size := TensorIdx.appendEquiv C'.size D'.size
        (TensorIdx.cast hC.symm (TensorIdx.appendEquiv dX dZ (x, z)),
         TensorIdx.cast hD.symm (TensorIdx.appendEquiv dY dW (y, w)))
      have hi_eq := CharSymbol.init_of_shuffle_eq τ' rfl hmid hshuf_sz j αCD
      dsimp only [αCD] at hi_eq
      erw [quadIdx_shuffle_middle hA hB hC hD τ' hτ_cast hshuf_sz' x y z w] at hi_eq
      rw [CharSymbol.init_mul, TensorSpace.tensorProd_apply_appendEquiv, CharSymbol.init_mul,
        TensorSpace.tensorProd_apply_appendEquiv] at hi_eq
      simpa only [TA, TB, TC, TD, TensorSpace.cast_apply] using hi_eq
    obtain ⟨⟨x₀, y₀, z₀, w₀⟩, TX, TY, TZ, TW, hnX, hnY, hnZ, hnW, hiXY, hiZW, hiXZ, hiYW⟩ :=
      splitInit_exists TA TB TC TD (((TensorSpace.cast hA).norm_map _).trans (A'.init_norm j))
        (((TensorSpace.cast hB).norm_map _).trans (B'.init_norm j))
        (((TensorSpace.cast hC).norm_map _).trans (C'.init_norm j))
        (((TensorSpace.cast hD).norm_map _).trans (D'.init_norm j)) hmaster_init
    let FA := NatFreqTensor.cast hA (A'.freq j); let FB := NatFreqTensor.cast hB (B'.freq j)
    let FC := NatFreqTensor.cast hC (C'.freq j); let FD := NatFreqTensor.cast hD (D'.freq j)
    have hmaster_freq : ∀ (x₁ x₂ : TensorIdx dX) (y₁ y₂ : TensorIdx dY)
        (z₁ z₂ : TensorIdx dZ) (w₁ w₂ : TensorIdx dW),
        (if z₁ = z₂ ∧ w₁ = w₂ then FA.toMatrix (TensorIdx.appendEquiv dX dY (x₁, y₁))
          (TensorIdx.appendEquiv dX dY (x₂, y₂)) else 0) +
        (if x₁ = x₂ ∧ y₁ = y₂ then FB.toMatrix (TensorIdx.appendEquiv dZ dW (z₁, w₁))
          (TensorIdx.appendEquiv dZ dW (z₂, w₂)) else 0) =
        (if y₁ = y₂ ∧ w₁ = w₂ then FC.toMatrix (TensorIdx.appendEquiv dX dZ (x₁, z₁))
          (TensorIdx.appendEquiv dX dZ (x₂, z₂)) else 0) +
        (if x₁ = x₂ ∧ z₁ = z₂ then FD.toMatrix (TensorIdx.appendEquiv dY dW (y₁, w₁))
          (TensorIdx.appendEquiv dY dW (y₂, w₂)) else 0) := by
      intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
      let αCD₁ : TensorIdx (C' * D').size := TensorIdx.appendEquiv C'.size D'.size
        (TensorIdx.cast hC.symm (TensorIdx.appendEquiv dX dZ (x₁, z₁)),
         TensorIdx.cast hD.symm (TensorIdx.appendEquiv dY dW (y₁, w₁)))
      let αCD₂ : TensorIdx (C' * D').size := TensorIdx.appendEquiv C'.size D'.size
        (TensorIdx.cast hC.symm (TensorIdx.appendEquiv dX dZ (x₂, z₂)),
         TensorIdx.cast hD.symm (TensorIdx.appendEquiv dY dW (y₂, w₂)))
      have hf_eq := CharSymbol.freq_of_shuffle_eq τ' rfl hmid hshuf_sz j αCD₁ αCD₂
      dsimp only [αCD₁, αCD₂] at hf_eq
      erw [quadIdx_shuffle_middle hA hB hC hD τ' hτ_cast hshuf_sz' x₁ y₁ z₁ w₁,
        quadIdx_shuffle_middle hA hB hC hD τ' hτ_cast hshuf_sz' x₂ y₂ z₂ w₂] at hf_eq
      rw [CharSymbol.freq_mul, NatFreqTensor.fuseFreq_toMatrix_appendEquiv, CharSymbol.freq_mul,
        NatFreqTensor.fuseFreq_toMatrix_appendEquiv] at hf_eq
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hf_eq
      simpa only [FA, FB, FC, FD, NatFreqTensor.cast_toMatrix] using hf_eq
    obtain ⟨FX, FY, FZ, FW, hfXY, hfZW, hfXZ, hfYW⟩ :=
      splitFreq_exists x₀ y₀ z₀ w₀ FA FB FC FD hmaster_freq
    exact ⟨(TX, TY, TZ, TW), (FX, FY, FZ, FW), ⟨hnX, hnY, hnZ, hnW⟩,
      ⟨hiXY, hiZW, hiXZ, hiYW⟩, ⟨hfXY, hfZW, hfXZ, hfYW⟩⟩
  let pT := fun j ↦ (hfull_split j).choose
  let pF := fun j ↦ (hfull_split j).choose_spec.choose
  have hp_spec := fun j ↦ (hfull_split j).choose_spec.choose_spec
  let X : CharSymbol N := ⟨dX, KX, fun j ↦ (pF j).1, fun j ↦ (pT j).1, fun j ↦ (hp_spec j).1.1⟩
  let Y : CharSymbol N :=
    ⟨dY, KY, fun j ↦ (pF j).2.1, fun j ↦ (pT j).2.1, fun j ↦ (hp_spec j).1.2.1⟩
  let Z : CharSymbol N :=
    ⟨dZ, KZ, fun j ↦ (pF j).2.2.1, fun j ↦ (pT j).2.2.1, fun j ↦ (hp_spec j).1.2.2.1⟩
  let W : CharSymbol N :=
    ⟨dW, KW, fun j ↦ (pF j).2.2.2, fun j ↦ (pT j).2.2.2, fun j ↦ (hp_spec j).1.2.2.2⟩
  have hXY : X * Y = A' := CharSymbol.ext_mul_eq hA.symm
    (coupling_cast_pair_eq hA.symm hKXY) (fun j ↦ freq_cast_pair_eq hA.symm (hp_spec j).2.2.1)
    (fun j ↦ init_cast_pair_eq hA.symm (hp_spec j).2.1.1)
  have hZW : Z * W = B' := CharSymbol.ext_mul_eq hB.symm
    (coupling_cast_pair_eq hB.symm hKZW) (fun j ↦ freq_cast_pair_eq hB.symm (hp_spec j).2.2.2.1)
    (fun j ↦ init_cast_pair_eq hB.symm (hp_spec j).2.1.2.1)
  have hXZ : X * Z = C' := CharSymbol.ext_mul_eq hC.symm
    (coupling_cast_pair_eq hC.symm hKXZ) (fun j ↦ freq_cast_pair_eq hC.symm (hp_spec j).2.2.2.2.1)
    (fun j ↦ init_cast_pair_eq hC.symm (hp_spec j).2.1.2.2.1)
  have hYW : Y * W = D' := CharSymbol.ext_mul_eq hD.symm
    (coupling_cast_pair_eq hD.symm hKYW) (fun j ↦ freq_cast_pair_eq hD.symm (hp_spec j).2.2.2.2.2)
    (fun j ↦ init_cast_pair_eq hD.symm (hp_spec j).2.1.2.2.2)
  exact ⟨X, Y, Z, W, hXY.symm ▸ hAA'.symm, hZW.symm ▸ hBB'.symm, hXZ.symm ▸ hCC'.symm,
    hYW.symm ▸ hDD'.symm⟩

/-! ### 2. Primal Refinement and Unique Factorization in `CharSymbolQuot N` (Section 5.6) -/

namespace CharSymbolQuot

/-- 2×2 primal refinement property in `CharSymbolQuot N` for all `N : ℕ`: if `a * b = c * d`,
there exist `x, y, z, w` with `a = x * y`, `b = z * w`, `c = x * z`, and `d = y * w`. -/
theorem primal_refinement {N : ℕ} (a b c d : CharSymbolQuot N) (h : a * b = c * d) :
    ∃ x y z w : CharSymbolQuot N,
      a = x * y ∧ b = z * w ∧ c = x * z ∧ d = y * w := by
  induction a using Quotient.inductionOn with | h A =>
  induction b using Quotient.inductionOn with | h B =>
  induction c using Quotient.inductionOn with | h C =>
  induction d using Quotient.inductionOn with | h D =>
  change mk A * mk B = mk C * mk D at h
  rw [← mk_mul, ← mk_mul] at h
  obtain ⟨σ, hσ⟩ := (mk_eq_iff (A * B) (C * D)).mp h
  obtain ⟨X, Y, Z, W, hXY, hZW, hXZ, hYW⟩ := primal_refinement_repr A B C D hσ
  refine ⟨mk X, mk Y, mk Z, mk W, ?_, ?_, ?_, ?_⟩
  · change mk A = mk X * mk Y; rw [← mk_mul, mk_eq_iff]; exact hXY.symm
  · change mk B = mk Z * mk W; rw [← mk_mul, mk_eq_iff]; exact hZW.symm
  · change mk C = mk X * mk Z; rw [← mk_mul, mk_eq_iff]; exact hXZ.symm
  · change mk D = mk Y * mk W; rw [← mk_mul, mk_eq_iff]; exact hYW.symm

end CharSymbolQuot

end Papers.arxiv_2112_14272
