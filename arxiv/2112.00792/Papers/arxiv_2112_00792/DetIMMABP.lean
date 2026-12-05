module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import Papers.arxiv_2112_00792.LayeredABP

import CslibFrontier.Computability.Circuit.Bird
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Layered ABPs for Determinant and Iterated Matrix Multiplication

This module constructs explicit polynomial-size layered algebraic branching programs computing
`(genericMatrix K t).det` (on `(t - 1) * t^2 + 2 ≤ t^3 + 2` vertices via Bird's recurrence) and
`Cslib.Circuits.Arithmetic.imm K w d` (on `w * (d - 1) + 2` vertices) over any commutative ring.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped Matrix

section DetABP

private theorem totalDegree_X_le {R : Type*} [CommRing R] {σ : Type*} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  by_cases h : Nontrivial R
  · rw [MvPolynomial.totalDegree_X]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.1 h
    rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ R) 0]; simp

/-- Explicit layered ABP on `≤ t^3 + 2` vertices computing `(genericMatrix K t).det` over every
commutative ring `K` (using Bird's division-free matrix recurrence, giving `(t - 1) * t^2 + 2`
vertices for `t ≥ 1` and `1` vertex for `t = 0`). -/
theorem det_layeredABP (K : Type*) [CommRing K] (t : ℕ) :
    ∃ (m : ℕ) (P : LayeredABP K (Fin (t * t)) m),
      m ≤ t ^ 3 + 2 ∧ P.eval = (genericMatrix K t).det := by
  cases t with
  | zero =>
    refine ⟨1,
      { hm := Nat.zero_lt_one
        adj := 0
        adj_deg := fun _ _ => by simp
        strictUpper := fun _ _ _ => rfl
        layer := fun _ => 0
        layer_source := rfl
        layer_edge := fun _ _ h => absurd rfl h }, by omega, ?_⟩
    rw [LayeredABP.eval_def, LayeredABP.val_eq]
    simp [Matrix.det_fin_zero]
  | succ k =>
    cases k with
    | zero =>
      let P1 : LayeredABP K (Fin (1 * 1)) 2 :=
        { hm := by omega
          adj := Matrix.single 0 1 (MvPolynomial.X 0)
          adj_deg := fun i j => by
            simp only [Matrix.single, Matrix.of_apply]
            split_ifs
            · exact totalDegree_X_le _
            · simp
          strictUpper := fun i j hji => by
            simp only [Matrix.single, Matrix.of_apply]
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩; exact absurd hji (by decide)
            · rfl
          layer := fun i => i.1
          layer_source := rfl
          layer_edge := fun i j hij => by
            simp only [Matrix.single, Matrix.of_apply] at hij
            split_ifs at hij with h
            · rcases h with ⟨rfl, rfl⟩; rfl
            · exact absurd rfl hij }
      refine ⟨2, P1, by omega, ?_⟩
      let A := genericMatrix K 1
      have hdet : A.det = MvPolynomial.X 0 := by
        rw [Matrix.det_fin_one]; rfl
      rw [hdet, LayeredABP.eval_def, LayeredABP.val_eq]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      have hv0 : P1.val (0 : Fin 2) = 1 := by
        rw [LayeredABP.val_eq]; simp
      rw [hv0]
      simp [P1, Matrix.single]
    | succ k' =>
      -- `t = k' + 2 ≥ 2`, `k = k' + 1 ≥ 1` intermediate layers of size `t * t`.
      let t := k' + 2
      let nLay := k' + 1
      let m := nLay * (t * t) + 2
      have ht_pos : 0 < t := by dsimp only [t]; omega
      have hnLay_pos : 0 < nLay := by dsimp only [nLay]; omega
      have hm_eq : m = nLay * (t * t) + 2 := rfl
      have hm_ne0 : m - 1 ≠ 0 := by
        have : 1 ≤ nLay * (t * t) := Nat.mul_pos hnLay_pos (Nat.mul_pos ht_pos ht_pos)
        omega
      let A : Matrix (Fin t) (Fin t) (MvPolynomial (Fin (t * t)) K) := genericMatrix K t
      have hA_deg : ∀ a b : Fin t, (A a b).totalDegree ≤ 1 := fun a b => by
        dsimp only [A, genericMatrix, Matrix.of_apply]
        exact totalDegree_X_le _
      let decode : Fin m → Option (Fin nLay × Fin t × Fin t) := fun v =>
        if h0 : v.1 = 0 then none
        else if hlast : v.1 = m - 1 then none
        else
          let idx := v.1 - 1
          let ℓ : ℕ := idx / (t * t)
          let rem : ℕ := idx % (t * t)
          have hℓ : ℓ < nLay := by
            have hidx : idx < nLay * (t * t) := by omega
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hrem : rem < t * t := Nat.mod_lt _ (Nat.mul_pos ht_pos ht_pos)
          some (⟨ℓ, hℓ⟩, ⟨rem / t, Nat.div_lt_of_lt_mul hrem⟩, ⟨rem % t, Nat.mod_lt _ ht_pos⟩)
      have hdecode_ne0 : ∀ {v : Fin m} {x}, decode v = some x → v.1 ≠ 0 := by
        intro v x hv h0
        unfold decode at hv
        simp only [h0, ↓reduceDIte] at hv
        cases hv
      have hdecode_nel : ∀ {v : Fin m} {x}, decode v = some x → v.1 ≠ m - 1 := by
        intro v x hv hl
        unfold decode at hv
        simp only [hl, ↓reduceDIte] at hv
        cases hv
      let stepWeight (a b i j : Fin t) : MvPolynomial (Fin (t * t)) K :=
        if a = i ∧ i < b then A b j
        else if a = b ∧ i < a then -A i j
        else 0
      have hstep_deg : ∀ a b i j, (stepWeight a b i j).totalDegree ≤ 1 := fun a b i j => by
        dsimp only [stepWeight]
        split_ifs
        · exact hA_deg b j
        · rw [MvPolynomial.totalDegree_neg]; exact hA_deg i j
        · simp
      let P : LayeredABP K (Fin (t * t)) m :=
        { hm := by omega
          adj := Matrix.of fun u v =>
            if u.1 = 0 then
              match decode v with
              | some (⟨0, _⟩, i, j) => A i j
              | _ => 0
            else if v.1 = m - 1 then
              match decode u with
              | some (ℓ, a, b) =>
                if ℓ.1 = nLay - 1 then (-1 : MvPolynomial (Fin (t * t)) K) ^ nLay *
                  stepWeight a b ⟨0, ht_pos⟩ ⟨0, ht_pos⟩
                else 0
              | none => 0
            else
              match decode u, decode v with
              | some (ℓ₁, a, b), some (ℓ₂, i, j) =>
                if ℓ₂.1 = ℓ₁.1 + 1 then stepWeight a b i j else 0
              | _, _ => 0
          adj_deg := fun u v => by
            simp only [Matrix.of_apply]
            split_ifs with hu0 hvlast
            · cases decode v with
              | none => simp
              | some x =>
                rcases x with ⟨⟨ℓ, _⟩, i, j⟩
                cases ℓ with
                | zero => exact hA_deg i j
                | succ _ => simp
            · cases decode u with
              | none => simp
              | some x =>
                rcases x with ⟨ℓ, a, b⟩
                dsimp only
                split_ifs
                · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                  have h1 : ((-1 : MvPolynomial (Fin (t * t)) K) ^ nLay).totalDegree = 0 := by
                    rw [show (-1 : MvPolynomial (Fin (t * t)) K) ^ nLay =
                      MvPolynomial.C ((-1 : K) ^ nLay) by simp, MvPolynomial.totalDegree_C]
                  rw [h1, zero_add]; exact hstep_deg _ _ _ _
                · simp
            · cases decode u with
              | none => simp
              | some x =>
                cases decode v with
                | none => simp
                | some y =>
                  rcases x with ⟨ℓ₁, a, b⟩; rcases y with ⟨ℓ₂, i, j⟩
                  dsimp only
                  split_ifs
                  · exact hstep_deg _ _ _ _
                  · simp
          strictUpper := fun u v hvu => by
            simp only [Matrix.of_apply]
            split_ifs with hu0 hvlast
            · have hv0 : v.1 = 0 := by have : v.1 ≤ u.1 := hvu; omega
              have hdn : decode v = none := by unfold decode; simp [hv0]
              rw [hdn]
            · have hu_last : u.1 = m - 1 := by have : v.1 ≤ u.1 := hvu; omega
              have hdn : decode u = none := by unfold decode; simp [hu_last]
              rw [hdn]
            · cases hdu : decode u with
              | none => rfl
              | some x =>
                cases hdv : decode v with
                | none => rfl
                | some y =>
                  rcases x with ⟨ℓ₁, a, b⟩; rcases y with ⟨ℓ₂, i, j⟩
                  dsimp only
                  split_ifs with hℓ
                  · exfalso
                    have hv_ne0 : v.1 ≠ 0 := hdecode_ne0 hdv
                    have hu_nel : u.1 ≠ m - 1 := hdecode_nel hdu
                    simp only [decode, hu0, hu_nel, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hdu
                    simp only [decode, hv_ne0, hvlast, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hdv
                    have h1 : ℓ₁.1 = (u.1 - 1) / (t * t) := (congrArg Fin.val hdu.1).symm
                    have h2 : ℓ₂.1 = (v.1 - 1) / (t * t) := (congrArg Fin.val hdv.1).symm
                    have hle : (v.1 - 1) / (t * t) ≤ (u.1 - 1) / (t * t) :=
                      Nat.div_le_div_right (by have : v.1 ≤ u.1 := hvu; omega)
                    omega
                  · rfl
          layer := fun v =>
            if v.1 = 0 then 0
            else if v.1 = m - 1 then nLay + 1
            else (v.1 - 1) / (t * t) + 1
          layer_source := by simp
          layer_edge := fun u v huv => by
            simp only [Matrix.of_apply] at huv
            split_ifs at huv with hu0 hvlast
            · cases hdv : decode v with
              | none => simp [hdv] at huv
              | some x =>
                rcases x with ⟨⟨ℓ, hℓ⟩, i, j⟩
                cases ℓ with
                | zero =>
                  have hv0 : v.1 ≠ 0 := hdecode_ne0 hdv
                  have hvl : v.1 ≠ m - 1 := hdecode_nel hdv
                  simp only [decode, hv0, hvl, ↓reduceDIte, Option.some.injEq,
                    Prod.mk.injEq] at hdv
                  have hdiv : (v.1 - 1) / (t * t) = 0 := congrArg Fin.val hdv.1
                  simp [hu0, hv0, hvl, hdiv]
                | succ _ => simp [hdv] at huv
            · cases hdu : decode u with
              | none => simp [hdu] at huv
              | some x =>
                rcases x with ⟨ℓ, a, b⟩
                simp only [hdu] at huv
                split_ifs at huv with hℓ
                · have hul : u.1 ≠ m - 1 := hdecode_nel hdu
                  simp only [decode, hu0, hul, ↓reduceDIte, Option.some.injEq,
                    Prod.mk.injEq] at hdu
                  have hdiv : (u.1 - 1) / (t * t) = nLay - 1 := by
                    rw [← hℓ]; exact congrArg Fin.val hdu.1
                  have hadd : nLay - 1 + 1 = nLay := Nat.sub_add_cancel hnLay_pos
                  simp [hu0, hul, hvlast, hm_ne0, hdiv, hadd]
                · exact absurd rfl huv
            · cases hdu : decode u with
              | none => simp [hdu] at huv
              | some x =>
                cases hdv : decode v with
                | none => simp [hdu, hdv] at huv
                | some y =>
                  rcases x with ⟨ℓ₁, a, b⟩; rcases y with ⟨ℓ₂, i, j⟩
                  simp only [hdu, hdv] at huv
                  split_ifs at huv with hℓ
                  · have hul : u.1 ≠ m - 1 := hdecode_nel hdu
                    have hv0 : v.1 ≠ 0 := hdecode_ne0 hdv
                    simp only [decode, hu0, hul, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hdu
                    simp only [decode, hv0, hvlast, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hdv
                    have h1 : (u.1 - 1) / (t * t) = ℓ₁.1 := congrArg Fin.val hdu.1
                    have h2 : (v.1 - 1) / (t * t) = ℓ₂.1 := congrArg Fin.val hdv.1
                    simp [hu0, hul, hv0, hvlast, h1, h2, hℓ]
                  · exact absurd rfl huv }
      have hm_le : m ≤ t ^ 3 + 2 := by
        have hle : nLay ≤ t := by dsimp only [nLay, t]; omega
        have : nLay * (t * t) ≤ t * (t * t) := Nat.mul_le_mul_right _ hle
        have hpow : t ^ 3 = t * (t * t) := by ring
        omega
      -- Verify `P.val` matches the Bird iterates `(BirdDet.Spec.stepEntry A)^[ℓ] A`.
      let F : ℕ → Matrix (Fin t) (Fin t) (MvPolynomial (Fin (t * t)) K) :=
        fun ℓ => (BirdDet.Spec.stepEntry A)^[ℓ] A
      let q : Fin m → MvPolynomial (Fin (t * t)) K := fun v =>
        if v.1 = 0 then 1
        else if v.1 = m - 1 then (-1 : MvPolynomial (Fin (t * t)) K) ^ nLay * F nLay 0 0
        else
          match decode v with
          | some (ℓ, i, j) => F ℓ.1 i j
          | none => 0
      have hstep_sum : ∀ (M : Matrix (Fin t) (Fin t) (MvPolynomial (Fin (t * t)) K)) (i j : Fin t),
          (∑ a : Fin t, ∑ b : Fin t, M a b * stepWeight a b i j) =
            BirdDet.Spec.stepEntry A M i j := fun M i j => by
        rw [BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
        have hsplit : ∀ a b : Fin t, M a b * stepWeight a b i j =
            (if a = i ∧ i < b then M a b * A b j else 0) +
            (if a = b ∧ i < a then M a b * (-A i j) else 0) := fun a b => by
          dsimp only [stepWeight]
          split_ifs with h1 h2
          · exfalso; rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨_, hlt⟩; exact lt_irrefl _ hlt
          · simp
          · simp
          · simp
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hIoi : Finset.univ.filter (fun b : Fin t => i < b) = Finset.Ioi i := by
          ext b; simp
        have hsum1 : (∑ a : Fin t, ∑ b : Fin t, if a = i ∧ i < b then M a b * A b j else 0) =
            ∑ b ∈ Finset.Ioi i, M i b * A b j := by
          rw [Finset.sum_eq_single i]
          · simp only [true_and, ← Finset.sum_filter, hIoi]
          · intro a _ hai; simp [hai]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum2 : (∑ a : Fin t, ∑ b : Fin t, if a = b ∧ i < a then M a b * (-A i j) else 0) =
            (-∑ a ∈ Finset.Ioi i, M a a) * A i j := by
          have : ∀ a : Fin t,
              (∑ b : Fin t, if a = b ∧ i < a then M a b * (-A i j) else 0) =
              if i < a then M a a * (-A i j) else 0 := fun a => by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Ne.symm hba]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [this]
          rw [← Finset.sum_filter, ← Finset.sum_mul, hIoi]
          ring
        rw [hsum1, hsum2, add_comm]
      -- Encoding inverse to `decode`.
      let encode : Fin nLay × Fin t × Fin t → Fin m := fun ⟨ℓ, a, b⟩ =>
        ⟨1 + ℓ.1 * (t * t) + (a.1 * t + b.1), by
          have h1 : a.1 * t + b.1 < t * t := by nlinarith [a.2, b.2]
          have h2 : (ℓ.1 + 1) * (t * t) ≤ nLay * (t * t) := Nat.mul_le_mul_right _ ℓ.2
          have : 1 + ℓ.1 * (t * t) + (a.1 * t + b.1) < nLay * (t * t) + 2 := by nlinarith
          exact this⟩
      have hdecode_encode : ∀ x : Fin nLay × Fin t × Fin t, decode (encode x) = some x := by
        rintro ⟨⟨ℓ, hℓ⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
        have hrem : a * t + b < t * t := by nlinarith
        have hpos : (encode (⟨ℓ, hℓ⟩, ⟨a, ha⟩, ⟨b, hb⟩)).1 ≠ 0 := by simp [encode]
        have hnotlast : (encode (⟨ℓ, hℓ⟩, ⟨a, ha⟩, ⟨b, hb⟩)).1 ≠ m - 1 := by
          simp only [encode]
          have h2 : (ℓ + 1) * (t * t) ≤ nLay * (t * t) := Nat.mul_le_mul_right _ hℓ
          have hm1 : m - 1 = nLay * (t * t) + 1 := by omega
          nlinarith
        have hsub : 1 + ℓ * (t * t) + (a * t + b) - 1 = ℓ * (t * t) + (a * t + b) := by omega
        simp only [decode, hpos, hnotlast, ↓reduceDIte, encode, hsub]
        have hdiv : (ℓ * (t * t) + (a * t + b)) / (t * t) = ℓ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos ht_pos ht_pos),
            Nat.div_eq_of_lt hrem, zero_add]
        have hmod : (ℓ * (t * t) + (a * t + b)) % (t * t) = a * t + b := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
        have ha_eq : (a * t + b) / t = a := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht_pos, Nat.div_eq_of_lt hb, zero_add]
        have hb_eq : (a * t + b) % t = b := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
        refine congrArg some (Prod.ext (Fin.ext hdiv) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
        · exact (congrArg (· / t) hmod).trans ha_eq
        · exact (congrArg (· % t) hmod).trans hb_eq
      have hencode_decode : ∀ {v : Fin m} {x : Fin nLay × Fin t × Fin t},
          decode v = some x → encode x = v := by
        intro v ⟨⟨ℓ, hℓ⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ hv
        have hv0 : v.1 ≠ 0 := hdecode_ne0 hv
        have hvl : v.1 ≠ m - 1 := hdecode_nel hv
        simp only [decode, hv0, hvl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hv
        have h1 : (v.1 - 1) / (t * t) = ℓ := congrArg Fin.val hv.1
        have h2 : ((v.1 - 1) % (t * t)) / t = a := congrArg Fin.val hv.2.1
        have h3 : ((v.1 - 1) % (t * t)) % t = b := congrArg Fin.val hv.2.2
        apply Fin.ext
        simp only [encode]
        have hd1 := Nat.div_add_mod (v.1 - 1) (t * t)
        have hd2 := Nat.div_add_mod ((v.1 - 1) % (t * t)) t
        rw [h1] at hd1
        rw [h2, h3] at hd2
        have hv1 : 1 + (v.1 - 1) = v.1 := by omega
        linarith
      have hsum_layer : ∀ (ℓ₀ : Fin nLay) (g : Fin t → Fin t → MvPolynomial (Fin (t * t)) K),
          (∑ u : Fin m,
            match decode u with
            | some (ℓ, a, b) => if ℓ = ℓ₀ then g a b else 0
            | none => 0) = ∑ a : Fin t, ∑ b : Fin t, g a b := by
        intro ℓ₀ g
        let enc : Fin t × Fin t → Fin m := fun ab => encode (ℓ₀, ab.1, ab.2)
        have henc_inj : Function.Injective enc := fun p₁ p₂ h => by
          have hd : decode (encode (ℓ₀, p₁.1, p₁.2)) = decode (encode (ℓ₀, p₂.1, p₂.2)) :=
            congrArg decode h
          have h' : (ℓ₀, p₁.1, p₁.2) = (ℓ₀, p₂.1, p₂.2) :=
            Option.some.inj ((hdecode_encode (ℓ₀, p₁.1, p₁.2)).symm.trans
              (hd.trans (hdecode_encode (ℓ₀, p₂.1, p₂.2))))
          exact Prod.ext (congrArg (fun x => x.2.1) h') (congrArg (fun x => x.2.2) h')
        rw [← Finset.sum_subset (s₁ := Finset.univ.image enc) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp [enc, hdecode_encode]
        · intro u _ hu
          cases hdu : decode u with
          | none => rfl
          | some x =>
            rcases x with ⟨ℓ, a, b⟩
            dsimp only
            split_ifs with hℓ
            · exfalso; subst hℓ
              apply hu
              rw [Finset.mem_image]
              exact ⟨(a, b), Finset.mem_univ _, hencode_decode hdu⟩
            · rfl
      have hq_bellman :
          q = Pi.single ⟨0, P.hm⟩ (1 : MvPolynomial (Fin (t * t)) K) + q ᵥ* P.adj := by
        funext v
        rw [Pi.add_apply, Pi.single_apply, Matrix.vecMul, dotProduct]
        by_cases hv0 : v.1 = 0
        · have hv_eq : v = ⟨0, P.hm⟩ := Fin.ext hv0
          subst hv_eq
          simp only [q, ↓reduceIte]
          have hsum0 : (∑ u : Fin m, q u * P.adj u ⟨0, P.hm⟩) = 0 :=
            Finset.sum_eq_zero fun u _ => by
              rw [P.strictUpper u ⟨0, P.hm⟩ (Fin.zero_le _), mul_zero]
          rw [hsum0, add_zero]
        · have hv_ne0 : v ≠ ⟨0, P.hm⟩ := fun h => hv0 (congrArg Fin.val h)
          simp only [hv_ne0, ↓reduceIte, zero_add]
          by_cases hvl : v.1 = m - 1
          · simp only [q, hv0, ↓reduceIte]
            simp only [hvl, ↓reduceIte]
            have hF_succ : F nLay 0 0 = BirdDet.Spec.stepEntry A (F (nLay - 1)) 0 0 := by
              dsimp only [F]
              have hnl : nLay = (nLay - 1) + 1 := (Nat.sub_add_cancel hnLay_pos).symm
              nth_rw 1 [hnl]
              rw [Function.iterate_succ_apply']
            rw [hF_succ, ← hstep_sum, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [← hsum_layer ⟨nLay - 1, by omega⟩
              (fun a b => (-1 : MvPolynomial (Fin (t * t)) K) ^ nLay *
                (F (nLay - 1) a b * stepWeight a b 0 0))]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu0 : u.1 = 0
            · have hdu : decode u = none := by unfold decode; simp [hu0]
              have hdv : decode v = none := by unfold decode; simp [hvl]
              simp only [hdu, P, Matrix.of_apply, hu0, ↓reduceIte, hdv, mul_zero]
            · simp only [P, Matrix.of_apply, hu0, ↓reduceIte, hvl]
              cases hdu : decode u with
              | none => simp
              | some x =>
                rcases x with ⟨ℓ, a, b⟩
                have hul : u.1 ≠ m - 1 := hdecode_nel hdu
                simp only [hul, ↓reduceIte]
                have hiff : ℓ = ⟨nLay - 1, by omega⟩ ↔ ℓ.1 = nLay - 1 := Fin.ext_iff
                by_cases hℓ : ℓ.1 = nLay - 1
                · have hℓ' : ℓ = ⟨nLay - 1, by omega⟩ := hiff.2 hℓ
                  simp only [hℓ', ↓reduceIte]
                  change _ = F (nLay - 1) a b *
                    ((-1 : MvPolynomial (Fin (t * t)) K) ^ nLay * stepWeight a b 0 0)
                  ring
                · have hℓ' : ℓ ≠ ⟨nLay - 1, by omega⟩ := fun h => hℓ (hiff.1 h)
                  simp only [hℓ', hℓ, ↓reduceIte, mul_zero]
          · -- Internal node `v` with `decode v = some (ℓ₂, i, j)`.
            have hdv_some : ∃ x, decode v = some x := by
              unfold decode; simp only [hv0, hvl, ↓reduceDIte]; exact ⟨_, rfl⟩
            rcases hdv_some with ⟨⟨ℓ₂, i, j⟩, hdv⟩
            simp only [q, hv0, hvl, ↓reduceIte, hdv]
            cases hℓ₂ : ℓ₂.1 with
            | zero =>
              have hF0 : F 0 i j = A i j := rfl
              rw [hF0]
              rw [Finset.sum_eq_single ⟨0, P.hm⟩]
              · have hℓ₂_eq : ℓ₂ = ⟨0, hnLay_pos⟩ := Fin.ext hℓ₂
                subst hℓ₂_eq
                simp only [P, Matrix.of_apply, ↓reduceIte, hdv, one_mul]
              · intro u _ hu0
                have hu0' : u.1 ≠ 0 := fun h => hu0 (Fin.ext h)
                simp only [P, Matrix.of_apply, hu0', hvl, ↓reduceIte, hdv]
                cases decode u with
                | none => simp
                | some x =>
                  rcases x with ⟨ℓ₁, a, b⟩
                  simp [hℓ₂]
              · intro h; exact absurd (Finset.mem_univ _) h
            | succ ℓ₁ =>
              have hℓ₁_lt : ℓ₁ < nLay := by omega
              have hF_succ : F (ℓ₁ + 1) i j = BirdDet.Spec.stepEntry A (F ℓ₁) i j := by
                dsimp only [F]; rw [Function.iterate_succ_apply']
              rw [hF_succ, ← hstep_sum, ← hsum_layer ⟨ℓ₁, hℓ₁_lt⟩
                (fun a b => F ℓ₁ a b * stepWeight a b i j)]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu0 : u.1 = 0
              · have hdu : decode u = none := by unfold decode; simp [hu0]
                rcases ℓ₂ with ⟨vℓ₂, hvℓ₂⟩
                dsimp only at hℓ₂
                subst hℓ₂
                simp only [hdu, P, Matrix.of_apply, hu0, ↓reduceIte, hdv, mul_zero]
              · simp only [P, Matrix.of_apply, hu0, hvl, ↓reduceIte, hdv]
                cases hdu : decode u with
                | none => simp
                | some x =>
                  rcases x with ⟨ℓu, a, b⟩
                  have hul : u.1 ≠ m - 1 := hdecode_nel hdu
                  simp only [hul, ↓reduceIte]
                  have hiff : ℓu = ⟨ℓ₁, hℓ₁_lt⟩ ↔ ℓ₂.1 = ℓu.1 + 1 := by
                    rw [hℓ₂, Fin.ext_iff]; dsimp only; omega
                  by_cases hℓ : ℓ₂.1 = ℓu.1 + 1
                  · have hℓ' : ℓu = ⟨ℓ₁, hℓ₁_lt⟩ := hiff.2 hℓ
                    simp only [hℓ', hℓ, ↓reduceIte]
                  · have hℓ' : ℓu ≠ ⟨ℓ₁, hℓ₁_lt⟩ := fun h => hℓ (hiff.1 h)
                    simp only [hℓ', hℓ, ↓reduceIte, mul_zero]
      have hval := P.val_unique hq_bellman
      refine ⟨m, P, hm_le, ?_⟩
      rw [LayeredABP.eval_def, ← hval]
      simp only [q, hm_ne0, ↓reduceIte]
      have hbird := Cslib.Circuits.Bird.spec_eq_det A
      rw [BirdDet.Spec.birdDetSpec_succ] at hbird
      exact hbird

end DetABP

section IMMABP

/-- Explicit layered ABP on `w * (d - 1) + 2` vertices (for `d ≥ 1`, or `1` vertex for `d = 0`)
computing `Cslib.Circuits.Arithmetic.imm K w d` over every commutative ring `K`. -/
theorem imm_layeredABP (K : Type*) [CommRing K] (w d : ℕ) [NeZero w] :
    ∃ (m : ℕ) (P : LayeredABP K (Fin d × Fin w × Fin w) m),
      m ≤ w * (d - 1) + 2 ∧ P.eval = imm K w d := by
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  cases d with
  | zero =>
    refine ⟨1,
      { hm := Nat.zero_lt_one
        adj := 0
        adj_deg := fun _ _ => by simp
        strictUpper := fun _ _ _ => rfl
        layer := fun _ => 0
        layer_source := rfl
        layer_edge := fun _ _ h => absurd rfl h }, by omega, ?_⟩
    rw [LayeredABP.eval_def, LayeredABP.val_eq]
    simp [imm]
  | succ d' =>
    cases d' with
    | zero =>
      let P1 : LayeredABP K (Fin 1 × Fin w × Fin w) 2 :=
        { hm := by omega
          adj := Matrix.single 0 1 (MvPolynomial.X (0, 0, 0))
          adj_deg := fun i j => by
            simp only [Matrix.single, Matrix.of_apply]
            split_ifs
            · exact totalDegree_X_le _
            · simp
          strictUpper := fun i j hji => by
            simp only [Matrix.single, Matrix.of_apply]
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩; exact absurd hji (by decide)
            · rfl
          layer := fun i => i.1
          layer_source := rfl
          layer_edge := fun i j hij => by
            simp only [Matrix.single, Matrix.of_apply] at hij
            split_ifs at hij with h
            · rcases h with ⟨rfl, rfl⟩; rfl
            · exact absurd rfl hij }
      refine ⟨2, P1, by omega, ?_⟩
      rw [LayeredABP.eval_def, LayeredABP.val_eq]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      have hv0 : P1.val (0 : Fin 2) = 1 := by
        rw [LayeredABP.val_eq]; simp
      rw [hv0]
      simp [P1, Matrix.single, imm, immMatrix]
    | succ d'' =>
      -- `d = d'' + 2 ≥ 2`, `nLay = d'' + 1 ≥ 1` intermediate layers of width `w`.
      let d := d'' + 2
      let nLay := d'' + 1
      let m := w * nLay + 2
      have hnLay_pos : 0 < nLay := by dsimp only [nLay]; omega
      have hm_eq : m = w * nLay + 2 := rfl
      have hm_ne0 : m - 1 ≠ 0 := by
        have : 1 ≤ w * nLay := Nat.mul_pos hw hnLay_pos
        omega
      let decode : Fin m → Option (Fin nLay × Fin w) := fun v =>
        if h0 : v.1 = 0 then none
        else if hlast : v.1 = m - 1 then none
        else
          let idx := v.1 - 1
          have hℓ : idx / w < nLay := by
            have hidx : idx < w * nLay := by omega
            exact Nat.div_lt_of_lt_mul hidx
          some (⟨idx / w, hℓ⟩, ⟨idx % w, Nat.mod_lt _ hw⟩)
      have hdecode_ne0 : ∀ {v : Fin m} {x}, decode v = some x → v.1 ≠ 0 := by
        intro v x hv h0
        unfold decode at hv
        simp only [h0, ↓reduceDIte] at hv
        cases hv
      have hdecode_nel : ∀ {v : Fin m} {x}, decode v = some x → v.1 ≠ m - 1 := by
        intro v x hv hl
        unfold decode at hv
        simp only [hl, ↓reduceDIte] at hv
        cases hv
      let encode : Fin nLay × Fin w → Fin m := fun ⟨ℓ, a⟩ =>
        ⟨1 + ℓ.1 * w + a.1, by
          have h1 : (ℓ.1 + 1) * w ≤ nLay * w := Nat.mul_le_mul_right _ ℓ.2
          have : 1 + ℓ.1 * w + a.1 < w * nLay + 2 := by nlinarith [a.2]
          exact this⟩
      have hdecode_encode : ∀ x : Fin nLay × Fin w, decode (encode x) = some x := by
        rintro ⟨⟨ℓ, hℓ⟩, ⟨a, ha⟩⟩
        have hpos : (encode (⟨ℓ, hℓ⟩, ⟨a, ha⟩)).1 ≠ 0 := by simp [encode]
        have hnotl : (encode (⟨ℓ, hℓ⟩, ⟨a, ha⟩)).1 ≠ m - 1 := by
          simp only [encode]
          have h1 : (ℓ + 1) * w ≤ nLay * w := Nat.mul_le_mul_right _ hℓ
          have hm1 : m - 1 = w * nLay + 1 := by omega
          nlinarith
        have hsub : 1 + ℓ * w + a - 1 = ℓ * w + a := by omega
        simp only [decode, hpos, hnotl, ↓reduceDIte, encode, hsub]
        have hdiv : (ℓ * w + a) / w = ℓ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt ha, zero_add]
        have hmod : (ℓ * w + a) % w = a := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
        exact congrArg some (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
      have hencode_decode : ∀ {v : Fin m} {x : Fin nLay × Fin w},
          decode v = some x → encode x = v := by
        intro v ⟨⟨ℓ, hℓ⟩, ⟨a, ha⟩⟩ hv
        have hv0 : v.1 ≠ 0 := hdecode_ne0 hv
        have hvl : v.1 ≠ m - 1 := hdecode_nel hv
        simp only [decode, hv0, hvl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hv
        have h1 : (v.1 - 1) / w = ℓ := congrArg Fin.val hv.1
        have h2 : (v.1 - 1) % w = a := congrArg Fin.val hv.2
        apply Fin.ext
        simp only [encode]
        have hd1 := Nat.div_add_mod (v.1 - 1) w
        rw [h1, h2] at hd1
        have hv1 : 1 + (v.1 - 1) = v.1 := by omega
        linarith
      let P : LayeredABP K (Fin d × Fin w × Fin w) m :=
        { hm := by omega
          adj := Matrix.of fun u v =>
            if u.1 = 0 then
              match decode v with
              | some (⟨0, _⟩, b) => MvPolynomial.X (⟨0, by omega⟩, 0, b)
              | _ => 0
            else if v.1 = m - 1 then
              match decode u with
              | some (ℓ, a) =>
                if ℓ.1 = nLay - 1 then MvPolynomial.X (⟨nLay, by omega⟩, a, 0) else 0
              | none => 0
            else
              match decode u, decode v with
              | some (ℓ₁, a), some (ℓ₂, b) =>
                if ℓ₂.1 = ℓ₁.1 + 1 then
                  MvPolynomial.X (⟨ℓ₂.1, by omega⟩, a, b)
                else 0
              | _, _ => 0
          adj_deg := fun u v => by
            simp only [Matrix.of_apply]
            split_ifs
            · cases decode v with
              | none => simp
              | some x =>
                rcases x with ⟨⟨ℓ, _⟩, b⟩
                cases ℓ with
                | zero => exact totalDegree_X_le _
                | succ _ => simp
            · cases decode u with
              | none => simp
              | some x =>
                rcases x with ⟨ℓ, a⟩
                dsimp only
                split_ifs
                · exact totalDegree_X_le _
                · simp
            · cases decode u with
              | none => simp
              | some x =>
                cases decode v with
                | none => simp
                | some y =>
                  rcases x with ⟨ℓ₁, a⟩; rcases y with ⟨ℓ₂, b⟩
                  dsimp only
                  split_ifs
                  · exact totalDegree_X_le _
                  · simp
          strictUpper := fun u v hvu => by
            simp only [Matrix.of_apply]
            split_ifs with hu0 hvlast
            · have hv0 : v.1 = 0 := by have : v.1 ≤ u.1 := hvu; omega
              have hdn : decode v = none := by unfold decode; simp [hv0]
              rw [hdn]
            · have hul : u.1 = m - 1 := by have : v.1 ≤ u.1 := hvu; omega
              have hdn : decode u = none := by unfold decode; simp [hul]
              rw [hdn]
            · cases hdu : decode u with
              | none => rfl
              | some x =>
                cases hdv : decode v with
                | none => rfl
                | some y =>
                  rcases x with ⟨ℓ₁, a⟩; rcases y with ⟨ℓ₂, b⟩
                  dsimp only
                  split_ifs with hℓ
                  · exfalso
                    have hv0 : v.1 ≠ 0 := hdecode_ne0 hdv
                    have hul : u.1 ≠ m - 1 := hdecode_nel hdu
                    simp only [decode, hu0, hul, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hdu
                    simp only [decode, hv0, hvlast, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hdv
                    have h1 : ℓ₁.1 = (u.1 - 1) / w := (congrArg Fin.val hdu.1).symm
                    have h2 : ℓ₂.1 = (v.1 - 1) / w := (congrArg Fin.val hdv.1).symm
                    have hle : (v.1 - 1) / w ≤ (u.1 - 1) / w :=
                      Nat.div_le_div_right (by have : v.1 ≤ u.1 := hvu; omega)
                    omega
                  · rfl
          layer := fun v =>
            if v.1 = 0 then 0
            else if v.1 = m - 1 then nLay + 1
            else (v.1 - 1) / w + 1
          layer_source := by simp
          layer_edge := fun u v huv => by
            simp only [Matrix.of_apply] at huv
            split_ifs at huv with hu0 hvlast
            · cases hdv : decode v with
              | none => simp [hdv] at huv
              | some x =>
                rcases x with ⟨⟨ℓ, _⟩, b⟩
                cases ℓ with
                | zero =>
                  have hv0 : v.1 ≠ 0 := hdecode_ne0 hdv
                  have hvl : v.1 ≠ m - 1 := hdecode_nel hdv
                  simp only [decode, hv0, hvl, ↓reduceDIte, Option.some.injEq,
                    Prod.mk.injEq] at hdv
                  have hdiv : (v.1 - 1) / w = 0 := congrArg Fin.val hdv.1
                  simp [hu0, hv0, hvl, hdiv]
                | succ _ => simp [hdv] at huv
            · cases hdu : decode u with
              | none => simp [hdu] at huv
              | some x =>
                rcases x with ⟨ℓ, a⟩
                simp only [hdu] at huv
                split_ifs at huv with hℓ
                · have hul : u.1 ≠ m - 1 := hdecode_nel hdu
                  simp only [decode, hu0, hul, ↓reduceDIte, Option.some.injEq,
                    Prod.mk.injEq] at hdu
                  have hdiv : (u.1 - 1) / w = nLay - 1 := by
                    rw [← hℓ]; exact congrArg Fin.val hdu.1
                  have hadd : nLay - 1 + 1 = nLay := Nat.sub_add_cancel hnLay_pos
                  simp [hu0, hul, hvlast, hm_ne0, hdiv, hadd]
                · exact absurd rfl huv
            · cases hdu : decode u with
              | none => simp [hdu] at huv
              | some x =>
                cases hdv : decode v with
                | none => simp [hdu, hdv] at huv
                | some y =>
                  rcases x with ⟨ℓ₁, a⟩; rcases y with ⟨ℓ₂, b⟩
                  simp only [hdu, hdv] at huv
                  split_ifs at huv with hℓ
                  · have hul : u.1 ≠ m - 1 := hdecode_nel hdu
                    have hv0 : v.1 ≠ 0 := hdecode_ne0 hdv
                    simp only [decode, hu0, hul, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hdu
                    simp only [decode, hv0, hvlast, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hdv
                    have h1 : (u.1 - 1) / w = ℓ₁.1 := congrArg Fin.val hdu.1
                    have h2 : (v.1 - 1) / w = ℓ₂.1 := congrArg Fin.val hdv.1
                    simp [hu0, hul, hv0, hvlast, h1, h2, hℓ]
                  · exact absurd rfl huv }
      -- Define prefix products `pref k = (X_0 * ... * X_{k-1})` for `k ≤ d`.
      let pref : ∀ k : ℕ, k ≤ d →
          Matrix (Fin w) (Fin w) (MvPolynomial (Fin d × Fin w × Fin w) K) := fun k hk =>
        (List.ofFn (fun i : Fin k => immMatrix K w d ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).prod
      have hpref_congr : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ ≤ d) (hk₂ : k₂ ≤ d),
          pref k₁ hk₁ = pref k₂ hk₂ := by
        rintro k _ rfl _ _; rfl
      have hpref_succ : ∀ (k : ℕ) (hk : k + 1 ≤ d),
          pref (k + 1) hk = pref k (Nat.le_of_succ_le hk) * immMatrix K w d ⟨k, hk⟩ := by
        intro k hk
        dsimp only [pref]
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        rfl
      have hpref_one : pref 1 (by omega) = immMatrix K w d ⟨0, by omega⟩ := by
        dsimp only [pref]
        rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        rfl
      have hsum_layer : ∀ (ℓ₀ : Fin nLay) (g : Fin w → MvPolynomial (Fin d × Fin w × Fin w) K),
          (∑ u : Fin m,
            match decode u with
            | some (ℓ, a) => if ℓ = ℓ₀ then g a else 0
            | none => 0) = ∑ a : Fin w, g a := by
        intro ℓ₀ g
        let enc : Fin w → Fin m := fun a => encode (ℓ₀, a)
        have henc_inj : Function.Injective enc := fun a₁ a₂ h => by
          have hd : decode (encode (ℓ₀, a₁)) = decode (encode (ℓ₀, a₂)) := congrArg decode h
          exact congrArg Prod.snd
            (Option.some.inj ((hdecode_encode (ℓ₀, a₁)).symm.trans
              (hd.trans (hdecode_encode (ℓ₀, a₂)))))
        rw [← Finset.sum_subset (s₁ := Finset.univ.image enc) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h)]
          refine Finset.sum_congr rfl fun a _ => by simp [enc, hdecode_encode]
        · intro u _ hu
          cases hdu : decode u with
          | none => rfl
          | some x =>
            rcases x with ⟨ℓ, a⟩
            dsimp only
            split_ifs with hℓ
            · exfalso; subst hℓ
              apply hu
              rw [Finset.mem_image]
              exact ⟨a, Finset.mem_univ _, hencode_decode hdu⟩
            · rfl
      let q : Fin m → MvPolynomial (Fin d × Fin w × Fin w) K := fun v =>
        if v.1 = 0 then 1
        else if v.1 = m - 1 then pref d le_rfl 0 0
        else
          match decode v with
          | some (ℓ, b) => pref (ℓ.1 + 1) (by omega) 0 b
          | none => 0
      have hq_bellman : q = Pi.single ⟨0, P.hm⟩ 1 + q ᵥ* P.adj := by
        funext v
        rw [Pi.add_apply, Pi.single_apply, Matrix.vecMul, dotProduct]
        by_cases hv0 : v.1 = 0
        · have hv_eq : v = ⟨0, P.hm⟩ := Fin.ext hv0
          subst hv_eq
          simp only [q, ↓reduceIte]
          have hsum0 : (∑ u : Fin m, q u * P.adj u ⟨0, P.hm⟩) = 0 :=
            Finset.sum_eq_zero fun u _ => by
              rw [P.strictUpper u ⟨0, P.hm⟩ (Fin.zero_le _), mul_zero]
          rw [hsum0, add_zero]
        · have hv_ne0 : v ≠ ⟨0, P.hm⟩ := fun h => hv0 (congrArg Fin.val h)
          simp only [hv_ne0, ↓reduceIte, zero_add]
          by_cases hvl : v.1 = m - 1
          · simp only [q, hv0, ↓reduceIte]
            simp only [hvl, ↓reduceIte]
            have hmul := congrFun (congrFun (hpref_succ nLay le_rfl) 0) 0
            rw [Matrix.mul_apply] at hmul
            change pref (nLay + 1) le_rfl 0 0 = _
            rw [hmul]
            rw [← hsum_layer ⟨nLay - 1, by omega⟩
              (fun a => pref nLay (by omega) 0 a * immMatrix K w d ⟨nLay, by omega⟩ a 0)]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu0 : u.1 = 0
            · have hdu : decode u = none := by unfold decode; simp [hu0]
              have hdv : decode v = none := by unfold decode; simp [hvl]
              simp only [hdu, P, Matrix.of_apply, hu0, ↓reduceIte, hdv, mul_zero]
            · simp only [P, Matrix.of_apply, hu0, ↓reduceIte, hvl]
              cases hdu : decode u with
              | none => simp
              | some x =>
                rcases x with ⟨ℓ, a⟩
                have hul : u.1 ≠ m - 1 := hdecode_nel hdu
                simp only [hul, ↓reduceIte]
                have hiff : ℓ = ⟨nLay - 1, by omega⟩ ↔ ℓ.1 = nLay - 1 := Fin.ext_iff
                by_cases hℓ : ℓ.1 = nLay - 1
                · have hℓ1 : ℓ.1 + 1 = nLay := by omega
                  have hℓ' : ℓ = ⟨nLay - 1, by omega⟩ := hiff.2 hℓ
                  simp only [hℓ', ↓reduceIte, immMatrix, Matrix.of_apply]
                  rw [hpref_congr hℓ1 (by omega) (by omega)]
                · have hℓ' : ℓ ≠ ⟨nLay - 1, by omega⟩ := fun h => hℓ (hiff.1 h)
                  simp only [hℓ', hℓ, ↓reduceIte, mul_zero]
          · have hdv_some : ∃ x, decode v = some x := by
              unfold decode; simp only [hv0, hvl, ↓reduceDIte]; exact ⟨_, rfl⟩
            rcases hdv_some with ⟨⟨ℓ₂, b⟩, hdv⟩
            simp only [q, hv0, hvl, ↓reduceIte, hdv]
            rcases Nat.eq_zero_or_pos ℓ₂.1 with hℓ₂ | hℓ₂_pos
            · have hℓ₂_eq : ℓ₂ = ⟨0, hnLay_pos⟩ := Fin.ext hℓ₂
              rw [hpref_congr (by omega : ℓ₂.1 + 1 = 1) (by omega) (by omega), hpref_one]
              rw [Finset.sum_eq_single ⟨0, P.hm⟩]
              · subst hℓ₂_eq
                simp only [P, Matrix.of_apply, ↓reduceIte, hdv, one_mul, immMatrix]
              · intro u _ hu0
                have hu0' : u.1 ≠ 0 := fun h => hu0 (Fin.ext h)
                simp only [P, Matrix.of_apply, hu0', hvl, ↓reduceIte, hdv]
                cases decode u with
                | none => simp
                | some x => rcases x with ⟨ℓ₁, a⟩; simp [hℓ₂]
              · intro h; exact absurd (Finset.mem_univ _) h
            · let ℓ₁ := ℓ₂.1 - 1
              have hℓ₂ : ℓ₂.1 = ℓ₁ + 1 := (Nat.sub_add_cancel hℓ₂_pos).symm
              have hℓ₁_lt : ℓ₁ < nLay := by omega
              have hmul := congrFun (congrFun (hpref_succ (ℓ₁ + 1) (by omega)) 0) b
              rw [Matrix.mul_apply] at hmul
              rw [hpref_congr (by omega : ℓ₂.1 + 1 = (ℓ₁ + 1) + 1) (by omega) (by omega), hmul]
              rw [← hsum_layer ⟨ℓ₁, hℓ₁_lt⟩
                (fun a => pref (ℓ₁ + 1) (by omega) 0 a * immMatrix K w d ⟨ℓ₁ + 1, by omega⟩ a b)]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu0 : u.1 = 0
              · have hdu : decode u = none := by unfold decode; simp [hu0]
                have hadj : P.adj u v = 0 := by
                  simp only [P, Matrix.of_apply, hu0, ↓reduceIte, hdv]
                  rcases ℓ₂ with ⟨_ | k, _⟩
                  · simp at hℓ₂_pos
                  · rfl
                rw [hdu, hadj, mul_zero]
              · simp only [P, Matrix.of_apply, hu0, hvl, ↓reduceIte, hdv]
                cases hdu : decode u with
                | none => simp
                | some x =>
                  rcases x with ⟨ℓu, a⟩
                  have hul : u.1 ≠ m - 1 := hdecode_nel hdu
                  simp only [hul, ↓reduceIte]
                  have hiff : ℓu = ⟨ℓ₁, hℓ₁_lt⟩ ↔ ℓ₂.1 = ℓu.1 + 1 := by
                    rw [hℓ₂, Fin.ext_iff]; dsimp only; omega
                  by_cases hℓ : ℓ₂.1 = ℓu.1 + 1
                  · have hℓ' : ℓu = ⟨ℓ₁, hℓ₁_lt⟩ := hiff.2 hℓ
                    simp only [hℓ', hℓ, ↓reduceIte, immMatrix, Matrix.of_apply]
                    rw [hpref_congr (by omega : ℓu.1 + 1 = ℓ₁ + 1) (by omega) (by omega)]
                  · have hℓ' : ℓu ≠ ⟨ℓ₁, hℓ₁_lt⟩ := fun h => hℓ (hiff.1 h)
                    simp only [hℓ', hℓ, ↓reduceIte, mul_zero]
      have hval := P.val_unique hq_bellman
      refine ⟨m, P, ?_, ?_⟩
      · have hdn : d - 1 = nLay := by dsimp only [d, nLay]; omega
        rw [hdn]
      · rw [LayeredABP.eval_def, ← hval]
        simp only [q, hm_ne0, ↓reduceIte]
        rfl

end IMMABP

end Papers.arxiv_2112_00792
