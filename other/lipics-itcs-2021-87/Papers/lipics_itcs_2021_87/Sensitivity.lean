module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neta Dafni, Yuval Filmus, Noam Lifshitz,
   Nathan Lindzey, and Marc Vinyals, "Complexity Measures on the Symmetric Group and Beyond",
   lipics-itcs-2021-87, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_87.PseudoChar
public import Papers.lipics_itcs_2021_87.QuantumMeasures

import CslibFrontier.Computability.QueryComplexity.Huang
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sensitivity Theorem on `S_n` and Theorem 1

This file proves the inductive pseudo-character characterization of low-degree functions on `S_n`
(`mem_permLowDegree_of_permInner_pseudoChar_eq_zero`), deduces Huang's sensitivity theorem on
`S_n` (`permDegree_le_two_mul_permSensitivity_sq`, i.e., `deg(f) ≤ 2 s(f)²`), and assembles
**Theorem 1** (`theorem_1_complexity_measures_polynomially_related`), showing that all nine
complexity measures (`deg`, `adeg_{1/3}`, `D`, `C`, `UC`, `s`, `bs`, `fbs`, `Q_0`, `Q_{1/3}`)
on `S_n` are polynomially related.
-/

public section

namespace Papers.lipics_itcs_2021_87

open Finset

/-! ## Step C: Inductive characterization `W_m^⊥ ⊆ V_{m-1}` for `2m ≤ n` -/

/-- **Step C (Pseudo-character characterization of low degree on `S_n`)**:
For every `m ≥ 1` and `n ≥ 2 * m`, if `f : S_n → ℝ` is orthogonal to all degree-`m`
pseudo-characters, then `f ∈ permLowDegree ℝ n (m - 1)`. -/
theorem mem_permLowDegree_of_permInner_pseudoChar_eq_zero :
    ∀ (m : ℕ), 1 ≤ m → ∀ (n : ℕ), 2 * m ≤ n →
      ∀ (f : Equiv.Perm (Fin n) → ℝ),
        (∀ g ∈ pseudoCharSpan n m, permInner f g = 0) →
        f ∈ permLowDegree ℝ n (m - 1) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    cases m' with
    | zero =>
      intro _ n _ f horth
      have hswap_eq : ∀ (π : Equiv.Perm (Fin n)) (a b : Fin n),
          f (π * Equiv.swap a b) = f π := by
        intro π a b
        by_cases hab : a = b
        · subst hab
          have : Equiv.swap a a = 1 := Equiv.swap_self a
          rw [this, mul_one]
        · have hdisj : IsDisjointSwaps (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) :=
            ⟨fun _ ↦ hab, fun r s hrs ↦ absurd (Subsingleton.elim r s) hrs⟩
          have hmem : pseudoChar π (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) ∈ pseudoCharSpan n 1 :=
            Submodule.subset_span ⟨π, _, _, hdisj, rfl⟩
          have h0 := horth _ hmem
          rw [permInner_pseudoChar] at h0
          let y0 : Cslib.BitString 1 := fun _ ↦ false
          let y1 : Cslib.BitString 1 := fun _ ↦ true
          have huniv : (Finset.univ : Finset (Cslib.BitString 1)) = {y0, y1} := by
            ext y
            simp only [mem_univ, mem_insert, mem_singleton, true_iff]
            cases hy : y 0
            · left; funext k; rw [Subsingleton.elim k 0, hy]
            · right; funext k; rw [Subsingleton.elim k 0, hy]
          have hne01 : y0 ≠ y1 := fun h ↦ by
            have := congrFun h 0
            simp [y0, y1] at this
          rw [huniv, Finset.sum_pair hne01] at h0
          have hc0 : cubeEmbed π (swapFamily (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) y0 = π := by
            simp [cubeEmbed_apply, y0, disjointProd_false]
          have hc1 : cubeEmbed π (swapFamily (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) y1 =
              π * Equiv.swap a b := by
            have hy1_eq : y1 = Function.update (fun _ : Fin 1 ↦ false) 0 true := by
              funext k; rw [Subsingleton.elim k 0]; simp [y1]
            rw [hy1_eq, cubeEmbed_apply, disjointProd_single hdisj.pairwise_disjoint_support 0]
            rfl
          have hchi0 : Cslib.BitString.chi ℝ Finset.univ y0 = 1 := by simp [Cslib.BitString.chi, y0]
          have hchi1 : Cslib.BitString.chi ℝ Finset.univ y1 = -1 := by
            simp [Cslib.BitString.chi, y1]
          rw [hc0, hc1, hchi0, hchi1] at h0
          linarith
      have hconst : ∀ π : Equiv.Perm (Fin n), f π = f 1 := by
        intro π
        have hstep : ∀ σ : Equiv.Perm (Fin n), f (1 * σ) = f 1 := by
          intro σ
          induction σ using Equiv.Perm.swap_induction_on with
          | one => simp
          | swap_mul σ a b _ ihσ =>
            have hconj : (Equiv.swap a b * σ) = σ * Equiv.swap (σ⁻¹ a) (σ⁻¹ b) := by
              ext i
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.Perm.inv_def]
              by_cases h1 : i = σ.symm a
              · subst h1; simp
              · by_cases h2 : i = σ.symm b
                · subst h2
                  by_cases hab : b = a
                  · subst hab; simp
                  · simp [hab]
                · have h1' : σ i ≠ a := fun h ↦ h1 (by rw [← h, Equiv.symm_apply_apply])
                  have h2' : σ i ≠ b := fun h ↦ h2 (by rw [← h, Equiv.symm_apply_apply])
                  simp [h1, h2, h1', h2']
            rw [one_mul, hconj, hswap_eq]
            simpa using ihσ
        simpa using hstep π
      have hfeq : f = fun _ ↦ f 1 := funext hconst
      rw [hfeq]
      exact const_mem_permLowDegree 0 (f 1)
    | succ m =>
      intro _ n h2m f horth
      set k := m + 1
      have hk1 : 1 ≤ k := Nat.succ_pos m
      -- First prove `Δ_{(a b)} f ∈ permLowDegree ℝ n (k + 1)` for every `a ≠ b`
      have hdiff_swap : ∀ (a b : Fin n), a ≠ b →
          (fun π ↦ f π - f (π * Equiv.swap a b)) ∈ permLowDegree ℝ n (k + 1) := by
        intro a b hab
        classical
        have hpart : (fun π ↦ f π - f (π * Equiv.swap a b)) =
            ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2),
              fun π ↦ permMatrix ℝ π (a, p.1) * permMatrix ℝ π (b, p.2) *
                (f π - f (π * Equiv.swap a b)) := by
          funext π
          rw [Finset.sum_apply, Finset.sum_eq_single (π a, π b)]
          · simp [permMatrix_apply]
          · intro p _ hpne
            by_cases h1 : π a = p.1
            · have h2 : π b ≠ p.2 := fun h2 ↦ hpne (Prod.ext h1.symm h2.symm)
              simp [permMatrix_apply, h2]
            · simp [permMatrix_apply, h1]
          · intro hnot
            exact absurd (mem_filter.mpr ⟨mem_univ _, fun heq ↦ hab (π.injective heq)⟩) hnot
        rw [hpart]
        refine Submodule.sum_mem _ fun p hp ↦ ?_
        obtain ⟨u, v⟩ := p
        have huv : u ≠ v := (mem_filter.mp hp).2
        have hcard1 : Fintype.card {i : Fin n // i ≠ a ∧ i ≠ b} = n - 2 := by
          have heq : Fintype.card {i : Fin n // i ≠ a ∧ i ≠ b} =
              ((Finset.univ.erase a).erase b).card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp [and_comm])
          rw [heq, Finset.card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
            Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, Fintype.card_fin]
          omega
        have hcard2 : Fintype.card {j : Fin n // j ≠ u ∧ j ≠ v} = n - 2 := by
          have heq : Fintype.card {j : Fin n // j ≠ u ∧ j ≠ v} =
              ((Finset.univ.erase u).erase v).card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp [and_comm])
          rw [heq, Finset.card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
            Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
          omega
        let eDom : Fin (n - 2) ≃ {i : Fin n // i ≠ a ∧ i ≠ b} :=
          (Fintype.equivFinOfCardEq hcard1).symm
        let eCod : Fin (n - 2) ≃ {j : Fin n // j ≠ u ∧ j ≠ v} :=
          (Fintype.equivFinOfCardEq hcard2).symm
        -- Restrict any `π` with `π a = u, π b = v` to `Equiv.Perm (Fin (n - 2))`
        let restrictPerm (π : Equiv.Perm (Fin n)) (hπ : π a = u ∧ π b = v) :
            Equiv.Perm (Fin (n - 2)) :=
          let eMid : {i : Fin n // i ≠ a ∧ i ≠ b} ≃ {j : Fin n // j ≠ u ∧ j ≠ v} := {
            toFun := fun ⟨i, h1, h2⟩ ↦
              ⟨π i, fun h ↦ h1 (π.injective (h.trans hπ.1.symm)),
                fun h ↦ h2 (π.injective (h.trans hπ.2.symm))⟩
            invFun := fun ⟨j, h1, h2⟩ ↦
              ⟨π.symm j, fun h ↦ h1 (by rw [← Equiv.apply_symm_apply π j, h, hπ.1]),
                fun h ↦ h2 (by rw [← Equiv.apply_symm_apply π j, h, hπ.2])⟩
            left_inv := fun ⟨i, _, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply π i)
            right_inv := fun ⟨j, _, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply π j)
          }
          (eDom.trans eMid).trans eCod.symm
        let liftFun (ρ : Equiv.Perm (Fin (n - 2))) : Fin n → Fin n := fun i ↦
          if hia : i = a then u
          else if hib : i = b then v
          else (eCod (ρ (eDom.symm ⟨i, hia, hib⟩))).1
        let liftInv (ρ : Equiv.Perm (Fin (n - 2))) : Fin n → Fin n := fun j ↦
          if hju : j = u then a
          else if hjv : j = v then b
          else (eDom (ρ⁻¹ (eCod.symm ⟨j, hju, hjv⟩))).1
        let liftPerm (ρ : Equiv.Perm (Fin (n - 2))) : Equiv.Perm (Fin n) := {
          toFun := liftFun ρ
          invFun := liftInv ρ
          left_inv := fun i ↦ by
            simp only [liftFun, liftInv]
            by_cases hia : i = a
            · simp [hia]
            · by_cases hib : i = b
              · simp [hib, hab.symm, huv.symm]
              · have hne := (eCod (ρ (eDom.symm ⟨i, hia, hib⟩))).2
                simp [hia, hib, hne.1, hne.2]
          right_inv := fun j ↦ by
            simp only [liftFun, liftInv]
            by_cases hju : j = u
            · simp [hju]
            · by_cases hjv : j = v
              · simp [hjv, hab.symm, huv.symm]
              · have hne := (eDom (ρ⁻¹ (eCod.symm ⟨j, hju, hjv⟩))).2
                simp only [hju, hjv, ↓reduceDIte, hne.1, hne.2]
                have h1 : eDom.symm ⟨(eDom (ρ⁻¹ (eCod.symm ⟨j, hju, hjv⟩))).1, hne⟩ =
                    ρ⁻¹ (eCod.symm ⟨j, hju, hjv⟩) := eDom.symm_apply_apply _
                rw [h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        }
        have hlift_a : ∀ ρ, liftPerm ρ a = u := fun ρ ↦ by simp [liftPerm, liftFun]
        have hlift_b : ∀ ρ, liftPerm ρ b = v := fun ρ ↦ by simp [liftPerm, liftFun, hab.symm]
        have hlift_other : ∀ ρ (x : Fin (n - 2)),
            liftPerm ρ (eDom x).1 = (eCod (ρ x)).1 := fun ρ x ↦ by
          have hx := (eDom x).2
          simp [liftPerm, liftFun, hx.1, hx.2]
        have hlift_mul_swap : ∀ (ρ : Equiv.Perm (Fin (n - 2))) (x y : Fin (n - 2)),
            liftPerm (ρ * Equiv.swap x y) = liftPerm ρ * Equiv.swap (eDom x).1 (eDom y).1 := by
          intro ρ x y
          refine Equiv.ext fun i ↦ ?_
          by_cases hia : i = a
          · rw [hia]
            have hne1 : a ≠ (eDom x).1 := (eDom x).2.1.symm
            have hne2 : a ≠ (eDom y).1 := (eDom y).2.1.symm
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hlift_a]
          · by_cases hib : i = b
            · rw [hib]
              have hne1 : b ≠ (eDom x).1 := (eDom x).2.2.symm
              have hne2 : b ≠ (eDom y).1 := (eDom y).2.2.symm
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hlift_b]
            · let z : Fin (n - 2) := eDom.symm ⟨i, hia, hib⟩
              have hzi : (eDom z).1 = i := by simp [z]
              rw [← hzi, hlift_other]
              by_cases hzx : z = x
              · subst hzx; simp [Equiv.Perm.mul_apply, hlift_other]
              · by_cases hzy : z = y
                · subst hzy; simp [Equiv.Perm.mul_apply, hlift_other]
                · have hne1 : (eDom z).1 ≠ (eDom x).1 := fun h ↦
                    hzx (eDom.injective (Subtype.ext h))
                  have hne2 : (eDom z).1 ≠ (eDom y).1 := fun h ↦
                    hzy (eDom.injective (Subtype.ext h))
                  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy,
                    Equiv.swap_apply_of_ne_of_ne hne1 hne2, hlift_other]
        let gRes : Equiv.Perm (Fin (n - 2)) → ℝ :=
          fun ρ ↦ f (liftPerm ρ) - f (liftPerm ρ * Equiv.swap a b)
        have hgRes_orth : ∀ h ∈ pseudoCharSpan (n - 2) k, permInner gRes h = 0 := by
          refine fun h hh ↦ permInner_eq_zero_of_mem_span (fun p hp ↦ ?_) hh
          obtain ⟨ρ₀, a₀, b₀, hdisj₀, rfl⟩ := hp
          rw [permInner_pseudoChar]
          let a₁ : Fin (k + 1) → Fin n := Fin.snoc (fun r ↦ (eDom (a₀ r)).1) a
          let b₁ : Fin (k + 1) → Fin n := Fin.snoc (fun r ↦ (eDom (b₀ r)).1) b
          have hdisj₁ : IsDisjointSwaps a₁ b₁ := by
            refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
            · refine Fin.lastCases ?_ (fun r' ↦ ?_) r
              · simpa [a₁, b₁] using hab
              · simp only [a₁, b₁, Fin.snoc_castSucc]
                exact fun h ↦ hdisj₀.1 r' (eDom.injective (Subtype.ext h))
            · revert hrs
              refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;>
                refine Fin.lastCases ?_ (fun s' ↦ ?_) s <;> intro hrs
              · exact absurd rfl hrs
              · simp only [a₁, b₁, Fin.snoc_last, Fin.snoc_castSucc, Finset.disjoint_left,
                  mem_insert, mem_singleton]
                intro x hx1 hx2
                rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                · exact (eDom (a₀ s')).2.1 h.symm
                · exact (eDom (b₀ s')).2.1 h.symm
                · exact (eDom (a₀ s')).2.2 h.symm
                · exact (eDom (b₀ s')).2.2 h.symm
              · simp only [a₁, b₁, Fin.snoc_last, Fin.snoc_castSucc, Finset.disjoint_left,
                  mem_insert, mem_singleton]
                intro x hx1 hx2
                rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                · exact (eDom (a₀ r')).2.1 h
                · exact (eDom (a₀ r')).2.2 h
                · exact (eDom (b₀ r')).2.1 h
                · exact (eDom (b₀ r')).2.2 h
              · simp only [a₁, b₁, Fin.snoc_castSucc, Finset.disjoint_left, mem_insert,
                  mem_singleton]
                intro x hx1 hx2
                have hrs' : r' ≠ s' := fun h ↦ hrs (congrArg Fin.castSucc h)
                have hdisj_rs := hdisj₀.2 hrs'
                rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                · exact Finset.disjoint_left.mp hdisj_rs (mem_insert_self _ _)
                    (eDom.injective (Subtype.ext h) ▸ mem_insert_self _ _)
                · exact Finset.disjoint_left.mp hdisj_rs (mem_insert_self _ _)
                    (eDom.injective (Subtype.ext h) ▸ mem_insert_of_mem (mem_singleton_self _))
                · exact Finset.disjoint_left.mp hdisj_rs
                    (mem_insert_of_mem (mem_singleton_self _))
                    (eDom.injective (Subtype.ext h) ▸ mem_insert_self _ _)
                · exact Finset.disjoint_left.mp hdisj_rs
                    (mem_insert_of_mem (mem_singleton_self _))
                    (eDom.injective (Subtype.ext h) ▸ mem_insert_of_mem (mem_singleton_self _))
          have h0 : permInner f (pseudoChar (liftPerm ρ₀) a₁ b₁) = 0 :=
            horth _ (Submodule.subset_span ⟨liftPerm ρ₀, a₁, b₁, hdisj₁, rfl⟩)
          rw [permInner_pseudoChar] at h0
          let splitEquiv : Cslib.BitString (k + 1) ≃ Cslib.BitString k × Bool := {
            toFun := fun y ↦ (fun r ↦ y r.castSucc, y (Fin.last k))
            invFun := fun ⟨y', c⟩ ↦ Fin.snoc y' c
            left_inv := fun y ↦ by
              funext r
              refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> simp
            right_inv := fun ⟨y', c⟩ ↦ by ext <;> simp
          }
          have hlift_cube (y' : Cslib.BitString k) (c : Bool) :
              cubeEmbed (liftPerm ρ₀) (swapFamily a₁ b₁) (Fin.snoc (α := fun _ ↦ Bool) y' c) =
                liftPerm (cubeEmbed ρ₀ (swapFamily a₀ b₀) y') *
                  (if c then Equiv.swap a b else 1) := by
            simp only [cubeEmbed_apply, disjointProd_eq_prod]
            have hofFn : (List.ofFn fun r : Fin (k + 1) ↦
                if Fin.snoc (α := fun _ ↦ Bool) y' c r then swapFamily a₁ b₁ r else 1) =
              (List.ofFn fun r : Fin k ↦
                if y' r then Equiv.swap (eDom (a₀ r)).1 (eDom (b₀ r)).1 else 1) ++
              [if c then Equiv.swap a b else 1] := by
              rw [List.ofFn_succ']
              simp [a₁, b₁, swapFamily_apply]
            rw [hofFn, List.prod_append, List.prod_singleton, ← mul_assoc]
            congr 1
            have hlist : ∀ (ρ : Equiv.Perm (Fin (n - 2)))
                (xs : List (Option (Fin (n - 2) × Fin (n - 2)))),
                liftPerm (ρ * (xs.map fun o ↦ match o with
                  | none => 1 | some p => Equiv.swap p.1 p.2).prod) =
                liftPerm ρ * (xs.map fun o ↦ match o with
                  | none => 1 | some p => Equiv.swap (eDom p.1).1 (eDom p.2).1).prod := by
              intro ρ xs
              induction xs generalizing ρ with
              | nil => simp
              | cons o xs ih =>
                simp only [List.map_cons, List.prod_cons, ← mul_assoc]
                cases o with
                | none => simpa using ih ρ
                | some p => rw [← hlift_mul_swap ρ p.1 p.2]; exact ih (ρ * Equiv.swap p.1 p.2)
            let xs : List (Option (Fin (n - 2) × Fin (n - 2))) :=
              List.ofFn fun r : Fin k ↦ if y' r then some (a₀ r, b₀ r) else none
            have h1 : (xs.map fun o ↦ match o with
                | none => (1 : Equiv.Perm (Fin (n - 2))) | some p => Equiv.swap p.1 p.2) =
              List.ofFn fun r : Fin k ↦ if y' r then swapFamily a₀ b₀ r else 1 := by
              simp only [xs, List.map_ofFn]
              congr 1; funext r; cases hy : y' r <;> simp [hy, swapFamily_apply]
            have h2 : (xs.map fun o ↦ match o with
                | none => (1 : Equiv.Perm (Fin n))
                | some p => Equiv.swap (eDom p.1).1 (eDom p.2).1) =
              List.ofFn fun r : Fin k ↦
                if y' r then Equiv.swap (eDom (a₀ r)).1 (eDom (b₀ r)).1 else 1 := by
              simp only [xs, List.map_ofFn]
              congr 1; funext r; cases hy : y' r <;> simp [hy]
            rw [← h1, ← h2]
            exact (hlist ρ₀ xs).symm
          have hchi_snoc (y' : Cslib.BitString k) (c : Bool) :
              Cslib.BitString.chi ℝ Finset.univ (Fin.snoc y' c) =
                (if c then (-1 : ℝ) else 1) * Cslib.BitString.chi ℝ Finset.univ y' := by
            simp only [Cslib.BitString.chi, Fin.prod_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            cases c <;> simp [mul_comm]
          have hsum_split :
              (∑ y : Cslib.BitString (k + 1),
                f (cubeEmbed (liftPerm ρ₀) (swapFamily a₁ b₁) y) *
                  Cslib.BitString.chi ℝ Finset.univ y) =
              ∑ y' : Cslib.BitString k,
                gRes (cubeEmbed ρ₀ (swapFamily a₀ b₀) y') *
                  Cslib.BitString.chi ℝ Finset.univ y' := by
            rw [← Equiv.sum_comp splitEquiv.symm]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [Fintype.sum_bool]
            simp only [splitEquiv, Equiv.coe_fn_symm_mk, hlift_cube, hchi_snoc, gRes]
            simp only [↓reduceIte, Bool.false_eq_true, mul_one]
            ring
          rw [← hsum_split]
          exact h0
        have hgRes_low : gRes ∈ permLowDegree ℝ (n - 2) (k - 1) :=
          ih hk1 (n - 2) (by omega) gRes hgRes_orth
        have hlift_mem : ∀ h : Equiv.Perm (Fin (n - 2)) → ℝ,
            h ∈ permLowDegree ℝ (n - 2) (k - 1) →
            (fun π : Equiv.Perm (Fin n) ↦
              if hπ : π a = u ∧ π b = v then h (restrictPerm π hπ) else 0) ∈
              permLowDegree ℝ n (k + 1) := by
          intro h hh
          induction hh using Submodule.span_induction with
          | mem g₀ hg₀ =>
            obtain ⟨S₀, hS₀, rfl⟩ := hg₀
            let S₁ : Finset (Fin n × Fin n) :=
              insert (a, u) (insert (b, v) (S₀.image fun q ↦ ((eDom q.1).1, (eCod q.2).1)))
            have heq_mon : (fun π : Equiv.Perm (Fin n) ↦
                if hπ : π a = u ∧ π b = v then permMonomial ℝ S₀ (restrictPerm π hπ) else 0) =
                permMonomial ℝ S₁ := by
              funext π
              by_cases hπ : π a = u ∧ π b = v
              · simp only [hπ, permMonomial_apply]
                refine if_congr ?_ rfl rfl
                constructor
                · intro hall p hp
                  simp only [S₁, mem_insert, mem_image] at hp
                  rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
                  · exact hπ.1
                  · exact hπ.2
                  · have hq' := hall q hq
                    have h1 := congrArg (fun x ↦ (eCod x).1) hq'
                    simpa [restrictPerm] using h1
                · intro hall q hq
                  have h1 : π (eDom q.1).1 = (eCod q.2).1 :=
                    hall ((eDom q.1).1, (eCod q.2).1)
                      (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hq)))
                  simp only [restrictPerm, Equiv.trans_apply, Equiv.coe_fn_mk]
                  exact eCod.symm_apply_eq.mpr (Subtype.ext h1)
              · simp only [hπ, ↓reduceDIte, permMonomial_apply]
                have hnot : ¬∀ p ∈ S₁, π p.1 = p.2 := fun hall ↦
                  hπ ⟨hall (a, u) (mem_insert_self _ _),
                    hall (b, v) (mem_insert_of_mem (mem_insert_self _ _))⟩
                simp only [eq_false hnot, ↓reduceIte]
            rw [heq_mon]
            refine permMonomial_mem_permLowDegree ?_
            have hcard_le : S₁.card ≤ S₀.card + 2 :=
              (Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right Finset.card_image_le 1)) 1)
            have hS₀_le : S₀.card ≤ k - 1 := hS₀
            omega
          | zero =>
            have : (fun π : Equiv.Perm (Fin n) ↦
                if hπ : π a = u ∧ π b = v then
                  (0 : Equiv.Perm (Fin (n - 2)) → ℝ) (restrictPerm π hπ) else 0) = 0 := by
              funext π; split_ifs <;> rfl
            rw [this]; exact Submodule.zero_mem _
          | add g₁ g₂ _ _ ih₁ ih₂ =>
            have heq : (fun π : Equiv.Perm (Fin n) ↦
                if hπ : π a = u ∧ π b = v then (g₁ + g₂) (restrictPerm π hπ) else 0) =
                (fun π ↦ if hπ : π a = u ∧ π b = v then g₁ (restrictPerm π hπ) else 0) +
                (fun π ↦ if hπ : π a = u ∧ π b = v then g₂ (restrictPerm π hπ) else 0) := by
              funext π
              by_cases hπ : π a = u ∧ π b = v <;> simp [hπ]
            rw [heq]; exact Submodule.add_mem _ ih₁ ih₂
          | smul c g₁ _ ih₁ =>
            have heq : (fun π : Equiv.Perm (Fin n) ↦
                if hπ : π a = u ∧ π b = v then (c • g₁) (restrictPerm π hπ) else 0) =
                c • (fun π ↦ if hπ : π a = u ∧ π b = v then g₁ (restrictPerm π hπ) else 0) := by
              funext π
              by_cases hπ : π a = u ∧ π b = v <;> simp [hπ]
            rw [heq]; exact Submodule.smul_mem _ c ih₁
        have hfinal_eq :
            (fun π : Equiv.Perm (Fin n) ↦
              permMatrix ℝ π (a, u) * permMatrix ℝ π (b, v) * (f π - f (π * Equiv.swap a b))) =
            (fun π : Equiv.Perm (Fin n) ↦
              if hπ : π a = u ∧ π b = v then gRes (restrictPerm π hπ) else 0) := by
          funext π
          by_cases hπ : π a = u ∧ π b = v
          · simp only [hπ, ↓reduceDIte, permMatrix_apply, and_self, ↓reduceIte, mul_one, one_mul,
              gRes]
            have hrec : liftPerm (restrictPerm π hπ) = π := by
              refine Equiv.ext fun i ↦ ?_
              by_cases hia : i = a
              · subst hia; rw [hlift_a, hπ.1]
              · by_cases hib : i = b
                · subst hib; rw [hlift_b, hπ.2]
                · have h1 := hlift_other (restrictPerm π hπ) (eDom.symm ⟨i, hia, hib⟩)
                  simpa [restrictPerm] using h1
            rw [hrec]
          · simp only [hπ, ↓reduceDIte, permMatrix_apply]
            by_cases h1 : π a = u
            · have h2 : π b ≠ v := fun h2 ↦ hπ ⟨h1, h2⟩
              simp [h1, h2]
            · simp [h1]
        rw [hfinal_eq]
        exact hlift_mem gRes hgRes_low
      have hdiff_all : ∀ σ : Equiv.Perm (Fin n),
          (fun π ↦ f π - f (π * σ)) ∈ permLowDegree ℝ n (k + 1) := by
        intro σ
        induction σ using Equiv.Perm.swap_induction_on with
        | one =>
          have : (fun π : Equiv.Perm (Fin n) ↦ f π - f (π * 1)) = 0 := by
            funext π; simp
          rw [this]; exact Submodule.zero_mem _
        | swap_mul σ a b hab ihσ =>
          have hdecomp : (fun π ↦ f π - f (π * (Equiv.swap a b * σ))) =
              (fun π ↦ f π - f (π * Equiv.swap a b)) +
              (fun π ↦ (fun ρ ↦ f ρ - f (ρ * σ)) (π * Equiv.swap a b)) := by
            funext π; simp [mul_assoc]
          rw [hdecomp]
          exact Submodule.add_mem _ (hdiff_swap a b hab)
            (comp_mul_right_mem_permLowDegree ihσ (Equiv.swap a b))
      have hf_in_kp1 : f ∈ permLowDegree ℝ n (k + 1) := by
        let N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
        have hsum_mem : (∑ σ : Equiv.Perm (Fin n), fun π ↦ f π - f (π * σ)) ∈
            permLowDegree ℝ n (k + 1) :=
          Submodule.sum_mem _ fun σ _ ↦ hdiff_all σ
        have hsum_eq : (∑ σ : Equiv.Perm (Fin n), fun π ↦ f π - f (π * σ)) =
            N • f - (fun _ ↦ ∑ τ : Equiv.Perm (Fin n), f τ) := by
          funext π
          simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
          congr 1
          exact Equiv.sum_comp (Equiv.mulLeft π) f
        rw [hsum_eq] at hsum_mem
        have hNf : N • f ∈ permLowDegree ℝ n (k + 1) := by
          have := Submodule.add_mem _ hsum_mem
            (const_mem_permLowDegree (R := ℝ) (n := n) (k + 1) (∑ τ, f τ))
          simpa using this
        have hf_eq : f = N⁻¹ • (N • f) := by
          rw [smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
        rw [hf_eq]
        exact Submodule.smul_mem _ N⁻¹ hNf
      have hdecomp := permLowDegree_le_sup_pseudoCharSpan (n := n) (m := k + 1)
        (Nat.succ_pos k) (by omega) hf_in_kp1
      obtain ⟨hlow, hhlow, hW, hhW, hsum⟩ := Submodule.mem_sup.mp hdecomp
      have hinner_f : permInner f hW = 0 := horth hW hhW
      have hinner_low : permInner hlow hW = 0 :=
        permInner_eq_zero_of_mem_permLowDegree (Nat.succ_pos k) (by simpa using hhlow) hhW
      have hinner_W : permInner hW hW = 0 := by
        have hsplit : permInner f hW = permInner hlow hW + permInner hW hW := by
          simp only [permInner_eq, ← hsum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        linarith
      have hW0 : hW = 0 := by
        funext π
        have hsq0 : hW π * hW π ≤ 0 := by
          rw [← hinner_W]
          exact Finset.single_le_sum (f := fun σ ↦ hW σ * hW σ)
            (fun σ _ ↦ mul_self_nonneg (hW σ)) (mem_univ π)
        have h0 : hW π = 0 := by nlinarith [mul_self_nonneg (hW π)]
        exact h0
      rw [← hsum, hW0, add_zero]
      exact hhlow

/-! ## Step D: Huang's sensitivity theorem on `S_n` and Theorem 1 -/

/-- **Huang's sensitivity theorem on `S_n`**: `deg(f) ≤ 2 s(f)²`. -/
theorem permDegree_le_two_mul_permSensitivity_sq {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permDegree f ≤ 2 * permSensitivity f ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos (permDegree f) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hdeg_le : permDegree f ≤ n - 1 := permDegree_le_sub_one f
  have hn2 : 2 ≤ n := by omega
  let m : ℕ := min (permDegree f) (n / 2)
  have hm1 : 1 ≤ m := by omega
  have h2m : 2 * m ≤ n := by omega
  have hdeg_le_2m : permDegree f ≤ 2 * m := by omega
  have hnot_low : (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) ∉ permLowDegree ℝ n (m - 1) := by
    intro hmem
    have hle : permDegree f ≤ m - 1 := permDegree_le_iff.mpr hmem
    omega
  have hex : ∃ g ∈ pseudoCharSpan n m,
      permInner (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) g ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot_low (mem_permLowDegree_of_permInner_pseudoChar_eq_zero m hm1 n h2m _ hall)
  have hex_gen : ∃ (π : Equiv.Perm (Fin n)) (a b : Fin m → Fin n),
      IsDisjointSwaps a b ∧
        permInner (fun σ ↦ Cslib.BitString.bitVal ℝ (f σ)) (pseudoChar π a b) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨g, hg, hne⟩ := hex
    refine hne (permInner_eq_zero_of_mem_span (fun p hp ↦ ?_) hg)
    obtain ⟨π, a, b, hdisj, rfl⟩ := hp
    exact hall π a b hdisj
  obtain ⟨π, a, b, hdisj, hinner_ne⟩ := hex_gen
  let g : Cslib.BooleanFunction m := fun y ↦ f (cubeEmbed π (swapFamily a b) y)
  have hfc_bit_ne : Cslib.BitString.fourierCoeff (fun y ↦ Cslib.BitString.bitVal ℝ (g y))
      Finset.univ ≠ 0 := by
    rw [permInner_pseudoChar_eq_fourierCoeff] at hinner_ne
    exact right_ne_zero_of_mul hinner_ne
  have hfc_sign_ne : Cslib.BitString.fourierCoeff (fun y ↦ Cslib.BitString.signVal (g y))
      Finset.univ ≠ 0 := by
    have hsign_pt : ∀ y : Cslib.BitString m,
        Cslib.BitString.signVal (g y) = 1 - 2 * Cslib.BitString.bitVal ℝ (g y) := fun y ↦ by
      cases g y <;> norm_num [Cslib.BitString.signVal, Cslib.BitString.bitVal]
    have hfc_one : Cslib.BitString.fourierCoeff (fun _ : Cslib.BitString m ↦ (1 : ℝ))
        Finset.univ = 0 := by
      have h1 : (fun _ : Cslib.BitString m ↦ (1 : ℝ)) ∈
          Cslib.BitString.lowDegree ℝ (Fin m) 0 := Cslib.BitString.one_mem_lowDegree 0
      rw [Cslib.BitString.mem_lowDegree_iff_fourierCoeff_eq_zero] at h1
      exact h1 Finset.univ (by simp; omega)
    have hfc_rel : Cslib.BitString.fourierCoeff (fun y ↦ Cslib.BitString.signVal (g y))
        Finset.univ =
        -2 * Cslib.BitString.fourierCoeff (fun y ↦ Cslib.BitString.bitVal ℝ (g y)) Finset.univ := by
      simp only [Cslib.BitString.fourierCoeff]
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
      simp_rw [hsign_pt]
      have h1 : (∑ y : Cslib.BitString m,
          (1 - 2 * Cslib.BitString.bitVal ℝ (g y)) * Cslib.BitString.chi ℝ Finset.univ y) =
          (∑ y : Cslib.BitString m, 1 * Cslib.BitString.chi ℝ Finset.univ y) -
          2 * (∑ y : Cslib.BitString m,
            Cslib.BitString.bitVal ℝ (g y) * Cslib.BitString.chi ℝ Finset.univ y) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      have hsum1 : ∑ y : Cslib.BitString m, 1 * Cslib.BitString.chi ℝ Finset.univ y = 0 := by
        rw [Cslib.BitString.fourierCoeff, Finset.expect_eq_sum_div_card] at hfc_one
        have hpos : ((Finset.univ : Finset (Cslib.BitString m)).card : ℝ) ≠ 0 := by
          simp [Cslib.BitString]
        exact (div_eq_zero_iff.mp hfc_one).resolve_right hpos
      rw [h1, hsum1, zero_sub]
      ring
    rw [hfc_rel]
    exact mul_ne_zero (by norm_num) hfc_bit_ne
  have hhuang := Cslib.BitString.sqrt_card_le_sensitivity_of_fourierCoeff_ne_zero hfc_sign_ne
  rw [Finset.card_univ, Fintype.card_fin] at hhuang
  have hsens_le : Cslib.BitString.sensitivity g ≤ permSensitivity f := by
    refine Finset.sup_le fun y _ ↦ ?_
    let σ := cubeEmbed π (swapFamily a b) y
    let S := Cslib.BitString.sensitiveCoords g y
    let F : Finset (Finset (Fin n)) := S.image fun r ↦ ({a r, b r} : Finset (Fin n))
    have hFcard : F.card = S.card := by
      refine Finset.card_image_of_injOn fun r _ s _ hrs ↦ ?_
      by_contra hne
      have hd := hdisj.2 hne
      have ha_in : a r ∈ ({a s, b s} : Finset (Fin n)) := hrs ▸ mem_insert_self (a r) _
      exact Finset.disjoint_left.mp hd (mem_insert_self (a r) _) ha_in
    have hFmem : F ∈ permSensitiveSwapFamilies f σ := by
      rw [mem_permSensitiveSwapFamilies]
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨r, hr, rfl⟩ := mem_image.mp he
        refine ⟨a r, b r, hdisj.1 r, rfl, ?_⟩
        have hsens_r : g (Function.update y r (!y r)) ≠ g y :=
          Cslib.BitString.mem_sensitiveCoords.mp hr
        have hinv : Function.Involutive (swapFamily a b r) := fun x ↦
          Equiv.swap_apply_self (a r) (b r) x
        have hupd := cubeEmbed_update_of_involutive π hdisj.pairwise_disjoint_support
          (k := r) hinv y
        simpa [g, σ, swapFamily_apply, hupd] using hsens_r
      · intro e₁ he₁ e₂ he₂ hne12
        obtain ⟨r, _, rfl⟩ := mem_image.mp he₁
        obtain ⟨s, _, rfl⟩ := mem_image.mp he₂
        exact hdisj.2 (fun h ↦ hne12 (by rw [h]))
    have h1 : F.card ≤ permSensitivityAt f σ := Finset.le_sup (f := Finset.card) hFmem
    have h2 : permSensitivityAt f σ ≤ permSensitivity f := Finset.le_sup (mem_univ σ)
    change S.card ≤ permSensitivity f
    omega
  have hm_le_sq : m ≤ permSensitivity f ^ 2 := by
    have hle : √(m : ℝ) ≤ (permSensitivity f : ℝ) :=
      hhuang.trans (by exact_mod_cast hsens_le)
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)] at hle
    exact_mod_cast hle
  omega

/-! ## Theorem 1: All nine complexity measures on `S_n` are polynomially related -/

/-- **Theorem 1 (Polynomial equivalence of all nine complexity measures on `S_n`)**:
For every `n : ℕ` and every Boolean function `f : Equiv.Perm (Fin n) → Bool`, all nine
complexity measures — `deg`, `adeg_{1/3}`, `D`, `C`, `UC`, `s`, `bs`, `fbs`, and `Q_0`/`Q_{1/3}` —
are bounded above by `D(f)` and bound `D(f)` above by explicit polynomials. -/
theorem theorem_1_complexity_measures_polynomially_related {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    -- Upper bounds by `D(f)`
    permSensitivity f ≤ permDecisionTreeComplexity f ∧
    permBlockSensitivity f ≤ permDecisionTreeComplexity f ∧
    permFractionalBlockSensitivity f ≤ (permDecisionTreeComplexity f : ℝ) ∧
    permCertificateComplexity f ≤ permDecisionTreeComplexity f ∧
    permUnambiguousCertificateComplexity f ≤ permDecisionTreeComplexity f ∧
    permDegree f ≤ permDecisionTreeComplexity f ∧
    permApproxDegree (1 / 3) f ≤ permDecisionTreeComplexity f ∧
    permQuantumQueryComplexity 0 f ≤ permDecisionTreeComplexity f ∧
    permQuantumQueryComplexity (1 / 3) f ≤ permDecisionTreeComplexity f ∧
    -- Polynomial upper bounds on `D(f)` in terms of every other measure
    permDecisionTreeComplexity f ≤ 6 * permUnambiguousCertificateComplexity f ^ 3 ∧
    permDecisionTreeComplexity f ≤ 6 * permCertificateComplexity f ^ 3 ∧
    (permDecisionTreeComplexity f : ℝ) ≤ 6 * permFractionalBlockSensitivity f ^ 3 ∧
    permDecisionTreeComplexity f ≤ 6 * permBlockSensitivity f ^ 3 ∧
    permDecisionTreeComplexity f ≤ 48 * permDegree f ^ 6 ∧
    permDecisionTreeComplexity f ≤ 1296 * permApproxDegree (1 / 3) f ^ 6 ∧
    permDecisionTreeComplexity f ≤ 3072 * permQuantumQueryComplexity 0 f ^ 6 ∧
    permDecisionTreeComplexity f ≤ 82944 * permQuantumQueryComplexity (1 / 3) f ^ 6 ∧
    permDecisionTreeComplexity f ≤ 384 * permSensitivity f ^ 9 := by
  have hs_bs := permSensitivity_le_permBlockSensitivity f
  have hbs_fbs := permBlockSensitivity_le_permFractionalBlockSensitivity f
  have hfbs_C := permFractionalBlockSensitivity_le_permCertificateComplexity f
  have hbs_C := permBlockSensitivity_le_permCertificateComplexity f
  have hC_UC := permCertificateComplexity_le_permUnambiguousCertificateComplexity f
  have hUC_D := permUnambiguousCertificateComplexity_le_permDecisionTreeComplexity f
  have hdeg_UC := permDegree_le_permUnambiguousCertificateComplexity f
  have hadeg_deg := permApproxDegree_le_permDegree (ε := 1 / 3) (by norm_num) f
  have hQ0_D := permQuantumQueryComplexity_zero_le_decisionTree f
  have hQ_D := permQuantumQueryComplexity_le_decisionTree (ε := 1 / 3) (by norm_num) f
  have hD_bs3 := permDecisionTreeComplexity_le_six_mul_bs_cube f
  have hbs_deg2 := permBlockSensitivity_le_two_mul_permDegree_sq f
  have hbs_adeg2 := permBlockSensitivity_le_six_mul_permApproxDegree_sq f
  have hdeg_Q0 := permDegree_le_two_mul_permQuantumQueryComplexity_zero f
  have hadeg_Q := permApproxDegree_le_two_mul_permQuantumQueryComplexity (ε := 1 / 3)
    (by norm_num) f
  have hdeg_s2 := permDegree_le_two_mul_permSensitivity_sq f
  have hD_C3 : permDecisionTreeComplexity f ≤ 6 * permCertificateComplexity f ^ 3 :=
    hD_bs3.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hbs_C 3))
  have hD_UC3 : permDecisionTreeComplexity f ≤ 6 * permUnambiguousCertificateComplexity f ^ 3 :=
    hD_C3.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hC_UC 3))
  have hD_fbs3 : (permDecisionTreeComplexity f : ℝ) ≤ 6 * permFractionalBlockSensitivity f ^ 3 := by
    have h1 : (permDecisionTreeComplexity f : ℝ) ≤ 6 * (permBlockSensitivity f : ℝ) ^ 3 := by
      exact_mod_cast hD_bs3
    have h2 : (permBlockSensitivity f : ℝ) ^ 3 ≤ permFractionalBlockSensitivity f ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbs_fbs 3
    linarith
  have hD_deg6 : permDecisionTreeComplexity f ≤ 48 * permDegree f ^ 6 := by
    have h1 : 6 * permBlockSensitivity f ^ 3 ≤ 6 * (2 * permDegree f ^ 2) ^ 3 :=
      Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hbs_deg2 3)
    exact hD_bs3.trans (h1.trans_eq (by ring))
  have hD_adeg6 : permDecisionTreeComplexity f ≤ 1296 * permApproxDegree (1 / 3) f ^ 6 := by
    have h1 : 6 * permBlockSensitivity f ^ 3 ≤ 6 * (6 * permApproxDegree (1 / 3) f ^ 2) ^ 3 :=
      Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hbs_adeg2 3)
    exact hD_bs3.trans (h1.trans_eq (by ring))
  have hD_Q0 : permDecisionTreeComplexity f ≤ 3072 * permQuantumQueryComplexity 0 f ^ 6 := by
    have h1 : 48 * permDegree f ^ 6 ≤ 48 * (2 * permQuantumQueryComplexity 0 f) ^ 6 :=
      Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left hdeg_Q0 6)
    exact hD_deg6.trans (h1.trans_eq (by ring))
  have hD_Q : permDecisionTreeComplexity f ≤ 82944 * permQuantumQueryComplexity (1 / 3) f ^ 6 := by
    have h1 : 1296 * permApproxDegree (1 / 3) f ^ 6 ≤
        1296 * (2 * permQuantumQueryComplexity (1 / 3) f) ^ 6 :=
      Nat.mul_le_mul_left 1296 (Nat.pow_le_pow_left hadeg_Q 6)
    exact hD_adeg6.trans (h1.trans_eq (by ring))
  have hD_s9 : permDecisionTreeComplexity f ≤ 384 * permSensitivity f ^ 9 := by
    have h1 := permDecisionTreeComplexity_le_two_mul_bs_mul_cert f
    have h2 := permCertificateComplexity_le_three_mul_sens_mul_bs f
    have h3 : 2 * permBlockSensitivity f * permCertificateComplexity f ≤
        6 * permSensitivity f * permBlockSensitivity f ^ 2 := by
      have := Nat.mul_le_mul_left (2 * permBlockSensitivity f) h2
      exact this.trans_eq (by ring)
    have h4 : 6 * permSensitivity f * permBlockSensitivity f ^ 2 ≤
        6 * permSensitivity f * (2 * permDegree f ^ 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbs_deg2 2)
    have h5 : 6 * permSensitivity f * (2 * permDegree f ^ 2) ^ 2 ≤
        6 * permSensitivity f * (2 * (2 * permSensitivity f ^ 2) ^ 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdeg_s2 2)) 2)
    exact h1.trans (h3.trans (h4.trans (h5.trans_eq (by ring))))
  refine ⟨hs_bs.trans (hbs_C.trans (hC_UC.trans hUC_D)),
    hbs_C.trans (hC_UC.trans hUC_D),
    hfbs_C.trans (by exact_mod_cast hC_UC.trans hUC_D),
    hC_UC.trans hUC_D,
    hUC_D,
    hdeg_UC.trans hUC_D,
    hadeg_deg.trans (hdeg_UC.trans hUC_D),
    hQ0_D,
    hQ_D,
    hD_UC3,
    hD_C3,
    hD_fbs3,
    hD_bs3,
    hD_deg6,
    hD_adeg6,
    hD_Q0,
    hD_Q,
    hD_s9⟩

/-! ## Non-vacuity witness: dictator function on `S_n` (`n ≥ 2`) -/

/-- Non-vacuity witness for Theorem 1: for `n ≥ 2`, the dictator `f(π) = (π 0 == 0)` on `S_n`
has `s(f) = deg(f) = D(f) = 1`. -/
theorem dictator_complexity_witness {n : ℕ} (hn : 2 ≤ n) :
    let i0 : Fin n := ⟨0, by omega⟩
    let f : Equiv.Perm (Fin n) → Bool := fun π ↦ decide (π i0 = i0)
    permSensitivity f = 1 ∧ permDegree f = 1 ∧ permDecisionTreeComplexity f = 1 := by
  classical
  intro i0 f
  have hD_le : permDecisionTreeComplexity f ≤ 1 := by
    let t : PermDecisionTree n Bool := .queryRow i0 fun v ↦ .leaf (decide (v = i0))
    refine permDecisionTreeComplexity_le t (fun π ↦ rfl) ?_
    simp [t]
  have hs_ge : 1 ≤ permSensitivity f := by
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h
      simp [i0, i1] at this
    have hswap : IsPermSensitiveSwap f 1 {i0, i1} := by
      refine ⟨i0, i1, hne, rfl, ?_⟩
      simp [f, hne.symm]
    have hmem : ({({i0, i1} : Finset (Fin n))} : Finset (Finset (Fin n))) ∈
        permSensitiveSwapFamilies f 1 := by
      rw [mem_permSensitiveSwapFamilies]
      exact ⟨fun e he ↦ by rw [mem_singleton.mp he]; exact hswap, by simp⟩
    have h1 : 1 ≤ permSensitivityAt f 1 :=
      (by simp : 1 = ({({i0, i1} : Finset (Fin n))} : Finset (Finset (Fin n))).card).trans_le
        (Finset.le_sup (f := Finset.card) hmem)
    exact h1.trans (Finset.le_sup (mem_univ (1 : Equiv.Perm (Fin n))))
  have hdeg_ge : 1 ≤ permDegree f := by
    by_contra h0
    have hd0 : permDegree f = 0 := by omega
    have hmem := bitVal_mem_permLowDegree_permDegree f
    rw [hd0] at hmem
    have hconst : ∀ g ∈ permLowDegree ℝ n 0, ∀ π σ, g π = g σ := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem h hh =>
        obtain ⟨S, hS, rfl⟩ := hh
        have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
        subst hSe; intro π σ; simp
      | zero => intro _ _; rfl
      | add g₁ g₂ _ _ ih₁ ih₂ => intro π σ; simp [ih₁ π σ, ih₂ π σ]
      | smul c g₁ _ ih => intro π σ; simp [ih π σ]
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h
      simp [i0, i1] at this
    have heq := hconst _ hmem 1 (Equiv.swap i0 i1)
    simp [f, hne.symm] at heq
  have hthm := theorem_1_complexity_measures_polynomially_related f
  exact ⟨by omega, by omega, by omega⟩

end Papers.lipics_itcs_2021_87
