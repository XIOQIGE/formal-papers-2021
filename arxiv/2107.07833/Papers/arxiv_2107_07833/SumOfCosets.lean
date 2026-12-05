module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07833.Defs
public import Papers.arxiv_2107_07833.Sporadic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Sporadic Avoidance and Sum-of-Cosets Structure on $S_n$

Formalization of Section 2.5 of Filmus (2021), proving relative
avoidance bounds on single and double point-evaluation cosets
and the direct and converse sum-of-cosets structural theorem on
`Equiv.Perm (Fin n)`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.lem_sporadic_relative_one`,
  `Papers.arxiv_2107_07833.symProb_avoid_and_apply_eq_ge`: single-coset conditional and joint
  avoidance lower bounds.
- `Papers.arxiv_2107_07833.lem_sporadic_relative_two`,
  `Papers.arxiv_2107_07833.symProb_avoid_and_apply_eq_two_ge`: double-coset conditional and
  joint avoidance lower bounds.
- `Papers.arxiv_2107_07833.lem_sum_of_cosets_direct`: direct structural approximation of sparse
  integer linear functions close to Boolean in $L_0$ by $\varepsilon$-disjoint coset sums (up to
  complement).
- `Papers.arxiv_2107_07833.lem_sum_of_cosets_converse`: converse $L_0$ and $L_2$ Boolean
  closeness of every $\varepsilon$-disjoint coset sum.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`, lines 561–645):
  - `\label{lem:sporadic-relative}` (part 1): `lem_sporadic_relative_one`,
    `symProb_avoid_and_apply_eq_ge`.
  - `\label{lem:sporadic-relative}` (part 2): `lem_sporadic_relative_two`,
    `symProb_avoid_and_apply_eq_two_ge`.
  - `\label{lem:sum-of-cosets}` (direct part): `lem_sum_of_cosets_direct`.
  - `\label{lem:sum-of-cosets}` (converse part): `lem_sum_of_cosets_converse`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Finite Probability Helpers and Coset Conditioning Bijections -/

section CosetConditioning

private lemma symExpect_eq_sum_div_factorial {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) :
    symExpect f =
      (@Finset.univ (Equiv.Perm (Fin n)) Equiv.instFintype).sum f / (n.factorial : ℝ) := by
  have hcard : @Fintype.card (Equiv.Perm (Fin n)) instFintypePerm = n.factorial := by
    convert Fintype.card_perm (α := Fin n); exact (Fintype.card_fin n).symm
  rw [symExpect_apply, hcard]; congr 1
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

private lemma sum_subtype_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) : (∑ x : {x // p x}, f x.1) = ∑ x : α, if p x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma symProb_exists_le_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Equiv.Perm (Fin n) → Prop) :
    symProb (fun π ↦ ∃ a ∈ s, P a π) ≤ ∑ a ∈ s, symProb (P a) := by
  classical
  simp_rw [symProb_def]; rw [← symExpect_sum]
  refine symExpect_mono fun π ↦ ?_; split_ifs with h
  · obtain ⟨a, ha, hPa⟩ := h
    exact (by simp [hPa] : (1 : ℝ) = if P a π then 1 else 0).trans_le <|
      Finset.single_le_sum (f := fun b ↦ if P b π then (1 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) ha
  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma symProb_exists_eq_sum_of_pairwiseDisjoint {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Equiv.Perm (Fin n) → Prop)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ π, ¬ (P a π ∧ P b π)) :
    symProb (fun π ↦ ∃ a ∈ s, P a π) = ∑ a ∈ s, symProb (P a) := by
  classical
  simp_rw [symProb_def]; rw [← symExpect_sum]; congr 1; ext π; split_ifs with h
  · obtain ⟨a, ha, hPa⟩ := h
    rw [Finset.sum_eq_single a (fun b hb hba ↦ by
      simp [show ¬ P b π from fun hPb ↦ hdisj a ha b hb hba.symm π ⟨hPa, hPb⟩])
      (fun hna ↦ absurd ha hna)]; simp [hPa]
  · push Not at h; exact (Finset.sum_eq_zero fun a ha ↦ by simp [h a ha]).symm

private def swapCosetEquiv {n : ℕ} (i j : Fin n) :
    {π : Equiv.Perm (Fin n) // π i = j} × Fin n ≃ Equiv.Perm (Fin n) where
  toFun := fun x ↦ Equiv.swap x.2 j * x.1.1
  invFun := fun π' ↦ (⟨Equiv.swap (π' i) j * π', by simp [Equiv.Perm.mul_apply]⟩, π' i)
  left_inv := fun ⟨⟨π, hπ⟩, _⟩ ↦
    Prod.ext (Subtype.ext (Equiv.ext fun _ ↦ by simp [Equiv.Perm.mul_apply, hπ]))
      (by simp [Equiv.Perm.mul_apply, hπ])
  right_inv := fun _ ↦ Equiv.ext fun _ ↦ by simp

private lemma symProb_swap_eq_div {n : ℕ} [NeZero n] (i j : Fin n)
    (P : Equiv.Perm (Fin n) → Prop) :
    symProb (fun π' : Equiv.Perm (Fin n) ↦ P (Equiv.swap (π' i) j * π')) =
      symProb (fun π : Equiv.Perm (Fin n) ↦ P π ∧ π i = j) /
        symProb (fun π : Equiv.Perm (Fin n) ↦ π i = j) := by
  classical
  have : Nonempty (Fin n) := ⟨0⟩
  rw [symProb_apply_eq, Fintype.card_fin, one_div, div_inv_eq_mul, mul_comm, symProb_def,
    symProb_def, symExpect_eq_sum_div_factorial, symExpect_eq_sum_div_factorial, ← mul_div_assoc]
  congr 1
  have hsum := Fintype.sum_equiv (swapCosetEquiv i j)
    (fun x ↦ if P x.1.1 then (1 : ℝ) else 0)
    (fun π' ↦ if P (Equiv.swap (π' i) j * π') then (1 : ℝ) else 0)
    (fun ⟨⟨π, hπ⟩, j'⟩ ↦ by
      rw [show Equiv.swap ((swapCosetEquiv i j (⟨π, hπ⟩, j')) i) j *
        swapCosetEquiv i j (⟨π, hπ⟩, j') = π from
        Equiv.ext fun _ ↦ by simp [swapCosetEquiv, Equiv.Perm.mul_apply, hπ]])
  have hstep : (∑ π' : Equiv.Perm (Fin n), if P (Equiv.swap (π' i) j * π') then (1 : ℝ) else 0) =
      (n : ℝ) * ∑ π : Equiv.Perm (Fin n), if P π ∧ π i = j then (1 : ℝ) else 0 := by
    rw [← hsum, Fintype.sum_prod_type]
    have hinner : ∀ x : {π : Equiv.Perm (Fin n) // π i = j},
        (∑ _ : Fin n, if P x.1 then (1 : ℝ) else 0) = (n : ℝ) * (if P x.1 then 1 else 0) :=
      fun _ ↦ by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x, ← Finset.mul_sum]; congr 1
    rw [sum_subtype_eq_sum_ite (p := fun π : Equiv.Perm (Fin n) ↦ π i = j)
      (f := fun π ↦ if P π then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun π _ ↦ by
      by_cases h1 : P π <;> by_cases h2 : π i = j <;> simp [h1, h2]
  convert hstep using 2
  exact Finset.sum_congr rfl fun π _ ↦ by by_cases h : P π ∧ π i = j <;> simp [h]

private def cosetPermEquiv {n m : ℕ} (i j : Fin n)
    (eI : Fin m ≃ {k : Fin n // k ≠ i}) (eJ : Fin m ≃ {k : Fin n // k ≠ j}) :
    Equiv.Perm (Fin m) ≃ {π : Equiv.Perm (Fin n) // π i = j} where
  toFun := fun σ ↦
    ⟨{ toFun := fun k ↦ if hk : k = i then j else (eJ (σ (eI.symm ⟨k, hk⟩))).1
       invFun := fun l ↦ if hl : l = j then i else (eI (σ.symm (eJ.symm ⟨l, hl⟩))).1
       left_inv := fun k ↦ by by_cases hk : k = i <;> simp [hk, (eJ _).2]
       right_inv := fun l ↦ by by_cases hl : l = j <;> simp [hl, (eI _).2] }, by simp⟩
  invFun := fun ⟨π, hπ⟩ ↦
    { toFun := fun a ↦ eJ.symm ⟨π (eI a).1, fun h ↦ (eI a).2 (π.injective (h.trans hπ.symm))⟩
      invFun := fun b ↦ eI.symm ⟨π.symm (eJ b).1, fun h ↦
        (eJ b).2 (by simpa [hπ] using congrArg π h)⟩
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }
  left_inv := fun _ ↦ Equiv.ext fun a ↦ by simp [(eI a).2]
  right_inv := fun ⟨_, hπ⟩ ↦ Subtype.ext <| Equiv.ext fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [hπ]
    · simp [hk]

private lemma cosetPermEquiv_apply_of_ne {n m : ℕ} {i j : Fin n}
    (eI : Fin m ≃ {k : Fin n // k ≠ i}) (eJ : Fin m ≃ {k : Fin n // k ≠ j})
    (σ : Equiv.Perm (Fin m)) (a : Fin m) :
    (cosetPermEquiv i j eI eJ σ).1 (eI a).1 = (eJ (σ a)).1 := by simp [cosetPermEquiv, (eI a).2]

private lemma avoid_cosetPermEquiv_iff {n m : ℕ} {i j : Fin n}
    (eI : Fin m ≃ {k : Fin n // k ≠ i}) (eJ : Fin m ≃ {k : Fin n // k ≠ j})
    (T : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin m)) :
    (∀ a : Fin m, (a, σ a) ∉ Finset.univ.filter fun p ↦ ((eI p.1).1, (eJ p.2).1) ∈ T) ↔
      ∀ k : Fin n, (k, (cosetPermEquiv i j eI eJ σ).1 k) ∉ T.erase (i, j) := by
  refine ⟨fun h k hk ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨hk_ne, hk_T⟩ := Finset.mem_erase.mp hk
    have hki : k ≠ i := fun heq ↦ hk_ne (Prod.ext heq (heq ▸ (cosetPermEquiv i j eI eJ σ).2))
    let a : Fin m := eI.symm ⟨k, hki⟩
    have ha1 : (eI a).1 = k := by simp [a]
    have ha2 : (cosetPermEquiv i j eI eJ σ).1 k = (eJ (σ a)).1 := by
      simpa [ha1] using cosetPermEquiv_apply_of_ne eI eJ σ a
    exact h a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ha1, ha2] using hk_T⟩)
  · have h1 := h (eI a).1; rw [cosetPermEquiv_apply_of_ne] at h1
    exact h1 (Finset.mem_erase.mpr
      ⟨fun e ↦ (eI a).2 (congrArg Prod.fst e), (Finset.mem_filter.mp ha).2⟩)

private lemma symProb_cosetPermEquiv {n m : ℕ} [NeZero n] (hm : n = m + 1)
    (i j : Fin n) (eI : Fin m ≃ {k : Fin n // k ≠ i}) (eJ : Fin m ≃ {k : Fin n // k ≠ j})
    (Q : Equiv.Perm (Fin n) → Prop) :
    symProb (fun σ : Equiv.Perm (Fin m) ↦ Q (cosetPermEquiv i j eI eJ σ).1) =
      symProb (fun π : Equiv.Perm (Fin n) ↦ Q π ∧ π i = j) /
        symProb (fun π : Equiv.Perm (Fin n) ↦ π i = j) := by
  classical
  have : Nonempty (Fin n) := ⟨0⟩
  rw [symProb_apply_eq, Fintype.card_fin, one_div, div_inv_eq_mul, symProb_def, symProb_def,
    symExpect_eq_sum_div_factorial, symExpect_eq_sum_div_factorial]
  have hsum : (@Finset.univ (Equiv.Perm (Fin m)) Equiv.instFintype).sum
        (fun σ ↦ if Q (cosetPermEquiv i j eI eJ σ).1 then (1 : ℝ) else 0) =
      (@Finset.univ (Equiv.Perm (Fin n)) Equiv.instFintype).sum
        (fun π ↦ @ite ℝ (Q π ∧ π i = j) (Classical.propDecidable _) 1 0) := by
    rw [Fintype.sum_equiv (cosetPermEquiv i j eI eJ) _ (fun x ↦ if Q x.1 then (1 : ℝ) else 0)
      (fun _ ↦ rfl), sum_subtype_eq_sum_ite (p := fun π : Equiv.Perm (Fin n) ↦ π i = j)
      (f := fun π ↦ if Q π then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun π _ ↦ by
      by_cases h1 : Q π <;> by_cases h2 : π i = j <;> simp [h1, h2]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast (by rw [hm, Nat.factorial_succ] : n.factorial = n * m.factorial)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hsum, hfac]; field_simp [hn_ne, hm_ne]

end CosetConditioning

/-! ### Relative Avoidance Bounds on Single and Double Cosets -/

section RelativeAvoidance

/-- Relative avoidance bound on a single point-evaluation coset: if $|R| \le C n$,
$\Pr[\pi \text{ avoids } R] \ge \gamma > 0$, and $n \ge 8 C / \gamma + 2$, then conditioned on
$\pi(i) = j$, a uniformly random permutation avoids $R \setminus \{(i, j)\}$ with probability at
least $\gamma / 2$. -/
theorem lem_sporadic_relative_one {n : ℕ} [NeZero n] {R : Finset (Fin n × Fin n)}
    {C γ : ℝ} (hγ : 0 < γ) (hR : (R.card : ℝ) ≤ C * (n : ℝ))
    (havoid : γ ≤ symProb (fun π : Equiv.Perm (Fin n) ↦ ∀ k : Fin n, (k, π k) ∉ R))
    (hn : 8 * C / γ + 2 ≤ (n : ℝ)) (i j : Fin n) :
    γ / 2 ≤
      symProb (fun π : Equiv.Perm (Fin n) ↦
          (∀ k : Fin n, (k, π k) ∉ R.erase (i, j)) ∧ π i = j) /
        symProb (fun π : Equiv.Perm (Fin n) ↦ π i = j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hC_nonneg : 0 ≤ C := by nlinarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (0 : ℝ) ≤ 8 * C / γ by positivity]
  rw [← symProb_swap_eq_div i j (fun π ↦ ∀ k : Fin n, (k, π k) ∉ R.erase (i, j))]
  have hnot_le : symProb (fun π' : Equiv.Perm (Fin n) ↦
      ¬ ∀ k : Fin n, (k, (Equiv.swap (π' i) j * π') k) ∉ R.erase (i, j)) ≤ 1 - γ / 2 := by
    let R' := R.filter fun p ↦ p.1 ≠ i ∧ p.2 ≠ j
    have himp : ∀ π' : Equiv.Perm (Fin n),
        (¬ ∀ k : Fin n, (k, (Equiv.swap (π' i) j * π') k) ∉ R.erase (i, j)) →
          (¬ ∀ k : Fin n, (k, π' k) ∉ R) ∨ (∃ p ∈ R', π' p.1 = j ∧ π' i = p.2) := by
      intro π' hhit; push Not at hhit
      obtain ⟨k, hk_mem⟩ := hhit; obtain ⟨hk_ne, hk_R⟩ := Finset.mem_erase.mp hk_mem
      have hki : k ≠ i := fun h ↦ hk_ne (Prod.ext h (by subst h; simp [Equiv.Perm.mul_apply]))
      by_cases hkj : π' k = j
      · refine Or.inr ⟨(k, π' i), Finset.mem_filter.mpr ⟨?_, hki,
          fun heq ↦ hki (π'.injective (hkj.trans heq.symm))⟩, hkj, rfl⟩
        rwa [show (Equiv.swap (π' i) j * π') k = π' i by simp [Equiv.Perm.mul_apply, hkj]] at hk_R
      · refine Or.inl ?_; push Not
        have hval : (Equiv.swap (π' i) j * π') k = π' k := by
          simp [Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hki (π'.injective h)) hkj]
        exact ⟨k, hval ▸ hk_R⟩
    have h1 := (symProb_mono himp).trans (symProb_or_le _ _)
    have h2 : symProb (fun π' : Equiv.Perm (Fin n) ↦ ¬ ∀ k : Fin n, (k, π' k) ∉ R) ≤ 1 - γ := by
      rw [symProb_not]; linarith
    have h3 : symProb (fun π' : Equiv.Perm (Fin n) ↦ ∃ p ∈ R', π' p.1 = j ∧ π' i = p.2) ≤
        γ / 2 := by
      refine (symProb_exists_le_sum R' (fun p π' ↦ π' p.1 = j ∧ π' i = p.2)).trans ?_
      rw [Finset.sum_congr rfl (fun p hp ↦ by
        obtain ⟨_, h1ne, h2ne⟩ := Finset.mem_filter.mp hp
        have h := symProb_apply_eq_and_apply_eq h1ne h2ne.symm
        simp only [Fintype.card_fin] at h; exact h), Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hR'_le : (R'.card : ℝ) ≤ C * (n : ℝ) :=
        (by exact_mod_cast Finset.card_filter_le R _ : (R'.card : ℝ) ≤ (R.card : ℝ)).trans hR
      have hdiv_le : (R'.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ C / ((n : ℝ) - 1) :=
        (div_le_div_of_nonneg_right hR'_le (mul_pos hn_pos hnm1_pos).le).trans_eq
          (by field_simp [hn_pos.ne', hnm1_pos.ne'])
      refine hdiv_le.trans ((div_le_div_iff₀ hnm1_pos (by norm_num : (0 : ℝ) < 2)).mpr ?_)
      have hγn := (div_le_iff₀ hγ).mp (by linarith : 8 * C / γ ≤ (n : ℝ) - 2)
      nlinarith
    linarith
  have hcompl := symProb_not fun π' : Equiv.Perm (Fin n) ↦
    ∀ k : Fin n, (k, (Equiv.swap (π' i) j * π') k) ∉ R.erase (i, j)
  linarith

/-- Joint-probability form of the single-coset relative avoidance bound. -/
theorem symProb_avoid_and_apply_eq_ge {n : ℕ} [NeZero n] {R : Finset (Fin n × Fin n)}
    {C γ : ℝ} (hγ : 0 < γ) (hR : (R.card : ℝ) ≤ C * (n : ℝ))
    (havoid : γ ≤ symProb (fun π : Equiv.Perm (Fin n) ↦ ∀ k : Fin n, (k, π k) ∉ R))
    (hn : 8 * C / γ + 2 ≤ (n : ℝ)) (i j : Fin n) :
    (γ / 2) / (n : ℝ) ≤
      symProb (fun π : Equiv.Perm (Fin n) ↦
        (∀ k : Fin n, (k, π k) ∉ R.erase (i, j)) ∧ π i = j) := by
  have : Nonempty (Fin n) := ⟨0⟩
  have hrel := lem_sporadic_relative_one hγ hR havoid hn i j
  rw [symProb_apply_eq, Fintype.card_fin, one_div, div_inv_eq_mul] at hrel
  exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mpr hrel

/-- Relative avoidance bound on an intersection of two non-disjoint point-evaluation cosets: if
$|R| \le C n$, $\Pr[\pi \text{ avoids } R] \ge \gamma > 0$, $n \ge 32 C / \gamma + 3$, and
$i_1 \neq i_2$, $j_1 \neq j_2$, then conditioned on $\pi(i_1) = j_1$ and $\pi(i_2) = j_2$, a
uniformly random permutation avoids $R \setminus \{(i_1, j_1), (i_2, j_2)\}$ with probability at
least $\gamma / 4$. -/
theorem lem_sporadic_relative_two {n : ℕ} [NeZero n] {R : Finset (Fin n × Fin n)}
    {C γ : ℝ} (hγ : 0 < γ) (hR : (R.card : ℝ) ≤ C * (n : ℝ))
    (havoid : γ ≤ symProb (fun π : Equiv.Perm (Fin n) ↦ ∀ k : Fin n, (k, π k) ∉ R))
    (hn : 32 * C / γ + 3 ≤ (n : ℝ)) {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    γ / 4 ≤
      symProb (fun π : Equiv.Perm (Fin n) ↦
          (∀ k : Fin n, (k, π k) ∉ (R.erase (i₁, j₁)).erase (i₂, j₂)) ∧
            π i₁ = j₁ ∧ π i₂ = j₂) /
        symProb (fun π : Equiv.Perm (Fin n) ↦ π i₁ = j₁ ∧ π i₂ = j₂) := by
  have : Nonempty (Fin n) := ⟨0⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hC_nonneg : 0 ≤ C := by nlinarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hn1_cond : 8 * C / γ + 2 ≤ (n : ℝ) := by
    linarith [div_le_div_of_nonneg_right (by linarith : 8 * C ≤ 32 * C) hγ.le]
  have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by linarith [show (0 : ℝ) ≤ 32 * C / γ by positivity]
  have hn3 : 3 ≤ n := by exact_mod_cast hn3_r
  let m : ℕ := n - 1
  have hm_eq : n = m + 1 := by omega
  have hm_ne : NeZero m := ⟨by omega⟩
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
    linarith [show (n : ℝ) = (m : ℝ) + 1 by exact_mod_cast hm_eq]
  have hcardI : Fintype.card {k : Fin n // k ≠ i₁} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcardJ : Fintype.card {k : Fin n // k ≠ j₁} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eI : Fin m ≃ {k : Fin n // k ≠ i₁} := (Fintype.equivFinOfCardEq hcardI).symm
  let eJ : Fin m ≃ {k : Fin n // k ≠ j₁} := (Fintype.equivFinOfCardEq hcardJ).symm
  let R' : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ ((eI p.1).1, (eJ p.2).1) ∈ R
  have hR'_card : (R'.card : ℝ) ≤ (2 * C) * (m : ℝ) := by
    have hle : R'.card ≤ R.card := Finset.card_le_card_of_injOn (fun p ↦ ((eI p.1).1, (eJ p.2).1))
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) fun p _ q _ heq ↦
        Prod.ext (eI.injective (Subtype.ext (congrArg Prod.fst heq)))
          (eJ.injective (Subtype.ext (congrArg Prod.snd heq)))
    nlinarith [(by exact_mod_cast hle : (R'.card : ℝ) ≤ (R.card : ℝ))]
  have havoid' : γ / 2 ≤ symProb (fun σ : Equiv.Perm (Fin m) ↦ ∀ a : Fin m, (a, σ a) ∉ R') := by
    simp_rw [R', avoid_cosetPermEquiv_iff eI eJ R]
    rw [symProb_cosetPermEquiv hm_eq i₁ j₁ eI eJ
      (Q := fun π ↦ ∀ k : Fin n, (k, π k) ∉ R.erase (i₁, j₁))]
    exact lem_sporadic_relative_one hγ hR havoid hn1_cond i₁ j₁
  have hm_cond : 8 * (2 * C) / (γ / 2) + 2 ≤ (m : ℝ) := by
    have : 8 * (2 * C) / (γ / 2) = 32 * C / γ := by ring
    linarith
  let i₂' : Fin m := eI.symm ⟨i₂, hi.symm⟩
  let j₂' : Fin m := eJ.symm ⟨j₂, hj.symm⟩
  have hrel2 := lem_sporadic_relative_one (half_pos hγ) hR'_card havoid' hm_cond i₂' j₂'
  have hR'_er : R'.erase (i₂', j₂') =
      Finset.univ.filter fun p ↦ ((eI p.1).1, (eJ p.2).1) ∈ R.erase (i₂, j₂) := by
    ext ⟨a, b⟩
    simp only [R', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Prod.mk.injEq]
    have ha : a = i₂' ↔ (eI a).1 = i₂ := ⟨fun h ↦ by simp [h, i₂'], fun h ↦
      eI.injective (Subtype.ext (h.trans (by simp [i₂'] : i₂ = (eI i₂').1)))⟩
    have hb : b = j₂' ↔ (eJ b).1 = j₂ := ⟨fun h ↦ by simp [h, j₂'], fun h ↦
      eJ.injective (Subtype.ext (h.trans (by simp [j₂'] : j₂ = (eJ j₂').1)))⟩
    rw [ha, hb]
  have hprob_num : symProb (fun σ : Equiv.Perm (Fin m) ↦
        (∀ a : Fin m, (a, σ a) ∉ R'.erase (i₂', j₂')) ∧ σ i₂' = j₂') =
      symProb (fun π : Equiv.Perm (Fin n) ↦
          (∀ k : Fin n, (k, π k) ∉ (R.erase (i₁, j₁)).erase (i₂, j₂)) ∧
            π i₁ = j₁ ∧ π i₂ = j₂) /
        symProb (fun π : Equiv.Perm (Fin n) ↦ π i₁ = j₁) := by
    have h2_iff : ∀ σ : Equiv.Perm (Fin m),
        σ i₂' = j₂' ↔ (cosetPermEquiv i₁ j₁ eI eJ σ).1 i₂ = j₂ := fun σ ↦ by
      rw [show (cosetPermEquiv i₁ j₁ eI eJ σ).1 i₂ = (eJ (σ i₂')).1 by
        simpa [i₂'] using cosetPermEquiv_apply_of_ne eI eJ σ i₂']
      exact ⟨fun h ↦ by simp [h, j₂'], fun h ↦
        eJ.injective (Subtype.ext (h.trans (by simp [j₂'] : j₂ = (eJ j₂').1)))⟩
    simp_rw [hR'_er, avoid_cosetPermEquiv_iff eI eJ (R.erase (i₂, j₂)), Finset.erase_right_comm,
      h2_iff]
    rw [symProb_cosetPermEquiv hm_eq i₁ j₁ eI eJ
      (Q := fun π ↦
        (∀ k : Fin n, (k, π k) ∉ (R.erase (i₁, j₁)).erase (i₂, j₂)) ∧ π i₂ = j₂)]
    congr 2; ext π; tauto
  have hprob_den : symProb (fun σ : Equiv.Perm (Fin m) ↦ σ i₂' = j₂') =
      symProb (fun π : Equiv.Perm (Fin n) ↦ π i₁ = j₁ ∧ π i₂ = j₂) /
        symProb (fun π : Equiv.Perm (Fin n) ↦ π i₁ = j₁) := by
    have : Nonempty (Fin m) := ⟨0⟩
    rw [symProb_apply_eq, symProb_apply_eq, symProb_apply_eq_and_apply_eq hi hj,
      Fintype.card_fin, Fintype.card_fin, hm_cast]
    have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    field_simp [hn_pos.ne', hnm1_ne]
  rw [hprob_num, hprob_den] at hrel2
  rw [div_div_div_cancel_right₀ (by rw [symProb_apply_eq, Fintype.card_fin]; positivity)] at hrel2
  linarith

/-- Joint-probability form of the double-coset relative avoidance bound. -/
theorem symProb_avoid_and_apply_eq_two_ge {n : ℕ} [NeZero n] {R : Finset (Fin n × Fin n)}
    {C γ : ℝ} (hγ : 0 < γ) (hR : (R.card : ℝ) ≤ C * (n : ℝ))
    (havoid : γ ≤ symProb (fun π : Equiv.Perm (Fin n) ↦ ∀ k : Fin n, (k, π k) ∉ R))
    (hn : 32 * C / γ + 3 ≤ (n : ℝ)) {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    (γ / 4) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      symProb (fun π : Equiv.Perm (Fin n) ↦
        (∀ k : Fin n, (k, π k) ∉ (R.erase (i₁, j₁)).erase (i₂, j₂)) ∧
          π i₁ = j₁ ∧ π i₂ = j₂) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hC_nonneg : 0 ≤ C := by nlinarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : 0 ≤ 32 * C / γ := by positivity
    linarith
  have hrel := lem_sporadic_relative_two hγ hR havoid hn hi hj
  rw [symProb_apply_eq_and_apply_eq hi hj, Fintype.card_fin, one_div, div_inv_eq_mul] at hrel
  exact (div_le_iff₀ (mul_pos hn_pos hnm1_pos)).mpr hrel

end RelativeAvoidance

/-! ### Direct and Converse Sum-of-Cosets Characterization -/

section SumOfCosets

private lemma linear_sum_eq_sum_filter {n : ℕ} (rMat : Fin n → Fin n → ℤ)
    (R : Finset (Fin n × Fin n)) (hR_def : R = Finset.univ.filter fun p ↦ rMat p.1 p.2 ≠ 0)
    (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, (rMat i j : ℝ) * permCoord i j π) =
      ∑ p ∈ R.filter (fun p ↦ π p.1 = p.2), (rMat p.1 p.2 : ℝ) := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_]
  · exact Finset.sum_congr rfl fun p hp ↦ by
      rw [permCoord_of_eq (Finset.mem_filter.mp hp).2, mul_one]
  · rw [hR_def, Finset.mem_filter, Finset.mem_filter] at hp
    by_cases hπ : π p.1 = p.2
    · have h0 : rMat p.1 p.2 = 0 := by_contra fun hne ↦ hp ⟨⟨Finset.mem_univ _, hne⟩, hπ⟩
      simp [h0]
    · rw [permCoord_of_ne hπ, mul_zero]

private lemma sum_of_cosets_zero_const {n : ℕ} [NeZero n] {b : ℤ} {γ C' ε : ℝ}
    (hγ : 0 < γ) (hC' : 0 < C') (hε_le : ε ≤ γ / 2)
    (hn : 32 * C' / γ + 3 ≤ (n : ℝ)) (rMat : Fin n → Fin n → ℤ)
    (hbound : ∀ i j : Fin n, -b ≤ rMat i j ∧ rMat i j ≤ b)
    (hR_card : ((Finset.univ.filter fun p : Fin n × Fin n ↦ rMat p.1 p.2 ≠ 0).card : ℝ) ≤
      C' * (n : ℝ))
    (havoid : γ ≤ symProb (fun π : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, rMat i (π i) = 0))
    (hL0 : IsCloseToBooleanL0 ε
      (fun π : Equiv.Perm (Fin n) ↦
        ∑ i : Fin n, ∑ j : Fin n, (rMat i j : ℝ) * permCoord i j π)) :
    let G : Equiv.Perm (Fin n) → ℝ := fun π ↦
      ∑ i : Fin n, ∑ j : Fin n, (rMat i j : ℝ) * permCoord i j π
    ∃ 𝒞 : Finset (Fin n × Fin n),
      IsEpsDisjointCosetFamily (max C' (4 / γ)) ε 𝒞 ∧
      symProb (fun π ↦ G π ≠ cosetSum 𝒞 π) ≤ max (2 / γ) (6 * (b : ℝ) ^ 2 / γ) * ε ∧
      symExpect (fun π ↦ (G π - cosetSum 𝒞 π) ^ 2) ≤ max (2 / γ) (6 * (b : ℝ) ^ 2 / γ) * ε := by
  have : Nonempty (Fin n) := ⟨0⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_nonneg : 0 ≤ ε := hL0.nonneg
  have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by linarith [show (0 : ℝ) ≤ 32 * C' / γ by positivity]
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (n : ℝ))
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn1_cond : 8 * C' / γ + 2 ≤ (n : ℝ) := by
    linarith [div_le_div_of_nonneg_right (by linarith : 8 * C' ≤ 32 * C') hγ.le]
  let G : Equiv.Perm (Fin n) → ℝ := fun π ↦
    ∑ i : Fin n, ∑ j : Fin n, (rMat i j : ℝ) * permCoord i j π
  let R : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ rMat p.1 p.2 ≠ 0
  let B : Finset (Fin n × Fin n) := R.filter fun p ↦ rMat p.1 p.2 ≠ 1
  let 𝒞 : Finset (Fin n × Fin n) := R.filter fun p ↦ rMat p.1 p.2 = 1
  have havoid_R : γ ≤ symProb (fun π : Equiv.Perm (Fin n) ↦ ∀ k : Fin n, (k, π k) ∉ R) := by
    convert havoid using 2; ext π; simp [R]
  have hB_card : (B.card : ℝ) ≤ (2 / γ) * ε * (n : ℝ) := by
    let E₁ : Fin n × Fin n → Equiv.Perm (Fin n) → Prop :=
      fun p π ↦ (R.filter fun r ↦ π r.1 = r.2) = {p}
    have hE₁_ge : ∀ p ∈ B, (γ / 2) / (n : ℝ) ≤ symProb (E₁ p) := fun p hp ↦
      (symProb_avoid_and_apply_eq_ge hγ hR_card havoid_R hn1_cond p.1 p.2).trans <|
        symProb_mono fun π ⟨hav, hπ⟩ ↦ by
          ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hrR, hrπ⟩ ↦ by_contra fun hrne ↦
            hav r.1 (by rw [hrπ]; exact Finset.mem_erase.mpr ⟨hrne, hrR⟩),
            fun h ↦ h ▸ ⟨(Finset.mem_filter.mp hp).1, hπ⟩⟩
    have hlow : (B.card : ℝ) * ((γ / 2) / (n : ℝ)) ≤ ε := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum hE₁_ge).trans ?_
      rw [← symProb_exists_eq_sum_of_pairwiseDisjoint B E₁ fun _ _ _ _ hpq _ ⟨hp, hq⟩ ↦
        hpq (Finset.singleton_injective (hp.symm.trans hq))]
      refine (symProb_mono fun π ⟨p, hp, hEp⟩ ↦ ?_).trans (isCloseToBooleanL0_iff.mp hL0)
      have hGval : G π = (rMat p.1 p.2 : ℝ) := by
        dsimp [G]; rw [linear_sum_eq_sum_filter rMat R rfl π, hEp, Finset.sum_singleton]
      obtain ⟨hpR, hne1⟩ := Finset.mem_filter.mp hp
      change G π ≠ 0 ∧ G π ≠ 1; rw [hGval]
      exact ⟨by exact_mod_cast (Finset.mem_filter.mp hpR).2, by exact_mod_cast hne1⟩
    exact ((le_div_iff₀ (by positivity : (0 : ℝ) < (γ / 2) / (n : ℝ))).mpr hlow).trans_eq
      (by field_simp [hγ.ne', hn_pos.ne'])
  have hdiff_eq : ∀ π : Equiv.Perm (Fin n),
      G π - cosetSum 𝒞 π = ∑ p ∈ B, (rMat p.1 p.2 : ℝ) * permCoord p.1 p.2 π := fun π ↦ by
    have hG_R : G π = ∑ p ∈ R, (rMat p.1 p.2 : ℝ) * permCoord p.1 p.2 π := by
      dsimp [G]; rw [← Fintype.sum_prod_type']; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
      have h0 : rMat p.1 p.2 = 0 :=
        by_contra fun hne ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    have hsplit : ∑ p ∈ R, (rMat p.1 p.2 : ℝ) * permCoord p.1 p.2 π =
        (∑ p ∈ 𝒞, (rMat p.1 p.2 : ℝ) * permCoord p.1 p.2 π) +
          ∑ p ∈ B, (rMat p.1 p.2 : ℝ) * permCoord p.1 p.2 π := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
        Finset.filter_union_filter_not_eq]
    have h𝒞_sum : ∑ p ∈ 𝒞, (rMat p.1 p.2 : ℝ) * permCoord p.1 p.2 π = cosetSum 𝒞 π := by
      rw [cosetSum_apply]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]; simp
    linarith
  have hprob_ne : symProb (fun π ↦ G π ≠ cosetSum 𝒞 π) ≤ (2 / γ) * ε := by
    refine (symProb_mono fun π hne ↦ by_contra fun hnot ↦ hne <| by
      push Not at hnot
      have h0 : G π - cosetSum 𝒞 π = 0 := by
        rw [hdiff_eq]
        exact Finset.sum_eq_zero fun p hp ↦ by rw [permCoord_of_ne (hnot p hp), mul_zero]
      linarith).trans <| (symProb_exists_le_sum B (fun p π ↦ π p.1 = p.2)).trans ?_
    rw [Finset.sum_congr rfl (fun p _ ↦ by
        simpa [Fintype.card_fin] using symProb_apply_eq p.1 p.2),
      Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hn_pos]
    exact hB_card
  have hexp_sq : symExpect (fun π ↦ (G π - cosetSum 𝒞 π) ^ 2) ≤ (6 * (b : ℝ) ^ 2 / γ) * ε := by
    have hpt : ∀ π : Equiv.Perm (Fin n),
        (G π - cosetSum 𝒞 π) ^ 2 ≤ (b : ℝ) ^ 2 * cosetSum B π ^ 2 := fun π ↦ by
      have habs : |G π - cosetSum 𝒞 π| ≤ (b : ℝ) * cosetSum B π := by
        rw [hdiff_eq, cosetSum_apply, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        have hpc0 : 0 ≤ permCoord p.1 p.2 π := by
          rcases isBooleanValued_iff.mp (isBooleanValued_permCoord p.1 p.2) π with h | h <;>
            linarith
        have hrm : |(rMat p.1 p.2 : ℝ)| ≤ (b : ℝ) :=
          abs_le.mpr ⟨by exact_mod_cast (hbound p.1 p.2).1, by exact_mod_cast (hbound p.1 p.2).2⟩
        rw [abs_mul, abs_of_nonneg hpc0]; exact mul_le_mul_of_nonneg_right hrm hpc0
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine (symExpect_mono hpt).trans ?_
    rw [symExpect_smul, symExpect_cosetSum_sq hn2 B]
    have h2P_le : (2 * (nonDisjointCosetPairs B).card : ℝ) ≤ (B.card : ℝ) ^ 2 := by
      have hnat : 2 * (nonDisjointCosetPairs B).card ≤ B.card * B.card := by
        rw [two_mul_card_nonDisjointCosetPairs]
        exact (Finset.card_filter_le (B ×ˢ B) _).trans_eq (Finset.card_product B B)
      simpa [sq] using (by exact_mod_cast hnat : (2 * (nonDisjointCosetPairs B).card : ℝ) ≤
        (B.card : ℝ) * (B.card : ℝ))
    have hterm1 : (B.card : ℝ) / (n : ℝ) ≤ (2 / γ) * ε := (div_le_iff₀ hn_pos).mpr hB_card
    have hterm2 : (2 * (nonDisjointCosetPairs B).card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
        (4 / γ) * ε := by
      refine (div_le_div_of_nonneg_right
        (h2P_le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_card 2))
        (mul_pos hn_pos hnm1_pos).le).trans ((div_le_iff₀ (mul_pos hn_pos hnm1_pos)).mpr ?_)
      have h2ε_le : (2 / γ) * ε ≤ 1 :=
        (div_mul_eq_mul_div 2 γ ε).symm ▸ (div_le_one hγ).mpr (by linarith)
      have hstep : ((2 / γ) * ε) ^ 2 ≤ (2 / γ) * ε := by
        rw [sq]; exact mul_le_of_le_one_left (by positivity) h2ε_le
      calc ((2 / γ) * ε * (n : ℝ)) ^ 2 = ((2 / γ) * ε) ^ 2 * (n : ℝ) ^ 2 := by ring
        _ ≤ ((2 / γ) * ε) * (2 * ((n : ℝ) * ((n : ℝ) - 1))) :=
            mul_le_mul hstep (by nlinarith) (sq_nonneg _) (by positivity)
        _ = (4 / γ) * ε * ((n : ℝ) * ((n : ℝ) - 1)) := by ring
    have hsum_terms : (B.card : ℝ) / (n : ℝ) +
        (2 * (nonDisjointCosetPairs B).card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ (6 / γ) * ε := by
      linarith [show (2 / γ) * ε + (4 / γ) * ε = (6 / γ) * ε by ring]
    exact (mul_le_mul_of_nonneg_left hsum_terms (sq_nonneg _)).trans_eq (by ring)
  have h𝒞_card : (𝒞.card : ℝ) ≤ max C' (4 / γ) * (n : ℝ) :=
    ((by exact_mod_cast Finset.card_filter_le R _ : (𝒞.card : ℝ) ≤ (R.card : ℝ)).trans
      hR_card).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos.le)
  have h𝒞_pairs : ((nonDisjointCosetPairs 𝒞).card : ℝ) ≤ max C' (4 / γ) * ε * (n : ℝ) ^ 2 := by
    let E₂ : Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → Prop :=
      fun s π ↦ (R.filter fun r ↦ π r.1 = r.2) = s
    have hE₂_ge : ∀ s ∈ nonDisjointCosetPairs 𝒞,
        (γ / 4) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ symProb (E₂ s) := fun s hs ↦ by
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp (mem_nonDisjointCosetPairs_iff.mp hs).1
      obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨hp𝒞, hq𝒞, h1ne, h2ne⟩ := pair_mem_nonDisjointCosetPairs_iff.mp hs
      refine (symProb_avoid_and_apply_eq_two_ge hγ hR_card havoid_R hn h1ne h2ne).trans
        (symProb_mono fun π ⟨hav, hπp, hπq⟩ ↦ ?_)
      ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hrR, hrπ⟩ ↦ by_contra fun hnot ↦ by
        push Not at hnot
        exact hav r.1 (by
          rw [hrπ]; exact Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hrR⟩⟩),
        fun h ↦ h.elim (fun e ↦ e ▸ ⟨(Finset.mem_filter.mp hp𝒞).1, hπp⟩)
          (fun e ↦ e ▸ ⟨(Finset.mem_filter.mp hq𝒞).1, hπq⟩)⟩
    have hlow : ((nonDisjointCosetPairs 𝒞).card : ℝ) *
        ((γ / 4) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ ε := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum hE₂_ge).trans ?_
      rw [← symProb_exists_eq_sum_of_pairwiseDisjoint (nonDisjointCosetPairs 𝒞) E₂
        fun _ _ _ _ hne _ ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)]
      refine (symProb_mono fun π ⟨s, hs, hEs⟩ ↦ ?_).trans (isCloseToBooleanL0_iff.mp hL0)
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (mem_nonDisjointCosetPairs_iff.mp hs).1
      have hG2 : G π = 2 := by
        dsimp [G]; rw [linear_sum_eq_sum_filter rMat R rfl π, hEs]
        rw [Finset.sum_congr rfl (fun r hr ↦ by
            rw [(Finset.mem_filter.mp (hsub hr)).2, Int.cast_one]),
          Finset.sum_const, hcard]; norm_num
      change G π ≠ 0 ∧ G π ≠ 1; rw [hG2]; norm_num
    have hP_le : ((nonDisjointCosetPairs 𝒞).card : ℝ) ≤
        (4 / γ) * ε * ((n : ℝ) * ((n : ℝ) - 1)) :=
      ((le_div_iff₀ (by positivity : (0 : ℝ) < (γ / 4) / ((n : ℝ) * ((n : ℝ) - 1)))).mpr
        hlow).trans_eq (by field_simp [hγ.ne', hn_pos.ne', hnm1_pos.ne'])
    exact (hP_le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε_nonneg) (sq_nonneg _))
  exact ⟨𝒞, isEpsDisjointCosetFamily_iff.mpr ⟨lt_of_lt_of_le hC' (le_max_left _ _),
    hε_nonneg, h𝒞_card, h𝒞_pairs⟩,
    hprob_ne.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε_nonneg),
    hexp_sq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε_nonneg)⟩

/-- Direct sum-of-cosets structure theorem: every sparse $\{-1, 0, 1\}$-represented linear
function on `Equiv.Perm (Fin n)` that is $\varepsilon$-close to Boolean in $L_0$ is approximated
in both $L_0$ and $L_2$ (up to complement $g \mapsto 1 - g$) by an $\varepsilon$-disjoint coset
sum `cosetSum 𝒞`. -/
theorem lem_sum_of_cosets_direct (C : ℝ) :
    ∃ (N : ℕ) (ε₀ L K : ℝ), 0 < ε₀ ∧ 0 < L ∧ 0 < K ∧
      ∀ (n : ℕ) [NeZero n], N ≤ n →
        ∀ (e : ℤ) (eMat : Fin n → Fin n → ℤ) (ε : ℝ),
          ε ≤ ε₀ →
          (∀ i j : Fin n, eMat i j = -1 ∨ eMat i j = 0 ∨ eMat i j = 1) →
          ((Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0).card : ℝ) ≤
            C * (n : ℝ) →
          let g : Equiv.Perm (Fin n) → ℝ := fun π ↦
            (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
          IsCloseToBooleanL0 ε g →
          ∃ (𝒞 : Finset (Fin n × Fin n)) (flip : Bool),
            IsEpsDisjointCosetFamily L ε 𝒞 ∧
            let G : Equiv.Perm (Fin n) → ℝ := if flip then (fun π ↦ 1 - g π) else g
            symProb (fun π ↦ G π ≠ cosetSum 𝒞 π) ≤ K * ε ∧
            symExpect (fun π ↦ (G π - cosetSum 𝒞 π) ^ 2) ≤ K * ε := by
  obtain ⟨b, N₁, γ, C', _, hγ, hC', hspor⟩ := lem_sporadic C
  refine ⟨max N₁ (Nat.ceil (32 * C' / γ + 3)), γ / 2, max C' (4 / γ),
    max (2 / γ) (6 * (b : ℝ) ^ 2 / γ), by positivity, lt_of_lt_of_le hC' (le_max_left _ _),
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / γ) (le_max_left _ _), ?_⟩
  intro n _ hnN e eMat ε hε_le heVal hEcard g hL0
  have hn_rel : 32 * C' / γ + 3 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hnN)
  obtain ⟨r, rMat, hbound, hRcard, hg_eq, havoid⟩ :=
    hspor n (le_trans (le_max_left _ _) hnN) e eMat heVal hEcard
  have hr01 : r = 0 ∨ r = 1 := by
    by_contra hnot; push Not at hnot
    have hge : γ ≤ ε := havoid.trans <| (symProb_mono fun π hπ ↦ by
      have hgr : g π = (r : ℝ) := by
        dsimp [g]; rw [hg_eq π]
        rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          by_cases hji : π i = j
          · rw [← hji, hπ i]; simp
          · rw [permCoord_of_ne hji, mul_zero], add_zero]
      rw [hgr]; exact ⟨by exact_mod_cast hnot.1, by exact_mod_cast hnot.2⟩).trans
      (isCloseToBooleanL0_iff.mp hL0)
    linarith
  rcases hr01 with rfl | rfl
  · have hg_lin : g = fun π ↦ ∑ i : Fin n, ∑ j : Fin n, (rMat i j : ℝ) * permCoord i j π := by
      ext π; dsimp [g]; rw [hg_eq π]; simp
    obtain ⟨𝒞, h𝒞, hp, he⟩ :=
      sum_of_cosets_zero_const hγ hC' hε_le hn_rel rMat hbound hRcard havoid (hg_lin ▸ hL0)
    exact ⟨𝒞, false, h𝒞, by simpa only [Bool.false_eq_true, ↓reduceIte, hg_lin] using hp,
      by simpa only [Bool.false_eq_true, ↓reduceIte, hg_lin] using he⟩
  · let rMat' : Fin n → Fin n → ℤ := fun i j ↦ -rMat i j
    have hbound' : ∀ i j : Fin n, -b ≤ rMat' i j ∧ rMat' i j ≤ b := fun i j ↦ by
      have := hbound i j; dsimp [rMat']; omega
    have hfilt_eq : (Finset.univ.filter fun p : Fin n × Fin n ↦ rMat' p.1 p.2 ≠ 0) =
        Finset.univ.filter fun p : Fin n × Fin n ↦ rMat p.1 p.2 ≠ 0 := by ext p; simp [rMat']
    have havoid' : γ ≤ symProb (fun π : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, rMat' i (π i) = 0) := by
      convert havoid using 2; ext π; simp [rMat']
    have hg_flip : (fun π ↦ 1 - g π) =
        fun π ↦ ∑ i : Fin n, ∑ j : Fin n, (rMat' i j : ℝ) * permCoord i j π := by
      ext π; dsimp [g, rMat']; rw [hg_eq π]; simp [Finset.sum_neg_distrib]
    obtain ⟨𝒞, h𝒞, hp, he⟩ := sum_of_cosets_zero_const hγ hC' hε_le hn_rel rMat' hbound'
      (hfilt_eq ▸ hRcard) havoid' (hg_flip ▸ hL0.one_sub)
    have hg_flip_pt : ∀ π, 1 - g π =
        ∑ i : Fin n, ∑ j : Fin n, (rMat' i j : ℝ) * permCoord i j π := fun π ↦ congrFun hg_flip π
    exact ⟨𝒞, true, h𝒞, by simpa only [↓reduceIte, hg_flip_pt] using hp,
      by simpa only [↓reduceIte, hg_flip_pt] using he⟩

/-- Converse sum-of-cosets theorem: every $(L, \varepsilon)$-disjoint family of cosets has a coset
sum that is $O_L(\varepsilon)$-close to Boolean in both $L_0$ and $L_2$. -/
theorem lem_sum_of_cosets_converse (L : ℝ) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) [NeZero n] (ε : ℝ) (𝒞 : Finset (Fin n × Fin n)),
        IsEpsDisjointCosetFamily L ε 𝒞 →
        IsCloseToBooleanL0 (K * ε) (cosetSum 𝒞) ∧
        IsCloseToBooleanL2 (K * ε) (cosetSum 𝒞) := by
  refine ⟨4 * L, by positivity, fun n _ ε 𝒞 h𝒞 ↦ ?_⟩
  obtain ⟨_, hε_nonneg, _, hpairs⟩ := isEpsDisjointCosetFamily_iff.mp h𝒞
  have hL0_le_L2 : symProb (fun π ↦ cosetSum 𝒞 π ≠ 0 ∧ cosetSum 𝒞 π ≠ 1) ≤
      symExpect (fun π ↦ distZeroOne (cosetSum 𝒞 π) ^ 2) := by
    rw [symProb_def]; refine symExpect_mono fun π ↦ ?_; split_ifs with h
    · rw [cosetSum_eq_natCast_card_filter] at h ⊢
      let z : ℕ := (𝒞.filter fun p ↦ π p.1 = p.2).card
      have hz : ((z : ℤ) : ℝ) ≠ 0 ∧ ((z : ℤ) : ℝ) ≠ 1 := by simpa only [Int.cast_natCast] using h
      simpa only [Int.cast_natCast] using one_le_distZeroOne_sq_of_int hz
    · exact sq_nonneg _
  have hL2 : IsCloseToBooleanL2 (4 * L * ε) (cosetSum 𝒞) := by
    rw [isCloseToBooleanL2_iff]
    by_cases hn2 : 2 ≤ n
    · refine (symExpect_mono (g := fun π ↦ cosetSum 𝒞 π * (cosetSum 𝒞 π - 1)) fun π ↦ ?_).trans ?_
      · rw [cosetSum_eq_natCast_card_filter]; exact distZeroOne_natCast_sq_le_mul_sub_one _
      · rw [symExpect_cosetSum_mul_sub_one hn2 𝒞]
        have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        rw [div_le_iff₀ (by nlinarith : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1))]
        have h2n : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2n (mul_nonneg hL.le hε_nonneg)]
    · obtain rfl : n = 1 := by have := NeZero.pos n; omega
      rw [show (fun π : Equiv.Perm (Fin 1) ↦ distZeroOne (cosetSum 𝒞 π) ^ 2) = fun _ ↦ 0 by
        ext π; rw [cosetSum_eq_natCast_card_filter]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
          ((Finset.card_le_univ (𝒞.filter fun p ↦ π p.1 = p.2)).trans (by simp)) with h | h <;>
            simp [h], symExpect_const]
      positivity
  exact ⟨isCloseToBooleanL0_iff.mpr (hL0_le_L2.trans (isCloseToBooleanL2_iff.mp hL2)), hL2⟩

end SumOfCosets

end Papers.arxiv_2107_07833
