module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frether Getachew Kebede, Fanja
   Rakotondrajao, "Parity alternating permutations starting with an odd integer",
   arXiv:2101.09125, https://arxiv.org/abs/2101.09125, DOI:
   https://doi.org/10.54550/ECA2021V1S2R16. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09125.Preliminaries

import Mathlib.Tactic.Ring

/-!
# Derangement Bijections and Signed Recurrences (Section 1)

This module formalizes the second half of Section 1 ("Introduction and preliminaries") of
Frether Getachew Kebede and Fanja Rakotondrajao, *Parity alternating permutations starting with an
odd integer* (`arXiv:2101.09125v1`), under standard Lean axioms.

## Main declarations

- **Mantaci--Rakotondrajao bijection $\psi_{n+2}$ and signed recurrences**:
  `derangementLongFinset` ($D_n^{(1)}$), `derangementSwapFinset` ($D_n^{(2)}$), `extendFinLast`,
  `extendFinSuccAbove`, `mantaciBranchOneEquiv` ($\psi_{n+2}^{(1)}$), `mantaciBranchTwoEquiv`
  ($\psi_{n+2}^{(2)}$), `mantaciSplitEquiv` ($\psi_{n+2}$), `sign_mantaciBranchOneEquiv_symm`,
  `sign_mantaciBranchTwoEquiv_symm`, `excedanceCount_mantaciBranchOneEquiv_symm`,
  `excedanceCount_mantaciBranchTwoEquiv_symm`, `numDerangements_rec_two`,
  `evenDerangementCount_add_two`, `evenDerangementCount_rec`, `oddDerangementCount_add_two`,
  `oddDerangementCount_rec`, and `evenDerangementCount_sub_oddDerangementCount`.
- **Rakotondrajao bijection $\tau_{n+1}$ and one-term recurrence**:
  `adjacentSwapPerm` ($\Delta_n$), `rakotondrajaoSetE` ($E_n$), `rakotondrajaoSetF` ($F_{n+1}$),
  `rakotondrajaoTauEquiv` ($\tau_{n+1}$), `numDerangements_rec_one`, and
  `numDerangements_zero_ne_zero`.

## Source correspondence

- `main.tex`, Section 1 (lines 105--127, 454--455):
  - Lines 105--115 and ``: `derangementLongFinset`, `derangementSwapFinset`,
    `mantaciBranchOneEquiv`, `mantaciBranchTwoEquiv`, `mantaciSplitEquiv`,
    `numDerangements_rec_two`.
  - Lines 118--122 and ``: `adjacentSwapPerm`, `rakotondrajaoSetE`,
    `rakotondrajaoSetF`, `rakotondrajaoTauEquiv`, `numDerangements_rec_one`,
    `numDerangements_zero_ne_zero`.
  - Lines 123--127, 454--455, and ``: `sign_mantaciBranchOneEquiv_symm`,
    `sign_mantaciBranchTwoEquiv_symm`, `evenDerangementCount_add_two`, `evenDerangementCount_rec`,
    `oddDerangementCount_add_two`, `oddDerangementCount_rec`,
    `evenDerangementCount_sub_oddDerangementCount`.
  - Lines 149--152: `excedanceCount_mantaciBranchOneEquiv_symm`,
    `excedanceCount_mantaciBranchTwoEquiv_symm`.

## Formalization Notes

- In `arXiv:2101.09125v1` (Section 1, ``, `main.tex` line 119), the initial value
  accompanying $d_n = n d_{n-1} + (-1)^n$ for $n \ge 1$ is printed as $d_0 = 0$, whereas
  `` (line 107), Table 2 (line 135), and Section 3 (line 393) use the standard initial
  value $d_0 = 1$. At $n = 1$, $d_1 = 0$ requires $1 \cdot d_0 + (-1)^1 = 0$, i.e., $d_0 = 1$; this
  is recorded in `numDerangements_rec_one` together with `numDerangements_zero_ne_zero`.
-/

public section

namespace Papers.arxiv_2101_09125

/-! ### 1. Mantaci--Rakotondrajao bijection $\psi_{n+2}$ and signed derangement recurrences -/

/-- The finite set $D_m^{(1)}$ of derangements of `Fin m` in which `Fin.last` lies in a cycle of
length $> 2$. -/
def derangementLongFinset : ∀ m : ℕ, Finset (Equiv.Perm (Fin m))
  | 0 => ∅
  | k + 1 => (derangementFinset (k + 1)).filter fun δ ↦ δ (δ (Fin.last k)) ≠ Fin.last k

theorem derangementLongFinset_succ (k : ℕ) :
    derangementLongFinset (k + 1) =
      (derangementFinset (k + 1)).filter fun δ ↦ δ (δ (Fin.last k)) ≠ Fin.last k := by rfl

@[simp, grind =] theorem mem_derangementLongFinset_succ_iff {k : ℕ}
    {δ : Equiv.Perm (Fin (k + 1))} :
    δ ∈ derangementLongFinset (k + 1) ↔
      δ ∈ derangements (Fin (k + 1)) ∧ δ (δ (Fin.last k)) ≠ Fin.last k := by
  simp [derangementLongFinset_succ]

/-- The finite set $D_m^{(2)}$ of derangements of `Fin m` in which `Fin.last` lies in a
transposition. -/
def derangementSwapFinset : ∀ m : ℕ, Finset (Equiv.Perm (Fin m))
  | 0 => ∅
  | k + 1 => (derangementFinset (k + 1)).filter fun δ ↦ δ (δ (Fin.last k)) = Fin.last k

theorem derangementSwapFinset_succ (k : ℕ) :
    derangementSwapFinset (k + 1) =
      (derangementFinset (k + 1)).filter fun δ ↦ δ (δ (Fin.last k)) = Fin.last k := by rfl

@[simp, grind =] theorem mem_derangementSwapFinset_succ_iff {k : ℕ}
    {δ : Equiv.Perm (Fin (k + 1))} :
    δ ∈ derangementSwapFinset (k + 1) ↔
      δ ∈ derangements (Fin (k + 1)) ∧ δ (δ (Fin.last k)) = Fin.last k := by
  simp [derangementSwapFinset_succ]

/-- Disjointness of $D_m^{(1)}$ and $D_m^{(2)}$. -/
theorem disjoint_derangementLongFinset_derangementSwapFinset (m : ℕ) :
    Disjoint (derangementLongFinset m) (derangementSwapFinset m) := by
  rcases m with _ | k
  · simp [derangementLongFinset, derangementSwapFinset]
  · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (mem_derangementLongFinset_succ_iff.mp h1).2 (mem_derangementSwapFinset_succ_iff.mp h2).2

/-- Partition $D_{k+1}^{(1)} \cup D_{k+1}^{(2)} = D_{k+1}$. -/
theorem derangementLongFinset_union_derangementSwapFinset_succ (k : ℕ) :
    derangementLongFinset (k + 1) ∪ derangementSwapFinset (k + 1) =
      derangementFinset (k + 1) := by
  ext δ
  simp only [Finset.mem_union, mem_derangementLongFinset_succ_iff,
    mem_derangementSwapFinset_succ_iff, mem_derangementFinset_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hδ ↦
    if h : δ (δ (Fin.last k)) = Fin.last k then Or.inr ⟨hδ, h⟩ else Or.inl ⟨hδ, h⟩⟩

/-- Extension of $\sigma \in \mathfrak{S}_{m}$ to $\mathfrak{S}_{m+1}$ fixing `Fin.last m`. -/
def extendFinLast {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  σ.extendDomain (finSuccAboveEquiv (Fin.last m))

@[simp, grind =] theorem extendFinLast_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    extendFinLast σ j.castSucc = (σ j).castSucc := by
  rw [extendFinLast]
  have h := Equiv.Perm.extendDomain_apply_image σ (finSuccAboveEquiv (Fin.last m)) j
  simpa only [finSuccAboveEquiv_apply, Fin.succAbove_last] using h

@[simp, grind =] theorem extendFinLast_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    extendFinLast σ (Fin.last m) = Fin.last m := by
  exact Equiv.Perm.extendDomain_apply_not_subtype σ (finSuccAboveEquiv (Fin.last m))
    (not_not.mpr rfl)

@[simp, grind =] theorem sign_extendFinLast {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (extendFinLast σ) = Equiv.Perm.sign σ := by
  exact Equiv.Perm.sign_extendDomain σ (finSuccAboveEquiv (Fin.last m))

/-- Extension of $\sigma \in \mathfrak{S}_n$ to $\mathfrak{S}_{n+2}$ along
`Fin.castSucc ∘ i.succAbove`, fixing `i.castSucc` and `Fin.last (n + 1)`. -/
def extendFinSuccAbove {n : ℕ} (i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 2)) :=
  extendFinLast (σ.extendDomain (finSuccAboveEquiv i))

@[simp, grind =] theorem extendFinSuccAbove_succAbove_castSucc {n : ℕ} (i : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    extendFinSuccAbove i σ (i.succAbove j).castSucc = (i.succAbove (σ j)).castSucc := by
  rw [extendFinSuccAbove, extendFinLast_castSucc]
  exact congrArg Fin.castSucc (Equiv.Perm.extendDomain_apply_image σ (finSuccAboveEquiv i) j)

@[simp, grind =] theorem extendFinSuccAbove_castSucc_self {n : ℕ} (i : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    extendFinSuccAbove i σ i.castSucc = i.castSucc := by
  rw [extendFinSuccAbove, extendFinLast_castSucc,
    Equiv.Perm.extendDomain_apply_not_subtype σ (finSuccAboveEquiv i) (not_not.mpr rfl)]

@[simp, grind =] theorem extendFinSuccAbove_last {n : ℕ} (i : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    extendFinSuccAbove i σ (Fin.last (n + 1)) = Fin.last (n + 1) := by
  exact extendFinLast_last _

@[simp, grind =] theorem sign_extendFinSuccAbove {n : ℕ} (i : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (extendFinSuccAbove i σ) = Equiv.Perm.sign σ := by
  rw [extendFinSuccAbove, sign_extendFinLast, Equiv.Perm.sign_extendDomain]

/-- Restriction of $f \in \mathfrak{S}_{m+1}$ fixing `Fin.last m` to $\mathfrak{S}_m$. -/
def restrictFixLast {m : ℕ} (f : Equiv.Perm (Fin (m + 1)))
    (hf : f (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) :=
  (finSuccAboveEquiv (Fin.last m)).symm.permCongr <|
    f.subtypePerm (by
      intro x; exact ⟨fun hfx hx ↦ hfx (hx ▸ hf),
        fun hx hfx ↦ hx (f.injective (hfx.trans hf.symm))⟩)

/-- Re-extending the restriction `restrictFixLast f hf` recovers `f`. -/
theorem extendFinLast_restrictFixLast {m : ℕ} (f : Equiv.Perm (Fin (m + 1)))
    (hf : f (Fin.last m) = Fin.last m) : extendFinLast (restrictFixLast f hf) = f := by
  apply Equiv.ext; intro x
  refine Fin.lastCases (by rw [extendFinLast_last, hf]) (fun j ↦ ?_) x
  rw [extendFinLast_castSucc]; dsimp [restrictFixLast]
  have h := congrArg Subtype.val ((finSuccAboveEquiv (Fin.last m)).apply_symm_apply
    ⟨f j.castSucc, fun hfx ↦ Fin.castSucc_ne_last j (f.injective (hfx.trans hf.symm))⟩)
  simpa only [finSuccAboveEquiv_apply, Fin.succAbove_last] using h

/-- Restricting an extended permutation `extendFinLast σ` recovers `σ`. -/
theorem restrictFixLast_extendFinLast {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    restrictFixLast (extendFinLast σ) (extendFinLast_last σ) = σ := by
  apply Equiv.ext; intro j; apply Fin.castSucc_injective
  have h := DFunLike.congr_fun
    (extendFinLast_restrictFixLast (extendFinLast σ) (extendFinLast_last σ)) j.castSucc
  rwa [extendFinLast_castSucc, extendFinLast_castSucc] at h

private def restrictFixSuccAbove {n : ℕ} (i : Fin (n + 1)) (g : Equiv.Perm (Fin (n + 1)))
    (hg : g i = i) : Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv i).symm.permCongr <|
    g.subtypePerm (by
      intro x; exact ⟨fun hgx hx ↦ hgx (hx ▸ hg),
        fun hx hgx ↦ hx (g.injective (hgx.trans hg.symm))⟩)

private lemma extendDomain_restrictFixSuccAbove {n : ℕ} (i : Fin (n + 1))
    (g : Equiv.Perm (Fin (n + 1))) (hg : g i = i) :
    (restrictFixSuccAbove i g hg).extendDomain (finSuccAboveEquiv i) = g := by
  apply Equiv.ext; intro x; by_cases hx : x = i
  · subst hx
    have hnot : ¬ (fun y : Fin (n + 1) ↦ y ≠ x) x := not_not.mpr rfl
    rw [Equiv.Perm.extendDomain_apply_not_subtype _ (finSuccAboveEquiv x) hnot, hg]
  · let j : Fin n := (finSuccAboveEquiv i).symm ⟨x, hx⟩
    have hxj : (finSuccAboveEquiv i j).1 = x :=
      congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply ⟨x, hx⟩)
    have himg :=
      Equiv.Perm.extendDomain_apply_image (restrictFixSuccAbove i g hg) (finSuccAboveEquiv i) j
    have happ : (finSuccAboveEquiv i (restrictFixSuccAbove i g hg j)).1 =
        g (finSuccAboveEquiv i j).1 :=
      congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply _)
    rw [← hxj, himg, happ]

private lemma restrictFixSuccAbove_extendDomain {n : ℕ} (i : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    restrictFixSuccAbove i (σ.extendDomain (finSuccAboveEquiv i))
      (Equiv.Perm.extendDomain_apply_not_subtype σ (finSuccAboveEquiv i)
        (show ¬ (fun y : Fin (n + 1) ↦ y ≠ i) i from not_not.mpr rfl)) = σ := by
  set hfix := Equiv.Perm.extendDomain_apply_not_subtype σ (finSuccAboveEquiv i)
    (show ¬ (fun y : Fin (n + 1) ↦ y ≠ i) i from not_not.mpr rfl)
  apply Equiv.ext; intro j
  apply (finSuccAboveEquiv i).injective; apply Subtype.ext
  have h := DFunLike.congr_fun
    (extendDomain_restrictFixSuccAbove i (σ.extendDomain (finSuccAboveEquiv i)) hfix)
    (finSuccAboveEquiv i j).1
  have h1 := Equiv.Perm.extendDomain_apply_image
    (restrictFixSuccAbove i (σ.extendDomain (finSuccAboveEquiv i)) hfix)
    (finSuccAboveEquiv i) j
  have h2 := Equiv.Perm.extendDomain_apply_image σ (finSuccAboveEquiv i) j
  exact h1.symm.trans (h.trans h2)

private lemma mantaciBranchOneInv_mem {n : ℕ} (i : Fin (n + 1)) (δ' : derangementFinset (n + 1)) :
    extendFinLast δ'.1 * Equiv.swap i.castSucc (Fin.last (n + 1)) ∈
      derangementLongFinset (n + 2) := by
  have hδ' := mem_derangementFinset_iff.mp δ'.2
  rw [mem_derangementLongFinset_succ_iff]
  set τ := extendFinLast δ'.1 * Equiv.swap i.castSucc (Fin.last (n + 1))
  have hlast : τ (Fin.last (n + 1)) = (δ'.1 i).castSucc := by simp [τ, Equiv.Perm.mul_apply]
  have hi : τ i.castSucc = Fin.last (n + 1) := by simp [τ, Equiv.Perm.mul_apply]
  refine ⟨fun x ↦ ?_, ?_⟩
  · refine Fin.lastCases (by rw [hlast]; exact Fin.castSucc_ne_last _) (fun j ↦ ?_) x
    by_cases hji : j = i
    · subst hji; rw [hi]; exact (Fin.castSucc_ne_last j).symm
    · have hswap : Equiv.swap i.castSucc (Fin.last (n + 1)) j.castSucc = j.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hji (Fin.castSucc_injective _ h))
          (Fin.castSucc_ne_last j)
      simp only [τ, Equiv.Perm.mul_apply, hswap, extendFinLast_castSucc]
      exact fun h ↦ hδ' j (Fin.castSucc_injective _ h)
  · rw [hlast]
    have hswap : Equiv.swap i.castSucc (Fin.last (n + 1)) (δ'.1 i).castSucc = (δ'.1 i).castSucc :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hδ' i (Fin.castSucc_injective _ h))
        (Fin.castSucc_ne_last _)
    simp only [τ, Equiv.Perm.mul_apply, hswap, extendFinLast_castSucc]
    exact Fin.castSucc_ne_last _

private lemma mantaciBranchTwoInv_mem {n : ℕ} (i : Fin (n + 1)) (δ'' : derangementFinset n) :
    extendFinSuccAbove i δ''.1 * Equiv.swap i.castSucc (Fin.last (n + 1)) ∈
      derangementSwapFinset (n + 2) := by
  have hδ'' := mem_derangementFinset_iff.mp δ''.2
  rw [mem_derangementSwapFinset_succ_iff]
  set τ := extendFinSuccAbove i δ''.1 * Equiv.swap i.castSucc (Fin.last (n + 1))
  have hlast : τ (Fin.last (n + 1)) = i.castSucc := by simp [τ, Equiv.Perm.mul_apply]
  have hi : τ i.castSucc = Fin.last (n + 1) := by simp [τ, Equiv.Perm.mul_apply]
  refine ⟨fun x ↦ ?_, by rw [hlast, hi]⟩
  refine Fin.lastCases (by rw [hlast]; exact Fin.castSucc_ne_last i) (fun y ↦ ?_) x
  by_cases hyi : y = i
  · subst hyi; rw [hi]; exact (Fin.castSucc_ne_last y).symm
  · let j : Fin n := (finSuccAboveEquiv i).symm ⟨y, hyi⟩
    have hyj : i.succAbove j = y :=
      congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply ⟨y, hyi⟩)
    rw [← hyj]
    have hswap : Equiv.swap i.castSucc (Fin.last (n + 1)) (i.succAbove j).castSucc =
        (i.succAbove j).castSucc :=
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ Fin.succAbove_ne i j (Fin.castSucc_injective _ h))
        (Fin.castSucc_ne_last _)
    simp only [τ, Equiv.Perm.mul_apply, hswap, extendFinSuccAbove_succAbove_castSucc]
    exact fun h ↦ hδ'' j (Fin.succAbove_right_injective (Fin.castSucc_injective _ h))

/-- First branch $\psi_{n+2}^{(1)} : D_{n+2}^{(1)} \simeq \mathrm{Fin}(n + 1) \times D_{n+1}$ of
the Mantaci--Rakotondrajao bijection. -/
def mantaciBranchOneEquiv (n : ℕ) :
    derangementLongFinset (n + 2) ≃ Fin (n + 1) × derangementFinset (n + 1) where
  toFun δ :=
    let i : Fin (n + 1) := (δ.1⁻¹ (Fin.last (n + 1))).castPred
      ((Equiv.Perm.inv_mem_derangements_iff δ.1 |>.mpr
        (mem_derangementLongFinset_succ_iff.mp δ.2).1) (Fin.last (n + 1)))
    let f := δ.1 * Equiv.swap i.castSucc (Fin.last (n + 1))
    have hflast : f (Fin.last (n + 1)) = Fin.last (n + 1) := by
      simp [f, i, Equiv.Perm.mul_apply]
    (i, ⟨restrictFixLast f hflast, by
      have hδ := mem_derangementLongFinset_succ_iff.mp δ.2
      rw [mem_derangementFinset_iff]; intro j hj
      have hjext : extendFinLast (restrictFixLast f hflast) j.castSucc = j.castSucc := by
        rw [extendFinLast_castSucc, hj]
      rw [extendFinLast_restrictFixLast f hflast] at hjext
      by_cases hji : j = i
      · rw [hji] at hjext
        simp only [f, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hjext
        have h1 : δ.1 i.castSucc = Fin.last (n + 1) := by simp [i]
        exact hδ.2 (by rw [hjext, h1])
      · have hswap : Equiv.swap i.castSucc (Fin.last (n + 1)) j.castSucc = j.castSucc :=
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hji (Fin.castSucc_injective _ h))
            (Fin.castSucc_ne_last j)
        simp only [f, Equiv.Perm.mul_apply, hswap] at hjext; exact hδ.1 j.castSucc hjext⟩)
  invFun p :=
    ⟨extendFinLast p.2.1 * Equiv.swap p.1.castSucc (Fin.last (n + 1)),
      by exact mantaciBranchOneInv_mem p.1 p.2⟩
  left_inv := by
    intro δ; apply Subtype.ext; dsimp only
    rw [extendFinLast_restrictFixLast]; simp [mul_assoc]
  right_inv := by
    rintro ⟨i, δ'⟩
    set τ := extendFinLast δ'.1 * Equiv.swap i.castSucc (Fin.last (n + 1))
    have hinv : τ⁻¹ (Fin.last (n + 1)) = i.castSucc := by
      have hτi : τ i.castSucc = Fin.last (n + 1) := by simp [τ, Equiv.Perm.mul_apply]
      rw [← hτi]; simp
    have hi_eq : (τ⁻¹ (Fin.last (n + 1))).castPred
        ((Equiv.Perm.inv_mem_derangements_iff τ |>.mpr
          (mem_derangementLongFinset_succ_iff.mp (mantaciBranchOneInv_mem i δ')).1)
          (Fin.last (n + 1))) = i :=
      Fin.castSucc_injective _ ((Fin.castSucc_castPred _ _).trans hinv)
    refine Prod.ext hi_eq (Subtype.ext ?_); dsimp only
    have hmul : τ * Equiv.swap ((τ⁻¹ (Fin.last (n + 1))).castPred
        ((Equiv.Perm.inv_mem_derangements_iff τ |>.mpr
          (mem_derangementLongFinset_succ_iff.mp (mantaciBranchOneInv_mem i δ')).1)
          (Fin.last (n + 1)))).castSucc (Fin.last (n + 1)) = extendFinLast δ'.1 := by
      rw [hi_eq]; simp [τ, mul_assoc]
    have hrestrict : ∀ (g : Equiv.Perm (Fin (n + 2))) (hg : g (Fin.last (n + 1)) = Fin.last (n + 1))
        (_ : g = extendFinLast δ'.1), restrictFixLast g hg = δ'.1 := by
      rintro _ hg rfl; exact restrictFixLast_extendFinLast δ'.1
    exact hrestrict _ _ hmul

@[simp, grind =] theorem coe_mantaciBranchOneEquiv_symm_apply (n : ℕ) (i : Fin (n + 1))
    (δ' : derangementFinset (n + 1)) :
    (((mantaciBranchOneEquiv n).symm (i, δ') : derangementLongFinset (n + 2)) :
      Equiv.Perm (Fin (n + 2))) =
      extendFinLast δ'.1 * Equiv.swap i.castSucc (Fin.last (n + 1)) := by rfl

/-- Second branch $\psi_{n+2}^{(2)} : D_{n+2}^{(2)} \simeq \mathrm{Fin}(n + 1) \times D_n$ of the
Mantaci--Rakotondrajao bijection. -/
def mantaciBranchTwoEquiv (n : ℕ) :
    derangementSwapFinset (n + 2) ≃ Fin (n + 1) × derangementFinset n where
  toFun δ :=
    let i : Fin (n + 1) := (δ.1⁻¹ (Fin.last (n + 1))).castPred
      ((Equiv.Perm.inv_mem_derangements_iff δ.1 |>.mpr
        (mem_derangementSwapFinset_succ_iff.mp δ.2).1) (Fin.last (n + 1)))
    let f := δ.1 * Equiv.swap i.castSucc (Fin.last (n + 1))
    have hflast : f (Fin.last (n + 1)) = Fin.last (n + 1) := by
      simp [f, i, Equiv.Perm.mul_apply]
    let g := restrictFixLast f hflast
    have hgi : g i = i := by
      have hδ := mem_derangementSwapFinset_succ_iff.mp δ.2
      apply Fin.castSucc_injective
      have hext := DFunLike.congr_fun (extendFinLast_restrictFixLast f hflast) i.castSucc
      rw [extendFinLast_castSucc] at hext; rw [hext]
      simp only [f, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have h1 : δ.1 i.castSucc = Fin.last (n + 1) := by simp [i]
      exact δ.1.injective (hδ.2.trans h1.symm)
    (i, ⟨restrictFixSuccAbove i g hgi, by
      have hδ := mem_derangementSwapFinset_succ_iff.mp δ.2
      rw [mem_derangementFinset_iff]; intro j hj
      have hjext : extendFinSuccAbove i (restrictFixSuccAbove i g hgi) (i.succAbove j).castSucc =
          (i.succAbove j).castSucc := by rw [extendFinSuccAbove_succAbove_castSucc, hj]
      rw [extendFinSuccAbove, extendDomain_restrictFixSuccAbove i g hgi,
        extendFinLast_restrictFixLast f hflast] at hjext
      have hswap : Equiv.swap i.castSucc (Fin.last (n + 1)) (i.succAbove j).castSucc =
          (i.succAbove j).castSucc :=
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ Fin.succAbove_ne i j (Fin.castSucc_injective _ h))
          (Fin.castSucc_ne_last _)
      simp only [f, Equiv.Perm.mul_apply, hswap] at hjext
      exact hδ.1 (i.succAbove j).castSucc hjext⟩)
  invFun p :=
    ⟨extendFinSuccAbove p.1 p.2.1 * Equiv.swap p.1.castSucc (Fin.last (n + 1)),
      by exact mantaciBranchTwoInv_mem p.1 p.2⟩
  left_inv := by
    intro δ; apply Subtype.ext; dsimp only
    rw [extendFinSuccAbove, extendDomain_restrictFixSuccAbove, extendFinLast_restrictFixLast]
    simp [mul_assoc]
  right_inv := by
    rintro ⟨i, δ''⟩
    set τ := extendFinSuccAbove i δ''.1 * Equiv.swap i.castSucc (Fin.last (n + 1))
    have hinv : τ⁻¹ (Fin.last (n + 1)) = i.castSucc := by
      have hτi : τ i.castSucc = Fin.last (n + 1) := by simp [τ, Equiv.Perm.mul_apply]
      rw [← hτi]; simp
    have hi_eq : (τ⁻¹ (Fin.last (n + 1))).castPred
        ((Equiv.Perm.inv_mem_derangements_iff τ |>.mpr
          (mem_derangementSwapFinset_succ_iff.mp (mantaciBranchTwoInv_mem i δ'')).1)
          (Fin.last (n + 1))) = i :=
      Fin.castSucc_injective _ ((Fin.castSucc_castPred _ _).trans hinv)
    refine Prod.ext hi_eq (Subtype.ext ?_); dsimp only
    have hmul : τ * Equiv.swap ((τ⁻¹ (Fin.last (n + 1))).castPred
        ((Equiv.Perm.inv_mem_derangements_iff τ |>.mpr
          (mem_derangementSwapFinset_succ_iff.mp (mantaciBranchTwoInv_mem i δ'')).1)
          (Fin.last (n + 1)))).castSucc (Fin.last (n + 1)) =
        extendFinSuccAbove i δ''.1 := by rw [hi_eq]; simp [τ, mul_assoc]
    have hsub : ∀ (i' : Fin (n + 1)) (g : Equiv.Perm (Fin (n + 1))) (hgi : g i' = i')
        (_ : g = δ''.1.extendDomain (finSuccAboveEquiv i')),
        restrictFixSuccAbove i' g hgi = δ''.1 := by
      rintro i' _ hgi rfl; exact restrictFixSuccAbove_extendDomain i' δ''.1
    have hrestrict :
        ∀ (i' : Fin (n + 1)) (_ : i' = i) (f : Equiv.Perm (Fin (n + 2)))
          (hf : f (Fin.last (n + 1)) = Fin.last (n + 1)) (hgi' : (restrictFixLast f hf) i' = i')
          (_ : f = extendFinSuccAbove i δ''.1),
          restrictFixSuccAbove i' (restrictFixLast f hf) hgi' = δ''.1 := by
      rintro i' rfl _ hf hgi' rfl
      exact hsub i' _ hgi' (restrictFixLast_extendFinLast _)
    exact hrestrict _ hi_eq _ _ _ hmul

@[simp, grind =] theorem coe_mantaciBranchTwoEquiv_symm_apply (n : ℕ) (i : Fin (n + 1))
    (δ'' : derangementFinset n) :
    (((mantaciBranchTwoEquiv n).symm (i, δ'') : derangementSwapFinset (n + 2)) :
      Equiv.Perm (Fin (n + 2))) =
      extendFinSuccAbove i δ''.1 * Equiv.swap i.castSucc (Fin.last (n + 1)) := by rfl

private def finsetDisjointUnionEquiv {α : Type*} [DecidableEq α] {s t u : Finset α}
    (hdisj : Disjoint s t) (hunion : s ∪ t = u) : ↥s ⊕ ↥t ≃ ↥u where
  toFun
    | Sum.inl x => ⟨x.1, by exact hunion ▸ Finset.mem_union_left t x.2⟩
    | Sum.inr y => ⟨y.1, by exact hunion ▸ Finset.mem_union_right s y.2⟩
  invFun z :=
    if hz : z.1 ∈ s then Sum.inl ⟨z.1, hz⟩
    else Sum.inr ⟨z.1, by exact (Finset.mem_union.mp (hunion.symm ▸ z.2)).resolve_left hz⟩
  left_inv := by
    rintro (x | y)
    · simp [x.2]
    · simp [Finset.disjoint_right.mp hdisj y.2]
  right_inv := by intro z; by_cases hz : z.1 ∈ s <;> simp [hz]

/-- The full Mantaci--Rakotondrajao bijection
$\psi_{n+2} : D_{n+2} \simeq \mathrm{Fin}(n + 1) \times (D_{n+1} \oplus D_n)$. -/
def mantaciSplitEquiv (n : ℕ) :
    derangementFinset (n + 2) ≃
      Fin (n + 1) × (derangementFinset (n + 1) ⊕ derangementFinset n) :=
  (finsetDisjointUnionEquiv
      (disjoint_derangementLongFinset_derangementSwapFinset (n + 2))
      (derangementLongFinset_union_derangementSwapFinset_succ (n + 1))).symm.trans <|
    (Equiv.sumCongr (mantaciBranchOneEquiv n) (mantaciBranchTwoEquiv n)).trans
      (Equiv.prodSumDistrib (Fin (n + 1)) (derangementFinset (n + 1)) (derangementFinset n)).symm

@[simp, grind =] theorem coe_mantaciSplitEquiv_symm_inl (n : ℕ) (i : Fin (n + 1))
    (δ' : derangementFinset (n + 1)) :
    (((mantaciSplitEquiv n).symm (i, Sum.inl δ') : derangementFinset (n + 2)) :
      Equiv.Perm (Fin (n + 2))) =
      extendFinLast δ'.1 * Equiv.swap i.castSucc (Fin.last (n + 1)) := by rfl

@[simp, grind =] theorem coe_mantaciSplitEquiv_symm_inr (n : ℕ) (i : Fin (n + 1))
    (δ'' : derangementFinset n) :
    (((mantaciSplitEquiv n).symm (i, Sum.inr δ'') : derangementFinset (n + 2)) :
      Equiv.Perm (Fin (n + 2))) =
      extendFinSuccAbove i δ''.1 * Equiv.swap i.castSucc (Fin.last (n + 1)) := by rfl

/-- Sign negation on the first branch $(\psi_{n+2}^{(1)})^{-1}$. -/
@[grind =] theorem sign_mantaciBranchOneEquiv_symm (n : ℕ) (i : Fin (n + 1))
    (δ' : derangementFinset (n + 1)) :
    Equiv.Perm.sign (((mantaciBranchOneEquiv n).symm (i, δ')).1) = -Equiv.Perm.sign δ'.1 := by
  rw [coe_mantaciBranchOneEquiv_symm_apply, map_mul, sign_extendFinLast,
    Equiv.Perm.sign_swap (Fin.castSucc_ne_last i), mul_neg, mul_one]

/-- Sign negation on the second branch $(\psi_{n+2}^{(2)})^{-1}$. -/
@[grind =] theorem sign_mantaciBranchTwoEquiv_symm (n : ℕ) (i : Fin (n + 1))
    (δ'' : derangementFinset n) :
    Equiv.Perm.sign (((mantaciBranchTwoEquiv n).symm (i, δ'')).1) = -Equiv.Perm.sign δ''.1 := by
  rw [coe_mantaciBranchTwoEquiv_symm_apply, map_mul, sign_extendFinSuccAbove,
    Equiv.Perm.sign_swap (Fin.castSucc_ne_last i), mul_neg, mul_one]

/-- Excedance behavior of $(\psi_{n+2}^{(1)})^{-1}$: inserting `Fin.last (n + 1)` after $i$
preserves the excedance count when $i < \delta'(i)$ and increases it by $1$ otherwise. -/
theorem excedanceCount_mantaciBranchOneEquiv_symm (n : ℕ) (i : Fin (n + 1))
    (δ' : derangementFinset (n + 1)) :
    (((mantaciBranchOneEquiv n).symm (i, δ')).1).excedanceCount =
      if i < δ'.1 i then δ'.1.excedanceCount else δ'.1.excedanceCount + 1 := by
  have hset : (((mantaciBranchOneEquiv n).symm (i, δ')).1).excedanceSet =
      insert i.castSucc (δ'.1.excedanceSet.map Fin.castSuccEmb) := by
    ext x
    rw [Equiv.Perm.mem_excedanceSet_iff, coe_mantaciBranchOneEquiv_symm_apply, Finset.mem_insert,
      Finset.mem_map]
    refine Fin.lastCases ?_ (fun j ↦ ?_) x
    · simp only [not_lt_of_ge (Fin.le_last _), false_iff, not_or]
      exact ⟨(Fin.castSucc_ne_last i).symm, fun ⟨k, _, hk⟩ ↦ Fin.castSucc_ne_last k hk⟩
    · by_cases hji : j = i
      · subst hji; simp [Equiv.Perm.mul_apply, Fin.castSucc_lt_last]
      · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_injective _ h)
        have hswap : Equiv.swap i.castSucc (Fin.last (n + 1)) j.castSucc = j.castSucc :=
          Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last j)
        simp only [Equiv.Perm.mul_apply, hswap, extendFinLast_castSucc,
          Fin.castSucc_lt_castSucc_iff, hne, false_or, Fin.coe_castSuccEmb,
          Fin.castSucc_inj, exists_eq_right, Equiv.Perm.mem_excedanceSet_iff]
  rw [Equiv.Perm.excedanceCount_def, hset]
  split_ifs with hlt
  · have hmem : i.castSucc ∈ δ'.1.excedanceSet.map Fin.castSuccEmb :=
      Finset.mem_map.mpr ⟨i, (Equiv.Perm.mem_excedanceSet_iff _ _).mpr hlt, rfl⟩
    rw [Finset.insert_eq_of_mem hmem, Finset.card_map, ← Equiv.Perm.excedanceCount_def]
  · have hnot : i.castSucc ∉ δ'.1.excedanceSet.map Fin.castSuccEmb := fun hmem ↦ by
      rcases Finset.mem_map.mp hmem with ⟨k, hk, hki⟩
      cases Fin.castSucc_injective _ hki
      exact hlt ((Equiv.Perm.mem_excedanceSet_iff _ _).mp hk)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, ← Equiv.Perm.excedanceCount_def]

/-- Excedance behavior of $(\psi_{n+2}^{(2)})^{-1}$: adjoining $(i, \mathrm{last})$ increases the
excedance count by $1$. -/
@[grind =] theorem excedanceCount_mantaciBranchTwoEquiv_symm (n : ℕ) (i : Fin (n + 1))
    (δ'' : derangementFinset n) :
    (((mantaciBranchTwoEquiv n).symm (i, δ'')).1).excedanceCount = δ''.1.excedanceCount + 1 := by
  let emb : Fin n ↪ Fin (n + 2) := (i.succAboveEmb).trans Fin.castSuccEmb
  have hemb : ∀ j : Fin n, emb j = (i.succAbove j).castSucc := fun _ ↦ rfl
  have hset : (((mantaciBranchTwoEquiv n).symm (i, δ'')).1).excedanceSet =
      insert i.castSucc (δ''.1.excedanceSet.map emb) := by
    ext x
    rw [Equiv.Perm.mem_excedanceSet_iff, coe_mantaciBranchTwoEquiv_symm_apply, Finset.mem_insert,
      Finset.mem_map]
    refine Fin.lastCases ?_ (fun y ↦ ?_) x
    · simp only [not_lt_of_ge (Fin.le_last _), false_iff, not_or]
      exact ⟨(Fin.castSucc_ne_last i).symm, fun ⟨k, _, hk⟩ ↦ Fin.castSucc_ne_last _ (hemb k ▸ hk)⟩
    · by_cases hyi : y = i
      · subst hyi; simp [Equiv.Perm.mul_apply, Fin.castSucc_lt_last]
      · let j : Fin n := (finSuccAboveEquiv i).symm ⟨y, hyi⟩
        have hyj : i.succAbove j = y :=
          congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply ⟨y, hyi⟩)
        rw [← hyj]
        have hne : (i.succAbove j).castSucc ≠ i.castSucc :=
          fun h ↦ Fin.succAbove_ne i j (Fin.castSucc_injective _ h)
        have hswap : Equiv.swap i.castSucc (Fin.last (n + 1)) (i.succAbove j).castSucc =
            (i.succAbove j).castSucc :=
          Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last _)
        simp only [Equiv.Perm.mul_apply, hswap, extendFinSuccAbove_succAbove_castSucc,
          Fin.castSucc_lt_castSucc_iff, Fin.succAbove_lt_succAbove_iff, hne, false_or]
        refine ⟨fun hj ↦ ⟨j, (Equiv.Perm.mem_excedanceSet_iff _ _).mpr hj, hemb j⟩, ?_⟩
        rintro ⟨k, hk, hkj⟩
        cases Fin.succAbove_right_injective (Fin.castSucc_injective _ ((hemb k).symm.trans hkj))
        exact (Equiv.Perm.mem_excedanceSet_iff _ _).mp hk
  have hnot : i.castSucc ∉ δ''.1.excedanceSet.map emb := fun hmem ↦ by
    rcases Finset.mem_map.mp hmem with ⟨k, _, hk⟩
    exact Fin.succAbove_ne i k (Fin.castSucc_injective _ ((hemb k).symm.trans hk))
  rw [Equiv.Perm.excedanceCount_def, hset, Finset.card_insert_of_notMem hnot, Finset.card_map,
    ← Equiv.Perm.excedanceCount_def]

/-- Two-term derangement recurrence $d_n = (n - 1)(d_{n-1} + d_{n-2})$ for $n \ge 2$, deduced
bijectively from `mantaciSplitEquiv`. -/
theorem numDerangements_rec_two {n : ℕ} (hn : 2 ≤ n) :
    numDerangements n = (n - 1) * (numDerangements (n - 1) + numDerangements (n - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hcard := Fintype.card_congr (mantaciSplitEquiv m)
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    card_derangementFinset] at hcard
  simpa using hcard

private lemma sign_mantaciSplitEquiv_symm (n : ℕ)
    (p : Fin (n + 1) × (derangementFinset (n + 1) ⊕ derangementFinset n)) :
    Equiv.Perm.sign (((mantaciSplitEquiv n).symm p).1) =
      match p.2 with
      | Sum.inl δ' => -Equiv.Perm.sign δ'.1
      | Sum.inr δ'' => -Equiv.Perm.sign δ''.1 := by
  rcases p with ⟨i, δ' | δ''⟩
  · rw [coe_mantaciSplitEquiv_symm_inl, ← coe_mantaciBranchOneEquiv_symm_apply,
      sign_mantaciBranchOneEquiv_symm]
  · rw [coe_mantaciSplitEquiv_symm_inr, ← coe_mantaciBranchTwoEquiv_symm_apply,
      sign_mantaciBranchTwoEquiv_symm]

private def signFilteredMantaciEquiv (n : ℕ) (s : ℤˣ) :
    {δ : derangementFinset (n + 2) // Equiv.Perm.sign δ.1 = s} ≃
      Fin (n + 1) ×
        ({δ' : derangementFinset (n + 1) // Equiv.Perm.sign δ'.1 = -s} ⊕
          {δ'' : derangementFinset n // Equiv.Perm.sign δ''.1 = -s}) :=
  (Equiv.subtypeEquiv (mantaciSplitEquiv n)
    (q := fun p : Fin (n + 1) × (derangementFinset (n + 1) ⊕ derangementFinset n) ↦
      Sum.elim (fun δ' : derangementFinset (n + 1) ↦ Equiv.Perm.sign δ'.1 = -s)
        (fun δ'' : derangementFinset n ↦ Equiv.Perm.sign δ''.1 = -s) p.2)
    fun δ ↦ by
      conv_lhs => rw [← (mantaciSplitEquiv n).symm_apply_apply δ, sign_mantaciSplitEquiv_symm]
      rcases mantaciSplitEquiv n δ with ⟨i, δ' | δ''⟩ <;>
        exact ⟨fun h ↦ neg_eq_iff_eq_neg.mp h, fun h ↦ neg_eq_iff_eq_neg.mpr h⟩).trans <|
  { toFun := fun ⟨⟨i, sδ⟩, hs⟩ ↦
      match sδ, hs with
      | Sum.inl δ', hs => (i, Sum.inl ⟨δ', hs⟩)
      | Sum.inr δ'', hs => (i, Sum.inr ⟨δ'', hs⟩)
    invFun := fun
      | (i, Sum.inl ⟨δ', hs⟩) => ⟨(i, Sum.inl δ'), hs⟩
      | (i, Sum.inr ⟨δ'', hs⟩) => ⟨(i, Sum.inr δ''), hs⟩
    left_inv := fun ⟨⟨_, sδ⟩, _⟩ ↦ by rcases sδ <;> rfl
    right_inv := fun ⟨_, sδ⟩ ↦ by rcases sδ with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }

private lemma card_sign_derangement_subtype (m : ℕ) (s : ℤˣ) :
    Fintype.card {δ : derangementFinset m // Equiv.Perm.sign δ.1 = s} =
      ((derangementFinset m).filter fun δ ↦ Equiv.Perm.sign δ = s).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨⟨δ, hδ⟩, hs⟩ ↦ ⟨δ, Finset.mem_filter.mpr ⟨hδ, hs⟩⟩
      invFun := fun ⟨δ, h⟩ ↦ ⟨⟨δ, (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Even-derangement recurrence $d_{n+2}^e = (n + 1)(d_{n+1}^o + d_n^o)$. -/
theorem evenDerangementCount_add_two (n : ℕ) :
    evenDerangementCount (n + 2) =
      (n + 1) * (oddDerangementCount (n + 1) + oddDerangementCount n) := by
  have hcard := Fintype.card_congr (signFilteredMantaciEquiv n 1)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    card_sign_derangement_subtype] at hcard
  exact hcard

/-- Subtracted-index form of the even-derangement recurrence for $n \ge 2$. -/
theorem evenDerangementCount_rec {n : ℕ} (hn : 2 ≤ n) :
    evenDerangementCount n =
      (n - 1) * (oddDerangementCount (n - 1) + oddDerangementCount (n - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simpa using evenDerangementCount_add_two m

/-- Odd-derangement recurrence $d_{n+2}^o = (n + 1)(d_{n+1}^e + d_n^e)$. -/
theorem oddDerangementCount_add_two (n : ℕ) :
    oddDerangementCount (n + 2) =
      (n + 1) * (evenDerangementCount (n + 1) + evenDerangementCount n) := by
  have hcard := Fintype.card_congr (signFilteredMantaciEquiv n (-1))
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, neg_neg,
    card_sign_derangement_subtype] at hcard
  exact hcard

/-- Subtracted-index form of the odd-derangement recurrence for $n \ge 2$. -/
theorem oddDerangementCount_rec {n : ℕ} (hn : 2 ≤ n) :
    oddDerangementCount n =
      (n - 1) * (evenDerangementCount (n - 1) + evenDerangementCount (n - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simpa using oddDerangementCount_add_two m

@[simp, grind =] theorem evenDerangementCount_zero : evenDerangementCount 0 = 1 := by decide
@[simp, grind =] theorem oddDerangementCount_zero : oddDerangementCount 0 = 0 := by decide
@[simp, grind =] theorem evenDerangementCount_one : evenDerangementCount 1 = 0 := by decide
@[simp, grind =] theorem oddDerangementCount_one : oddDerangementCount 1 = 0 := by decide
@[simp, grind =] theorem evenDerangementCount_two : evenDerangementCount 2 = 0 := by decide
@[simp, grind =] theorem oddDerangementCount_two : oddDerangementCount 2 = 1 := by decide
@[simp, grind =] theorem evenDerangementCount_three : evenDerangementCount 3 = 2 := by decide
@[simp, grind =] theorem oddDerangementCount_three : oddDerangementCount 3 = 0 := by decide

/-- Closed formula for the signed derangement count:
$d_n^e - d_n^o = (-1)^{n+1}(n - 1)$ for every $n \in \mathbb{N}$. -/
theorem evenDerangementCount_sub_oddDerangementCount (n : ℕ) :
    (evenDerangementCount n : ℤ) - (oddDerangementCount n : ℤ) =
      (-1 : ℤ) ^ (n + 1) * ((n : ℤ) - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [evenDerangementCount_add_two, oddDerangementCount_add_two]; push_cast
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hlin :
          ((m : ℤ) + 1) * ((oddDerangementCount (m + 1) : ℤ) + (oddDerangementCount m : ℤ)) -
              ((m : ℤ) + 1) *
                ((evenDerangementCount (m + 1) : ℤ) + (evenDerangementCount m : ℤ)) =
            -((m : ℤ) + 1) *
              (((evenDerangementCount (m + 1) : ℤ) - (oddDerangementCount (m + 1) : ℤ)) +
                ((evenDerangementCount m : ℤ) - (oddDerangementCount m : ℤ))) := by ring
      rw [hlin, ih1, ih0]; push_cast; ring

/-! ### 2. Rakotondrajao bijection $\tau_{n+1}$ and one-term derangement recurrence -/

private def adjacentSwapFun (n : ℕ) (x : Fin n) : Fin n :=
  if x.val % 2 = 0 then
    if hx : x.val + 1 < n then ⟨x.val + 1, hx⟩ else x
  else ⟨x.val - 1, by omega⟩

private lemma adjacentSwapFun_involutive (n : ℕ) : Function.Involutive (adjacentSwapFun n) := by
  intro x; apply Fin.ext
  by_cases hmod : x.val % 2 = 0
  · by_cases hx : x.val + 1 < n
    · have h1 : adjacentSwapFun n x = ⟨x.val + 1, hx⟩ := by simp [adjacentSwapFun, hmod, hx]
      rw [h1]; dsimp [adjacentSwapFun]
      have hmod1 : ¬ (x.val + 1) % 2 = 0 := by omega
      simp [hmod1]
    · have h1 : adjacentSwapFun n x = x := by simp [adjacentSwapFun, hmod, hx]
      rw [h1, h1]
  · have h1 : adjacentSwapFun n x = ⟨x.val - 1, by omega⟩ := by simp [adjacentSwapFun, hmod]
    rw [h1]
    have hmod0 : (x.val - 1) % 2 = 0 := by omega
    have hx0 : (x.val - 1) + 1 < n := by omega
    have h2 : adjacentSwapFun n ⟨x.val - 1, by omega⟩ = ⟨(x.val - 1) + 1, hx0⟩ := by
      simp [adjacentSwapFun, hmod0, hx0]
    rw [h2]; dsimp only; omega

/-- The involution $\Delta_n \in \mathfrak{S}_n$ swapping adjacent pairs $(0, 1), (2, 3), \dots$
whenever $2k + 1 < n$, and fixing $n - 1$ when $n$ is odd. -/
def adjacentSwapPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := adjacentSwapFun n
  invFun := adjacentSwapFun n
  left_inv := by exact adjacentSwapFun_involutive n
  right_inv := by exact adjacentSwapFun_involutive n

/-- Piecewise value formula for `adjacentSwapPerm n`. -/
theorem val_adjacentSwapPerm_apply (n : ℕ) (x : Fin n) :
    (adjacentSwapPerm n x).val =
      if x.val % 2 = 0 then if x.val + 1 < n then x.val + 1 else x.val else x.val - 1 := by
  change (adjacentSwapFun n x).val = _; dsimp [adjacentSwapFun]; split_ifs <;> rfl

@[simp, grind =] theorem adjacentSwapPerm_apply_apply (n : ℕ) (x : Fin n) :
    adjacentSwapPerm n (adjacentSwapPerm n x) = x := by
  exact adjacentSwapFun_involutive n x

@[simp, grind =] theorem adjacentSwapPerm_inv (n : ℕ) :
    (adjacentSwapPerm n)⁻¹ = adjacentSwapPerm n := by
  ext x; exact congrArg Fin.val
    ((adjacentSwapPerm n).symm_apply_eq.mpr (adjacentSwapPerm_apply_apply n x).symm)

/-- `adjacentSwapPerm n` is a derangement of `Fin n` if and only if $n$ is even. -/
@[simp, grind =] theorem adjacentSwapPerm_mem_derangements_iff {n : ℕ} :
    adjacentSwapPerm n ∈ derangements (Fin n) ↔ Even n := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ x hx ↦ ?_⟩
  · by_contra hnot; obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
    refine h (Fin.last (2 * k)) (Fin.ext ?_)
    rw [val_adjacentSwapPerm_apply, Fin.val_last]; split_ifs <;> omega
  · have hval := congrArg Fin.val hx; rw [val_adjacentSwapPerm_apply] at hval
    have := x.isLt; split_ifs at hval with hmod hlt <;> omega

/-- For even $n$, $\Delta_n$ belongs to `derangementFinset n`. -/
theorem adjacentSwapPerm_mem_derangementFinset_of_even {n : ℕ} (hn : Even n) :
    adjacentSwapPerm n ∈ derangementFinset n :=
  mem_derangementFinset_iff.mpr (adjacentSwapPerm_mem_derangements_iff.mpr hn)

/-- For even $n \ge 2$, $\Delta_n$ lies in `derangementSwapFinset n`. -/
theorem adjacentSwapPerm_mem_derangementSwapFinset_of_even {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) :
    adjacentSwapPerm n ∈ derangementSwapFinset n := by
  rcases n with _ | k; · omega
  exact mem_derangementSwapFinset_succ_iff.mpr
    ⟨adjacentSwapPerm_mem_derangements_iff.mpr hn, adjacentSwapPerm_apply_apply (k + 1) _⟩

/-- $\Delta_n$ never belongs to `derangementLongFinset n`. -/
theorem adjacentSwapPerm_notMem_derangementLongFinset {n : ℕ} :
    adjacentSwapPerm n ∉ derangementLongFinset n := by
  rcases n with _ | k; · simp [derangementLongFinset]
  exact fun h ↦ (mem_derangementLongFinset_succ_iff.mp h).2 (adjacentSwapPerm_apply_apply _ _)

/-- Under $\psi_{m+2}^{(2)}$, for even $m$, $\Delta_{m+2}$ maps to
$(\mathrm{last}\ m, \Delta_m)$. -/
theorem mantaciBranchTwoEquiv_adjacentSwapPerm {m : ℕ} (hm : Even m) :
    mantaciBranchTwoEquiv m
        ⟨adjacentSwapPerm (m + 2),
          adjacentSwapPerm_mem_derangementSwapFinset_of_even (by omega)
            (hm.add (by decide : Even 2))⟩ =
      (Fin.last m, ⟨adjacentSwapPerm m, adjacentSwapPerm_mem_derangementFinset_of_even hm⟩) := by
  rw [← (mantaciBranchTwoEquiv m).eq_symm_apply]
  apply Subtype.ext; apply Equiv.ext; intro x
  rw [coe_mantaciBranchTwoEquiv_symm_apply]
  obtain ⟨k, rfl⟩ := hm
  refine Fin.lastCases ?_ (fun y ↦ Fin.lastCases ?_ (fun j ↦ ?_) y) x
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, extendFinSuccAbove_castSucc_self]
    apply Fin.ext; rw [val_adjacentSwapPerm_apply, Fin.val_castSucc, Fin.val_last, Fin.val_last]
    split_ifs <;> omega
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, extendFinSuccAbove_last]
    apply Fin.ext; rw [val_adjacentSwapPerm_apply, Fin.val_castSucc, Fin.val_last, Fin.val_last]
    split_ifs <;> omega
  · have hsucc : (Fin.last (k + k)).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
    rw [← hsucc]
    have hne1 : ((Fin.last (k + k)).succAbove j).castSucc ≠ (Fin.last (k + k)).castSucc :=
      fun h ↦ Fin.succAbove_ne (Fin.last (k + k)) j (Fin.castSucc_injective _ h)
    have hswap : Equiv.swap (Fin.last (k + k)).castSucc (Fin.last (k + k + 1))
        ((Fin.last (k + k)).succAbove j).castSucc = ((Fin.last (k + k)).succAbove j).castSucc :=
      Equiv.swap_apply_of_ne_of_ne hne1 (Fin.castSucc_ne_last _)
    rw [Equiv.Perm.mul_apply, hswap, extendFinSuccAbove_succAbove_castSucc,
      hsucc, congrFun Fin.succAbove_last (adjacentSwapPerm (k + k) j)]
    apply Fin.ext; simp only [Fin.val_castSucc, val_adjacentSwapPerm_apply]
    have := j.isLt; split_ifs <;> omega

/-- Rakotondrajao's exceptional set $E_n \subseteq D_n$. -/
def rakotondrajaoSetE (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  if Even n then {adjacentSwapPerm n} else ∅

theorem rakotondrajaoSetE_def (n : ℕ) :
    rakotondrajaoSetE n = if Even n then {adjacentSwapPerm n} else ∅ := by rfl

@[simp, grind =] theorem mem_rakotondrajaoSetE_iff {n : ℕ} {δ : Equiv.Perm (Fin n)} :
    δ ∈ rakotondrajaoSetE n ↔ Even n ∧ δ = adjacentSwapPerm n := by
  rw [rakotondrajaoSetE_def]; split_ifs with hn <;> simp [hn]

/-- `rakotondrajaoSetE n` is a subset of `derangementFinset n`. -/
theorem rakotondrajaoSetE_subset_derangementFinset (n : ℕ) :
    rakotondrajaoSetE n ⊆ derangementFinset n := fun _ hδ ↦ by
  obtain ⟨hn, rfl⟩ := mem_rakotondrajaoSetE_iff.mp hδ
  exact adjacentSwapPerm_mem_derangementFinset_of_even hn

@[simp, grind =] theorem card_rakotondrajaoSetE (n : ℕ) :
    (rakotondrajaoSetE n).card = if Even n then 1 else 0 := by
  rw [rakotondrajaoSetE_def]; split_ifs <;> simp

/-- Rakotondrajao's exceptional set $F_{n+1} \subseteq \mathrm{Fin}(n + 1) \times D_n$. -/
def rakotondrajaoSetF (n : ℕ) : Finset (Fin (n + 1) × Equiv.Perm (Fin n)) :=
  if Even n then {(Fin.last n, adjacentSwapPerm n)} else ∅

theorem rakotondrajaoSetF_def (n : ℕ) :
    rakotondrajaoSetF n = if Even n then {(Fin.last n, adjacentSwapPerm n)} else ∅ := by rfl

@[simp, grind =] theorem mem_rakotondrajaoSetF_iff {n : ℕ}
    {p : Fin (n + 1) × Equiv.Perm (Fin n)} :
    p ∈ rakotondrajaoSetF n ↔ Even n ∧ p = (Fin.last n, adjacentSwapPerm n) := by
  rw [rakotondrajaoSetF_def]; split_ifs with hn <;> simp [hn]

/-- `rakotondrajaoSetF n` is a subset of `Finset.univ ×ˢ derangementFinset n`. -/
theorem rakotondrajaoSetF_subset_univ_product_derangementFinset (n : ℕ) :
    rakotondrajaoSetF n ⊆ Finset.univ ×ˢ derangementFinset n := by
  rintro ⟨i, δ⟩ hp; obtain ⟨hn, heq⟩ := mem_rakotondrajaoSetF_iff.mp hp; cases heq
  exact Finset.mem_product.mpr
    ⟨Finset.mem_univ _, adjacentSwapPerm_mem_derangementFinset_of_even hn⟩

@[simp, grind =] theorem card_rakotondrajaoSetF (n : ℕ) :
    (rakotondrajaoSetF n).card = if Even n then 1 else 0 := by
  rw [rakotondrajaoSetF_def]; split_ifs <;> simp

private def rakotondrajaoDomSplitEquiv (m : ℕ) :
    ↥((Finset.univ ×ˢ derangementFinset (m + 1)) \ rakotondrajaoSetF (m + 1)) ≃
      (Fin (m + 1) × ↥(derangementFinset (m + 1))) ⊕
        ↥(derangementFinset (m + 1) \ rakotondrajaoSetE (m + 1)) where
  toFun x :=
    if hx : x.1.1 = Fin.last (m + 1) then
      Sum.inr ⟨x.1.2, by
        have hmem := Finset.mem_sdiff.mp x.2
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp hmem.1).2, fun hE ↦ hmem.2 ?_⟩
        obtain ⟨heven, hδ⟩ := mem_rakotondrajaoSetE_iff.mp hE
        exact mem_rakotondrajaoSetF_iff.mpr ⟨heven, Prod.ext hx hδ⟩⟩
    else Sum.inl (x.1.1.castPred hx, ⟨x.1.2,
      by exact (Finset.mem_product.mp (Finset.mem_sdiff.mp x.2).1).2⟩)
  invFun
    | Sum.inl (j, δ') =>
      ⟨(j.castSucc, δ'.1), by
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, δ'.2⟩, fun hF ↦
            Fin.castSucc_ne_last j (congrArg Prod.fst (mem_rakotondrajaoSetF_iff.mp hF).2)⟩⟩
    | Sum.inr δ' =>
      ⟨(Fin.last (m + 1), δ'.1), by
        have hs := Finset.mem_sdiff.mp δ'.2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hs.1⟩, fun hF ↦ ?_⟩
        obtain ⟨heven, heq⟩ := mem_rakotondrajaoSetF_iff.mp hF
        exact hs.2 (mem_rakotondrajaoSetE_iff.mpr ⟨heven, congrArg Prod.snd heq⟩)⟩
  left_inv := by
    rintro ⟨⟨i, δ'⟩, _⟩; dsimp only; split_ifs with hi
    · subst hi; rfl
    · apply Subtype.ext; exact Prod.ext (Fin.castSucc_castPred i hi) rfl
  right_inv := by
    rintro (⟨j, _⟩ | _)
    · dsimp only; split_ifs with h
      · exact absurd h (Fin.castSucc_ne_last j)
      · simp
    · dsimp only; split_ifs with h
      · rfl
      · exact absurd rfl h

private lemma mantaciBranchTwo_mem_rakotondrajao_iff (m : ℕ)
    (i : Fin (m + 1)) (δ'' : derangementFinset m) :
    (((mantaciBranchTwoEquiv m).symm (i, δ'')).1 ∈ rakotondrajaoSetE (m + 2)) ↔
      (i, δ''.1) ∈ rakotondrajaoSetF m := by
  rw [mem_rakotondrajaoSetE_iff, mem_rakotondrajaoSetF_iff]
  have heven_iff : Even (m + 2) ↔ Even m :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
  rw [heven_iff]; refine and_congr_right fun hm ↦ ?_
  have hkey := mantaciBranchTwoEquiv_adjacentSwapPerm hm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have happ := congrArg (mantaciBranchTwoEquiv m) (Subtype.ext h :
      (mantaciBranchTwoEquiv m).symm (i, δ'') =
        ⟨adjacentSwapPerm (m + 2),
          adjacentSwapPerm_mem_derangementSwapFinset_of_even (by omega)
            (hm.add (by decide : Even 2))⟩)
    rw [Equiv.apply_symm_apply, hkey] at happ
    have h1 : i = Fin.last m := congrArg Prod.fst happ
    have h2 : δ''.1 = adjacentSwapPerm m := congrArg Subtype.val (congrArg Prod.snd happ)
    exact Prod.ext h1 h2
  · injection h with hi hδ; subst hi
    have hpair : (Fin.last m, δ'') =
        (Fin.last m, ⟨adjacentSwapPerm m, adjacentSwapPerm_mem_derangementFinset_of_even hm⟩) :=
      Prod.ext rfl (Subtype.ext hδ)
    rw [hpair, ← hkey, Equiv.symm_apply_apply]

private def mantaciBranchTwoRemovedEquiv (m : ℕ) :
    ↥((Finset.univ ×ˢ derangementFinset m) \ rakotondrajaoSetF m) ≃
      ↥(derangementSwapFinset (m + 2) \ rakotondrajaoSetE (m + 2)) where
  toFun x :=
    ⟨((mantaciBranchTwoEquiv m).symm
        (x.1.1, ⟨x.1.2, by exact (Finset.mem_product.mp (Finset.mem_sdiff.mp x.2).1).2⟩)).1, by
      have hs := Finset.mem_sdiff.mp x.2
      have hδ'' := (Finset.mem_product.mp hs.1).2
      refine Finset.mem_sdiff.mpr ⟨((mantaciBranchTwoEquiv m).symm (x.1.1, ⟨x.1.2, hδ''⟩)).2,
        fun hE ↦ hs.2 ((mantaciBranchTwo_mem_rakotondrajao_iff m x.1.1 ⟨x.1.2, hδ''⟩).mp hE)⟩⟩
  invFun y :=
    ⟨((mantaciBranchTwoEquiv m ⟨y.1, by exact (Finset.mem_sdiff.mp y.2).1⟩).1,
        (mantaciBranchTwoEquiv m ⟨y.1, by exact (Finset.mem_sdiff.mp y.2).1⟩).2.1), by
      have hs := Finset.mem_sdiff.mp y.2
      set p := mantaciBranchTwoEquiv m ⟨y.1, hs.1⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, p.2.2⟩,
        fun hF ↦ hs.2 ?_⟩
      have h := (mantaciBranchTwo_mem_rakotondrajao_iff m p.1 p.2).mpr hF
      rwa [Equiv.symm_apply_apply] at h⟩
  left_inv := by
    rintro ⟨⟨i, δ''⟩, hx⟩; apply Subtype.ext; dsimp only
    have h := (mantaciBranchTwoEquiv m).apply_symm_apply
      (i, ⟨δ'', (Finset.mem_product.mp (Finset.mem_sdiff.mp hx).1).2⟩)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Subtype.val (congrArg Prod.snd h)
    exact Prod.ext h1 h2
  right_inv := by
    rintro ⟨δ, hy⟩; apply Subtype.ext; dsimp only
    exact congrArg Subtype.val
      ((mantaciBranchTwoEquiv m).symm_apply_apply ⟨δ, (Finset.mem_sdiff.mp hy).1⟩)

private def rakotondrajaoCodSplitEquiv (m : ℕ) :
    ↥(derangementLongFinset (m + 2)) ⊕
        ↥(derangementSwapFinset (m + 2) \ rakotondrajaoSetE (m + 2)) ≃
      ↥(derangementFinset (m + 2) \ rakotondrajaoSetE (m + 2)) :=
  finsetDisjointUnionEquiv
    (by
      exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ Finset.disjoint_left.mp
        (disjoint_derangementLongFinset_derangementSwapFinset (m + 2)) h1
        (Finset.mem_sdiff.mp h2).1)
    (by
      ext δ
      simp only [Finset.mem_union, Finset.mem_sdiff,
        ← derangementLongFinset_union_derangementSwapFinset_succ (m + 1)]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, fun hE ↦
          adjacentSwapPerm_notMem_derangementLongFinset ((mem_rakotondrajaoSetE_iff.mp hE).2 ▸ h1)⟩)
        fun ⟨h2, hnotE⟩ ↦ ⟨Or.inr h2, hnotE⟩,
        fun ⟨h12, hnotE⟩ ↦ h12.imp id (⟨·, hnotE⟩)⟩)

private lemma notMem_rakotondrajaoDom_zero (x : Fin 1 × Equiv.Perm (Fin 0)) :
    x ∉ (Finset.univ ×ˢ derangementFinset 0) \ rakotondrajaoSetF 0 := fun hx ↦
  (Finset.mem_sdiff.mp hx).2 <| mem_rakotondrajaoSetF_iff.mpr
    ⟨Even.zero, Prod.ext (Fin.eq_zero x.1) (Subsingleton.elim x.2 _)⟩

private lemma notMem_rakotondrajaoCod_zero (y : Equiv.Perm (Fin 1)) :
    y ∉ derangementFinset 1 \ rakotondrajaoSetE 1 := fun hy ↦
  Finset.notMem_empty y (Equiv.Perm.toFinset_derangements_one ▸ (Finset.mem_sdiff.mp hy).1)

/-- Rakotondrajao's recursive bijection
$\tau_{n+1} : ((\mathrm{Fin}(n + 1) \times D_n) \setminus F_{n+1}) \simeq
(D_{n+1} \setminus E_{n+1})$ yielding the one-term derangement recurrence. -/
def rakotondrajaoTauEquiv :
    ∀ n : ℕ,
      ↥((Finset.univ ×ˢ derangementFinset n) \ rakotondrajaoSetF n) ≃
        ↥(derangementFinset (n + 1) \ rakotondrajaoSetE (n + 1))
  | 0 =>
    { toFun := fun x ↦ False.elim (by exact notMem_rakotondrajaoDom_zero x.1 x.2)
      invFun := fun y ↦ False.elim (by exact notMem_rakotondrajaoCod_zero y.1 y.2)
      left_inv := by intro x; exact False.elim (notMem_rakotondrajaoDom_zero x.1 x.2)
      right_inv := by intro y; exact False.elim (notMem_rakotondrajaoCod_zero y.1 y.2) }
  | m + 1 =>
    (rakotondrajaoDomSplitEquiv m).trans <|
      (Equiv.sumCongr (mantaciBranchOneEquiv m).symm
        ((rakotondrajaoTauEquiv m).symm.trans (mantaciBranchTwoRemovedEquiv m))).trans
        (rakotondrajaoCodSplitEquiv m)

/-- On an index `j.castSucc < Fin.last (m + 1)`, `rakotondrajaoTauEquiv (m + 1)` acts via
`(mantaciBranchOneEquiv m).symm`, producing a derangement in $D_{m+2}^{(1)}$. -/
theorem coe_rakotondrajaoTauEquiv_succ_castSucc (m : ℕ) (j : Fin (m + 1))
    (δ' : derangementFinset (m + 1))
    (hmem : (j.castSucc, δ'.1) ∈
      (Finset.univ ×ˢ derangementFinset (m + 1)) \ rakotondrajaoSetF (m + 1)) :
    ((rakotondrajaoTauEquiv (m + 1) ⟨(j.castSucc, δ'.1), hmem⟩ :
      ↥(derangementFinset (m + 2) \ rakotondrajaoSetE (m + 2))) :
      Equiv.Perm (Fin (m + 2))) =
      ((mantaciBranchOneEquiv m).symm (j, δ')).1 := by
  dsimp [rakotondrajaoTauEquiv, rakotondrajaoDomSplitEquiv, rakotondrajaoCodSplitEquiv,
    finsetDisjointUnionEquiv]
  split_ifs with h
  · exact absurd h (Fin.castSucc_ne_last j)
  · simp

/-- On `Fin.last (m + 1)` paired with $\delta' \in D_{m+1} \setminus E_{m+1}$,
`rakotondrajaoTauEquiv (m + 1)` applies `(rakotondrajaoTauEquiv m).symm` followed by
`(mantaciBranchTwoEquiv m).symm`, producing a derangement in $D_{m+2}^{(2)} \setminus E_{m+2}$. -/
theorem coe_rakotondrajaoTauEquiv_succ_last (m : ℕ)
    (δ' : ↥(derangementFinset (m + 1) \ rakotondrajaoSetE (m + 1)))
    (hmem : (Fin.last (m + 1), δ'.1) ∈
      (Finset.univ ×ˢ derangementFinset (m + 1)) \ rakotondrajaoSetF (m + 1)) :
    let q := (rakotondrajaoTauEquiv m).symm δ'
    ((rakotondrajaoTauEquiv (m + 1) ⟨(Fin.last (m + 1), δ'.1), hmem⟩ :
      ↥(derangementFinset (m + 2) \ rakotondrajaoSetE (m + 2))) :
      Equiv.Perm (Fin (m + 2))) =
      ((mantaciBranchTwoEquiv m).symm
        (q.1.1, ⟨q.1.2, (Finset.mem_product.mp (Finset.mem_sdiff.mp q.2).1).2⟩)).1 := by
  dsimp [rakotondrajaoTauEquiv, rakotondrajaoDomSplitEquiv, rakotondrajaoCodSplitEquiv,
    finsetDisjointUnionEquiv, mantaciBranchTwoRemovedEquiv]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- One-term derangement recurrence $d_n = n d_{n-1} + (-1)^n$ for $n \ge 1$, proved bijectively
via `rakotondrajaoTauEquiv`. -/
theorem numDerangements_rec_one {n : ℕ} (hn : 1 ≤ n) :
    (numDerangements n : ℤ) = (n : ℤ) * (numDerangements (n - 1) : ℤ) + (-1 : ℤ) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hcard := Fintype.card_congr (rakotondrajaoTauEquiv k)
  simp only [Fintype.card_coe] at hcard
  have hsubF := rakotondrajaoSetF_subset_univ_product_derangementFinset k
  have hsubE := rakotondrajaoSetE_subset_derangementFinset (k + 1)
  have hleF := Finset.card_le_card hsubF
  have hleE := Finset.card_le_card hsubE
  rw [Finset.card_sdiff_of_subset hsubF, Finset.card_sdiff_of_subset hsubE] at hcard
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_derangementFinset, card_rakotondrajaoSetF, card_rakotondrajaoSetE] at hcard hleF hleE
  by_cases hk : Even k
  · have hnot : ¬ Even (k + 1) := by obtain ⟨m, rfl⟩ := hk; intro ⟨r, hr⟩; omega
    simp only [hk, hnot, ite_true, ite_false] at hcard hleF
    obtain ⟨m, rfl⟩ := hk
    have hpow : (-1 : ℤ) ^ (m + m + 1) = -1 := by
      rw [← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hpow]; omega
  · have heven1 : Even (k + 1) := by
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hk; exact ⟨m + 1, by omega⟩
    simp only [hk, heven1, ite_false, ite_true] at hcard hleE
    obtain ⟨m, hm⟩ := heven1
    have hpow : (-1 : ℤ) ^ (k + 1) = 1 := by rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hpow]; omega

/-- The initial subfactorial value satisfies $d_0 = 1 \ne 0$ (consistent with
$d_1 = 1 \cdot d_0 + (-1)^1 = 0$). -/
theorem numDerangements_zero_ne_zero : numDerangements 0 ≠ 0 := by decide

end Papers.arxiv_2101_09125
