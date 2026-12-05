module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.PigeonholeExamples

import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# First-Order Monomial and Polynomial Evaluation Terms (§7.1 of `arXiv:2105.07531`)

This module formalizes the first-order monomial and polynomial evaluation machinery and monomial
multiplication identity of Section 7 (`sec:formal_soundness`, `BA-SoS-full-version.tex:2733-2807`)
of *First-Order Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part,
Neil Thapen, and Iddo Tzameret:
* `monomialEquiv`, `monomialAt`, `monomialIdx`, `monomialDeg`, `monomialVar`, `monomialMulIdx`:
  canonical enumeration of monomials in $R[x_0, x_1, \dots]$ and multiplicative index operation
  $\odot(i, j)$ (`2738-2798`);
* `monomialEvalTerm` ($m_i[X]_d$, `2772`) and `polyEvalTerm` / `polyFamilyEvalTerm` ($P[X]_d$,
  `2779`);
* `monomialEval_pad_ctx` and `monomialEval_mul_provable`: degree-padding invariance and
  $\mathsf{TPC}_{\mathcal{R}}$-provability of
  $m_i[X]_d \cdot m_j[X]_e = m_{\odot(i, j)}[X]_{d + e}$ (`2800-2804`);
* `polyEvalTerm_pad_bound`: index-bound padding invariance for `polyEvalTerm` in `TPCCtx R`.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.monomialEquiv`, `Papers.arxiv_2105_07531.monomialAt`,
  `Papers.arxiv_2105_07531.monomialIdx`: canonical monomial bijection.
* `Papers.arxiv_2105_07531.monomialEvalTerm`: first-order monomial evaluation term $m_i[X]_d$.
* `Papers.arxiv_2105_07531.polyEvalTerm`, `Papers.arxiv_2105_07531.polyFamilyEvalTerm`:
  first-order polynomial evaluation term $P[X]_d$.

## Main results

* `Papers.arxiv_2105_07531.monomialEval_mul_provable`: Section 7 monomial multiplication
  identity (`BA-SoS-full-version.tex:2800-2804`).
* `Papers.arxiv_2105_07531.polyEvalTerm_pad_bound`: index-bound padding invariance of
  `polyEvalTerm`.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

/-! ### 1. Monomial Bijection, Variable Lists, and De Bruijn Index Lifting (`2738-2798`) -/

private def listNatEncode : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (listNatEncode l) + 1

private theorem listNatEncode_injective : Function.Injective listNatEncode := by
  intro l₁; induction l₁ with
  | nil =>
    intro l₂ h; cases l₂ with
    | nil => rfl
    | cons _ _ => simp [listNatEncode] at h
  | cons a l₁ ih =>
    intro l₂ h; cases l₂ with
    | nil => simp [listNatEncode] at h
    | cons b l₂ =>
      have hp : Nat.pair a (listNatEncode l₁) = Nat.pair b (listNatEncode l₂) := by
        simpa [listNatEncode] using h
      have hu := congrArg Nat.unpair hp
      rw [Nat.unpair_pair, Nat.unpair_pair] at hu
      injection hu with ha hl
      rw [ha, ih hl]

private def monomialToList (m : ℕ →₀ ℕ) : List ℕ :=
  List.ofFn fun i : Fin (m.support.sup (· + 1)) ↦ m i.val

private theorem monomialToList_injective : Function.Injective monomialToList := by
  intro m₁ m₂ h
  have hlen : m₁.support.sup (· + 1) = m₂.support.sup (· + 1) := by
    have := congrArg List.length h
    simpa [monomialToList] using this
  ext v
  by_cases hv : v < m₁.support.sup (· + 1)
  · have hv₂ : v < m₂.support.sup (· + 1) := hlen ▸ hv
    have hg := congrArg (fun l : List ℕ ↦ l[v]?) h
    simpa [monomialToList, hv, hv₂] using hg
  · have hn₁ : v ∉ m₁.support := fun hm ↦ hv (Finset.le_sup (f := (· + 1)) hm)
    have hn₂ : v ∉ m₂.support := fun hm ↦ by
      rw [hlen] at hv; exact hv (Finset.le_sup (f := (· + 1)) hm)
    rw [Finsupp.notMem_support_iff.mp hn₁, Finsupp.notMem_support_iff.mp hn₂]

private theorem natSingle_injective : Function.Injective (fun n : ℕ ↦ Finsupp.single n (1 : ℕ))
    := by
  intro a b h
  by_contra hab
  have ha := congrArg (fun m : ℕ →₀ ℕ ↦ m a) h
  simp [Ne.symm hab] at ha

/-- Canonical bijection $\mathbb{N} \simeq (\mathbb{N} \to_0 \mathbb{N})$ enumerating all monomials
in countably many variables (`BA-SoS-full-version.tex:2738`). -/
noncomputable def monomialEquiv : ℕ ≃ (ℕ →₀ ℕ) :=
  Classical.choice
    (Function.Embedding.antisymm
      ⟨fun n ↦ Finsupp.single n 1, natSingle_injective⟩
      ⟨fun m ↦ listNatEncode (monomialToList m),
        listNatEncode_injective.comp monomialToList_injective⟩)

/-- The $i$-th monomial $m_i \in \mathbb{N} \to_0 \mathbb{N}$. -/
noncomputable def monomialAt (i : ℕ) : ℕ →₀ ℕ :=
  monomialEquiv i

/-- Index of a monomial $m \in \mathbb{N} \to_0 \mathbb{N}$ under `monomialEquiv`. -/
noncomputable def monomialIdx (m : ℕ →₀ ℕ) : ℕ :=
  monomialEquiv.symm m

@[simp] theorem monomialAt_monomialIdx (m : ℕ →₀ ℕ) : monomialAt (monomialIdx m) = m :=
  monomialEquiv.apply_symm_apply m

@[simp] theorem monomialIdx_monomialAt (i : ℕ) : monomialIdx (monomialAt i) = i :=
  monomialEquiv.symm_apply_apply i

/-- Total degree $D(i) \in \mathbb{N}$ of the $i$-th monomial (`BA-SoS-full-version.tex:2765`). -/
noncomputable def monomialDeg (i : ℕ) : ℕ :=
  (monomialAt i).degree

@[simp] theorem monomialDeg_monomialIdx (m : ℕ →₀ ℕ) :
    monomialDeg (monomialIdx m) = m.degree := by
  simp [monomialDeg]

/-- Multiplicative index function $\odot(i, j) \in \mathbb{N}$ satisfying
$m_{\odot(i, j)} = m_i \cdot m_j$ (`BA-SoS-full-version.tex:2782`). -/
noncomputable def monomialMulIdx (i j : ℕ) : ℕ :=
  monomialIdx (monomialAt i + monomialAt j)

@[simp] theorem monomialAt_mulIdx (i j : ℕ) :
    monomialAt (monomialMulIdx i j) = monomialAt i + monomialAt j :=
  monomialAt_monomialIdx _

theorem monomialDeg_mulIdx (i j : ℕ) :
    monomialDeg (monomialMulIdx i j) = monomialDeg i + monomialDeg j := by
  simp [monomialDeg, map_add]

private def monomialVarListAt (N : ℕ) (m : ℕ →₀ ℕ) : List ℕ :=
  (List.range N).flatMap fun v ↦ List.replicate (m v) v

/-- Sorted multiset list of variables in a monomial `m`, with multiplicity `m v` for each variable
`v`. -/
def monomialVarList (m : ℕ →₀ ℕ) : List ℕ :=
  monomialVarListAt (m.support.sup (· + 1)) m

private theorem monomialVarListAt_eq_of_le {m : ℕ →₀ ℕ} {N : ℕ}
    (hN : m.support.sup (· + 1) ≤ N) :
    monomialVarListAt N m = monomialVarList m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnot : m.support.sup (· + 1) + k ∉ m.support := fun hm ↦ by
      have := Finset.le_sup (f := (· + 1)) hm; omega
    have hz : m (m.support.sup (· + 1) + k) = 0 := Finsupp.notMem_support_iff.mp hnot
    dsimp only [monomialVarListAt]
    rw [show m.support.sup (· + 1) + (k + 1) = (m.support.sup (· + 1) + k) + 1 by omega,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, hz, List.replicate_zero,
      List.append_nil]
    exact ih (Nat.le_add_right _ _)

theorem monomialVarList_length (m : ℕ →₀ ℕ) : (monomialVarList m).length = m.degree := by
  have hlen : ∀ N : ℕ, (monomialVarListAt N m).length = ∑ v ∈ Finset.range N, m v := by
    intro N; induction N with
    | zero => simp [monomialVarListAt]
    | succ N ih =>
      rw [monomialVarListAt, List.range_succ, List.flatMap_append, List.length_append,
        List.flatMap_singleton, List.length_replicate, Finset.sum_range_succ, ← ih]
      rfl
  dsimp only [monomialVarList]
  rw [hlen]
  have hsub : m.support ⊆ Finset.range (m.support.sup (· + 1)) := fun v hv ↦
    Finset.mem_range.mpr (Finset.le_sup (f := (· + 1)) hv)
  exact (Finset.sum_subset hsub fun v _ hnot ↦ Finsupp.notMem_support_iff.mp hnot).symm

theorem monomialVarList_add_perm (m₁ m₂ : ℕ →₀ ℕ) :
    (monomialVarList (m₁ + m₂)).Perm (monomialVarList m₁ ++ monomialVarList m₂) := by
  have hgen : ∀ N : ℕ,
      (monomialVarListAt N (m₁ + m₂)).Perm (monomialVarListAt N m₁ ++ monomialVarListAt N m₂) := by
    intro N; induction N with
    | zero => exact List.Perm.refl []
    | succ N ih =>
      dsimp only [monomialVarListAt]
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_singleton, List.flatMap_singleton,
        Finsupp.add_apply, List.replicate_add]
      let A₁ := (List.range N).flatMap fun v ↦ List.replicate (m₁ v) v
      let A₂ := (List.range N).flatMap fun v ↦ List.replicate (m₂ v) v
      let B₁ := List.replicate (m₁ N) N
      let B₂ := List.replicate (m₂ N) N
      have s1 : (((List.range N).flatMap fun v ↦ List.replicate (m₁ v + m₂ v) v) ++
          (B₁ ++ B₂)).Perm ((A₁ ++ A₂) ++ (B₁ ++ B₂)) :=
        ih.append List.Perm.rfl
      have s2 : ((A₁ ++ A₂) ++ (B₁ ++ B₂)).Perm ((A₁ ++ B₁) ++ (A₂ ++ B₂)) := by
        rw [List.append_assoc A₁ A₂ (B₁ ++ B₂), ← List.append_assoc A₂ B₁ B₂,
          List.append_assoc A₁ B₁ (A₂ ++ B₂), ← List.append_assoc B₁ A₂ B₂]
        exact List.Perm.rfl.append (List.perm_append_comm.append List.Perm.rfl)
      exact s1.trans s2
  let N₀ := max ((m₁ + m₂).support.sup (· + 1))
    (max (m₁.support.sup (· + 1)) (m₂.support.sup (· + 1)))
  rw [← monomialVarListAt_eq_of_le (m := m₁ + m₂) (N := N₀) (le_max_left _ _),
    ← monomialVarListAt_eq_of_le (m := m₁) (N := N₀)
      ((le_max_left _ _).trans (le_max_right _ _)),
    ← monomialVarListAt_eq_of_le (m := m₂) (N := N₀)
      ((le_max_right _ _).trans (le_max_right _ _))]
  exact hgen N₀

/-- Variable list function $\nu(i, j) \in \mathbb{N}$ returning the $j$-th variable ($0$-indexed) of
monomial $m_i$ (`BA-SoS-full-version.tex:2766-2768`). -/
noncomputable def monomialVar (i j : ℕ) : ℕ :=
  ((monomialVarList (monomialAt i))[j]?).getD 0

theorem monomialVarList_single_one (n : ℕ) :
    monomialVarList (Finsupp.single n 1) = [n] := by
  have hsup : (Finsupp.single n (1 : ℕ)).support = {n} := by
    simp [Finsupp.support_single]
  dsimp only [monomialVarList, monomialVarListAt]
  rw [hsup, Finset.sup_singleton, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    Finsupp.single_eq_same, List.replicate_one]
  have hnil : (List.range n).flatMap (fun v ↦ List.replicate ((Finsupp.single n 1) v) v) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun v hv ↦ ?_
    have hne : n ≠ v := ne_of_gt (List.mem_range.mp hv)
    rw [Finsupp.single_eq_of_ne hne.symm, List.replicate_zero]
  rw [hnil, List.nil_append]

@[simp] theorem monomialVar_monomialIdx_single_one (n : ℕ) :
    monomialVar (monomialIdx (Finsupp.single n 1)) 0 = n := by
  simp [monomialVar, monomialVarList_single_one]

/-- Lift bound index variables `≥ c` by `+ 1` so an external `IndTerm` argument can be placed under
a new binder (`bigSum` / `forallInd`) without bound-variable capture. -/
@[expose] def IndTerm.bvarLift (c : ℕ) : IndTerm → IndTerm
  | .fvar x => .fvar x
  | .bvar j => if j < c then .bvar j else .bvar (j + 1)
  | .app a f sub => .app a f fun r ↦ (sub r).bvarLift c


/-- Constructor equation for `IndTerm.bvarLift` on `.fvar`. -/
theorem IndTerm.bvarLift_fvar (c x : ℕ) : (IndTerm.fvar x).bvarLift c = .fvar x := rfl

/-- Constructor equation for `IndTerm.bvarLift` on `.bvar`. -/
theorem IndTerm.bvarLift_bvar (c j : ℕ) :
    (IndTerm.bvar j).bvarLift c = if j < c then .bvar j else .bvar (j + 1) := rfl

/-- Constructor equation for `IndTerm.bvarLift` on `.app`. -/
theorem IndTerm.bvarLift_app (c a : ℕ) (f : (Fin a → ℕ) → ℕ) (sub : Fin a → IndTerm) :
    (IndTerm.app a f sub).bvarLift c = .app a f fun r ↦ (sub r).bvarLift c := rfl

theorem IndTerm.bvarLift_isLCAt {s : IndTerm} {c di : ℕ} (hs : s.IsLCAt di) :
    (s.bvarLift c).IsLCAt (di + 1) := by
  induction s with
  | fvar _ => trivial
  | bvar j =>
    dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar, IndTerm.isLCAt_app] at hs
    dsimp only [IndTerm.bvarLift]; split_ifs <;> dsimp only [IndTerm.isLCAt_fvar,
      IndTerm.isLCAt_bvar, IndTerm.isLCAt_app] <;> omega
  | app _ _ _ ih => exact fun r ↦ ih r (hs r)

theorem IndTerm.bvarLift_of_isLC {s : IndTerm} (hs : s.IsLC) (c : ℕ) : s.bvarLift c = s := by
  induction s with
  | fvar _ => rfl
  | bvar j => exact False.elim (Nat.not_lt_zero j hs)
  | app _ _ _ ih => simp [IndTerm.bvarLift, fun r ↦ ih r (hs r)]

theorem IndTerm.bvarLift_openInd {s u : IndTerm} (m : ℕ) (hu : u.IsLC) :
    (s.bvarLift 0).openInd (m + 1) u = (s.openInd m u).bvarLift 0 := by
  induction s with
  | fvar _ => rfl
  | bvar j =>
    by_cases hjm : j = m
    · subst hjm; simp [IndTerm.bvarLift, IndTerm.openInd_bvar, IndTerm.bvarLift_of_isLC hu]
    · simp [IndTerm.bvarLift, IndTerm.openInd_bvar, hjm]
  | app _ _ _ ih => simp [IndTerm.bvarLift, IndTerm.openInd_app, ih]

theorem IndTerm.bvarLift_freeIndVars (s : IndTerm) (c : ℕ) :
    (s.bvarLift c).freeIndVars = s.freeIndVars := by
  induction s with
  | fvar _ => rfl
  | bvar _ => dsimp only [IndTerm.bvarLift]; split_ifs <;> rfl
  | app _ _ _ ih => ext v; simp [IndTerm.bvarLift, IndTerm.freeIndVars_app, ih]

theorem evalIndTermAt_bvarLift_zero (α_ind : ℕ → ℕ) (i : ℕ) (bi : List ℕ) (s : IndTerm) :
    evalIndTermAt α_ind (i :: bi) (s.bvarLift 0) = evalIndTermAt α_ind bi s := by
  induction s with
  | fvar _ => rfl
  | bvar j => simp [IndTerm.bvarLift, evalIndTermAt_bvar]
  | app _ _ _ ih => simp [IndTerm.bvarLift, evalIndTermAt_app, ih]

theorem snoc_isLCAt {k di : ℕ} {args : Fin k → IndTerm} {u : IndTerm}
    (hargs : ∀ r, (args r).IsLCAt di) (hu : u.IsLCAt di) :
    ∀ q : Fin (k + 1), (Fin.snoc (α := fun _ ↦ IndTerm) args u q).IsLCAt di :=
  fun q ↦ Fin.lastCases (by simpa using hu) (fun r₀ ↦ by simpa using hargs r₀) q

theorem snoc_eval_eq {k : ℕ} (α_ind : ℕ → ℕ) (args : Fin k → IndTerm) (u : IndTerm) :
    (fun q : Fin (k + 1) ↦ evalIndTermAt α_ind [] (Fin.snoc (α := fun _ ↦ IndTerm) args u q)) =
      Fin.snoc (fun r ↦ evalIndTermAt α_ind [] (args r)) (evalIndTermAt α_ind [] u) := by
  funext q
  refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
  · simp
  · simp

/-! ### 2. Finite Ring Products, $m_i[X]_d$, $P[X]_d$, and Monomial Multiplication (`2770-2805`) -/

/-- Right-associated product of a finite list of `RingTerm R`s. -/
@[expose] def tpcListProd {R : Type*} [One R] : List (RingTerm R) → RingTerm R
  | [] => .one R
  | t :: ts => .mul t (tpcListProd ts)

theorem tpcListProd_isLCAt {R : Type*} [One R] {ts : List (RingTerm R)} {di dr : ℕ}
    (h : ∀ t ∈ ts, t.IsLCAt di dr) : (tpcListProd ts).IsLCAt di dr := by
  induction ts with
  | nil => exact RingTerm.const_isLCAt 1 di dr
  | cons t ts ih =>
    exact ⟨h t List.mem_cons_self, ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)⟩

theorem tpcListProd_openInd {R : Type*} [One R] (ts : List (RingTerm R)) (k : ℕ) (u : IndTerm) :
    (tpcListProd ts).openInd k u = tpcListProd (ts.map (RingTerm.openInd k u)) := by
  induction ts with
  | nil => exact RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) (Nat.zero_le k) u
  | cons t ts ih => simp [tpcListProd, RingTerm.openInd_mul, ih]

theorem tpcListProd_freeRingVars_empty {R : Type*} [One R] {ts : List (RingTerm R)}
    (h : ∀ t ∈ ts, t.freeRingVars = ∅) : (tpcListProd ts).freeRingVars = ∅ := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [tpcListProd, RingTerm.freeRingVars_mul, h t List.mem_cons_self,
      ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)]

section ProductReasoning

variable {R : Type*} [CommRing R]

theorem tpcListProd_append {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {l₁ l₂ : List (RingTerm R)} (hl₁ : ∀ t ∈ l₁, t.IsLC) (hl₂ : ∀ t ∈ l₂, t.IsLC) :
    TPCCtx R Γ (.eqRing (tpcListProd (l₁ ++ l₂)) (.mul (tpcListProd l₁) (tpcListProd l₂))) := by
  induction l₁ with
  | nil => exact tpc_eqRing_symm (tpc_one_mul hΓ (tpcListProd_isLCAt hl₂))
  | cons t l₁ ih =>
    have ht : t.IsLC := hl₁ t List.mem_cons_self
    have hl₁' : ∀ u ∈ l₁, u.IsLC := fun u hu ↦ hl₁ u (List.mem_cons_of_mem _ hu)
    exact tpc_eqRing_trans
      (tpc_congr_mul (tpc_eqRing_refl hΓ ht) (ih hl₁'))
      (tpc_eqRing_symm
        (tpc_mul_assoc hΓ ht (tpcListProd_isLCAt hl₁') (tpcListProd_isLCAt hl₂)))

theorem tpcListProd_congr {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {l₁ l₂ : List (RingTerm R)} (hlen : l₁.length = l₂.length)
    (hpt : ∀ r : Fin l₁.length, TPCCtx R Γ (.eqRing l₁[r.val] l₂[r.val])) :
    TPCCtx R Γ (.eqRing (tpcListProd l₁) (tpcListProd l₂)) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact tpc_eqRing_refl hΓ (RingTerm.one_isLC R)
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      have h0 := hpt ⟨0, Nat.zero_lt_succ _⟩
      have hrest := ih (Nat.succ.inj hlen) fun r ↦ hpt ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
      exact tpc_congr_mul h0 hrest

theorem tpcListProd_perm {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {l₁ l₂ : List (RingTerm R)} (hp : l₁.Perm l₂) (hl₁ : ∀ t ∈ l₁, t.IsLC) :
    TPCCtx R Γ (.eqRing (tpcListProd l₁) (tpcListProd l₂)) := by
  induction hp with
  | nil => exact tpc_eqRing_refl hΓ (RingTerm.one_isLC R)
  | cons x _ ih =>
    exact tpc_congr_mul (tpc_eqRing_refl hΓ (hl₁ x List.mem_cons_self))
      (ih fun u hu ↦ hl₁ u (List.mem_cons_of_mem _ hu))
  | swap x y l =>
    have hy : y.IsLC := hl₁ y List.mem_cons_self
    have hx : x.IsLC := hl₁ x (List.mem_cons_of_mem _ List.mem_cons_self)
    have hP : (tpcListProd l).IsLC := tpcListProd_isLCAt fun u hu ↦
      hl₁ u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
    exact tpc_eqRing_trans (tpc_eqRing_symm (tpc_mul_assoc hΓ hy hx hP))
      (tpc_eqRing_trans (tpc_congr_mul (tpc_mul_comm hΓ hy hx) (tpc_eqRing_refl hΓ hP))
        (tpc_mul_assoc hΓ hx hy hP))
  | trans hp₁ _ ih₁ ih₂ =>
    exact tpc_eqRing_trans (ih₁ hl₁) (ih₂ fun u hu ↦ hl₁ u (hp₁.symm.subset hu))

end ProductReasoning

private theorem perm_of_finPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (List.ofFn σ).Perm (List.finRange n) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr σ.injective)
    (List.nodup_finRange n)).mpr fun x ↦ ?_
  simp only [List.mem_ofFn, List.mem_finRange, iff_true]
  exact ⟨σ.symm x, σ.apply_symm_apply x⟩

private theorem listPerm_exists_finPerm {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ (hlen : l₁.length = l₂.length) (σ : Equiv.Perm (Fin l₁.length)),
      ∀ r : Fin l₁.length, l₁[r.val] = l₂[(σ r).val] := by
  induction hp with
  | nil => exact ⟨rfl, 1, fun r ↦ Fin.elim0 r⟩
  | cons x _ ih =>
    obtain ⟨hlen, σ, hσ⟩ := ih
    let σ' : Equiv.Perm (Fin (_ + 1)) :=
      { toFun := Fin.cases 0 (fun r ↦ (σ r).succ)
        invFun := Fin.cases 0 (fun r ↦ (σ.symm r).succ)
        left_inv := fun r ↦ Fin.cases rfl (fun j ↦ by simp) r
        right_inv := fun r ↦ Fin.cases rfl (fun j ↦ by simp) r }
    refine ⟨congrArg (· + 1) hlen, σ', fun r ↦ ?_⟩
    refine Fin.cases rfl (fun j ↦ ?_) r
    exact hσ j
  | swap x y l =>
    let σ' : Equiv.Perm (Fin (l.length + 2)) :=
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    refine ⟨rfl, σ', fun r ↦ ?_⟩
    rcases r with ⟨_ | _ | n, hr⟩
    · simp [σ']
    · simp [σ']
    · have hne0 : (⟨n + 2, hr⟩ : Fin (l.length + 2)) ≠ ⟨0, by omega⟩ := fun h ↦ by cases h
      have hne1 : (⟨n + 2, hr⟩ : Fin (l.length + 2)) ≠ ⟨1, by omega⟩ := fun h ↦ by cases h
      have hsw : σ' ⟨n + 2, hr⟩ = ⟨n + 2, hr⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      simp only [hsw]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨hlen₁, σ₁, hσ₁⟩ := ih₁
    obtain ⟨hlen₂, σ₂, hσ₂⟩ := ih₂
    let eCast : Fin _ ≃ Fin _ := finCongr hlen₁
    refine ⟨hlen₁.trans hlen₂, σ₁.trans (eCast.trans (σ₂.trans eCast.symm)), fun r ↦ ?_⟩
    exact (hσ₁ r).trans (hσ₂ (eCast (σ₁ r)))

/-- Single slot factor $1 + \delta_{j < D(s_i)} \cdot (X(\nu(s_i, j)) - 1)$ in $m_{s_i}[X]_d$
(`BA-SoS-full-version.tex:2772`, $0$-indexed $0 \le j < d$). -/
@[expose] noncomputable def monomialSlotFactor (R : Type*) [Zero R] [One R] (j : ℕ)
    (s_i : IndTerm) : RingTerm R :=
  .add (.one R)
    (.mul
      (.app 1 (fun v ↦ if j < monomialDeg (v 0) then (1 : R) else 0) (fun _ ↦ s_i))
      (.sub (.oracle (.app 1 (fun v ↦ monomialVar (v 0) j) (fun _ ↦ s_i))) (.one R)))

/-- First-order monomial evaluation term $m_{s_i}[X]_d$ (`BA-SoS-full-version.tex:2772`). -/
@[expose] noncomputable def monomialEvalTerm (R : Type*) [Zero R] [One R] (d : ℕ)
    (s_i : IndTerm) : RingTerm R :=
  tpcListProd ((List.range d).map fun j ↦ monomialSlotFactor R j s_i)

theorem monomialSlotFactor_isLCAt {R : Type*} [Zero R] [One R] (j : ℕ) {s_i : IndTerm} {di dr : ℕ}
    (hs : s_i.IsLCAt di) : (monomialSlotFactor R j s_i).IsLCAt di dr :=
  ⟨RingTerm.const_isLCAt 1 di dr,
    ⟨fun _ ↦ hs, ⟨fun _ ↦ hs, RingTerm.const_isLCAt 1 di dr⟩⟩⟩

theorem monomialEvalTerm_isLCAt {R : Type*} [Zero R] [One R] (d : ℕ) {s_i : IndTerm} {di dr : ℕ}
    (hs : s_i.IsLCAt di) : (monomialEvalTerm R d s_i).IsLCAt di dr :=
  tpcListProd_isLCAt fun t ht ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact monomialSlotFactor_isLCAt j hs

theorem monomialSlotFactor_openInd {R : Type*} [Zero R] [One R] (j k : ℕ) (u s_i : IndTerm) :
    (monomialSlotFactor R j s_i).openInd k u = monomialSlotFactor R j (s_i.openInd k u) := by
  simp [monomialSlotFactor, RingTerm.sub_eq_add_neg, RingTerm.openInd_oracle,
    RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
    IndTerm.openInd_app, RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) (Nat.zero_le k) u]

theorem monomialEvalTerm_openInd {R : Type*} [Zero R] [One R] (d k : ℕ) (u s_i : IndTerm) :
    (monomialEvalTerm R d s_i).openInd k u = monomialEvalTerm R d (s_i.openInd k u) := by
  rw [monomialEvalTerm, tpcListProd_openInd, List.map_map]
  congr 1; exact List.map_congr_left fun j _ ↦ monomialSlotFactor_openInd j k u s_i

theorem monomialEvalTerm_freeRingVars {R : Type*} [Zero R] [One R] (d : ℕ) (s_i : IndTerm) :
    (monomialEvalTerm R d s_i).freeRingVars = ∅ :=
  tpcListProd_freeRingVars_empty fun t ht ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    rfl

theorem monomialEvalTerm_freeIndVars_subset {R : Type*} [Zero R] [One R] (d : ℕ) (s_i : IndTerm) :
    (monomialEvalTerm R d s_i).freeIndVars ⊆ s_i.freeIndVars := by
  have hslot : ∀ j, (monomialSlotFactor R j s_i).freeIndVars ⊆ s_i.freeIndVars := fun j v hv ↦ by
    simp only [monomialSlotFactor, RingTerm.sub_eq_add_neg, RingTerm.freeIndVars_oracle,
      RingTerm.freeIndVars_app, RingTerm.freeIndVars_add, RingTerm.freeIndVars_neg,
      RingTerm.freeIndVars_mul, IndTerm.freeIndVars_app, freeIndVars_ringOne,
      Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hv
    rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  have hlist : ∀ l : List (RingTerm R), (∀ t ∈ l, t.freeIndVars ⊆ s_i.freeIndVars) →
      (tpcListProd l).freeIndVars ⊆ s_i.freeIndVars := by
    intro l; induction l with
    | nil => simp [tpcListProd]
    | cons t l ihl =>
      intro hl v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact hl t List.mem_cons_self h1
      · exact ihl (fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)) h2
  exact hlist _ fun t ht ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact hslot j

/-- Bound $M(P) \in \mathbb{N}$ exceeding all monomial indices in the support of $P$. -/
noncomputable def polyIdxBound {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) : ℕ :=
  p.support.sup fun m ↦ monomialIdx m + 1

theorem coeff_monomialAt_eq_zero_of_ge_bound {R : Type*} [CommSemiring R]
    (p : MvPolynomial ℕ R) {i : ℕ} (hi : polyIdxBound p ≤ i) :
    p.coeff (monomialAt i) = 0 := by
  refine Finsupp.notMem_support_iff.mp fun hm ↦ ?_
  have hle : monomialIdx (monomialAt i) + 1 ≤ polyIdxBound p :=
    Finset.le_sup (f := fun m ↦ monomialIdx m + 1) hm
  rw [monomialIdx_monomialAt] at hle
  omega

theorem coeff_monomialAt_eq_zero_of_gt_deg {R : Type*} [CommSemiring R]
    {p : MvPolynomial ℕ R} {d i : ℕ} (hp : p.totalDegree ≤ d) (hi : d < monomialDeg i) :
    p.coeff (monomialAt i) = 0 := by
  refine Finsupp.notMem_support_iff.mp fun hm ↦ ?_
  have hle : monomialDeg i ≤ d := (le_totalDegree hm).trans hp
  omega

/-- First-order polynomial evaluation term $P[X]_d := \sum_{i < M(\bar{n})} a_P(\bar{n}, i) \cdot
m_i[X]_d$ (`BA-SoS-full-version.tex:2779`), lifting `args` by `bvarLift 0` inside the sum body so
`args` may freely contain outer bound variables. -/
@[expose] noncomputable def polyEvalTerm {R : Type*} [Zero R] [One R] {k : ℕ} (d : ℕ)
    (MP : (Fin k → ℕ) → ℕ) (aP : (Fin k → ℕ) → ℕ → R) (args : Fin k → IndTerm) :
    RingTerm R :=
  .bigSum 0 (.app k MP args)
    (.mul
      (.app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k)))
        (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
      (monomialEvalTerm R d (.bvar 0)))

/-- Specialization of `polyEvalTerm` to a family `P : (Fin k → ℕ) → MvPolynomial ℕ R`. -/
@[expose] noncomputable def polyFamilyEvalTerm {R : Type*} [CommSemiring R] {k : ℕ} (d : ℕ)
    (P : (Fin k → ℕ) → MvPolynomial ℕ R) (args : Fin k → IndTerm) : RingTerm R :=
  polyEvalTerm d (fun v ↦ polyIdxBound (P v)) (fun v i ↦ (P v).coeff (monomialAt i)) args

theorem polyEvalTerm_isLCAt {R : Type*} [Zero R] [One R] {k di : ℕ} (d : ℕ)
    (MP : (Fin k → ℕ) → ℕ) (aP : (Fin k → ℕ) → ℕ → R) {args : Fin k → IndTerm}
    (hargs : ∀ r, (args r).IsLCAt di) :
    (polyEvalTerm d MP aP args).IsLCAt di 0 :=
  ⟨hargs, ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) (Nat.zero_lt_succ di),
    monomialEvalTerm_isLCAt d (Nat.zero_lt_succ di)⟩⟩

theorem polyEvalTerm_openInd {R : Type*} [Zero R] [One R] {k : ℕ} (d m : ℕ)
    (MP : (Fin k → ℕ) → ℕ) (aP : (Fin k → ℕ) → ℕ → R) (args : Fin k → IndTerm)
    {u : IndTerm} (hu : u.IsLC) :
    (polyEvalTerm d MP aP args).openInd m u =
      polyEvalTerm d MP aP (fun r ↦ (args r).openInd m u) := by
  dsimp only [polyEvalTerm, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
    RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg,
    RingTerm.openInd_mul, RingTerm.openInd_bigSum]
  rw [monomialEvalTerm_openInd]
  simp only [IndTerm.openInd_bvar, IndTerm.openInd_app, Nat.zero_ne_add_one, ↓reduceIte]
  congr 1; congr 1; congr 1; funext j
  refine Fin.lastCases ?_ (fun r₀ ↦ ?_) j
  · simp [IndTerm.openInd_bvar]
  · simp [IndTerm.bvarLift_openInd m hu]

theorem polyFamilyEvalTerm_openInd {R : Type*} [CommSemiring R] {k : ℕ} (d m : ℕ)
    (P : (Fin k → ℕ) → MvPolynomial ℕ R) (args : Fin k → IndTerm)
    {u : IndTerm} (hu : u.IsLC) :
    (polyFamilyEvalTerm d P args).openInd m u =
      polyFamilyEvalTerm d P (fun r ↦ (args r).openInd m u) :=
  polyEvalTerm_openInd d m _ _ args hu

theorem polyEvalTerm_freeRingVars {R : Type*} [Zero R] [One R] {k : ℕ} (d : ℕ)
    (MP : (Fin k → ℕ) → ℕ) (aP : (Fin k → ℕ) → ℕ → R) (args : Fin k → IndTerm) :
    (polyEvalTerm d MP aP args).freeRingVars = ∅ := by
  simp [polyEvalTerm, RingTerm.freeRingVars_app, RingTerm.freeRingVars_mul,
    RingTerm.freeRingVars_bigSum, monomialEvalTerm_freeRingVars]

theorem polyEvalTerm_freeIndVars_subset {R : Type*} [Zero R] [One R] {k : ℕ} (d : ℕ)
    (MP : (Fin k → ℕ) → ℕ) (aP : (Fin k → ℕ) → ℕ → R) (args : Fin k → IndTerm) :
    (polyEvalTerm d MP aP args).freeIndVars ⊆ Finset.univ.biUnion fun r ↦ (args r).freeIndVars := by
  intro v hv
  simp only [polyEvalTerm, RingTerm.freeIndVars_app, RingTerm.freeIndVars_mul,
    RingTerm.freeIndVars_bigSum, IndTerm.freeIndVars_app, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨r, hr⟩ | (⟨j, hj⟩ | hm)
  · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩
  · revert hj
    refine Fin.lastCases ?_ (fun r₀ ↦ ?_) j
    · simp [IndTerm.freeIndVars_bvar]
    · intro hj
      simp only [Fin.snoc_castSucc, IndTerm.bvarLift_freeIndVars] at hj
      exact Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_univ r₀, hj⟩
  · have hb := monomialEvalTerm_freeIndVars_subset d (.bvar 0) hm
    simp [IndTerm.freeIndVars_bvar] at hb

section MonomialMultiplication

variable {R : Type*} [CommRing R]

private def slotOptList (d : ℕ) (m : ℕ →₀ ℕ) : List (Option ℕ) :=
  (monomialVarList m).map Option.some ++ List.replicate (d - m.degree) Option.none

private theorem slotOptList_length {d : ℕ} {m : ℕ →₀ ℕ} (hd : m.degree ≤ d) :
    (slotOptList d m).length = d := by
  simp only [slotOptList, List.length_append, List.length_map, monomialVarList_length,
    List.length_replicate]
  omega

private theorem slotOptList_getElem {d : ℕ} {m : ℕ →₀ ℕ} (hd : m.degree ≤ d)
    (j : Fin d) :
    (slotOptList d m)[j.val]'(by rw [slotOptList_length hd]; exact j.isLt) =
      if j.val < m.degree then Option.some (((monomialVarList m)[j.val]?).getD 0)
      else Option.none := by
  have heq : (slotOptList d m)[j.val]'(by rw [slotOptList_length hd]; exact j.isLt) =
      ((monomialVarList m).map Option.some ++
        List.replicate (d - m.degree) Option.none)[j.val]'(by
          simp only [List.length_append, List.length_map, monomialVarList_length,
            List.length_replicate]
          have := j.isLt; omega) := rfl
  rw [heq]
  by_cases hj : j.val < m.degree
  · have hlen : j.val < ((monomialVarList m).map Option.some).length := by
      simp [monomialVarList_length, hj]
    rw [List.getElem_append_left hlen, List.getElem_map, ite_eq_left hj]
    have hj' : j.val < (monomialVarList m).length := by rw [monomialVarList_length]; exact hj
    rw [List.getElem?_eq_getElem hj']
    rfl
  · have hge : ((monomialVarList m).map Option.some).length ≤ j.val := by
      simp only [List.length_map, monomialVarList_length]; omega
    rw [List.getElem_append_right hge, List.getElem_replicate, ite_eq_right hj]

private theorem slotOptList_append_perm {d e : ℕ} {m₁ m₂ : ℕ →₀ ℕ}
    (hd₁ : m₁.degree ≤ d) (hd₂ : m₂.degree ≤ e) :
    (slotOptList d m₁ ++ slotOptList e m₂).Perm (slotOptList (d + e) (m₁ + m₂)) := by
  dsimp only [slotOptList]
  let L₁ := (monomialVarList m₁).map Option.some
  let N₁ := List.replicate (d - m₁.degree) (Option.none : Option ℕ)
  let L₂ := (monomialVarList m₂).map Option.some
  let N₂ := List.replicate (e - m₂.degree) (Option.none : Option ℕ)
  have p1 : ((L₁ ++ N₁) ++ (L₂ ++ N₂)).Perm ((L₁ ++ L₂) ++ (N₁ ++ N₂)) := by
    rw [List.append_assoc L₁ N₁ (L₂ ++ N₂), ← List.append_assoc N₁ L₂ N₂,
      List.append_assoc L₁ L₂ (N₁ ++ N₂), ← List.append_assoc L₂ N₁ N₂]
    exact List.Perm.rfl.append (List.perm_append_comm.append List.Perm.rfl)
  have hrep : N₁ ++ N₂ =
      List.replicate ((d + e) - (m₁ + m₂).degree) (Option.none : Option ℕ) := by
    dsimp only [N₁, N₂]
    rw [← List.replicate_add, map_add]
    congr 1; omega
  have p2 : (L₁ ++ L₂).Perm ((monomialVarList (m₁ + m₂)).map Option.some) := by
    dsimp only [L₁, L₂]
    rw [← List.map_append]
    exact (monomialVarList_add_perm m₁ m₂).symm.map Option.some
  exact p1.trans (hrep ▸ p2.append List.Perm.rfl)

theorem monomialSlotFactor_eq_oracle_of_lt {Γ : List (Formula R)}
    {j : ℕ} {s_i : IndTerm} (hs : s_i.IsLC)
    (hlt : TPCCtx R Γ
      (.ltInd (.const j) (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i)))) :
    TPCCtx R Γ
      (.eqRing (monomialSlotFactor R j s_i)
        (.oracle (.app 1 (fun v ↦ monomialVar (v 0) j) (fun _ ↦ s_i)))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hlt.1
  let cTerm : RingTerm R :=
    .app 1 (fun v ↦ if j < monomialDeg (v 0) then (1 : R) else 0) (fun _ ↦ s_i)
  let xTerm : RingTerm R := .oracle (.app 1 (fun v ↦ monomialVar (v 0) j) (fun _ ↦ s_i))
  have hc_lc : cTerm.IsLC := fun _ ↦ hs
  have hx_lc : xTerm.IsLC := fun _ ↦ hs
  have h1 : (RingTerm.one R).IsLC := RingTerm.one_isLC R
  have hc1_imp : TPCCtx R Γ
      ((Formula.ltInd (.const j) (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i))).imp
        (.eqRing cTerm (.one R))) := by
    refine tpcCtx_of_pureIndex_valid hΓ ⟨hlt.2.1, ⟨hc_lc, h1⟩⟩ rfl rfl fun A α ↦ ?_
    simp only [Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app, cTerm,
      RingTerm.one_eq_const, RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
      satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
      satisfiesAlgAt_or, evalAlgRingAt_app, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
      one_ne_zero, ↓reduceIte]
    by_cases h : j < monomialDeg (evalIndTermAt α.ind [] s_i)
    · right; simp [h]
    · left; rw [ite_eq_right h]; exact Nat.zero_ne_one
  have hc1 := CtxNoRingQ.mp hAx hc1_imp hlt
  have s1 : TPCCtx R Γ
      (.eqRing (monomialSlotFactor R j s_i) (.add (.one R) (.sub xTerm (.one R)))) :=
    tpc_congr_add (tpc_eqRing_refl hΓ h1)
      (tpc_eqRing_trans (tpc_congr_mul hc1 (tpc_eqRing_refl hΓ (t := .sub xTerm (.one R))
          ⟨hx_lc, h1⟩))
        (tpc_one_mul hΓ (a := .sub xTerm (.one R)) ⟨hx_lc, h1⟩))
  have s2 : TPCCtx R Γ (.eqRing (.add (.one R) (.sub xTerm (.one R))) xTerm) :=
    tpc_eqRing_trans (tpc_add_comm hΓ h1 (b := .sub xTerm (.one R)) ⟨hx_lc, h1⟩)
      (tpc_eqRing_trans (tpc_add_assoc hΓ hx_lc (b := .neg (.one R)) h1 h1)
        (tpc_eqRing_trans (tpc_congr_add (tpc_eqRing_refl hΓ hx_lc) (tpc_neg_add hΓ h1))
          (tpc_add_zero hΓ hx_lc)))
  exact tpc_eqRing_trans s1 s2

theorem monomialSlotFactor_eq_one_of_not_lt {Γ : List (Formula R)}
    {j : ℕ} {s_i : IndTerm} (hs : s_i.IsLC)
    (hnlt : TPCCtx R Γ
      ((Formula.ltInd (.const j) (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i))).not)) :
    TPCCtx R Γ (.eqRing (monomialSlotFactor R j s_i) (.one R)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hnlt.1
  let cTerm : RingTerm R :=
    .app 1 (fun v ↦ if j < monomialDeg (v 0) then (1 : R) else 0) (fun _ ↦ s_i)
  let xTerm : RingTerm R := .oracle (.app 1 (fun v ↦ monomialVar (v 0) j) (fun _ ↦ s_i))
  have hc_lc : cTerm.IsLC := fun _ ↦ hs
  have hx_lc : xTerm.IsLC := fun _ ↦ hs
  have h1 : (RingTerm.one R).IsLC := RingTerm.one_isLC R
  have hc0_imp : TPCCtx R Γ
      (((Formula.ltInd (.const j) (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i))).not).imp
        (.eqRing cTerm (.zero R))) := by
    refine tpcCtx_of_pureIndex_valid hΓ ⟨hnlt.2.1, ⟨hc_lc, RingTerm.zero_isLC R⟩⟩
      rfl rfl fun A α ↦ ?_
    simp only [Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app, cTerm,
      RingTerm.zero_eq_const, RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
      satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
      satisfiesAlgAt_or, evalAlgRingAt_app, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
      one_ne_zero, ↓reduceIte]
    by_cases h : j < monomialDeg (evalIndTermAt α.ind [] s_i)
    · left; simp [h]
    · right; simp [h]
  have hc0 := CtxNoRingQ.mp hAx hc0_imp hnlt
  exact tpc_eqRing_trans
    (tpc_congr_add (tpc_eqRing_refl hΓ h1)
      (tpc_eqRing_trans (tpc_congr_mul hc0 (tpc_eqRing_refl hΓ (t := .sub xTerm (.one R))
          ⟨hx_lc, h1⟩))
        (tpc_zero_mul hΓ (a := .sub xTerm (.one R)) ⟨hx_lc, h1⟩)))
    (tpc_add_zero hΓ h1)

/-- Degree-padding invariance of $m_{s_i}[X]_d$: if $D(s_i) \le d$ and $d \le e$, then
$m_{s_i}[X]_d = m_{s_i}[X]_e$ in `TPCCtx R`. -/
theorem monomialEval_pad_ctx {Γ : List (Formula R)} {d e : ℕ} {s_i : IndTerm}
    (hs : s_i.IsLC) (hde : d ≤ e)
    (hdeg : TPCCtx R Γ (.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i)) (.const d))) :
    TPCCtx R Γ (.eqRing (monomialEvalTerm R d s_i) (monomialEvalTerm R e s_i)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hdeg.1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  have hsplit : (List.range (d + k)).map (fun j ↦ monomialSlotFactor R j s_i) =
      ((List.range d).map fun j ↦ monomialSlotFactor R j s_i) ++
        ((List.range k).map fun t ↦ monomialSlotFactor R (d + t) s_i) := by
    rw [List.range_add, List.map_append, List.map_map]; rfl
  dsimp only [monomialEvalTerm]
  rw [hsplit]
  have hl₁ : ∀ t ∈ (List.range d).map (fun j ↦ monomialSlotFactor R j s_i), t.IsLC := fun t ht ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht; exact monomialSlotFactor_isLCAt j hs
  have hl₂ : ∀ t ∈ (List.range k).map (fun r ↦ monomialSlotFactor R (d + r) s_i), t.IsLC :=
    fun t ht ↦ by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht; exact monomialSlotFactor_isLCAt (d + r) hs
  have htail_one : TPCCtx R Γ
      (.eqRing (tpcListProd ((List.range k).map fun r ↦ monomialSlotFactor R (d + r) s_i))
        (.one R)) := by
    have hrec : ∀ m : ℕ,
        TPCCtx R Γ
          (.eqRing (tpcListProd ((List.range m).map fun r ↦ monomialSlotFactor R (d + r) s_i))
            (.one R)) := by
      intro m; induction m with
      | zero => exact tpc_eqRing_refl hΓ (RingTerm.one_isLC R)
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton]
        have hm₁ : ∀ t ∈ (List.range m).map (fun r ↦ monomialSlotFactor R (d + r) s_i), t.IsLC :=
          fun t ht ↦ by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht; exact monomialSlotFactor_isLCAt (d + r) hs
        have hm₂ : ∀ t ∈ [monomialSlotFactor R (d + m) s_i], t.IsLC :=
          List.forall_mem_singleton.mpr (monomialSlotFactor_isLCAt (d + m) hs)
        have hnlt_imp : TPCCtx R Γ
            ((Formula.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i)) (.const d)).imp
              ((Formula.ltInd (.const (d + m))
                (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i))).not)) := by
          refine tpcCtx_of_pureIndex_valid hΓ
            ⟨hdeg.2.1, Formula.ltInd_isLC (R := R) (IndTerm.const_isLC _) (fun _ ↦ hs)⟩
            rfl rfl fun A α ↦ ?_
          simp only [Formula.imp_eq_not_or, Formula.leInd_eq_ltInd_succ,
            Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one,
            IndTerm.add_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
            IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
            satisfiesAlgAt_eqInd, satisfiesAlgAt_not, satisfiesAlgAt_or, evalIndTermAt_app,
            Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
          by_cases hD : monomialDeg (evalIndTermAt α.ind [] s_i) < d + 1
          · right; have hge : ¬ (d + m < monomialDeg (evalIndTermAt α.ind [] s_i)) := by omega
            rw [ite_eq_right hge]; exact Nat.zero_ne_one
          · left; rw [ite_eq_right hD]; exact Nat.zero_ne_one
        have hlast_one : TPCCtx R Γ
            (.eqRing (tpcListProd [monomialSlotFactor R (d + m) s_i]) (.one R)) :=
          tpc_eqRing_trans
            (tpc_mul_one hΓ (monomialSlotFactor_isLCAt (d + m) hs))
            (monomialSlotFactor_eq_one_of_not_lt hs (CtxNoRingQ.mp hAx hnlt_imp hdeg))
        exact tpc_eqRing_trans (tpcListProd_append hΓ hm₁ hm₂)
          (tpc_eqRing_trans (tpc_congr_mul ih hlast_one) (tpc_one_mul hΓ (RingTerm.one_isLC R)))
    exact hrec k
  exact tpc_eqRing_symm
    (tpc_eqRing_trans (tpcListProd_append hΓ hl₁ hl₂)
      (tpc_eqRing_trans (tpc_congr_mul (tpc_eqRing_refl hΓ (tpcListProd_isLCAt hl₁)) htail_one)
        (tpc_mul_one hΓ (tpcListProd_isLCAt hl₁))))

/-- **Section 7 Monomial Multiplication Identity** (`BA-SoS-full-version.tex:2800-2804`):
if $D(s_i) \le d$ and $D(s_j) \le e$, then $\mathsf{TPC}_{\mathcal{R}}$ proves
$m_{s_i}[X]_d \cdot m_{s_j}[X]_e = m_{\odot(s_i, s_j)}[X]_{d + e}$. -/
theorem monomialEval_mul_provable {Γ : List (Formula R)} (d e : ℕ) {s_i s_j : IndTerm}
    (hi : s_i.IsLC) (hj : s_j.IsLC)
    (hdi : TPCCtx R Γ (.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i)) (.const d)))
    (hdj : TPCCtx R Γ (.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_j)) (.const e))) :
    TPCCtx R Γ
      (.eqRing (.mul (monomialEvalTerm R d s_i) (monomialEvalTerm R e s_j))
        (monomialEvalTerm R (d + e) (.binApp monomialMulIdx s_i s_j))) := by
  classical
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hdi.1
  let s_k : IndTerm := .binApp monomialMulIdx s_i s_j
  have hk : s_k.IsLC := IndTerm.binApp_isLC _ hi hj
  let ijActF (r : Fin (d + e)) : Formula R :=
    if r.val < d then
      .ltInd (.const r.val) (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i))
    else
      .ltInd (.const (r.val - d)) (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_j))
  let ijVarT (r : Fin (d + e)) : IndTerm :=
    if r.val < d then
      .app 1 (fun v ↦ monomialVar (v 0) r.val) (fun _ ↦ s_i)
    else
      .app 1 (fun v ↦ monomialVar (v 0) (r.val - d)) (fun _ ↦ s_j)
  let ijSlot (r : Fin (d + e)) : RingTerm R :=
    if r.val < d then monomialSlotFactor R r.val s_i else monomialSlotFactor R (r.val - d) s_j
  let kActF (r : Fin (d + e)) : Formula R :=
    .ltInd (.const r.val) (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_k))
  let kVarT (r : Fin (d + e)) : IndTerm :=
    .app 1 (fun v ↦ monomialVar (v 0) r.val) (fun _ ↦ s_k)
  let kSlot (r : Fin (d + e)) : RingTerm R := monomialSlotFactor R r.val s_k
  have hijAct_lc : ∀ r, (ijActF r).IsLC := fun r ↦ by
    dsimp only [ijActF]
    split_ifs
    · exact Formula.ltInd_isLC (IndTerm.const_isLC _) (fun _ ↦ hi)
    · exact Formula.ltInd_isLC (IndTerm.const_isLC _) (fun _ ↦ hj)
  have hijVar_lc : ∀ r, (ijVarT r).IsLC := fun r ↦ by
    dsimp only [ijVarT]; split_ifs <;> intro _ <;> assumption
  have hijSlot_lc : ∀ r, (ijSlot r).IsLC := fun r ↦ by
    dsimp only [ijSlot]
    split_ifs
    · exact monomialSlotFactor_isLCAt _ hi
    · exact monomialSlotFactor_isLCAt _ hj
  have hkAct_lc : ∀ r, (kActF r).IsLC := fun _ ↦
    Formula.ltInd_isLC (IndTerm.const_isLC _) (fun _ ↦ hk)
  have hkVar_lc : ∀ r, (kVarT r).IsLC := fun _ _ ↦ hk
  have hkSlot_lc : ∀ r, (kSlot r).IsLC := fun _ ↦ monomialSlotFactor_isLCAt _ hk
  let pairMatch (σ : Equiv.Perm (Fin (d + e))) (r : Fin (d + e)) : Formula R :=
    (((ijActF r).not).and ((kActF (σ r)).not)).or
      (((ijActF r).and (kActF (σ r))).and (.eqInd (ijVarT r) (kVarT (σ r))))
  let permMatch (σ : Equiv.Perm (Fin (d + e))) : Formula R :=
    conjList R ((List.finRange (d + e)).map (pairMatch σ))
  have hpm_lc : ∀ σ r, (pairMatch σ r).IsLC := fun σ r ↦
    ⟨⟨hijAct_lc r, hkAct_lc (σ r)⟩,
      ⟨⟨hijAct_lc r, hkAct_lc (σ r)⟩, ⟨hijVar_lc r, hkVar_lc (σ r)⟩⟩⟩
  have hperm_lc : ∀ σ, (permMatch σ).IsLC := fun σ ↦
    conjList_isLCAt fun φ hφ ↦ by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hφ; exact hpm_lc σ r
  have hpure_pm : ∀ σ r, (pairMatch σ r).isPureIndex = true := fun σ r ↦ by
    have hp_ij : (ijActF r).isPureIndex = true := by
      dsimp only [ijActF]; split_ifs <;> rfl
    simp [pairMatch, kActF, Formula.ltInd_eq_eqInd, Formula.isPureIndex_eqInd,
      Formula.isPureIndex_not, Formula.isPureIndex_or, Formula.isPureIndex_and, hp_ij]
  have hfr_pm : ∀ σ r, (pairMatch σ r).freeRingVars = ∅ := fun σ r ↦ by
    have hf_ij : (ijActF r).freeRingVars = ∅ := by
      dsimp only [ijActF]; split_ifs <;> rfl
    simp [pairMatch, kActF, Formula.ltInd_eq_eqInd, Formula.freeRingVars_eqInd,
      Formula.freeRingVars_not, Formula.freeRingVars_or, Formula.freeRingVars_and, hf_ij]
  let perms : List (Equiv.Perm (Fin (d + e))) :=
    (Finset.univ : Finset (Equiv.Perm (Fin (d + e)))).toList
  have hdisj_lc : (disjList R (perms.map permMatch)).IsLC :=
    disjList_isLCAt fun φ hφ ↦ by
      obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hφ; exact hperm_lc σ
  have hdisj_pure : (disjList R (perms.map permMatch)).isPureIndex = true := by
    have hconj_pure : ∀ (σ : Equiv.Perm (Fin (d + e))) (l : List (Fin (d + e))),
        (conjList R (l.map (pairMatch σ))).isPureIndex = true := fun σ l ↦ by
      induction l with
      | nil => rfl
      | cons r l ihl => simp [conjList_cons, Formula.isPureIndex_and, hpure_pm σ r, ihl]
    have hrec : ∀ ps : List (Equiv.Perm (Fin (d + e))),
        (disjList R (ps.map permMatch)).isPureIndex = true := fun ps ↦ by
      induction ps with
      | nil => rfl
      | cons σ ps ih => simp [disjList_cons, Formula.isPureIndex_or, permMatch, hconj_pure σ,
        ih]
    exact hrec perms
  have hdisj_fr : (disjList R (perms.map permMatch)).freeRingVars = ∅ := by
    have hconj_fr : ∀ (σ : Equiv.Perm (Fin (d + e))) (l : List (Fin (d + e))),
        (conjList R (l.map (pairMatch σ))).freeRingVars = ∅ := fun σ l ↦ by
      induction l with
      | nil => rfl
      | cons r l ihl => simp [conjList_cons, Formula.freeRingVars_and, hfr_pm σ r, ihl]
    have hrec : ∀ ps : List (Equiv.Perm (Fin (d + e))),
        (disjList R (ps.map permMatch)).freeRingVars = ∅ := fun ps ↦ by
      induction ps with
      | nil => rfl
      | cons σ ps ih => simp [disjList_cons, Formula.freeRingVars_or, permMatch, hconj_fr σ,
        ih]
    exact hrec perms
  have hdisj_imp : TPCCtx R Γ
      (((Formula.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_i)) (.const d)).and
        (.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ s_j)) (.const e))).imp
        (disjList R (perms.map permMatch))) := by
    refine tpcCtx_of_pureIndex_valid hΓ ⟨⟨hdi.2.1, hdj.2.1⟩, hdisj_lc⟩
      (by simp [Formula.imp_eq_not_or, Formula.isPureIndex_eqInd, Formula.isPureIndex_not,
        Formula.isPureIndex_or, Formula.isPureIndex_and, Formula.leInd_eq_ltInd_succ,
        Formula.ltInd_eq_eqInd, hdisj_pure])
      (by simp [Formula.imp_eq_not_or, Formula.freeRingVars_eqInd, Formula.freeRingVars_not,
        Formula.freeRingVars_or, Formula.freeRingVars_and, Formula.leInd_eq_ltInd_succ,
        Formula.ltInd_eq_eqInd, hdisj_fr])
      fun A α ↦ ?_
    change (¬ (SatisfiesAlgAt A α [] [] _ ∧ SatisfiesAlgAt A α [] [] _)) ∨
      SatisfiesStd A α (disjList R (perms.map permMatch))
    let vi := evalIndTermAt α.ind [] s_i
    let vj := evalIndTermAt α.ind [] s_j
    by_cases hbounds : monomialDeg vi ≤ d ∧ monomialDeg vj ≤ e
    · right
      have hvk : evalIndTermAt α.ind [] s_k = monomialMulIdx vi vj := by
        simp [s_k, IndTerm.binApp_eq_app, evalIndTermAt_app, one_ne_zero, vi, vj]
      have hd₁ : (monomialAt vi).degree ≤ d := hbounds.1
      have hd₂ : (monomialAt vj).degree ≤ e := hbounds.2
      have hdk : (monomialAt (monomialMulIdx vi vj)).degree ≤ d + e := by
        rw [monomialAt_mulIdx, map_add]; omega
      have hperm := slotOptList_append_perm hd₁ hd₂
      obtain ⟨_, σ₀, hσ₀⟩ := listPerm_exists_finPerm hperm
      have hlen_L : (slotOptList d (monomialAt vi) ++ slotOptList e (monomialAt vj)).length =
          d + e := by
        rw [List.length_append, slotOptList_length hd₁, slotOptList_length hd₂]
      let σ : Equiv.Perm (Fin (d + e)) :=
        (finCongr hlen_L.symm).trans (σ₀.trans (finCongr hlen_L))
      have hσ_mem : σ ∈ perms := Finset.mem_toList.mpr (Finset.mem_univ σ)
      have hsat_σ : SatisfiesStd A α (permMatch σ) := by
        have hconj_sat : ∀ l : List (Fin (d + e)),
            (∀ r ∈ l, SatisfiesStd A α (pairMatch σ r)) →
            SatisfiesStd A α (conjList R (l.map (pairMatch σ))) := fun l hl ↦ by
          induction l with
          | nil => exact rfl
          | cons r l ihl =>
            exact ⟨hl r List.mem_cons_self, ihl fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)⟩
        refine hconj_sat (List.finRange (d + e)) fun r _ ↦ ?_
        have heq_opt : (slotOptList d (monomialAt vi) ++ slotOptList e (monomialAt vj))[r.val]'
            (by rw [hlen_L]; exact r.isLt) =
            (slotOptList (d + e) (monomialAt (monomialMulIdx vi vj)))[(σ r).val]'
            (by rw [slotOptList_length hdk]; exact (σ r).isLt) := by
          have h0 := hσ₀ (finCongr hlen_L.symm r)
          simpa [σ, monomialAt_mulIdx] using h0
        have hR_opt := slotOptList_getElem hdk (σ r)
        rw [hR_opt] at heq_opt
        by_cases hrd : r.val < d
        · have hL_len : r.val < (slotOptList d (monomialAt vi)).length := by
            rw [slotOptList_length hd₁]; exact hrd
          rw [List.getElem_append_left hL_len, slotOptList_getElem hd₁ ⟨r.val, hrd⟩] at heq_opt
          dsimp only [pairMatch, ijActF, ijVarT, kActF, kVarT]
          rw [ite_eq_left hrd, ite_eq_left hrd]
          by_cases hact : r.val < monomialDeg vi
          · have hact' : r.val < (monomialAt vi).degree := hact
            rw [ite_eq_left hact'] at heq_opt
            by_cases hk_act : (σ r).val < (monomialAt (monomialMulIdx vi vj)).degree
            · rw [ite_eq_left hk_act] at heq_opt
              have hvar_eq : monomialVar vi r.val =
                  monomialVar (monomialMulIdx vi vj) (σ r).val :=
                Option.some.inj heq_opt
              right
              have hk_act' : (σ r).val < monomialDeg (monomialMulIdx vi vj) := hk_act
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd,
                evalIndTermAt_app, one_ne_zero, vi, hact]
              · simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd,
                evalIndTermAt_app, one_ne_zero, hvk, hk_act']
              · simp [satisfiesAlgAt_eqInd, evalIndTermAt_app, vi, hvk, hvar_eq]
            · rw [ite_eq_right hk_act] at heq_opt; simp at heq_opt
          · have hact' : ¬ (r.val < (monomialAt vi).degree) := hact
            rw [ite_eq_right hact'] at heq_opt
            by_cases hk_act : (σ r).val < (monomialAt (monomialMulIdx vi vj)).degree
            · rw [ite_eq_left hk_act] at heq_opt; simp at heq_opt
            · left
              have hk_act' : ¬ ((σ r).val < monomialDeg (monomialMulIdx vi vj)) := hk_act
              refine ⟨?_, ?_⟩
              · simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd,
                satisfiesAlgAt_not, evalIndTermAt_app, one_ne_zero, vi, hact]
              · simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd,
                satisfiesAlgAt_not, evalIndTermAt_app, one_ne_zero, hvk, hk_act']
        · have hge_L : (slotOptList d (monomialAt vi)).length ≤ r.val := by
            rw [slotOptList_length hd₁]; omega
          have hsub_lt : r.val - d < e := by omega
          rw [List.getElem_append_right hge_L] at heq_opt
          have hidx_eq : r.val - (slotOptList d (monomialAt vi)).length = r.val - d := by
            rw [slotOptList_length hd₁]
          have hsub_eq : (slotOptList e (monomialAt vj))[r.val -
              (slotOptList d (monomialAt vi)).length]'(by
                rw [hidx_eq, slotOptList_length hd₂]; exact hsub_lt) =
              (slotOptList e (monomialAt vj))[r.val - d]'(by
                rw [slotOptList_length hd₂]; exact hsub_lt) := by congr 1
          rw [hsub_eq, slotOptList_getElem hd₂ ⟨r.val - d, hsub_lt⟩] at heq_opt
          dsimp only [pairMatch, ijActF, ijVarT, kActF, kVarT]
          rw [ite_eq_right hrd, ite_eq_right hrd]
          by_cases hact : r.val - d < monomialDeg vj
          · have hact' : r.val - d < (monomialAt vj).degree := hact
            rw [ite_eq_left hact'] at heq_opt
            by_cases hk_act : (σ r).val < (monomialAt (monomialMulIdx vi vj)).degree
            · rw [ite_eq_left hk_act] at heq_opt
              have hvar_eq : monomialVar vj (r.val - d) =
                  monomialVar (monomialMulIdx vi vj) (σ r).val :=
                Option.some.inj heq_opt
              right
              have hk_act' : (σ r).val < monomialDeg (monomialMulIdx vi vj) := hk_act
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd,
                evalIndTermAt_app, one_ne_zero, vj, hact]
              · simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd,
                evalIndTermAt_app, one_ne_zero, hvk, hk_act']
              · simp [satisfiesAlgAt_eqInd, evalIndTermAt_app, vj, hvk, hvar_eq]
            · rw [ite_eq_right hk_act] at heq_opt; simp at heq_opt
          · have hact' : ¬ (r.val - d < (monomialAt vj).degree) := hact
            rw [ite_eq_right hact'] at heq_opt
            by_cases hk_act : (σ r).val < (monomialAt (monomialMulIdx vi vj)).degree
            · rw [ite_eq_left hk_act] at heq_opt; simp at heq_opt
            · left
              have hk_act' : ¬ ((σ r).val < monomialDeg (monomialMulIdx vi vj)) := hk_act
              refine ⟨?_, ?_⟩
              · simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd,
                satisfiesAlgAt_not, evalIndTermAt_app, one_ne_zero, vj, hact]
              · simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
                IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd,
                satisfiesAlgAt_not, evalIndTermAt_app, one_ne_zero, hvk, hk_act']
      have hmem_disj : ∀ ps : List (Equiv.Perm (Fin (d + e))), σ ∈ ps →
          SatisfiesStd A α (disjList R (ps.map permMatch)) := fun ps hps ↦ by
        induction ps with
        | nil => simp at hps
        | cons ρ ps ih =>
          rcases List.mem_cons.mp hps with rfl | hps'
          · exact Or.inl hsat_σ
          · exact Or.inr (ih hps')
      exact hmem_disj perms hσ_mem
    · left
      intro ⟨h₁, h₂⟩
      apply hbounds
      simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
        IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
        satisfiesAlgAt_eqInd, evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero,
        ↓reduceIte] at h₁ h₂
      refine ⟨?_, ?_⟩
      · by_contra hgt
        have hn : ¬ (monomialDeg vi < d + 1) := by omega
        rw [ite_eq_right hn] at h₁; exact Nat.zero_ne_one h₁
      · by_contra hgt
        have hn : ¬ (monomialDeg vj < e + 1) := by omega
        rw [ite_eq_right hn] at h₂; exact Nat.zero_ne_one h₂
  have hdisj := CtxNoRingQ.mp hAx hdisj_imp (CtxNoRingQ.and_intro hAx hdi hdj)
  have hgoal_lc : (Formula.eqRing (.mul (monomialEvalTerm R d s_i) (monomialEvalTerm R e s_j))
      (monomialEvalTerm R (d + e) s_k)).IsLC :=
    ⟨⟨monomialEvalTerm_isLCAt d hi, monomialEvalTerm_isLCAt e hj⟩,
      monomialEvalTerm_isLCAt (d + e) hk⟩
  refine CtxNoRingQ.disjList_elim hAx hgoal_lc hdisj fun φ hφ ↦ ?_
  obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hφ
  have hΓσ : ∀ ψ ∈ (permMatch σ) :: Γ, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨hperm_lc σ, hΓ⟩
  have hpm_hyp : TPCCtx R ((permMatch σ) :: Γ) (permMatch σ) :=
    CtxNoRingQ.hyp hΓσ List.mem_cons_self
  have hij_list : List.ofFn ijSlot =
      ((List.range d).map fun j ↦ monomialSlotFactor R j s_i) ++
        ((List.range e).map fun j ↦ monomialSlotFactor R j s_j) := by
    refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
    simp only [List.getElem_ofFn, ijSlot]
    by_cases hrd : idx < d
    · rw [ite_eq_left hrd, List.getElem_append_left (by simp [hrd])]
      simp
    · rw [ite_eq_right hrd, List.getElem_append_right (by simp; omega)]
      simp
  have hk_list : List.ofFn kSlot =
      (List.range (d + e)).map fun j ↦ monomialSlotFactor R j s_k := by
    refine List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_
    simp [kSlot]
  have hl_i : ∀ t ∈ (List.range d).map (fun j ↦ monomialSlotFactor R j s_i), t.IsLC :=
    fun t ht ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht; exact monomialSlotFactor_isLCAt j hi
  have hl_j : ∀ t ∈ (List.range e).map (fun j ↦ monomialSlotFactor R j s_j), t.IsLC :=
    fun t ht ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht; exact monomialSlotFactor_isLCAt j hj
  have hslot_eq : ∀ r : Fin (d + e),
      TPCCtx R ((permMatch σ) :: Γ) (.eqRing (ijSlot r) (kSlot (σ r))) := fun r ↦ by
    have hpr := CtxNoRingQ.conjList_elim hAx
      (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩) hpm_hyp
    have hij_eval_1 : ∀ {Δ : List (Formula R)},
        TPCCtx R Δ (ijActF r) → TPCCtx R Δ (.eqRing (ijSlot r) (.oracle (ijVarT r))) := by
      intro Δ hact
      dsimp only [ijActF, ijSlot, ijVarT] at hact ⊢
      by_cases hrd : r.val < d
      · rw [ite_eq_left hrd] at hact ⊢; rw [ite_eq_left hrd]
        exact monomialSlotFactor_eq_oracle_of_lt hi hact
      · rw [ite_eq_right hrd] at hact ⊢; rw [ite_eq_right hrd]
        exact monomialSlotFactor_eq_oracle_of_lt hj hact
    have hij_eval_0 : ∀ {Δ : List (Formula R)},
        TPCCtx R Δ ((ijActF r).not) → TPCCtx R Δ (.eqRing (ijSlot r) (.one R)) := by
      intro Δ hnact
      dsimp only [ijActF, ijSlot] at hnact ⊢
      by_cases hrd : r.val < d
      · rw [ite_eq_left hrd] at hnact ⊢
        exact monomialSlotFactor_eq_one_of_not_lt hi hnact
      · rw [ite_eq_right hrd] at hnact ⊢
        exact monomialSlotFactor_eq_one_of_not_lt hj hnact
    refine CtxNoRingQ.or_elim hAx hpr ?_ ?_
    · let bL := ((ijActF r).not).and ((kActF (σ r)).not)
      have hΔL := List.forall_mem_cons.mpr ⟨(hpm_lc σ r).1, hΓσ⟩
      have hhL : TPCCtx R (bL :: (permMatch σ) :: Γ) bL := CtxNoRingQ.hyp hΔL List.mem_cons_self
      exact tpc_eqRing_trans (hij_eval_0 (CtxNoRingQ.and_left hAx hhL))
        (tpc_eqRing_symm (monomialSlotFactor_eq_one_of_not_lt hk (CtxNoRingQ.and_right hAx hhL)))
    · let bR := ((ijActF r).and (kActF (σ r))).and (.eqInd (ijVarT r) (kVarT (σ r)))
      have hΔR := List.forall_mem_cons.mpr ⟨(hpm_lc σ r).2, hΓσ⟩
      have hhR : TPCCtx R (bR :: (permMatch σ) :: Γ) bR := CtxNoRingQ.hyp hΔR List.mem_cons_self
      have hacts := CtxNoRingQ.and_left hAx hhR
      have heq_v := CtxNoRingQ.and_right hAx hhR
      have horc := CtxNoRingQ.mp hAx
        (CtxNoRingQ.ofFOL hAx hΔR (.congr_oracle (hijVar_lc r) (hkVar_lc (σ r)))) heq_v
      exact tpc_eqRing_trans (hij_eval_1 (CtxNoRingQ.and_left hAx hacts))
        (tpc_eqRing_trans horc
          (tpc_eqRing_symm
            (monomialSlotFactor_eq_oracle_of_lt hk (CtxNoRingQ.and_right hAx hacts))))
  have hprod_congr : TPCCtx R ((permMatch σ) :: Γ)
      (.eqRing (tpcListProd (List.ofFn ijSlot))
        (tpcListProd (List.ofFn fun r ↦ kSlot (σ r)))) :=
    tpcListProd_congr hΓσ (by simp) fun r ↦ by
      simpa using hslot_eq ⟨r.val, by simpa using r.isLt⟩
  have hperm_k : (List.ofFn fun r ↦ kSlot (σ r)).Perm (List.ofFn kSlot) := by
    have hp := (perm_of_finPerm σ).map kSlot
    have hmap1 : (List.ofFn σ).map kSlot = List.ofFn (fun r ↦ kSlot (σ r)) := by
      rw [List.map_ofFn]; rfl
    have hmap2 : (List.finRange (d + e)).map kSlot = List.ofFn kSlot :=
      (List.ofFn_eq_map (f := kSlot)).symm
    rwa [hmap1, hmap2] at hp
  have hprod_perm : TPCCtx R ((permMatch σ) :: Γ)
      (.eqRing (tpcListProd (List.ofFn fun r ↦ kSlot (σ r))) (tpcListProd (List.ofFn kSlot))) :=
    tpcListProd_perm hΓσ hperm_k fun t ht ↦ by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ht; exact hkSlot_lc (σ r)
  have hmul_split : TPCCtx R ((permMatch σ) :: Γ)
      (.eqRing (.mul (monomialEvalTerm R d s_i) (monomialEvalTerm R e s_j))
        (tpcListProd (List.ofFn ijSlot))) := by
    rw [hij_list]
    exact tpc_eqRing_symm (tpcListProd_append hΓσ hl_i hl_j)
  have hrhs_eq : tpcListProd (List.ofFn kSlot) = monomialEvalTerm R (d + e) s_k := by
    rw [hk_list]; rfl
  rw [← hrhs_eq]
  exact tpc_eqRing_trans hmul_split (tpc_eqRing_trans hprod_congr hprod_perm)

/-! ### 3. Index-Bound Padding for `polyEvalTerm` -/

/-- Increasing the monomial index bound of `polyEvalTerm` preserves its value in `TPCCtx R`
whenever the coefficient function vanishes above `MP`. -/
theorem polyEvalTerm_pad_bound {Γ : List (Formula R)} {k : ℕ} (d : ℕ)
    (MP MBig : (Fin k → ℕ) → ℕ) (aP : (Fin k → ℕ) → ℕ → R) {args : Fin k → IndTerm}
    (hargs : ∀ r, (args r).IsLC)
    (hle : TPCCtx R Γ (.leInd R (.app k MP args) (.app k MBig args)))
    (hzero_above : ∀ j : ℕ,
      TPCCtx R
        (((Formula.ltInd (.fvar j) (.app k MP args)).not) ::
          (Formula.ltInd (.fvar j) (.app k MBig args)) :: Γ)
        (.eqRing
          (.app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k)))
            (Fin.snoc args (.fvar j)))
          (.zero R))) :
    TPCCtx R Γ (.eqRing (polyEvalTerm d MP aP args) (polyEvalTerm d MBig aP args)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hle.1
  have hMP_lc : (IndTerm.app k MP args).IsLC := hargs
  have hMBig_lc : (IndTerm.app k MBig args).IsLC := hargs
  have hbLift_eq : (fun r ↦ (args r).bvarLift 0) = args :=
    funext fun r ↦ IndTerm.bvarLift_of_isLC (hargs r) 0
  let fBody : RingTerm R :=
    .mul (.app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k)))
        (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
      (monomialEvalTerm R d (.bvar 0))
  have hf_lc : fBody.IsLCAt 1 0 :=
    ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
      monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
  have htrunc := bigSum_deltaLt_of_le 0 (n := .app k MP args) (m := .app k MBig args) (f := fBody)
    hMP_lc hMBig_lc hf_lc hle
  have hcongr : TPCCtx R Γ
      (.eqRing (.bigSum 0 (.app k MBig args)
        (.mul (deltaLtTerm R (.app k MP args) (.bvar 0)) fBody))
        (.bigSum 0 (.app k MBig args) fBody)) := by
    refine bigSum_congr_of_fresh 0 0 hΓ (n := .app k MBig args)
      (s := .mul (deltaLtTerm R (.app k MP args) (.bvar 0)) fBody) (t := fBody) hMBig_lc
      ⟨deltaLtTerm_isLCAt (IndTerm.isLCAt_of_isLC hMP_lc 1) Nat.zero_lt_one, hf_lc⟩ hf_lc ∅
      fun j _ ↦ ?_
    let Γj := (Formula.ltInd (.fvar j) (.app k MBig args)) :: Γ
    have hΓj : ∀ ψ ∈ Γj, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMBig_lc, hΓ⟩
    have hop_del : (deltaLtTerm R (.app k MP args) (.bvar 0)).openInd 0 (.fvar j) =
        deltaLtTerm R (.app k MP args) (.fvar j) := by
      dsimp only [deltaLtTerm_eq_app, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
        RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
        RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum]; congr 1; funext r
      by_cases hr0 : r.val = 0
      · simp [hr0, IndTerm.openInd_of_isLC hMP_lc 0 (.fvar j)]
      · simp [hr0, IndTerm.openInd_bvar]
    have hop_f : fBody.openInd 0 (.fvar j) =
        .mul (.app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k)))
            (Fin.snoc args (.fvar j)))
          (monomialEvalTerm R d (.fvar j)) := by
      dsimp only [fBody, RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum]
      rw [monomialEvalTerm_openInd]
      simp only [IndTerm.openInd_bvar, ↓reduceIte]
      congr 1; congr 1; funext q
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
      · simp [IndTerm.openInd_bvar]
      · simp [hbLift_eq, IndTerm.openInd_of_isLC (hargs r₀)]
    change TPCCtx R Γj
      (.eqRing (.mul ((deltaLtTerm R (.app k MP args) (.bvar 0)).openInd 0 (.fvar j))
          (fBody.openInd 0 (.fvar j)))
        (fBody.openInd 0 (.fvar j)))
    rw [hop_del, hop_f]
    let aTerm : RingTerm R :=
      .app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k))) (Fin.snoc args (.fvar j))
    let mTerm : RingTerm R := monomialEvalTerm R d (.fvar j)
    have ha_lc : aTerm.IsLC := snoc_isLCAt hargs trivial
    have hm_lc : mTerm.IsLC := monomialEvalTerm_isLCAt d (hs := trivial)
    have hlem : TPCCtx R Γj
        (((Formula.ltInd (.fvar j) (.app k MP args)).not).or
          (.ltInd (.fvar j) (.app k MP args))) :=
      CtxNoRingQ.ofFOL hAx hΓj (.lem (Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMP_lc))
    refine CtxNoRingQ.or_elim hAx hlem ?_ ?_
    · let nltF : Formula R := (Formula.ltInd (.fvar j) (.app k MP args)).not
      have hΓ0 : ∀ ψ ∈ nltF :: Γj, ψ.IsLC := List.forall_mem_cons.mpr
        ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMP_lc, hΓj⟩
      have hd0_imp : TPCCtx R (nltF :: Γj)
          (nltF.imp (.eqRing (deltaLtTerm R (.app k MP args) (.fvar j)) (.zero R))) := by
        refine tpcCtx_of_pureIndex_valid hΓ0
          ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMP_lc,
            ⟨deltaLtTerm_isLCAt hMP_lc (by trivial), RingTerm.zero_isLC R⟩⟩ rfl rfl fun A α ↦ ?_
        simp only [nltF, Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd,
          IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
          IndTerm.const_eq_app, deltaLtTerm_eq_app, RingTerm.zero_eq_const,
          RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
          satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or,
          evalAlgRingAt_app, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
          one_ne_zero, ↓reduceIte]
        by_cases h : α.ind j < MP (fun r ↦ evalIndTermAt α.ind [] (args r))
        · left; simp [h]
        · right; simp [h]
      have hd0 := CtxNoRingQ.mp hAx hd0_imp (CtxNoRingQ.hyp hΓ0 List.mem_cons_self)
      have ha0 := hzero_above j
      have hprod0 : TPCCtx R (nltF :: Γj) (.eqRing (.mul aTerm mTerm) (.zero R)) :=
        tpc_eqRing_trans (tpc_congr_mul ha0 (tpc_eqRing_refl hΓ0 hm_lc))
          (tpc_zero_mul hΓ0 hm_lc)
      exact tpc_eqRing_trans
        (tpc_eqRing_trans (tpc_congr_mul hd0 (tpc_eqRing_refl hΓ0 (t := .mul aTerm mTerm)
            ⟨ha_lc, hm_lc⟩))
          (tpc_zero_mul hΓ0 (a := .mul aTerm mTerm) ⟨ha_lc, hm_lc⟩))
        (tpc_eqRing_symm hprod0)
    · let ltF : Formula R := .ltInd (.fvar j) (.app k MP args)
      have hΓ1 := List.forall_mem_cons.mpr
        ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMP_lc, hΓj⟩
      have hd1_imp : TPCCtx R (ltF :: Γj)
          (ltF.imp (.eqRing (deltaLtTerm R (.app k MP args) (.fvar j)) (.one R))) := by
        refine tpcCtx_of_pureIndex_valid hΓ1
          ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMP_lc,
            ⟨deltaLtTerm_isLCAt hMP_lc (by trivial), RingTerm.one_isLC R⟩⟩ rfl rfl fun A α ↦ ?_
        simp only [ltF, Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd,
          IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
          IndTerm.const_eq_app, deltaLtTerm_eq_app, RingTerm.one_eq_const,
          RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
          satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or,
          evalAlgRingAt_app, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one,
          one_ne_zero, ↓reduceIte]
        by_cases h : α.ind j < MP (fun r ↦ evalIndTermAt α.ind [] (args r))
        · right; simp [h]
        · left; rw [ite_eq_right h]; exact Nat.zero_ne_one
      have hd1 := CtxNoRingQ.mp hAx hd1_imp (CtxNoRingQ.hyp hΓ1 List.mem_cons_self)
      exact tpc_eqRing_trans
        (tpc_congr_mul hd1 (tpc_eqRing_refl hΓ1 (t := .mul aTerm mTerm) ⟨ha_lc, hm_lc⟩))
        (tpc_one_mul hΓ1 (a := .mul aTerm mTerm) ⟨ha_lc, hm_lc⟩)
  exact tpc_eqRing_trans (tpc_eqRing_symm htrunc) hcongr

end MonomialMultiplication

end Papers.arxiv_2105_07531
