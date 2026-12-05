module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On Taylor series of zeros with general base function", arXiv:2103.07831 (v1),
https://arxiv.org/abs/2103.07831. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Papers.arxiv_2103_07831.FaaDiBruno

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Integrality of Taylor Series Coefficients of Implicit Zeros

Formalization of the Taylor-coefficient integrality theorem for holomorphic implicit zeros on
`LogSurface` from Mario DeFranco, *On Taylor series of zeros with general base function*
(`arXiv:2103.07831v1`, `main.tex`, lines 649–686):

* **Integer exponents and Taylor coefficient subring**: proves `LogSurface.cpow_intCast`,
  `LogSurface.cpow_natCast`, `LogSurface.cpow_sum`, and defines `taylorCoeffSubring α c N` bridged
  via `@[simp]` to `Algebra.adjoin ℤ` (`mem_taylorCoeffSubring_iff_mem_adjoin`).
* **Multiplicity-grouped coordinate derivative and integrality**: proves
  `partialDerivMultiset_coord_mul_cpow_eq_count_mul`, groups ordered set partitions into
  `PartsEquiv` classes via `card_filter_partsEquiv_mul` and multinomial divisibility, and proves
  `partialDerivMultiset_div_prod_factorial_mem`, `partialDerivTuple_div_prod_factorial_mem`,
  `partialDerivTuple_div_prod_factorial_mem_of_int_range`,
  `partialDerivTuple_div_prod_factorial_mem_zpow`, and `holomorphicTaylorCoeff_mem_adjoin_int`.
* **Sharpness at $\mathbf{n} = \mathbf{0}$ and non-vacuity**: proves
  `not_mem_adjoin_int_at_zero_multiIndex` and the multivariate sheet-$1$ check
  `partialDerivTuple_div_prod_factorial_mem_witness_two` at total order $2$.

## Main declarations

* `Papers.arxiv_2103_07831.LogSurface.cpow_intCast`, `LogSurface.cpow_natCast`,
  `LogSurface.cpow_sum`
* `Papers.arxiv_2103_07831.taylorCoeffSubring`, `taylorCoeffSubring_def`,
  `mem_taylorCoeffSubring_iff_mem_adjoin`, `taylorCoeffSubring_mono`
* `Papers.arxiv_2103_07831.partialDerivMultiset_coord_mul_cpow_eq_count_mul`
* `Papers.arxiv_2103_07831.partialDerivMultiset_div_prod_factorial_mem`
* `Papers.arxiv_2103_07831.partialDerivTuple_div_prod_factorial_mem`,
  `partialDerivTuple_div_prod_factorial_mem_of_int_range`,
  `partialDerivTuple_div_prod_factorial_mem_zpow`, `holomorphicTaylorCoeff_mem_adjoin_int`
* `Papers.arxiv_2103_07831.not_mem_adjoin_int_at_zero_multiIndex`,
  `partialDerivTuple_div_prod_factorial_mem_witness_two`

## Source correspondence

* `main.tex` (`arXiv:2103.07831v1`):
  * Theorem `\ref{t Taylor int}`, equation `\eqref{Taylor int}` (lines 649–654):
    `partialDerivMultiset_div_prod_factorial_mem`, `partialDerivTuple_div_prod_factorial_mem`,
    `partialDerivTuple_div_prod_factorial_mem_of_int_range`,
    `partialDerivTuple_div_prod_factorial_mem_zpow`, `holomorphicTaylorCoeff_mem_adjoin_int`.
  * Equations `\eqref{partial n a}`, `\eqref{after 0}` (lines 657–664):
    `partialDerivMultiset_coord_mul_cpow_eq_count_mul`.

## Formalization Notes

* Statement discrepancy at $\mathbf{n} = \mathbf{0}$ in Theorem `\ref{t Taylor int}`
  (`\eqref{Taylor int}`, lines 649–654 of `arXiv:2103.07831v1`): the source statement omits
  $\Sigma \mathbf{n} \ge 1$, though its proof begins at $\Sigma \mathbf{n} = 1$ (line 656). At
  $\mathbf{n} = \mathbf{0}$, the left-hand side equals $\alpha^1$, whereas the right-hand side is
  $\mathbb{Z}[(\alpha^1)^{-1}, c_1^{-1}]$, which need not contain $\alpha^1$: for $d = 1$,
  $\alpha = (1/2, 0, 0) \in L$, $g(z) = z - 1/2$, and $\gamma_1 = 1$, one has $\alpha^1 = 1/2 \notin
  \mathbb{Z}[2, 1] = \mathbb{Z}$ (`not_mem_adjoin_int_at_zero_multiIndex`). Adding
  $1 \le \sum_{i=1}^d n_i$ yields the sharp statement (`partialDerivTuple_div_prod_factorial_mem`).
-/

public section

namespace Papers.arxiv_2103_07831

open Filter Set Topology
open scoped Finset Pointwise

/-! ### 1. Integer powers on `LogSurface` and the Taylor coefficient subring -/

namespace LogSurface

/-- Integer complex powers on `LogSurface` agree with integer powers of the base projection `proj`:
$z^m = (z^1)^m$ for all $m \in \mathbb{Z}$. -/
theorem cpow_intCast (z : LogSurface) (m : ℤ) : z.cpow (m : ℂ) = z.proj ^ m := by
  rw [z.cpow_def, z.proj_eq_exp_logVal, Complex.exp_int_mul]

/-- Natural-number complex powers on `LogSurface` agree with powers of the base projection `proj`:
$z^n = (z^1)^n$ for all $n \in \mathbb{N}$. -/
theorem cpow_natCast (z : LogSurface) (n : ℕ) : z.cpow (n : ℂ) = z.proj ^ n := by
  simpa using z.cpow_intCast (n : ℤ)

/-- Finite sums in the exponent of `LogSurface.cpow` become finite products of complex powers. -/
theorem cpow_sum {ι : Type*} (z : LogSurface) (s : Finset ι) (f : ι → ℂ) :
    z.cpow (∑ i ∈ s, f i) = ∏ i ∈ s, z.cpow (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.prod_cons, z.cpow_add, ih]

end LogSurface

/-- The `ℤ`-subring $\mathbb{Z}[(\alpha^1)^{-1}, c_1^{-1}, c_2, \ldots, c_N] \subseteq \mathbb{C}$
generated by $(\alpha^1)^{-1}$, $c_1^{-1}$, and the Taylor coefficients $c_k$ ($2 \le k \le N$). -/
noncomputable def taylorCoeffSubring (α : LogSurface) (c : ℕ → ℂ) (N : ℕ) : Subring ℂ :=
  Subring.closure ({(α.proj)⁻¹, (c 1)⁻¹} ∪ (c '' Set.Icc 2 N))

/-- Definitional formula for `taylorCoeffSubring`. -/
theorem taylorCoeffSubring_def (α : LogSurface) (c : ℕ → ℂ) (N : ℕ) :
    taylorCoeffSubring α c N = Subring.closure ({(α.proj)⁻¹, (c 1)⁻¹} ∪ (c '' Set.Icc 2 N)) := by
  rfl

/-- Membership in `taylorCoeffSubring α c N` coincides with membership in the `ℤ`-subalgebra
`Algebra.adjoin ℤ ({(α.proj)⁻¹, (c 1)⁻¹} ∪ (c '' Set.Icc 2 N))`. -/
@[simp]
theorem mem_taylorCoeffSubring_iff_mem_adjoin {α : LogSurface} {c : ℕ → ℂ} {N : ℕ} {z : ℂ} :
    z ∈ taylorCoeffSubring α c N ↔
      z ∈ Algebra.adjoin ℤ ({(α.proj)⁻¹, (c 1)⁻¹} ∪ (c '' Set.Icc 2 N)) := by
  rw [Algebra.adjoin_int, taylorCoeffSubring_def]; rfl

/-- Monotonicity of `taylorCoeffSubring α c N` in the truncation order `N`. -/
theorem taylorCoeffSubring_mono {α : LogSurface} {c : ℕ → ℂ} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    taylorCoeffSubring α c N₁ ≤ taylorCoeffSubring α c N₂ :=
  Subring.closure_mono
    (Set.union_subset_union_right _ (Set.image_mono (Set.Icc_subset_Icc_right h)))

private lemma inv_proj_mem_taylorCoeffSubring (α : LogSurface) (c : ℕ → ℂ) (N : ℕ) :
    (α.proj)⁻¹ ∈ taylorCoeffSubring α c N :=
  Subring.subset_closure (Or.inl (Set.mem_insert _ _))

private lemma inv_coeff_one_mem_taylorCoeffSubring (α : LogSurface) (c : ℕ → ℂ) (N : ℕ) :
    (c 1)⁻¹ ∈ taylorCoeffSubring α c N :=
  Subring.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma coeff_mem_taylorCoeffSubring (α : LogSurface) (c : ℕ → ℂ) {k N : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N) : c k ∈ taylorCoeffSubring α c N :=
  Subring.subset_closure (Or.inr ⟨k, ⟨hk2, hkN⟩, rfl⟩)

/-! ### 2. Combinatorial, algebraic, and partition-class helpers -/

private lemma exists_finset_sum_mem (R : Subring ℂ) (C : ℂ) {ι : Type*} (s : Finset ι)
    (f : ι → ℂ) (h : ∀ x ∈ s, ∃ q ∈ R, f x = C * q) : ∃ q ∈ R, ∑ x ∈ s, f x = C * q := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, R.zero_mem, by simp⟩
  | cons a s _ ih =>
    obtain ⟨q₁, hq₁, hf₁⟩ := h a (Finset.mem_cons_self a s)
    obtain ⟨q₂, hq₂, hf₂⟩ := ih fun x hx ↦ h x (Finset.mem_cons.mpr (Or.inr hx))
    exact ⟨q₁ + q₂, R.add_mem hq₁ hq₂, by rw [Finset.sum_cons, hf₁, hf₂, mul_add]⟩

private lemma exists_finset_prod_cpow_mem (α : LogSurface) (R : Subring ℂ) {ι : Type*}
    (s : Finset ι) (f e : ι → ℂ) (h : ∀ x ∈ s, ∃ q ∈ R, f x = α.cpow (e x) * q) :
    ∃ q ∈ R, ∏ x ∈ s, f x = α.cpow (∑ x ∈ s, e x) * q := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, R.one_mem, by simp⟩
  | cons a s _ ih =>
    obtain ⟨q₁, hq₁, hf₁⟩ := h a (Finset.mem_cons_self a s)
    obtain ⟨q₂, hq₂, hf₂⟩ := ih fun x hx ↦ h x (Finset.mem_cons.mpr (Or.inr hx))
    refine ⟨q₁ * q₂, R.mul_mem hq₁ hq₂, ?_⟩
    rw [Finset.prod_cons, Finset.sum_cons, α.cpow_add, hf₁, hf₂]; ring

private lemma perm_cons_eraseIdx {α : Type*} :
    ∀ (I : List α) (p : Fin I.length), I.Perm (I[p] :: I.eraseIdx p)
  | [], p => Fin.elim0 p
  | _ :: _, ⟨0, _⟩ => .refl _
  | x :: xs, ⟨n + 1, hn⟩ =>
    ((perm_cons_eraseIdx xs ⟨n, Nat.lt_of_succ_lt_succ hn⟩).cons x).trans (.swap _ _ _)

private lemma eraseIdx_perm_erase {d : ℕ} (I : List (Fin d)) (p : Fin I.length) :
    (I.eraseIdx p).Perm (I.erase I[p]) :=
  ((perm_cons_eraseIdx I p).symm.trans (List.perm_cons_erase (List.getElem_mem p.isLt))).cons_inv

private lemma card_filter_getElem_eq_count {d : ℕ} (r : Fin d) :
    ∀ (I : List (Fin d)), #{p : Fin I.length | I[p] = r} = I.count r
  | [] => by simp
  | x :: xs => by
    rw [Finset.card_filter]
    change (∑ p : Fin (xs.length + 1), if (x :: xs)[p] = r then 1 else 0) = List.count r (x :: xs)
    rw [Fin.sum_univ_succ]
    have htail : (∑ p : Fin xs.length, if (x :: xs)[p.succ] = r then 1 else 0) = xs.count r := by
      simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, ← Finset.card_filter] using
        card_filter_getElem_eq_count r xs
    rw [htail, List.count_cons]; by_cases hxr : x = r <;> simp [hxr, add_comm]

private lemma prod_factorial_count_eq_mul_erase {d : ℕ} {I : List (Fin d)} {r : Fin d}
    (hr : r ∈ I) :
    ∏ l : Fin d, (I.count l).factorial =
      I.count r * ∏ l : Fin d, ((I.erase r).count l).factorial := by
  have hperm : I.Perm (r :: I.erase r) := List.perm_cons_erase hr
  have hcr : I.count r = (I.erase r).count r + 1 := by rw [hperm.count_eq, List.count_cons_self]
  have hcne : ∀ l : Fin d, l ≠ r → I.count l = (I.erase r).count l := fun l hlr ↦ by
    rw [hperm.count_eq, List.count_cons_of_ne (Ne.symm hlr)]
  rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin d ↦ (I.count l).factorial)
    (Finset.mem_univ r)]
  conv_rhs =>
    rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin d ↦ ((I.erase r).count l).factorial)
      (Finset.mem_univ r)]
  have hfac : (I.count r).factorial = I.count r * ((I.erase r).count r).factorial := by
    conv_lhs => rw [hcr]
    rw [Nat.factorial_succ, ← hcr]
  have hrest : (∏ l ∈ Finset.univ.erase r, (I.count l).factorial) =
      ∏ l ∈ Finset.univ.erase r, ((I.erase r).count l).factorial :=
    Finset.prod_congr rfl fun l hl ↦ by rw [hcne l (Finset.ne_of_mem_erase hl)]
  rw [hfac, hrest, mul_assoc]

private lemma list_map_sum_eq_sum_count {d : ℕ} :
    ∀ (B : List (Fin d)) (f : Fin d → ℂ), (B.map f).sum = ∑ l : Fin d, (B.count l : ℂ) * f l
  | [], _ => by simp
  | x :: xs, f => by
    rw [List.map_cons, List.sum_cons, list_map_sum_eq_sum_count xs f,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    have hrest : (∑ l ∈ Finset.univ.erase x, (xs.count l : ℂ) * f l) =
        ∑ l ∈ Finset.univ.erase x, (((x :: xs).count l : ℂ) * f l) :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hl))]
    rw [hrest, List.count_cons_self]; push_cast; ring

private lemma sum_multisetPartOfSetPart_map_sum {d k : ℕ} (L : List (Fin d))
    (s : setPartitionsFin L.length k) (f : Fin d → ℂ) :
    ∑ m : Fin k, ((multisetPartOfSetPart L s m).map f).sum = (L.map f).sum := by
  simp_rw [list_map_sum_eq_sum_count _ f]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_count_multisetPartOfSetPart L s l]

private lemma length_multisetPartOfSetPart_le_sub {d k : ℕ} (L : List (Fin d))
    (s : setPartitionsFin L.length k) (m : Fin k) :
    (multisetPartOfSetPart L s m).length ≤ L.length - (k - 1) := by
  rw [length_multisetPartOfSetPart]
  have hsum : ∑ j : Fin k, (s.parts j).card = L.length := by simpa using s.sum_card_parts
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin k ↦ (s.parts j).card)
    (Finset.mem_univ m)
  rw [hsum] at hsplit
  have hrest : k - 1 ≤ ∑ j ∈ Finset.univ.erase m, (s.parts j).card := by
    calc k - 1 = ∑ _j ∈ Finset.univ.erase m, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
      _ ≤ ∑ j ∈ Finset.univ.erase m, (s.parts j).card :=
          Finset.sum_le_sum fun j _ ↦ (s.nonempty j).card_pos
  omega

private lemma descPochhammer_eval_intCast_eq_factorial_mul (m : ℤ) (k : ℕ) :
    ∃ z : ℤ, (descPochhammer ℂ k).eval (m : ℂ) = (k.factorial : ℂ) * (z : ℂ) := by
  obtain ⟨z, hz⟩ := TauCeti.factorial_dvd_descPochhammer_eval k m
  exact ⟨z, by rw [← descPochhammer_eval_cast ℂ k m, hz, Int.cast_mul, Int.cast_natCast]⟩

private lemma cpow_sub_nat_mul_cpow_erase {d : ℕ} (α : LogSurface) (γ : Fin d → ℂ)
    {I : List (Fin d)} {r : Fin d} (hr : r ∈ I) (k : ℕ) :
    α.cpow (γ r - (k : ℂ)) * α.cpow (((I.erase r).map γ).sum) =
      α.cpow ((I.map γ).sum) * (α.proj)⁻¹ ^ k := by
  have hneg : α.cpow (-(k : ℂ)) = (α.proj)⁻¹ ^ k := by
    rw [show (-(k : ℂ)) = ((-(k : ℤ) : ℤ) : ℂ) by push_cast; rfl,
      α.cpow_intCast, zpow_neg, zpow_natCast, inv_pow]
  have hsum : (I.map γ).sum = γ r + ((I.erase r).map γ).sum := by
    simpa using ((List.perm_cons_erase hr).map γ).sum_eq
  rw [sub_eq_add_neg, α.cpow_add, hneg, hsum, α.cpow_add]; ring

/-- Multiplicity-factored derivative formula for $a_r \phi(\mathbf{a})^{\gamma_0}$ at the origin
along an ordered multiset $I$ of length $|I| \ge 2$ containing $r$: every occurrence of $r$ in $I$
contributes the same set-partition sum on `I.erase r`, yielding an explicit factor of
`I.count r`. -/
theorem partialDerivMultiset_coord_mul_cpow_eq_count_mul {d : ℕ}
    {φ : (Fin d → ℂ) → LogSurface} {α : LogSurface}
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    {r : Fin d} (γ₀ : ℂ) {I : List (Fin d)} (hI : 2 ≤ I.length) (hr : r ∈ I) :
    partialDerivMultiset (fun a ↦ a r * (φ a).cpow γ₀) I 0 =
      (I.count r : ℂ) *
        ∑ k ∈ Finset.Icc 1 (I.length - 1),
          (descPochhammer ℂ k).eval γ₀ * α.cpow (γ₀ - k) *
            ∑ s : setPartitionsFin (I.erase r).length k,
              ∏ i : Fin k,
                partialDerivMultiset (fun a ↦ (φ a).proj)
                  (multisetPartOfSetPart (I.erase r) s i) 0 := by
  rw [partialDerivMultiset_coord_mul (analyticAt_cpow_of_analyticAt_logVal hφ γ₀) r I]
  have hcongr : ∀ p : Fin I.length,
      (if I[p] = r then partialDerivMultiset (fun a ↦ (φ a).cpow γ₀) (I.eraseIdx p) 0 else 0) =
        if I[p] = r then partialDerivMultiset (fun a ↦ (φ a).cpow γ₀) (I.erase r) 0 else 0 := by
    intro p; split_ifs with hp
    · exact hp ▸ partialDerivMultiset_perm _ (eraseIdx_perm_erase I p) 0
    · rfl
  simp_rw [hcongr]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_filter_getElem_eq_count r I]
  have hlen : (I.erase r).length = I.length - 1 := List.length_erase_of_mem hr
  have hne : I.erase r ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  rw [partialDerivMultiset_cpow_comp hφ hφ0 γ₀ hne]
  exact congrArg ((I.count r : ℂ) * ·) (Finset.sum_congr (by rw [hlen]) fun _ _ ↦ rfl)

private lemma sum_eraseIdx_cpow_eq_sum_count {d : ℕ} {φ : (Fin d → ℂ) → LogSurface}
    {α : LogSurface} (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (γ₀ : Fin d → ℂ) {I : List (Fin d)} (hI : 2 ≤ I.length) :
    (∑ p : Fin I.length, ∑ k ∈ Finset.Icc 1 (I.length - 1),
      (descPochhammer ℂ k).eval (γ₀ I[p]) * α.cpow (γ₀ I[p] - k) *
        ∑ s : setPartitionsFin (I.eraseIdx p).length k,
          ∏ i : Fin k,
            partialDerivMultiset (fun a ↦ (φ a).proj)
              (multisetPartOfSetPart (I.eraseIdx p) s i) 0) =
    ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r ∈ I),
      (I.count r : ℂ) * ∑ k ∈ Finset.Icc 1 (I.length - 1),
        (descPochhammer ℂ k).eval (γ₀ r) * α.cpow (γ₀ r - k) *
          ∑ s : setPartitionsFin (I.erase r).length k,
            ∏ i : Fin k,
              partialDerivMultiset (fun a ↦ (φ a).proj)
                (multisetPartOfSetPart (I.erase r) s i) 0 := by
  have hswap : (∑ r : Fin d, partialDerivMultiset (fun a ↦ a r * (φ a).cpow (γ₀ r)) I 0) =
      ∑ p : Fin I.length, ∑ k ∈ Finset.Icc 1 (I.length - 1),
        (descPochhammer ℂ k).eval (γ₀ I[p]) * α.cpow (γ₀ I[p] - k) *
          ∑ s : setPartitionsFin (I.eraseIdx p).length k,
            ∏ i : Fin k,
              partialDerivMultiset (fun a ↦ (φ a).proj)
                (multisetPartOfSetPart (I.eraseIdx p) s i) 0 := by
    simp_rw [partialDerivMultiset_coord_mul_cpow_of_two_le hφ hφ0 _ _ hI]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ by simp
  rw [← hswap, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin d ↦ r ∈ I)]
  have hnot : (∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r ∉ I),
      partialDerivMultiset (fun a ↦ a r * (φ a).cpow (γ₀ r)) I 0) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [partialDerivMultiset_coord_mul (analyticAt_cpow_of_analyticAt_logVal hφ (γ₀ r)) r I]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : I[p] ≠ r := fun h ↦ (Finset.mem_filter.mp hr).2 (h ▸ List.getElem_mem p.isLt)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  rw [hnot, add_zero]
  exact Finset.sum_congr rfl fun r hr ↦
    partialDerivMultiset_coord_mul_cpow_eq_count_mul hφ hφ0 (γ₀ r) hI (Finset.mem_filter.mp hr).2

private lemma prod_partialDerivMultiset_eq_of_partsEquiv {d k : ℕ} (ψ : (Fin d → ℂ) → ℂ)
    {J₁ J₂ : Fin k → List (Fin d)} (h : PartsEquiv J₁ J₂) :
    (∏ m : Fin k, partialDerivMultiset ψ (J₂ m) 0) =
      ∏ m : Fin k, partialDerivMultiset ψ (J₁ m) 0 := by
  obtain ⟨σ, hσ⟩ := partsEquiv_def J₁ J₂ ▸ h
  rw [← Equiv.prod_comp σ (fun m ↦ partialDerivMultiset ψ (J₂ m) 0)]
  exact Finset.prod_congr rfl fun m _ ↦
    partialDerivMultiset_perm ψ (List.perm_iff_count.mpr (hσ m)) 0

private lemma sum_partsEquiv_class_div_prod_factorial_mem {d k N₀ : ℕ} {α : LogSurface}
    {c : ℕ → ℂ} {γC : Fin d → ℂ} {ψ : (Fin d → ℂ) → ℂ} (L : List (Fin d))
    (s₀ : setPartitionsFin L.length k)
    (hblk : ∀ m : Fin k, ∃ p ∈ taylorCoeffSubring α c N₀,
      partialDerivMultiset ψ (multisetPartOfSetPart L s₀ m) 0 /
        (∏ l : Fin d, (((multisetPartOfSetPart L s₀ m).count l).factorial : ℂ)) =
          α.cpow (((multisetPartOfSetPart L s₀ m).map γC).sum) * p) :
    ∃ q ∈ taylorCoeffSubring α c N₀,
      ((k.factorial : ℂ) / (∏ l : Fin d, ((L.count l).factorial : ℂ))) *
        (∑ s ∈ Finset.univ.filter (fun s : setPartitionsFin L.length k ↦
            PartsEquiv (multisetPartOfSetPart L s₀) (multisetPartOfSetPart L s)),
          ∏ m : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart L s m) 0) =
        α.cpow ((L.map γC).sum) * q := by
  let J := multisetPartOfSetPart L s₀
  let C := Finset.univ.filter (fun s : setPartitionsFin L.length k ↦
    PartsEquiv J (multisetPartOfSetPart L s))
  have hs₀C : s₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ s₀,
    (partsEquiv_equivalence d k).refl J⟩
  have hC_ne : (C.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s₀, hs₀C⟩).ne'
  have hsum_C : (∑ s ∈ C, ∏ m : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart L s m) 0) =
      (C.card : ℂ) * ∏ m : Fin k, partialDerivMultiset ψ (J m) 0 := by
    rw [Finset.sum_congr rfl fun s hs ↦
      prod_partialDerivMultiset_eq_of_partsEquiv ψ (Finset.mem_filter.mp hs).2,
      Finset.sum_const, nsmul_eq_mul]
  let B_fac : ℕ := ∏ cl ∈ partClassFinset J, (partClassMult J cl).factorial
  let P_fac : ℕ := ∏ m : Fin k, ∏ l : Fin d, ((J m).count l).factorial
  have hB_ne : (B_fac : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne'
  have hP_ne : (P_fac : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne'
  have hcount : B_fac * P_fac * C.card = ∏ l : Fin d, (L.count l).factorial := by
    have hcomm : P_fac = ∏ l : Fin d, ∏ m : Fin k, ((J m).count l).factorial := Finset.prod_comm
    rw [hcomm]
    exact card_filter_partsEquiv_mul L s₀
  obtain ⟨mult, hmult⟩ : B_fac ∣ k.factorial := by
    simpa only [B_fac, sum_partClassMult J] using
      Nat.prod_factorial_dvd_factorial_sum (partClassFinset J) (partClassMult J)
  obtain ⟨q₀, hq₀, hq₀_eq⟩ := exists_finset_prod_cpow_mem α (taylorCoeffSubring α c N₀) Finset.univ
    (fun m : Fin k ↦ partialDerivMultiset ψ (J m) 0 / ∏ l : Fin d, (((J m).count l).factorial : ℂ))
    (fun m : Fin k ↦ ((J m).map γC).sum) (fun m _ ↦ hblk m)
  rw [sum_multisetPartOfSetPart_map_sum L s₀ γC] at hq₀_eq
  refine ⟨(mult : ℂ) * q₀,
    (taylorCoeffSubring α c N₀).mul_mem (natCast_mem (taylorCoeffSubring α c N₀) mult) hq₀, ?_⟩
  have hP_cast : (P_fac : ℂ) = ∏ m : Fin k, ∏ l : Fin d, (((J m).count l).factorial : ℂ) := by
    simp [P_fac]
  have hL_cast : (∏ l : Fin d, ((L.count l).factorial : ℂ)) =
      (B_fac : ℂ) * (P_fac : ℂ) * (C.card : ℂ) := by exact_mod_cast hcount.symm
  have hk_cast : (k.factorial : ℂ) = (B_fac : ℂ) * (mult : ℂ) := by exact_mod_cast hmult
  change ((k.factorial : ℂ) / (∏ l : Fin d, ((L.count l).factorial : ℂ))) *
      (∑ s ∈ C, ∏ m : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart L s m) 0) = _
  rw [hsum_C, hL_cast, hk_cast]
  have hsimp : (((B_fac : ℂ) * (mult : ℂ)) / ((B_fac : ℂ) * (P_fac : ℂ) * (C.card : ℂ))) *
      ((C.card : ℂ) * ∏ m : Fin k, partialDerivMultiset ψ (J m) 0) =
      (mult : ℂ) * ((∏ m : Fin k, partialDerivMultiset ψ (J m) 0) / (P_fac : ℂ)) := by
    field_simp [hB_ne, hP_ne, hC_ne]
  rw [hsimp, hP_cast, ← Finset.prod_div_distrib, hq₀_eq]; ring

private lemma sum_closed_setPartitionsFin_div_prod_factorial_mem {d k N₀ : ℕ} {α : LogSurface}
    {c : ℕ → ℂ} {γC : Fin d → ℂ} {ψ : (Fin d → ℂ) → ℂ} (L : List (Fin d))
    (hblk : ∀ (s : setPartitionsFin L.length k) (m : Fin k),
      ∃ p ∈ taylorCoeffSubring α c N₀,
        partialDerivMultiset ψ (multisetPartOfSetPart L s m) 0 /
          (∏ l : Fin d, (((multisetPartOfSetPart L s m).count l).factorial : ℂ)) =
            α.cpow (((multisetPartOfSetPart L s m).map γC).sum) * p) :
    ∀ (M_card : ℕ) (A : Finset (setPartitionsFin L.length k)), A.card = M_card →
      (∀ s₁ ∈ A, ∀ s₂ : setPartitionsFin L.length k,
        PartsEquiv (multisetPartOfSetPart L s₁) (multisetPartOfSetPart L s₂) → s₂ ∈ A) →
      ∃ q ∈ taylorCoeffSubring α c N₀,
        ((k.factorial : ℂ) / (∏ l : Fin d, ((L.count l).factorial : ℂ))) *
          (∑ s ∈ A, ∏ m : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart L s m) 0) =
          α.cpow ((L.map γC).sum) * q := by
  intro M_card
  induction M_card using Nat.strong_induction_on with
  | ind M_card ih =>
    intro A hcard hclosed
    rcases A.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · exact ⟨0, (taylorCoeffSubring α c N₀).zero_mem, by simp⟩
    · let C := Finset.univ.filter (fun s : setPartitionsFin L.length k ↦
        PartsEquiv (multisetPartOfSetPart L s₀) (multisetPartOfSetPart L s))
      have hCA : C ⊆ A := fun s hs ↦ hclosed s₀ hs₀ s (Finset.mem_filter.mp hs).2
      have hs₀C : s₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ s₀,
        (partsEquiv_equivalence d k).refl _⟩
      have hlt : (A \ C).card < M_card := hcard ▸ Finset.card_lt_card
        ⟨Finset.sdiff_subset, fun h ↦ (Finset.mem_sdiff.mp (h hs₀)).2 hs₀C⟩
      have hclosed' : ∀ s₁ ∈ A \ C, ∀ s₂ : setPartitionsFin L.length k,
          PartsEquiv (multisetPartOfSetPart L s₁) (multisetPartOfSetPart L s₂) → s₂ ∈ A \ C := by
        intro s₁ hs₁ s₂ h12; rw [Finset.mem_sdiff] at hs₁ ⊢
        refine ⟨hclosed s₁ hs₁.1 s₂ h12, fun hs₂C ↦ hs₁.2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ s₁, (partsEquiv_equivalence d k).trans (Finset.mem_filter.mp hs₂C).2
            ((partsEquiv_equivalence d k).symm h12)⟩)⟩
      obtain ⟨q₁, hq₁, hC_eq⟩ := sum_partsEquiv_class_div_prod_factorial_mem L s₀ (hblk s₀)
      obtain ⟨q₂, hq₂, hrest_eq⟩ := ih (A \ C).card hlt (A \ C) rfl hclosed'
      refine ⟨q₁ + q₂, (taylorCoeffSubring α c N₀).add_mem hq₁ hq₂, ?_⟩
      rw [← Finset.sum_sdiff hCA, mul_add, hrest_eq, hC_eq]; ring

private lemma sum_setPartitionsFin_div_prod_factorial_mem {d k N₀ : ℕ} {α : LogSurface}
    {c : ℕ → ℂ} {γC : Fin d → ℂ} {ψ : (Fin d → ℂ) → ℂ} (L : List (Fin d))
    (hblk : ∀ (s : setPartitionsFin L.length k) (m : Fin k),
      ∃ p ∈ taylorCoeffSubring α c N₀,
        partialDerivMultiset ψ (multisetPartOfSetPart L s m) 0 /
          (∏ l : Fin d, (((multisetPartOfSetPart L s m).count l).factorial : ℂ)) =
            α.cpow (((multisetPartOfSetPart L s m).map γC).sum) * p) :
    ∃ q ∈ taylorCoeffSubring α c N₀,
      ((k.factorial : ℂ) / (∏ l : Fin d, ((L.count l).factorial : ℂ))) *
        (∑ s : setPartitionsFin L.length k,
          ∏ m : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart L s m) 0) =
        α.cpow ((L.map γC).sum) * q :=
  sum_closed_setPartitionsFin_div_prod_factorial_mem L hblk Finset.univ.card Finset.univ rfl
    (fun _ _ _ _ ↦ Finset.mem_univ _)

/-! ### 3. Ordered-multiset and multi-index Taylor-coefficient integrality -/

/-- **Ordered-multiset Taylor-coefficient integrality.** If $\boldsymbol{\gamma} \in \mathbb{Z}^d$
and $\phi : \mathbb{C}^d \to L$ is a holomorphic implicit zero of
$f(z; \mathbf{a}, \boldsymbol{\gamma}, g) = 0$ near $\mathbf{0}$ with $\phi(\mathbf{0}) = \alpha$
and $g'(\alpha^1) \neq 0$, then for every ordered multiset $I \in \mathrm{List}(\mathrm{Fin}\, d)$
of length $|I| \ge 1$, the normalized mixed partial derivative
$\frac{\partial(\phi, I)}{\prod_{i=1}^d \#(i, I)!}$ belongs to
$\alpha^{\sum_{m \in I} \gamma_m} \mathbb{Z}[(\alpha^1)^{-1}, c_1^{-1}, c_2, \ldots, c_{|I|}]$. -/
theorem partialDerivMultiset_div_prod_factorial_mem {d : ℕ} {g : ℂ → ℂ} {α : LogSurface}
    (γ : Fin d → ℤ) {φ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a (fun i ↦ (γ i : ℂ)) (φ a) = 0)
    {I : List (Fin d)} (hI : 1 ≤ I.length) :
    ∃ p ∈ taylorCoeffSubring α (baseTaylorCoeff g α) I.length,
      partialDerivMultiset (fun a ↦ (φ a).proj) I 0 /
          (∏ i : Fin d, ((I.count i).factorial : ℂ)) =
        α.cpow ((I.map (fun i ↦ (γ i : ℂ))).sum) * p := by
  let c := baseTaylorCoeff g α
  let γC : Fin d → ℂ := fun i ↦ (γ i : ℂ)
  let ψ : (Fin d → ℂ) → ℂ := fun a ↦ (φ a).proj
  suffices hmain : ∀ (M : ℕ) (L : List (Fin d)), L.length = M → 1 ≤ M →
      ∃ p ∈ taylorCoeffSubring α c M,
        partialDerivMultiset ψ L 0 / (∏ i : Fin d, ((L.count i).factorial : ℂ)) =
          α.cpow ((L.map γC).sum) * p from hmain I.length I rfl hI
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro L hLlen hM1
    rcases eq_or_lt_of_le hM1 with rfl | hM2
    · obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hLlen
      have hprod : (∏ i : Fin d, (([r].count i).factorial : ℂ)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          by_cases hir : i = r
          · subst hir; simp
          · simp [List.count_cons_of_ne (Ne.symm hir)]
      refine ⟨-(c 1)⁻¹,
        (taylorCoeffSubring α c 1).neg_mem (inv_coeff_one_mem_taylorCoeffSubring α c 1), ?_⟩
      change partialDerivMultiset (fun a ↦ (φ a).proj) [r] 0 / _ = _
      rw [hprod, div_one, implicit_zero_deriv_one_eq_neg_div hg hg' hφ hφ0 hzero r,
        List.map_singleton, List.sum_singleton, div_eq_mul_inv]; ring
    · have hL2 : 2 ≤ L.length := by omega
      have himp := implicit_zero_deriv_eq hg hφ hφ0 hzero hL2
      rw [sum_eraseIdx_cpow_eq_sum_count hφ hφ0 γC hL2] at himp
      have hc1_ne : c 1 ≠ 0 := by simpa [c, baseTaylorCoeff_one] using hg'
      let L_fac : ℂ := ∏ i : Fin d, ((L.count i).factorial : ℂ)
      let T₁ : ℂ := ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r ∈ L),
        (L.count r : ℂ) * ∑ k ∈ Finset.Icc 1 (L.length - 1),
          (descPochhammer ℂ k).eval (γC r) * α.cpow (γC r - k) *
            ∑ s : setPartitionsFin (L.erase r).length k,
              ∏ i : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart (L.erase r) s i) 0
      let T₂ : ℂ := ∑ k ∈ Finset.Icc 2 L.length, (k.factorial : ℂ) * c k *
        ∑ s : setPartitionsFin L.length k,
          ∏ i : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart L s i) 0
      have hterm1 : ∃ p₁ ∈ taylorCoeffSubring α c M, T₁ / L_fac = α.cpow ((L.map γC).sum) * p₁ := by
        dsimp only [T₁]; rw [Finset.sum_div]
        refine exists_finset_sum_mem (taylorCoeffSubring α c M) (α.cpow ((L.map γC).sum)) _ _
          fun r hr ↦ ?_
        have hrL : r ∈ L := (Finset.mem_filter.mp hr).2
        have hcr_ne : (L.count r : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (List.count_pos_iff.mpr hrL).ne'
        let Lr := L.erase r
        have hLr_len : Lr.length = M - 1 := by
          dsimp only [Lr]; rw [List.length_erase_of_mem hrL, hLlen]
        have hfac_split : L_fac = (L.count r : ℂ) * ∏ i : Fin d, ((Lr.count i).factorial : ℂ) := by
          dsimp only [L_fac, Lr]; exact_mod_cast prod_factorial_count_eq_mul_erase hrL
        rw [hfac_split, mul_div_mul_left _ _ hcr_ne, Finset.sum_div]
        refine exists_finset_sum_mem (taylorCoeffSubring α c M) (α.cpow ((L.map γC).sum)) _ _
          fun k _ ↦ ?_
        obtain ⟨z, hz⟩ := descPochhammer_eval_intCast_eq_factorial_mul (γ r) k
        have hblk : ∀ (s : setPartitionsFin Lr.length k) (m : Fin k),
            ∃ p ∈ taylorCoeffSubring α c M,
              partialDerivMultiset ψ (multisetPartOfSetPart Lr s m) 0 /
                (∏ l : Fin d, (((multisetPartOfSetPart Lr s m).count l).factorial : ℂ)) =
                  α.cpow (((multisetPartOfSetPart Lr s m).map γC).sum) * p := fun s m ↦ by
          let B := multisetPartOfSetPart Lr s m
          have hB1 : 1 ≤ B.length :=
            List.length_pos_iff_ne_nil.mpr (multisetPartOfSetPart_ne_nil Lr s m)
          have hsub : B.length ≤ Lr.length - (k - 1) := length_multisetPartOfSetPart_le_sub Lr s m
          obtain ⟨p, hp, hpeq⟩ := ih B.length (by omega) B rfl hB1
          exact ⟨p, taylorCoeffSubring_mono (by omega) hp, hpeq⟩
        obtain ⟨q_k, hq_k, hq_eq⟩ := sum_setPartitionsFin_div_prod_factorial_mem Lr hblk
        have hmem_prod : (z : ℂ) * ((α.proj)⁻¹ ^ k * q_k) ∈ taylorCoeffSubring α c M :=
          (taylorCoeffSubring α c M).mul_mem (intCast_mem (taylorCoeffSubring α c M) z)
            ((taylorCoeffSubring α c M).mul_mem
              ((taylorCoeffSubring α c M).pow_mem (inv_proj_mem_taylorCoeffSubring α c M) k) hq_k)
        refine ⟨(z : ℂ) * ((α.proj)⁻¹ ^ k * q_k), hmem_prod, ?_⟩
        have hrew : ((descPochhammer ℂ k).eval (γC r) * α.cpow (γC r - k) *
            ∑ s : setPartitionsFin Lr.length k,
              ∏ i : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart Lr s i) 0) /
            (∏ i : Fin d, ((Lr.count i).factorial : ℂ)) =
            (z : ℂ) * α.cpow (γC r - k) *
              (((k.factorial : ℂ) / (∏ i : Fin d, ((Lr.count i).factorial : ℂ))) *
                ∑ s : setPartitionsFin Lr.length k,
                  ∏ i : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart Lr s i) 0) := by
          change ((descPochhammer ℂ k).eval (γ r : ℂ) * _ * _) / _ = _; rw [hz]; ring
        rw [hrew, hq_eq]
        calc (z : ℂ) * α.cpow (γC r - k) * (α.cpow ((Lr.map γC).sum) * q_k)
            = (α.cpow (γC r - k) * α.cpow ((Lr.map γC).sum)) * ((z : ℂ) * q_k) := by ring
          _ = (α.cpow ((L.map γC).sum) * (α.proj)⁻¹ ^ k) * ((z : ℂ) * q_k) := by
              rw [cpow_sub_nat_mul_cpow_erase α γC hrL k]
          _ = α.cpow ((L.map γC).sum) * ((z : ℂ) * ((α.proj)⁻¹ ^ k * q_k)) := by ring
      have hterm2 : ∃ p₂ ∈ taylorCoeffSubring α c M, T₂ / L_fac = α.cpow ((L.map γC).sum) * p₂ := by
        dsimp only [T₂]; rw [Finset.sum_div]
        refine exists_finset_sum_mem (taylorCoeffSubring α c M) (α.cpow ((L.map γC).sum)) _ _
          fun k hk ↦ ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkM : k ≤ M := hLlen ▸ (Finset.mem_Icc.mp hk).2
        have hblk : ∀ (s : setPartitionsFin L.length k) (m : Fin k),
            ∃ p ∈ taylorCoeffSubring α c M,
              partialDerivMultiset ψ (multisetPartOfSetPart L s m) 0 /
                (∏ l : Fin d, (((multisetPartOfSetPart L s m).count l).factorial : ℂ)) =
                  α.cpow (((multisetPartOfSetPart L s m).map γC).sum) * p := fun s m ↦ by
          let B := multisetPartOfSetPart L s m
          have hB1 : 1 ≤ B.length :=
            List.length_pos_iff_ne_nil.mpr (multisetPartOfSetPart_ne_nil L s m)
          have hsub : B.length ≤ L.length - (k - 1) := length_multisetPartOfSetPart_le_sub L s m
          have hB_lt : B.length < M := by omega
          obtain ⟨p, hp, hpeq⟩ := ih B.length hB_lt B rfl hB1
          exact ⟨p, taylorCoeffSubring_mono hB_lt.le hp, hpeq⟩
        obtain ⟨q_k, hq_k, hq_eq⟩ := sum_setPartitionsFin_div_prod_factorial_mem L hblk
        refine ⟨c k * q_k,
          (taylorCoeffSubring α c M).mul_mem (coeff_mem_taylorCoeffSubring α c hk2 hkM) hq_k, ?_⟩
        have hrew : ((k.factorial : ℂ) * c k *
            ∑ s : setPartitionsFin L.length k,
              ∏ i : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart L s i) 0) / L_fac =
            c k * (((k.factorial : ℂ) / L_fac) *
              ∑ s : setPartitionsFin L.length k,
                ∏ i : Fin k, partialDerivMultiset ψ (multisetPartOfSetPart L s i) 0) := by ring
        rw [hrew, hq_eq]; ring
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := hterm1
      obtain ⟨p₂, hp₂, hp₂_eq⟩ := hterm2
      refine ⟨-(c 1)⁻¹ * (p₁ + p₂),
        (taylorCoeffSubring α c M).mul_mem
          ((taylorCoeffSubring α c M).neg_mem (inv_coeff_one_mem_taylorCoeffSubring α c M))
          ((taylorCoeffSubring α c M).add_mem hp₁ hp₂), ?_⟩
      have hlin : c 1 * partialDerivMultiset ψ L 0 = -(T₁ + T₂) := by
        dsimp only [T₁, T₂, c, ψ]; linear_combination -himp
      have hdiv : partialDerivMultiset ψ L 0 = -(c 1)⁻¹ * (T₁ + T₂) := by
        apply mul_left_cancel₀ hc1_ne; rw [hlin]; field_simp [hc1_ne]
      have hsol : partialDerivMultiset ψ L 0 / L_fac = -(c 1)⁻¹ * (T₁ / L_fac + T₂ / L_fac) := by
        rw [hdiv]; ring
      rw [hsol, hp₁_eq, hp₂_eq]; ring

private def tupleToList {d : ℕ} (n : Fin d → ℕ) : List (Fin d) :=
  (List.ofFn fun i : Fin d ↦ List.replicate (n i) i).flatten

private lemma length_tupleToList {d : ℕ} (n : Fin d → ℕ) :
    (tupleToList n).length = ∑ i : Fin d, n i := by
  rw [tupleToList, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma count_tupleToList {d : ℕ} (n : Fin d → ℕ) (j : Fin d) :
    (tupleToList n).count j = n j := by
  rw [tupleToList, List.count_flatten, List.map_ofFn, List.sum_ofFn, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [List.count_replicate, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma multisetCount_tupleToList {d : ℕ} (n : Fin d → ℕ) :
    multisetCount (tupleToList n) = n := funext (count_tupleToList n)

/-- **Multi-index Taylor-coefficient integrality.** Suppose $\gamma_i \in \mathbb{Z}$ for
$1 \le i \le d$ and $\phi : \mathbb{C}^d \to L$ is a holomorphic implicit zero of
$f(z; \mathbf{a}, \boldsymbol{\gamma}, g) = 0$ near $\mathbf{0}$ with $\phi(\mathbf{0}) = \alpha$
and $g'(\alpha^1) \neq 0$. Then for every multi-index $\mathbf{n} \in \mathbb{N}^d$ with
$\sum_{i=1}^d n_i \ge 1$,
$$\frac{\partial_{\mathbf{n}}(\phi^1)(\mathbf{0})}{\prod_{i=1}^d n_i!} \in
  \alpha^{\mathbf{n} \cdot \boldsymbol{\gamma}}
  \mathbb{Z}[(\alpha^1)^{-1}, c_1^{-1}, c_2, \ldots, c_{\Sigma \mathbf{n}}].$$ -/
theorem partialDerivTuple_div_prod_factorial_mem {d : ℕ} {g : ℂ → ℂ} {α : LogSurface}
    (γ : Fin d → ℤ) {φ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a (fun i ↦ (γ i : ℂ)) (φ a) = 0)
    {n : Fin d → ℕ} (hn : 1 ≤ ∑ i : Fin d, n i) :
    partialDerivTuple (fun a ↦ (φ a).proj) n 0 / (∏ i : Fin d, ((n i).factorial : ℂ)) ∈
      (α.cpow (∑ i : Fin d, (n i : ℂ) * (γ i : ℂ))) •
        (Algebra.adjoin ℤ ({(α.proj)⁻¹, (baseTaylorCoeff g α 1)⁻¹} ∪
          (baseTaylorCoeff g α '' Set.Icc 2 (∑ i : Fin d, n i))) : Set ℂ) := by
  let I := tupleToList n
  have hlen : I.length = ∑ i : Fin d, n i := length_tupleToList n
  obtain ⟨p, hp, hpeq⟩ :=
    partialDerivMultiset_div_prod_factorial_mem γ hg hg' hφ hφ0 hzero (hlen ▸ hn : 1 ≤ I.length)
  rw [hlen, mem_taylorCoeffSubring_iff_mem_adjoin] at hp
  have hderiv : partialDerivTuple (fun a ↦ (φ a).proj) n 0 =
      partialDerivMultiset (fun a ↦ (φ a).proj) I 0 := by
    rw [partialDerivTuple_def, partialDerivMultiset_def, multisetCount_tupleToList]
  have hfac : (∏ i : Fin d, ((n i).factorial : ℂ)) = ∏ i : Fin d, ((I.count i).factorial : ℂ) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [count_tupleToList]
  have hsum : (I.map (fun i ↦ (γ i : ℂ))).sum = ∑ i : Fin d, (n i : ℂ) * (γ i : ℂ) := by
    rw [list_map_sum_eq_sum_count]; exact Finset.sum_congr rfl fun i _ ↦ by rw [count_tupleToList]
  rw [Set.mem_smul_set]
  exact ⟨p, hp, by rw [hderiv, hfac, hpeq, hsum, smul_eq_mul]⟩

/-- Multi-index Taylor-coefficient integrality stated for complex exponent tuples
$\boldsymbol{\gamma} \in \mathbb{C}^d$ whose entries lie in the image of $\mathbb{Z}$. -/
theorem partialDerivTuple_div_prod_factorial_mem_of_int_range {d : ℕ} {g : ℂ → ℂ}
    {α : LogSurface} {γ : Fin d → ℂ} (hγ : ∀ i : Fin d, ∃ m : ℤ, γ i = m)
    {φ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0)
    {n : Fin d → ℕ} (hn : 1 ≤ ∑ i : Fin d, n i) :
    partialDerivTuple (fun a ↦ (φ a).proj) n 0 / (∏ i : Fin d, ((n i).factorial : ℂ)) ∈
      (α.cpow (∑ i : Fin d, (n i : ℂ) * γ i)) •
        (Algebra.adjoin ℤ ({(α.proj)⁻¹, (baseTaylorCoeff g α 1)⁻¹} ∪
          (baseTaylorCoeff g α '' Set.Icc 2 (∑ i : Fin d, n i))) : Set ℂ) := by
  choose γZ hγZ using hγ
  have hγ_eq : γ = fun i ↦ (γZ i : ℂ) := funext hγZ
  subst hγ_eq
  exact partialDerivTuple_div_prod_factorial_mem γZ hg hg' hφ hφ0 hzero hn

/-- Laurent-power (`zpow`) formulation of multi-index Taylor-coefficient integrality, using
$\alpha^{\mathbf{n} \cdot \boldsymbol{\gamma}} = (\alpha^1)^{\sum_{i=1}^d n_i \gamma_i}$ when
$\gamma_i \in \mathbb{Z}$. -/
theorem partialDerivTuple_div_prod_factorial_mem_zpow {d : ℕ} {g : ℂ → ℂ} {α : LogSurface}
    (γ : Fin d → ℤ) {φ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a (fun i ↦ (γ i : ℂ)) (φ a) = 0)
    {n : Fin d → ℕ} (hn : 1 ≤ ∑ i : Fin d, n i) :
    partialDerivTuple (fun a ↦ (φ a).proj) n 0 / (∏ i : Fin d, ((n i).factorial : ℂ)) ∈
      (α.proj ^ (∑ i : Fin d, (n i : ℤ) * γ i)) •
        (Algebra.adjoin ℤ ({(α.proj)⁻¹, (baseTaylorCoeff g α 1)⁻¹} ∪
          (baseTaylorCoeff g α '' Set.Icc 2 (∑ i : Fin d, n i))) : Set ℂ) := by
  have hpow : α.proj ^ (∑ i : Fin d, (n i : ℤ) * γ i) =
      α.cpow (∑ i : Fin d, (n i : ℂ) * (γ i : ℂ)) := by
    rw [← α.cpow_intCast]; congr 1; push_cast; rfl
  rw [hpow]
  exact partialDerivTuple_div_prod_factorial_mem γ hg hg' hφ hφ0 hzero hn

/-- Holomorphic Cauchy–Taylor coefficient formulation of multi-index integrality: for
$\sum_{i=1}^d n_i \ge 1$ and $\gamma_i \in \mathbb{Z}$, the multivariate Taylor coefficient
`Complex.holomorphicTaylorCoeff (fun a ↦ (φ a).proj) 0 n` lies in
$\alpha^{\mathbf{n} \cdot \boldsymbol{\gamma}}
\mathbb{Z}[(\alpha^1)^{-1}, c_1^{-1}, c_2, \ldots, c_{\Sigma \mathbf{n}}]$. -/
theorem holomorphicTaylorCoeff_mem_adjoin_int {d : ℕ} {g : ℂ → ℂ} {α : LogSurface}
    (γ : Fin d → ℤ) {φ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a (fun i ↦ (γ i : ℂ)) (φ a) = 0)
    {n : Fin d → ℕ} (hn : 1 ≤ ∑ i : Fin d, n i) :
    Complex.holomorphicTaylorCoeff (fun a ↦ (φ a).proj) 0 n ∈
      (α.cpow (∑ i : Fin d, (n i : ℂ) * (γ i : ℂ))) •
        (Algebra.adjoin ℤ ({(α.proj)⁻¹, (baseTaylorCoeff g α 1)⁻¹} ∪
          (baseTaylorCoeff g α '' Set.Icc 2 (∑ i : Fin d, n i))) : Set ℂ) := by
  have hrel := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff
    (analyticAt_proj_of_analyticAt_logVal hφ) n
  have hfac_ne : (∏ i : Fin d, ((n i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n i))
  have heq : Complex.holomorphicTaylorCoeff (fun a ↦ (φ a).proj) 0 n =
      partialDerivTuple (fun a ↦ (φ a).proj) n 0 / (∏ i : Fin d, ((n i).factorial : ℂ)) := by
    rw [partialDerivTuple_def, hrel, smul_eq_mul, MultiIndex.factorial_def, Nat.cast_prod,
      mul_div_cancel_left₀ _ hfac_ne]
  rw [heq]
  exact partialDerivTuple_div_prod_factorial_mem γ hg hg' hφ hφ0 hzero hn

/-! ### 4. Sharpness at the zero multi-index and multivariate sheet-1 non-vacuity -/

/-- **Sharpness of `1 ≤ ∑ i, n i` at $\mathbf{n} = \mathbf{0}$.** On $d = 1$ with
$\alpha = (1/2, 0, 0) \in L$, $g(z) = z - 1/2$, and $\gamma_1 = 1$, there exists a genuine
holomorphic implicit zero $\phi : \mathbb{C}^1 \to L$ satisfying all standing hypotheses of
`partialDerivTuple_div_prod_factorial_mem` at $\alpha$, yet at $\mathbf{n} = \mathbf{0}$ the value
$\frac{\partial_{\mathbf{0}}(\phi^1)(\mathbf{0})}{0!} = \frac{1}{2}$ does not belong to
$\alpha^0 \mathbb{Z}[(\alpha^1)^{-1}, c_1^{-1}, c_2, \ldots, c_0] = \mathbb{Z}$. -/
theorem not_mem_adjoin_int_at_zero_multiIndex :
    let α : LogSurface := ⟨1 / 2, 0, 0, by positivity, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    let g : ℂ → ℂ := fun z ↦ z - 1 / 2
    let γ : Fin 1 → ℤ := fun _ ↦ 1
    let n : Fin 1 → ℕ := 0
    ∃ φ : (Fin 1 → ℂ) → LogSurface,
      AnalyticAt ℂ g α.proj ∧ g α.proj = 0 ∧ deriv g α.proj ≠ 0 ∧
      AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0 ∧ φ 0 = α ∧
      (∀ᶠ a in 𝓝 0, perturbedBaseFun g a (fun i ↦ (γ i : ℂ)) (φ a) = 0) ∧
      partialDerivTuple (fun a ↦ (φ a).proj) n 0 / (∏ i : Fin 1, ((n i).factorial : ℂ)) ∉
        (α.cpow (∑ i : Fin 1, (n i : ℂ) * (γ i : ℂ))) •
          (Algebra.adjoin ℤ ({(α.proj)⁻¹, (baseTaylorCoeff g α 1)⁻¹} ∪
            (baseTaylorCoeff g α '' Set.Icc 2 (∑ i : Fin 1, n i))) : Set ℂ) := by
  let α : LogSurface := ⟨1 / 2, 0, 0, by positivity, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  let g : ℂ → ℂ := fun z ↦ z - 1 / 2
  let γ : Fin 1 → ℤ := fun _ ↦ 1
  let n : Fin 1 → ℕ := 0
  have hproj : α.proj = 1 / 2 := by rw [LogSurface.proj_eq_polar]; dsimp only [α]; norm_num
  have hg : AnalyticAt ℂ g α.proj := analyticAt_id.sub analyticAt_const
  have hg0 : g α.proj = 0 := by simp [g, hproj]
  have hderiv1 : deriv g α.proj = 1 := ((hasDerivAt_id α.proj).sub_const (1 / 2 : ℂ)).deriv
  have hg' : deriv g α.proj ≠ 0 := by rw [hderiv1]; exact one_ne_zero
  obtain ⟨U, φ, hU_open, h0U, hφ_an, hφ0, hzero_U⟩ :=
    exists_holomorphic_implicit_zero g α (fun i ↦ (γ i : ℂ)) hg hg0 hg'
  have hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0 := hφ_an 0 h0U
  have hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a (fun i ↦ (γ i : ℂ)) (φ a) = 0 :=
    Filter.eventually_of_mem (hU_open.mem_nhds h0U) hzero_U
  refine ⟨φ, hg, hg0, hg', hφ, hφ0, hzero, fun hmem ↦ ?_⟩
  have hlhs : partialDerivTuple (fun a ↦ (φ a).proj) n 0 /
      (∏ i : Fin 1, ((n i).factorial : ℂ)) = 1 / 2 := by
    rw [partialDerivTuple_def]
    change partialDerivVec ℂ (0 : MultiIndex 1) (fun a ↦ (φ a).proj) 0 / _ = 1 / 2
    rw [partialDerivVec_zero, hφ0, hproj]; simp [n]
  rw [hlhs, show (∑ i : Fin 1, (n i : ℂ) * (γ i : ℂ)) = 0 by simp [n],
    show (∑ i : Fin 1, n i) = 0 by simp [n], α.cpow_zero, one_smul] at hmem
  change (1 / 2 : ℂ) ∈ Algebra.adjoin ℤ _ at hmem
  rw [← mem_taylorCoeffSubring_iff_mem_adjoin] at hmem
  have hsub : taylorCoeffSubring α (baseTaylorCoeff g α) 0 ≤ (⊥ : Subring ℂ) := by
    rw [taylorCoeffSubring_def, Subring.closure_le]
    intro z hz
    rcases hz with hz1 | ⟨k, hk, rfl⟩
    · rcases hz1 with rfl | hsingle
      · rw [hproj, show (1 / 2 : ℂ)⁻¹ = ((2 : ℤ) : ℂ) by norm_num]
        exact intCast_mem (⊥ : Subring ℂ) 2
      · rw [Set.mem_singleton_iff.mp hsingle, baseTaylorCoeff_one, hderiv1, inv_one]
        exact (⊥ : Subring ℂ).one_mem
    · exact absurd hk.1 (by have := hk.2; omega)
  obtain ⟨m, hm⟩ := Subring.mem_bot.mp (hsub hmem)
  have hre : (m : ℝ) = 1 / 2 := by simpa using congrArg Complex.re hm
  have hm_int : 2 * m = 1 :=
    Int.cast_injective (show ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by push_cast; linarith)
  omega

/-- Concrete non-vacuity check at total order $\sum_{i=1}^2 n_i = 2$ on the non-principal sheet
$n_{\mathrm{sheet}} = 1$ of `LogSurface`, for the nonlinear base function $g(z) = z^2 + z - 2$ at
$\alpha = (1, 0, 1)$, mixed integer exponents $\boldsymbol{\gamma} = (1, -2)$, and multi-index
$\mathbf{n} = (1, 1)$. -/
theorem partialDerivTuple_div_prod_factorial_mem_witness_two :
    let α : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    let g : ℂ → ℂ := fun z ↦ z ^ 2 + z - 2
    let γ : Fin 2 → ℤ := ![1, -2]
    let n : Fin 2 → ℕ := ![1, 1]
    ∃ φ : (Fin 2 → ℂ) → LogSurface,
      AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0 ∧ φ 0 = α ∧
      (∀ᶠ a in 𝓝 0, perturbedBaseFun g a (fun i ↦ (γ i : ℂ)) (φ a) = 0) ∧
      Complex.holomorphicTaylorCoeff (fun a ↦ (φ a).proj) 0 n ∈
        (α.cpow (∑ i : Fin 2, (n i : ℂ) * (γ i : ℂ))) •
          (Algebra.adjoin ℤ ({(α.proj)⁻¹, (baseTaylorCoeff g α 1)⁻¹} ∪
            (baseTaylorCoeff g α '' Set.Icc 2 (∑ i : Fin 2, n i))) : Set ℂ) := by
  let α : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  let g : ℂ → ℂ := fun z ↦ z ^ 2 + z - 2
  let γ : Fin 2 → ℤ := ![1, -2]
  let n : Fin 2 → ℕ := ![1, 1]
  have hproj : α.proj = 1 := by rw [LogSurface.proj_eq_polar]; dsimp only [α]; norm_num
  have hg : AnalyticAt ℂ g α.proj :=
    ((analyticAt_id.pow 2).add analyticAt_id).sub analyticAt_const
  have hg0 : g α.proj = 0 := by simp [g, hproj]; norm_num
  have hg' : deriv g α.proj ≠ 0 := by
    have hd : HasDerivAt g (2 * α.proj ^ (2 - 1) + 1) α.proj :=
      ((hasDerivAt_pow 2 α.proj).fun_add (hasDerivAt_id α.proj)).sub_const (2 : ℂ)
    rw [hd.deriv, hproj]; norm_num
  obtain ⟨U, φ, hU_open, h0U, hφ_an, hφ0, hzero_U⟩ :=
    exists_holomorphic_implicit_zero g α (fun i ↦ (γ i : ℂ)) hg hg0 hg'
  have hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0 := hφ_an 0 h0U
  have hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a (fun i ↦ (γ i : ℂ)) (φ a) = 0 :=
    Filter.eventually_of_mem (hU_open.mem_nhds h0U) hzero_U
  exact ⟨φ, hφ, hφ0, hzero, holomorphicTaylorCoeff_mem_adjoin_int γ hg hg' hφ hφ0 hzero (by decide)⟩

end Papers.arxiv_2103_07831
