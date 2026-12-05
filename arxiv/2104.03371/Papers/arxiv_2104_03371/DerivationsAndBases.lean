module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasyli A. Chupordia, Leonid A. Kurdachenko,
   Igor Ya. Subbotin, "On Leibniz algebras with maximal cyclic subalgebras", arXiv:2104.03371v1,
   https://arxiv.org/abs/2104.03371. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03371.CyclicSubalgebras

/-!
# Derivations, Cyclic Nilpotent Bases, Right Derivations, and Lemmas 2–6

This module formalizes the derivation, upper-central invariance, cyclic nilpotent basis, and right
derivation results of Section 2 (Lemmas 2–6 and Corollary 1) of Vasyli A. Chupordia,
Leonid A. Kurdachenko, and Igor Ya. Subbotin,
*"On Leibniz algebras with maximal cyclic subalgebras"* (`arXiv:2104.03371v1`).

## Main declarations

- `Papers.arxiv_2104_03371.leftMulDeriv_identities`: left-multiplication derivation identities
  `\beta \textbf{l}_a = \textbf{l}_{\beta a}`, `\textbf{l}_a + \textbf{l}_b = \textbf{l}_{a + b}`,
  and `[\textbf{l}_a, \textbf{l}_b] = \textbf{l}_{[a, b]}` (`main.tex`, line 233).
- `Papers.arxiv_2104_03371.lemma2_derivation_centers`,
  `Papers.arxiv_2104_03371.corollary1_derivation_upperCentralSeries`: Lemma 2 and Corollary 1
  (``, `main.tex`, lines 237–264) proving that every derivation stabilizes
  `\zeta^{left}(L)`, `\zeta^{right}(L)`, `\zeta(L)`, and `\zeta_\alpha(L)` for every ordinal
  `\alpha`.
- `Papers.arxiv_2104_03371.CyclicNilpotentBasis`,
  `Papers.arxiv_2104_03371.exists_cyclicNilpotentBasis_of_isCyclic_isNilpotent`: standard basis
  `\{a_1, \ldots, a_n\}` of a finite-dimensional cyclic nilpotent left Leibniz algebra and its
  existence theorem (`\cite[Theorem 1.1]{CKSu2017}`, `main.tex`, lines 267, 385, 467, 549, 622).
- `Papers.arxiv_2104_03371.lemma3_derivation_cyclic_nilpotent`: Lemma 3 (``,
  `main.tex`, lines 266–345) giving the upper-triangular action of any derivation on a cyclic
  nilpotent left Leibniz algebra.
- `Papers.arxiv_2104_03371.RightDerivation`, `Papers.arxiv_2104_03371.rightMulDeriv`,
  `Papers.arxiv_2104_03371.rightMulDeriv_identities`: right derivations and right multiplication
  `\textbf{r}_a` (`main.tex`, lines 349–356).
- `Papers.arxiv_2104_03371.lemma4_rightDerivation_centers_and_kernel`,
  `Papers.arxiv_2104_03371.lemma5_rightDerivation_cyclic_nilpotent`: Lemma 4 (``,
  `main.tex`, lines 359–372) and Lemma 5 (`main.tex`, lines 375–382).
- `Papers.arxiv_2104_03371.idealLeftMulDeriv`,
  `Papers.arxiv_2104_03371.lemma6_leibnizKernel_eq`,
  `Papers.arxiv_2104_03371.leibnizKernel_eq_span_tail_of_codim_one`: ideal left-multiplication
  derivations and Lemma 6 (``, `main.tex`, lines 401–415).
-/

@[expose] public section

namespace Papers.arxiv_2104_03371

open scoped BigOperators

universe u v

/-! ### Derivations, Lemma 2, and Corollary 1 -/

section DerivationsAndCenters

variable {F : Type u} {L : Type v} [CommRing F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Left multiplication identities `\beta \textbf{l}_a = \textbf{l}_{\beta a}`,
`\textbf{l}_a + \textbf{l}_b = \textbf{l}_{a + b}`, and
`[\textbf{l}_a, \textbf{l}_b] = \textbf{l}_{[a, b]}` (`main.tex`, line 233). -/
theorem leftMulDeriv_identities (a b : L) (β : F) :
    β • LeftLeibnizAlgebra.leftMulDeriv F L a = LeftLeibnizAlgebra.leftMulDeriv F L (β • a) ∧
    LeftLeibnizAlgebra.leftMulDeriv F L a + LeftLeibnizAlgebra.leftMulDeriv F L b =
      LeftLeibnizAlgebra.leftMulDeriv F L (a + b) ∧
    ⁅LeftLeibnizAlgebra.leftMulDeriv F L a, LeftLeibnizAlgebra.leftMulDeriv F L b⁆ =
      LeftLeibnizAlgebra.leftMulDeriv F L ⁅a, b⁆ :=
  ⟨(map_smul (LeftLeibnizAlgebra.leftMulDeriv F L) β a).symm,
   (map_add (LeftLeibnizAlgebra.leftMulDeriv F L) a b).symm,
   ((LeftLeibnizAlgebra.leftMulDeriv F L).map_lie a b).symm⟩

/-- **Lemma 2** (`main.tex`, lines 237–253):
Let `L` be a left Leibniz algebra and `f` be a derivation of `L`. Then
`f(\zeta^{left}(L)) ≤ \zeta^{left}(L)`, `f(\zeta^{right}(L)) ≤ \zeta^{right}(L)`, and
`f(\zeta(L)) ≤ \zeta(L)`. -/
theorem lemma2_derivation_centers (f : LeftLeibnizDerivation F L) :
    (∀ z ∈ LeftLeibnizAlgebra.leftCenter F L, f z ∈ LeftLeibnizAlgebra.leftCenter F L) ∧
    (∀ z ∈ LeftLeibnizAlgebra.rightCenter F L, f z ∈ LeftLeibnizAlgebra.rightCenter F L) ∧
    (∀ z ∈ LeftLeibnizAlgebra.center F L, f z ∈ LeftLeibnizAlgebra.center F L) :=
  ⟨fun z hz ↦ LeftLeibnizDerivation.leftCenter_isDInvariant ⊤ f (LieSubalgebra.mem_top f) z hz,
   fun z hz ↦ LeftLeibnizDerivation.rightCenter_isDInvariant ⊤ f (LieSubalgebra.mem_top f) z hz,
   fun z hz ↦ LeftLeibnizDerivation.center_isDInvariant ⊤ f (LieSubalgebra.mem_top f) z hz⟩

/-- **Corollary 1** (``, `main.tex`, lines 261–264):
Let `L` be a left Leibniz algebra and `f` be a derivation of `L`. Then
`f(\zeta_\alpha(L)) ≤ \zeta_\alpha(L)` for every ordinal `\alpha`. -/
theorem corollary1_derivation_upperCentralSeries (f : LeftLeibnizDerivation F L)
    (α : Ordinal.{v}) :
    ∀ z ∈ LeftLeibnizAlgebra.upperCentralSeries F L α,
      f z ∈ LeftLeibnizAlgebra.upperCentralSeries F L α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro z hz
    rw [LeftLeibnizAlgebra.upperCentralSeries_zero, LeftLeibnizIdeal.mem_bot] at hz ⊢
    rw [hz, map_zero]
  | add_one α ih =>
    intro z hz
    rw [LeftLeibnizAlgebra.mem_upperCentralSeries_add_one_iff] at hz ⊢
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · have h1 : f ⁅y, z⁆ ∈ LeftLeibnizAlgebra.upperCentralSeries F L α := ih ⁅y, z⁆ (hz.1 y)
      rw [f.map_lie] at h1
      have h2 : ⁅f y, z⁆ ∈ LeftLeibnizAlgebra.upperCentralSeries F L α := hz.1 (f y)
      have hsub := sub_mem h1 h2
      rwa [add_sub_cancel_left] at hsub
    · have h1 : f ⁅z, y⁆ ∈ LeftLeibnizAlgebra.upperCentralSeries F L α := ih ⁅z, y⁆ (hz.2 y)
      rw [f.map_lie] at h1
      have h2 : ⁅z, f y⁆ ∈ LeftLeibnizAlgebra.upperCentralSeries F L α := hz.2 (f y)
      have hsub := sub_mem h1 h2
      rwa [add_sub_cancel_right] at hsub
  | limit o ho ih =>
    intro z hz
    rw [LeftLeibnizAlgebra.upperCentralSeries_def,
      LeftLeibnizAlgebra.mem_upperDCentralSeries_limit_iff L _ le_rfl ho] at hz ⊢
    obtain ⟨μ, hμ, hzμ⟩ := hz
    exact ⟨μ, hμ, ih μ hμ z hzμ⟩

end DerivationsAndCenters

/-! ### Standard Cyclic Nilpotent Basis and Lemma 3 -/

section CyclicNilpotentBasisAndLemma3

variable (F : Type u) (L : Type v) [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- A standard cyclic nilpotent basis `\{a_1, \ldots, a_n\}` of a left Leibniz algebra `L` of
dimension `n` over `F` (`main.tex`, lines 83, 267, 376, 385):
`[a_1, a_1] = a_2`, `[a_1, a_{j - 1}] = a_j` (`3 ≤ j ≤ n`), `[a_1, a_n] = 0`, and `[a_m, a_k] = 0`
for all `m > 1`, `1 ≤ k ≤ n`. -/
structure CyclicNilpotentBasis (n : ℕ) where
  /-- Underlying `F`-module basis indexed by `Fin n` (`0`-indexed: `basis ⟨j - 1, _⟩ = a_j`). -/
  basis : Module.Basis (Fin n) F L
  /-- Left multiplication by `a_1 = basis ⟨0, _⟩` shifts `a_k` to `a_{k + 1}` for `k + 1 < n`
  and annihilates `a_n`. -/
  lie_zero_left : ∀ (j : Fin n) (h0 : 0 < n),
    ⁅basis ⟨0, h0⟩, basis j⁆ =
      if h : j.1 + 1 < n then basis ⟨j.1 + 1, h⟩ else 0
  /-- For `m > 0` (`m + 1 > 1`), `[a_{m + 1}, a_{k + 1}] = 0`. -/
  lie_pos_left : ∀ (m k : Fin n), 0 < m.1 → ⁅basis m, basis k⁆ = 0

namespace CyclicNilpotentBasis

variable {F L} {n : ℕ} (b : CyclicNilpotentBasis F L n)

/-- `1`-indexed basis element `a_j` (`1 ≤ j ≤ n`, returning `0` outside `[1, n]`). -/
noncomputable def elem (j : ℕ) : L :=
  if h : 1 ≤ j ∧ j ≤ n then b.basis ⟨j - 1, by omega⟩ else 0

theorem elem_of_mem {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    b.elem j = b.basis ⟨j - 1, by omega⟩ :=
  dite_eq_left ⟨hj1, hjn⟩

theorem elem_of_notMem {j : ℕ} (hj : ¬(1 ≤ j ∧ j ≤ n)) :
    b.elem j = 0 :=
  dite_eq_right hj

theorem elem_eq_basis (i : Fin n) : b.elem (i.1 + 1) = b.basis i := by
  rw [b.elem_of_mem (by omega) (by omega)]
  congr 1

theorem basis_eq_elem (i : Fin n) : b.basis i = b.elem (i.1 + 1) :=
  (b.elem_eq_basis i).symm

@[simp] theorem elem_zero : b.elem 0 = 0 := by simp [elem]

theorem elem_of_gt {j : ℕ} (hj : n < j) : b.elem j = 0 :=
  b.elem_of_notMem (by omega)

/-- `[a_1, a_k] = a_{k + 1}` for `1 ≤ k` and `k < n` (`main.tex`, line 267). -/
theorem lie_elem_one_of_lt {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ⁅b.elem 1, b.elem k⁆ = b.elem (k + 1) := by
  have h0 : 0 < n := by omega
  have hlt : (k - 1) + 1 < n := by omega
  rw [b.elem_of_mem le_rfl h0, b.elem_of_mem hk1 hkn.le, b.elem_of_mem (by omega) hkn,
    b.lie_zero_left ⟨k - 1, by omega⟩ h0, dite_eq_left hlt]
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- `[a_1, a_1] = a_2` when `2 ≤ n` (`main.tex`, line 267). -/
theorem lie_elem_one_one (hn : 2 ≤ n) : ⁅b.elem 1, b.elem 1⁆ = b.elem 2 :=
  b.lie_elem_one_of_lt le_rfl (by omega)

/-- `[a_1, a_{j - 1}] = a_j` for `3 ≤ j ≤ n` (`main.tex`, line 267). -/
theorem lie_elem_one_pred {j : ℕ} (hj3 : 3 ≤ j) (hjn : j ≤ n) :
    ⁅b.elem 1, b.elem (j - 1)⁆ = b.elem j := by
  have h1 : 1 ≤ j - 1 := by omega
  have h2 : j - 1 < n := by omega
  have h3 : j - 1 + 1 = j := by omega
  rw [b.lie_elem_one_of_lt h1 h2, h3]

/-- `[a_1, a_n] = 0` (`main.tex`, line 267). -/
@[simp] theorem lie_elem_one_last : ⁅b.elem 1, b.elem n⁆ = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp
  · have hnot : ¬((n - 1) + 1 < n) := by omega
    rw [b.elem_of_mem le_rfl h0, b.elem_of_mem h0 le_rfl,
      b.lie_zero_left ⟨n - 1, by omega⟩ h0, dite_eq_right hnot]

/-- `[a_m, a_k] = 0` for all `m > 1` (`main.tex`, line 267). -/
@[simp] theorem lie_elem_of_one_lt {m : ℕ} (hm : 1 < m) (k : ℕ) :
    ⁅b.elem m, b.elem k⁆ = 0 := by
  by_cases hmn : m ≤ n
  · by_cases hk : 1 ≤ k ∧ k ≤ n
    · rw [b.elem_of_mem (by omega) hmn, b.elem_of_mem hk.1 hk.2]
      have hm1 : 0 < (⟨m - 1, by omega⟩ : Fin n).1 := by dsimp; omega
      exact b.lie_pos_left ⟨m - 1, by omega⟩ ⟨k - 1, by omega⟩ hm1
    · rw [b.elem_of_notMem hk, LeftLeibnizRing.lie_zero]
  · rw [b.elem_of_gt (by omega), LeftLeibnizRing.zero_lie]

/-- For every `1 ≤ k ≤ n`, `b.elem k = \textbf{ln}_k(a_1)`. -/
theorem elem_eq_ln {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    b.elem k = ln k (b.elem 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1; clear hk1
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hmn : m + 1 < n := by omega
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, ln_succ_of_pos hm1, ← ih hmn.le,
      b.lie_elem_one_of_lt hm1 hmn]

/-- Every element `a_m` with `m > 1` lies in `\zeta^{left}(L)`, so `[a_m, x] = 0` for all
`x ∈ L`. -/
theorem lie_elem_left_eq_zero {m : ℕ} (hm : 1 < m) (x : L) : ⁅b.elem m, x⁆ = 0 := by
  rw [← b.basis.sum_repr x, lie_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [LeftLeibnizAlgebra.lie_smul, b.basis_eq_elem i, b.lie_elem_of_one_lt hm, smul_zero]

/-- For every `2 ≤ j ≤ n`, `a_j = [a_1, a_{j - 1}]` belongs to `\textbf{Leib}(L)`. -/
theorem elem_mem_leibnizKernel {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    b.elem j ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
  rw [b.elem_eq_ln (by omega) hjn]
  exact ln_mem_leibnizKernel (F := F) (by omega) (b.elem 1)

/-- Expansion of any element `x ∈ L` in the `1`-indexed basis `b.elem 1, \ldots, b.elem n`. -/
theorem sum_Icc_elem_repr (x : L) :
    ∑ j ∈ Finset.Icc 1 n,
      (if h : 1 ≤ j ∧ j ≤ n then b.basis.repr x ⟨j - 1, by omega⟩ else 0) • b.elem j = x := by
  conv_rhs => rw [← b.basis.sum_repr x]
  refine (Finset.sum_bij (fun (i : Fin n) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (Nat.add_right_cancel h))
    (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩, Finset.mem_univ _,
      by dsimp; have := (Finset.mem_Icc.mp hj).1; omega⟩)
    fun i _ ↦ ?_).symm
  have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by omega⟩
  simp [hi, b.elem_eq_basis]

/-- In an algebra with a `CyclicNilpotentBasis F L n`, the Leibniz kernel `\textbf{Leib}(L)` is
spanned by `\{a_2, \ldots, a_n\}` (`main.tex`, lines 279, 381, 469). -/
theorem leibnizKernel_eq_span_tail :
    LeftLeibnizAlgebra.leibnizKernel F L =
      Submodule.span F (b.elem '' Set.Icc 2 n) := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hbr : ∀ i j : Fin n,
        ⁅(b.basis.repr x i) • b.basis i, (b.basis.repr x j) • b.basis j⁆ ∈
          Submodule.span F (b.elem '' Set.Icc 2 n) := fun i j ↦ by
      rw [LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, b.basis_eq_elem i,
        b.basis_eq_elem j]
      rcases eq_or_lt_of_le (show 1 ≤ i.1 + 1 by omega) with hi1 | hi1
      · rw [← hi1]
        rcases lt_or_ge (j.1 + 1) n with hjn | hjn
        · rw [b.lie_elem_one_of_lt (by omega) hjn]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨j.1 + 2, ⟨by omega, by omega⟩, rfl⟩))
        · have hjeq : j.1 + 1 = n := by omega
          rw [hjeq, b.lie_elem_one_last, smul_zero, smul_zero]
          exact Submodule.zero_mem _
      · rw [b.lie_elem_of_one_lt hi1, smul_zero, smul_zero]
        exact Submodule.zero_mem _
    change ⁅x, x⁆ ∈ Submodule.span F (b.elem '' Set.Icc 2 n)
    rw [← b.basis.sum_repr x, sum_lie]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [lie_sum]
    exact Submodule.sum_mem _ fun j _ ↦ hbr i j
  · rw [Submodule.span_le]
    rintro _ ⟨j, ⟨hj2, hjn⟩, rfl⟩
    exact b.elem_mem_leibnizKernel hj2 hjn

end CyclicNilpotentBasis

variable {F L}

/-- Structure theorem for finite-dimensional cyclic nilpotent left Leibniz algebras
(`\cite[Theorem 1.1]{CKSu2017}`, `main.tex`, lines 385, 467, 549, 622):
Every finite-dimensional cyclic nilpotent left Leibniz algebra `L` of dimension `n ≥ 1` over a
field `F` admits a `CyclicNilpotentBasis F L n` with `a_k = \textbf{ln}_k(a)`. -/
theorem exists_cyclicNilpotentBasis_of_isCyclic_isNilpotent
    (hcyc : IsCyclicLeibniz F L) (hnil : IsNilpotent F L) {n : ℕ}
    (hn : Module.finrank F L = n) :
    Nonempty (CyclicNilpotentBasis F L n) := by
  classical
  obtain ⟨a, ha⟩ := hcyc
  obtain ⟨c, hc⟩ := hnil
  have hln_zero : ∀ t ≥ c + 1, ln t a = 0 := fun t ht ↦ by
    have ht1 : 1 ≤ t := by omega
    have hmem : ln t a ∈ LeftLeibnizAlgebra.lowerCentralSeries F L (t : Ordinal.{v}) :=
      ln_mem_lowerCentralSeries ht1 a
    have hle : ((c + 1 : ℕ) : Ordinal.{v}) ≤ (t : Ordinal.{v}) := by exact_mod_cast ht
    have hmem' : ln t a ∈
        LeftLeibnizAlgebra.lowerCentralSeries F L ((c + 1 : ℕ) : Ordinal.{v}) :=
      LeftLeibnizAlgebra.lowerDCentralSeries_antitone L _ hle hmem
    rw [hc] at hmem'
    exact (Submodule.mem_bot F).mp hmem'
  have hex : ∃ m : ℕ, ln (m + 1) a = 0 := ⟨c, hln_zero (c + 1) le_rfl⟩
  let m₀ := Nat.find hex
  have hm₀_zero : ln (m₀ + 1) a = 0 := Nat.find_spec hex
  have hm₀_ne : ∀ k < m₀, ln (k + 1) a ≠ 0 := fun k hk ↦ Nat.find_min hex hk
  have hln_gt : ∀ t ≥ m₀ + 1, ln t a = 0 :=
    fun t ht ↦ ln_eq_zero_of_ge (Nat.succ_le_succ (Nat.zero_le m₀)) ht hm₀_zero
  let v : Fin m₀ → L := fun i ↦ ln (i.1 + 1) a
  have hspan_v : Submodule.span F (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← LeftLeibnizSubalgebra.top_toSubmodule, ← ha, prop1_iii a, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rcases lt_or_ge k (m₀ + 1) with hlt | hge
    · exact Submodule.subset_span ⟨⟨k - 1, by omega⟩, by simp [v, Nat.sub_add_cancel hk]⟩
    · rw [hln_gt k hge]; exact Submodule.zero_mem _
  have hlin_v : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnot
    push Not at hnot
    have hex_i : ∃ k : ℕ, ∃ hk : k < m₀, g ⟨k, hk⟩ ≠ 0 := by
      obtain ⟨i, hi⟩ := hnot; exact ⟨i.1, i.2, hi⟩
    let r := Nat.find hex_i
    obtain ⟨hr_lt, hgr_ne⟩ := Nat.find_spec hex_i
    have hgr_min : ∀ k < r, ∀ hk : k < m₀, g ⟨k, hk⟩ = 0 := fun k hkr hk ↦
      Classical.not_not.mp fun hne ↦ Nat.find_min hex_i hkr ⟨hk, hne⟩
    let L_a : Module.End F L := LeftLeibnizAlgebra.leftMul F L a
    have hLa_pow : ∀ (d : ℕ) (k : ℕ), 1 ≤ k → (L_a ^ d) (ln k a) = ln (k + d) a := by
      intro d
      induction d with
      | zero => intro k _; simp
      | succ d ih =>
        intro k hk
        rw [pow_succ', mul_apply_eq_comp, ih k hk]
        change ⁅a, ln (k + d) a⁆ = ln (k + (d + 1)) a
        rw [← add_assoc, ln_succ_of_pos (hk.trans (Nat.le_add_right k d))]
    have happly := congrArg (L_a ^ (m₀ - 1 - r)) hg
    rw [map_zero, map_sum] at happly
    have hsum_eq : ∑ i : Fin m₀, (L_a ^ (m₀ - 1 - r)) (g i • v i) =
        g ⟨r, hr_lt⟩ • ln m₀ a := by
      rw [Finset.sum_eq_single ⟨r, hr_lt⟩]
      · rw [map_smul, hLa_pow (m₀ - 1 - r) (r + 1) (by omega)]
        congr 2; omega
      · intro i _ hir
        rw [map_smul, hLa_pow (m₀ - 1 - r) (i.1 + 1) (by omega)]
        rcases lt_trichotomy i.1 r with hlt | heq | hgt
        · rw [hgr_min i.1 hlt i.2, zero_smul]
        · exact False.elim (hir (Fin.ext heq))
        · rw [hln_gt (i.1 + 1 + (m₀ - 1 - r)) (by omega), smul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum_eq] at happly
    have hm₀_pos : 0 < m₀ := by omega
    have hln_m₀_ne : ln m₀ a ≠ 0 := by
      simpa [Nat.sub_add_cancel hm₀_pos] using hm₀_ne (m₀ - 1) (by omega)
    exact hgr_ne ((smul_eq_zero.mp happly).resolve_right hln_m₀_ne)
  let bv : Module.Basis (Fin m₀) F L := Module.Basis.mk hlin_v hspan_v.ge
  have hm₀_eq_n : m₀ = n := by
    have hfr := Module.finrank_eq_card_basis bv
    rw [hn, Fintype.card_fin] at hfr
    exact hfr.symm
  subst hm₀_eq_n
  exact ⟨{
    basis := bv
    lie_zero_left := fun j _ ↦ by
      simp only [bv, Module.Basis.coe_mk, v, zero_add]
      rw [ln_one, ← ln_succ_of_pos (show 1 ≤ j.1 + 1 by omega)]
      split_ifs with h
      · rfl
      · have hjeq : j.1 + 1 = m₀ := by omega
        rw [hjeq, hm₀_zero]
    lie_pos_left := fun m k hm ↦ by
      simp only [bv, Module.Basis.coe_mk, v]
      exact (prop1_i a (Nat.succ_lt_succ hm)).1
  }⟩

/-- **Lemma 3** (``, `main.tex`, lines 266–345):
Let `L` be a cyclic nilpotent left Leibniz algebra over a field `F` with standard basis
`b : CyclicNilpotentBasis F L n` (`a_1, \ldots, a_n`). If `f` is a derivation of `L` with
`f(a_1) = \sum_{j = 1}^n \gamma_j a_j`, then for every `1 ≤ k ≤ n`:
`f(a_k) = k \gamma_1 a_k + \sum_{j = k + 1}^n \gamma_{j - k + 1} a_j`. -/
theorem lemma3_derivation_cyclic_nilpotent {n : ℕ} (b : CyclicNilpotentBasis F L n)
    (f : LeftLeibnizDerivation F L) (γ : ℕ → F)
    (hγ : f (b.elem 1) = ∑ j ∈ Finset.Icc 1 n, γ j • b.elem j)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    f (b.elem k) =
      ((k : F) * γ 1) • b.elem k +
        ∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • b.elem j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1; clear hk1
  induction m with
  | zero =>
    rw [zero_add, Nat.cast_one, one_mul, hγ]
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [hsplit, Finset.sum_insert hnot]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hmn : m + 1 < n := by omega
    have hstep : b.elem (m + 1 + 1) = ⁅b.elem 1, b.elem (m + 1)⁆ :=
      (b.lie_elem_one_of_lt hm1 hmn).symm
    rw [hstep, f.map_lie, ih hmn.le]
    have hleft : ⁅f (b.elem 1), b.elem (m + 1)⁆ = γ 1 • b.elem (m + 1 + 1) := by
      rw [hγ, sum_lie]
      have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [Finset.sum_eq_single 1]
      · simp [b.lie_elem_one_of_lt hm1 hmn]
      · intro j hj hj1
        have hj' : 1 < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 (Ne.symm hj1)
        simp [b.lie_elem_of_one_lt hj']
      · intro hnot; exact False.elim (hnot h1mem)
    have hright : ⁅b.elem 1, (((m + 1 : ℕ) : F) * γ 1) • b.elem (m + 1) +
        ∑ j ∈ Finset.Icc (m + 1 + 1) n, γ (j - (m + 1) + 1) • b.elem j⁆ =
        (((m + 1 : ℕ) : F) * γ 1) • b.elem (m + 1 + 1) +
          ∑ j ∈ Finset.Icc (m + 1 + 1 + 1) n, γ (j - (m + 1 + 1) + 1) • b.elem j := by
      rw [LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.lie_smul,
        b.lie_elem_one_of_lt hm1 hmn]
      congr 1
      rw [lie_sum]
      by_cases hle : m + 1 + 1 ≤ n
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [Finset.sum_Icc_succ_top (by omega : m + 1 + 1 ≤ n' + 1)]
        simp only [LeftLeibnizAlgebra.lie_smul, b.lie_elem_one_last, smul_zero, add_zero]
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            by have := (Finset.mem_Icc.mp hj).2; omega⟩)
          (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
          (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            by have := (Finset.mem_Icc.mp hj).2; omega⟩,
            by have := (Finset.mem_Icc.mp hj).1; omega⟩)
          fun j hj ↦ ?_
        have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        have hjn : j < n' + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [b.lie_elem_one_of_lt hj1 hjn]
        congr 2
        have := (Finset.mem_Icc.mp hj).1; omega
      · have hemp1 : Finset.Icc (m + 1 + 1) n = ∅ := Finset.Icc_eq_empty hle
        have hemp2 : Finset.Icc (m + 1 + 1 + 1) n = ∅ :=
          Finset.Icc_eq_empty (by omega)
        simp [hemp1, hemp2]
    rw [hleft, hright, ← hstep, ← add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

end CyclicNilpotentBasisAndLemma3

/-! ### Right Multiplication `\textbf{r}_a`, Right Derivations, Lemma 4, and Lemma 5 -/

section RightDerivations

variable (F : Type u) (L : Type v) [CommRing F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- An `F`-linear right derivation of a left Leibniz `F`-algebra `L` (`main.tex`, line 355),
satisfying `g([x, y]) = [x, g(y)] - [y, g(x)]`. -/
structure RightDerivation extends L →ₗ[F] L where
  /-- The right derivation identity `g([x, y]) = [x, g(y)] - [y, g(x)]`. -/
  map_lie_right' : ∀ x y : L, toLinearMap ⁅x, y⁆ = ⁅x, toLinearMap y⁆ - ⁅y, toLinearMap x⁆

namespace RightDerivation

variable {F L}

attribute [coe] RightDerivation.toLinearMap

instance instCoeOutLinearMap : CoeOut (RightDerivation F L) (L →ₗ[F] L) :=
  ⟨RightDerivation.toLinearMap⟩

instance instFunLike : FunLike (RightDerivation F L) L L where
  coe g := g.toFun
  coe_injective g₁ g₂ h := by cases g₁; cases g₂; congr; exact LinearMap.ext (congrFun h)

instance instLinearMapClass : LinearMapClass (RightDerivation F L) F L L where
  map_add g x y := g.toLinearMap.map_add x y
  map_smulₛₗ g r x := g.toLinearMap.map_smul r x

@[simp] theorem map_lie_right (g : RightDerivation F L) (x y : L) :
    g ⁅x, y⁆ = ⁅x, g y⁆ - ⁅y, g x⁆ := g.map_lie_right' x y

@[ext] theorem ext {g₁ g₂ : RightDerivation F L} (h : ∀ x, g₁ x = g₂ x) : g₁ = g₂ :=
  DFunLike.ext g₁ g₂ h

instance instZero : Zero (RightDerivation F L) :=
  ⟨⟨0, fun _ _ ↦ by simp⟩⟩

instance instAdd : Add (RightDerivation F L) :=
  ⟨fun g₁ g₂ ↦ ⟨g₁.toLinearMap + g₂.toLinearMap, fun x y ↦ by
    change g₁ ⁅x, y⁆ + g₂ ⁅x, y⁆ = ⁅x, g₁ y + g₂ y⁆ - ⁅y, g₁ x + g₂ x⁆
    simp only [map_lie_right, LeftLeibnizRing.lie_add]; abel⟩⟩

instance instSMul : SMul F (RightDerivation F L) :=
  ⟨fun r g ↦ ⟨r • g.toLinearMap, fun x y ↦ by
    change r • g ⁅x, y⁆ = ⁅x, r • g y⁆ - ⁅y, r • g x⁆
    simp only [map_lie_right, LeftLeibnizAlgebra.lie_smul, smul_sub]⟩⟩

@[simp] theorem zero_apply (x : L) : (0 : RightDerivation F L) x = 0 := rfl
@[simp] theorem add_apply (g₁ g₂ : RightDerivation F L) (x : L) :
    (g₁ + g₂) x = g₁ x + g₂ x := rfl
@[simp] theorem smul_apply (r : F) (g : RightDerivation F L) (x : L) :
    (r • g) x = r • g x := rfl

end RightDerivation

variable {F L}

/-- Right multiplication `\textbf{r}_a : x \mapsto [x, a]` bundled as a `RightDerivation F L`
(`main.tex`, lines 349–354). -/
def rightMulDeriv (a : L) : RightDerivation F L where
  toLinearMap :=
    { toFun := fun x ↦ ⁅x, a⁆
      map_add' := fun x y ↦ LeftLeibnizRing.add_lie x y a
      map_smul' := fun r x ↦ LeftLeibnizAlgebra.smul_lie r x a }
  map_lie_right' x y := left_leibniz_sub x y a

@[simp] theorem rightMulDeriv_apply (a x : L) : rightMulDeriv (F := F) a x = ⁅x, a⁆ := rfl

/-- Identities `\beta \textbf{r}_a = \textbf{r}_{\beta a}` and
`\textbf{r}_a + \textbf{r}_b = \textbf{r}_{a + b}` (`main.tex`, line 353). -/
theorem rightMulDeriv_identities (a b : L) (β : F) :
    β • rightMulDeriv (F := F) a = rightMulDeriv (F := F) (β • a) ∧
    rightMulDeriv (F := F) a + rightMulDeriv (F := F) b = rightMulDeriv (F := F) (a + b) :=
  ⟨RightDerivation.ext fun x ↦ (LeftLeibnizAlgebra.lie_smul β x a).symm,
   RightDerivation.ext fun x ↦ (LeftLeibnizRing.lie_add x a b).symm⟩

/-- **Lemma 4** (``, `main.tex`, lines 359–372):
Let `L` be a left Leibniz algebra and `g` be a right derivation of `L`. Then
`g(\zeta^{left}(L)) ≤ \zeta^{right}(L)`, in particular `g(\zeta(L)) ≤ \zeta^{right}(L)`, and
`g(\textbf{Leib}(L)) = \langle 0 \rangle`. -/
theorem lemma4_rightDerivation_centers_and_kernel (g : RightDerivation F L) :
    (∀ z ∈ LeftLeibnizAlgebra.leftCenter F L, g z ∈ LeftLeibnizAlgebra.rightCenter F L) ∧
    (∀ z ∈ LeftLeibnizAlgebra.center F L, g z ∈ LeftLeibnizAlgebra.rightCenter F L) ∧
    (∀ u ∈ LeftLeibnizAlgebra.leibnizKernel F L, g u = 0) := by
  have hleft : ∀ z ∈ LeftLeibnizAlgebra.leftCenter F L,
      g z ∈ LeftLeibnizAlgebra.rightCenter F L := by
    intro z hz
    rw [LeftLeibnizAlgebra.mem_leftCenter_iff] at hz
    rw [LeftLeibnizAlgebra.mem_rightCenter_iff]
    intro x
    have h0 : g ⁅z, x⁆ = 0 := by rw [hz x, map_zero]
    rw [g.map_lie_right, hz (g x), zero_sub, neg_eq_zero] at h0
    exact h0
  refine ⟨hleft, fun z hz ↦ hleft z (LeftLeibnizAlgebra.center_le_leftCenter hz), fun u hu ↦ ?_⟩
  rw [LeftLeibnizAlgebra.leibnizKernel_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    rw [g.map_lie_right, sub_self]
  | zero => exact map_zero g
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r _ _ ha => rw [map_smul, ha, smul_zero]

end RightDerivations

section Lemma5

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- **Lemma 5** (`main.tex`, lines 375–382):
Let `L` be a cyclic nilpotent left Leibniz algebra over a field `F` with standard basis
`b : CyclicNilpotentBasis F L n` (`a_1, \ldots, a_n`). If `g` is a right derivation of `L`, then
`g(a_1) = \sum_{j = 1}^n \rho_j a_j` (where `\rho_j` are the basis coordinates of `g(a_1)`) and
`g(a_2) = g(a_3) = \ldots = g(a_n) = 0`. -/
theorem lemma5_rightDerivation_cyclic_nilpotent {n : ℕ} (b : CyclicNilpotentBasis F L n)
    (g : RightDerivation F L) :
    (∃ ρ : ℕ → F, g (b.elem 1) = ∑ j ∈ Finset.Icc 1 n, ρ j • b.elem j) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ n → g (b.elem j) = 0) :=
  ⟨⟨fun j ↦ if h : 1 ≤ j ∧ j ≤ n then b.basis.repr (g (b.elem 1)) ⟨j - 1, by omega⟩ else 0,
    (b.sum_Icc_elem_repr (g (b.elem 1))).symm⟩,
   fun j hj2 hjn ↦ (lemma4_rightDerivation_centers_and_kernel g).2.2 (b.elem j)
     (b.elem_mem_leibnizKernel hj2 hjn)⟩

end Lemma5

/-! ### Codimension-1 Decomposition, Ideal Left Multiplication, and Lemma 6 -/

section Lemma6

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- If a submodule `M ≤ V` has quotient dimension `1` and `v ∉ M`, then every `x ∈ V` decomposes
as `c • v + m` with `c ∈ F` and `m ∈ M`, and `M ⊔ F ∙ v = ⊤`, `M ⊓ F ∙ v = ⊥`. -/
theorem exists_smul_add_mem_of_finrank_quotient_eq_one {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {M : Submodule F V} (hcodim : Module.finrank F (V ⧸ M) = 1)
    {v : V} (hv : v ∉ M) :
    (∀ x : V, ∃ c : F, ∃ m ∈ M, x = c • v + m) ∧
    M ⊔ Submodule.span F {v} = ⊤ ∧
    M ⊓ Submodule.span F {v} = ⊥ := by
  have hqv : (Submodule.Quotient.mk v : V ⧸ M) ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  have hspan_q : Submodule.span F ({(Submodule.Quotient.mk v : V ⧸ M)} : Set (V ⧸ M)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hqv, hcodim]
  have hdecomp : ∀ x : V, ∃ c : F, ∃ m ∈ M, x = c • v + m := fun x ↦ by
    have hqx : (Submodule.Quotient.mk x : V ⧸ M) ∈
        Submodule.span F ({(Submodule.Quotient.mk v : V ⧸ M)} : Set (V ⧸ M)) := by
      rw [hspan_q]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hqx
    refine ⟨c, x - c • v, ?_, by abel⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      hc, sub_self]
  refine ⟨hdecomp, eq_top_iff.mpr fun x _ ↦ ?_, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  · obtain ⟨c, m, hm, rfl⟩ := hdecomp x
    rw [add_comm]
    exact Submodule.add_mem_sup hm (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
  · obtain ⟨hxM, hxv⟩ := Submodule.mem_inf.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxv
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      exact hv (by simpa [hc] using Submodule.smul_mem M c⁻¹ hxM)

/-- Every submodule `M < ⊤` with `finrank F (V ⧸ M) = 1` admits a complement element `v ∉ M`. -/
theorem exists_notMem_of_finrank_quotient_eq_one {V : Type*} [AddCommGroup V] [Module F V]
    {M : Submodule F V} (hcodim : Module.finrank F (V ⧸ M) = 1) :
    ∃ v : V, v ∉ M := by
  have hnt : Nontrivial (V ⧸ M) := Module.nontrivial_of_finrank_eq_succ hcodim
  obtain ⟨q, hq⟩ := exists_ne (0 : V ⧸ M)
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective M q
  refine ⟨v, ?_⟩
  rwa [← Submodule.Quotient.mk_eq_zero]

/-- For any two-sided ideal `K` of `L` and any element `w ∈ L`, left multiplication
`x ↦ [w, x]` restricts to a derivation `\textbf{l}_w : K \to K` (`main.tex`, lines 477, 575). -/
def idealLeftMulDeriv (K : LeftLeibnizIdeal F L) (w : L) : LeftLeibnizDerivation F ↥K where
  toLinearMap :=
    { toFun := fun x ↦ ⟨⁅w, x.1⁆, K.lie_mem_right x.2⟩
      map_add' := fun x y ↦ Subtype.ext (LeftLeibnizRing.lie_add w x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (LeftLeibnizAlgebra.lie_smul r w x.1) }
  leibniz' x y := Subtype.ext (leibniz_lie w x.1 y.1)

@[simp] theorem coe_idealLeftMulDeriv_apply (K : LeftLeibnizIdeal F L) (w : L) (x : ↥K) :
    ((idealLeftMulDeriv K w x : ↥K) : L) = ⁅w, (x : L)⁆ := rfl

/-- **Lemma 6** (``, `main.tex`, lines 401–415):
Let `L` be a finite-dimensional left Leibniz algebra over a field `F`. Suppose that `L` includes
an ideal `K` of codimension `1`. If `K` is non-abelian and `\dim_F(K / \textbf{Leib}(K)) = 1`,
then `\textbf{Leib}(L) = \textbf{Leib}(K)`. -/
theorem lemma6_leibnizKernel_eq [FiniteDimensional F L] (K : LeftLeibnizIdeal F L)
    (hcodimL : Module.finrank F (L ⧸ K) = 1)
    (hnonab : ∃ x ∈ K, ∃ y ∈ K, ⁅x, y⁆ ≠ 0)
    (hcodimK : Module.finrank F (↥K ⧸ LeftLeibnizAlgebra.leibnizKernel F ↥K) = 1) :
    LeftLeibnizAlgebra.leibnizKernel F L =
      (LeftLeibnizAlgebra.leibnizKernel F ↥K).map K.incl.toLinearMap := by
  have : FiniteDimensional F ↥K :=
    FiniteDimensional.of_injective K.incl.toLinearMap K.incl_injective
  let AK : Submodule F L :=
    (LeftLeibnizAlgebra.leibnizKernel F ↥K).map K.incl.toLinearMap
  have hAK_le_A : AK ≤ LeftLeibnizAlgebra.leibnizKernel F L := by
    dsimp [AK]
    rw [Submodule.map_le_iff_le_comap, LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (x : L)
  have hAK_le_K : AK ≤ K.toSubmodule := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  refine le_antisymm ?_ hAK_le_A
  obtain ⟨vK, hvK⟩ := exists_notMem_of_finrank_quotient_eq_one hcodimK
  have hdecompK := (exists_smul_add_mem_of_finrank_quotient_eq_one hcodimK hvK).1
  let v : L := (vK : L)
  have hv_mem_K : v ∈ K := vK.2
  have hv_notMem_AK : v ∉ AK := by
    rintro ⟨w, hw, hwv⟩
    exact hvK (Subtype.ext hwv ▸ hw)
  have hKA_eq_AK : K.toSubmodule ⊓ LeftLeibnizAlgebra.leibnizKernel F L = AK := by
    refine le_antisymm ?_ (le_inf hAK_le_K hAK_le_A)
    rintro x ⟨hxK, hxA⟩
    obtain ⟨c, m, hm, hxm⟩ := hdecompK ⟨x, hxK⟩
    have hm_AK : (m : L) ∈ AK := ⟨m, hm, rfl⟩
    by_cases hc : c = 0
    · have hxeq : x = (m : L) := by
        have h1 := congrArg Subtype.val hxm
        simpa [hc] using h1
      rwa [hxeq]
    · exfalso
      have hcv : c • v = x - (m : L) := by
        have h1 := congrArg Subtype.val hxm
        change x = c • v + (m : L) at h1
        rw [h1, add_sub_cancel_right]
      have hv_A : v ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
        have h1 : c • v ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
          rw [hcv]
          exact Submodule.sub_mem _ hxA (hAK_le_A hm_AK)
        simpa [hc] using Submodule.smul_mem (LeftLeibnizAlgebra.leibnizKernel F L) c⁻¹ h1
      have hK_le_A : K.toSubmodule ≤ LeftLeibnizAlgebra.leibnizKernel F L := by
        intro y hy
        obtain ⟨d, w, hw, hyw⟩ := hdecompK ⟨y, hy⟩
        have h1 := congrArg Subtype.val hyw
        change y = d • v + (w : L) at h1
        rw [h1]
        exact Submodule.add_mem _ (Submodule.smul_mem _ d hv_A) (hAK_le_A ⟨w, hw, rfl⟩)
      obtain ⟨x₁, hx₁, y₁, hy₁, hne⟩ := hnonab
      exact hne (LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel (hK_le_A hx₁) y₁)
  by_cases hA_le_K : LeftLeibnizAlgebra.leibnizKernel F L ≤ K.toSubmodule
  · exact (le_inf hA_le_K le_rfl).trans hKA_eq_AK.le
  · obtain ⟨u, huA, huK⟩ : ∃ u ∈ LeftLeibnizAlgebra.leibnizKernel F L, u ∉ K.toSubmodule :=
      Set.not_subset.mp hA_le_K
    have hdecompL := (exists_smul_add_mem_of_finrank_quotient_eq_one hcodimL huK).1
    rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨r, k, hk, rfl⟩ := hdecompL x
    obtain ⟨c, w, hw, hkw⟩ := hdecompK ⟨k, hk⟩
    have hk_eq : k = c • v + (w : L) := congrArg Subtype.val hkw
    have hw_AK : (w : L) ∈ AK := ⟨w, hw, rfl⟩
    have hw_A : (w : L) ∈ LeftLeibnizAlgebra.leibnizKernel F L := hAK_le_A hw_AK
    let z : L := r • u + (w : L)
    have hz_A : z ∈ LeftLeibnizAlgebra.leibnizKernel F L :=
      Submodule.add_mem _ (Submodule.smul_mem _ r huA) hw_A
    have hx_eq : r • u + k = c • v + z := by
      rw [hk_eq]; dsimp [z]; abel
    change ⁅r • u + k, r • u + k⁆ ∈ AK
    rw [hx_eq, LeftLeibnizRing.add_lie,
      LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hz_A, add_zero,
      LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul,
      LeftLeibnizAlgebra.smul_lie]
    have hvv_AK : ⁅v, v⁆ ∈ AK :=
      ⟨⁅vK, vK⁆, LeftLeibnizAlgebra.lie_self_mem_leibnizKernel vK, rfl⟩
    have hvw_AK : ⁅v, (w : L)⁆ ∈ AK :=
      ⟨⁅vK, w⁆, LeftLeibnizAlgebra.lie_mem_leibnizKernel_right vK hw, rfl⟩
    have hvu_AK : ⁅v, u⁆ ∈ AK := by
      rw [← hKA_eq_AK]
      exact ⟨K.lie_mem_left hv_mem_K, LeftLeibnizAlgebra.lie_mem_leibnizKernel_right v huA⟩
    have hvz_AK : ⁅v, z⁆ ∈ AK := by
      dsimp [z]
      rw [LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.lie_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ r hvu_AK) hvw_AK
    exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.smul_mem _ c hvv_AK))
      (Submodule.smul_mem _ c hvz_AK)

/-- In a cyclic nilpotent left Leibniz algebra `K` with `b : CyclicNilpotentBasis F K n` (`n ≥ 2`),
`K` is non-abelian and `\dim_F(K / \textbf{Leib}(K)) = 1`. -/
theorem cyclicNilpotentBasis_nonabelian_and_codim_leibnizKernel {K : Type v} [LeftLeibnizRing K]
    [LeftLeibnizAlgebra F K] {n : ℕ} (b : CyclicNilpotentBasis F K n) (hn : 2 ≤ n) :
    (∃ x y : K, ⁅x, y⁆ ≠ 0) ∧
    Module.finrank F (K ⧸ LeftLeibnizAlgebra.leibnizKernel F K) = 1 ∧
    b.elem 1 ∉ LeftLeibnizAlgebra.leibnizKernel F K := by
  have : FiniteDimensional F K := Module.Finite.of_basis b.basis
  have ha1_notMem : b.elem 1 ∉ LeftLeibnizAlgebra.leibnizKernel F K := by
    rw [b.leibnizKernel_eq_span_tail]
    intro hmem
    have hrepr0 : ∀ x ∈ Submodule.span F (b.elem '' Set.Icc 2 n),
        b.basis.repr x ⟨0, by omega⟩ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨j, ⟨hj2, hjn⟩, rfl⟩ := h
        rw [b.elem_of_mem (by omega) hjn, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro heq
        have h1 := congrArg Fin.val heq
        dsimp at h1
        omega
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul r _ _ ha => simp [ha]
    have h1 := hrepr0 (b.elem 1) hmem
    rw [b.elem_of_mem le_rfl (by omega), Module.Basis.repr_self] at h1
    simp at h1
  have ha2_ne : b.elem 2 ≠ 0 := by
    rw [b.elem_of_mem (by omega) hn]
    exact b.basis.ne_zero ⟨1, by omega⟩
  have hnonab : ∃ x y : K, ⁅x, y⁆ ≠ 0 :=
    ⟨b.elem 1, b.elem 1, by rw [b.lie_elem_one_one hn]; exact ha2_ne⟩
  have hspan_q : Submodule.span F
      ({(Submodule.Quotient.mk (b.elem 1) : K ⧸ LeftLeibnizAlgebra.leibnizKernel F K)} :
        Set (K ⧸ LeftLeibnizAlgebra.leibnizKernel F K)) = ⊤ := by
    rw [eq_top_iff]
    rintro q _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hx := (b.sum_Icc_elem_repr x).symm
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [hsplit, Finset.sum_insert hnot] at hx
    let c1 : F := if h : 1 ≤ 1 ∧ 1 ≤ n then b.basis.repr x ⟨0, by omega⟩ else 0
    have htail : ∑ x_1 ∈ Finset.Icc 2 n,
        (if h : 1 ≤ x_1 ∧ x_1 ≤ n then b.basis.repr x ⟨x_1 - 1, by omega⟩ else 0) •
          b.elem x_1 ∈ LeftLeibnizAlgebra.leibnizKernel F K := by
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      exact b.elem_mem_leibnizKernel (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    have hq_eq : (Submodule.Quotient.mk x : K ⧸ LeftLeibnizAlgebra.leibnizKernel F K) =
        c1 • Submodule.Quotient.mk (b.elem 1) := by
      conv_lhs => rw [hx]
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).mpr htail, add_zero]
    rw [hq_eq]
    exact Submodule.mem_span_singleton.mpr ⟨c1, rfl⟩
  have hqv : (Submodule.Quotient.mk (b.elem 1) :
      K ⧸ LeftLeibnizAlgebra.leibnizKernel F K) ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  have hcodimK : Module.finrank F (K ⧸ LeftLeibnizAlgebra.leibnizKernel F K) = 1 := by
    rw [← finrank_top F (K ⧸ LeftLeibnizAlgebra.leibnizKernel F K), ← hspan_q,
      finrank_span_singleton hqv]
  exact ⟨hnonab, hcodimK, ha1_notMem⟩

/-- Specialization of Lemma 6 when `K` is a codimension-`1` ideal of `L` equipped with
`b : CyclicNilpotentBasis F ↥K n` (`n ≥ 2`): `\textbf{Leib}(L)` is spanned in `L` by
`\{a_2, \ldots, a_n\}` (`main.tex`, lines 469, 551, 624). -/
theorem leibnizKernel_eq_span_tail_of_codim_one [FiniteDimensional F L]
    (K : LeftLeibnizIdeal F L) (hcodimL : Module.finrank F (L ⧸ K) = 1)
    {n : ℕ} (b : CyclicNilpotentBasis F ↥K n) (hn : 2 ≤ n) :
    LeftLeibnizAlgebra.leibnizKernel F L =
      Submodule.span F ((fun j ↦ (b.elem j : L)) '' Set.Icc 2 n) := by
  obtain ⟨⟨x, y, hxy⟩, hcodimK, _⟩ := cyclicNilpotentBasis_nonabelian_and_codim_leibnizKernel b hn
  have hnonab : ∃ u ∈ K, ∃ v ∈ K, ⁅u, v⁆ ≠ 0 :=
    ⟨x.1, x.2, y.1, y.2, fun h ↦ hxy (Subtype.ext h)⟩
  rw [lemma6_leibnizKernel_eq K hcodimL hnonab hcodimK, b.leibnizKernel_eq_span_tail,
    Submodule.map_span, ← Set.image_comp]
  rfl

end Lemma6

end Papers.arxiv_2104_03371
