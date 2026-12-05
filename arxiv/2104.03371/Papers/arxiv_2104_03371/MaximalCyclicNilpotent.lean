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

public import Papers.arxiv_2104_03371.DerivationsAndBases
public import PaperLib.Algebra.NonAssociative.Leibniz.Cohomology

/-!
# Maximal Cyclic Subalgebras in Nilpotent Left Leibniz Algebras

This module formalizes the remaining results of Section 2 and the main classification Theorem 1
(``) of Vasyli A. Chupordia, Leonid A. Kurdachenko, and Igor Ya. Subbotin,
*"On Leibniz algebras with maximal cyclic subalgebras"* (`arXiv:2104.03371v1`).

## Main declarations

- `Papers.arxiv_2104_03371.IsMaximalSubalgebra`,
  `Papers.arxiv_2104_03371.maximal_subalgebra_isIdeal_of_isNilpotent`: every maximal subalgebra
  of a nilpotent left Leibniz algebra contains `[L, L]`, is a two-sided ideal, and has
  codimension `1` (`\cite[Theorem D]{KSuSe2018}`, `main.tex`, lines 384, 422, 439, 465).
- `Papers.arxiv_2104_03371.isNilpotentOfClass_two_cyclicLeibniz`,
  `Papers.arxiv_2104_03371.TwoDimNonNilpotent`,
  `Papers.arxiv_2104_03371.TwoDimNonNilpotent.not_isNilpotent`: the two non-isomorphic
  `2`-dimensional left Leibniz algebras $L_1$ and $L_2$ with a `1`-dimensional abelian maximal
  cyclic ideal (`main.tex`, lines 389–398).
- `Papers.arxiv_2104_03371.corollary2_leibnizKernel_eq_of_maximal_cyclic`,
  `Papers.arxiv_2104_03371.corollary3_nilpotencyClass_eq`: Corollaries 2 and 3 (`main.tex`,
  lines 417–431) proving `\textbf{Leib}(L) = \textbf{Leib}(K)` and
  `\textbf{ncl}(L) = \textbf{ncl}(K)`.
- `Papers.arxiv_2104_03371.lemma7_exists_complement_right_annihilator`: Lemma 7 (``,
  `main.tex`, lines 433–456) constructing a complement `d` with `L = K ⊕ Fd` and `[K, d] = 0`.
- `Papers.arxiv_2104_03371.IsTheoremATypeI`, `Papers.arxiv_2104_03371.IsTheoremATypeII`,
  `Papers.arxiv_2104_03371.IsTheoremATypeIII`, `Papers.arxiv_2104_03371.theoremA`:
  Theorem 1 (``, `main.tex`, lines 80–98 and 460–539). Concrete witnesses and
  errata counterexamples for Theorem 1(iii) are in `TheoremACounterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2104_03371

open scoped BigOperators
open LeftLeibnizAlgebra
universe u v

/-! ### Maximal Subalgebras of Nilpotent Left Leibniz Algebras -/

section MaximalSubalgebras
variable {F : Type u} {L : Type v} [CommRing F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- If `⁅d, d⁆ = 0`, then `\langle d \rangle = Fd`. -/
theorem cyclicSubalgebra_toSubmodule_eq_span_of_lie_self_eq_zero {d : L} (hd : ⁅d, d⁆ = 0) :
    (cyclicSubalgebra F d).toSubmodule = Submodule.span F {d} := by
  rw [prop1_iii d]
  refine le_antisymm ?_ (Submodule.span_mono fun _ hx ↦ ⟨1, le_rfl, by simpa using hx.symm⟩)
  rw [Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩; rcases eq_or_lt_of_le hk with rfl | hk2
  · exact Submodule.mem_span_singleton_self d
  · rw [ln_eq_zero_of_ge (by omega : 1 ≤ 2) hk2 hd]; exact Submodule.zero_mem _

/-- If `⁅d, ⁅d, d⁆⁆ = 0`, then `\langle d \rangle = Fd + F[d, d]`. -/
theorem cyclicSubalgebra_toSubmodule_eq_span_pair_of_ln_three_eq_zero {d : L}
    (hd : ⁅d, ⁅d, d⁆⁆ = 0) :
    (cyclicSubalgebra F d).toSubmodule = Submodule.span F {d, ⁅d, d⁆} := by
  rw [prop1_iii d]; refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le]
  · rintro _ ⟨k, hk, rfl⟩; rcases eq_or_lt_of_le hk with rfl | hk2
    · exact Submodule.subset_span (Set.mem_insert d _)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
      · exact Submodule.subset_span (Set.mem_insert_of_mem d rfl)
      · rw [ln_eq_zero_of_ge (by omega : 1 ≤ 3) hk3 (show ln 3 d = 0 from hd)]
        exact Submodule.zero_mem _
  · rintro x (rfl | rfl)
    · exact Submodule.subset_span ⟨1, le_rfl, rfl⟩
    · exact Submodule.subset_span ⟨2, by omega, rfl⟩

/-- A subalgebra `K` of a left Leibniz algebra `L` is a maximal subalgebra if `K < ⊤` and no proper
subalgebra strictly contains `K` (`main.tex`, line 384). -/
def IsMaximalSubalgebra (K : LeftLeibnizSubalgebra F L) : Prop :=
  K < ⊤ ∧ ∀ M : LeftLeibnizSubalgebra F L, K < M → M = ⊤

/-- Any subalgebra `K` containing `(derivedIdeal F L).toSubmodule` is a two-sided ideal of `L`. -/
def toIdealOfDerivedLe (K : LeftLeibnizSubalgebra F L)
    (h : (LeftLeibnizAlgebra.derivedIdeal F L).toSubmodule ≤ K.toSubmodule) :
    LeftLeibnizIdeal F L where
  toSubmodule := K.toSubmodule
  lie_mem_left' {_ _} _ := h (LeftLeibnizAlgebra.lie_mem_derivedIdeal _ _)
  lie_mem_right' {_ _} _ := h (LeftLeibnizAlgebra.lie_mem_derivedIdeal _ _)

@[simp] theorem toIdealOfDerivedLe_toSubmodule (K : LeftLeibnizSubalgebra F L)
    (h : (LeftLeibnizAlgebra.derivedIdeal F L).toSubmodule ≤ K.toSubmodule) :
    (toIdealOfDerivedLe K h).toSubmodule = K.toSubmodule := rfl

/-- In a nilpotent left Leibniz algebra `L`, every maximal subalgebra `K` contains the derived
ideal `[L, L]` (`\cite[Theorem D]{KSuSe2018}`, `main.tex`, line 384). -/
theorem derivedIdeal_le_of_isMaximalSubalgebra_of_isNilpotent (hnil : IsNilpotent F L)
    {K : LeftLeibnizSubalgebra F L} (hmax : IsMaximalSubalgebra K) :
    (LeftLeibnizAlgebra.derivedIdeal F L).toSubmodule ≤ K.toSubmodule := by
  classical
  obtain ⟨c, hc⟩ := hnil
  have hex : ∃ m : ℕ,
      LeftLeibnizAlgebra.lowerCentralSeries F L ((m + 1 : ℕ) : Ordinal.{v}) ≤ K.toSubmodule :=
    ⟨c, hc.le.trans bot_le⟩
  let m := Nat.find hex
  have hm_le :
      LeftLeibnizAlgebra.lowerCentralSeries F L ((m + 1 : ℕ) : Ordinal.{v}) ≤ K.toSubmodule :=
    Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0, zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one, top_le_iff] at hm_le
    exact hmax.1.ne (LeftLeibnizSubalgebra.toSubmodule_inj.mp hm_le)
  have hm_not_le :
      ¬(LeftLeibnizAlgebra.lowerCentralSeries F L (m : Ordinal.{v}) ≤ K.toSubmodule) := by
    have hmin := Nat.find_min hex (show m - 1 < m by omega); rwa [Nat.sub_add_cancel hm_pos] at hmin
  let Gm := LeftLeibnizAlgebra.lowerCentralSeries F L (m : Ordinal.{v})
  have h1m : LeftLeibnizAlgebra.bracketSubmodule F L ⊤ Gm ≤ K.toSubmodule := by
    have hbr := LeftLeibnizAlgebra.dBracket_lowerDCentralSeries_le L
      (LeftLeibnizAlgebra.adSubalgebra F L) le_rfl (le_rfl : 1 ≤ 1) hm_pos
    rw [Nat.cast_one, LeftLeibnizAlgebra.lowerDCentralSeries_one, Nat.add_comm 1 m] at hbr
    exact hbr.trans hm_le
  have hm1 : LeftLeibnizAlgebra.bracketSubmodule F L Gm ⊤ ≤ K.toSubmodule := by
    have hbr := LeftLeibnizAlgebra.dBracket_lowerDCentralSeries_le L
      (LeftLeibnizAlgebra.adSubalgebra F L) le_rfl hm_pos (le_rfl : 1 ≤ 1)
    rw [Nat.cast_one, LeftLeibnizAlgebra.lowerDCentralSeries_one] at hbr; exact hbr.trans hm_le
  have hsup_lie : ∀ u ∈ K.toSubmodule ⊔ Gm, ∀ v ∈ K.toSubmodule ⊔ Gm, ⁅u, v⁆ ∈ K.toSubmodule := by
    intro u hu v hv
    obtain ⟨k₁, hk₁, g₁, hg₁, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨k₂, hk₂, g₂, hg₂, rfl⟩ := Submodule.mem_sup.mp hv
    rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add]
    exact Submodule.add_mem _ (Submodule.add_mem _ (K.lie_mem hk₁ hk₂)
      (h1m (LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hg₂)))
      (Submodule.add_mem _ (hm1 (LeftLeibnizAlgebra.lie_mem_bracketSubmodule hg₁ Submodule.mem_top))
        (hm1 (LeftLeibnizAlgebra.lie_mem_bracketSubmodule hg₁ Submodule.mem_top)))
  let M : LeftLeibnizSubalgebra F L :=
    ⟨K.toSubmodule ⊔ Gm, fun {u v} hu hv ↦ Submodule.mem_sup_left (hsup_lie u hu v hv)⟩
  have hKM_le : K ≤ M := show K.toSubmodule ≤ K.toSubmodule ⊔ Gm from le_sup_left
  have hKM_ne : K ≠ M := fun heq ↦
    hm_not_le (le_sup_right.trans (congrArg (·.toSubmodule) heq.symm).le)
  have hsup_top : K.toSubmodule ⊔ Gm = ⊤ :=
    congrArg LeftLeibnizSubalgebra.toSubmodule (hmax.2 M (lt_of_le_of_ne hKM_le hKM_ne))
  rw [LeftLeibnizAlgebra.derivedIdeal_toSubmodule, LeftLeibnizAlgebra.bracketSubmodule_le_iff]
  intro u _ v _; exact hsup_lie u (by rw [hsup_top]; trivial) v (by rw [hsup_top]; trivial)

/-- A maximal subalgebra `K` of a nilpotent left Leibniz algebra `L` bundled as a two-sided ideal
(`main.tex`, line 384). -/
def toIdealOfMaximal (hnil : IsNilpotent F L) {K : LeftLeibnizSubalgebra F L}
    (hmax : IsMaximalSubalgebra K) : LeftLeibnizIdeal F L :=
  toIdealOfDerivedLe K (derivedIdeal_le_of_isMaximalSubalgebra_of_isNilpotent hnil hmax)

@[simp] theorem toIdealOfMaximal_toSubmodule (hnil : IsNilpotent F L)
    {K : LeftLeibnizSubalgebra F L} (hmax : IsMaximalSubalgebra K) :
    (toIdealOfMaximal hnil hmax).toSubmodule = K.toSubmodule := rfl

@[simp] theorem mem_toIdealOfMaximal_iff (hnil : IsNilpotent F L)
    {K : LeftLeibnizSubalgebra F L} (hmax : IsMaximalSubalgebra K) {x : L} :
    x ∈ toIdealOfMaximal hnil hmax ↔ x ∈ K := Iff.rfl

/-- For every `k ≥ 1` and subalgebra `K ≤ L`, `\gamma_k(K) ≤ \gamma_k(L)`. -/
theorem map_incl_lowerCentralSeries_le (K : LeftLeibnizSubalgebra F L) {k : ℕ} (hk : 1 ≤ k) :
    (LeftLeibnizAlgebra.lowerCentralSeries F ↥K (k : Ordinal.{v})).map K.incl.toLinearMap ≤
      LeftLeibnizAlgebra.lowerCentralSeries F L (k : Ordinal.{v}) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero =>
    rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one,
      LeftLeibnizAlgebra.lowerCentralSeries_one]; exact le_top
  | succ m ih =>
    have hord : (1 : Ordinal.{v}) ≤ ((m + 1 : ℕ) : Ordinal.{v}) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Nat.cast_add_one (m + 1),
      LeftLeibnizAlgebra.lowerCentralSeries_add_one hord,
      LeftLeibnizAlgebra.lowerCentralSeries_add_one hord, map_incl_bracketSubmodule]
    exact LeftLeibnizAlgebra.bracketSubmodule_mono le_top ih

/-- Any subalgebra `K` of a nilpotent left Leibniz algebra `L` is nilpotent. -/
theorem IsNilpotent.subalgebra (hnil : IsNilpotent F L) (K : LeftLeibnizSubalgebra F L) :
    IsNilpotent F ↥K := by
  obtain ⟨c, hc⟩ := hnil; refine ⟨c, ?_⟩
  apply Submodule.map_injective_of_injective K.incl_injective; rw [Submodule.map_bot]
  exact eq_bot_iff.mpr
    ((map_incl_lowerCentralSeries_le K (Nat.succ_le_succ (Nat.zero_le c))).trans hc.le)

end MaximalSubalgebras

section MaximalSubalgebraField
variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Every maximal subalgebra `K` of a nilpotent left Leibniz algebra `L` over a field `F` contains
`[L, L]`, is a two-sided ideal of `L`, and has codimension `1` (`\cite[Theorem D]{KSuSe2018}` and
Lemma 1, `main.tex`, lines 384, 422, 439, 465). -/
theorem maximal_subalgebra_isIdeal_of_isNilpotent (hnil : IsNilpotent F L)
    {K : LeftLeibnizSubalgebra F L} (hmax : IsMaximalSubalgebra K) :
    (LeftLeibnizAlgebra.derivedIdeal F L).toSubmodule ≤ K.toSubmodule ∧
    (∀ x ∈ K, ∀ y : L, ⁅x, y⁆ ∈ K ∧ ⁅y, x⁆ ∈ K) ∧
    Module.finrank F (L ⧸ K.toSubmodule) = 1 := by
  have hder := derivedIdeal_le_of_isMaximalSubalgebra_of_isNilpotent hnil hmax
  let I := toIdealOfMaximal hnil hmax
  have hnt : Nontrivial (L ⧸ I) := by
    have hnot : ¬(⊤ ≤ K.toSubmodule) := fun h ↦
      hmax.1.ne (LeftLeibnizSubalgebra.toSubmodule_inj.mp (top_le_iff.mp h))
    obtain ⟨v, _, hv⟩ := Set.not_subset.mp hnot
    exact ⟨⟨I.mkQ v, 0, by rwa [ne_eq, I.mkQ_eq_zero_iff]⟩⟩
  have hmin : ∀ Q : LeftLeibnizSubalgebra F (L ⧸ I), Q = ⊥ ∨ Q = ⊤ := fun Q ↦ by
    let M : LeftLeibnizSubalgebra F L :=
      ⟨Q.toSubmodule.comap I.mkQ.toLinearMap, fun {x y} hx hy ↦ by
        change I.mkQ ⁅x, y⁆ ∈ Q.toSubmodule; rw [I.mkQ.map_lie]; exact Q.lie_mem hx hy⟩
    have hKM : K ≤ M := fun x hx ↦ by
      change I.mkQ x ∈ Q.toSubmodule; rw [I.mkQ_eq_zero_iff.mpr hx]; exact Q.zero_mem
    rcases eq_or_lt_of_le hKM with hEq | hLt
    · left; ext q; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      rw [LeftLeibnizSubalgebra.mem_bot, I.mkQ_eq_zero_iff]; change x ∈ M ↔ x ∈ K; rw [hEq]
    · right; have hM_top := hmax.2 M hLt; ext q; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      simp only [LeftLeibnizSubalgebra.mem_top, iff_true]
      have hxM : x ∈ M := by rw [hM_top]; trivial
      exact hxM
  exact ⟨hder, fun x hx y ↦ ⟨I.lie_mem_left hx, I.lie_mem_right hx⟩, (lemma1_finrank_eq_one hmin).1⟩

end MaximalSubalgebraField

/-! ### Two-Dimensional Leibniz Algebras $L_1$ and $L_2$ (`main.tex`, lines 389–398) -/

section TwoDimAlgebras

/-- If a nontrivial finite-dimensional cyclic nilpotent left Leibniz algebra `K` over a field `F`
is abelian, then `\dim_F(K) = 1` (`main.tex`, line 389). -/
theorem finrank_eq_one_of_isCyclic_isNilpotent_abelian {F : Type u} {K : Type v} [Field F]
    [LeftLeibnizRing K] [LeftLeibnizAlgebra F K] [FiniteDimensional F K] [Nontrivial K]
    (hcyc : IsCyclicLeibniz F K) (hnil : IsNilpotent F K) (hab : ∀ x y : K, ⁅x, y⁆ = 0) :
    Module.finrank F K = 1 := by
  obtain ⟨b⟩ := exists_cyclicNilpotentBasis_of_isCyclic_isNilpotent hcyc hnil rfl
  by_contra hne
  have hn2 : 2 ≤ Module.finrank F K := by have := Module.finrank_pos (R := F) (M := K); omega
  obtain ⟨⟨x, y, hxy⟩, _, _⟩ := cyclicNilpotentBasis_nonabelian_and_codim_leibnizKernel b hn2
  exact hxy (hab x y)

/-- The `2`-dimensional cyclic left Leibniz algebra $L_1 = Fa + Fb$ (`[a, a] = b`, others `0`,
modeled by `CyclicLeibniz F`) is nilpotent (`main.tex`, lines 391, 397). -/
theorem isNilpotent_cyclicLeibniz (F : Type u) [CommRing F] : IsNilpotent F (CyclicLeibniz F) :=
  ⟨2, by simpa using CyclicLeibniz.lowerCentralSeries_three_eq_bot F⟩

/-- Over any nontrivial commutative ring `F`, $L_1 = \text{CyclicLeibniz } F$ is nilpotent of
nilpotency class `2` (`main.tex`, lines 391, 397). -/
theorem isNilpotentOfClass_two_cyclicLeibniz (F : Type u) [CommRing F] [Nontrivial F] :
    IsNilpotentOfClass F (CyclicLeibniz F) 2 :=
  ⟨by simpa using CyclicLeibniz.lowerCentralSeries_three_eq_bot F,
   by simpa using CyclicLeibniz.lowerCentralSeries_two_ne_bot F⟩

/-- The `2`-dimensional non-nilpotent left Leibniz algebra $L_2 = Fc + Fd$ with
`[c, c] = [c, d] = d` and `[d, c] = [d, d] = 0` (`main.tex`, line 395). -/
def TwoDimNonNilpotent (F : Type u) : Type u := F × F

namespace TwoDimNonNilpotent
variable {F : Type u}

/-- Constructor for `TwoDimNonNilpotent F`. -/
def mk (x₁ x₂ : F) : TwoDimNonNilpotent F := (x₁, x₂)
@[simp] theorem fst_mk (x₁ x₂ : F) : (mk x₁ x₂).1 = x₁ := rfl
@[simp] theorem snd_mk (x₁ x₂ : F) : (mk x₁ x₂).2 = x₂ := rfl

variable [CommRing F]

instance instAddCommGroup : AddCommGroup (TwoDimNonNilpotent F) :=
  inferInstanceAs (AddCommGroup (F × F))
instance instModule : Module F (TwoDimNonNilpotent F) := inferInstanceAs (Module F (F × F))

/-- Bracket `⁅(x₁, x₂), (y₁, y₂)⁆ = (0, x₁ * (y₁ + y₂))` on `TwoDimNonNilpotent F`. -/
instance instBracket : Bracket (TwoDimNonNilpotent F) (TwoDimNonNilpotent F) where
  bracket x y := mk 0 (x.1 * (y.1 + y.2))

@[simp] theorem fst_lie (x y : TwoDimNonNilpotent F) : (⁅x, y⁆ : TwoDimNonNilpotent F).1 = 0 := rfl
@[simp] theorem snd_lie (x y : TwoDimNonNilpotent F) :
    (⁅x, y⁆ : TwoDimNonNilpotent F).2 = x.1 * (y.1 + y.2) := rfl
@[simp] theorem fst_zero : (0 : TwoDimNonNilpotent F).1 = 0 := rfl
@[simp] theorem snd_zero : (0 : TwoDimNonNilpotent F).2 = 0 := rfl

instance instLeftLeibnizRing : LeftLeibnizRing (TwoDimNonNilpotent F) where
  add_lie x y z := Prod.ext (add_zero 0).symm (add_mul x.1 y.1 (z.1 + z.2))
  lie_add x y z := Prod.ext (add_zero 0).symm (by
    change x.1 * (y.1 + z.1 + (y.2 + z.2)) = x.1 * (y.1 + y.2) + x.1 * (z.1 + z.2); ring)
  leibniz_lie x y z := Prod.ext (add_zero 0).symm (by
    change x.1 * (0 + y.1 * (z.1 + z.2)) = 0 * (z.1 + z.2) + y.1 * (0 + x.1 * (z.1 + z.2)); ring)

instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra F (TwoDimNonNilpotent F) where
  smul_lie r x y := Prod.ext (smul_zero r).symm (smul_mul_assoc r x.1 (y.1 + y.2))
  lie_smul r x y := Prod.ext (smul_zero r).symm
    (by change x.1 * (r * y.1 + r * y.2) = r * (x.1 * (y.1 + y.2)); ring)

variable (F) in
/-- First basis element `c = (1, 0)` of $L_2$ (`main.tex`, line 395). -/
def c : TwoDimNonNilpotent F := mk 1 0

variable (F) in
/-- Second basis element `d = (0, 1)` of $L_2$ (`main.tex`, line 395). -/
def d : TwoDimNonNilpotent F := mk 0 1

/-- Multiplication table `[c, c] = d`, `[c, d] = d`, `[d, c] = 0`, `[d, d] = 0` of $L_2$. -/
theorem mul_table :
    ⁅c F, c F⁆ = d F ∧ ⁅c F, d F⁆ = d F ∧ ⁅d F, c F⁆ = 0 ∧ ⁅d F, d F⁆ = 0 := by
  refine ⟨Prod.ext rfl ?_, Prod.ext rfl ?_, Prod.ext rfl ?_, Prod.ext rfl ?_⟩ <;> simp [c, d]

variable (F) in
/-- The `1`-dimensional abelian cyclic ideal `Fd = {0} × F` of $L_2$ (`main.tex`, line 396). -/
def dIdeal : LeftLeibnizIdeal F (TwoDimNonNilpotent F) where
  toSubmodule := Submodule.span F {d F}
  lie_mem_left' {x y} hx := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LeftLeibnizAlgebra.smul_lie, show ⁅d F, y⁆ = 0 from Prod.ext rfl (zero_mul _), smul_zero]
    exact Submodule.zero_mem _
  lie_mem_right' {x y} _ := Submodule.mem_span_singleton.mpr ⟨x.1 * (y.1 + y.2),
    Prod.ext (mul_zero _) (mul_one _)⟩

/-- `dIdeal F` coincides with `cyclicSubalgebra F (d F)` and is abelian (`main.tex`, line 396). -/
theorem dIdeal_eq_cyclicSubalgebra_and_abelian :
    (dIdeal F).toSubmodule = (cyclicSubalgebra F (d F)).toSubmodule ∧
    ∀ x ∈ dIdeal F, ∀ y ∈ dIdeal F, ⁅x, y⁆ = 0 := by
  have hdd : ⁅d F, d F⁆ = 0 := (mul_table (F := F)).2.2.2
  refine ⟨(cyclicSubalgebra_toSubmodule_eq_span_of_lie_self_eq_zero (F := F) hdd).symm,
    fun x hx y _ ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [LeftLeibnizAlgebra.smul_lie, show ⁅d F, y⁆ = 0 from Prod.ext rfl (zero_mul _), smul_zero]

/-- For every `k : ℕ`, `d = (0, 1) ∈ \gamma_{k + 1}(L_2)`. -/
theorem d_mem_lowerCentralSeries (k : ℕ) :
    d F ∈ LeftLeibnizAlgebra.lowerCentralSeries F (TwoDimNonNilpotent F)
      ((k + 1 : ℕ) : Ordinal.{u}) := by
  induction k with
  | zero => rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one]; trivial
  | succ k ih =>
    have hord : (1 : Ordinal.{u}) ≤ ((k + 1 : ℕ) : Ordinal.{u}) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    rw [Nat.cast_add_one (k + 1), LeftLeibnizAlgebra.lowerCentralSeries_add_one hord,
      ← mul_table.2.1]
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top ih

/-- Over any nontrivial commutative ring `F`, $L_2 = \text{TwoDimNonNilpotent } F$ is not nilpotent
(`main.tex`, lines 395–397). -/
theorem not_isNilpotent [Nontrivial F] : ¬ IsNilpotent F (TwoDimNonNilpotent F) := by
  rintro ⟨k, hk⟩; have hd := d_mem_lowerCentralSeries (F := F) k
  rw [hk, Submodule.mem_bot] at hd; exact one_ne_zero (congrArg Prod.snd hd)

end TwoDimNonNilpotent
end TwoDimAlgebras

/-! ### Corollaries 2 and 3, and Lemma 7 (`main.tex`, lines 417–456) -/

section Corollaries2And3AndLemma7
variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Every element in `\textbf{Leib}(K)` has `a_1`-coordinate equal to `0`. -/
theorem repr_zero_eq_zero_of_mem_leibnizKernel {K : Type v} [LeftLeibnizRing K]
    [LeftLeibnizAlgebra F K] {n : ℕ} (b : CyclicNilpotentBasis F K n) (hn : 1 ≤ n)
    {w : K} (hw : w ∈ LeftLeibnizAlgebra.leibnizKernel F K) :
    b.basis.repr w ⟨0, hn⟩ = 0 := by
  rw [b.leibnizKernel_eq_span_tail] at hw
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, ⟨hj2, hjn⟩, rfl⟩ := h
    rw [b.elem_of_mem (by omega) hjn, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro heq; have h1 := congrArg Fin.val heq; dsimp at h1; omega
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, Finsupp.add_apply, ha, hb, add_zero]
  | smul r _ _ ha => rw [map_smul, Finsupp.smul_apply, ha, smul_zero]

/-- Ambient `L`-expansion of any `x ∈ K` in a `CyclicNilpotentBasis F ↥K n`. -/
theorem coe_eq_sum_Icc_elem {K : LeftLeibnizSubalgebra F L} {n : ℕ}
    (b : CyclicNilpotentBasis F ↥K n) {x : L} (hx : x ∈ K) :
    x = ∑ j ∈ Finset.Icc 1 n,
      (if h : 1 ≤ j ∧ j ≤ n then b.basis.repr ⟨x, hx⟩ ⟨j - 1, by omega⟩ else 0) •
        (b.elem j : L) := by
  have h := congrArg K.toSubmodule.subtype (b.sum_Icc_elem_repr ⟨x, hx⟩).symm
  simpa only [Submodule.coe_subtype, map_sum, map_smul] using h

/-- For any `x ∈ K`, `[x, a_n] = 0` where `b : CyclicNilpotentBasis F ↥K n`. -/
theorem lie_elem_last_eq_zero {K : LeftLeibnizSubalgebra F L} {n : ℕ}
    (b : CyclicNilpotentBasis F ↥K n) {x : L} (hx : x ∈ K) :
    ⁅x, (b.elem n : L)⁆ = 0 := by
  rw [coe_eq_sum_Icc_elem b hx, sum_lie]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [LeftLeibnizAlgebra.smul_lie]
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).1 with rfl | hj2
  · have h0 := congrArg Subtype.val b.lie_elem_one_last
    change ⁅(b.elem 1 : L), (b.elem n : L)⁆ = 0 at h0; rw [h0, smul_zero]
  · have h0 := congrArg Subtype.val (b.lie_elem_of_one_lt hj2 n)
    change ⁅(b.elem j : L), (b.elem n : L)⁆ = 0 at h0; rw [h0, smul_zero]

/-- Any finite-dimensional cyclic nilpotent left Leibniz algebra `K` that is non-abelian has
dimension at least `2`. -/
theorem finrank_ge_two_of_isCyclic_isNilpotent_nonabelian {K : Type v} [LeftLeibnizRing K]
    [LeftLeibnizAlgebra F K] [FiniteDimensional F K] (hcyc : IsCyclicLeibniz F K)
    (hnil : IsNilpotent F K) (hnonab : ∃ x y : K, ⁅x, y⁆ ≠ 0) :
    2 ≤ Module.finrank F K := by
  obtain ⟨x, y, hxy⟩ := hnonab
  have hnt : Nontrivial K := ⟨⟨x, 0, fun h ↦ hxy (by rw [h, LeftLeibnizRing.zero_lie])⟩⟩
  by_contra hlt
  have hn1 : Module.finrank F K = 1 := by have := Module.finrank_pos (R := F) (M := K); omega
  obtain ⟨b⟩ := exists_cyclicNilpotentBasis_of_isCyclic_isNilpotent hcyc hnil hn1
  have hlie0 : ∀ u v : K, ⁅u, v⁆ = 0 := fun u v ↦ by
    rw [← b.sum_Icc_elem_repr u, ← b.sum_Icc_elem_repr v, Finset.Icc_self,
      Finset.sum_singleton, Finset.sum_singleton, LeftLeibnizAlgebra.smul_lie,
      LeftLeibnizAlgebra.lie_smul, b.lie_elem_one_last, smul_zero, smul_zero]
  exact hxy (hlie0 x y)

/-- **Corollary 2** (`main.tex`, lines 417–423):
Let `L` be a finite-dimensional nilpotent left Leibniz algebra over a field `F`. Suppose that `L`
includes a maximal cyclic subalgebra `K`. If `K` is non-abelian, then
`\textbf{Leib}(L) = \textbf{Leib}(K)`. -/
theorem corollary2_leibnizKernel_eq_of_maximal_cyclic [FiniteDimensional F L]
    (hnil : IsNilpotent F L) {K : LeftLeibnizSubalgebra F L} (hmax : IsMaximalSubalgebra K)
    (hcyc : IsCyclicSubalgebra F K) (hnonab : ∃ x ∈ K, ∃ y ∈ K, ⁅x, y⁆ ≠ 0) :
    LeftLeibnizAlgebra.leibnizKernel F L =
      (LeftLeibnizAlgebra.leibnizKernel F ↥K).map K.incl.toLinearMap := by
  have : FiniteDimensional F ↥K :=
    FiniteDimensional.of_injective K.incl.toLinearMap K.incl_injective
  let I := toIdealOfMaximal hnil hmax
  have hcodimL : Module.finrank F (L ⧸ I) = 1 :=
    (maximal_subalgebra_isIdeal_of_isNilpotent hnil hmax).2.2
  have hcycK := (isCyclicSubalgebra_iff_isCyclicLeibniz K).mp hcyc
  have hnilK := hnil.subalgebra K
  obtain ⟨x, hx, y, hy, hxy⟩ := hnonab
  have hn2 := finrank_ge_two_of_isCyclic_isNilpotent_nonabelian hcycK hnilK
    ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩
  obtain ⟨b⟩ := exists_cyclicNilpotentBasis_of_isCyclic_isNilpotent hcycK hnilK rfl
  exact lemma6_leibnizKernel_eq I hcodimL ⟨x, hx, y, hy, hxy⟩
    (cyclicNilpotentBasis_nonabelian_and_codim_leibnizKernel b hn2).2.1

/-- Under the hypotheses of Corollary 2, the `2`-dimensional nilpotent Lie quotient
`L ⧸ \textbf{Leib}(L)` is abelian, i.e. `\gamma_2(L) = [L, L] ≤ \textbf{Leib}(L)`
(`main.tex`, lines 430, 439). -/
theorem derivedIdeal_le_leibnizKernel_of_maximal_cyclic [FiniteDimensional F L]
    (hnil : IsNilpotent F L) {K : LeftLeibnizSubalgebra F L} (hmax : IsMaximalSubalgebra K)
    (hcyc : IsCyclicSubalgebra F K) (hnonab : ∃ x ∈ K, ∃ y ∈ K, ⁅x, y⁆ ≠ 0) :
    (LeftLeibnizAlgebra.derivedIdeal F L).toSubmodule ≤ LeftLeibnizAlgebra.leibnizKernel F L := by
  have : FiniteDimensional F ↥K :=
    FiniteDimensional.of_injective K.incl.toLinearMap K.incl_injective
  obtain ⟨hder_le_K, _, hcodimL⟩ := maximal_subalgebra_isIdeal_of_isNilpotent hnil hmax
  have hA_eq := corollary2_leibnizKernel_eq_of_maximal_cyclic hnil hmax hcyc hnonab
  have hcycK := (isCyclicSubalgebra_iff_isCyclicLeibniz K).mp hcyc
  have hnilK := hnil.subalgebra K
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hnonab
  have hn2 := finrank_ge_two_of_isCyclic_isNilpotent_nonabelian hcycK hnilK
    ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, fun h ↦ hxy₀ (congrArg Subtype.val h)⟩
  obtain ⟨b⟩ := exists_cyclicNilpotentBasis_of_isCyclic_isNilpotent hcycK hnilK rfl
  obtain ⟨_, hcodimK, ha1_notMem⟩ := cyclicNilpotentBasis_nonabelian_and_codim_leibnizKernel b hn2
  let a₁ : L := (b.elem 1 : L)
  have ha1_notMem_A : a₁ ∉ LeftLeibnizAlgebra.leibnizKernel F L := by
    rw [hA_eq]; rintro ⟨w, hw, hwa⟩; exact ha1_notMem (Subtype.ext hwa ▸ hw)
  have hdecompK := (exists_smul_add_mem_of_finrank_quotient_eq_one hcodimK ha1_notMem).1
  have hK_decomp : ∀ k ∈ K, ∃ c : F, ∃ w ∈ LeftLeibnizAlgebra.leibnizKernel F L,
      k = c • a₁ + w := fun k hk ↦ by
    obtain ⟨c, m, hm, hkm⟩ := hdecompK ⟨k, hk⟩
    refine ⟨c, (m : L), ?_, congrArg Subtype.val hkm⟩; rw [hA_eq]; exact ⟨m, hm, rfl⟩
  have hba1_mem : ∀ w : L, ⁅w, a₁⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L := fun w ↦ by
    obtain ⟨α, u, huA, hwa1_eq⟩ :=
      hK_decomp ⁅w, a₁⁆ (hder_le_K (LeftLeibnizAlgebra.lie_mem_derivedIdeal w a₁))
    let Lw : Module.End F L := LeftLeibnizAlgebra.leftMul F L w
    have hpow_sub : ∀ m : ℕ, (Lw ^ m) a₁ - (α ^ m) • a₁ ∈
        LeftLeibnizAlgebra.leibnizKernel F L := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (Lw ^ (m + 1)) a₁ - (α ^ (m + 1)) • a₁ =
            ⁅w, (Lw ^ m) a₁ - (α ^ m) • a₁⁆ + (α ^ m) • u := by
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_smul]
          change ⁅w, (Lw ^ m) a₁⁆ - α • (α ^ m) • a₁ =
            ⁅w, (Lw ^ m) a₁ - (α ^ m) • a₁⁆ + (α ^ m) • u
          rw [LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul, hwa1_eq, smul_add,
            smul_comm α (α ^ m) a₁]; abel
        rw [hstep]
        exact Submodule.add_mem _ (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right w ih)
          (Submodule.smul_mem _ (α ^ m) huA)
    have hpow_lcs : ∀ m : ℕ, (Lw ^ m) a₁ ∈
        LeftLeibnizAlgebra.lowerCentralSeries F L ((m + 1 : ℕ) : Ordinal.{v}) := fun m ↦ by
      induction m with
      | zero => rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one]; trivial
      | succ m ih =>
        have hord : (1 : Ordinal.{v}) ≤ ((m + 1 : ℕ) : Ordinal.{v}) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
        rw [Nat.cast_add_one (m + 1), LeftLeibnizAlgebra.lowerCentralSeries_add_one hord,
          pow_succ', mul_apply_eq_comp]
        exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top ih
    obtain ⟨c, hc⟩ := hnil
    have hpow_zero : (Lw ^ c) a₁ = 0 := by have hm := hpow_lcs c; rwa [hc, Submodule.mem_bot] at hm
    have hαc_mem : (α ^ c) • a₁ ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
      have hm := Submodule.neg_mem _ (hpow_sub c); rwa [hpow_zero, zero_sub, neg_neg] at hm
    have hα0 : α = 0 := by
      by_contra hne
      have ha1_mem := Submodule.smul_mem (LeftLeibnizAlgebra.leibnizKernel F L) (α ^ c)⁻¹ hαc_mem
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero c hne), one_smul] at ha1_mem
      exact ha1_notMem_A ha1_mem
    rw [hwa1_eq, hα0, zero_smul, zero_add]; exact huA
  have ha1b_mem : ∀ w : L, ⁅a₁, w⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L := fun w ↦ by
    have hsum := LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (R := F) (a₁ + w)
    rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add] at hsum
    have h1 := Submodule.add_mem _
      (Submodule.add_mem _ (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel a₁) (hba1_mem w))
      (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel w)
    have hsub := Submodule.sub_mem _ hsum h1
    rwa [show ⁅a₁, a₁⁆ + ⁅a₁, w⁆ + (⁅w, a₁⁆ + ⁅w, w⁆) - (⁅a₁, a₁⁆ + ⁅w, a₁⁆ + ⁅w, w⁆) =
      ⁅a₁, w⁆ by abel] at hsub
  obtain ⟨v₀, hv₀⟩ := exists_notMem_of_finrank_quotient_eq_one hcodimL
  have hdecompL := (exists_smul_add_mem_of_finrank_quotient_eq_one hcodimL hv₀).1
  rw [LeftLeibnizAlgebra.derivedIdeal_toSubmodule, LeftLeibnizAlgebra.bracketSubmodule_le_iff]
  intro x _ y _
  obtain ⟨rx, kx, hkx, rfl⟩ := hdecompL x; obtain ⟨cx, wx, hwxA, rfl⟩ := hK_decomp kx hkx
  rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie,
    LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hwxA, add_zero]
  refine Submodule.add_mem _ (Submodule.smul_mem _ rx ?_) (Submodule.smul_mem _ cx (ha1b_mem y))
  obtain ⟨ry, ky, hky, rfl⟩ := hdecompL y; obtain ⟨cy, wy, hwyA, rfl⟩ := hK_decomp ky hky
  rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.lie_smul,
    LeftLeibnizAlgebra.lie_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ ry
      (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel v₀))
    (Submodule.add_mem _ (Submodule.smul_mem _ cy (hba1_mem v₀))
      (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right v₀ hwyA))

/-- **Corollary 3** (`main.tex`, lines 425–431):
Let `L` be a finite-dimensional nilpotent left Leibniz algebra over a field `F`. Suppose that `L`
includes a maximal cyclic subalgebra `K`. If `K` is non-abelian, then `\gamma_j(L) = \gamma_j(K)`
for all `j ≥ 2`, and `\textbf{ncl}(L) = \textbf{ncl}(K)`. -/
theorem corollary3_nilpotencyClass_eq [FiniteDimensional F L] (hnil : IsNilpotent F L)
    {K : LeftLeibnizSubalgebra F L} (hmax : IsMaximalSubalgebra K)
    (hcyc : IsCyclicSubalgebra F K) (hnonab : ∃ x ∈ K, ∃ y ∈ K, ⁅x, y⁆ ≠ 0) :
    (∀ j : ℕ, 2 ≤ j →
      LeftLeibnizAlgebra.lowerCentralSeries F L (j : Ordinal.{v}) =
        (LeftLeibnizAlgebra.lowerCentralSeries F ↥K (j : Ordinal.{v})).map K.incl.toLinearMap) ∧
    nilpotencyClass F L = nilpotencyClass F ↥K := by
  have hder_le_A := derivedIdeal_le_leibnizKernel_of_maximal_cyclic hnil hmax hcyc hnonab
  have hA_eq := corollary2_leibnizKernel_eq_of_maximal_cyclic hnil hmax hcyc hnonab
  have hcomm_left : ∀ w y z : L, ⁅w, ⁅y, z⁆⁆ = ⁅y, ⁅w, z⁆⁆ := fun w y z ↦ by
    have hwy := hder_le_A (LeftLeibnizAlgebra.lie_mem_derivedIdeal w y)
    rw [leibniz_lie w y z, LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hwy z, zero_add]
  obtain ⟨a, rfl⟩ := hcyc
  have hAK_eq_γ2K : LeftLeibnizAlgebra.leibnizKernel F ↥(cyclicSubalgebra F a) =
      LeftLeibnizAlgebra.lowerCentralSeries F ↥(cyclicSubalgebra F a) 2 := by
    rw [← prop1_v a, LeftLeibnizAlgebra.lowerCentralSeries_two]
  have hγ_eq : ∀ j : ℕ, 2 ≤ j →
      LeftLeibnizAlgebra.lowerCentralSeries F L (j : Ordinal.{v}) =
        (LeftLeibnizAlgebra.lowerCentralSeries F ↥(cyclicSubalgebra F a)
          (j : Ordinal.{v})).map (cyclicSubalgebra F a).incl.toLinearMap := by
    intro j hj2; obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩; clear hj2
    induction m with
    | zero =>
      rw [zero_add]
      refine le_antisymm ?_
        (map_incl_lowerCentralSeries_le (cyclicSubalgebra F a) (by decide : 1 ≤ 2))
      rw [Nat.cast_two, LeftLeibnizAlgebra.lowerCentralSeries_two, ← hAK_eq_γ2K, ← hA_eq]
      exact hder_le_A
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hm2 : 1 ≤ m + 2 := by omega
      have hord1 : (1 : Ordinal.{v}) ≤ ((m + 1 : ℕ) : Ordinal.{v}) := by exact_mod_cast hm1
      have hord2 : (1 : Ordinal.{v}) ≤ ((m + 2 : ℕ) : Ordinal.{v}) := by exact_mod_cast hm2
      refine le_antisymm ?_ (map_incl_lowerCentralSeries_le (cyclicSubalgebra F a) (by omega))
      rw [show m + 1 + 2 = (m + 2) + 1 from rfl, Nat.cast_add_one (m + 2),
        LeftLeibnizAlgebra.lowerCentralSeries_add_one hord2, ih,
        LeftLeibnizAlgebra.lowerCentralSeries_add_one hord2, map_incl_bracketSubmodule,
        Submodule.map_top, LeftLeibnizSubalgebra.incl_range,
        LeftLeibnizAlgebra.bracketSubmodule_le_iff]
      intro w _ u hu
      have hu' : u ∈ LeftLeibnizAlgebra.bracketSubmodule F L (cyclicSubalgebra F a).toSubmodule
          ((LeftLeibnizAlgebra.lowerCentralSeries F ↥(cyclicSubalgebra F a)
            ((m + 1 : ℕ) : Ordinal.{v})).map (cyclicSubalgebra F a).incl.toLinearMap) := by
        rwa [show (m + 2 : ℕ) = (m + 1) + 1 from rfl, Nat.cast_add_one (m + 1),
          LeftLeibnizAlgebra.lowerCentralSeries_add_one hord1, map_incl_bracketSubmodule,
          Submodule.map_top, LeftLeibnizSubalgebra.incl_range] at hu
      refine LeftLeibnizAlgebra.bracketSubmodule_le_iff.mp ?_ w Submodule.mem_top u hu'
      rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]; intro w' _ v hv
      induction hv using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨y, hy, z, hz, rfl⟩ := h; rw [hcomm_left w' y z]
        have hzL := map_incl_lowerCentralSeries_le (cyclicSubalgebra F a) hm1 hz
        have hwz : ⁅w', z⁆ ∈
            LeftLeibnizAlgebra.lowerCentralSeries F L ((m + 2 : ℕ) : Ordinal.{v}) := by
          rw [show (m + 2 : ℕ) = (m + 1) + 1 from rfl, Nat.cast_add_one (m + 1),
            LeftLeibnizAlgebra.lowerCentralSeries_add_one hord1]
          exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hzL
        rw [ih] at hwz; exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule hy hwz
      | zero => rw [LeftLeibnizRing.lie_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
  refine ⟨hγ_eq, ?_⟩
  rw [nilpotencyClass_def, nilpotencyClass_def]; congr 1; ext c; dsimp
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · obtain ⟨x, hx, y, _, hxy⟩ := hnonab
    have hL_ne : LeftLeibnizAlgebra.lowerCentralSeries F L ((0 + 1 : ℕ) : Ordinal.{v}) ≠ ⊥ := by
      rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one]; intro htop
      have hx0 : x ∈ (⊥ : Submodule F L) := by rw [← htop]; trivial
      exact hxy (by rw [(Submodule.mem_bot F).mp hx0, LeftLeibnizRing.zero_lie])
    have hK_ne : LeftLeibnizAlgebra.lowerCentralSeries F ↥(cyclicSubalgebra F a)
        ((0 + 1 : ℕ) : Ordinal.{v}) ≠ ⊥ := by
      rw [zero_add, Nat.cast_one, LeftLeibnizAlgebra.lowerCentralSeries_one]; intro htop
      have hx0 : (⟨x, hx⟩ : ↥(cyclicSubalgebra F a)) ∈
          (⊥ : Submodule F ↥(cyclicSubalgebra F a)) := by rw [← htop]; trivial
      have hx0' : x = 0 := congrArg Subtype.val ((Submodule.mem_bot F).mp hx0)
      exact hxy (by rw [hx0', LeftLeibnizRing.zero_lie])
    exact ⟨fun h ↦ False.elim (hL_ne h), fun h ↦ False.elim (hK_ne h)⟩
  · rw [hγ_eq (c + 1) (by omega), ← Submodule.map_bot (cyclicSubalgebra F a).incl.toLinearMap]
    exact (Submodule.map_injective_of_injective (cyclicSubalgebra F a).incl_injective).eq_iff

/-- **Lemma 7** (``, `main.tex`, lines 433–456):
Let `L` be a nilpotent left Leibniz algebra over a field `F` of finite dimension `n + 1 ≥ 3`
(`2 ≤ n`). Suppose that `L` includes a maximal cyclic subalgebra `K`. Then `L` has an element `d`
such that `L = K ⊕ Fd` and `[K, d] = \langle 0 \rangle`. -/
theorem lemma7_exists_complement_right_annihilator (hnil : IsNilpotent F L) {n : ℕ}
    (hdim : Module.finrank F L = n + 1) (hn : 2 ≤ n) {K : LeftLeibnizSubalgebra F L}
    (hmax : IsMaximalSubalgebra K) (hcyc : IsCyclicSubalgebra F K) :
    ∃ d : L, d ∉ K ∧ K.toSubmodule ⊔ Submodule.span F {d} = ⊤ ∧
      K.toSubmodule ⊓ Submodule.span F {d} = ⊥ ∧ ∀ x ∈ K, ⁅x, d⁆ = 0 := by
  have : FiniteDimensional F L := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional F ↥K :=
    FiniteDimensional.of_injective K.incl.toLinearMap K.incl_injective
  obtain ⟨_, _, hcodimL⟩ := maximal_subalgebra_isIdeal_of_isNilpotent hnil hmax
  have hdimK : Module.finrank F ↥K = n := by
    have hadd := Submodule.finrank_quotient_add_finrank K.toSubmodule
    change Module.finrank F (L ⧸ K.toSubmodule) + Module.finrank F ↥K = Module.finrank F L at hadd
    rw [hcodimL, hdim] at hadd; omega
  have hcycK := (isCyclicSubalgebra_iff_isCyclicLeibniz K).mp hcyc
  have hnilK := hnil.subalgebra K
  obtain ⟨b⟩ := exists_cyclicNilpotentBasis_of_isCyclic_isNilpotent hcycK hnilK hdimK
  obtain ⟨⟨x₀, y₀, hxy₀⟩, _, _⟩ := cyclicNilpotentBasis_nonabelian_and_codim_leibnizKernel b hn
  have hnonab : ∃ x ∈ K, ∃ y ∈ K, ⁅x, y⁆ ≠ 0 :=
    ⟨x₀.1, x₀.2, y₀.1, y₀.2, fun h ↦ hxy₀ (Subtype.ext h)⟩
  have hder_le_A := derivedIdeal_le_leibnizKernel_of_maximal_cyclic hnil hmax hcyc hnonab
  have hA_eq := corollary2_leibnizKernel_eq_of_maximal_cyclic hnil hmax hcyc hnonab
  obtain ⟨b₀, hb₀⟩ := exists_notMem_of_finrank_quotient_eq_one hcodimL
  have ha1b₀_A : ⁅(b.elem 1 : L), b₀⁆ ∈ LeftLeibnizAlgebra.leibnizKernel F L :=
    hder_le_A (LeftLeibnizAlgebra.lie_mem_derivedIdeal (b.elem 1 : L) b₀)
  rw [hA_eq] at ha1b₀_A; obtain ⟨w, hwA, hwb₀⟩ := ha1b₀_A
  change (w : L) = ⁅(b.elem 1 : L), b₀⁆ at hwb₀
  have hw0 := repr_zero_eq_zero_of_mem_leibnizKernel b (by omega) hwA
  let β : ℕ → F := fun j ↦ if h : 1 ≤ j ∧ j ≤ n then b.basis.repr w ⟨j - 1, by omega⟩ else 0
  have hβ1 : β 1 = 0 := by have h1n : 1 ≤ 1 ∧ 1 ≤ n := ⟨le_rfl, by omega⟩; simp [β, h1n, hw0]
  have hw_sum : (w : L) = ∑ j ∈ Finset.Icc 2 n, β j • (b.elem j : L) := by
    have hval := coe_eq_sum_Icc_elem b w.2
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n)] at hval
    change (w : L) = β 1 • (b.elem 1 : L) + ∑ j ∈ Finset.Icc 2 n, β j • (b.elem j : L) at hval
    rwa [hβ1, zero_smul, zero_add] at hval
  let u : L := ∑ j ∈ Finset.Icc 2 n, β j • (b.elem (j - 1) : L)
  have huK : u ∈ K := Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (β j) (b.elem (j - 1)).2
  let d : L := b₀ - u
  have hd_notMem : d ∉ K := fun hdK ↦ hb₀ (by
    have h := Submodule.add_mem K.toSubmodule hdK huK; rwa [sub_add_cancel] at h)
  obtain ⟨_, hsup, hinf⟩ := exists_smul_add_mem_of_finrank_quotient_eq_one hcodimL hd_notMem
  have ha1d : ⁅(b.elem 1 : L), d⁆ = 0 := by
    dsimp [d, u]; rw [LeftLeibnizRing.lie_sub, ← hwb₀, hw_sum, lie_sum]
    have hsum_eq : ∑ j ∈ Finset.Icc 2 n, ⁅(b.elem 1 : L), β j • (b.elem (j - 1) : L)⁆ =
        ∑ j ∈ Finset.Icc 2 n, β j • (b.elem j : L) :=
      Finset.sum_congr rfl fun j hj ↦ by
        obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj; rw [LeftLeibnizAlgebra.lie_smul]
        have hstep := congrArg Subtype.val
          (b.lie_elem_one_of_lt (by omega : 1 ≤ j - 1) (by omega : j - 1 < n))
        change ⁅(b.elem 1 : L), (b.elem (j - 1) : L)⁆ = (b.elem (j - 1 + 1) : L) at hstep
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hstep; rw [hstep]
    rw [hsum_eq, sub_self]
  refine ⟨d, hd_notMem, hsup, hinf, fun x hx ↦ ?_⟩
  rw [coe_eq_sum_Icc_elem b hx, sum_lie]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [LeftLeibnizAlgebra.smul_lie]; obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · rw [ha1d, smul_zero]
  · have hjA : (b.elem j : L) ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
      rw [hA_eq]; exact ⟨b.elem j, b.elem_mem_leibnizKernel hj2 hjn, rfl⟩
    rw [LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hjA d, smul_zero]

end Corollaries2And3AndLemma7

/-! ### Theorem 1 / Theorem A (``, `main.tex`, lines 80–98 and 460–539) -/

section TheoremA
variable (F : Type u) (L : Type v) [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Type (i) in Theorem 1 (``, `main.tex`, lines 83, 490):
`L = K ⊕ \langle d \rangle` where `[d, d] = 0`, `[K, d] = [d, K] = \langle 0 \rangle`, and `K` has
a standard cyclic nilpotent basis `a_1, \ldots, a_n`. -/
def IsTheoremATypeI (K : LeftLeibnizSubalgebra F L) (n : ℕ) : Prop :=
  ∃ (b : CyclicNilpotentBasis F ↥K n) (d : L),
    K.toSubmodule ⊔ Submodule.span F {d} = ⊤ ∧ K.toSubmodule ⊓ Submodule.span F {d} = ⊥ ∧
    ⁅d, d⁆ = 0 ∧ (cyclicSubalgebra F d).toSubmodule = Submodule.span F {d} ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ⁅(b.elem k : L), d⁆ = 0 ∧ ⁅d, (b.elem k : L)⁆ = 0) ∧
    ∀ x ∈ K, ⁅x, d⁆ = 0 ∧ ⁅d, x⁆ = 0

/-- Type (ii) in Theorem 1 (``, `main.tex`, lines 85, 490):
`L = K + \langle d \rangle` where `\langle d \rangle = Fd ⊕ F[d, d]`, `[d, d] = \delta_n a_n ≠ 0`,
`[d, [d, d]] = 0`, `[K, \langle d \rangle] = [\langle d \rangle, K] = \langle 0 \rangle`, and `K`
has a standard cyclic nilpotent basis `a_1, \ldots, a_n`. -/
def IsTheoremATypeII (K : LeftLeibnizSubalgebra F L) (n : ℕ) : Prop :=
  ∃ (b : CyclicNilpotentBasis F ↥K n) (d : L) (δ_n : F),
    δ_n ≠ 0 ∧ K.toSubmodule ⊔ Submodule.span F {d} = ⊤ ∧
    K.toSubmodule ⊓ Submodule.span F {d} = ⊥ ∧
    K.toSubmodule ⊔ (cyclicSubalgebra F d).toSubmodule = ⊤ ∧
    ⁅d, d⁆ = δ_n • (b.elem n : L) ∧ ⁅d, d⁆ ≠ 0 ∧ ⁅d, ⁅d, d⁆⁆ = 0 ∧
    (cyclicSubalgebra F d).toSubmodule = Submodule.span F {d, ⁅d, d⁆} ∧
    Submodule.span F {d} ⊓ Submodule.span F {⁅d, d⁆} = ⊥ ∧
    ∀ x ∈ K, ∀ y ∈ cyclicSubalgebra F d, ⁅x, y⁆ = 0 ∧ ⁅y, x⁆ = 0

/-- Type (iii) in Theorem 1 (``, `main.tex`, lines 87–97, 492–539):
`K` has a standard cyclic nilpotent basis `a_1, \ldots, a_n`, and there exist `s ∉ K`, `2 ≤ t ≤ n`,
coefficients `\gamma` with `\gamma_t = 1`, and `\tau \in F` such that
`[s, a_k] = a_{t + k - 1} + \sum_{j = t + k}^n \gamma_{j - k + 1} a_j` (`1 ≤ k ≤ n - t + 1`),
`[s, a_j] = 0` (`n - t + 1 < j ≤ n`), `[a_1, s] = \tau a_{n - t + 2}` (repaired from
`-[a_1, \delta_n a_{n - t + 1}]` on `main.tex`, line 528), `[a_j, s] = 0` (`2 ≤ j ≤ n`), and
when `t < n` (`n - t + 1 ≥ 2`, `main.tex`, line 532), `[s, s] = 0` and `\langle s \rangle = Fs`,
while at the boundary `t = n`, `[s, s] = \delta_n a_n`, `[s, [s, s]] = 0`, and `\tau = 0`. -/
def IsTheoremATypeIII (K : LeftLeibnizSubalgebra F L) (n : ℕ) : Prop :=
  ∃ (b : CyclicNilpotentBasis F ↥K n) (s : L) (t : ℕ) (γ : ℕ → F) (τ : F),
    2 ≤ t ∧ t ≤ n ∧ γ t = 1 ∧
    K.toSubmodule ⊔ Submodule.span F {s} = ⊤ ∧ K.toSubmodule ⊓ Submodule.span F {s} = ⊥ ∧
    K.toSubmodule ⊔ (cyclicSubalgebra F s).toSubmodule = ⊤ ∧
    (∃ δ_n : F, ⁅s, s⁆ = δ_n • (b.elem n : L) ∧ ⁅s, ⁅s, s⁆⁆ = 0) ∧
    (t < n → ⁅s, s⁆ = 0 ∧ (cyclicSubalgebra F s).toSubmodule = Submodule.span F {s} ∧
      K.toSubmodule ⊓ (cyclicSubalgebra F s).toSubmodule = ⊥) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n - t + 1 →
      ⁅s, (b.elem k : L)⁆ = (b.elem (t + k - 1) : L) +
        ∑ j ∈ Finset.Icc (t + k) n, γ (j - k + 1) • (b.elem j : L)) ∧
    ⁅s, (b.elem (n - t + 1) : L)⁆ = (b.elem n : L) ∧
    (∀ j : ℕ, n - t + 1 < j → j ≤ n → ⁅s, (b.elem j : L)⁆ = 0) ∧
    ⁅(b.elem 1 : L), s⁆ = τ • (b.elem (n - t + 2) : L) ∧
    (t = n → τ = 0) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ n → ⁅(b.elem j : L), s⁆ = 0)

variable {F L}

/-- Key relation (`main.tex`, lines 505–517): if `d ∈ L` satisfies `[a_1, d] = 0` where
`b : CyclicNilpotentBasis F ↥K n` (`n ≥ 2`) and `\textbf{Leib}(L) = \textbf{Leib}(K)`, then
`[d, d] = \delta_n a_n` for some `\delta_n \in F`. -/
theorem exists_lie_self_eq_smul_elem_last {n : ℕ} (hn : 2 ≤ n) {K : LeftLeibnizSubalgebra F L}
    (b : CyclicNilpotentBasis F ↥K n)
    (hA_eq : LeftLeibnizAlgebra.leibnizKernel F L =
      (LeftLeibnizAlgebra.leibnizKernel F ↥K).map K.incl.toLinearMap)
    {d : L} (ha1d : ⁅(b.elem 1 : L), d⁆ = 0) :
    ∃ δ_n : F, ⁅d, d⁆ = δ_n • (b.elem n : L) := by
  have hdd_A : ⁅d, d⁆ ∈ (LeftLeibnizAlgebra.leibnizKernel F ↥K).map K.incl.toLinearMap := by
    rw [← hA_eq]; exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel d
  obtain ⟨w, hwA, hwd⟩ := hdd_A
  have hw0 := repr_zero_eq_zero_of_mem_leibnizKernel b (by omega) hwA
  have ha1w : ⁅b.elem 1, w⁆ = 0 := K.incl_injective <| by
    change ⁅(b.elem 1 : L), (w : L)⁆ = 0; have hwd' : (w : L) = ⁅d, d⁆ := hwd
    rw [hwd', leibniz_lie (b.elem 1 : L) d d, ha1d, LeftLeibnizRing.zero_lie,
      LeftLeibnizRing.lie_zero, add_zero]
  have hcoord : ∀ i : Fin n, i.1 + 1 < n → b.basis.repr w i = 0 := fun i hi ↦ by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | _
    · exact (congrArg (b.basis.repr w) (Fin.ext hi0)).trans hw0
    · let φ : ↥K →ₗ[F] F :=
        (Finsupp.lapply (R := F) ⟨i.1 + 1, hi⟩).comp b.basis.repr.toLinearMap
      have hlie := congrArg φ (congrArg (⁅b.elem 1, ·⁆) (b.basis.sum_repr w).symm)
      rw [ha1w, map_zero, lie_sum, map_sum] at hlie; rw [hlie]; symm
      rw [Finset.sum_eq_single i]
      · simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
          LeftLeibnizAlgebra.lie_smul, map_smul, b.basis_eq_elem i,
          b.lie_elem_one_of_lt (by omega) hi, b.elem_eq_basis ⟨i.1 + 1, hi⟩,
          Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
          LeftLeibnizAlgebra.lie_smul, map_smul, b.basis_eq_elem j]
        rcases lt_or_ge (j.1 + 1) n with hjn | hjn
        · rw [b.lie_elem_one_of_lt (by omega) hjn, b.elem_eq_basis ⟨j.1 + 1, hjn⟩,
            Module.Basis.repr_self, Finsupp.single_eq_of_ne, smul_zero]
          exact fun heq ↦ hji (Fin.ext (Nat.add_right_cancel (congrArg Fin.val heq).symm))
        · rw [show j.1 + 1 = n by omega, b.lie_elem_one_last, map_zero, Finsupp.zero_apply,
            smul_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i))
  have hw_eq : w = b.basis.repr w ⟨n - 1, by omega⟩ • b.elem n := by
    conv_lhs => rw [← b.basis.sum_repr w]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · rw [b.basis_eq_elem ⟨n - 1, by omega⟩, Nat.sub_add_cancel (by omega)]
    · intro i _ hin; have hne : i.1 ≠ n - 1 := fun h ↦ hin (Fin.ext h)
      rw [hcoord i (by omega), zero_smul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  refine ⟨b.basis.repr w ⟨n - 1, by omega⟩, ?_⟩
  have hwd' : ⁅d, d⁆ = (w : L) := hwd.symm; rw [hwd']; exact congrArg Subtype.val hw_eq

/-- **Theorem 1 / Theorem A** (``, `main.tex`, lines 80–98 and 460–539):
Let `L` be a nilpotent left Leibniz algebra of finite dimension `n + 1 ≥ 3` (`2 ≤ n`) over a
field `F`. Suppose that `L` includes a maximal cyclic subalgebra `K`. Then `L` is of Type (i),
Type (ii), or Type (iii). -/
theorem theoremA (hnil : IsNilpotent F L) {n : ℕ} (hdim : Module.finrank F L = n + 1)
    (hn : 2 ≤ n) {K : LeftLeibnizSubalgebra F L} (hmax : IsMaximalSubalgebra K)
    (hcyc : IsCyclicSubalgebra F K) :
    IsTheoremATypeI F L K n ∨ IsTheoremATypeII F L K n ∨ IsTheoremATypeIII F L K n := by
  classical
  have : FiniteDimensional F L := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional F ↥K :=
    FiniteDimensional.of_injective K.incl.toLinearMap K.incl_injective
  obtain ⟨_, _, hcodimL⟩ := maximal_subalgebra_isIdeal_of_isNilpotent hnil hmax
  let I := toIdealOfMaximal hnil hmax
  have hdimK : Module.finrank F ↥K = n := by
    have hadd := Submodule.finrank_quotient_add_finrank K.toSubmodule
    change Module.finrank F (L ⧸ K.toSubmodule) + Module.finrank F ↥K = Module.finrank F L at hadd
    rw [hcodimL, hdim] at hadd; omega
  have hcycK := (isCyclicSubalgebra_iff_isCyclicLeibniz K).mp hcyc
  have hnilK := hnil.subalgebra K
  obtain ⟨b⟩ := exists_cyclicNilpotentBasis_of_isCyclic_isNilpotent hcycK hnilK hdimK
  obtain ⟨⟨x₀, y₀, hxy₀⟩, _, _⟩ := cyclicNilpotentBasis_nonabelian_and_codim_leibnizKernel b hn
  have hnonab : ∃ x ∈ K, ∃ y ∈ K, ⁅x, y⁆ ≠ 0 :=
    ⟨x₀.1, x₀.2, y₀.1, y₀.2, fun h ↦ hxy₀ (Subtype.ext h)⟩
  have hder_le_A := derivedIdeal_le_leibnizKernel_of_maximal_cyclic hnil hmax hcyc hnonab
  have hA_eq := corollary2_leibnizKernel_eq_of_maximal_cyclic hnil hmax hcyc hnonab
  obtain ⟨d₀, hd₀_notMem, hsup₀, hinf₀, hKd₀⟩ :=
    lemma7_exists_complement_right_annihilator hnil hdim hn hmax hcyc
  let f₀ : LeftLeibnizDerivation F ↥K := idealLeftMulDeriv I d₀
  have hf₀_a1_A : f₀ (b.elem 1) ∈ LeftLeibnizAlgebra.leibnizKernel F ↥K := by
    have hmem : (f₀ (b.elem 1) : L) ∈
        (LeftLeibnizAlgebra.leibnizKernel F ↥K).map K.incl.toLinearMap := by
      rw [← hA_eq]; exact hder_le_A (LeftLeibnizAlgebra.lie_mem_derivedIdeal d₀ (b.elem 1 : L))
    obtain ⟨w, hw, hweq⟩ := hmem; exact Subtype.ext hweq ▸ hw
  let γ₀ : ℕ → F := fun j ↦
    if h : 1 ≤ j ∧ j ≤ n then b.basis.repr (f₀ (b.elem 1)) ⟨j - 1, by omega⟩ else 0
  have hγ₀_sum : f₀ (b.elem 1) = ∑ j ∈ Finset.Icc 1 n, γ₀ j • b.elem j :=
    (b.sum_Icc_elem_repr (f₀ (b.elem 1))).symm
  have hγ₀_one : γ₀ 1 = 0 := by
    have h1n : 1 ≤ 1 ∧ 1 ≤ n := ⟨le_rfl, by omega⟩; simp only [γ₀, h1n]
    exact repr_zero_eq_zero_of_mem_leibnizKernel b (by omega) hf₀_a1_A
  have hf₀_elem : ∀ {k : ℕ}, 1 ≤ k → k ≤ n →
      ⁅d₀, (b.elem k : L)⁆ = ∑ j ∈ Finset.Icc (k + 1) n, γ₀ (j - k + 1) • (b.elem j : L) := by
    intro k hk1 hkn
    have h3 := congrArg K.toSubmodule.subtype
      (lemma3_derivation_cyclic_nilpotent b f₀ γ₀ hγ₀_sum hk1 hkn)
    rw [map_add, map_smul, map_sum, hγ₀_one, mul_zero, zero_smul, zero_add] at h3
    exact h3.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
  by_cases hγ_all_zero : ∀ j : ℕ, 2 ≤ j → j ≤ n → γ₀ j = 0
  · have hd₀K : ∀ x ∈ K, ⁅d₀, x⁆ = 0 := fun x hx ↦ by
      rw [coe_eq_sum_Icc_elem b hx, lie_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk; rw [LeftLeibnizAlgebra.lie_smul, hf₀_elem hk1 hkn]
      suffices ∑ j ∈ Finset.Icc (k + 1) n, γ₀ (j - k + 1) • (b.elem j : L) = 0 by
        rw [this, smul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨hjk, hjn⟩ := Finset.mem_Icc.mp hj
      rw [hγ_all_zero (j - k + 1) (by omega) (by omega), zero_smul]
    by_cases hdd₀ : ⁅d₀, d₀⁆ = 0
    · left; exact ⟨b, d₀, hsup₀, hinf₀, hdd₀,
        cyclicSubalgebra_toSubmodule_eq_span_of_lie_self_eq_zero hdd₀,
        fun k _ _ ↦ ⟨hKd₀ (b.elem k : L) (b.elem k).2, hd₀K (b.elem k : L) (b.elem k).2⟩,
        fun x hx ↦ ⟨hKd₀ x hx, hd₀K x hx⟩⟩
    · right; left
      obtain ⟨δ_n, hδ_n⟩ :=
        exists_lie_self_eq_smul_elem_last hn b hA_eq (hKd₀ (b.elem 1 : L) (b.elem 1).2)
      have hδ_ne : δ_n ≠ 0 := fun h0 ↦ hdd₀ (by rw [hδ_n, h0, zero_smul])
      have hd3 : ⁅d₀, ⁅d₀, d₀⁆⁆ = 0 := by
        rw [hδ_n, LeftLeibnizAlgebra.lie_smul, hd₀K (b.elem n : L) (b.elem n).2, smul_zero]
      have hcyc_d₀ := cyclicSubalgebra_toSubmodule_eq_span_pair_of_ln_three_eq_zero (F := F) hd3
      have hspan_le_cyc : Submodule.span F {d₀} ≤ (cyclicSubalgebra F d₀).toSubmodule :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (self_mem_cyclicSubalgebra d₀)
      have hsup_cyc : K.toSubmodule ⊔ (cyclicSubalgebra F d₀).toSubmodule = ⊤ :=
        top_le_iff.mp (hsup₀.symm.le.trans (sup_le_sup_left hspan_le_cyc K.toSubmodule))
      have hinf_d_dd : Submodule.span F {d₀} ⊓ Submodule.span F {⁅d₀, d₀⁆} = ⊥ := by
        rw [← inf_comm]; refine eq_bot_iff.mpr ((inf_le_inf_right _ ?_).trans hinf₀.le)
        rw [Submodule.span_singleton_le_iff_mem, hδ_n]
        exact Submodule.smul_mem _ δ_n (b.elem n).2
      refine ⟨b, d₀, δ_n, hδ_ne, hsup₀, hinf₀, hsup_cyc, hδ_n, hdd₀, hd3, hcyc_d₀, hinf_d_dd,
        fun x hx y hy ↦ ?_⟩
      change y ∈ (cyclicSubalgebra F d₀).toSubmodule at hy; rw [hcyc_d₀] at hy
      induction hy using Submodule.span_induction with
      | mem _ h =>
        rcases h with rfl | rfl
        · exact ⟨hKd₀ x hx, hd₀K x hx⟩
        · have han_A : (b.elem n : L) ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
            rw [hA_eq]; exact ⟨b.elem n, b.elem_mem_leibnizKernel hn le_rfl, rfl⟩
          rw [hδ_n, LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie,
            lie_elem_last_eq_zero b hx,
            LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel han_A x, smul_zero]
          exact ⟨rfl, rfl⟩
      | zero => simp
      | add _ _ _ _ ha hb =>
        rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie, ha.1, hb.1, ha.2, hb.2, add_zero]
        exact ⟨rfl, rfl⟩
      | smul r _ _ ha =>
        rw [LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie, ha.1, ha.2, smul_zero]
        exact ⟨rfl, rfl⟩
  · right; right; push Not at hγ_all_zero
    have hex_t : ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ γ₀ j ≠ 0 :=
      let ⟨j, hj2, hjn, hne⟩ := hγ_all_zero; ⟨j, hj2, hjn, hne⟩
    let t := Nat.find hex_t
    obtain ⟨ht2, htn, hγ₀_t_ne⟩ := Nat.find_spec hex_t
    have hγ₀_lt : ∀ m < t, γ₀ m = 0 := fun m hmt ↦ by
      by_cases hm2 : 2 ≤ m
      · exact Classical.not_not.mp fun hne ↦
          Nat.find_min hex_t hmt ⟨hm2, hmt.le.trans htn, hne⟩
      · rcases Nat.eq_zero_or_pos m with rfl | _
        · simp [γ₀]
        · rw [show m = 1 by omega]; exact hγ₀_one
    let d : L := (γ₀ t)⁻¹ • d₀
    let γ : ℕ → F := fun j ↦ (γ₀ t)⁻¹ * γ₀ j
    have hγ_t : γ t = 1 := inv_mul_cancel₀ hγ₀_t_ne
    have hγ_lt : ∀ m < t, γ m = 0 := fun m hmt ↦ by simp [γ, hγ₀_lt m hmt]
    have hd_notMem : d ∉ K := fun hdK ↦ hd₀_notMem (by
      have h := Submodule.smul_mem K.toSubmodule (γ₀ t) hdK; dsimp [d] at h
      rwa [smul_smul, mul_inv_cancel₀ hγ₀_t_ne, one_smul] at h)
    have hKd : ∀ x ∈ K, ⁅x, d⁆ = 0 := fun x hx ↦ by
      dsimp [d]; rw [LeftLeibnizAlgebra.lie_smul, hKd₀ x hx, smul_zero]
    have hd_elem : ∀ {k : ℕ}, 1 ≤ k → k ≤ n →
        ⁅d, (b.elem k : L)⁆ = ∑ j ∈ Finset.Icc (k + 1) n, γ (j - k + 1) • (b.elem j : L) := by
      intro k hk1 hkn; dsimp [d, γ]
      rw [LeftLeibnizAlgebra.smul_lie, hf₀_elem hk1 hkn, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]
    have hd_le : ∀ k : ℕ, 1 ≤ k → k ≤ n - t + 1 →
        ⁅d, (b.elem k : L)⁆ = (b.elem (t + k - 1) : L) +
          ∑ j ∈ Finset.Icc (t + k) n, γ (j - k + 1) • (b.elem j : L) := by
      intro k hk1 hkt; rw [hd_elem hk1 (by omega)]
      have hsub : Finset.Icc (t + k - 1) n ⊆ Finset.Icc (k + 1) n := fun j hj ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      rw [← Finset.sum_subset hsub]
      · have hsplit : Finset.Icc (t + k - 1) n = insert (t + k - 1) (Finset.Icc (t + k) n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        congr 1; rw [show t + k - 1 - k + 1 = t by omega, hγ_t, one_smul]
      · intro j hj hnot; obtain ⟨hjk, hjn⟩ := Finset.mem_Icc.mp hj
        rw [Finset.mem_Icc, not_and_or] at hnot
        have hjlt : j < t + k - 1 := by rcases hnot with h1 | h2 <;> omega
        rw [hγ_lt (j - k + 1) (by omega), zero_smul]
    have hd_last : ⁅d, (b.elem (n - t + 1) : L)⁆ = (b.elem n : L) := by
      rw [hd_le (n - t + 1) (by omega) le_rfl, show t + (n - t + 1) - 1 = n by omega,
        Finset.Icc_eq_empty (by omega : ¬(t + (n - t + 1) ≤ n)), Finset.sum_empty, add_zero]
    have hd_gt : ∀ j : ℕ, n - t + 1 < j → j ≤ n → ⁅d, (b.elem j : L)⁆ = 0 := by
      intro j hjt hjn; rw [hd_elem (by omega) hjn]; refine Finset.sum_eq_zero fun m hm ↦ ?_
      obtain ⟨hmj, hmn⟩ := Finset.mem_Icc.mp hm; rw [hγ_lt (m - j + 1) (by omega), zero_smul]
    obtain ⟨δ_n, hδ_n⟩ :=
      exists_lie_self_eq_smul_elem_last hn b hA_eq (hKd (b.elem 1 : L) (b.elem 1).2)
    by_cases htn_lt : t < n
    · let x : L := δ_n • (b.elem (n - t + 1) : L)
      have hx_A : x ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
        refine Submodule.smul_mem _ δ_n ?_
        rw [hA_eq]; exact ⟨b.elem (n - t + 1), b.elem_mem_leibnizKernel (by omega) (by omega), rfl⟩
      let s : L := d - x
      have hs_notMem : s ∉ K := fun hsK ↦ hd_notMem (by
        have h := Submodule.add_mem K.toSubmodule hsK
          (Submodule.smul_mem _ δ_n (b.elem (n - t + 1)).2)
        rwa [sub_add_cancel] at h)
      obtain ⟨_, hsup_s, hinf_s⟩ :=
        exists_smul_add_mem_of_finrank_quotient_eq_one hcodimL hs_notMem
      have hss : ⁅s, s⁆ = 0 := by
        dsimp [s, x]
        rw [LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hx_A,
          sub_zero, LeftLeibnizRing.lie_sub, hδ_n, LeftLeibnizAlgebra.lie_smul, hd_last, sub_self]
      have hcyc_s := cyclicSubalgebra_toSubmodule_eq_span_of_lie_self_eq_zero (F := F) hss
      have hs_left_eq : ∀ y : L, ⁅s, y⁆ = ⁅d, y⁆ := fun y ↦ by
        dsimp [s]
        rw [LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hx_A,
          sub_zero]
      have ha1_s : ⁅(b.elem 1 : L), s⁆ = (-δ_n) • (b.elem (n - t + 2) : L) := by
        dsimp [s, x]
        rw [LeftLeibnizRing.lie_sub, hKd (b.elem 1 : L) (b.elem 1).2, zero_sub,
          LeftLeibnizAlgebra.lie_smul, neg_smul]
        have hstep := congrArg Subtype.val
          (b.lie_elem_one_of_lt (by omega : 1 ≤ n - t + 1) (by omega : n - t + 1 < n))
        change ⁅(b.elem 1 : L), (b.elem (n - t + 1) : L)⁆ = (b.elem (n - t + 1 + 1) : L) at hstep
        rw [show n - t + 1 + 1 = n - t + 2 by omega] at hstep; rw [hstep]
      have haj_s : ∀ j : ℕ, 2 ≤ j → j ≤ n → ⁅(b.elem j : L), s⁆ = 0 := fun j hj2 hjn ↦ by
        have hjA : (b.elem j : L) ∈ LeftLeibnizAlgebra.leibnizKernel F L := by
          rw [hA_eq]; exact ⟨b.elem j, b.elem_mem_leibnizKernel hj2 hjn, rfl⟩
        exact LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hjA s
      refine ⟨b, s, t, γ, -δ_n, ht2, htn, hγ_t, hsup_s, hinf_s, hcyc_s ▸ hsup_s,
        ⟨0, by simp [hss], by simp [hss]⟩, fun _ ↦ ⟨hss, hcyc_s, hcyc_s ▸ hinf_s⟩,
        fun k hk1 hkt ↦ by rw [hs_left_eq]; exact hd_le k hk1 hkt,
        by rw [hs_left_eq]; exact hd_last,
        fun j hjt hjn ↦ by rw [hs_left_eq]; exact hd_gt j hjt hjn, ha1_s,
        fun h ↦ False.elim ((ne_of_lt htn_lt) h), haj_s⟩
    · have hteq : t = n := by omega
      obtain ⟨_, hsup_d, hinf_d⟩ :=
        exists_smul_add_mem_of_finrank_quotient_eq_one hcodimL hd_notMem
      have hspan_le_cyc : Submodule.span F {d} ≤ (cyclicSubalgebra F d).toSubmodule :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (self_mem_cyclicSubalgebra d)
      have hsup_cyc : K.toSubmodule ⊔ (cyclicSubalgebra F d).toSubmodule = ⊤ :=
        top_le_iff.mp (hsup_d.symm.le.trans (sup_le_sup_left hspan_le_cyc K.toSubmodule))
      have hd3 : ⁅d, ⁅d, d⁆⁆ = 0 := by
        rw [hδ_n, LeftLeibnizAlgebra.lie_smul, hd_gt n (by omega) le_rfl, smul_zero]
      refine ⟨b, d, t, γ, 0, ht2, htn, hγ_t, hsup_d, hinf_d, hsup_cyc, ⟨δ_n, hδ_n, hd3⟩,
        fun hlt ↦ False.elim ((ne_of_lt hlt) hteq), hd_le, hd_last, hd_gt,
        by rw [hKd (b.elem 1 : L) (b.elem 1).2, zero_smul], fun _ ↦ rfl,
        fun j _ _ ↦ hKd (b.elem j : L) (b.elem j).2⟩

end TheoremA

end Papers.arxiv_2104_03371
