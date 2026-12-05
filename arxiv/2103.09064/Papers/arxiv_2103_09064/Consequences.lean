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
public import Papers.arxiv_2103_09064.Bijection
public import Papers.arxiv_2103_09064.StarLength

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Subgroup.Simple
import TauCeti.Topology.Compactification.OnePoint.Stabilizer

/-!
# Connecting Two Types of Representations of a Permutation of `𝔽_q`: Consequences

This file formalizes Section 4 of Zhiguo Ding,
*Connecting two types of representations of a permutation of `𝔽_q`* (`arXiv:2103.09064`,
DOI `10.1016/j.disc.2019.111793`), including Corollary ``, the combinatorial
characterization of Carlitz rank, Theorem `` (proved directly under standard Lean
axioms via star-transposition length and `PGL(2, F)` three-point rigidity), Theorem
`` (via disjoint cycle decomposition into `2`-cycles `(b, ∞)`), concrete exact-rank
instantiations of Theorem ``, and the uniform recovery of the `2`-cycle formulas of
Carlitz (1953) and Zieve (2014).

## Main declarations

- `algRep_fixes_infty_is_poly`, `polyRepEquiv`, `card_algPolyRep_eq_card_combRep` (``):
  for any permutation `f` of `𝔽_q`, the leading Möbius map in any algebraic representation is a
  degree-one polynomial, yielding `AlgPolyRep hq f k ≃ CombRep (extendPerm f) k`.
- `hasCarlitzRep_iff_hasCombRep`, `carlitzRank_eq_sInf_combRep`, `hasCarlitzRep_carlitzRank`,
  `carlitzRank_le_of_hasCarlitzRep`: combinatorial characterization and attainment of Carlitz rank.
- `carlitzRank_le_of_mul_perm`, `carlitzRank_eq_of_mul_perm` (``): for
  `extendPerm f = pglPerm μ * σ`, the Carlitz rank of `f` is at most `starLength σ`, and equals
  `starLength σ` whenever `Fintype.card F ≥ starLength σ + movedFiniteCount σ + 2`.
- `carlitzRank_powSubTwoFieldPerm_eq_one`, `carlitzRank_swap_eq_three`: concrete intended-domain
  instantiations of Theorem `` in both branches (`σ ∞ ≠ ∞` for `q ≥ 4` and `σ ∞ = ∞`
  for `q ≥ 7`).
- `exists_carlitzRep`, `carlitz_theorem`, `carlitz_subgroup_eq_top`,
  `carlitz_cycle_decomposition_optimal` (``): for `q > 2`, every permutation of
  `𝔽_q` is a composition of `x^{q - 2}` and degree-one polynomials, constructed explicitly from
  disjoint cycles and optimal when `q ≥ 2 * s + t + 2`.
- `swap_zero_carlitz_formula`, `swap_zero_zieve_monic_formula`, `swap_zero_zieve_formula`:
  uniform recovery of the Carlitz (1953) and Zieve (2014) algebraic expressions for `(0, a)`
  (`a ∈ 𝔽_q^*`) via `mapG` applied to `(a, 0, a)` and `(0, a, 0)`.

## Source correspondence

- Corollary `` (`main.tex:394-410`): `algRep_fixes_infty_is_poly`, `polyRepEquiv`,
  `card_algPolyRep_eq_card_combRep`.
- Combinatorial characterization of Carlitz rank (`main.tex:430-434`):
  `hasCarlitzRep_iff_hasCombRep`, `carlitzRank_eq_sInf_combRep`.
- Theorem `` (`main.tex:438-442`): `carlitzRank_le_of_mul_perm`,
  `carlitzRank_eq_of_mul_perm`.
- Theorem `` and cycle-decomposition construction (`main.tex:415-417, 444-465`):
  `exists_carlitzRep`, `carlitz_theorem`, `carlitz_subgroup_eq_top`,
  `carlitz_cycle_decomposition_optimal`.
- Recovery of Carlitz (1953) and Zieve (2014) formulas (`main.tex:467-489`):
  `swap_zero_carlitz_formula`, `swap_zero_zieve_monic_formula`, `swap_zero_zieve_formula`.

## Formalization Notes

None (all Section 4 claims hold verbatim; see `README.md#formalization-notes` for a Section 2
remark).
-/

public section

namespace Papers.arxiv_2103_09064

open scoped MatrixGroups
open Polynomial OnePoint

section CorollaryFq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Corollary ``, first assertion: if `f` is a permutation of `𝔽_q` extended to
`ℙ¹(𝔽_q)` fixing `∞`, then in any algebraic representation `extendPerm f = μ ∘ algWord hq a`,
the degree-one rational function `μ ∈ PGL(2, F)` must come from a (unique) degree-one polynomial
in `F[X]`. -/
theorem algRep_fixes_infty_is_poly (hq : 2 < Fintype.card F) (f : Equiv.Perm F) {k : ℕ}
    (r : AlgRep hq (extendPerm f) k) :
    ∃! p : DegOnePoly F, polyToPGL p = r.mobius := by
  have hfix : r.mobius • (∞ : OnePoint F) = ∞ := by
    have hinf := congrArg (fun σ : Equiv.Perm (OnePoint F) ↦ σ ∞) r.eq_perm
    simpa [Equiv.Perm.mul_apply] using hinf.symm
  obtain ⟨p, hp⟩ := (pgl_fixes_infty_iff_exists_poly r.mobius).mp hfix
  exact ⟨p, hp, fun q hq' ↦ polyToPGL_injective (hq'.trans hp.symm)⟩

/-- Equivalence between `AlgPolyRep hq f k` and `AlgRep hq (extendPerm f) k`. -/
noncomputable def algPolyRepEquivAlgRep (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (k : ℕ) :
    AlgPolyRep hq f k ≃ AlgRep hq (extendPerm f) k where
  toFun r :=
    { mobius := polyToPGL r.poly
      shifts := r.shifts
      eq_perm := by rw [pglPerm_polyToPGL]; exact r.eq_perm }
  invFun r :=
    let hp := algRep_fixes_infty_is_poly hq f r
    { poly := hp.choose
      shifts := r.shifts
      eq_perm := by
        rw [← pglPerm_polyToPGL, hp.choose_spec.1]
        exact r.eq_perm }
  left_inv r := by
    apply AlgPolyRep.ext
    · dsimp
      have hp := algRep_fixes_infty_is_poly hq f
        { mobius := polyToPGL r.poly
          shifts := r.shifts
          eq_perm := by rw [pglPerm_polyToPGL]; exact r.eq_perm }
      exact polyToPGL_injective hp.choose_spec.1
    · rfl
  right_inv r := by
    apply AlgRep.ext
    · dsimp
      exact (algRep_fixes_infty_is_poly hq f r).choose_spec.1
    · rfl

/-- Corollary ``, second assertion: for any permutation `f` of `𝔽_q` (`q > 2`) and any
`k : ℕ`, the set of polynomial algebraic representations `AlgPolyRep hq f k` is naturally
bijective to the set `CombRep (extendPerm f) k` of combinatorial representations. -/
noncomputable def polyRepEquiv (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (k : ℕ) :
    AlgPolyRep hq f k ≃ CombRep (extendPerm f) k :=
  (algPolyRepEquivAlgRep hq f k).trans (repEquiv hq (extendPerm f) k)

/-- Cardinality consequence of Corollary ``. -/
theorem card_algPolyRep_eq_card_combRep (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (k : ℕ) :
    Fintype.card (AlgPolyRep hq f k) = Fintype.card (CombRep (extendPerm f) k) :=
  Fintype.card_congr (polyRepEquiv hq f k)

end CorollaryFq

section CarlitzRankBridge

/-- Composition of two degree-one polynomial permutations is a degree-one polynomial permutation. -/
private theorem polyPerm_mul_polyPerm {F : Type*} [Field F] (p q : DegOnePoly F) :
    ∃ r : DegOnePoly F, polyPerm p * polyPerm q = polyPerm r := by
  have hp1 : p.1.coeff 1 ≠ 0 := degOnePoly_coeff_one_ne_zero p
  have hq1 : q.1.coeff 1 ≠ 0 := degOnePoly_coeff_one_ne_zero q
  refine ⟨mkDegOnePoly (mul_ne_zero hp1 hq1) (p.1.coeff 1 * q.1.coeff 0 + p.1.coeff 0), ?_⟩
  ext x
  have hp := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq p.2)
  have hq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq q.2)
  simp only [Equiv.Perm.mul_apply, polyPerm_apply, mkDegOnePoly_eval]
  conv_lhs => rw [hp, hq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Scaling commutation on `F`: `powSubTwoFieldPerm hq` conjugated by scalar multiplication `c * ·`
is scalar multiplication by `c⁻¹`. -/
private theorem powSubTwoFieldPerm_mul_scale {F : Type*} [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) {c : F} (hc : c ≠ 0) :
    powSubTwoFieldPerm hq * polyPerm (mkDegOnePoly hc 0) =
      polyPerm (mkDegOnePoly (inv_ne_zero hc) 0) * powSubTwoFieldPerm hq := by
  ext x
  simp only [Equiv.Perm.mul_apply, powSubTwoFieldPerm_apply, polyPerm_mkDegOnePoly, add_zero,
    pow_card_sub_two_eq_inv hq, mul_inv]

/-- Factorization of a degree-one polynomial into scaling `c * x` followed by a monic translation
`x - a`. -/
private theorem polyPerm_eq_scale_mul_sub {F : Type*} [Field F] [DecidableEq F] (p : DegOnePoly F) :
    ∃ (c : F) (hc : c ≠ 0) (a : F),
      extendPerm (polyPerm p) = extendPerm (polyPerm (mkDegOnePoly hc 0)) * subPerm a := by
  have hc : p.1.coeff 1 ≠ 0 := degOnePoly_coeff_one_ne_zero p
  refine ⟨p.1.coeff 1, hc, -(p.1.coeff 0 / p.1.coeff 1), ?_⟩
  ext x
  cases x with
  | infty => simp
  | coe y =>
    have hp := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq p.2)
    simp only [Equiv.Perm.mul_apply, extendPerm_apply_coe, polyPerm_apply, mkDegOnePoly_eval,
      subPerm_apply_coe, add_zero]
    congr 1
    conv_lhs => rw [hp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hc]
    ring

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Normalizing a general `carlitzWord` so that all inner degree-one polynomials are monic
translations `x - a_i`: every `carlitzWord hq θ` of length `n` gives an element of
`AlgPolyRep hq (carlitzWord hq θ) n`. -/
private theorem nonempty_algPolyRep_of_carlitzWord (hq : 2 < Fintype.card F) :
    ∀ {n : ℕ} (θ : Fin (n + 1) → DegOnePoly F),
      Nonempty (AlgPolyRep hq (carlitzWord hq θ) n)
  | 0, θ =>
    ⟨{ poly := θ 0
       shifts := Fin.elim0
       eq_perm := by simp [carlitzWord_zero] }⟩
  | n + 1, θ => by
    obtain ⟨r⟩ := nonempty_algPolyRep_of_carlitzWord hq (fun i ↦ θ i.succ)
    obtain ⟨c, hc, a, hfac⟩ := polyPerm_eq_scale_mul_sub r.poly
    obtain ⟨p', hp'⟩ := polyPerm_mul_polyPerm (θ 0) (mkDegOnePoly (inv_ne_zero hc) 0)
    refine ⟨{ poly := p'
              shifts := Fin.snoc (α := fun _ ↦ F) r.shifts a
              eq_perm := ?_ }⟩
    have hsnoc_cast :
        (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ F) r.shifts a i.castSucc) = r.shifts := by
      funext i
      exact Fin.snoc_castSucc (α := fun _ ↦ F) a r.shifts i
    have hsnoc_last : Fin.snoc (α := fun _ ↦ F) r.shifts a (Fin.last n) = a :=
      Fin.snoc_last (α := fun _ ↦ F) a r.shifts
    have hcomm :
        powSubTwoPerm hq * extendPerm (polyPerm (mkDegOnePoly hc 0)) =
          extendPerm (polyPerm (mkDegOnePoly (inv_ne_zero hc) 0)) * powSubTwoPerm hq := by
      rw [powSubTwoPerm_def, ← map_mul, ← map_mul, powSubTwoFieldPerm_mul_scale hq hc]
    rw [carlitzWord_succ, map_mul, map_mul, r.eq_perm, hfac, algWord_succ, hsnoc_cast, hsnoc_last,
      ← powSubTwoPerm_def]
    calc
      extendPerm (polyPerm (θ 0)) * powSubTwoPerm hq *
          (extendPerm (polyPerm (mkDegOnePoly hc 0)) * subPerm a * algWord hq r.shifts)
        = extendPerm (polyPerm (θ 0)) *
            (powSubTwoPerm hq * extendPerm (polyPerm (mkDegOnePoly hc 0))) *
            (subPerm a * algWord hq r.shifts) := by group
      _ = (extendPerm (polyPerm (θ 0)) *
            extendPerm (polyPerm (mkDegOnePoly (inv_ne_zero hc) 0))) *
            (powSubTwoPerm hq * subPerm a * algWord hq r.shifts) := by rw [hcomm]; group
      _ = extendPerm (polyPerm p') * (powSubTwoPerm hq * subPerm a * algWord hq r.shifts) := by
            rw [← map_mul, hp']

/-- Expressing `extendPerm (polyPerm p) * algWord hq a` as `extendPerm (carlitzWord hq θ)`. -/
private theorem exists_carlitzWord_eq_algPoly (hq : 2 < Fintype.card F) :
    ∀ {n : ℕ} (p : DegOnePoly F) (a : Fin n → F),
      ∃ θ : Fin (n + 1) → DegOnePoly F,
        extendPerm (carlitzWord hq θ) = extendPerm (polyPerm p) * algWord hq a
  | 0, p, _ =>
    ⟨fun _ ↦ p, by simp [carlitzWord_zero]⟩
  | n + 1, p, a => by
    let q : DegOnePoly F := mkDegOnePoly one_ne_zero (-(a (Fin.last n)))
    obtain ⟨θ', hθ'⟩ := exists_carlitzWord_eq_algPoly hq q (fun i ↦ a i.castSucc)
    refine ⟨Fin.cons (α := fun _ ↦ DegOnePoly F) p θ', ?_⟩
    have hsub : subPerm (a (Fin.last n)) = extendPerm (polyPerm q) := by
      ext x
      cases x with
      | infty => simp
      | coe y => simp [q, sub_eq_add_neg]
    have htail :
        (fun i : Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ DegOnePoly F) p θ' i.succ) = θ' := by
      funext i
      exact Fin.cons_succ (α := fun _ ↦ DegOnePoly F) p θ' i
    rw [carlitzWord_succ, Fin.cons_zero, htail, map_mul, map_mul, hθ', ← powSubTwoPerm_def,
      ← hsub, algWord_succ]
    group

/-- Equivalence between general Carlitz representations of length `n` and combinatorial
representations of length `n` (`main.tex:430-434`). -/
theorem hasCarlitzRep_iff_hasCombRep (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (n : ℕ) :
    HasCarlitzRep hq f n ↔ HasCombRep f n := by
  constructor
  · intro hf
    rw [hasCarlitzRep_iff] at hf
    obtain ⟨θ, rfl⟩ := hf
    obtain ⟨r⟩ := nonempty_algPolyRep_of_carlitzWord hq θ
    let c := polyRepEquiv hq (carlitzWord hq θ) n r
    exact (hasCombRep_iff _ n).mpr ⟨c.mobius, c.points, c.eq_perm⟩
  · intro hc
    obtain ⟨ν, b, hrep⟩ := (hasCombRep_iff f n).mp hc
    let r : AlgPolyRep hq f n := (polyRepEquiv hq f n).symm ⟨ν, b, hrep⟩
    obtain ⟨θ, hθ⟩ := exists_carlitzWord_eq_algPoly hq r.poly r.shifts
    rw [hasCarlitzRep_iff]
    exact ⟨θ, extendPerm_injective (r.eq_perm.trans hθ.symm)⟩

/-- Combinatorial characterization of Carlitz rank (`main.tex:430-434`): `carlitzRank hq f` equals
the smallest `n : ℕ` for which `extendPerm f` admits a combinatorial representation
`extendPerm f = ν ∘ (b_1, ∞) ∘ ⋯ ∘ (b_n, ∞)`. -/
theorem carlitzRank_eq_sInf_combRep (hq : 2 < Fintype.card F) (f : Equiv.Perm F) :
    carlitzRank hq f = sInf { n : ℕ | HasCombRep f n } := by
  rw [carlitzRank_def]
  congr 1
  ext n
  exact hasCarlitzRep_iff_hasCombRep hq f n

end CarlitzRankBridge

section CrankAndCarlitz

/-- Rigidity of `PGL(2, F)`: if an element `g ∈ PGL(2, F)` fixes at least three distinct points
of `OnePoint F`, then `g = 1`. -/
private theorem pgl_eq_one_of_three_fixed {F : Type*} [Field F] [DecidableEq F]
    {g : PGL(2, F)} {S : Finset (OnePoint F)}
    (hcard : 3 ≤ S.card) (hfix : ∀ x ∈ S, g • x = x) :
    g = 1 := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  have hmem : g ∈ fixingSubgroup PGL(2, F) ({x, y, z} : Set (OnePoint F)) := by
    intro ⟨u, hu⟩
    rcases hu with rfl | rfl | rfl
    · exact hfix u hx
    · exact hfix u hy
    · exact hfix u hz
  rw [OnePoint.fixingSubgroup_pgl_eq_bot hxy hxz hyz] at hmem
  exact Subgroup.mem_bot.mp hmem

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Theorem `` (upper bound): if `extendPerm f = pglPerm μ * σ`, then the Carlitz
rank of `f` is at most `starLength σ` (which equals `s + t` if `σ ∞ = ∞` and `s + t - 1`
otherwise). -/
theorem carlitzRank_le_of_mul_perm (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (μ : PGL(2, F))
    (σ : Equiv.Perm (OnePoint F)) (hf : extendPerm f = pglPerm μ * σ) :
    carlitzRank hq f ≤ starLength σ := by
  rw [carlitzRank_eq_sInf_combRep]
  obtain ⟨b, hb⟩ := exists_combWord_eq_of_perm σ
  have hmem : starLength σ ∈ { n : ℕ | HasCombRep f n } := by
    rw [Set.mem_ofPred_eq, hasCombRep_iff]
    exact ⟨μ, b, by rw [hf, hb]⟩
  exact Nat.sInf_le hmem

/-- Theorem `` (exact formula, `main.tex:438-442`):
Let `f = μ ∘ σ` be a permutation of `𝔽_q` (`q > 2`), where `μ ∈ PGL(2, F)` is a degree-one
rational function and `σ` is a permutation of `ℙ¹(𝔽_q)` moving `s = movedFiniteCount σ` points
in `𝔽_q` and having `t = nontrivialOrbitCount σ` nontrivial orbits. With `n := starLength σ`
(`s + t` if `σ ∞ = ∞`, and `s + t - 1` if `σ ∞ ≠ ∞`), if `q ≥ n + s + 2` then the Carlitz rank
of `f` equals `n`. -/
theorem carlitzRank_eq_of_mul_perm (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (μ : PGL(2, F))
    (σ : Equiv.Perm (OnePoint F)) (hf : extendPerm f = pglPerm μ * σ)
    (hbound : starLength σ + movedFiniteCount σ + 2 ≤ Fintype.card F) :
    carlitzRank hq f = starLength σ := by
  classical
  apply le_antisymm (carlitzRank_le_of_mul_perm hq f μ σ hf)
  rw [carlitzRank_eq_sInf_combRep]
  have hne : { n : ℕ | HasCombRep f n }.Nonempty := by
    obtain ⟨b, hb⟩ := exists_combWord_eq_of_perm (extendPerm f)
    exact ⟨starLength (extendPerm f), (hasCombRep_iff f _).mpr ⟨1, b, by simpa using hb.symm⟩⟩
  have hmem : sInf { n : ℕ | HasCombRep f n } ∈ { n : ℕ | HasCombRep f n } :=
    Nat.sInf_mem hne
  have hr_le : sInf { n : ℕ | HasCombRep f n } ≤ starLength σ := by
    rw [← carlitzRank_eq_sInf_combRep hq f]
    exact carlitzRank_le_of_mul_perm hq f μ σ hf
  set r : ℕ := sInf { n : ℕ | HasCombRep f n }
  by_contra hlt
  have hr_lt : r < starLength σ := Nat.lt_of_not_ge hlt
  rw [Set.mem_ofPred_eq, hasCombRep_iff] at hmem
  obtain ⟨ν, b, hrep⟩ := hmem
  have hmul : pglPerm (ν⁻¹ * μ) = combWord b * σ⁻¹ := by
    have h1 : pglPerm ν * combWord b = pglPerm μ * σ := hrep.symm.trans hf
    rw [map_mul, map_inv]
    calc
      (pglPerm ν)⁻¹ * pglPerm μ = (pglPerm ν)⁻¹ * (pglPerm μ * σ) * σ⁻¹ := by group
      _ = (pglPerm ν)⁻¹ * (pglPerm ν * combWord b) * σ⁻¹ := by rw [← h1]
      _ = combWord b * σ⁻¹ := by group
  let Mσ : Finset F := Finset.univ.filter fun x : F ↦ σ (x : OnePoint F) ≠ (x : OnePoint F)
  let Mb : Finset F := Finset.univ.filter fun x : F ↦ combWord b (x : OnePoint F) ≠ (x : OnePoint F)
  let fixedFin : Finset F := Finset.univ \ (Mσ ∪ Mb)
  have hMσ : Mσ.card = movedFiniteCount σ := by
    rw [movedFiniteCount_def]
  have hMb : Mb.card ≤ r := by
    have hle := movedFiniteCount_combWord_le b
    have hEq : Mb.card = movedFiniteCount (combWord b) := by
      rw [movedFiniteCount_def]
    omega
  have hcard_fixed : 3 ≤ fixedFin.card := by
    have h1 : (Mσ ∪ Mb).card ≤ Mσ.card + Mb.card := Finset.card_union_le _ _
    have h2 : fixedFin.card + (Mσ ∪ Mb).card = Fintype.card F := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Mσ ∪ Mb))
      simpa [fixedFin] using this
    omega
  let S : Finset (OnePoint F) := fixedFin.map ⟨((↑) : F → OnePoint F), OnePoint.coe_injective⟩
  have hS_card : 3 ≤ S.card := by
    simpa [S] using hcard_fixed
  have hS_fix : ∀ y ∈ S, (ν⁻¹ * μ) • y = y := by
    intro y hy
    simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx_not : x ∉ Mσ ∪ Mb := (Finset.mem_sdiff.mp hx).2
    have hσx : σ (x : OnePoint F) = (x : OnePoint F) := by
      by_contra hne
      exact hx_not (Finset.mem_union_left _ (by simp [Mσ, hne]))
    have hbx : combWord b (x : OnePoint F) = (x : OnePoint F) := by
      by_contra hne
      exact hx_not (Finset.mem_union_right _ (by simp [Mb, hne]))
    have hσinv : σ⁻¹ (x : OnePoint F) = (x : OnePoint F) := by
      apply σ.injective
      simpa using hσx.symm
    rw [← pglPerm_apply, hmul, Equiv.Perm.mul_apply, hσinv, hbx]
  have hνμ : ν⁻¹ * μ = 1 := pgl_eq_one_of_three_fixed hS_card hS_fix
  have hcomb_eq : combWord b = σ := by
    rw [hνμ, map_one] at hmul
    exact eq_of_mul_inv_eq_one hmul.symm
  have hle := starLength_le_of_combWord_eq hcomb_eq
  omega

/-- Theorem `` (explicit monic algebraic representation via Theorem ``
and Corollary ``, `main.tex:450-465`): for any permutation `f` of `𝔽_q` (`q > 2`),
writing `extendPerm f = combWord b` of length `k = starLength (extendPerm f)` yields a degree-one
polynomial `p ∈ F[X]` such that `extendPerm f = extendPerm (polyPerm p) * algWord hq (mapG b)`. -/
theorem carlitz_theorem (hq : 2 < Fintype.card F) (f : Equiv.Perm F) :
    ∃ (k : ℕ), Nonempty (AlgPolyRep hq f k) := by
  obtain ⟨b, hb⟩ := exists_combWord_eq_of_perm (extendPerm f)
  let c : CombRep (extendPerm f) (starLength (extendPerm f)) :=
    { mobius := 1
      points := b
      eq_perm := by simpa using hb.symm }
  exact ⟨starLength (extendPerm f), ⟨(polyRepEquiv hq f _).symm c⟩⟩

end CrankAndCarlitz

section CarlitzWithoutDecidable

variable {F : Type*} [Field F] [Fintype F]

/-- Theorem `` (representation form, `main.tex:415-417, 444-465`):
for any finite field `F` with `q > 2` and any permutation `f` of `F`, `f` can be written as a
composition of `k = starLength (extendPerm f)` copies of `x^{q - 2}` and `k + 1` degree-one
polynomials over `F` (and in fact with monic translations `x - a_i` for the inner polynomials). -/
theorem exists_carlitzRep (hq : 2 < Fintype.card F) (f : Equiv.Perm F) :
    HasCarlitzRep hq f (starLength (extendPerm f)) := by
  classical
  rw [hasCarlitzRep_iff_hasCombRep hq f]
  obtain ⟨b, hb⟩ := exists_combWord_eq_of_perm (extendPerm f)
  exact (hasCombRep_iff f _).mpr ⟨1, b, by simpa using hb.symm⟩

/-- Every permutation `f` of `𝔽_q` (`q > 2`) attains its Carlitz rank: `carlitzRank hq f` is
realized by an explicit Carlitz representation (guarding `sInf` nonemptiness). -/
theorem hasCarlitzRep_carlitzRank (hq : 2 < Fintype.card F) (f : Equiv.Perm F) :
    HasCarlitzRep hq f (carlitzRank hq f) := by
  rw [carlitzRank_def]
  have hne : { n : ℕ | HasCarlitzRep hq f n }.Nonempty :=
    ⟨starLength (extendPerm f), exists_carlitzRep hq f⟩
  exact Nat.sInf_mem hne

/-- Minimality of `carlitzRank`: any Carlitz representation of length `n` bounds `carlitzRank`
from above by `n`. -/
theorem carlitzRank_le_of_hasCarlitzRep (hq : 2 < Fintype.card F) {f : Equiv.Perm F} {n : ℕ}
    (h : HasCarlitzRep hq f n) :
    carlitzRank hq f ≤ n := by
  rw [carlitzRank_def]
  exact Nat.sInf_le h

/-- Theorem `` (group-generation form, `main.tex:415-417`):
if `q > 2`, the group `Equiv.Perm F` is generated by `x^{q - 2}` and the permutations induced by
degree-one polynomials over `F`. -/
theorem carlitz_subgroup_eq_top (hq : 2 < Fintype.card F) :
    Subgroup.closure
      ({powSubTwoFieldPerm hq} ∪ Set.range (polyPerm (F := F))) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨θ, hf⟩ := (hasCarlitzRep_iff hq f _).mp (exists_carlitzRep hq f)
  rw [hf]
  have hmem : ∀ {n : ℕ} (θ : Fin (n + 1) → DegOnePoly F),
      carlitzWord hq θ ∈
        Subgroup.closure ({powSubTwoFieldPerm hq} ∪ Set.range (polyPerm (F := F))) := by
    intro n
    induction n with
    | zero =>
      intro θ
      rw [carlitzWord_zero]
      exact Subgroup.subset_closure (Or.inr ⟨θ 0, rfl⟩)
    | succ n ih =>
      intro θ
      rw [carlitzWord_succ]
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) (ih (fun i ↦ θ i.succ))
      · exact Subgroup.subset_closure (Or.inr ⟨θ 0, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl rfl)
  exact hmem θ

/-- Optimality remark (`main.tex:464-465`): for any permutation `f` of `𝔽_q` (`q > 2`) moving
`s` points and having `t` nontrivial cycles, the cycle-decomposition representation has length
`k = s + t`, and if `q ≥ 2 * s + t + 2` then `carlitzRank hq f = s + t`. -/
theorem carlitz_cycle_decomposition_optimal (hq : 2 < Fintype.card F) (f : Equiv.Perm F)
    (hbound : 2 * movedFiniteCount (extendPerm f) + nontrivialOrbitCount (extendPerm f) + 2 ≤
      Fintype.card F) :
    carlitzRank hq f = movedFiniteCount (extendPerm f) + nontrivialOrbitCount (extendPerm f) := by
  classical
  have hstar :
      starLength (extendPerm f) =
        movedFiniteCount (extendPerm f) + nontrivialOrbitCount (extendPerm f) :=
    starLength_of_apply_infty_eq (extendPerm_apply_infty f)
  rw [← hstar]
  exact carlitzRank_eq_of_mul_perm hq f 1 (extendPerm f) (by simp) (by omega)

/-- Concrete instantiation of Theorem `` in the `σ(∞) ≠ ∞` branch: for any finite
field `F` with `q ≥ 4`, the permutation `x ↦ x^(q - 2)` has Carlitz rank exactly `1`. -/
theorem carlitzRank_powSubTwoFieldPerm_eq_one (hq4 : 4 ≤ Fintype.card F) :
    carlitzRank (by omega : 2 < Fintype.card F)
      (powSubTwoFieldPerm (by omega : 2 < Fintype.card F)) = 1 := by
  classical
  have hq : 2 < Fintype.card F := by omega
  have hmoved : movedFiniteCount (swapInfty (0 : F)) = 1 := by
    rw [movedFiniteCount_def]
    have hfilt :
        (Finset.univ.filter fun x : F ↦ swapInfty (0 : F) (x : OnePoint F) ≠ (x : OnePoint F)) =
          {(0 : F)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx]
    rw [hfilt, Finset.card_singleton]
  have hcyc : nontrivialOrbitCount (swapInfty (0 : F)) = 1 := by
    rw [nontrivialOrbitCount_def, swapInfty_eq_swap]
    have hne : ((0 : F) : OnePoint F) ≠ ∞ := OnePoint.coe_ne_infty 0
    rw [(Equiv.Perm.isCycle_swap hne).cycleFactorsFinset_eq_singleton, Finset.card_singleton]
  have hstar : starLength (swapInfty (0 : F)) = 1 := by
    rw [starLength_of_apply_infty_ne (by simp), hmoved, hcyc]
  have hfac : extendPerm (powSubTwoFieldPerm hq) = pglPerm invPGL * swapInfty (0 : F) := by
    rw [← powSubTwoPerm_def, ← invPerm_def, invPerm_mul_swapInfty_zero hq]
  rw [← hstar]
  exact carlitzRank_eq_of_mul_perm hq (powSubTwoFieldPerm hq) invPGL (swapInfty (0 : F)) hfac
    (by omega)

/-- Concrete instantiation of Theorem `` in the `σ(∞) = ∞` branch: for any finite
field `F` with `q ≥ 7` and distinct `a, b ∈ F`, the transposition `(a, b)` has Carlitz rank
exactly `3`. -/
theorem carlitzRank_swap_eq_three [DecidableEq F] (hq7 : 7 ≤ Fintype.card F) {a b : F}
    (hab : a ≠ b) :
    carlitzRank (by omega : 2 < Fintype.card F) (Equiv.swap a b) = 3 := by
  classical
  have hq : 2 < Fintype.card F := by omega
  have hmoved : movedFiniteCount (extendPerm (Equiv.swap a b)) = 2 := by
    rw [movedFiniteCount_def]
    have hfilt :
        (Finset.univ.filter fun x : F ↦
            extendPerm (Equiv.swap a b) (x : OnePoint F) ≠ (x : OnePoint F)) = {a, b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, extendPerm_apply_coe]
      by_cases hxa : x = a
      · subst hxa; simp [hab.symm]
      · by_cases hxb : x = b
        · subst hxb; simp [hab]
        · simp [hxa, hxb, Equiv.swap_apply_of_ne_of_ne]
    rw [hfilt, Finset.card_pair hab]
  have hcyc : nontrivialOrbitCount (extendPerm (Equiv.swap a b)) = 1 := by
    rw [nontrivialOrbitCount_def]
    have hsw : extendPerm (Equiv.swap a b) = Equiv.swap (a : OnePoint F) (b : OnePoint F) := by
      ext x
      cases x with
      | infty =>
        simp [Equiv.swap_apply_of_ne_of_ne (OnePoint.coe_ne_infty a).symm
          (OnePoint.coe_ne_infty b).symm]
      | coe y =>
        by_cases hya : y = a
        · subst hya; simp
        · by_cases hyb : y = b
          · subst hyb; simp
          · simp [Equiv.swap_apply_of_ne_of_ne hya hyb,
              Equiv.swap_apply_of_ne_of_ne (OnePoint.coe_injective.ne hya)
                (OnePoint.coe_injective.ne hyb)]
    have hcyc_sw :=
      (Equiv.Perm.isCycle_swap (OnePoint.coe_injective.ne hab)).cycleFactorsFinset_eq_singleton
    rw [hsw, hcyc_sw, Finset.card_singleton]
  have hopt := carlitz_cycle_decomposition_optimal hq (Equiv.swap a b) (by omega)
  omega

/-- Computing `mapG` on the `3`-tuple `(a, 0, a)` yields `(a, -a⁻¹, a)`, matching
Carlitz's (1953) formula (`main.tex:475, 484-486`). -/
theorem mapG_carlitz_tuple (hq : 2 < Fintype.card F) (a : F) :
    mapG ![a, (0 : F), a] = ![a, -a⁻¹, a] := by
  ext i
  fin_cases i
  · rw [mapG_def]
    exact congrFun (phiIter_zero ![a, (0 : F), a]) 0
  · rw [mapG_def, phiIter_succ_apply]
    simp only [Fin.mk_one, Fin.zero_eta, zero_add, phiIter_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, zero_sub, pow_card_sub_two_eq_inv hq, inv_neg]
  · have h2 : phiIter 2 (by decide : 2 ≤ 3) ![a, (0 : F), a] 0 = a := by
      rw [phiIter_succ_apply, phiIter_succ_apply, phiIter_succ_apply]
      have h0 : ![a, (0 : F), a] ⟨0, by decide⟩ = a := rfl
      have h1 : ![a, (0 : F), a] ⟨1, by decide⟩ = 0 := rfl
      have h2' : ![a, (0 : F), a] ⟨2, by decide⟩ = a := rfl
      simp only [phiIter_zero, Fin.val_zero, zero_add, h0, h1, h2', sub_self, zero_sub,
        pow_card_sub_two_eq_inv hq, inv_zero, inv_neg, neg_neg, inv_inv]
    rw [mapG_def]
    exact h2

/-- Computing `mapG` on the `3`-tuple `(0, a, 0)` yields `(0, a⁻¹, -a)`, matching
Zieve's (2014) formula after normalizing inner linear polynomials to be monic
(`main.tex:477, 484-489`). -/
theorem mapG_zieve_tuple (hq : 2 < Fintype.card F) (a : F) :
    mapG ![(0 : F), a, 0] = ![(0 : F), a⁻¹, -a] := by
  ext i
  fin_cases i
  · rw [mapG_def]
    exact congrFun (phiIter_zero ![(0 : F), a, 0]) 0
  · rw [mapG_def, phiIter_succ_apply]
    simp only [Fin.mk_one, Fin.zero_eta, zero_add, phiIter_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, sub_zero, pow_card_sub_two_eq_inv hq]
  · have h2 : phiIter 2 (by decide : 2 ≤ 3) ![(0 : F), a, 0] 0 = -a := by
      rw [phiIter_succ_apply, phiIter_succ_apply, phiIter_succ_apply]
      have h0 : ![(0 : F), a, 0] ⟨0, by decide⟩ = 0 := rfl
      have h1 : ![(0 : F), a, 0] ⟨1, by decide⟩ = a := rfl
      have h2' : ![(0 : F), a, 0] ⟨2, by decide⟩ = 0 := rfl
      simp only [phiIter_zero, Fin.val_zero, zero_add, h0, h1, h2', sub_self, sub_zero,
        pow_card_sub_two_eq_inv hq, inv_zero, zero_sub, inv_neg, inv_inv]
    rw [mapG_def]
    exact h2

end CarlitzWithoutDecidable

section CarlitzAndZieveRecovery

/-- Evaluating `algMobius ![x, y, z]` as a `3`-step product. -/
private theorem algMobius_three {F : Type*} [Field F] [DecidableEq F] (x y z : F) :
    pglPerm (algMobius ![x, y, z]) =
      addPerm x * invPerm * (addPerm y * invPerm * (addPerm z * invPerm)) := by
  rw [algMobius_succ, algMobius_succ, algMobius_succ, algMobius_zero, mul_one]
  simp only [map_mul, ← addPerm_def, ← invPerm_def]
  rfl

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Evaluating `algWord hq ![x, y, z]` as a `3`-step product. -/
private theorem algWord_three (hq : 2 < Fintype.card F) (x y z : F) :
    algWord hq ![x, y, z] =
      powSubTwoPerm hq * subPerm z * (powSubTwoPerm hq * subPerm y *
        (powSubTwoPerm hq * subPerm x)) := by
  rw [algWord_succ, algWord_succ, algWord_succ, algWord_zero, mul_one]
  rfl

/-- Recovering Carlitz's (1953) formula (`main.tex:475, 484-486`):
`(0, a) = (-a² x) ∘ x^{q - 2} ∘ (x - a) ∘ x^{q - 2} ∘ (x + a⁻¹) ∘ x^{q - 2} ∘ (x - a)`
directly from `(0, a) = (a, ∞) ∘ (0, ∞) ∘ (a, ∞)` and Theorem ``. -/
theorem swap_zero_carlitz_formula (hq : 2 < Fintype.card F) {a : F} (ha : a ≠ 0) :
    extendPerm (Equiv.swap (0 : F) a) =
      extendPerm (polyPerm (mkDegOnePoly (neg_ne_zero.mpr (pow_ne_zero 2 ha)) 0)) *
        algWord hq ![a, -a⁻¹, a] := by
  have hcomb : extendPerm (Equiv.swap (0 : F) a) = combWord ![a, (0 : F), a] := by
    ext x
    rw [combWord_succ, combWord_succ, combWord_succ, combWord_zero, mul_one]
    cases x with
    | infty =>
      simp [swapInfty_apply_coe_of_ne ha]
    | coe y =>
      by_cases hy0 : y = 0
      · subst hy0
        simp [swapInfty_apply_coe_of_ne ha.symm]
      · by_cases hya : y = a
        · subst hya
          simp [swapInfty_apply_coe_of_ne ha.symm]
        · simp [hy0, hya, Equiv.swap_apply_of_ne_of_ne]
  have hthm2 := combWord_eq_algMobius_mul_algWord hq ![a, (0 : F), a]
  rw [mapG_carlitz_tuple hq a] at hthm2
  rw [hcomb, hthm2]
  congr 1
  rw [algMobius_three]
  ext x
  cases x with
  | infty =>
    simp [ha]
  | coe y =>
    by_cases hy0 : y = 0
    · subst hy0
      simp [ha]
    · by_cases hya : y = -a⁻¹
      · subst hya
        have hne_neg : (-a⁻¹ : F) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
        have hstep1 : ((-a⁻¹ : F)⁻¹ + a) = 0 := by rw [inv_neg, inv_inv, neg_add_cancel]
        simp only [Equiv.Perm.mul_apply, invPerm_apply_coe_ne_zero hne_neg, addPerm_apply_coe,
          hstep1, invPerm_apply_zero, addPerm_apply_infty, invPerm_apply_infty, zero_add,
          extendPerm_apply_coe, polyPerm_mkDegOnePoly]
        congr 1
        field_simp [ha]
        ring
      · have hne1 : y⁻¹ + a ≠ 0 := by
          intro h0
          apply hya
          have hyinv : y⁻¹ = -a := eq_neg_of_add_eq_zero_left h0
          calc
            y = (y⁻¹)⁻¹ := (inv_inv y).symm
            _ = (-a)⁻¹ := by rw [hyinv]
            _ = -a⁻¹ := inv_neg
        have hstep2 : (y⁻¹ + a)⁻¹ + -a⁻¹ ≠ 0 := by
          intro h0
          have h1 : (y⁻¹ + a)⁻¹ = a⁻¹ := by
            have := eq_neg_of_add_eq_zero_left h0
            simpa using this
          have h2 : y⁻¹ + a = a := inv_injective h1
          have h3 : y⁻¹ = 0 := by linear_combination h2
          exact hy0 (inv_eq_zero.mp h3)
        simp only [Equiv.Perm.mul_apply, invPerm_apply_coe_ne_zero hy0, addPerm_apply_coe,
          invPerm_apply_coe_ne_zero hne1, invPerm_apply_coe_ne_zero hstep2,
          extendPerm_apply_coe, polyPerm_mkDegOnePoly]
        congr 1
        have h1ay : 1 + a * y ≠ 0 := by
          intro h
          apply hne1
          have : y⁻¹ + a = (1 + a * y) / y := by field_simp [hy0]
          rw [this, h, zero_div]
        have h1 : y⁻¹ + a = (1 + a * y) / y := by field_simp [hy0]
        have h2 : (y⁻¹ + a)⁻¹ + -a⁻¹ = -1 / (a * (1 + a * y)) := by
          rw [h1, inv_div]
          have h1ya : 1 + y * a ≠ 0 := by rwa [mul_comm]
          field_simp [ha, h1ay, h1ya]
          ring
        rw [h2, inv_div]
        field_simp [ha]
        ring

/-- Recovering the monic-normalized Zieve (2014) formula (`main.tex:486-489`):
`(0, a) = (-a² x + a) ∘ x^{q - 2} ∘ (x + a) ∘ x^{q - 2} ∘ (x - a⁻¹) ∘ x^{q - 2} ∘ x`
directly from `(0, a) = (0, ∞) ∘ (a, ∞) ∘ (0, ∞)` and Theorem ``. -/
theorem swap_zero_zieve_monic_formula (hq : 2 < Fintype.card F) {a : F} (ha : a ≠ 0) :
    extendPerm (Equiv.swap (0 : F) a) =
      extendPerm (polyPerm (mkDegOnePoly (neg_ne_zero.mpr (pow_ne_zero 2 ha)) a)) *
        algWord hq ![(0 : F), a⁻¹, -a] := by
  have hcomb : extendPerm (Equiv.swap (0 : F) a) = combWord ![(0 : F), a, 0] := by
    ext x
    rw [combWord_succ, combWord_succ, combWord_succ, combWord_zero, mul_one]
    cases x with
    | infty =>
      simp [swapInfty_apply_coe_of_ne ha.symm]
    | coe y =>
      by_cases hy0 : y = 0
      · subst hy0
        simp [ha]
      · by_cases hya : y = a
        · subst hya
          simp [ha]
        · simp [hy0, hya, Equiv.swap_apply_of_ne_of_ne]
  have hthm2 := combWord_eq_algMobius_mul_algWord hq ![(0 : F), a, 0]
  rw [mapG_zieve_tuple hq a] at hthm2
  rw [hcomb, hthm2]
  congr 1
  rw [algMobius_three]
  ext x
  cases x with
  | infty =>
    simp [ha]
  | coe y =>
    by_cases hy0 : y = 0
    · subst hy0
      simp [ha]
    · by_cases hya : y = a⁻¹
      · subst hya
        have hne_a : (a⁻¹ : F) ≠ 0 := inv_ne_zero ha
        have hstep1 : (a⁻¹ : F)⁻¹ + -a = 0 := by rw [inv_inv, add_neg_cancel]
        simp only [Equiv.Perm.mul_apply, invPerm_apply_coe_ne_zero hne_a, addPerm_apply_coe,
          hstep1, invPerm_apply_zero, addPerm_apply_infty, invPerm_apply_infty, zero_add,
          extendPerm_apply_coe, polyPerm_mkDegOnePoly]
        congr 1
        field_simp [ha]
        ring
      · have hne1 : y⁻¹ + -a ≠ 0 := by
          intro h0
          apply hya
          have hyinv : y⁻¹ = a := by
            have := eq_neg_of_add_eq_zero_left h0
            simpa using this
          rw [← inv_inv y, hyinv]
        have hstep2 : (y⁻¹ + -a)⁻¹ + a⁻¹ ≠ 0 := by
          intro h0
          have h1 : (y⁻¹ + -a)⁻¹ = -a⁻¹ := eq_neg_of_add_eq_zero_left h0
          have h2 : y⁻¹ + -a = -a := inv_injective (by simpa [inv_neg] using h1)
          have h3 : y⁻¹ = 0 := by linear_combination h2
          exact hy0 (inv_eq_zero.mp h3)
        simp only [Equiv.Perm.mul_apply, invPerm_apply_coe_ne_zero hy0, addPerm_apply_coe,
          invPerm_apply_coe_ne_zero hne1, invPerm_apply_coe_ne_zero hstep2,
          extendPerm_apply_coe, polyPerm_mkDegOnePoly]
        congr 1
        have h1 : y⁻¹ + -a = (1 - a * y) / y := by
          field_simp [hy0]
          ring
        have h1ay : 1 - a * y ≠ 0 := by
          intro h
          apply hne1
          rw [h1, h, zero_div]
        have h2 : (y⁻¹ + -a)⁻¹ + a⁻¹ = 1 / (a * (1 - a * y)) := by
          rw [h1, inv_div]
          have h1ya : 1 - y * a ≠ 0 := by rwa [mul_comm]
          field_simp [ha, h1ay, h1ya]
          ring
        rw [h2, inv_div]
        field_simp [ha]
        ring

/-- Recovering Zieve's (2014) original formula (`main.tex:477, 487-489`):
`(0, a) = (-a x + a) ∘ x^{q - 2} ∘ (-x + 1) ∘ x^{q - 2} ∘ (-x + 1) ∘ x^{q - 2} ∘ (x / a)`. -/
theorem swap_zero_zieve_formula (hq : 2 < Fintype.card F) {a : F} (ha : a ≠ 0) :
    Equiv.swap (0 : F) a =
      polyPerm (mkDegOnePoly (neg_ne_zero.mpr ha) a) * powSubTwoFieldPerm hq *
      polyPerm (mkDegOnePoly (neg_ne_zero.mpr one_ne_zero) 1) * powSubTwoFieldPerm hq *
      polyPerm (mkDegOnePoly (neg_ne_zero.mpr one_ne_zero) 1) * powSubTwoFieldPerm hq *
      polyPerm (mkDegOnePoly (inv_ne_zero ha) 0) := by
  have hmonic := swap_zero_zieve_monic_formula hq ha
  apply extendPerm_injective
  rw [hmonic, algWord_three]
  ext x
  cases x with
  | infty => simp
  | coe y =>
    simp only [map_mul, Equiv.Perm.mul_apply, extendPerm_apply_coe, polyPerm_mkDegOnePoly,
      powSubTwoPerm_apply_coe, powSubTwoFieldPerm_apply, subPerm_apply_coe,
      pow_card_sub_two_eq_inv hq, sub_zero, add_zero]
    congr 1
    by_cases hy0 : y = 0
    · subst hy0
      simp
    · by_cases hya : y = a
      · subst hya
        simp only [sub_self, inv_zero, zero_sub, neg_neg, inv_mul_cancel₀ ha, neg_mul, one_mul]
        field_simp [ha]
        ring
      · have hya' : y - a ≠ 0 := sub_ne_zero.mpr hya
        have hstep1 : y⁻¹ - a⁻¹ = (a - y) / (a * y) := by
          field_simp [ha, hy0]
        have hstep2 : (y⁻¹ - a⁻¹)⁻¹ - -a = a ^ 2 / (a - y) := by
          rw [hstep1, inv_div]
          have hay : a - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hya)
          field_simp [ha, hy0, hay]
          ring
        have hstep3 : -1 * (a⁻¹ * y)⁻¹ + 1 = (y - a) / y := by
          field_simp [ha, hy0]
          ring
        have hstep4 : -1 * (-1 * (a⁻¹ * y)⁻¹ + 1)⁻¹ + 1 = -a / (y - a) := by
          rw [hstep3, inv_div]
          field_simp [ha, hy0, hya']
          ring
        rw [hstep2, hstep4, inv_div, inv_div]
        field_simp [ha, hy0, hya']
        ring

end CarlitzAndZieveRecovery

end Papers.arxiv_2103_09064
