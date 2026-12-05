module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09733.Stabilizer
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Repaired Lemma `f` (`main.tex:812-839`) Across All Three `ℳ(A)`-Orbits

Proves `prob_stabilizer_transpose_mem_orth`, `lemma_f_W`, and `lemma_f_V`: for any repaired-good
master key `msk` (`IsGood C msk`), applying a uniformly random `M ∈ ℳ(A)` satisfies
`Pr_M[x ∈ (W'_id)⊥] ≤ 2 * 2^{-(t / 8)}` for all `x ∉ A`, and symmetrically
`Pr_M[x ∈ (V'_id)⊥] ≤ 2 * 2^{-(t / 8)}` for all `x ∉ A⊥`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Proof of Repaired Lemma `f` (`main.tex:812-839`) across all three `ℳ(A)`-orbits -/

/-- Auxiliary: given a subspace `W ≤ V` and a vector `x ∈ V \ W`, there exists a complement `C`
of `W` inside `V` (i.e. `W ⊓ C = ⊥`, `W ⊔ C = V`) containing `x`. -/
private theorem exists_compl_mem {n : ℕ} {W V : SubspaceZ2 n} (hWV : W ≤ V)
    {x : Vec n} (hxV : x ∈ V) (hxW : x ∉ W) :
    ∃ (k : ℕ) (b : Fin (k + 1) → Vec n),
      b 0 = x ∧
      (∀ i, b i ∈ V) ∧
      LinearIndependent (ZMod 2) b ∧
      W ⊓ Submodule.span (ZMod 2) (Set.range b) = ⊥ ∧
      W ⊔ Submodule.span (ZMod 2) (Set.range b) = V := by
  let Wx : SubspaceZ2 n := W ⊔ Submodule.span (ZMod 2) {x}
  have hWxV : Wx ≤ V := sup_le hWV (Submodule.span_le.mpr (by simpa using hxV))
  -- Take a complement of `Wx` inside `V`
  have hWx_sub : Wx.comap V.subtype ≤ ⊤ := le_top
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Wx.comap V.subtype)
  let C' : SubspaceZ2 n := Q.map V.subtype
  have hC'V : C' ≤ V := Submodule.map_subtype_le V Q
  have hdisj_Wx_C' : Wx ⊓ C' = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hyWx, hyC'⟩
    rcases Submodule.mem_map.mp hyC' with ⟨⟨z, hzV⟩, hzQ, rfl⟩
    have hzW : (⟨z, hzV⟩ : V) ∈ Wx.comap V.subtype := hyWx
    have hz0 : (⟨z, hzV⟩ : V) ∈ (Wx.comap V.subtype) ⊓ Q := ⟨hzW, hzQ⟩
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at hz0
    exact congrArg Subtype.val hz0
  have hsup_Wx_C' : Wx ⊔ C' = V := by
    refine le_antisymm (sup_le hWxV hC'V) ?_
    intro y hyV
    have hmem : (⟨y, hyV⟩ : V) ∈ (Wx.comap V.subtype) ⊔ Q := by
      rw [hQ.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨⟨a, haV⟩, haW, ⟨b, hbV⟩, hbQ, hab⟩
    have hy_eq : y = a + b := (congrArg Subtype.val hab).symm
    rw [hy_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left haW)
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hbQ))
  let fb := Module.finBasis (ZMod 2) C'
  let k := Module.finrank (ZMod 2) C'
  let b : Fin (k + 1) → Vec n := Fin.cons x (fun i => (fb i : Vec n))
  refine ⟨k, b, rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases hxV (fun j => hC'V (fb j).2) i
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    simp only [b, Fin.cons_zero, Fin.cons_succ] at hc
    set yC : Vec n := ∑ j : Fin k, c j.succ • (fb j : Vec n)
    have hyC_mem : yC ∈ C' :=
      Submodule.sum_mem C' fun j _ => Submodule.smul_mem C' _ (fb j).2
    have hcx_mem : c 0 • x ∈ Wx :=
      Submodule.smul_mem Wx _
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
    have hcx_eq : c 0 • x = yC := by
      ext idx; exact CharTwo.add_eq_zero.mp (congrFun hc idx)
    have hcx0 : c 0 • x = 0 := by
      have : c 0 • x ∈ Wx ⊓ C' := ⟨hcx_mem, hcx_eq ▸ hyC_mem⟩
      rwa [hdisj_Wx_C', Submodule.mem_bot] at this
    have hc0 : c 0 = 0 := by
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
        fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hz2 := hz2 (c 0)
      rcases hz2 with h0 | h1
      · exact h0
      · rw [h1, one_smul] at hcx0; exact absurd (hcx0 ▸ W.zero_mem) hxW
    have hyC0 : yC = 0 := hcx_eq.symm.trans hcx0
    have hliC : LinearIndependent (ZMod 2) (fun j : Fin k => (fb j : Vec n)) :=
      fb.linearIndependent.map' C'.subtype (Submodule.ker_subtype _)
    have hcj := Fintype.linearIndependent_iff.mp hliC (fun j => c j.succ) hyC0
    intro i
    refine Fin.cases hc0 hcj i
  · rw [eq_bot_iff]
    intro y ⟨hyW, hyb⟩
    change y ∈ Submodule.span (ZMod 2) (Set.range b) at hyb
    rw [Submodule.mem_span_range_iff_exists_fun] at hyb
    rcases hyb with ⟨c, hc⟩
    rw [Fin.sum_univ_succ] at hc
    simp only [b, Fin.cons_zero, Fin.cons_succ] at hc
    set yC : Vec n := ∑ j : Fin k, c j.succ • (fb j : Vec n)
    have hyC_mem : yC ∈ C' :=
      Submodule.sum_mem C' fun j _ => Submodule.smul_mem C' _ (fb j).2
    have hyC_in_Wx : yC ∈ Wx := by
      have heq : yC = y + c 0 • x := by
        ext idx
        have h : (c 0 • x) idx + yC idx = y idx := congrFun hc idx
        have hself : (c 0 • x) idx + (c 0 • x) idx = 0 := CharTwo.add_self_eq_zero _
        calc yC idx = (c 0 • x) idx + (c 0 • x) idx + yC idx := by rw [hself, zero_add]
          _ = (c 0 • x) idx + ((c 0 • x) idx + yC idx) := add_assoc _ _ _
          _ = (c 0 • x) idx + y idx := by rw [h]
          _ = y idx + (c 0 • x) idx := add_comm _ _
      rw [heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hyW)
        (Submodule.smul_mem _ _
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))))
    have hyC0 : yC = 0 := by
      have : yC ∈ Wx ⊓ C' := ⟨hyC_in_Wx, hyC_mem⟩
      rwa [hdisj_Wx_C', Submodule.mem_bot] at this
    rw [hyC0, add_zero] at hc
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
      fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hz2 := hz2 (c 0)
    rcases hz2 with h0 | h1
    · rw [h0, zero_smul] at hc; exact hc.symm
    · rw [h1, one_smul] at hc; exact absurd (hc ▸ hyW) hxW
  · have hspan_b : Submodule.span (ZMod 2) (Set.range b) =
        Submodule.span (ZMod 2) {x} ⊔ C' := by
      have hrange : Set.range b = {x} ∪ Set.range (fun j : Fin k => (fb j : Vec n)) := by
        ext y
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      rw [hrange, Submodule.span_union]
      congr 1
      have hC'_span : Submodule.span (ZMod 2) (Set.range (fun j : Fin k => (fb j : Vec n))) =
        C' := by
        have := fb.span_eq
        have hmap := congrArg (Submodule.map C'.subtype) this
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
        rw [← Set.range_comp] at hmap; exact hmap
      exact hC'_span
    rw [hspan_b, ← sup_assoc]
    exact hsup_Wx_C'

/-- Adapted direct-sum decomposition of `ℤ₂ⁿ` for a subspace `A`:
constructs linear equivalences preserving both `A` and `A⊥` between any two vectors in the
same stratum of `ℤ₂ⁿ \ A`. -/
private theorem exists_stabilizer_map_vec {n : ℕ} (A : SubspaceZ2 n)
    {x y : Vec n}
    (hsame :
      (x ∈ orthComplement A ∧ x ∉ A ∧ y ∈ orthComplement A ∧ y ∉ A) ∨
      (x ∈ A ⊔ orthComplement A ∧ x ∉ A ∧ x ∉ orthComplement A ∧
        y ∈ A ⊔ orthComplement A ∧ y ∉ A ∧ y ∉ orthComplement A) ∨
      (x ∉ A ⊔ orthComplement A ∧ y ∉ A ⊔ orthComplement A)) :
    ∃ M : stabilizerGroup A, M.1.valᵀ *ᵥ x = y := by
  -- Helper: build a matrix `M ∈ stabilizerGroup A` from an adapted linear equiv `e : Vec n ≃ₗ Vec
  -- n`
  -- preserving `A` and `A⊥` with `e x = y` (taking `M = (e.toMatrix)ᵀ`!).
  have hofEquiv : ∀ (e : Vec n ≃ₗ[ZMod 2] Vec n),
      (∀ v ∈ A, e v ∈ A) → (∀ v ∈ orthComplement A, e v ∈ orthComplement A) →
      e x = y → ∃ M : stabilizerGroup A, M.1.valᵀ *ᵥ x = y := by
    intro e hA hAp hxy
    let T : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.toLinearMap
    let Tinv : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
    have hTT : T * Tinv = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      change LinearMap.toMatrix' (e.toLinearMap.comp e.symm.toLinearMap) = 1
      have : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    have hTT' : Tinv * T = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      change LinearMap.toMatrix' (e.symm.toLinearMap.comp e.toLinearMap) = 1
      have : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    let Mgl : GL (Fin n) (ZMod 2) :=
      { val := Tᵀ
        inv := Tinvᵀ
        val_inv := by rw [← Matrix.transpose_mul, hTT']; simp
        inv_val := by rw [← Matrix.transpose_mul, hTT]; simp }
    have hMT : ∀ v : Vec n, Mgl.valᵀ *ᵥ v = e v := fun v => by
      simp only [Mgl, Matrix.transpose_transpose, T, LinearMap.toMatrix'_mulVec]
      rfl
    have hMmem : Mgl ∈ stabilizerGroup A := by
      rw [mem_stabilizerGroup_iff]
      exact ⟨fun v hv => by rw [hMT]; exact hA v hv,
        fun v hv => by rw [hMT]; exact hAp v hv⟩
    exact ⟨⟨Mgl, hMmem⟩, by rw [hMT]; exact hxy⟩
  -- Helper: given two adapted tuples of complements `(A₀, B₀, C₀)` and `(A₀', B₀', C₀')` with
  -- bases `bI, bA, bB, bC` and `bI, bA', bB', bC'` of the same sizes, construct `e : Vec n ≃ₗ Vec
  -- n`
  -- fixing `I`, mapping `bA ↦ bA'`, `bB ↦ bB'`, `bC ↦ bC'`.
  let I : SubspaceZ2 n := A ⊓ orthComplement A
  let U : SubspaceZ2 n := A ⊔ orthComplement A
  let bI := Module.finBasis (ZMod 2) I
  have hbuild : ∀ {kA kB kC : ℕ}
      (bA bA' : Fin kA → Vec n) (bB bB' : Fin kB → Vec n) (bC bC' : Fin kC → Vec n),
      (∀ i, bA i ∈ A) → (∀ i, bA' i ∈ A) →
      (∀ i, bB i ∈ orthComplement A) → (∀ i, bB' i ∈ orthComplement A) →
      LinearIndependent (ZMod 2) bA → LinearIndependent (ZMod 2) bA' →
      LinearIndependent (ZMod 2) bB → LinearIndependent (ZMod 2) bB' →
      LinearIndependent (ZMod 2) bC → LinearIndependent (ZMod 2) bC' →
      I ⊓ Submodule.span (ZMod 2) (Set.range bA) = ⊥ →
      I ⊔ Submodule.span (ZMod 2) (Set.range bA) = A →
      I ⊓ Submodule.span (ZMod 2) (Set.range bA') = ⊥ →
      I ⊔ Submodule.span (ZMod 2) (Set.range bA') = A →
      I ⊓ Submodule.span (ZMod 2) (Set.range bB) = ⊥ →
      I ⊔ Submodule.span (ZMod 2) (Set.range bB) = orthComplement A →
      I ⊓ Submodule.span (ZMod 2) (Set.range bB') = ⊥ →
      I ⊔ Submodule.span (ZMod 2) (Set.range bB') = orthComplement A →
      U ⊓ Submodule.span (ZMod 2) (Set.range bC) = ⊥ →
      U ⊔ Submodule.span (ZMod 2) (Set.range bC) = ⊤ →
      U ⊓ Submodule.span (ZMod 2) (Set.range bC') = ⊥ →
      U ⊔ Submodule.span (ZMod 2) (Set.range bC') = ⊤ →
      ∃ e : Vec n ≃ₗ[ZMod 2] Vec n,
        (∀ v ∈ I, e v = v) ∧
        (∀ i, e (bA i) = bA' i) ∧
        (∀ i, e (bB i) = bB' i) ∧
        (∀ i, e (bC i) = bC' i) ∧
        (∀ v ∈ A, e v ∈ A) ∧
        (∀ v ∈ orthComplement A, e v ∈ orthComplement A) := by
    intro kA kB kC bA bA' bB bB' bC bC' hAA hAA' hBB hBB' hliA hliA' hliB hliB' hliC hliC'
      hIA0 hIA1 hIA0' hIA1' hIB0 hIB1 hIB0' hIB1' hUC0 hUC1 hUC0' hUC1'
    let Idx := Fin (Module.finrank (ZMod 2) I) ⊕ Fin kA ⊕ Fin kB ⊕ Fin kC
    let fam : Idx → Vec n := Sum.elim (fun i => (bI i : Vec n))
      (Sum.elim bA (Sum.elim bB bC))
    let fam' : Idx → Vec n := Sum.elim (fun i => (bI i : Vec n))
      (Sum.elim bA' (Sum.elim bB' bC'))
    let hbasis_of : ∀ (uA : Fin kA → Vec n) (uB : Fin kB → Vec n) (uC : Fin kC → Vec n),
        (∀ i, uA i ∈ A) → (∀ i, uB i ∈ orthComplement A) →
        LinearIndependent (ZMod 2) uA → LinearIndependent (ZMod 2) uB →
        LinearIndependent (ZMod 2) uC →
        I ⊓ Submodule.span (ZMod 2) (Set.range uA) = ⊥ →
        I ⊔ Submodule.span (ZMod 2) (Set.range uA) = A →
        I ⊓ Submodule.span (ZMod 2) (Set.range uB) = ⊥ →
        I ⊔ Submodule.span (ZMod 2) (Set.range uB) = orthComplement A →
        U ⊓ Submodule.span (ZMod 2) (Set.range uC) = ⊥ →
        U ⊔ Submodule.span (ZMod 2) (Set.range uC) = ⊤ →
        Module.Basis Idx (ZMod 2) (Vec n) := fun
      uA uB uC huA huB hluA hluB hluC hA0 hA1 hB0 hB1 hC0 hC1 =>
      let f : Idx → Vec n := Sum.elim (fun i => (bI i : Vec n)) (Sum.elim uA (Sum.elim uB uC))
      have hli : LinearIndependent (ZMod 2) f := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        dsimp only [Idx, f] at hc
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
        set vI := ∑ i, c (Sum.inl i) • (bI i : Vec n)
        set vA := ∑ i, c (Sum.inr (Sum.inl i)) • uA i
        set vB := ∑ i, c (Sum.inr (Sum.inr (Sum.inl i))) • uB i
        set vC := ∑ i, c (Sum.inr (Sum.inr (Sum.inr i))) • uC i
        have hvI : vI ∈ I := Submodule.sum_mem I fun i _ => Submodule.smul_mem I _ (bI i).2
        have hvA_s : vA ∈ Submodule.span (ZMod 2) (Set.range uA) :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hvA : vA ∈ A := Submodule.sum_mem A fun i _ => Submodule.smul_mem A _ (huA i)
        have hvB_s : vB ∈ Submodule.span (ZMod 2) (Set.range uB) :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hvB : vB ∈ orthComplement A :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (huB i)
        have hvC_s : vC ∈ Submodule.span (ZMod 2) (Set.range uC) :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hvU : vI + (vA + vB) ∈ U :=
          Submodule.add_mem _ (Submodule.mem_sup_left hvI.1)
            (Submodule.add_mem _ (Submodule.mem_sup_left hvA) (Submodule.mem_sup_right hvB))
        have hvC_eq : vC = vI + (vA + vB) := by
          ext idx
          have h := congrFun hc idx
          have h2 : (vI + (vA + vB) + vC) idx = 0 := by
            simpa [add_assoc] using h
          exact (CharTwo.add_eq_zero.mp h2).symm
        have hvC0 : vC = 0 := by
          have : vC ∈ U ⊓ Submodule.span (ZMod 2) (Set.range uC) := ⟨hvC_eq ▸ hvU, hvC_s⟩
          rwa [hC0, Submodule.mem_bot] at this
        have hvIAB0 : vI + vA + vB = 0 := by
          rw [← add_assoc] at hvC_eq
          have := hvC_eq.symm.trans hvC0
          exact this
        have hvB_eq : vB = vI + vA := by
          ext idx; exact (CharTwo.add_eq_zero.mp (congrFun hvIAB0 idx)).symm
        have hvB_in_A : vB ∈ A := hvB_eq ▸ Submodule.add_mem A hvI.1 hvA
        have hvB_in_I : vB ∈ I := ⟨hvB_in_A, hvB⟩
        have hvB0 : vB = 0 := by
          have : vB ∈ I ⊓ Submodule.span (ZMod 2) (Set.range uB) := ⟨hvB_in_I, hvB_s⟩
          rwa [hB0, Submodule.mem_bot] at this
        have hvIA_eq : vA = vI := by
          rw [hvB0] at hvB_eq
          ext idx; exact (CharTwo.add_eq_zero.mp (congrFun hvB_eq.symm idx)).symm
        have hvA0 : vA = 0 := by
          have : vA ∈ I ⊓ Submodule.span (ZMod 2) (Set.range uA) := ⟨hvIA_eq ▸ hvI, hvA_s⟩
          rwa [hA0, Submodule.mem_bot] at this
        have hvI0 : vI = 0 := hvIA_eq.symm.trans hvA0
        have hliI : LinearIndependent (ZMod 2) (fun i => (bI i : Vec n)) :=
          bI.linearIndependent.map' I.subtype (Submodule.ker_subtype _)
        have hcI := Fintype.linearIndependent_iff.mp hliI _ hvI0
        have hcA := Fintype.linearIndependent_iff.mp hluA _ hvA0
        have hcB := Fintype.linearIndependent_iff.mp hluB _ hvB0
        have hcC := Fintype.linearIndependent_iff.mp hluC _ hvC0
        rintro (i | (i | (i | i)))
        · exact hcI i
        · exact hcA i
        · exact hcB i
        · exact hcC i
      have hspan : Submodule.span (ZMod 2) (Set.range f) = ⊤ := by
        have hI_le : I ≤ Submodule.span (ZMod 2) (Set.range f) := by
          have hIspan : Submodule.span (ZMod 2) (Set.range fun i => (bI i : Vec n)) = I := by
            have hmap := congrArg (Submodule.map I.subtype) bI.span_eq
            rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
            rw [← Set.range_comp] at hmap; exact hmap
          rw [← hIspan]
          exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)
        have hA_le : A ≤ Submodule.span (ZMod 2) (Set.range f) := by
          rw [← hA1]
          exact sup_le hI_le (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr (Sum.inl i),
            rfl⟩))
        have hB_le : orthComplement A ≤ Submodule.span (ZMod 2) (Set.range f) := by
          rw [← hB1]
          exact sup_le hI_le (Submodule.span_mono (by
            rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr (Sum.inr (Sum.inl i)), rfl⟩))
        have hU_le : U ≤ Submodule.span (ZMod 2) (Set.range f) := sup_le hA_le hB_le
        have hC_le : Submodule.span (ZMod 2) (Set.range uC) ≤
          Submodule.span (ZMod 2) (Set.range f) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr (Sum.inr (Sum.inr i)), rfl⟩)
        rw [eq_top_iff, ← hC1]
        exact sup_le hU_le hC_le
      Module.Basis.mk hli hspan.ge
    let B1 := hbasis_of bA bB bC hAA hBB hliA hliB hliC hIA0 hIA1 hIB0 hIB1 hUC0 hUC1
    let B2 := hbasis_of bA' bB' bC' hAA' hBB' hliA' hliB' hliC' hIA0' hIA1' hIB0' hIB1' hUC0' hUC1'
    let e : Vec n ≃ₗ[ZMod 2] Vec n := B1.equiv B2 (Equiv.refl Idx)
    have he_bI : ∀ i, e (bI i : Vec n) = (bI i : Vec n) := fun i => by
      have h1 : B1 (Sum.inl i) = (bI i : Vec n) := by simp [B1, hbasis_of]
      have h2 : B2 (Sum.inl i) = (bI i : Vec n) := by simp [B2, hbasis_of]
      conv_lhs => rw [← h1]
      conv_rhs => rw [← h2]
      exact B1.equiv_apply (Sum.inl i) B2 (Equiv.refl Idx)
    have he_bA : ∀ i, e (bA i) = bA' i := fun i => by
      have h1 : B1 (Sum.inr (Sum.inl i)) = bA i := by simp [B1, hbasis_of]
      have h2 : B2 (Sum.inr (Sum.inl i)) = bA' i := by simp [B2, hbasis_of]
      rw [← h1, ← h2]
      exact B1.equiv_apply (Sum.inr (Sum.inl i)) B2 (Equiv.refl Idx)
    have he_bB : ∀ i, e (bB i) = bB' i := fun i => by
      have h1 : B1 (Sum.inr (Sum.inr (Sum.inl i))) = bB i := by simp [B1, hbasis_of]
      have h2 : B2 (Sum.inr (Sum.inr (Sum.inl i))) = bB' i := by simp [B2, hbasis_of]
      rw [← h1, ← h2]
      exact B1.equiv_apply (Sum.inr (Sum.inr (Sum.inl i))) B2 (Equiv.refl Idx)
    have he_bC : ∀ i, e (bC i) = bC' i := fun i => by
      have h1 : B1 (Sum.inr (Sum.inr (Sum.inr i))) = bC i := by simp [B1, hbasis_of]
      have h2 : B2 (Sum.inr (Sum.inr (Sum.inr i))) = bC' i := by simp [B2, hbasis_of]
      rw [← h1, ← h2]
      exact B1.equiv_apply (Sum.inr (Sum.inr (Sum.inr i))) B2 (Equiv.refl Idx)
    have he_I : ∀ v ∈ I, e v = v := by
      intro v hv
      have hIspan : Submodule.span (ZMod 2) (Set.range fun i => (bI i : Vec n)) = I := by
        have hmap := congrArg (Submodule.map I.subtype) bI.span_eq
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
        rw [← Set.range_comp] at hmap; exact hmap
      rw [← hIspan] at hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩; exact he_bI i
      · exact map_zero e
      · intro u w _ _ hu hw; rw [map_add, hu, hw]
      · intro c u _ hu; rw [map_smul, hu]
    have he_A : ∀ v ∈ A, e v ∈ A := by
      intro v hv
      rw [← hIA1, Submodule.mem_sup] at hv
      rcases hv with ⟨u, huI, w, hwA, rfl⟩
      rw [map_add, he_I u huI]
      refine A.add_mem huI.1 ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hwA
      · rintro _ ⟨i, rfl⟩; rw [he_bA i]; exact hAA' i
      · rw [map_zero]; exact A.zero_mem
      · intro u₁ u₂ _ _ h₁ h₂; rw [map_add]; exact A.add_mem h₁ h₂
      · intro c u₁ _ h₁; rw [map_smul]; exact A.smul_mem c h₁
    have he_Ap : ∀ v ∈ orthComplement A, e v ∈ orthComplement A := by
      intro v hv
      rw [← hIB1, Submodule.mem_sup] at hv
      rcases hv with ⟨u, huI, w, hwB, rfl⟩
      rw [map_add, he_I u huI]
      refine (orthComplement A).add_mem huI.2 ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hwB
      · rintro _ ⟨i, rfl⟩; rw [he_bB i]; exact hBB' i
      · rw [map_zero]; exact (orthComplement A).zero_mem
      · intro u₁ u₂ _ _ h₁ h₂; rw [map_add]; exact (orthComplement A).add_mem h₁ h₂
      · intro c u₁ _ h₁; rw [map_smul]; exact (orthComplement A).smul_mem c h₁
    exact ⟨e, he_I, he_bA, he_bB, he_bC, he_A, he_Ap⟩
  -- Helper: get a generic complement basis of `W` inside `V`
  have hcompl_any : ∀ {W V : SubspaceZ2 n}, W ≤ V →
      ∃ (k : ℕ) (b : Fin k → Vec n),
        (∀ i, b i ∈ V) ∧ LinearIndependent (ZMod 2) b ∧
        W ⊓ Submodule.span (ZMod 2) (Set.range b) = ⊥ ∧
        W ⊔ Submodule.span (ZMod 2) (Set.range b) = V := by
    intro W V hWV
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (W.comap V.subtype)
    let C' := Q.map V.subtype
    let fb := Module.finBasis (ZMod 2) C'
    refine ⟨Module.finrank (ZMod 2) C', fun i => (fb i : Vec n),
      fun i => Submodule.map_subtype_le V Q (fb i).2,
      fb.linearIndependent.map' C'.subtype (Submodule.ker_subtype _), ?_, ?_⟩
    · have hC'_span : Submodule.span (ZMod 2) (Set.range fun i => (fb i : Vec n)) = C' := by
        have hmap := congrArg (Submodule.map C'.subtype) fb.span_eq
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
        rw [← Set.range_comp] at hmap; exact hmap
      rw [hC'_span, eq_bot_iff]
      intro z ⟨hzW, hzC⟩
      rcases Submodule.mem_map.mp hzC with ⟨⟨w, hwV⟩, hwQ, rfl⟩
      have : (⟨w, hwV⟩ : V) ∈ W.comap V.subtype ⊓ Q := ⟨hzW, hwQ⟩
      rw [hQ.inf_eq_bot, Submodule.mem_bot] at this
      exact congrArg Subtype.val this
    · have hC'_span : Submodule.span (ZMod 2) (Set.range fun i => (fb i : Vec n)) = C' := by
        have hmap := congrArg (Submodule.map C'.subtype) fb.span_eq
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
        rw [← Set.range_comp] at hmap; exact hmap
      rw [hC'_span]
      refine le_antisymm (sup_le hWV (Submodule.map_subtype_le V Q)) ?_
      intro z hzV
      have hmem : (⟨z, hzV⟩ : V) ∈ W.comap V.subtype ⊔ Q := by rw [hQ.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨⟨a, haV⟩, haW, ⟨b, hbV⟩, hbQ, hab⟩
      have hzab : a + b = z := congrArg Subtype.val hab
      rw [← hzab]
      exact Submodule.add_mem _ (Submodule.mem_sup_left haW)
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem hbQ))
  -- Helper: match lengths of two complement bases of `W` in `V`
  have hlen_eq : ∀ {W V : SubspaceZ2 n} {k₁ k₂ : ℕ}
      {b₁ : Fin k₁ → Vec n} {b₂ : Fin k₂ → Vec n},
      LinearIndependent (ZMod 2) b₁ → LinearIndependent (ZMod 2) b₂ →
      W ⊓ Submodule.span (ZMod 2) (Set.range b₁) = ⊥ →
      W ⊔ Submodule.span (ZMod 2) (Set.range b₁) = V →
      W ⊓ Submodule.span (ZMod 2) (Set.range b₂) = ⊥ →
      W ⊔ Submodule.span (ZMod 2) (Set.range b₂) = V →
      k₁ = k₂ := by
    intro W V k₁ k₂ b₁ b₂ hli₁ hli₂ h0₁ h1₁ h0₂ h1₂
    have m1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod 2) (Set.range b₁))
    have m2 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod 2) (Set.range b₂))
    rw [h1₁, h0₁, finrank_bot, add_zero, finrank_span_eq_card hli₁, Fintype.card_fin] at m1
    rw [h1₂, h0₂, finrank_bot, add_zero, finrank_span_eq_card hli₂, Fintype.card_fin] at m2
    omega
  rcases hsame with ⟨hxAp, hxNA, hyAp, hyNA⟩ | ⟨hxU, hxNA, hxNAp, hyU, hyNA, hyNAp⟩ | ⟨hxNU, hyNU⟩
  · -- Case 1: `x, y ∈ A⊥ \ A`
    obtain ⟨kA, bA, hAA, hliA, hIA0, hIA1⟩ := hcompl_any (inf_le_left : I ≤ A)
    obtain ⟨kC, bC, _, hliC, hUC0, hUC1⟩ := hcompl_any (le_top : U ≤ ⊤)
    obtain ⟨kB, bB, hbB0, hBB, hliB, hIB0, hIB1⟩ :=
      exists_compl_mem (inf_le_right : I ≤ orthComplement A) hxAp (fun h => hxNA h.1)
    obtain ⟨kB', bB', hbB0', hBB', hliB', hIB0', hIB1'⟩ :=
      exists_compl_mem (inf_le_right : I ≤ orthComplement A) hyAp (fun h => hyNA h.1)
    have hk : kB + 1 = kB' + 1 := hlen_eq hliB hliB' hIB0 hIB1 hIB0' hIB1'
    have hkeq : kB = kB' := Nat.succ.inj hk
    subst hkeq
    obtain ⟨e, _, _, heB, _, heA, heAp⟩ := hbuild bA bA bB bB' bC bC hAA hAA hBB hBB'
      hliA hliA hliB hliB' hliC hliC hIA0 hIA1 hIA0 hIA1 hIB0 hIB1 hIB0' hIB1' hUC0 hUC1 hUC0 hUC1
    exact hofEquiv e heA heAp (by rw [← hbB0, heB 0, hbB0'])
  · -- Case 2: `x, y ∈ (A ⊔ A⊥) \ (A ∪ A⊥)`
    rcases Submodule.mem_sup.mp hxU with ⟨a₁, ha₁A, b₁, hb₁Ap, hxab⟩
    rcases Submodule.mem_sup.mp hyU with ⟨a₂, ha₂A, b₂, hb₂Ap, hyab⟩
    have ha₁NI : a₁ ∉ I := fun h => hxNAp (hxab ▸ (orthComplement A).add_mem h.2 hb₁Ap)
    have hb₁NI : b₁ ∉ I := fun h => hxNA (hxab ▸ A.add_mem ha₁A h.1)
    have ha₂NI : a₂ ∉ I := fun h => hyNAp (hyab ▸ (orthComplement A).add_mem h.2 hb₂Ap)
    have hb₂NI : b₂ ∉ I := fun h => hyNA (hyab ▸ A.add_mem ha₂A h.1)
    obtain ⟨kA, bA, hbA0, hAA, hliA, hIA0, hIA1⟩ :=
      exists_compl_mem (inf_le_left : I ≤ A) ha₁A ha₁NI
    obtain ⟨kA', bA', hbA0', hAA', hliA', hIA0', hIA1'⟩ :=
      exists_compl_mem (inf_le_left : I ≤ A) ha₂A ha₂NI
    obtain ⟨kB, bB, hbB0, hBB, hliB, hIB0, hIB1⟩ :=
      exists_compl_mem (inf_le_right : I ≤ orthComplement A) hb₁Ap hb₁NI
    obtain ⟨kB', bB', hbB0', hBB', hliB', hIB0', hIB1'⟩ :=
      exists_compl_mem (inf_le_right : I ≤ orthComplement A) hb₂Ap hb₂NI
    obtain ⟨kC, bC, _, hliC, hUC0, hUC1⟩ := hcompl_any (le_top : U ≤ ⊤)
    have hkA : kA = kA' := Nat.succ.inj (hlen_eq hliA hliA' hIA0 hIA1 hIA0' hIA1')
    have hkB : kB = kB' := Nat.succ.inj (hlen_eq hliB hliB' hIB0 hIB1 hIB0' hIB1')
    subst hkA; subst hkB
    obtain ⟨e, _, heA0, heB0, _, heA, heAp⟩ := hbuild bA bA' bB bB' bC bC hAA hAA' hBB hBB'
      hliA hliA' hliB hliB' hliC hliC hIA0 hIA1 hIA0' hIA1'
      hIB0 hIB1 hIB0' hIB1' hUC0 hUC1 hUC0 hUC1
    exact hofEquiv e heA heAp (by rw [← hxab, map_add, ← hbA0, ← hbB0, heA0 0, heB0 0, hbA0', hbB0',
      hyab])
  · -- Case 3: `x, y ∉ A ⊔ A⊥`
    obtain ⟨kA, bA, hAA, hliA, hIA0, hIA1⟩ := hcompl_any (inf_le_left : I ≤ A)
    obtain ⟨kB, bB, hBB, hliB, hIB0, hIB1⟩ := hcompl_any (inf_le_right : I ≤ orthComplement A)
    obtain ⟨kC, bC, hbC0, _, hliC, hUC0, hUC1⟩ :=
      exists_compl_mem (le_top : U ≤ ⊤) Submodule.mem_top hxNU
    obtain ⟨kC', bC', hbC0', _, hliC', hUC0', hUC1'⟩ :=
      exists_compl_mem (le_top : U ≤ ⊤) Submodule.mem_top hyNU
    have hkC : kC = kC' := Nat.succ.inj (hlen_eq hliC hliC' hUC0 hUC1 hUC0' hUC1')
    subst hkC
    obtain ⟨e, _, _, _, heC0, heA, heAp⟩ := hbuild bA bA bB bB bC bC' hAA hAA hBB hBB
      hliA hliA hliB hliB hliC hliC' hIA0 hIA1 hIA0 hIA1 hIB0 hIB1 hIB0 hIB1 hUC0 hUC1 hUC0' hUC1'
    exact hofEquiv e heA heAp (by rw [← hbC0, heC0 0, hbC0'])

/-- Uniformity on a finite group orbit: if `G` acts transitively on `Ω` via `act`, then the
fraction of `g ∈ G` with `act g x ∈ P` equals `|Ω ∩ P| / |Ω|`. -/
private theorem orbit_uniform_fraction {G α : Type*} [Group G] [Fintype G]
    (act : G → α → α)
    (hact_one : ∀ a, act 1 a = a)
    (hact_mul : ∀ g₁ g₂ a, act (g₁ * g₂) a = act g₁ (act g₂ a))
    (Ω : Finset α) (x : α) (hx : x ∈ Ω)
    (hclosed : ∀ g : G, ∀ a ∈ Ω, act g a ∈ Ω)
    (htrans : ∀ a ∈ Ω, ∃ g : G, act g x = a)
    (P : α → Prop) [DecidablePred P] :
    (#(Finset.univ.filter (fun g : G => P (act g x))) : ℝ) / (Fintype.card G : ℝ) =
      (#(Ω.filter P) : ℝ) / (#Ω : ℝ) := by
  classical
  let stab : Finset G := Finset.univ.filter (fun g : G => act g x = x)
  have hfiber : ∀ a ∈ Ω, #(Finset.univ.filter (fun g : G => act g x = a)) = #stab := by
    intro a ha
    obtain ⟨g₀, hg₀⟩ := htrans a ha
    refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      have hgx : act g x = a := (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hact_mul, hgx, ← hg₀, ← hact_mul, inv_mul_cancel, hact_one]
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel h
    · intro h hh
      refine ⟨g₀ * h, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      rw [hact_mul, (mem_filter.mp hh).2, hg₀]
  have hG_eq : Fintype.card G = #Ω * #stab := by
    have hunion : (Finset.univ : Finset G) =
        Ω.biUnion (fun a => Finset.univ.filter (fun g : G => act g x = a)) := by
      ext g
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
      exact ⟨act g x, hclosed g x hx, rfl⟩
    have hdisj : (Ω : Set α).PairwiseDisjoint
        (fun a => Finset.univ.filter (fun g : G => act g x = a)) := by
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro g _ h1 h2; exact hne (h1.symm.trans h2)
    rw [← card_univ, hunion, card_biUnion hdisj, sum_congr rfl hfiber, sum_const, smul_eq_mul]
  have hP_eq : #(Finset.univ.filter (fun g : G => P (act g x))) = #(Ω.filter P) * #stab := by
    have hunion : Finset.univ.filter (fun g : G => P (act g x)) =
        (Ω.filter P).biUnion (fun a => Finset.univ.filter (fun g : G => act g x = a)) := by
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro hP; exact ⟨act g x, ⟨hclosed g x hx, hP⟩, rfl⟩
      · rintro ⟨a, ⟨_, hPa⟩, rfl⟩; exact hPa
    have hdisj : ((Ω.filter P : Finset α) : Set α).PairwiseDisjoint
        (fun a => Finset.univ.filter (fun g : G => act g x = a)) := by
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro g _ h1 h2; exact hne (h1.symm.trans h2)
    rw [hunion, card_biUnion hdisj]
    rw [sum_congr rfl (fun a ha => hfiber a (mem_filter.mp ha).1), sum_const, smul_eq_mul]
  have hstab_pos : (0 : ℝ) < (#stab : ℝ) := by
    have h1 : (1 : G) ∈ stab := mem_filter.mpr ⟨mem_univ _, hact_one x⟩
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨1, h1⟩)
  have hOm_pos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x, hx⟩)
  rw [hG_eq, hP_eq, Nat.cast_mul, Nat.cast_mul]
  field_simp

/-- Core orbit probability bound for Lemma `f`: for any half-dimensional subspace `A ≤ ℤ₂^{2m}`,
any subspace `S ≤ A⊥`, and any `x ∉ A`, the probability over `M ∈_R ℳ(A)` that `Mᵀ x ∈ S⊥` is at
most `2 * 2^(-(dim S - dim(A ⊓ A⊥)))`. -/
theorem prob_stabilizer_transpose_mem_orth {m : ℕ} (A S : SubspaceZ2 (2 * m))
    (hA : Module.finrank (ZMod 2) A = m) (hSA : S ≤ orthComplement A)
    {x : Vec (2 * m)} (hx : x ∉ A) :
    ((uniformStabilizerPMF A).toOuterMeasure
      {M : stabilizerGroup A | M.1.valᵀ *ᵥ x ∈ orthComplement S}).toReal ≤
      2 * (2 : ℝ)⁻¹ ^ (Module.finrank (ZMod 2) S -
        Module.finrank (ZMod 2) ↥(A ⊓ orthComplement A)) := by
  classical
  let : Fintype (stabilizerGroup A) := Fintype.ofFinite _
  -- Group left action `M • v = (M⁻¹)ᵀ *ᵥ v`; since `M ↦ M⁻¹` is a bijection on `stabilizerGroup A`,
  -- uniform `M` gives the same probability for `Mᵀ *ᵥ x` as for `(M⁻¹)ᵀ *ᵥ x`.
  let act : stabilizerGroup A → Vec (2 * m) → Vec (2 * m) :=
    fun M v => (M⁻¹.1).valᵀ *ᵥ v
  have hact_one : ∀ v, act 1 v = v := fun v => by simp [act]
  have hact_mul : ∀ M₁ M₂ v, act (M₁ * M₂) v = act M₁ (act M₂ v) := fun M₁ M₂ v => by
    simp only [act, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, Matrix.transpose_mul,
      mulVec_mulVec]
  have hprob_act :
      ((uniformStabilizerPMF A).toOuterMeasure
        {M : stabilizerGroup A | M.1.valᵀ *ᵥ x ∈ orthComplement S}).toReal =
      (#(Finset.univ.filter (fun M : stabilizerGroup A => act M x ∈ orthComplement S)) : ℝ) /
        (Fintype.card (stabilizerGroup A) : ℝ) := by
    have hset : ({M : stabilizerGroup A | M.1.valᵀ *ᵥ x ∈ orthComplement S} : Set _) =
        ((Finset.univ.filter (fun M : stabilizerGroup A => M.1.valᵀ *ᵥ x ∈ orthComplement S) :
          Finset _) : Set _) := by ext M; simp
    rw [hset, PMF.toOuterMeasure_apply_finset]
    have hconst : ∀ M ∈ Finset.univ.filter
        (fun M : stabilizerGroup A => M.1.valᵀ *ᵥ x ∈ orthComplement S),
        uniformStabilizerPMF A M = (Fintype.card (stabilizerGroup A) : ℝ≥0∞)⁻¹ :=
      fun M _ => uniformStabilizerPMF_apply_card A M
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
    congr 1
    exact_mod_cast (Finset.card_bij (fun M _ => M⁻¹)
      (fun M hM => mem_filter.mpr ⟨mem_univ _, by
        simpa [act] using (mem_filter.mp hM).2⟩)
      (fun M₁ _ M₂ _ h => inv_injective h)
      (fun M hM => ⟨M⁻¹, mem_filter.mpr ⟨mem_univ _, by
        simpa [act] using (mem_filter.mp hM).2⟩, inv_inv M⟩))
  rw [hprob_act]
  set I : SubspaceZ2 (2 * m) := A ⊓ orthComplement A
  set U : SubspaceZ2 (2 * m) := A ⊔ orthComplement A
  set k : ℕ := Module.finrank (ZMod 2) I
  set s : ℕ := Module.finrank (ZMod 2) S
  set s₀ : ℕ := Module.finrank (ZMod 2) ↥(S ⊓ A)
  have hAp : Module.finrank (ZMod 2) (orthComplement A) = m := by
    have := finrank_add_finrank_orthComplement A; omega
  have hSp : Module.finrank (ZMod 2) (orthComplement S) = 2 * m - s :=
    finrank_orthComplement S
  have hs₀_le_k : s₀ ≤ k := by
    have hle : S ⊓ A ≤ I := le_inf inf_le_right (inf_le_left.trans hSA)
    exact Submodule.finrank_mono hle
  have hs₀_le_s : s₀ ≤ s := Submodule.finrank_mono inf_le_left
  have hs_le_m : s ≤ m := by rw [← hAp]; exact Submodule.finrank_mono hSA
  have hk_le_m : k ≤ m := by
    calc k ≤ Module.finrank (ZMod 2) A := Submodule.finrank_mono inf_le_left
      _ = m := hA
  have hSp_inf_Ap : Module.finrank (ZMod 2) ↥(orthComplement S ⊓ orthComplement A) =
      m - (s - s₀) := by
    have heq : orthComplement S ⊓ orthComplement A = orthComplement (S ⊔ A) :=
      (orthComplement_sup S A).symm
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq S A
    rw [heq, finrank_orthComplement]
    omega
  have hI_le_SpAp : I ≤ orthComplement S ⊓ orthComplement A :=
    le_inf (orthComplement_antitone hSA |>.trans'
      (by rw [orthComplement_orthComplement]; exact inf_le_left))
      inf_le_right
  have hk_le_ms : k ≤ m - (s - s₀) := by
    rw [← hSp_inf_Ap]; exact Submodule.finrank_mono hI_le_SpAp
  have hA_le_Sp : A ≤ orthComplement S := by
    rw [← orthComplement_orthComplement A]; exact orthComplement_antitone hSA
  have hU_dim : Module.finrank (ZMod 2) U = 2 * m - k := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq A (orthComplement A)
    change Module.finrank (ZMod 2) U + k =
      Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) (orthComplement A) at hmod
    omega
  have hpres_A : ∀ (M : stabilizerGroup A) (v : Vec (2 * m)), act M v ∈ A ↔ v ∈ A := by
    intro M v
    constructor
    · intro h
      have hM : M.1.valᵀ *ᵥ act M v = v := by
        simp [act, mulVec_mulVec, ← Matrix.transpose_mul]
      rw [← hM]
      exact (mem_stabilizerGroup_iff.mp M.2).1 _ h
    · intro h
      exact (mem_stabilizerGroup_iff.mp (inv_mem M.2)).1 v h
  have hpres_Ap : ∀ (M : stabilizerGroup A) (v : Vec (2 * m)),
      act M v ∈ orthComplement A ↔ v ∈ orthComplement A := by
    intro M v
    constructor
    · intro h
      have hM : M.1.valᵀ *ᵥ act M v = v := by
        simp [act, mulVec_mulVec, ← Matrix.transpose_mul]
      rw [← hM]
      exact (mem_stabilizerGroup_iff.mp M.2).2 _ h
    · intro h
      exact (mem_stabilizerGroup_iff.mp (inv_mem M.2)).2 v h
  have hpres_U : ∀ (M : stabilizerGroup A) (v : Vec (2 * m)), act M v ∈ U ↔ v ∈ U := by
    intro M v
    constructor
    · intro h
      rcases Submodule.mem_sup.mp h with ⟨a, ha, b, hb, hab⟩
      have hM : M.1.valᵀ *ᵥ act M v = v := by
        simp [act, mulVec_mulVec, ← Matrix.transpose_mul]
      rw [← hM, ← hab, mulVec_add]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ((mem_stabilizerGroup_iff.mp M.2).1 a ha))
        (Submodule.mem_sup_right ((mem_stabilizerGroup_iff.mp M.2).2 b hb))
    · intro h
      rcases Submodule.mem_sup.mp h with ⟨a, ha, b, hb, rfl⟩
      simp only [act, mulVec_add]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ((mem_stabilizerGroup_iff.mp (inv_mem M.2)).1 a ha))
        (Submodule.mem_sup_right ((mem_stabilizerGroup_iff.mp (inv_mem M.2)).2 b hb))
  -- Elementary fraction inequality: `(2^(m - d) - 2^k) / (2^m - 2^k) ≤ 2^(-d)`
  have hfrac_le : ∀ d : ℕ, d ≤ m → k < m → k ≤ m - d →
      ((2 : ℝ) ^ (m - d) - (2 : ℝ) ^ k) / ((2 : ℝ) ^ m - (2 : ℝ) ^ k) ≤ (2 : ℝ)⁻¹ ^ d := by
    intro d hdm hkm hkmd
    have hden : (0 : ℝ) < (2 : ℝ) ^ m - (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ k < (2 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) hkm
      linarith
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    rw [div_le_iff₀ hden, inv_pow]
    have h1 : (2 : ℝ) ^ (m - d) * (2 : ℝ) ^ d = (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hdm]
    have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ d :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have hmul : ((2 : ℝ) ^ (m - d) - (2 : ℝ) ^ k) * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ m - (2 : ℝ) ^ k := by
      rw [sub_mul, h1]; linarith
    calc (2 : ℝ) ^ (m - d) - (2 : ℝ) ^ k
        = ((2 : ℝ) ^ (m - d) - (2 : ℝ) ^ k) * (2 : ℝ) ^ d * ((2 : ℝ) ^ d)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ h2d_pos.ne', mul_one]
      _ ≤ ((2 : ℝ) ^ m - (2 : ℝ) ^ k) * ((2 : ℝ) ^ d)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ m - (2 : ℝ) ^ k) := mul_comm _ _
  have hmono_exp : (2 : ℝ)⁻¹ ^ (s - s₀) ≤ 2 * (2 : ℝ)⁻¹ ^ (s - k) := by
    have hpow : (2 : ℝ)⁻¹ ^ (s - s₀) ≤ (2 : ℝ)⁻¹ ^ (s - k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (s - k) by positivity]
  -- Split into the 3 orbits of `Vec (2 * m) \ A`
  by_cases hxAp : x ∈ orthComplement A
  · -- Orbit 1: `x ∈ A⊥ \ A`
    let Ω : Finset (Vec (2 * m)) := Finset.univ.filter (fun v => v ∈ orthComplement A ∧ v ∉ A)
    have hxΩ : x ∈ Ω := mem_filter.mpr ⟨mem_univ _, hxAp, hx⟩
    have hEq := orbit_uniform_fraction act hact_one hact_mul Ω x hxΩ
      (fun M v hv => mem_filter.mpr ⟨mem_univ _, (hpres_Ap M v).mpr (mem_filter.mp hv).2.1,
        fun h => (mem_filter.mp hv).2.2 ((hpres_A M v).mp h)⟩)
      (fun y hy => by
        obtain ⟨M, hM⟩ := exists_stabilizer_map_vec A
          (Or.inl ⟨hxAp, hx, (mem_filter.mp hy).2.1, (mem_filter.mp hy).2.2⟩)
        exact ⟨M⁻¹, by simpa [act] using hM⟩)
      (fun v => v ∈ orthComplement S)
    rw [hEq]
    have hcard_Ω : (#Ω : ℝ) = (2 : ℝ) ^ m - (2 : ℝ) ^ k := by
      have hsdiff : Ω = Finset.univ.filter (· ∈ orthComplement A) \ Finset.univ.filter (· ∈ I) := by
        ext v; simp [Ω, I, Submodule.mem_inf]; tauto
      have hsub : Finset.univ.filter (· ∈ I) ⊆ Finset.univ.filter (· ∈ orthComplement A) :=
        fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2⟩
      rw [hsdiff, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
        card_filter_mem_subspaceZ2, card_filter_mem_subspaceZ2, hAp]
      push_cast; rfl
    have hcard_P : (#(Ω.filter (· ∈ orthComplement S)) : ℝ) =
        (2 : ℝ) ^ (m - (s - s₀)) - (2 : ℝ) ^ k := by
      have hsdiff : Ω.filter (· ∈ orthComplement S) =
          Finset.univ.filter (· ∈ orthComplement S ⊓ orthComplement A) \ Finset.univ.filter (· ∈ I)
            := by
        ext v
        simp only [Ω, mem_filter, mem_univ, true_and, mem_sdiff, Submodule.mem_inf, I]
        constructor
        · rintro ⟨⟨hvAp, hvNA⟩, hvSp⟩; exact ⟨⟨hvSp, hvAp⟩, fun h => hvNA h.1⟩
        · rintro ⟨⟨hvSp, hvAp⟩, hvNI⟩; exact ⟨⟨hvAp, fun h => hvNI ⟨h, hvAp⟩⟩, hvSp⟩
      have hsub : Finset.univ.filter (· ∈ I) ⊆
          Finset.univ.filter (· ∈ orthComplement S ⊓ orthComplement A) :=
        fun v hv => mem_filter.mpr ⟨mem_univ _, hI_le_SpAp (mem_filter.mp hv).2⟩
      rw [hsdiff, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
        card_filter_mem_subspaceZ2, card_filter_mem_subspaceZ2, hSp_inf_Ap]
      push_cast; rfl
    have hkm : k < m := by
      by_contra hge
      have heq : I = orthComplement A :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
      exact hx ((heq ▸ hxAp).1)
    rw [hcard_Ω, hcard_P]
    exact (hfrac_le (s - s₀) (by omega) hkm hk_le_ms).trans hmono_exp
  · by_cases hxU : x ∈ U
    · -- Orbit 2: `x ∈ (A ⊔ A⊥) \ (A ∪ A⊥)`
      let Ω : Finset (Vec (2 * m)) :=
        Finset.univ.filter (fun v => v ∈ U ∧ v ∉ A ∧ v ∉ orthComplement A)
      have hxΩ : x ∈ Ω := mem_filter.mpr ⟨mem_univ _, hxU, hx, hxAp⟩
      have hEq := orbit_uniform_fraction act hact_one hact_mul Ω x hxΩ
        (fun M v hv => mem_filter.mpr ⟨mem_univ _, (hpres_U M v).mpr (mem_filter.mp hv).2.1,
          fun h => (mem_filter.mp hv).2.2.1 ((hpres_A M v).mp h),
          fun h => (mem_filter.mp hv).2.2.2 ((hpres_Ap M v).mp h)⟩)
        (fun y hy => by
          obtain ⟨M, hM⟩ := exists_stabilizer_map_vec A
            (Or.inr (Or.inl ⟨hxU, hx, hxAp, (mem_filter.mp hy).2.1,
              (mem_filter.mp hy).2.2.1, (mem_filter.mp hy).2.2.2⟩))
          exact ⟨M⁻¹, by simpa [act] using hM⟩)
        (fun v => v ∈ orthComplement S)
      rw [hEq]
      have hkm : k < m := by
        by_contra hge
        have hIA : I = A := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
        have hIAp : I = orthComplement A := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
        have hUA : U = A := by simp [U, ← hIAp, hIA]
        exact hx (hUA ▸ hxU)
      -- Inclusion-exclusion for `#Ω = (2^(m-k) - 1) * (2^m - 2^k)`
      have hcard_Ω : (#Ω : ℝ) = ((2 : ℝ) ^ (m - k) - 1) * ((2 : ℝ) ^ m - (2 : ℝ) ^ k) := by
        have hdisj : Ω = Finset.univ.filter (· ∈ U) \
            (Finset.univ.filter (· ∈ A) ∪ Finset.univ.filter (· ∈ orthComplement A)) := by
          ext v; simp [Ω]
        have hsub : Finset.univ.filter (· ∈ A) ∪ Finset.univ.filter (· ∈ orthComplement A) ⊆
            Finset.univ.filter (· ∈ U) := by
          intro v hv
          rcases mem_union.mp hv with h1 | h2
          · exact mem_filter.mpr ⟨mem_univ _, Submodule.mem_sup_left (mem_filter.mp h1).2⟩
          · exact mem_filter.mpr ⟨mem_univ _, Submodule.mem_sup_right (mem_filter.mp h2).2⟩
        have hinter : Finset.univ.filter (· ∈ A) ∩ Finset.univ.filter (· ∈ orthComplement A) =
            Finset.univ.filter (· ∈ I) := by ext v; simp [I, Submodule.mem_inf]
        have hunion_card :
            #(Finset.univ.filter (· ∈ A) ∪ Finset.univ.filter (· ∈ orthComplement A)) +
            2 ^ k = 2 ^ m + 2 ^ m := by
          have := card_union_add_card_inter (Finset.univ.filter (· ∈ A))
            (Finset.univ.filter (· ∈ orthComplement A))
          rw [hinter, card_filter_mem_subspaceZ2, card_filter_mem_subspaceZ2,
            card_filter_mem_subspaceZ2, hA, hAp] at this
          exact this
        rw [hdisj, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
          card_filter_mem_subspaceZ2 U, hU_dim]
        have hu_real :
            (#(Finset.univ.filter (· ∈ A) ∪ Finset.univ.filter (· ∈ orthComplement A)) : ℝ) =
            (2 : ℝ) ^ m + (2 : ℝ) ^ m - (2 : ℝ) ^ k := by
          have h1 : (#(Finset.univ.filter (· ∈ A) ∪ Finset.univ.filter (· ∈ orthComplement A))
            : ℝ) +
              (2 : ℝ) ^ k = (2 : ℝ) ^ m + (2 : ℝ) ^ m := by exact_mod_cast hunion_card
          linarith
        rw [hu_real]
        have hpow_eq : (2 : ℝ) ^ (2 * m - k) = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ m := by
          rw [← pow_add]; congr 1; omega
        have hpow_k : (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hk_le_m]
        push_cast
        rw [hpow_eq]
        linarith
      -- Modular law: `orthComplement S ⊓ U = A ⊔ (orthComplement S ⊓ orthComplement A)`
      have hSpU_eq : orthComplement S ⊓ U = A ⊔ (orthComplement S ⊓ orthComplement A) := by
        ext v
        simp only [Submodule.mem_inf, U, Submodule.mem_sup]
        constructor
        · rintro ⟨hvSp, a, ha, b, hb, rfl⟩
          refine ⟨a, ha, b, ⟨?_, hb⟩, rfl⟩
          have hb_eq : b = a + (a + b) := by
            ext i; have := CharTwo.add_self_eq_zero (a i)
            calc b i = a i + a i + b i := by rw [this, zero_add]
              _ = a i + (a i + b i) := add_assoc _ _ _
          rw [hb_eq]
          exact (orthComplement S).add_mem (hA_le_Sp ha) hvSp
        · rintro ⟨a, ha, b, ⟨hbSp, hbAp⟩, rfl⟩
          exact ⟨(orthComplement S).add_mem (hA_le_Sp ha) hbSp, a, ha, b, hbAp, rfl⟩
      have hSpU_dim : Module.finrank (ZMod 2) ↥(orthComplement S ⊓ U) =
          2 * m - k - (s - s₀) := by
        rw [hSpU_eq]
        have hinf : A ⊓ (orthComplement S ⊓ orthComplement A) = I := by
          ext v
          simp only [Submodule.mem_inf, I]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hA_le_Sp h1, h3⟩⟩
        have hmod :=
          Submodule.finrank_sup_add_finrank_inf_eq A (orthComplement S ⊓ orthComplement A)
        rw [hinf, hA, hSp_inf_Ap] at hmod
        omega
      have hcard_P : (#(Ω.filter (· ∈ orthComplement S)) : ℝ) =
          ((2 : ℝ) ^ (m - k) - 1) * ((2 : ℝ) ^ (m - (s - s₀)) - (2 : ℝ) ^ k) := by
        have hdisj : Ω.filter (· ∈ orthComplement S) =
            Finset.univ.filter (· ∈ orthComplement S ⊓ U) \
            (Finset.univ.filter (· ∈ A) ∪
              Finset.univ.filter (· ∈ orthComplement S ⊓ orthComplement A)) := by
          ext v
          simp only [Ω, mem_filter, mem_univ, true_and, mem_sdiff, mem_union, Submodule.mem_inf]
          constructor
          · rintro ⟨⟨hvU, hvNA, hvNAp⟩, hvSp⟩
            exact ⟨⟨hvSp, hvU⟩, by rintro (h | ⟨_, h⟩) <;> [exact hvNA h; exact hvNAp h]⟩
          · rintro ⟨⟨hvSp, hvU⟩, hnot⟩
            exact ⟨⟨hvU, fun h => hnot (Or.inl h), fun h => hnot (Or.inr ⟨hvSp, h⟩)⟩, hvSp⟩
        have hsub : Finset.univ.filter (· ∈ A) ∪
            Finset.univ.filter (· ∈ orthComplement S ⊓ orthComplement A) ⊆
            Finset.univ.filter (· ∈ orthComplement S ⊓ U) := by
          intro v hv
          rcases mem_union.mp hv with h1 | h2
          · have hvA := (mem_filter.mp h1).2
            exact mem_filter.mpr ⟨mem_univ _, hA_le_Sp hvA, Submodule.mem_sup_left hvA⟩
          · have hv2 := (mem_filter.mp h2).2
            exact mem_filter.mpr ⟨mem_univ _, hv2.1, Submodule.mem_sup_right hv2.2⟩
        have hinter : Finset.univ.filter (· ∈ A) ∩
            Finset.univ.filter (· ∈ orthComplement S ⊓ orthComplement A) =
            Finset.univ.filter (· ∈ I) := by
          ext v; simp only [mem_inter, mem_filter, mem_univ, true_and, Submodule.mem_inf, I]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hA_le_Sp h1, h3⟩⟩
        have hunion_card : #(Finset.univ.filter (· ∈ A) ∪
              Finset.univ.filter (· ∈ orthComplement S ⊓ orthComplement A)) + 2 ^ k =
            2 ^ m + 2 ^ (m - (s - s₀)) := by
          have := card_union_add_card_inter (Finset.univ.filter (· ∈ A))
            (Finset.univ.filter (· ∈ orthComplement S ⊓ orthComplement A))
          rw [hinter, card_filter_mem_subspaceZ2, card_filter_mem_subspaceZ2,
            card_filter_mem_subspaceZ2, hA, hSp_inf_Ap] at this
          exact this
        rw [hdisj, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
          card_filter_mem_subspaceZ2, hSpU_dim]
        have hu_real : (#(Finset.univ.filter (· ∈ A) ∪
              Finset.univ.filter (· ∈ orthComplement S ⊓ orthComplement A)) : ℝ) =
            (2 : ℝ) ^ m + (2 : ℝ) ^ (m - (s - s₀)) - (2 : ℝ) ^ k := by
          have h1 : (#(Finset.univ.filter (· ∈ A) ∪
              Finset.univ.filter (· ∈ orthComplement S ⊓ orthComplement A)) : ℝ) + (2 : ℝ) ^ k =
              (2 : ℝ) ^ m + (2 : ℝ) ^ (m - (s - s₀)) := by exact_mod_cast hunion_card
          linarith
        rw [hu_real]
        have hpow_eq : (2 : ℝ) ^ (2 * m - k - (s - s₀)) =
            (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ (m - (s - s₀)) := by
          rw [← pow_add]; congr 1; omega
        have hpow_k : (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hk_le_m]
        push_cast
        rw [hpow_eq]
        linarith
      have hfactor_pos : (0 : ℝ) < (2 : ℝ) ^ (m - k) - 1 := by
        have : (1 : ℝ) < (2 : ℝ) ^ (m - k) := one_lt_pow₀ (by norm_num) (by omega)
        linarith
      rw [hcard_Ω, hcard_P, mul_div_mul_left _ _ hfactor_pos.ne']
      exact (hfrac_le (s - s₀) (by omega) hkm hk_le_ms).trans hmono_exp
    · -- Orbit 3: `x ∉ A ⊔ A⊥`
      let Ω : Finset (Vec (2 * m)) := Finset.univ.filter (fun v => v ∉ U)
      have hxΩ : x ∈ Ω := mem_filter.mpr ⟨mem_univ _, hxU⟩
      have hEq := orbit_uniform_fraction act hact_one hact_mul Ω x hxΩ
        (fun M v hv => mem_filter.mpr ⟨mem_univ _,
          fun h => (mem_filter.mp hv).2 ((hpres_U M v).mp h)⟩)
        (fun y hy => by
          obtain ⟨M, hM⟩ := exists_stabilizer_map_vec A
            (Or.inr (Or.inr ⟨hxU, (mem_filter.mp hy).2⟩))
          exact ⟨M⁻¹, by simpa [act] using hM⟩)
        (fun v => v ∈ orthComplement S)
      rw [hEq]
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by
          rw [hU_dim, Module.finrank_fin_fun]; omega)
        exact hxU (hUtop ▸ Submodule.mem_top)
      have hcard_Ω_lb : (2 : ℝ) ^ (2 * m - 1) ≤ (#Ω : ℝ) := by
        have hsdiff : Ω = Finset.univ \ Finset.univ.filter (· ∈ U) := by ext v; simp [Ω]
        rw [hsdiff, card_sdiff_of_subset (subset_univ _),
          Nat.cast_sub (card_le_card (subset_univ _)),
          card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          card_filter_mem_subspaceZ2 U, hU_dim]
        push_cast
        have h1 : (2 : ℝ) ^ (2 * m - k) ≤ (2 : ℝ) ^ (2 * m - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
          have hm1 : 1 ≤ 2 * m := by omega
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ', mul_comm]
          ring
        linarith
      have hcard_P_ub : (#(Ω.filter (· ∈ orthComplement S)) : ℝ) ≤ (2 : ℝ) ^ (2 * m - s) := by
        have hsub : Ω.filter (· ∈ orthComplement S) ⊆ Finset.univ.filter (· ∈ orthComplement S) :=
          fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
        calc (#(Ω.filter (· ∈ orthComplement S)) : ℝ)
            ≤ (#(Finset.univ.filter (· ∈ orthComplement S)) : ℝ) := by
              exact_mod_cast card_le_card hsub
          _ = (2 : ℝ) ^ (2 * m - s) := by rw [card_filter_mem_subspaceZ2, hSp]; norm_cast
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1) := by positivity
      calc (#(Ω.filter (· ∈ orthComplement S)) : ℝ) / (#Ω : ℝ)
          ≤ (2 : ℝ) ^ (2 * m - s) / (2 : ℝ) ^ (2 * m - 1) :=
            div_le_div₀ (by positivity) hcard_P_ub hden_pos hcard_Ω_lb
        _ = 2 * (2 : ℝ)⁻¹ ^ s := by
            have hs_le : s ≤ 2 * m := by
              have := Submodule.finrank_le S
              rwa [Module.finrank_fin_fun] at this
            have h2m1 : 1 ≤ 2 * m := by omega
            have hne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
            rw [inv_pow]
            have hnum : (2 : ℝ) ^ (2 * m - s) * (2 : ℝ) ^ s = (2 : ℝ) ^ (2 * m) := by
              rw [← pow_add, Nat.sub_add_cancel hs_le]
            have hden2 : (2 : ℝ) ^ (2 * m - 1) * 2 = (2 : ℝ) ^ (2 * m) := by
              rw [← pow_succ, Nat.sub_add_cancel h2m1]
            have hpos_s : (2 : ℝ) ^ s ≠ 0 := by positivity
            have hpos_d : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
            field_simp
            nlinarith
        _ ≤ 2 * (2 : ℝ)⁻¹ ^ (s - k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le s k)

/-- **Lemma `thm:f` (first bullet, repaired, `main.tex:812-820`)**:
for any repaired good `msk` (`IsGood C msk`), any honest user `id < N - C`, and any `x ∉ msk.A`,
`P_{M ∈_R ℳ(A)}(x ∈ (W'_id)⊥) ≤ 2 * 2^(-(t / 8)) = 2^{-Ω(√n)}`. -/
theorem lemma_f_W {N m t C : ℕ} {msk : SimpleMSK N (2 * m) t}
    (hgood : IsGood C msk) {id : Fin N} (hid : id.1 < N - C)
    {x : Vec (2 * m)} (hx : x ∉ msk.A) :
    ((uniformStabilizerPMF msk.A).toOuterMeasure
      {M : stabilizerGroup msk.A |
        x ∈ orthComplement (userSubspaceW (applyMatrix C msk M) id)}).toReal ≤
      2 * (2 : ℝ)⁻¹ ^ (t / 8) := by
  let S : SubspaceZ2 (2 * m) :=
    Submodule.span (ZMod 2) (msk.w '' ((userIdxJ msk id \ advIdxJ C msk : Finset _) : Set _))
  have hS_le_Ap : S ≤ orthComplement msk.A := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, _, rfl⟩; exact msk.hw j
  have hdim_S : t ≤ 4 * Module.finrank (ZMod 2) S := by
    have hsup : advSubspaceW C msk ⊔ userSubspaceW msk id ≤ advSubspaceW C msk ⊔ S :=
      userSubspaceW_le_sup_fresh C msk id
    have h1 := hgood.literal.dimW_ge hid
    have h2 : Module.finrank (ZMod 2) ↥(advSubspaceW C msk ⊔ userSubspaceW msk id) ≤
        Module.finrank (ZMod 2) (advSubspaceW C msk) + Module.finrank (ZMod 2) S := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (advSubspaceW C msk) S
      have hmono := Submodule.finrank_mono hsup
      omega
    omega
  have hsub_ev :
      {M : stabilizerGroup msk.A |
        x ∈ orthComplement (userSubspaceW (applyMatrix C msk M) id)} ⊆
      {M : stabilizerGroup msk.A | M.1.valᵀ *ᵥ x ∈ orthComplement S} := by
    intro M hM
    change M.1.valᵀ *ᵥ x ∈ orthComplement S
    rw [mem_orthComplement_iff]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, hj, rfl⟩
      have hj_id : j ∈ userIdxJ msk id := (mem_sdiff.mp hj).1
      have hj_not : j ∉ advIdxJ C msk := (mem_sdiff.mp hj).2
      have hMw_mem : M.1.val *ᵥ msk.w j ∈ userSubspaceW (applyMatrix C msk M) id := by
        have hmem := mem_userSubspaceW_of_mem_userIdxJ (applyMatrix C msk M) id
          (by rwa [userIdxJ_applyMatrix])
        rwa [applyMatrix_w, ite_eq_right_iff.mpr (fun h => absurd h hj_not)] at hmem
      have h0 := mem_orthComplement_iff.mp hM (M.1.val *ᵥ msk.w j) hMw_mem
      rwa [dotProduct_mulVec, ← mulVec_transpose] at h0
    · exact dotProduct_zero _
    · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [dotProduct_smul, ha, smul_eq_mul, mul_zero]
  have hmono : ((uniformStabilizerPMF msk.A).toOuterMeasure
        {M : stabilizerGroup msk.A |
          x ∈ orthComplement (userSubspaceW (applyMatrix C msk M) id)}).toReal ≤
      ((uniformStabilizerPMF msk.A).toOuterMeasure
        {M : stabilizerGroup msk.A | M.1.valᵀ *ᵥ x ∈ orthComplement S}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformStabilizerPMF msk.A).toOuterMeasure.mono hsub_ev)
  have hA : Module.finrank (ZMod 2) msk.A = m := by have := msk.hA; omega
  refine hmono.trans ((prob_stabilizer_transpose_mem_orth msk.A S hA hS_le_Ap hx).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hexp : t / 8 ≤
    Module.finrank (ZMod 2) S - Module.finrank (ZMod 2) ↥(msk.A ⊓ orthComplement msk.A) := by
    have := hgood.iso_le
    omega
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp

/-- **Lemma `thm:f` (second bullet, repaired, `main.tex:812-820`)**:
for any repaired good `msk` (`IsGood C msk`), any honest user `id < N - C`, and any `x ∉ msk.A⊥`,
`P_{M ∈_R ℳ(A)}(x ∈ (V'_id)⊥) ≤ 2 * 2^(-(t / 8)) = 2^{-Ω(√n)}`. -/
theorem lemma_f_V {N m t C : ℕ} {msk : SimpleMSK N (2 * m) t}
    (hgood : IsGood C msk) {id : Fin N} (hid : id.1 < N - C)
    {x : Vec (2 * m)} (hx : x ∉ orthComplement msk.A) :
    ((uniformStabilizerPMF msk.A).toOuterMeasure
      {M : stabilizerGroup msk.A |
        x ∈ orthComplement (userSubspaceV (applyMatrix C msk M) id)}).toReal ≤
      2 * (2 : ℝ)⁻¹ ^ (t / 8) := by
  let S : SubspaceZ2 (2 * m) :=
    Submodule.span (ZMod 2) (msk.v '' ((userIdxI msk id \ advIdxI C msk : Finset _) : Set _))
  have hS_le_A : S ≤ orthComplement (orthComplement msk.A) := by
    rw [orthComplement_orthComplement]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, _, rfl⟩; exact msk.hv i
  have hdim_S : t ≤ 4 * Module.finrank (ZMod 2) S := by
    have hsup : advSubspaceV C msk ⊔ userSubspaceV msk id ≤ advSubspaceV C msk ⊔ S :=
      userSubspaceV_le_sup_fresh C msk id
    have h1 := hgood.literal.dimV_ge hid
    have h2 : Module.finrank (ZMod 2) ↥(advSubspaceV C msk ⊔ userSubspaceV msk id) ≤
        Module.finrank (ZMod 2) (advSubspaceV C msk) + Module.finrank (ZMod 2) S := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (advSubspaceV C msk) S
      have hmono := Submodule.finrank_mono hsup
      omega
    omega
  have hsub_ev :
      {M : stabilizerGroup msk.A |
        x ∈ orthComplement (userSubspaceV (applyMatrix C msk M) id)} ⊆
      {M : stabilizerGroup msk.A | M.1.valᵀ *ᵥ x ∈ orthComplement S} := by
    intro M hM
    change M.1.valᵀ *ᵥ x ∈ orthComplement S
    rw [mem_orthComplement_iff]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, hi, rfl⟩
      have hi_id : i ∈ userIdxI msk id := (mem_sdiff.mp hi).1
      have hi_not : i ∉ advIdxI C msk := (mem_sdiff.mp hi).2
      have hMv_mem : M.1.val *ᵥ msk.v i ∈ userSubspaceV (applyMatrix C msk M) id := by
        have hmem := mem_userSubspaceV_of_mem_userIdxI (applyMatrix C msk M) id
          (by rwa [userIdxI_applyMatrix])
        rwa [applyMatrix_v, ite_eq_right_iff.mpr (fun h => absurd h hi_not)] at hmem
      have h0 := mem_orthComplement_iff.mp hM (M.1.val *ᵥ msk.v i) hMv_mem
      rwa [dotProduct_mulVec, ← mulVec_transpose] at h0
    · exact dotProduct_zero _
    · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [dotProduct_smul, ha, smul_eq_mul, mul_zero]
  have hmono : ((uniformStabilizerPMF msk.A).toOuterMeasure
        {M : stabilizerGroup msk.A |
          x ∈ orthComplement (userSubspaceV (applyMatrix C msk M) id)}).toReal ≤
      ((uniformStabilizerPMF msk.A).toOuterMeasure
        {M : stabilizerGroup msk.A | M.1.valᵀ *ᵥ x ∈ orthComplement S}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformStabilizerPMF msk.A).toOuterMeasure.mono hsub_ev)
  have hAp : Module.finrank (ZMod 2) (orthComplement msk.A) = m := by
    have := finrank_add_finrank_orthComplement msk.A
    have := msk.hA
    omega
  -- Transport `uniformStabilizerPMF msk.A` to `uniformStabilizerPMF (orthComplement msk.A)`
  have hstab_eq := stabilizerGroup_orthComplement msk.A
  have hbound := prob_stabilizer_transpose_mem_orth (orthComplement msk.A) S hAp hS_le_A hx
  have hpmf_eq :
      ((uniformStabilizerPMF msk.A).toOuterMeasure
        {M : stabilizerGroup msk.A | M.1.valᵀ *ᵥ x ∈ orthComplement S}).toReal =
      ((uniformStabilizerPMF (orthComplement msk.A)).toOuterMeasure
        {M : stabilizerGroup (orthComplement msk.A) |
          M.1.valᵀ *ᵥ x ∈ orthComplement S}).toReal := by
    rw [← uniformStabilizerPMF_map_orthComplement msk.A, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hpmf_eq] at hmono
  refine hmono.trans (hbound.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hinf_eq : orthComplement msk.A ⊓ orthComplement (orthComplement msk.A) =
      msk.A ⊓ orthComplement msk.A := by
    rw [orthComplement_orthComplement, inf_comm]
  rw [hinf_eq]
  have hexp : t / 8 ≤
    Module.finrank (ZMod 2) S - Module.finrank (ZMod 2) ↥(msk.A ⊓ orthComplement msk.A) := by
    have := hgood.iso_le
    omega
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp

end Papers.arxiv_2110_09733
