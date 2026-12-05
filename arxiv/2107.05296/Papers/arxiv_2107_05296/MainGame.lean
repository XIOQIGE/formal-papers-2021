module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar, Felipe Ferreira Santos,
   "Separating LREC from LFP", arXiv:2107.05296, https://arxiv.org/abs/2107.05296. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2107_05296.MainGameHelpers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duplicator's Winning Strategy for Tree-Group `PSP` Instances

This module formalizes the repaired Lemma `lem:main-game`
(`main-theorem.tex:107-130`, `arXiv:2107.05296`) of Dawar and
Ferreira Santos, *Separating LREC from LFP*: Duplicator has a winning strategy in the `k`-step
`q`-degree `LREC_=` game on `P(n, p, s, t₁)` and `P(n, p, s, t₂)` whenever `k ≥ 1`,
`n ≥ k ^ 3 * (3 * q + 1) * (k + 1)`, and `p` is a prime with `p ≥ 2 ^ (n + 1)`.

## Main results

* `Papers.arxiv_2107_05296.duplicator_wins_induction`: rank-budget induction for Duplicator's
  offset strategy.
* `Papers.arxiv_2107_05296.duplicator_wins_pspInstance`: repaired Lemma `lem:main-game`.
-/

public section

namespace Papers.arxiv_2107_05296

open FirstOrder Language Structure Cslib.Pebbling

/-! ### Repaired Lemma `lem:main-game` (`main-theorem.tex:107-130`) -/

/-- Core rank-budget induction for repaired Lemma `lem:main-game`: for any `k ≥ 1`, prime
`p ≥ 2 ^ (n + 1)`, leaf assignment `s`, targets `t₁, t₂`, domain `dom` projecting into `X` with
`rootNode n ∈ X` and `X.card + r ≤ k`, and consistent offset `ρ` on `X` with
`ρ (rootNode n) = t₂ - t₁` and `nullHeight X ρ ≥ k ^ 3 * (3 * q + 1) * r`, Duplicator wins the
`(q, r)`-budget `LREC_=` game from `offsetPartialInj dom ρ`. -/
theorem duplicator_wins_induction {k q n p : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hp : 2 ^ (n + 1) ≤ p) (s : (Fin n → Bool) → ZMod p) :
    ∀ (r : ℕ), ∀ (t₁ t₂ : ZMod p) (X : Finset (TreeNode n))
      (dom : Finset (TreeNode n × ZMod p)) (ρ : TreeNode n → ZMod p),
      rootNode n ∈ X →
      X.card + r ≤ k →
      (rootNode n, t₁) ∈ dom →
      (∀ x ∈ dom, x.1 ∈ X) →
      ConsistentOn X ρ →
      ρ (rootNode n) = t₂ - t₁ →
      (k : ℤ) ^ 3 * (3 * q + 1) * r ≤ nullHeight X ρ →
      have : Finite (TreeNode n) := finite_treeNode n
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      LrecGameWins (pspInstanceStruct n p s t₁) (pspInstanceStruct n p s t₂) q r
        (offsetPartialInj dom ρ) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (TreeNode n) := finite_treeNode n
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro t₁ t₂ X dom ρ hrootX hcard hroot_dom hdom hcons hroot_val hnh
    let sA := pspInstanceStruct n p s t₁
    let sB := pspInstanceStruct n p s t₂
    let f := offsetPartialInj dom ρ
    rw [lrecGameWins_iff]
    have hnh_nonneg : 0 ≤ nullHeight X ρ := by
      have h0 : (0 : ℤ) ≤ (k : ℤ) ^ 3 * (3 * q + 1) * r := by positivity
      linarith
    have hleaf0 : ∀ v ∈ X, IsLeaf v → ρ v = 0 := nonneg_nullHeight_iff.mp hnh_nonneg
    refine ⟨offsetPartialInj_isPartialIso hdom hroot_dom hcons hroot_val hleaf0, ?_, ?_⟩
    · -- Extension move (`1 ≤ r`).
      intro hr1
      let σ : TreeNode n → ZMod p := fun v => if v ∈ closure X then extendClosure X ρ v else 0
      refine ⟨offsetBij σ, fun x hx => ?_, fun a => ?_⟩
      · have hxcl : x.1 ∈ closure X := subset_closure X (hdom x hx)
        simp only [offsetPartialInj_toFun, offsetBij_apply, σ, hxcl, ↓reduceIte]
        rw [extendClosure_eqOn hcons (hdom x hx)]
      · let X' := insert a.1 X
        have hdom_eq : (offsetPartialInj dom ρ).extendWith (offsetBij σ) a =
            offsetPartialInj (insert a dom) σ := by
          refine PartialInj.ext ?_ ?_
          · rw [PartialInj.extendWith_dom, offsetPartialInj_dom, offsetPartialInj_dom]
            ext x; simp
          · rw [PartialInj.extendWith_toFun, offsetPartialInj_toFun]
        rw [hdom_eq]
        have hX'card : X'.card + (r - 1) ≤ k := by
          have : X'.card ≤ X.card + 1 := Finset.card_insert_le _ _
          omega
        have hσ_root : σ (rootNode n) = t₂ - t₁ := by
          have hcl : rootNode n ∈ closure X := subset_closure X hrootX
          simp only [σ, hcl, ↓reduceIte, extendClosure_eqOn hcons hrootX, hroot_val]
        have hσ_nh : (k : ℤ) ^ 3 * (3 * q + 1) * (r - 1 : ℕ) ≤ nullHeight X' σ := by
          have hstep_drop : nullHeight X ρ - k ≤ nullHeight X' σ := by
            by_cases ha : a.1 ∈ closure X
            · have hsub : X' ⊆ closure X := Finset.insert_subset ha (subset_closure X)
              have heq_cl : Set.EqOn σ (extendClosure X ρ) X' := fun w hw => by
                simp only [σ, hsub hw, ↓reduceIte]
              have h1 := nullHeight_mono_subset hsub heq_cl
              have h2 := nullHeight_extendClosure_ge hcons
              have h3 : (X.card : ℤ) ≤ k := by exact_mod_cast (show X.card ≤ k by omega)
              linarith
            · rw [le_nullHeight_iff (by have := nullHeight_le_n X ρ; omega)]
              intro w hw hnz
              rcases Finset.mem_insert.mp hw with rfl | hwX
              · simp [σ, ha] at hnz
              · have hcl : w ∈ closure X := subset_closure X hwX
                have hwρ : ρ w ≠ 0 := by
                  simpa only [σ, hcl, ↓reduceIte, extendClosure_eqOn hcons hwX] using hnz
                have := nullHeight_lt_height_of_mem_ne_zero hwX hwρ
                omega
          have hsub_r : (k : ℤ) ^ 3 * (3 * q + 1) * r - (k : ℤ) ^ 3 * (3 * q + 1) * (r - 1 : ℕ) =
              (k : ℤ) ^ 3 * (3 * q + 1) := by
            have : (r : ℤ) = (r - 1 : ℕ) + 1 := by omega
            rw [this]; ring
          have hk_le : (k : ℤ) ≤ (k : ℤ) ^ 3 * (3 * q + 1) := by
            have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
            have hk2 : (1 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith only [hk1]
            have hk3' : (k : ℤ) ≤ (k : ℤ) ^ 3 := by nlinarith only [hk1, hk2]
            have hq1 : (1 : ℤ) ≤ 3 * (q : ℤ) + 1 := by omega
            nlinarith only [hk1, hk3', hq1]
          linarith
        exact ih (r - 1) (by omega) t₁ t₂ X' (insert a dom) σ
          (Finset.mem_insert_of_mem hrootX) hX'card (Finset.mem_insert_of_mem hroot_dom)
          (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hdom x hx'))
          (consistentOn_extend_by_zero hcons a.1) hσ_root hσ_nh
    · -- Graph move (`0 < ce + cn`, `2 * (ce + cn) ≤ r`).
      intro ce cn hc h2c e m α hα βnum φE φSim hE_rank hSim_rank hE_deg hSim_deg a₀ ha₀ ℓ₀ hℓ₀
      let c := ce + cn
      have hXpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨rootNode n, hrootX⟩
      have hk3 : 3 ≤ k := by omega
      have hX2c : X.card + 2 * c ≤ k := by omega
      have hX2ce : X.card + 2 * ce ≤ k := by omega
      let M₀ : ℤ := (k : ℤ) ^ 3 * (3 * q + 1) * (r - 2 * c : ℕ)
      let M₁ : ℤ := (k : ℤ) ^ 3 * (3 * q + 1) * (r - c : ℕ)
      let G_A := @LrecFormula.inducedSemiGraph pspLanguage (TreeNode n × ZMod p) sA e m ce cn
        φE φSim α βnum
      let G_B := @LrecFormula.inducedSemiGraph pspLanguage (TreeNode n × ZMod p) sB e m ce cn
        φE φSim (f.toFun ∘ α) βnum
      -- Parameterize the 4 combinations `(b₁, b₂) ∈ Bool × Bool` uniformly.
      let TargetOf : Bool → ZMod p := fun b => if b then t₂ else t₁
      let StructOf : Bool → pspLanguage.Structure (TreeNode n × ZMod p) :=
        fun b => pspInstanceStruct n p s (TargetOf b)
      let TupleOf : Bool → (Fin e → TreeNode n × ZMod p) :=
        fun b => if b then f.toFun ∘ α else α
      let DomOf : Bool → Finset (TreeNode n × ZMod p) :=
        fun b => if b then dom.image (offsetBij ρ) else dom
      let GraphOf : Bool → SemiGraph (SgVertex n p ce cn) :=
        fun b => if b then G_B else G_A
      let BaseOff : Bool → Bool → TreeNode n → ZMod p := fun b₁ b₂ =>
        match b₁, b₂ with
        | false, false => 0
        | false, true => ρ
        | true, false => -ρ
        | true, true => 0
      have hBase_root : ∀ b₁ b₂, BaseOff b₁ b₂ (rootNode n) = TargetOf b₂ - TargetOf b₁ := by
        intro b₁ b₂
        cases b₁ <;> cases b₂ <;> simp [BaseOff, TargetOf, hroot_val]
      have hBase_neg : ∀ b₁ b₂, -(BaseOff b₁ b₂) = BaseOff b₂ b₁ := by
        intro b₁ b₂
        cases b₁ <;> cases b₂ <;> ext v <;> simp [BaseOff]
      have hDom_sub : ∀ b, ∀ x ∈ DomOf b, x.1 ∈ X := by
        intro b x hx
        cases b
        · exact hdom x hx
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact hdom y hy
      have hDom_root : ∀ b, (rootNode n, TargetOf b) ∈ DomOf b := by
        intro b
        cases b
        · exact hroot_dom
        · refine Finset.mem_image.mpr ⟨(rootNode n, t₁), hroot_dom, ?_⟩
          simp [offsetBij_apply, TargetOf, hroot_val]
      have hTuple_dom : ∀ b i, TupleOf b i ∈ DomOf b := by
        intro b i
        cases b
        · exact hα i
        · exact Finset.mem_image.mpr ⟨α i, hα i, rfl⟩
      have hTuple_map : ∀ b₁ b₂ (μ : TreeNode n → ZMod p),
          Set.EqOn μ (BaseOff b₁ b₂) X →
          offsetBij μ ∘ TupleOf b₁ = TupleOf b₂ := by
        intro b₁ b₂ μ hμ
        funext i
        have hiX : (α i).1 ∈ X := hdom (α i) (hα i)
        cases b₁ <;> cases b₂ <;>
          simp [TupleOf, f, offsetPartialInj_toFun, offsetBij_apply, BaseOff, hμ hiX]
      -- Rung 0: `nh ≥ M₀` implies `IsSemiGraphPartialIso` (no size bound needed on `W`).
      have hRung0 : ∀ (b₁ b₂ : Bool) (W : Finset (TreeNode n)) (μ : TreeNode n → ZMod p),
          X ⊆ W → ConsistentOn W μ → Set.EqOn μ (BaseOff b₁ b₂) X → M₀ ≤ nullHeight W μ →
          IsSemiGraphPartialIso (GraphOf b₁) (GraphOf b₂) W μ := by
        intro b₁ b₂ W μ hXW hμcons hμX hμnh u v hu hv
        let W' := X ∪ treeVerts u ∪ treeVerts v
        have hW'sub : W' ⊆ W :=
          Finset.union_subset (Finset.union_subset hXW hu) hv
        have hW'card : W'.card + (r - 2 * c) ≤ k := by
          have h1 : W'.card ≤ X.card + (treeVerts u).card + (treeVerts v).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          have h2 : (treeVerts u).card ≤ ce := card_treeVerts_le u
          have h3 : (treeVerts v).card ≤ ce := card_treeVerts_le v
          omega
        let dom' := DomOf b₁ ∪ PartialInj.tupleSet u ∪ PartialInj.tupleSet v
        have hdom'_sub : ∀ x ∈ dom', x.1 ∈ W' := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · rcases Finset.mem_union.mp hx1 with hx1a | hx1b
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hDom_sub b₁ x hx1a))
            · obtain ⟨i, rfl⟩ := (PartialInj.mem_tupleSet_iff u x).mp hx1b
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_treeVerts u i))
          · obtain ⟨i, rfl⟩ := (PartialInj.mem_tupleSet_iff v x).mp hx2
            exact Finset.mem_union_right _ (mem_treeVerts v i)
        have hwin' : LrecGameWins (StructOf b₁) (StructOf b₂) q (r - 2 * c)
            (offsetPartialInj dom' μ) :=
          ih (r - 2 * c) (by omega) (TargetOf b₁) (TargetOf b₂) W' dom' μ
            (Finset.mem_union_left _ (Finset.mem_union_left _ hrootX))
            hW'card (Finset.mem_union_left _ (Finset.mem_union_left _ (hDom_root b₁)))
            hdom'_sub (consistentOn_subset hW'sub hμcons)
            (by rw [hμX hrootX, hBase_root])
            (le_trans hμnh (nullHeight_mono_subset hW'sub (Set.eqOn_refl _ _)))
        have happ_dom : ∀ i, Fin.append (Fin.append (TupleOf b₁) u.1) v.1 i ∈ dom' := fun i =>
          Fin.addCases (fun j => by
            simp only [Fin.append_left]
            exact Fin.addCases
              (fun l => by
                simp only [Fin.append_left]
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (hTuple_dom b₁ l)))
              (fun l => by
                simp only [Fin.append_right]
                exact Finset.mem_union_left _
                  (Finset.mem_union_right _ (PartialInj.mem_tupleSet u l))) j)
            (fun l => by
              simp only [Fin.append_right]
              exact Finset.mem_union_right _ (PartialInj.mem_tupleSet v l)) i
        have happ_map : (offsetPartialInj dom' μ).toFun ∘
            Fin.append (Fin.append (TupleOf b₁) u.1) v.1 =
            Fin.append (Fin.append (TupleOf b₂) (applyOffset μ u).1) (applyOffset μ v).1 := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun l => ?_) i
          · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
            · simp only [Function.comp_apply, Fin.append_left, offsetPartialInj_toFun]
              exact congrFun (hTuple_map b₁ b₂ μ hμX) l
            · simp [offsetPartialInj_toFun, applyOffset_fst]
          · simp [offsetPartialInj_toFun, applyOffset_fst]
        have hE_iff := lrec_realize_iff_of_gameWins (StructOf b₁) (StructOf b₂) q φE hwin'
          hE_rank hE_deg _ happ_dom (Fin.append (Fin.append βnum u.2) v.2)
        have hSim_iff := lrec_realize_iff_of_gameWins (StructOf b₁) (StructOf b₂) q φSim hwin'
          hSim_rank hSim_deg _ happ_dom (Fin.append (Fin.append βnum u.2) v.2)
        rw [happ_map] at hE_iff hSim_iff
        cases b₁ <;> cases b₂ <;> exact ⟨hE_iff, hSim_iff⟩
      -- Rung 1: `nh ≥ M₀ + 3 * k` implies `IsQuotPartialIso` (no size bound needed on `W`!).
      have hRung1 : ∀ (b₁ b₂ : Bool) (W : Finset (TreeNode n)) (μ : TreeNode n → ZMod p),
          X ⊆ W → ConsistentOn W μ → Set.EqOn μ (BaseOff b₁ b₂) X →
          M₀ + 3 * k ≤ nullHeight W μ →
          IsQuotPartialIso (GraphOf b₁) (GraphOf b₂) W μ := by
        intro b₁ b₂ W μ hXW hμcons hμX hμnh u v hu hv
        let W' := X ∪ treeVerts u ∪ treeVerts v
        have hW'sub : W' ⊆ W := Finset.union_subset (Finset.union_subset hXW hu) hv
        have hW'card : W'.card ≤ k := by
          have h1 : W'.card ≤ X.card + (treeVerts u).card + (treeVerts v).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          have h2 : (treeVerts u).card ≤ ce := card_treeVerts_le u
          have h3 : (treeVerts v).card ≤ ce := card_treeVerts_le v
          omega
        have h2Wce : 2 * (W'.card + ce) ≤ 3 * k := by omega
        have hlift_aux : ∀ (c₁ c₂ : Bool) (ν : TreeNode n → ZMod p),
            ConsistentOn W' ν → Set.EqOn ν (BaseOff c₁ c₂) X →
            M₀ + 3 * k ≤ nullHeight W' ν →
            IsLiftableSemiGraphIso (GraphOf c₁) (GraphOf c₂) W' ν := by
          intro c₁ c₂ ν hνcons hνX hνnh len Y hY
          obtain ⟨τ, h1, h2, h3⟩ := exists_consistent_sequence W' ν hνcons Y hY
          have hseq : IsLiftSeq W' ν ce Y τ := ⟨h1, h2, h3⟩
          refine ⟨τ, hseq, fun i => ?_, fun i hi => ?_⟩
          · refine hRung0 c₁ c₂ (W' ∪ Y i) (τ i)
              (Finset.subset_union_left.trans (Finset.subset_union_left.trans
                Finset.subset_union_left))
              (h1 i).2 (((h1 i).1.mono (Finset.subset_union_left.trans
                Finset.subset_union_left)).trans hνX) ?_
            have := isLiftSeq_nullHeight_ge hseq i
            omega
          · refine hRung0 c₁ c₂ (W' ∪ Y i ∪ Y ⟨i.val + 1, hi⟩) (τ ⟨i.val + 1, hi⟩)
              (Finset.subset_union_left.trans (Finset.subset_union_left.trans
                (Finset.subset_union_left.trans Finset.subset_union_left)))
              (h2 i hi).2 (((h1 ⟨i.val + 1, hi⟩).1.mono (Finset.subset_union_left.trans
                Finset.subset_union_left)).trans hνX) ?_
            have := isLiftSeq_nullHeight_pair_ge hseq i hi
            omega
        have hW'nh : M₀ + 3 * k ≤ nullHeight W' μ :=
          le_trans hμnh (nullHeight_mono_subset hW'sub (Set.eqOn_refl _ _))
        have hfwd := hlift_aux b₁ b₂ μ (consistentOn_subset hW'sub hμcons) hμX hW'nh
        have hbwd : IsLiftableSemiGraphIso (GraphOf b₂) (GraphOf b₁) W' (-μ) :=
          hlift_aux b₂ b₁ (-μ) (consistentOn_neg (consistentOn_subset hW'sub hμcons))
            (fun w hw => by rw [Pi.neg_apply, hμX hw, ← hBase_neg b₁ b₂]; rfl)
            (by rwa [nullHeight_neg])
        exact isQuotPartialIso_of_isLiftableSemiGraphIso hfwd hbwd u v
          (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right
      -- Rung 2: `W.card ≤ k` and `nh ≥ M₀ + 6 * k` implies `IsLiftableQuotIso`.
      have hRung2 : ∀ (b₁ b₂ : Bool) (W : Finset (TreeNode n)) (μ : TreeNode n → ZMod p),
          X ⊆ W → W.card ≤ k → ConsistentOn W μ → Set.EqOn μ (BaseOff b₁ b₂) X →
          M₀ + 6 * k ≤ nullHeight W μ →
          IsLiftableQuotIso (GraphOf b₁) (GraphOf b₂) W μ := by
        intro b₁ b₂ W μ hXW hWcard hμcons hμX hμnh len Y hY
        obtain ⟨τ, h1, h2, h3⟩ := exists_consistent_sequence W μ hμcons Y hY
        have hseq : IsLiftSeq W μ ce Y τ := ⟨h1, h2, h3⟩
        have h2Wce : 2 * (W.card + ce) ≤ 3 * k := by omega
        refine ⟨τ, hseq, fun i => ?_, fun i hi => ?_⟩
        · refine hRung1 b₁ b₂ (W ∪ Y i) (τ i) (hXW.trans Finset.subset_union_left) (h1 i).2
            (((h1 i).1.mono hXW).trans hμX) ?_
          have := isLiftSeq_nullHeight_ge hseq i
          omega
        · refine hRung1 b₁ b₂ (W ∪ Y i ∪ Y ⟨i.val + 1, hi⟩) (τ ⟨i.val + 1, hi⟩)
            (hXW.trans (Finset.subset_union_left.trans Finset.subset_union_left)) (h2 i hi).2
            (((h1 ⟨i.val + 1, hi⟩).1.mono hXW).trans hμX) ?_
          have := isLiftSeq_nullHeight_pair_ge hseq i hi
          omega
      -- Helper: 1-step extender from `(W, μ)` to any `Z` with `Z.card ≤ ce`.
      have hExt1 : ∀ (W : Finset (TreeNode n)) (μ : TreeNode n → ZMod p),
          ConsistentOn W μ → ∀ (Z : Finset (TreeNode n)), Z.card ≤ ce →
          ∃ τ : TreeNode n → ZMod p,
            Set.EqOn τ μ W ∧ ConsistentOn (W ∪ Z) τ ∧
            nullHeight W μ - 2 * (W.card + ce) ≤ nullHeight (W ∪ Z) τ ∧
            (∀ y ∈ Z, τ y ≠ 0 → ∃ x ∈ W, μ x ≠ 0 ∧ height x < height y + 2 * (W.card + ce)) := by
        intro W μ hμcons Z hZ
        obtain ⟨σ, h1, _, h3⟩ := exists_consistent_sequence W μ hμcons
          (fun _ : Fin 1 => Z) (fun _ => hZ)
        have hseq : IsLiftSeq W μ ce (fun _ : Fin 1 => Z) σ := ⟨h1, fun i hi => by omega, h3⟩
        exact ⟨σ 0, (h1 0).1, (h1 0).2, isLiftSeq_nullHeight_ge hseq 0, h3 0⟩
      -- Rung 3: `W.card ≤ k` and `nh ≥ M₀ + 6 * k` preserves `classCard`.
      have hRung3 : ∀ (b₁ b₂ : Bool) (W : Finset (TreeNode n)) (μ : TreeNode n → ZMod p),
          X ⊆ W → W.card ≤ k → ConsistentOn W μ → Set.EqOn μ (BaseOff b₁ b₂) X →
          M₀ + 6 * k ≤ nullHeight W μ →
          ∀ v : SgVertex n p ce cn, treeVerts v ⊆ W →
            (GraphOf b₂).classCard (applyOffset μ v) = (GraphOf b₁).classCard v := by
        intro b₁ b₂ W μ hXW hWcard hμcons hμX hμnh v hv
        let τ_of (Z : Finset (TreeNode n)) : TreeNode n → ZMod p :=
          if h : Z.card ≤ ce then (hExt1 W μ hμcons Z h).choose else μ
        let Ψ : SgVertex n p ce cn → SgVertex n p ce cn :=
          fun w => applyOffset (τ_of (treeVerts w)) w
        have hΨ_inj : Function.Injective Ψ := by
          intro w₁ w₂ heq
          have htv : treeVerts w₁ = treeVerts w₂ := by
            have := congrArg treeVerts heq
            simpa only [Ψ, treeVerts_applyOffset] using this
          dsimp only [Ψ] at heq
          rw [htv] at heq
          exact applyOffset_injective _ heq
        have hΨ_bij : Function.Bijective Ψ := Finite.injective_iff_bijective.mp hΨ_inj
        have hΨ_match : ∀ w, (GraphOf b₁).equivRel w v ↔
            (GraphOf b₂).equivRel (Ψ w) (applyOffset μ v) := by
          intro w
          have hcard_w : (treeVerts w).card ≤ ce := card_treeVerts_le w
          have hspec := (hExt1 W μ hμcons (treeVerts w) hcard_w).choose_spec
          have hτeq : τ_of (treeVerts w) = (hExt1 W μ hμcons (treeVerts w) hcard_w).choose := by
            simp [τ_of, hcard_w]
          have h2Wce : 2 * (W.card + ce) ≤ 3 * k := by omega
          have hiso := hRung1 b₁ b₂ (W ∪ treeVerts w) (τ_of (treeVerts w))
            (hXW.trans Finset.subset_union_left) (hτeq ▸ hspec.2.1)
            (((hτeq ▸ hspec.1).mono hXW).trans hμX) (by rw [hτeq]; omega)
          have hv_eq : applyOffset (τ_of (treeVerts w)) v = applyOffset μ v :=
            applyOffset_congr ((hτeq ▸ hspec.1).mono hv) Finset.Subset.rfl
          rw [← hv_eq]
          exact (hiso w v Finset.subset_union_right (hv.trans Finset.subset_union_left)).2
        have hset : Ψ '' {w | (GraphOf b₁).equivRel w v} =
            {w' | (GraphOf b₂).equivRel w' (applyOffset μ v)} := by
          ext w'
          obtain ⟨w, rfl⟩ := hΨ_bij.2 w'
          simp only [Set.mem_image, Set.mem_ofPred_eq, hΨ_inj.eq_iff, exists_eq_right]
          exact hΨ_match w
        simp only [SemiGraph.classCard_eq_ncard, ← hset, Set.ncard_image_of_injective _ hΨ_inj]
      -- Rung 4: `W.card ≤ k` and `nh ≥ M₀ + 9 * k` preserves `quotInDegree`.
      have hRung4 : ∀ (b₁ b₂ : Bool) (W : Finset (TreeNode n)) (μ : TreeNode n → ZMod p),
          X ⊆ W → W.card ≤ k → ConsistentOn W μ → Set.EqOn μ (BaseOff b₁ b₂) X →
          M₀ + 9 * k ≤ nullHeight W μ →
          ∀ v : SgVertex n p ce cn, treeVerts v ⊆ W →
            (GraphOf b₂).quotInDegree (applyOffset μ v) = (GraphOf b₁).quotInDegree v := by
        intro b₁ b₂ W μ hXW hWcard hμcons hμX hμnh v hv
        let τ_of (Z : Finset (TreeNode n)) : TreeNode n → ZMod p :=
          if h : Z.card ≤ ce then (hExt1 W μ hμcons Z h).choose else μ
        let Ψ : SgVertex n p ce cn → SgVertex n p ce cn :=
          fun w => applyOffset (τ_of (treeVerts w)) w
        have hΨ_inj : Function.Injective Ψ := by
          intro w₁ w₂ heq
          have htv : treeVerts w₁ = treeVerts w₂ := by
            have := congrArg treeVerts heq
            simpa only [Ψ, treeVerts_applyOffset] using this
          dsimp only [Ψ] at heq
          rw [htv] at heq
          exact applyOffset_injective _ heq
        have hΨ_bij : Function.Bijective Ψ := Finite.injective_iff_bijective.mp hΨ_inj
        have hP₁ : ∀ u₁ u₂, (GraphOf b₁).equivRel u₁ u₂ →
            ((GraphOf b₁).quotEdge u₁ v ↔ (GraphOf b₁).quotEdge u₂ v) := fun _ _ h =>
          (GraphOf b₁).quotEdge_congr h (Relation.EqvGen.refl v)
        have hP₂ : ∀ u₁ u₂, (GraphOf b₂).equivRel u₁ u₂ →
            ((GraphOf b₂).quotEdge u₁ (applyOffset μ v) ↔
              (GraphOf b₂).quotEdge u₂ (applyOffset μ v)) := fun _ _ h =>
          (GraphOf b₂).quotEdge_congr h (Relation.EqvGen.refl _)
        have hmatch : ∀ w, (GraphOf b₁).quotEdge w v ↔
            (GraphOf b₂).quotEdge (Ψ w) (applyOffset μ v) := by
          intro w
          have hcard_w : (treeVerts w).card ≤ ce := card_treeVerts_le w
          have hspec := (hExt1 W μ hμcons (treeVerts w) hcard_w).choose_spec
          have hτeq : τ_of (treeVerts w) = (hExt1 W μ hμcons (treeVerts w) hcard_w).choose := by
            simp [τ_of, hcard_w]
          have h2Wce : 2 * (W.card + ce) ≤ 3 * k := by omega
          have hiso := hRung1 b₁ b₂ (W ∪ treeVerts w) (τ_of (treeVerts w))
            (hXW.trans Finset.subset_union_left) (hτeq ▸ hspec.2.1)
            (((hτeq ▸ hspec.1).mono hXW).trans hμX) (by rw [hτeq]; omega)
          have hv_eq : applyOffset (τ_of (treeVerts w)) v = applyOffset μ v :=
            applyOffset_congr ((hτeq ▸ hspec.1).mono hv) Finset.Subset.rfl
          rw [← hv_eq]
          exact (hiso w v Finset.subset_union_right (hv.trans Finset.subset_union_left)).1
        have hcc : ∀ w, (GraphOf b₂).classCard (Ψ w) = (GraphOf b₁).classCard w := by
          intro w
          have hcard_w : (treeVerts w).card ≤ ce := card_treeVerts_le w
          have hspec := (hExt1 W μ hμcons (treeVerts w) hcard_w).choose_spec
          have hτeq : τ_of (treeVerts w) = (hExt1 W μ hμcons (treeVerts w) hcard_w).choose := by
            simp [τ_of, hcard_w]
          have h2Wce : 2 * (W.card + ce) ≤ 3 * k := by omega
          let Ww := X ∪ treeVerts w
          have hWw_sub : Ww ⊆ W ∪ treeVerts w := Finset.union_subset_union_left hXW
          have hWw_card : Ww.card ≤ k := by
            have := Finset.card_union_le X (treeVerts w); dsimp only [Ww]; omega
          exact hRung3 b₁ b₂ Ww (τ_of (treeVerts w)) Finset.subset_union_left hWw_card
            (consistentOn_subset hWw_sub (hτeq ▸ hspec.2.1))
            (((hτeq ▸ hspec.1).mono hXW).trans hμX)
            (le_trans (by omega : M₀ + 6 * k ≤ nullHeight W μ - 2 * (W.card + ce))
              (le_trans (hτeq ▸ hspec.2.2.1) (nullHeight_mono_subset hWw_sub (Set.eqOn_refl _ _))))
            w Finset.subset_union_right
        have hset1 : {c : (GraphOf b₁).Quot | (GraphOf b₁).quotGraph.edge c
              (Quotient.mk (GraphOf b₁).setoid v)} =
            {c : (GraphOf b₁).Quot | Quotient.lift (fun w => (GraphOf b₁).quotEdge w v)
              (fun _ _ hr => propext (hP₁ _ _ hr)) c} := by
          ext x
          induction x using Quotient.inductionOn with
          | h w =>
            simp only [Set.mem_ofPred_eq, SemiGraph.quotGraph_edge_mk]
            rfl
        have hset2 : {c : (GraphOf b₂).Quot | (GraphOf b₂).quotGraph.edge c
              (Quotient.mk (GraphOf b₂).setoid (applyOffset μ v))} =
            {c : (GraphOf b₂).Quot | Quotient.lift
              (fun w => (GraphOf b₂).quotEdge w (applyOffset μ v))
              (fun _ _ hr => propext (hP₂ _ _ hr)) c} := by
          ext x
          induction x using Quotient.inductionOn with
          | h w =>
            simp only [Set.mem_ofPred_eq, SemiGraph.quotGraph_edge_mk]
            rfl
        simp only [SemiGraph.quotInDegree_eq_inDegree, inDegree_eq_ncard, hset1, hset2]
        exact (ncard_quot_eq_of_equiv_classCard (GraphOf b₁) (GraphOf b₂) _ _ hP₁ hP₂
          (Equiv.ofBijective Ψ hΨ_bij) hmatch hcc).symm
      -- Useful arithmetic inequalities for `k ≥ 3`.
      have hk3_ge_9k : 9 * (k : ℤ) ≤ (k : ℤ) ^ 3 := by
        have hkz : (3 : ℤ) ≤ k := by exact_mod_cast hk3
        have hk2 : (9 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith only [hkz]
        nlinarith only [hkz, hk2]
      have hk3_ge_27 : (27 : ℤ) ≤ (k : ℤ) ^ 3 := by
        have hkz : (3 : ℤ) ≤ k := by exact_mod_cast hk3
        nlinarith only [hkz, hk3_ge_9k]
      -- Split on `q = 0` vs `1 ≤ q`.
      by_cases hq0 : q = 0
      · subst hq0
        have hℓ0_zero : ℓ₀ = 0 := by simp at hℓ₀; omega
        subst hℓ0_zero
        rw [graphMoveWins_zero]
        let η_of (Z : Finset (TreeNode n)) : TreeNode n → ZMod p :=
          if h : Z.card ≤ ce then (hExt1 X ρ hcons Z h).choose else ρ
        let k_map (Y : Finset (TreeNode n × ZMod p)) : PartialInj (TreeNode n × ZMod p) :=
          offsetPartialInj (dom ∪ Y) (η_of (Y.image Prod.fst))
        refine ⟨k_map, ?_, ?_, ?_, ?_⟩
        · intro Y hY
          have hVY : (Y.image Prod.fst).card ≤ ce := Finset.card_image_le.trans hY
          have hspec := (hExt1 X ρ hcons (Y.image Prod.fst) hVY).choose_spec
          have hηeq : η_of (Y.image Prod.fst) =
            (hExt1 X ρ hcons (Y.image Prod.fst) hVY).choose := by
            simp [η_of, hVY]
          refine ⟨⟨Finset.subset_union_left, fun x hx => ?_⟩, Finset.subset_union_right⟩
          simp only [k_map, offsetPartialInj_toFun, offsetBij_apply]
          rw [hηeq, hspec.1 (hdom x hx)]
        · refine Finite.injective_iff_bijective.mp fun u v heq => ?_
          have htr : treeVerts u = treeVerts v := by
            have := congrArg treeVerts heq
            simpa only [k_map, applyOffset_eq_offsetPartialInj_applyTuple,
              treeVerts_applyOffset] using this
          simp only [k_map, applyOffset_eq_offsetPartialInj_applyTuple] at heq
          rw [image_fst_tupleSet_eq_treeVerts, image_fst_tupleSet_eq_treeVerts, htr] at heq
          exact applyOffset_injective _ heq
        · intro u
          have hcard_u : (treeVerts u).card ≤ ce := card_treeVerts_le u
          have hspec := (hExt1 X ρ hcons (treeVerts u) hcard_u).choose_spec
          have hηeq : η_of (treeVerts u) = (hExt1 X ρ hcons (treeVerts u) hcard_u).choose := by
            simp [η_of, hcard_u]
          have hnh_u : M₁ ≤ nullHeight (X ∪ treeVerts u) (η_of (treeVerts u)) := by
            have hdiff : (k : ℤ) ^ 3 * (3 * (0 : ℕ) + 1) * r - M₁ =
                (k : ℤ) ^ 3 * c := by
              have : (r : ℤ) = (r - c : ℕ) + c := by omega
              dsimp only [M₁]; rw [this]; push_cast; ring
            have hk_gap : 2 * ((X.card : ℤ) + (ce : ℤ)) ≤ (k : ℤ) ^ 3 * c := by
              have h1 : (X.card : ℤ) + (ce : ℤ) ≤ k := by
                exact_mod_cast (show X.card + ce ≤ k by omega)
              have h3 : (1 : ℤ) ≤ c := by exact_mod_cast hc
              nlinarith only [h1, h3, hk3_ge_9k, hk3_ge_27]
            rw [hηeq]
            linarith only [hnh, hdiff, hk_gap, hspec.2.2.1]
          have hM1_M0 : M₀ + 3 * k ≤ M₁ := by
            have hdiff : M₁ - M₀ = (k : ℤ) ^ 3 * c := by
              have : ((r - c : ℕ) : ℤ) = (r - 2 * c : ℕ) + c := by omega
              dsimp only [M₁, M₀]; rw [this]; push_cast; ring
            have h3 : (1 : ℤ) ≤ c := by exact_mod_cast hc
            nlinarith only [hdiff, h3, hk3_ge_9k, hk3_ge_27]
          have hiso := hRung1 false true (X ∪ treeVerts u) (η_of (treeVerts u))
            Finset.subset_union_left (hηeq ▸ hspec.2.1) (hηeq ▸ hspec.1) (le_trans hM1_M0 hnh_u)
          have ha0_X : treeVerts a₀ ⊆ X := fun w hw => by
            obtain ⟨i, rfl⟩ := (mem_treeVerts_iff a₀ w).mp hw
            exact hdom (a₀.1 i) (ha₀ i)
          have ha0_eq : applyOffset (η_of (treeVerts u)) a₀ = applyOffset ρ a₀ :=
            applyOffset_congr ((hηeq ▸ hspec.1).mono ha0_X) Finset.Subset.rfl
          simp only [k_map, applyOffset_eq_offsetPartialInj_applyTuple]
          rw [image_fst_tupleSet_eq_treeVerts, ← ha0_eq]
          exact (hiso u a₀ Finset.subset_union_right (ha0_X.trans Finset.subset_union_left)).2.symm
        · intro u _
          have hcard_u : (treeVerts u).card ≤ ce := card_treeVerts_le u
          have hspec := (hExt1 X ρ hcons (treeVerts u) hcard_u).choose_spec
          have hηeq : η_of (treeVerts u) = (hExt1 X ρ hcons (treeVerts u) hcard_u).choose := by
            simp [η_of, hcard_u]
          have hnh_u : M₁ ≤ nullHeight (X ∪ treeVerts u) (η_of (treeVerts u)) := by
            have hdiff : (k : ℤ) ^ 3 * (3 * (0 : ℕ) + 1) * r - M₁ =
                (k : ℤ) ^ 3 * c := by
              have : (r : ℤ) = (r - c : ℕ) + c := by omega
              dsimp only [M₁]; rw [this]; push_cast; ring
            have hk_gap : 2 * ((X.card : ℤ) + (ce : ℤ)) ≤ (k : ℤ) ^ 3 * c := by
              have h1 : (X.card : ℤ) + (ce : ℤ) ≤ k := by
                exact_mod_cast (show X.card + ce ≤ k by omega)
              have h3 : (1 : ℤ) ≤ c := by exact_mod_cast hc
              nlinarith only [h1, h3, hk3_ge_9k, hk3_ge_27]
            rw [hηeq]
            linarith only [hnh, hdiff, hk_gap, hspec.2.2.1]
          have hXu_card : (X ∪ treeVerts u).card + (r - c) ≤ k := by
            have := Finset.card_union_le X (treeVerts u); omega
          simp only [k_map]
          rw [image_fst_tupleSet_eq_treeVerts]
          exact ih (r - c) (by omega) t₁ t₂ (X ∪ treeVerts u) (dom ∪ PartialInj.tupleSet u)
            (η_of (treeVerts u)) (Finset.mem_union_left _ hrootX) hXu_card
            (Finset.mem_union_left _ hroot_dom)
            (fun x hx => by
              rcases Finset.mem_union.mp hx with hx1 | hx2
              · exact Finset.mem_union_left _ (hdom x hx1)
              · obtain ⟨i, rfl⟩ := (PartialInj.mem_tupleSet_iff u x).mp hx2
                exact Finset.mem_union_right _ (mem_treeVerts u i))
            (hηeq ▸ hspec.2.1) (by rw [hηeq, hspec.1 hrootX, hroot_val]) hnh_u
      · -- Main case: `1 ≤ q`.
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have hM1_M0_gap : 4 * (k : ℤ) ^ 3 ≤ M₁ - M₀ := by
          have hdiff : M₁ - M₀ = (k : ℤ) ^ 3 * (3 * q + 1) * c := by
            have : ((r - c : ℕ) : ℤ) = (r - 2 * c : ℕ) + c := by omega
            dsimp only [M₁, M₀]; rw [this]; ring
          have hq4 : (4 : ℤ) ≤ 3 * (q : ℤ) + 1 := by omega
          have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
          have h1 : 4 * (k : ℤ) ^ 3 ≤ (k : ℤ) ^ 3 * (3 * q + 1) := by
            nlinarith only [hk3_ge_27, hq4]
          have h2 : (k : ℤ) ^ 3 * (3 * q + 1) ≤ (k : ℤ) ^ 3 * (3 * q + 1) * c := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hc1 (by positivity)
          linarith only [hdiff, h1, h2]
        have hnh0_gap : M₁ + (k : ℤ) ^ 3 * (3 * q + 1) ≤ nullHeight X ρ := by
          have hdiff : (k : ℤ) ^ 3 * (3 * q + 1) * r - M₁ =
              (k : ℤ) ^ 3 * (3 * q + 1) * c := by
            have : (r : ℤ) = (r - c : ℕ) + c := by omega
            dsimp only [M₁]; rw [this]; ring
          have hk3q : (0 : ℤ) ≤ (k : ℤ) ^ 3 * (3 * q + 1) := by positivity
          have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
          have h1 : (k : ℤ) ^ 3 * (3 * q + 1) ≤ (k : ℤ) ^ 3 * (3 * q + 1) * c := by
            nlinarith only [hk3q, hc1]
          linarith only [hnh, hdiff, h1]
        have hℓ0_lt_p2q : ℓ₀ < p ^ (2 * q) := by
          have hcard_lt : Nat.card (TreeNode n × ZMod p) + 1 < p ^ 2 := by
            rw [card_pspUniverse n p]
            have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
            have h2pos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
            have hle : 2 ^ (n + 1) - 1 ≤ p - 1 := Nat.sub_le_sub_right hp 1
            have hmul : (2 ^ (n + 1) - 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hle
            have hsq : (p - 1) * p + p = p ^ 2 := by
              calc (p - 1) * p + p = (p - 1) * p + 1 * p := by rw [one_mul]
                _ = (p - 1 + 1) * p := (add_mul _ _ _).symm
                _ = p ^ 2 := by rw [Nat.sub_add_cancel (by omega), sq]
            omega
          calc ℓ₀ < (Nat.card (TreeNode n × ZMod p) + 1) ^ q := hℓ₀
            _ ≤ (p ^ 2) ^ q := Nat.pow_le_pow_left (le_of_lt hcard_lt) q
            _ = p ^ (2 * q) := (pow_mul p 2 q).symm
        -- Define the frontier-based prefix invariant and prove `GraphMoveWins` by strong induction
        -- on the current counter `ℓ_cur`.
        let IsValidPrefix (t : ℕ) (ht : 0 < t)
            (as : Fin t → SgVertex n p ce cn) (ℓs : Fin t → ℕ)
            (ρs σs : Fin t → TreeNode n → ZMod p) : Prop :=
          as ⟨0, ht⟩ = a₀ ∧
          ℓs ⟨0, ht⟩ = ℓ₀ ∧
          Set.EqOn (ρs ⟨0, ht⟩) (extendClosure X ρ)
            (↑(X ∪ frontier (closure (treeVerts a₀))) : Set (TreeNode n)) ∧
          (∀ (i : Fin t) (hi : i.val + 1 < t),
            G_A.quotEdge (as i) (as ⟨i.val + 1, hi⟩) ∧
            0 < ℓs i ∧
            ℓs ⟨i.val + 1, hi⟩ = (ℓs i - 1) / G_A.quotInDegree (as ⟨i.val + 1, hi⟩)) ∧
          (∀ i, ConsistentOn (X ∪ frontier (closure (treeVerts (as i)))) (ρs i) ∧
            Set.EqOn (ρs i) ρ X) ∧
          (∀ i, ∀ v, σs i v =
            if v ∈ frontier (closure (treeVerts (as i))) ∧ v ∉ X ∧
              IsFreeInClass G_A X (as i) v then 0 else ρs i v) ∧
          (∀ (i : Fin t) (hi : i.val + 1 < t),
            ∀ y ∈ frontier (closure (treeVerts (as ⟨i.val + 1, hi⟩))),
              ρs ⟨i.val + 1, hi⟩ y ≠ 0 →
              ∃ x ∈ X ∪ frontier (closure (treeVerts (as i))),
                σs i x ≠ 0 ∧ height x < height y + 2 * k)
        -- Key bound: along ANY valid prefix, `M₁ + k ^ 3 - 3 * k < nullHeight (X ∪ M_i) (ρs i)`.
        have hPrefix_nh : ∀ (t : ℕ) (ht : 0 < t)
            (as : Fin t → SgVertex n p ce cn) (ℓs : Fin t → ℕ)
            (ρs σs : Fin t → TreeNode n → ZMod p),
            IsValidPrefix t ht as ℓs ρs σs →
            ∀ i : Fin t,
              M₁ + (k : ℤ) ^ 3 - 3 * k <
                nullHeight (X ∪ frontier (closure (treeVerts (as i)))) (ρs i) := by
          intro t ht as ℓs ρs σs hval
          by_contra hbad
          push Not at hbad
          have hex : ∃ idx : ℕ, ∃ hidx : idx < t,
              nullHeight (X ∪ frontier (closure (treeVerts (as ⟨idx, hidx⟩))))
                (ρs ⟨idx, hidx⟩) ≤ M₁ + (k : ℤ) ^ 3 - 3 * k := by
            obtain ⟨i, hi⟩ := hbad
            exact ⟨i.val, i.isLt, hi⟩
          let iStar := Nat.find hex
          obtain ⟨hiStar_lt, hiStar_le⟩ := Nat.find_spec hex
          have hnh0_M0 : M₁ + (k : ℤ) ^ 3 * (3 * q + 1) - k ≤
              nullHeight (X ∪ frontier (closure (treeVerts (as ⟨0, ht⟩)))) (ρs ⟨0, ht⟩) := by
            have ha0_X : treeVerts a₀ ⊆ X := fun w hw => by
              obtain ⟨j, rfl⟩ := (mem_treeVerts_iff a₀ w).mp hw
              exact hdom (a₀.1 j) (ha₀ j)
            have hsub0 : X ∪ frontier (closure (treeVerts a₀)) ⊆ closure X :=
              Finset.union_subset (subset_closure X)
                ((frontier_subset _).trans (closure_mono ha0_X))
            have h1 := nullHeight_mono_subset hsub0 hval.2.2.1
            have h2 := nullHeight_extendClosure_ge hcons
            have h3 : (X.card : ℤ) ≤ k := by exact_mod_cast (show X.card ≤ k by omega)
            rw [hval.1]
            linarith only [hnh0_gap, h1, h2, h3]
          have hiStar_pos : 0 < iStar := by
            by_contra h0
            have h0eq : iStar = 0 := by omega
            have hle' := hiStar_le
            have hfin0 : (⟨iStar, hiStar_lt⟩ : Fin t) = ⟨0, ht⟩ := Fin.ext h0eq
            rw [hfin0] at hle'
            have hq1z : (1 : ℤ) ≤ q := by exact_mod_cast hq1
            have hk3q : 3 * (k : ℤ) ^ 3 ≤ (k : ℤ) ^ 3 * (3 * q + 1) - (k : ℤ) ^ 3 := by
              nlinarith only [hk3_ge_27, hq1z]
            have hkpos : (0 : ℤ) ≤ k := by positivity
            linarith only [hnh0_M0, hle', hk3q, hk3_ge_9k, hk3_ge_27, hkpos]
          have hprev_gt : ∀ (j : ℕ) (hj : j < iStar),
              M₁ + (k : ℤ) ^ 3 - 3 * k <
                nullHeight (X ∪ frontier (closure (treeVerts (as ⟨j, lt_trans hj hiStar_lt⟩))))
                  (ρs ⟨j, lt_trans hj hiStar_lt⟩) := by
            intro j hj
            by_contra hle
            push Not at hle
            exact Nat.find_min hex hj ⟨lt_trans hj hiStar_lt, hle⟩
          have hiStar_gt : M₁ + (k : ℤ) ^ 3 - 5 * k <
              nullHeight (X ∪ frontier (closure (treeVerts (as ⟨iStar, hiStar_lt⟩))))
                (ρs ⟨iStar, hiStar_lt⟩) := by
            have hprev := hprev_gt (iStar - 1) (by omega)
            have hstep_i := hval.2.2.2.2.2.2 ⟨iStar - 1, by omega⟩ (by dsimp only; omega)
            have hnext_eq :
                (⟨(⟨iStar - 1, by omega⟩ : Fin t).val + 1, by dsimp only; omega⟩ : Fin t) =
                ⟨iStar, hiStar_lt⟩ := Fin.ext (by dsimp only; omega)
            have hσ_ge : nullHeight (X ∪ frontier (closure (treeVerts (as ⟨iStar - 1, by omega⟩))))
                (ρs ⟨iStar - 1, by omega⟩) ≤
                nullHeight (X ∪ frontier (closure (treeVerts (as ⟨iStar - 1, by omega⟩))))
                  (σs ⟨iStar - 1, by omega⟩) :=
              nullHeight_mono_support fun v _ hnz => by
                rw [hval.2.2.2.2.2.1] at hnz
                split_ifs at hnz
                · exact absurd rfl hnz
                · exact hnz
            suffices hge : M₁ + (k : ℤ) ^ 3 - 5 * k + 1 ≤
                nullHeight (X ∪ frontier (closure (treeVerts (as ⟨iStar, hiStar_lt⟩))))
                  (ρs ⟨iStar, hiStar_lt⟩) by omega
            rw [le_nullHeight_iff (by
              have := nullHeight_le_n (X ∪ frontier (closure (treeVerts (as ⟨iStar -
                1, by omega⟩))))
                (ρs ⟨iStar - 1, by omega⟩)
              omega)]
            intro v hv hnz
            rcases Finset.mem_union.mp hv with hvX | hvM
            · have hnz0 : ρs ⟨iStar - 1, by omega⟩ v ≠ 0 := by
                rw [(hval.2.2.2.2.1 ⟨iStar - 1, by omega⟩).2 hvX,
                  ← (hval.2.2.2.2.1 ⟨iStar, hiStar_lt⟩).2 hvX]
                exact hnz
              have := nullHeight_lt_height_of_mem_ne_zero
                (Finset.mem_union_left (frontier (closure (treeVerts (as ⟨iStar - 1, by omega⟩))))
                  hvX) hnz0
              omega
            · rw [← hnext_eq] at hvM hnz
              obtain ⟨x, hx, hxnz, hxlt⟩ := hstep_i v hvM hnz
              have := nullHeight_lt_height_of_mem_ne_zero hx hxnz
              omega
          -- Restrict to the prefix `0 .. iStar` of length `t' := iStar + 1`.
          let t' := iStar + 1
          let as' : Fin t' → SgVertex n p ce cn := fun j => as ⟨j.val, by omega⟩
          let ρs' : Fin t' → TreeNode n → ZMod p := fun j => ρs ⟨j.val, by omega⟩
          let σs' : Fin t' → TreeNode n → ZMod p := fun j => σs ⟨j.val, by omega⟩
          have hAll_gt : ∀ j : Fin t',
              M₁ + (k : ℤ) ^ 3 - 5 * k <
                nullHeight (X ∪ frontier (closure (treeVerts (as' j)))) (ρs' j) := by
            intro j
            by_cases hlt : j.val < iStar
            · have := hprev_gt j.val hlt; dsimp only [as', ρs']; omega
            · have hjlt := j.isLt
              dsimp only [t'] at hjlt
              have heq : (⟨j.val, by omega⟩ : Fin t) = ⟨iStar, hiStar_lt⟩ :=
                Fin.ext (by dsimp only; omega)
              simpa only [as', ρs', heq] using hiStar_gt
          have hsb : ∀ (j : Fin t') (u : TreeNode n),
              IsBoundedInClass G_A X (as' j) u → σs' j u ≠ 0 →
              StronglyBoundsAt G_A X as' j u := by
            intro j u hb hσnz j' hjj' μ hμzb hμzeroj hμcons
            let D := X ∪ frontier (closure (treeVerts (as' j))) ∪ treeVerts (as' j')
            have hDcard : D.card ≤ k := by
              have h1 : D.card ≤ X.card + (frontier (closure (treeVerts (as' j)))).card +
                  (treeVerts (as' j')).card :=
                (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
              have h2 := (card_frontier_closure_le (treeVerts (as' j))).trans (card_treeVerts_le _)
              have h3 := card_treeVerts_le (as' j')
              omega
            have hμX : Set.EqOn μ 0 X := fun v hv => by
              have hne : v ≠ u := fun h => hb.2.1 (h ▸ hv)
              exact hμzb v (Finset.mem_union_left _ hv) hne
            have huρnz : ρs' j u ≠ 0 := by
              dsimp only [σs', ρs'] at hσnz ⊢
              rw [hval.2.2.2.2.2.1] at hσnz
              split_ifs at hσnz
              · exact absurd rfl hσnz
              · exact hσnz
            have hu_ht : M₁ + (k : ℤ) ^ 3 - 5 * k + 1 < height u := by
              have := nullHeight_lt_height_of_mem_ne_zero (Finset.mem_union_right X hb.1) huρnz
              have := hAll_gt j
              omega
            have hDnh : M₀ + 6 * k ≤ nullHeight D μ := by
              rw [le_nullHeight_iff (by
                have hle_n := nullHeight_le_n (X ∪ frontier (closure (treeVerts (as' j)))) (ρs' j)
                have hgt_j := hAll_gt j
                have hkz : (0 : ℤ) ≤ k := by positivity
                linarith only [hle_n, hgt_j, hM1_M0_gap, hk3_ge_9k, hkz])]
              intro v hv hvnz
              have hvu : v = u := by
                by_contra hne
                rcases Finset.mem_union.mp hv with hv1 | hv2
                · exact hvnz (hμzb v hv1 hne)
                · exact hvnz (hμzeroj v hv2)
              subst hvu
              have hkz : (0 : ℤ) ≤ k := by positivity
              linarith only [hu_ht, hM1_M0_gap, hk3_ge_9k, hkz]
            exact hRung2 false false D μ (Finset.subset_union_left.trans Finset.subset_union_left)
              hDcard hμcons hμX hDnh
          have hdrop : (k : ℤ) ^ 3 * (3 * q) ≤
              nullHeight (X ∪ frontier (closure (treeVerts (as' ⟨0, Nat.succ_pos iStar⟩))))
                (ρs' ⟨0, Nat.succ_pos iStar⟩) -
              nullHeight (X ∪ frontier (closure (treeVerts (as' ⟨t' - 1, Nat.sub_lt
                (Nat.succ_pos iStar) Nat.one_pos⟩))))
                (ρs' ⟨t' - 1, Nat.sub_lt (Nat.succ_pos iStar) Nat.one_pos⟩) := by
            have hlast_eq : (⟨t' - 1, Nat.sub_lt (Nat.succ_pos iStar) Nat.one_pos⟩ : Fin t') =
                ⟨iStar, Nat.lt_succ_self iStar⟩ := Fin.ext (by simp [t'])
            rw [hlast_eq]
            have h0_eq : nullHeight (X ∪ frontier (closure (treeVerts (as' ⟨0,
              Nat.succ_pos iStar⟩))))
                (ρs' ⟨0, Nat.succ_pos iStar⟩) =
                nullHeight (X ∪ frontier (closure (treeVerts (as ⟨0, ht⟩)))) (ρs ⟨0, ht⟩) := rfl
            have hl_eq : nullHeight (X ∪ frontier (closure (treeVerts (as' ⟨iStar,
              Nat.lt_succ_self iStar⟩))))
                (ρs' ⟨iStar, Nat.lt_succ_self iStar⟩) =
                nullHeight (X ∪ frontier (closure (treeVerts (as ⟨iStar, hiStar_lt⟩))))
                  (ρs ⟨iStar, hiStar_lt⟩) := rfl
            rw [h0_eq, hl_eq]
            have hkpos : (0 : ℤ) ≤ k := by positivity
            linarith only [hnh0_M0, hiStar_le, hkpos]
          have hA_card := card_high_inDegree_ge_of_nullHeight_drop (k := k) (hk := by omega)
            (hbound := hX2ce) (ht := Nat.succ_pos iStar) as'
            (fun j hj => (hval.2.2.2.1 ⟨j.val, by omega⟩ (by dsimp only; omega)).1)
            ρs' σs'
            (fun j v hv => by
              dsimp only [ρs']
              rw [(hval.2.2.2.2.1 ⟨j.val, by omega⟩).2 hv, (hval.2.2.2.2.1 ⟨0, ht⟩).2 hv])
            (fun j v hv => by
              dsimp only [σs', ρs']
              rw [hval.2.2.2.2.2.1]; simp [Finset.mem_coe.mp hv])
            (fun j u huM hunotX => by
              refine ⟨fun hfree => ?_, fun hbd => ?_⟩
              · dsimp only [σs', ρs', as'] at huM hfree ⊢
                rw [hval.2.2.2.2.2.1]; simp [huM, hunotX, hfree]
              · dsimp only [σs', ρs', as'] at hbd ⊢
                rw [hval.2.2.2.2.2.1]; simp [hbd.2.2])
            (fun j hj y hy hynz => hval.2.2.2.2.2.2 ⟨j.val, by omega⟩ (by dsimp only; omega)
              y hy hynz)
            hsb (3 * q) (by push_cast; exact hdrop)
          -- Compare `A'` with `{i ≤ iStar - 1 | 0 < i ∧ p ≤ deg i}` and contradict `0 < ℓs (iStar -
          -- 1)`.
          let A_all := Finset.univ.filter (fun j : Fin t' => 0 < j.val ∧
            p ≤ G_A.quotInDegree (as' j))
          let A_prev := Finset.univ.filter (fun j : Fin t =>
            0 < j.val ∧ j.val ≤ iStar - 1 ∧ p ≤ G_A.quotInDegree (as j))
          have hA_prev_card : 2 * q ≤ A_prev.card := by
            let emb : Fin t' ↪ Fin t := ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h =>
              Fin.ext (by simpa using congrArg Fin.val h)⟩
            have hsub : (A_all.erase ⟨iStar, Nat.lt_succ_self iStar⟩).map emb ⊆ A_prev := by
              intro x hx
              obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
              have hne : j ≠ ⟨iStar, Nat.lt_succ_self iStar⟩ := (Finset.mem_erase.mp hj).1
              have hjA := Finset.mem_filter.mp (Finset.mem_erase.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA.2.1, ?_, hjA.2.2⟩
              have hjne : j.val ≠ iStar := fun h => hne (Fin.ext h)
              have hjlt := j.isLt
              dsimp only [t'] at hjlt
              change j.val ≤ iStar - 1
              omega
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_map] at h1
            have h2 : A_all.card - 1 ≤ (A_all.erase ⟨iStar, Nat.lt_succ_self iStar⟩).card :=
              Finset.pred_card_le_card_erase
            change 3 * q ≤ A_all.card at hA_card
            omega
          have hℓ_prev_le := counter_decay_le (p := p) (Fact.out : p.Prime).one_le
            (fun j => G_A.quotInDegree (as j)) ℓs
            (fun j hj => (hval.2.2.2.1 j hj).2.2) (iStar - 1) (by omega)
          have hℓ_prev_pos : 0 < ℓs ⟨iStar - 1, by omega⟩ :=
            (hval.2.2.2.1 ⟨iStar - 1, by omega⟩ (by dsimp only; omega)).2.1
          have hpow_le : p ^ (2 * q) ≤ p ^ A_prev.card :=
            Nat.pow_le_pow_right (Fact.out : p.Prime).pos hA_prev_card
          have hℓ_zero : ℓs ⟨iStar - 1, by omega⟩ = 0 := by
            have hdiv0 : ℓ₀ / p ^ A_prev.card = 0 :=
              Nat.div_eq_of_lt (lt_of_lt_of_le hℓ0_lt_p2q hpow_le)
            change ℓs ⟨iStar - 1, by omega⟩ ≤ ℓs ⟨0, ht⟩ / p ^ A_prev.card at hℓ_prev_le
            rw [hval.2.1] at hℓ_prev_le
            omega
          omega
        -- Now prove `GraphMoveWins` for any valid prefix by strong induction on `ℓ_cur`.
        have hGM : ∀ (ℓ_cur : ℕ) (t : ℕ) (ht : 0 < t)
            (as : Fin t → SgVertex n p ce cn) (ℓs : Fin t → ℕ)
            (ρs σs : Fin t → TreeNode n → ZMod p)
            (hlast_dom : Finset (TreeNode n × ZMod p)),
            IsValidPrefix t ht as ℓs ρs σs →
            ℓs ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ = ℓ_cur →
            GraphMoveWins G_A G_B f (LrecGameWins sA sB q (r - c)) ℓ_cur
              (as ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩)
              (offsetPartialInj hlast_dom
                (extendClosure
                  (X ∪ frontier (closure (treeVerts (as ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩))))
                  (ρs ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩))) := by
          intro ℓ_cur
          induction ℓ_cur using Nat.strong_induction_on with
          | ind ℓ_cur ihℓ =>
            intro t ht as ℓs ρs σs hlast_dom hval hℓ_eq
            let last : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩
            let M_last := frontier (closure (treeVerts (as last)))
            have hM_last_card : M_last.card ≤ ce :=
              (card_frontier_closure_le (treeVerts (as last))).trans (card_treeVerts_le _)
            have hXM_card : (X ∪ M_last).card ≤ k := by
              have := Finset.card_union_le X M_last
              omega
            have hnh_last : M₁ + (k : ℤ) ^ 3 - 3 * k < nullHeight (X ∪ M_last) (ρs last) :=
              hPrefix_nh t ht as ℓs ρs σs hval last
            have hk3_6k : 6 * (k : ℤ) ≤ (k : ℤ) ^ 3 - 3 * k := by
              linarith only [hk3_ge_9k]
            have hnh_last_6k : M₁ + 6 * k < nullHeight (X ∪ M_last) (ρs last) := by
              linarith only [hnh_last, hk3_6k]
            have hcons_last := (hval.2.2.2.2.1 last).1
            have hρX_last := (hval.2.2.2.2.1 last).2
            -- Apply `zero_free_nodes_props` to get consistency & `G_A`-equivalence of `σs last`.
            have hfree_props := zero_free_nodes_props (G := G_A) (β := X) (a := as last)
              (ρ := ρs last) hcons_last fun u huM hunotX huF => by
                let μ : TreeNode n → ZMod p := fun v => if v = u then -(ρs last u) else 0
                have hμcons : ConsistentOn (X ∪ M_last) μ := by
                  have hzb : IsZeroBar (X ∪ M_last) μ u := fun x _ hne => by simp [μ, hne]
                  exact (huF.2.2 μ hzb).1
                have hμX : Set.EqOn (extendClosure (X ∪ M_last) μ) 0 X := fun v hv => by
                  rw [extendClosure_eqOn hμcons (Finset.mem_union_left _ hv)]
                  have hne : v ≠ u := fun h => hunotX (h ▸ hv)
                  simp [μ, hne]
                have hμnh : M₀ + 3 * k ≤
                    nullHeight (closure (X ∪ M_last)) (extendClosure (X ∪ M_last) μ) := by
                  have h1 := nullHeight_extendClosure_ge hμcons
                  have h2 : nullHeight (X ∪ M_last) (ρs last) ≤ nullHeight (X ∪ M_last) μ :=
                    nullHeight_mono_support fun v _ hnz => by
                      by_cases hvu : v = u
                      · subst hvu; simpa [μ] using hnz
                      · simp [μ, hvu] at hnz
                  have hcard_XM : ((X ∪ M_last).card : ℤ) ≤ k := by exact_mod_cast hXM_card
                  have hkz : (0 : ℤ) ≤ k := by positivity
                  linarith only [h1, h2, hnh_last_6k, hM1_M0_gap, hcard_XM, hk3_ge_9k, hkz]
                exact hRung1 false false (closure (X ∪ M_last)) (extendClosure (X ∪ M_last) μ)
                  (Finset.subset_union_left.trans (subset_closure _))
                  (extendClosure_consistentOn hμcons) hμX hμnh
            have hσ_eq_fn : σs last =
                fun v => if v ∈ M_last ∧ v ∉ X ∧ IsFreeInClass G_A X (as last) v
                  then 0 else ρs last v := funext (hval.2.2.2.2.2.1 last)
            have hσ_cons : ConsistentOn (X ∪ M_last) (σs last) := hσ_eq_fn ▸ hfree_props.1
            have hσ_X : Set.EqOn (σs last) ρ X := (hσ_eq_fn ▸ hfree_props.2.1).trans hρX_last
            have hσ_nh : M₁ + 6 * k < nullHeight (X ∪ M_last) (σs last) :=
              lt_of_lt_of_le hnh_last_6k (hσ_eq_fn ▸ hfree_props.2.2.1)
            have hσ_eqv_A : G_A.equivRel
                (applyOffset (extendClosure (X ∪ M_last) (σs last) -
                  extendClosure (X ∪ M_last) (ρs last)) (as last)) (as last) :=
              hσ_eq_fn ▸ hfree_props.2.2.2
            -- Deduce `G_B.equivRel (applyOffset σbar (as last)) (applyOffset ρbar (as last))`.
            let ρbar := extendClosure (X ∪ M_last) (ρs last)
            let σbar := extendClosure (X ∪ M_last) (σs last)
            have hρbar_iso : IsQuotPartialIso G_A G_B (closure (X ∪ M_last)) ρbar := by
              refine hRung1 false true (closure (X ∪ M_last)) ρbar
                (Finset.subset_union_left.trans (subset_closure _))
                (extendClosure_consistentOn hcons_last)
                (fun v hv => by
                  dsimp only [ρbar, BaseOff]
                  rw [extendClosure_eqOn hcons_last (Finset.mem_union_left _ hv),
                    hρX_last hv]) ?_
              have h1 := nullHeight_extendClosure_ge hcons_last
              have hXM_z : ((X ∪ M_last).card : ℤ) ≤ k := by exact_mod_cast hXM_card
              have hkz : (0 : ℤ) ≤ k := by positivity
              linarith only [h1, hnh_last_6k, hM1_M0_gap, hXM_z, hk3_ge_9k, hkz]
            have ha_sub_cl : treeVerts (as last) ⊆ closure (X ∪ M_last) := by
              calc treeVerts (as last) ⊆ closure (treeVerts (as last)) := subset_closure _
                _ = closure M_last := (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
                _ ⊆ closure (X ∪ M_last) := closure_mono Finset.subset_union_right
            have hσbar_eqv_B : G_B.equivRel (applyOffset σbar (as last))
                (applyOffset ρbar (as last)) := by
              have h := (hρbar_iso (applyOffset (σbar - ρbar) (as last)) (as last)
                (by rwa [treeVerts_applyOffset]) ha_sub_cl).2.mp hσ_eqv_A
              rw [← applyOffset_add] at h
              have hsum : ρbar + (σbar - ρbar) = σbar := by ext v; simp
              rwa [hsum] at h
            -- Build the family `k_map Y` using 1-step extenders from `(X ∪ M_last, σs last)` to
            -- `M_Y := frontier (closure (Y.image Prod.fst))`.
            let η_of (Z : Finset (TreeNode n)) : TreeNode n → ZMod p :=
              let MZ := frontier (closure Z)
              if h : MZ.card ≤ ce then (hExt1 (X ∪ M_last) (σs last) hσ_cons MZ h).choose
              else σs last
            let ηbar_of (Z : Finset (TreeNode n)) : TreeNode n → ZMod p :=
              extendClosure (X ∪ M_last ∪ frontier (closure Z)) (η_of Z)
            let k_map (Y : Finset (TreeNode n × ZMod p)) : PartialInj (TreeNode n × ZMod p) :=
              offsetPartialInj (dom ∪ Y) (ηbar_of (Y.image Prod.fst))
            -- Helper properties of `η_of Z` and `ηbar_of Z` for `Z.card ≤ ce`.
            have hη_props : ∀ Z : Finset (TreeNode n), Z.card ≤ ce →
                let MZ := frontier (closure Z)
                let WZ := X ∪ M_last ∪ MZ
                Set.EqOn (η_of Z) (σs last) (↑(X ∪ M_last) : Set (TreeNode n)) ∧
                ConsistentOn WZ (η_of Z) ∧
                M₁ + 4 * k < nullHeight WZ (η_of Z) ∧
                M₁ + 3 * k < nullHeight (closure WZ) (ηbar_of Z) ∧
                (∀ y ∈ MZ, η_of Z y ≠ 0 →
                  ∃ x ∈ X ∪ M_last, σs last x ≠ 0 ∧ height x < height y + 2 * k) := by
              intro Z hZ
              let MZ := frontier (closure Z)
              have hMZ : MZ.card ≤ ce := (card_frontier_closure_le Z).trans hZ
              have hspec := (hExt1 (X ∪ M_last) (σs last) hσ_cons MZ hMZ).choose_spec
              have hηeq : η_of Z = (hExt1 (X ∪ M_last) (σs last) hσ_cons MZ hMZ).choose := by
                simp [η_of, MZ, hMZ]
              have hXM_ce : (X ∪ M_last).card + ce ≤ k := by
                have := Finset.card_union_le X M_last
                omega
              have hnh_WZ : M₁ + 4 * k < nullHeight (X ∪ M_last ∪ MZ) (η_of Z) := by
                have hXM_ce_z : ((X ∪ M_last).card : ℤ) + (ce : ℤ) ≤ k := by
                  exact_mod_cast hXM_ce
                rw [hηeq]; linarith only [hσ_nh, hspec.2.2.1, hXM_ce_z]
              have hnh_cl : M₁ + 3 * k <
                  nullHeight (closure (X ∪ M_last ∪ MZ)) (ηbar_of Z) := by
                have h1 := nullHeight_extendClosure_ge (hηeq ▸ hspec.2.1)
                have hWZ_card : ((X ∪ M_last ∪ MZ).card : ℤ) ≤ k := by
                  have := Finset.card_union_le (X ∪ M_last) MZ
                  exact_mod_cast (show (X ∪ M_last ∪ MZ).card ≤ k by omega)
                change M₁ + 3 * k < nullHeight (closure (X ∪ M_last ∪ MZ))
                  (extendClosure (X ∪ M_last ∪ MZ) (η_of Z))
                linarith only [hnh_WZ, h1, hWZ_card]
              refine ⟨hηeq ▸ hspec.1, hηeq ▸ hspec.2.1, hnh_WZ, hnh_cl, fun y hy hynz => ?_⟩
              obtain ⟨x, hx, hxnz, hxlt⟩ := hspec.2.2.2 y hy (hηeq ▸ hynz)
              exact ⟨x, hx, hxnz, by omega⟩
            have hηbar_eq_σbar : ∀ Z : Finset (TreeNode n), Z.card ≤ ce →
                Set.EqOn (ηbar_of Z) σbar (closure (X ∪ M_last)) := by
              intro Z hZ
              obtain ⟨heq, hcons_Z, _, _, _⟩ := hη_props Z hZ
              have hsub_cl : closure (X ∪ M_last) ⊆ closure (X ∪ M_last ∪ frontier (closure Z)) :=
                closure_mono Finset.subset_union_left
              refine eqOn_closure_of_isClosedConsistent
                (fun v hv hvcl h0 h1 => extendClosure_isClosedConsistent hcons_Z v hv
                  (hsub_cl hvcl) (hsub_cl h0) (hsub_cl h1))
                (extendClosure_isClosedConsistent hσ_cons) fun v hv => ?_
              dsimp only [ηbar_of, σbar]
              rw [extendClosure_eqOn hcons_Z (Finset.mem_union_left _ hv),
                extendClosure_eqOn hσ_cons hv, heq hv]
            have hηbar_iso : ∀ Z : Finset (TreeNode n), Z.card ≤ ce →
                IsQuotPartialIso G_A G_B (closure (X ∪ M_last ∪ frontier (closure Z)))
                  (ηbar_of Z) := by
              intro Z hZ
              obtain ⟨heq, hcons_Z, _, hnh_cl, _⟩ := hη_props Z hZ
              refine hRung1 false true _ (ηbar_of Z)
                ((Finset.subset_union_left.trans Finset.subset_union_left).trans (subset_closure _))
                (extendClosure_consistentOn hcons_Z)
                (fun v hv => by
                  dsimp only [ηbar_of, BaseOff]
                  rw [extendClosure_eqOn hcons_Z (Finset.mem_union_left _
                    (Finset.mem_union_left _ hv)), heq (Finset.mem_union_left _ hv), hσ_X hv]) ?_
              have hkz : (0 : ℤ) ≤ k := by positivity
              linarith only [hnh_cl, hM1_M0_gap, hk3_ge_9k, hkz]
            have hcommon_1 : ∀ Y : Finset (TreeNode n × ZMod p), Y.card ≤ ce →
                f.Extends (k_map Y) ∧ Y ⊆ (k_map Y).dom := by
              intro Y hY
              have hVY : (Y.image Prod.fst).card ≤ ce := Finset.card_image_le.trans hY
              obtain ⟨heq, hcons_Z, _, _, _⟩ := hη_props (Y.image Prod.fst) hVY
              refine ⟨⟨Finset.subset_union_left, fun x hx => ?_⟩, Finset.subset_union_right⟩
              change (x.1, x.2 + ηbar_of (Y.image Prod.fst) x.1) = (x.1, x.2 + ρ x.1)
              have hxX := hdom x hx
              dsimp only [ηbar_of]
              rw [extendClosure_eqOn hcons_Z (Finset.mem_union_left _
                (Finset.mem_union_left _ hxX)), heq (Finset.mem_union_left _ hxX), hσ_X hxX]
            have hcommon_2 : Function.Bijective (fun v : SgVertex n p ce cn =>
                (k_map (PartialInj.tupleSet v)).applyTuple v) := by
              refine Finite.injective_iff_bijective.mp fun u v heq => ?_
              have htr : treeVerts u = treeVerts v := by
                have := congrArg treeVerts heq
                simpa only [k_map, applyOffset_eq_offsetPartialInj_applyTuple,
                  treeVerts_applyOffset] using this
              simp only [k_map, applyOffset_eq_offsetPartialInj_applyTuple] at heq
              rw [image_fst_tupleSet_eq_treeVerts, image_fst_tupleSet_eq_treeVerts, htr] at heq
              exact applyOffset_injective _ heq
            have hcommon_3 : ∀ u : SgVertex n p ce cn,
                G_B.equivRel ((k_map (PartialInj.tupleSet u)).applyTuple u)
                  ((offsetPartialInj hlast_dom ρbar).applyTuple (as last)) ↔
                G_A.equivRel u (as last) := by
              intro u
              have hcu : (treeVerts u).card ≤ ce := card_treeVerts_le u
              have hu_cl : treeVerts u ⊆ closure (X ∪ M_last ∪ frontier (closure (treeVerts u)))
                := by
                calc treeVerts u ⊆ closure (treeVerts u) := subset_closure _
                  _ = closure (frontier (closure (treeVerts u))) :=
                      (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
                  _ ⊆ closure (X ∪ M_last ∪ frontier (closure (treeVerts u))) :=
                      closure_mono Finset.subset_union_right
              have ha_cl : treeVerts (as last) ⊆
                  closure (X ∪ M_last ∪ frontier (closure (treeVerts u))) :=
                ha_sub_cl.trans (closure_mono Finset.subset_union_left)
              simp only [k_map, applyOffset_eq_offsetPartialInj_applyTuple]
              rw [image_fst_tupleSet_eq_treeVerts]
              have h1 := (hηbar_iso (treeVerts u) hcu u (as last) hu_cl ha_cl).2.symm
              rw [applyOffset_congr ((hηbar_eq_σbar (treeVerts u) hcu).mono ha_sub_cl)
                Finset.Subset.rfl] at h1
              exact (Iff.intro
                (fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hσbar_eqv_B))
                (fun h => Relation.EqvGen.trans _ _ _ h hσbar_eqv_B)).trans h1
            have hcommon_4 : ∀ u : SgVertex n p ce cn, G_A.equivRel u (as last) →
                LrecGameWins sA sB q (r - c) (k_map (PartialInj.tupleSet u)) := by
              intro u _
              have hcu : (treeVerts u).card ≤ ce := card_treeVerts_le u
              obtain ⟨heq, hcons_Z, _, hnh_cl, _⟩ := hη_props (treeVerts u) hcu
              have hXu_cl : X ∪ treeVerts u ⊆
                  closure (X ∪ M_last ∪ frontier (closure (treeVerts u))) :=
                Finset.union_subset
                  ((Finset.subset_union_left.trans Finset.subset_union_left).trans
                    (subset_closure _))
                  (calc treeVerts u ⊆ closure (treeVerts u) := subset_closure _
                    _ = closure (frontier (closure (treeVerts u))) :=
                        (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
                    _ ⊆ closure (X ∪ M_last ∪ frontier (closure (treeVerts u))) :=
                        closure_mono Finset.subset_union_right)
              have hXu_card : (X ∪ treeVerts u).card + (r - c) ≤ k := by
                have := Finset.card_union_le X (treeVerts u); omega
              simp only [k_map]
              rw [image_fst_tupleSet_eq_treeVerts]
              exact ih (r - c) (by omega) t₁ t₂ (X ∪ treeVerts u) (dom ∪ PartialInj.tupleSet u)
                (ηbar_of (treeVerts u)) (Finset.mem_union_left _ hrootX) hXu_card
                (Finset.mem_union_left _ hroot_dom)
                (fun x hx => by
                  rcases Finset.mem_union.mp hx with hx1 | hx2
                  · exact Finset.mem_union_left _ (hdom x hx1)
                  · obtain ⟨i, rfl⟩ := (PartialInj.mem_tupleSet_iff u x).mp hx2
                    exact Finset.mem_union_right _ (mem_treeVerts u i))
                (consistentOn_subset hXu_cl (extendClosure_consistentOn hcons_Z))
                (by
                  dsimp only [ηbar_of]
                  rw [extendClosure_eqOn hcons_Z (Finset.mem_union_left _
                    (Finset.mem_union_left _ hrootX)),
                    heq (Finset.mem_union_left _ hrootX), hσ_X hrootX, hroot_val])
                (le_trans (by omega) (le_trans (le_of_lt hnh_cl)
                  (nullHeight_mono_subset hXu_cl (Set.eqOn_refl _ _))))
            cases ℓ_cur with
            | zero =>
              rw [graphMoveWins_zero]
              exact ⟨k_map, hcommon_1, hcommon_2, hcommon_3, hcommon_4⟩
            | succ ℓ' =>
              rw [graphMoveWins_succ]
              refine ⟨k_map, hcommon_1, hcommon_2, hcommon_3, hcommon_4, ?_, ?_, ?_, ?_⟩
              · -- (a) Edge preservation.
                intro v
                have hcv : (treeVerts v).card ≤ ce := card_treeVerts_le v
                have hv_cl : treeVerts v ⊆
                    closure (X ∪ M_last ∪ frontier (closure (treeVerts v))) := by
                  calc treeVerts v ⊆ closure (treeVerts v) := subset_closure _
                    _ = closure (frontier (closure (treeVerts v))) :=
                        (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
                    _ ⊆ closure (X ∪ M_last ∪ frontier (closure (treeVerts v))) :=
                        closure_mono Finset.subset_union_right
                have ha_cl : treeVerts (as last) ⊆
                    closure (X ∪ M_last ∪ frontier (closure (treeVerts v))) :=
                  ha_sub_cl.trans (closure_mono Finset.subset_union_left)
                simp only [k_map, applyOffset_eq_offsetPartialInj_applyTuple]
                rw [image_fst_tupleSet_eq_treeVerts]
                have h1 := (hηbar_iso (treeVerts v) hcv (as last) v ha_cl hv_cl).1.symm
                rw [applyOffset_congr ((hηbar_eq_σbar (treeVerts v) hcv).mono ha_sub_cl)
                  Finset.Subset.rfl] at h1
                exact ((G_B.quotEdge_congr hσbar_eqv_B (Relation.EqvGen.refl _)).symm).trans h1
              · -- (b) Quotient in-degree preservation.
                intro v
                have hcv : (treeVerts v).card ≤ ce := card_treeVerts_le v
                obtain ⟨heq, hcons_Z, _, hnh_cl, _⟩ := hη_props (treeVerts v) hcv
                have hXv_cl : X ∪ treeVerts v ⊆
                    closure (X ∪ M_last ∪ frontier (closure (treeVerts v))) :=
                  Finset.union_subset
                    ((Finset.subset_union_left.trans Finset.subset_union_left).trans
                      (subset_closure _))
                    (calc treeVerts v ⊆ closure (treeVerts v) := subset_closure _
                      _ = closure (frontier (closure (treeVerts v))) :=
                          (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
                      _ ⊆ closure (X ∪ M_last ∪ frontier (closure (treeVerts v))) :=
                          closure_mono Finset.subset_union_right)
                have hXv_card : (X ∪ treeVerts v).card ≤ k := by
                  have := Finset.card_union_le X (treeVerts v); omega
                simp only [k_map, applyOffset_eq_offsetPartialInj_applyTuple]
                rw [image_fst_tupleSet_eq_treeVerts]
                refine hRung4 false true (X ∪ treeVerts v) (ηbar_of (treeVerts v))
                  Finset.subset_union_left hXv_card
                  (consistentOn_subset hXv_cl (extendClosure_consistentOn hcons_Z))
                  (fun w hw => by
                    dsimp only [ηbar_of, BaseOff]
                    rw [extendClosure_eqOn hcons_Z (Finset.mem_union_left _
                      (Finset.mem_union_left _ hw)), heq (Finset.mem_union_left _ hw), hσ_X hw])
                  ?_ v Finset.subset_union_right
                have hnh_Xv := nullHeight_mono_subset hXv_cl
                  (Set.eqOn_refl (ηbar_of (treeVerts v)) _)
                have hkz : (0 : ℤ) ≤ k := by positivity
                linarith only [hnh_cl, hnh_Xv, hM1_M0_gap, hk3_ge_9k, hkz]
              · -- (d) Equivalence-class cardinality preservation.
                intro v
                have hcv : (treeVerts v).card ≤ ce := card_treeVerts_le v
                obtain ⟨heq, hcons_Z, _, hnh_cl, _⟩ := hη_props (treeVerts v) hcv
                have hXv_cl : X ∪ treeVerts v ⊆
                    closure (X ∪ M_last ∪ frontier (closure (treeVerts v))) :=
                  Finset.union_subset
                    ((Finset.subset_union_left.trans Finset.subset_union_left).trans
                      (subset_closure _))
                    (calc treeVerts v ⊆ closure (treeVerts v) := subset_closure _
                      _ = closure (frontier (closure (treeVerts v))) :=
                          (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
                      _ ⊆ closure (X ∪ M_last ∪ frontier (closure (treeVerts v))) :=
                          closure_mono Finset.subset_union_right)
                have hXv_card : (X ∪ treeVerts v).card ≤ k := by
                  have := Finset.card_union_le X (treeVerts v); omega
                simp only [k_map, applyOffset_eq_offsetPartialInj_applyTuple]
                rw [image_fst_tupleSet_eq_treeVerts]
                refine hRung3 false true (X ∪ treeVerts v) (ηbar_of (treeVerts v))
                  Finset.subset_union_left hXv_card
                  (consistentOn_subset hXv_cl (extendClosure_consistentOn hcons_Z))
                  (fun w hw => by
                    dsimp only [ηbar_of, BaseOff]
                    rw [extendClosure_eqOn hcons_Z (Finset.mem_union_left _
                      (Finset.mem_union_left _ hw)), heq (Finset.mem_union_left _ hw), hσ_X hw])
                  ?_ v Finset.subset_union_right
                have hnh_Xv := nullHeight_mono_subset hXv_cl
                  (Set.eqOn_refl (ηbar_of (treeVerts v)) _)
                have hkz : (0 : ℤ) ≤ k := by positivity
                linarith only [hnh_cl, hnh_Xv, hM1_M0_gap, hk3_ge_9k, hkz]
              · -- Step to `a'` with `G_A.quotEdge (as last) a'`.
                intro a' ha'
                have hca' : (treeVerts a').card ≤ ce := card_treeVerts_le a'
                obtain ⟨heq_a', hcons_a', _, _, hstep_a'⟩ := hη_props (treeVerts a') hca'
                let M_a' := frontier (closure (treeVerts a'))
                let ρ_new := η_of (treeVerts a')
                let σ_new : TreeNode n → ZMod p := fun v =>
                  if v ∈ M_a' ∧ v ∉ X ∧ IsFreeInClass G_A X a' v then 0 else ρ_new v
                let as_next : Fin (t + 1) → SgVertex n p ce cn :=
                  Fin.snoc as a'
                let ℓs_next : Fin (t + 1) → ℕ :=
                  Fin.snoc ℓs (ℓ' / G_A.quotInDegree a')
                let ρs_next : Fin (t + 1) → TreeNode n → ZMod p :=
                  Fin.snoc ρs ρ_new
                let σs_next : Fin (t + 1) → TreeNode n → ZMod p :=
                  Fin.snoc σs σ_new
                have hval_next : IsValidPrefix (t + 1) (Nat.succ_pos t) as_next ℓs_next
                    ρs_next σs_next := by
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · have : (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) = (⟨0, ht⟩ : Fin t).castSucc :=
                      Fin.ext rfl
                    rw [this]; dsimp only [as_next]; rw [Fin.snoc_castSucc]; exact hval.1
                  · have : (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) = (⟨0, ht⟩ : Fin t).castSucc :=
                      Fin.ext rfl
                    rw [this]; dsimp only [ℓs_next]; rw [Fin.snoc_castSucc]; exact hval.2.1
                  · have : (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) = (⟨0, ht⟩ : Fin t).castSucc :=
                      Fin.ext rfl
                    rw [this]; dsimp only [ρs_next]; rw [Fin.snoc_castSucc]; exact hval.2.2.1
                  · intro i hi
                    by_cases hlt : i.val + 1 < t
                    · have ha1 : as_next i = as ⟨i.val, by omega⟩ := by
                        calc as_next i = as_next (⟨i.val, by omega⟩ : Fin t).castSucc :=
                              congrArg as_next (Fin.ext rfl)
                          _ = as ⟨i.val, by omega⟩ := by
                              dsimp only [as_next]; rw [Fin.snoc_castSucc]
                      have ha2 : as_next ⟨i.val + 1, hi⟩ = as ⟨i.val + 1, hlt⟩ := by
                        calc as_next ⟨i.val + 1, hi⟩ =
                              as_next (⟨i.val + 1, hlt⟩ : Fin t).castSucc :=
                              congrArg as_next (Fin.ext rfl)
                          _ = as ⟨i.val + 1, hlt⟩ := by
                              dsimp only [as_next]; rw [Fin.snoc_castSucc]
                      have hℓ1 : ℓs_next i = ℓs ⟨i.val, by omega⟩ := by
                        calc ℓs_next i = ℓs_next (⟨i.val, by omega⟩ : Fin t).castSucc :=
                              congrArg ℓs_next (Fin.ext rfl)
                          _ = ℓs ⟨i.val, by omega⟩ := by
                              dsimp only [ℓs_next]; rw [Fin.snoc_castSucc]
                      have hℓ2 : ℓs_next ⟨i.val + 1, hi⟩ = ℓs ⟨i.val + 1, hlt⟩ := by
                        calc ℓs_next ⟨i.val + 1, hi⟩ =
                              ℓs_next (⟨i.val + 1, hlt⟩ : Fin t).castSucc :=
                              congrArg ℓs_next (Fin.ext rfl)
                          _ = ℓs ⟨i.val + 1, hlt⟩ := by
                              dsimp only [ℓs_next]; rw [Fin.snoc_castSucc]
                      rw [ha1, ha2, hℓ1, hℓ2]
                      exact hval.2.2.2.1 ⟨i.val, by omega⟩ hlt
                    · have hi1 : i = last.castSucc :=
                        Fin.ext (by simp only [Fin.val_castSucc, last]; omega)
                      have hi2 : (⟨i.val + 1, hi⟩ : Fin (t + 1)) = Fin.last t :=
                        Fin.ext (by simp only [Fin.val_last]; omega)
                      rw [hi2, hi1]
                      simp only [as_next, ℓs_next, Fin.snoc_castSucc, Fin.snoc_last]
                      change G_A.quotEdge (as last) a' ∧ 0 < ℓs last ∧
                        ℓ' / G_A.quotInDegree a' = (ℓs last - 1) / G_A.quotInDegree a'
                      have hℓ_last : ℓs last = ℓ' + 1 := hℓ_eq
                      rw [hℓ_last]
                      exact ⟨ha', Nat.succ_pos ℓ', rfl⟩
                  · intro i
                    refine Fin.lastCases ?_ (fun j => ?_) i
                    · simp only [as_next, ρs_next, Fin.snoc_last]
                      have hsub_XM' : X ∪ M_a' ⊆ X ∪ M_last ∪ M_a' :=
                        Finset.union_subset_union_left Finset.subset_union_left
                      exact ⟨consistentOn_subset hsub_XM' hcons_a',
                        (heq_a'.mono Finset.subset_union_left).trans hσ_X⟩
                    · simp only [as_next, ρs_next, Fin.snoc_castSucc]
                      exact hval.2.2.2.2.1 j
                  · intro i v
                    refine Fin.lastCases ?_ (fun j => ?_) i
                    · simp only [as_next, ρs_next, σs_next, Fin.snoc_last]; rfl
                    · simp only [as_next, ρs_next, σs_next, Fin.snoc_castSucc]
                      exact hval.2.2.2.2.2.1 j v
                  · intro i hi y hy hynz
                    by_cases hlt : i.val + 1 < t
                    · have hi1 : i = (⟨i.val, by omega⟩ : Fin t).castSucc := Fin.ext rfl
                      have hi2 : (⟨i.val + 1, hi⟩ : Fin (t + 1)) =
                          (⟨i.val + 1, hlt⟩ : Fin t).castSucc := Fin.ext rfl
                      rw [hi2] at hy hynz
                      rw [hi1]
                      simp only [as_next, ρs_next, σs_next, Fin.snoc_castSucc] at hy hynz ⊢
                      exact hval.2.2.2.2.2.2 ⟨i.val, by omega⟩ hlt y hy hynz
                    · have hi1 : i = last.castSucc :=
                        Fin.ext (by simp only [Fin.val_castSucc, last]; omega)
                      have hi2 : (⟨i.val + 1, hi⟩ : Fin (t + 1)) = Fin.last t :=
                        Fin.ext (by simp only [Fin.val_last]; omega)
                      rw [hi2] at hy hynz
                      rw [hi1]
                      simp only [as_next, ρs_next, σs_next, Fin.snoc_castSucc, Fin.snoc_last]
                        at hy hynz ⊢
                      exact hstep_a' y hy hynz
                have hrec := ihℓ (ℓ' / G_A.quotInDegree a')
                  (Nat.lt_succ_of_le (Nat.div_le_self _ _)) (t + 1) (Nat.succ_pos t)
                  as_next ℓs_next ρs_next σs_next (dom ∪ PartialInj.tupleSet a') hval_next
                  (by
                    have hfl : (⟨t + 1 - 1, Nat.sub_lt (Nat.succ_pos t) Nat.one_pos⟩ : Fin (t +
                      1)) =
                        Fin.last t := Fin.ext (by simp)
                    rw [hfl]; simp [ℓs_next])
                -- Show `ηbar_of (treeVerts a')` and `extendClosure (X ∪ M_a') ρ_new` agree on
                -- `treeVerts a'`, so both give the same `applyTuple` on `a'`!
                have hfl : (⟨t + 1 - 1, Nat.sub_lt (Nat.succ_pos t) Nat.one_pos⟩ : Fin (t + 1)) =
                    Fin.last t := Fin.ext (by simp)
                have has_last : as_next ⟨t + 1 - 1, Nat.sub_lt (Nat.succ_pos t) Nat.one_pos⟩ =
                  a' := by
                  rw [hfl]; simp [as_next]
                have hρs_last : ρs_next ⟨t + 1 - 1, Nat.sub_lt (Nat.succ_pos t) Nat.one_pos⟩ =
                    ρ_new := by
                  rw [hfl]; simp [ρs_next]
                -- Notice `GraphMoveWins` only evaluates `h` via `h.applyTuple a'`!
                have hagree_a' : (k_map (PartialInj.tupleSet a')).applyTuple a' =
                    (offsetPartialInj (dom ∪ PartialInj.tupleSet a')
                      (extendClosure (X ∪ M_a') ρ_new)).applyTuple a' := by
                  simp only [k_map, applyOffset_eq_offsetPartialInj_applyTuple]
                  rw [image_fst_tupleSet_eq_treeVerts]
                  have hsub_XM' : X ∪ M_a' ⊆ X ∪ M_last ∪ M_a' :=
                    Finset.union_subset_union_left Finset.subset_union_left
                  have hcons_XM' : ConsistentOn (X ∪ M_a') ρ_new :=
                    consistentOn_subset hsub_XM' hcons_a'
                  have hcl_eq : Set.EqOn (ηbar_of (treeVerts a'))
                      (extendClosure (X ∪ M_a') ρ_new) (closure (X ∪ M_a')) := by
                    have hsub_cl := closure_mono hsub_XM'
                    refine eqOn_closure_of_isClosedConsistent
                      (fun v hv hvcl h0 h1 => extendClosure_isClosedConsistent hcons_a' v hv
                        (hsub_cl hvcl) (hsub_cl h0) (hsub_cl h1))
                      (extendClosure_isClosedConsistent hcons_XM') fun v hv => ?_
                    dsimp only [ηbar_of]
                    rw [extendClosure_eqOn hcons_a' (hsub_XM' hv),
                      extendClosure_eqOn hcons_XM' hv]
                  have ha'_cl : treeVerts a' ⊆ closure (X ∪ M_a') := by
                    calc treeVerts a' ⊆ closure (treeVerts a') := subset_closure _
                      _ = closure M_a' :=
                        (closure_frontier_eq_of_isClosed (isClosed_closure _)).symm
                      _ ⊆ closure (X ∪ M_a') := closure_mono Finset.subset_union_right
                  exact applyOffset_congr (hcl_eq.mono ha'_cl) Finset.Subset.rfl
                -- Transfer `GraphMoveWins` across equal `h.applyTuple a'`.
                have hgm_congr : ∀ (ℓ₁ : ℕ) (h₁ h₂ : PartialInj (TreeNode n × ZMod p)),
                    h₁.applyTuple a' = h₂.applyTuple a' →
                    GraphMoveWins G_A G_B f (LrecGameWins sA sB q (r - c)) ℓ₁ a' h₁ →
                    GraphMoveWins G_A G_B f (LrecGameWins sA sB q (r - c)) ℓ₁ a' h₂ := by
                  intro ℓ₁ h₁ h₂ heq hgm
                  cases ℓ₁ with
                  | zero =>
                    rw [graphMoveWins_zero] at hgm ⊢
                    rwa [← heq]
                  | succ ℓ₂ =>
                    rw [graphMoveWins_succ] at hgm ⊢
                    rwa [← heq]
                rw [has_last, hρs_last] at hrec
                exact hgm_congr _ _ _ hagree_a'.symm hrec
        -- Invoke `hGM` on the length-1 initial prefix `[a₀]`.
        let M₀_a0 := frontier (closure (treeVerts a₀))
        let ρ₀ := extendClosure X ρ
        let σ₀ : TreeNode n → ZMod p := fun v =>
          if v ∈ M₀_a0 ∧ v ∉ X ∧ IsFreeInClass G_A X a₀ v then 0 else ρ₀ v
        have ha0_X : treeVerts a₀ ⊆ X := fun w hw => by
          obtain ⟨j, rfl⟩ := (mem_treeVerts_iff a₀ w).mp hw
          exact hdom (a₀.1 j) (ha₀ j)
        have hXM0_sub : X ∪ M₀_a0 ⊆ closure X :=
          Finset.union_subset (subset_closure X) ((frontier_subset _).trans (closure_mono ha0_X))
        have hval0 : IsValidPrefix 1 Nat.one_pos (fun _ => a₀) (fun _ => ℓ₀)
            (fun _ => ρ₀) (fun _ => σ₀) := by
          refine ⟨rfl, rfl, Set.eqOn_refl _ _, fun i hi => by omega, fun _ => ?_,
            fun _ _ => rfl, fun i hi => by omega⟩
          exact ⟨consistentOn_subset hXM0_sub (extendClosure_consistentOn hcons),
            extendClosure_eqOn hcons⟩
        have hres0 := hGM ℓ₀ 1 Nat.one_pos (fun _ => a₀) (fun _ => ℓ₀)
          (fun _ => ρ₀) (fun _ => σ₀) dom hval0 rfl
        have hagree0 : f.applyTuple a₀ =
            (offsetPartialInj dom (extendClosure (X ∪ M₀_a0) ρ₀)).applyTuple a₀ := by
          simp only [f, applyOffset_eq_offsetPartialInj_applyTuple]
          have hcons_XM0 : ConsistentOn (X ∪ M₀_a0) ρ₀ :=
            consistentOn_subset hXM0_sub (extendClosure_consistentOn hcons)
          refine applyOffset_congr (fun v hv => ?_) ha0_X
          rw [extendClosure_eqOn hcons_XM0 (Finset.mem_union_left _ hv)]
          dsimp only [ρ₀]
          rw [extendClosure_eqOn hcons hv]
        cases ℓ₀ with
        | zero =>
          rw [graphMoveWins_zero] at hres0 ⊢
          rwa [hagree0]
        | succ ℓ' =>
          rw [graphMoveWins_succ] at hres0 ⊢
          rwa [hagree0]

/-- **Repaired Lemma `lem:main-game`** (`main-theorem.tex:107-114`, repairing `p ≥ n` to
`p ≥ 2 ^ (n + 1)`): for `k ≥ 1`, `n ≥ k ^ 3 * (3 * q + 1) * (k + 1)`, prime `p ≥ 2 ^ (n + 1)`,
any leaf assignment `s : (Fin n → Bool) → ZMod p`, and any `t₁, t₂ : ZMod p`, Duplicator has a
winning strategy in the `k`-step `q`-degree `LREC_=` game on `P(n, p, s, t₁)` and
`P(n, p, s, t₂)`. -/
theorem duplicator_wins_pspInstance {k q n p : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hn : k ^ 3 * (3 * q + 1) * (k + 1) ≤ n) (hp : 2 ^ (n + 1) ≤ p)
    (s : (Fin n → Bool) → ZMod p) (t₁ t₂ : ZMod p) :
    have : Finite (TreeNode n) := finite_treeNode n
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    LrecGame (pspInstanceStruct n p s t₁) (pspInstanceStruct n p s t₂) k q
      (offsetPartialInj {(rootNode n, t₁)} (fun _ => t₂ - t₁)) := by
  have : Finite (TreeNode n) := finite_treeNode n
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨by rw [offsetPartialInj_dom]; simp; omega, ?_⟩
  have hcard_dom : (offsetPartialInj {(rootNode n, t₁)} (fun _ => t₂ - t₁)).dom.card = 1 := by
    rw [offsetPartialInj_dom]; simp
  rw [hcard_dom]
  refine duplicator_wins_induction hk hp s (k - 1) t₁ t₂ {rootNode n} {(rootNode n, t₁)}
    (fun _ => t₂ - t₁) (Finset.mem_singleton_self _) (by simp; omega)
    (Finset.mem_singleton_self _) (fun x hx => by simp [Finset.mem_singleton.mp hx]) ?_ rfl ?_
  · exact consistentOn_iff_exists_leafSum.mpr
      ⟨fun l => if l = (fun _ => false) then t₂ - t₁ else 0, fun v hv => by
        rw [Finset.mem_singleton.mp hv, leafSum_eq_sum, leafBelow_rootNode]
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
  · rw [le_nullHeight_iff (by
      have h1 : (k : ℤ) ^ 3 * (3 * q + 1) * (k - 1 : ℕ) ≤
          (k : ℤ) ^ 3 * (3 * q + 1) * (k + 1 : ℕ) := by
        have hpos : (0 : ℤ) ≤ (k : ℤ) ^ 3 * (3 * q + 1) := by positivity
        have : ((k - 1 : ℕ) : ℤ) ≤ (k + 1 : ℕ) := by omega
        nlinarith
      have h2 : ((k ^ 3 * (3 * q + 1) * (k + 1) : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
      push_cast at h1 h2
      linarith)]
    intro v hv _
    rw [Finset.mem_singleton.mp hv, height_rootNode]
    have h1 : k ^ 3 * (3 * q + 1) * (k - 1) + 1 ≤ k ^ 3 * (3 * q + 1) * (k + 1) := by
      have hpos : 1 ≤ k ^ 3 * (3 * q + 1) := by
        have : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
        nlinarith
      have : k - 1 + 2 = k + 1 := by omega
      nlinarith
    have h2 : k ^ 3 * (3 * q + 1) * (k - 1) + 1 ≤ n := le_trans h1 hn
    exact_mod_cast h2

end Papers.arxiv_2107_05296
