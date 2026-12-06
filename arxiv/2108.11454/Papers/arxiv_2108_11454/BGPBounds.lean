module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.AWPP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import Papers.arxiv_2108_11454.BGPPathSum
import CslibFrontier.Computability.Complexity.Classes.Counting.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tomographically Local GPTs and Theorem 6 (`BGP ⊆ AWPP ⊆ PP ⊆ PSPACE`)

This module proves **Theorem 6** (`main.tex:175-181`, Theorem 3.4.1 in Lee & Barrett 2015) of
Ciarán M. Gilligan-Lee, *"Computation in a general physical setting"* (`arXiv:2108.11454`), by
explicitly constructing the `1`-local Kronecker tomographic transducer for every
`TomographicallyLocalGPT` directly from `dim_append`, `parTransf_eq_kronecker`, and Items 1–4
of the finite gate set (`main.tex:148-153, 180, 190`).

## Main definitions

* `Papers.arxiv_2108_11454.TomographicallyLocalGPT`: a GPT satisfying Definitions 2 and 3
  with multiplicative dimensions and Kronecker parallel composition.
* `Papers.arxiv_2108_11454.TomographicallyLocalGPT.toNLocalTomographicGPT`: canonical
  embedding of every tomographically local GPT into `NLocalTomographicGPT 1`.

## Main results

* `Papers.arxiv_2108_11454.TomographicallyLocalGPT.layerTransf_entry`: explicit entry
  formula for `I_L ⊗ T ⊗ I_R` (`main.tex:190`).
* `Papers.arxiv_2108_11454.bgp_subset_awpp_of_tomographicLocality`: **Theorem 6**
  (`BGP G ⊆ AWPP`).
* `Papers.arxiv_2108_11454.bgp_subset_pp_of_tomographicLocality`,
  `Papers.arxiv_2108_11454.bgp_subset_pspace_of_tomographicLocality`: the `PP` and `PSPACE`
  inclusions (`main.tex:176`).
-/

public section

namespace Papers.arxiv_2108_11454

open Turing.MultiTapeTM Cslib.Complexity
open scoped BigOperators Matrix

/-- A tomographically local GPT (`main.tex:92-102, 175-181`): satisfies Definitions 2 and 3,
has multiplicative composite state-space dimensions `dim (As ++ Bs) = dim As * dim Bs`, and
implements parallel composition of transformations by the Kronecker product. -/
structure TomographicallyLocalGPT extends GPT where
  /-- Definition 2: tomographic locality for states (`main.tex:92-94`). -/
  stateLocal : toGPT.SatisfiesStateTomographicLocality
  /-- Definition 3: tomographic locality for transformations (`main.tex:96-98`). -/
  transfLocal : toGPT.SatisfiesTransfTomographicLocality
  /-- Identity wire permutation acts trivially on effects. -/
  permEff_id : ∀ (As : List Sys)
    (h : (As.map fun A => [A]).flatten = List.ofFn fun i => As.get ((Equiv.refl _) i))
    (e : Fin (dim (As.map fun A => [A]).flatten) → ℝ),
    permEff (Equiv.refl (Fin As.length)) (h ▸ e) = (GPT.flatten_map_singleton As) ▸ e
  /-- Multiplicative dimension of composite systems under tomographic locality (`main.tex:100`). -/
  dim_append : ∀ As Bs : List Sys, dim (As ++ Bs) = dim As * dim Bs
  /-- Parallel composition of transformations is the Kronecker product (`main.tex:180`). -/
  parTransf_eq_kronecker : ∀ {As Bs Cs Ds : List Sys}
    (T₁ : Matrix (Fin (dim Cs)) (Fin (dim As)) ℝ)
    (T₂ : Matrix (Fin (dim Ds)) (Fin (dim Bs)) ℝ)
    (i : Fin (dim (Cs ++ Ds))) (j : Fin (dim (As ++ Bs))),
    parTransf T₁ T₂ i j =
      T₁ (finProdFinEquiv.symm (i.cast (dim_append Cs Ds))).1
        (finProdFinEquiv.symm (j.cast (dim_append As Bs))).1 *
      T₂ (finProdFinEquiv.symm (i.cast (dim_append Cs Ds))).2
        (finProdFinEquiv.symm (j.cast (dim_append As Bs))).2

namespace TomographicallyLocalGPT

/-- Dimension of a list equals the product of its single-system dimensions. -/
theorem dim_eq_prod (G : TomographicallyLocalGPT) :
    ∀ As : List G.Sys, G.dim As = (As.map fun A => G.dim [A]).prod
  | [] => by simp [G.dim_nil]
  | A :: As => by
    change G.dim ([A] ++ As) = G.dim [A] * (As.map fun B => G.dim [B]).prod
    rw [G.dim_append [A] As, G.dim_eq_prod As]

/-- Explicit Kronecker entry formula for `I_L ⊗ T ⊗ I_R` in a tomographically local GPT
(`main.tex:180, 190`): each entry is either `0` or an entry of `T` itself. -/
theorem layerTransf_entry (G : TomographicallyLocalGPT) (left right : List G.Sys)
    {inS outS : List G.Sys}
    (T : Matrix (Fin (G.dim outS)) (Fin (G.dim inS)) ℝ)
    (i : Fin (G.dim (left ++ (outS ++ right))))
    (j : Fin (G.dim (left ++ (inS ++ right)))) :
    let dOut := G.dim outS
    let dIn := G.dim inS
    let dR := G.dim right
    let iL := i.val / (dOut * dR)
    let iMid := (i.val % (dOut * dR)) / dR
    let iR := i.val % dR
    let jL := j.val / (dIn * dR)
    let jMid := (j.val % (dIn * dR)) / dR
    let jR := j.val % dR
    G.toGPT.layerTransf left right T i j =
      if _h : iL = jL ∧ iR = jR then
        have hOutPos : 0 < G.dim outS := by
          have hi : i.val < G.dim left * (G.dim outS * G.dim right) := by
            simpa [G.dim_append] using i.isLt
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hi
        have hInPos : 0 < G.dim inS := by
          have hj : j.val < G.dim left * (G.dim inS * G.dim right) := by
            simpa [G.dim_append] using j.isLt
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hj
        have hRPos : 0 < G.dim right := by
          have hi : i.val < G.dim left * (G.dim outS * G.dim right) := by
            simpa [G.dim_append] using i.isLt
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hi
        T ⟨iMid, Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq (Nat.mod_lt _ (Nat.mul_pos hOutPos hRPos)) (mul_comm _ _))⟩
          ⟨jMid, Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq (Nat.mod_lt _ (Nat.mul_pos hInPos hRPos)) (mul_comm _ _))⟩
      else 0 := by
  intro dOut dIn dR iL iMid iR jL jMid jR
  have hLOut : G.dim (outS ++ right) = dOut * dR := G.dim_append outS right
  have hLIn : G.dim (inS ++ right) = dIn * dR := G.dim_append inS right
  rw [GPT.layerTransf_apply, G.parTransf_eq_kronecker, G.parTransf_eq_kronecker]
  simp only [Matrix.one_apply]
  have h1L : (finProdFinEquiv.symm (i.cast (G.dim_append left (outS ++ right)))).1.val = iL := by
    simp [finProdFinEquiv, Fin.divNat, iL, hLOut]
  have h1R : (finProdFinEquiv.symm (j.cast (G.dim_append left (inS ++ right)))).1.val = jL := by
    simp [finProdFinEquiv, Fin.divNat, jL, hLIn]
  have h3L : (finProdFinEquiv.symm
      ((finProdFinEquiv.symm (i.cast (G.dim_append left (outS ++ right)))).2.cast hLOut)).1.val =
      iMid := by
    simp [finProdFinEquiv, Fin.divNat, hLOut, iMid]
  have h3R : (finProdFinEquiv.symm
      ((finProdFinEquiv.symm (j.cast (G.dim_append left (inS ++ right)))).2.cast hLIn)).1.val =
      jMid := by
    simp [finProdFinEquiv, Fin.divNat, hLIn, jMid]
  have h4L : (finProdFinEquiv.symm
      ((finProdFinEquiv.symm (i.cast (G.dim_append left (outS ++ right)))).2.cast hLOut)).2.val =
      iR := by
    rw [show (finProdFinEquiv.symm
          ((finProdFinEquiv.symm (i.cast (G.dim_append left (outS ++ right)))).2.cast
            hLOut)).2.val =
        i.val % (dOut * dR) % dR by simp [finProdFinEquiv, Fin.modNat, hLOut]]
    exact Nat.mod_mul_left_mod i.val dOut dR
  have h4R : (finProdFinEquiv.symm
      ((finProdFinEquiv.symm (j.cast (G.dim_append left (inS ++ right)))).2.cast hLIn)).2.val =
      jR := by
    rw [show (finProdFinEquiv.symm
          ((finProdFinEquiv.symm (j.cast (G.dim_append left (inS ++ right)))).2.cast
            hLIn)).2.val =
        j.val % (dIn * dR) % dR by simp [finProdFinEquiv, Fin.modNat, hLIn]]
    exact Nat.mod_mul_left_mod j.val dIn dR
  by_cases h : iL = jL ∧ iR = jR
  · simp only [h]
    have heqL : (finProdFinEquiv.symm (i.cast (G.dim_append left (outS ++ right)))).1 =
        (finProdFinEquiv.symm (j.cast (G.dim_append left (inS ++ right)))).1 :=
      Fin.ext (by rw [h1L, h1R, h.1])
    have heqR : (finProdFinEquiv.symm
          ((finProdFinEquiv.symm (i.cast (G.dim_append left (outS ++ right)))).2.cast hLOut)).2 =
        (finProdFinEquiv.symm
          ((finProdFinEquiv.symm (j.cast (G.dim_append left (inS ++ right)))).2.cast hLIn)).2 :=
      Fin.ext (by rw [h4L, h4R, h.2])
    simp only [heqL, heqR, ↓reduceIte, one_mul, mul_one]
    congr 1 <;> exact Fin.ext (by first | exact h3L | exact h3R)
  · simp only [h, ↓reduceDIte]
    by_cases hL : iL = jL
    · have hR : iR ≠ jR := fun hR => h ⟨hL, hR⟩
      have hneR : (finProdFinEquiv.symm
            ((finProdFinEquiv.symm (i.cast (G.dim_append left (outS ++ right)))).2.cast hLOut)).2 ≠
          (finProdFinEquiv.symm
            ((finProdFinEquiv.symm (j.cast (G.dim_append left (inS ++ right)))).2.cast hLIn)).2 :=
        fun heq => hR (by rw [← h4L, ← h4R, heq])
      simp only [hneR, ↓reduceIte, mul_zero]
    · have hneL : (finProdFinEquiv.symm (i.cast (G.dim_append left (outS ++ right)))).1 ≠
          (finProdFinEquiv.symm (j.cast (G.dim_append left (inS ++ right)))).1 :=
        fun heq => hL (by rw [← h1L, ← h1R, heq])
      simp only [hneL, ↓reduceIte, zero_mul]

/-- **Every tomographically local GPT is a `1`-locally tomographic GPT (`NLocalTomographicGPT 1`)**:
the `1`-local tomographic transducer is constructed directly from `dim_append`,
`parTransf_eq_kronecker`, and Items 1–4 of the finite gate set (`main.tex:180, 190`). -/
noncomputable def toNLocalTomographicGPT (G : TomographicallyLocalGPT) :
    NLocalTomographicGPT 1 where
  toGPT := G.toGPT
  nLocal := G.toGPT.satisfiesNLocalTomography_one_of_stateTomographicLocality
    G.permEff_id G.stateLocal
  tomographicTransducer := by
    intro gates
    let maxSingleDim : ℕ :=
      (Finset.univ : Finset (Fin gates.numSys)).sup (fun s => G.dim [gates.sys s]) + 1
    let dimBitScale : ℕ := Nat.size maxSingleDim
    have hfinUnary : ∀ K : ℕ, ∀ f : ℕ → ℕ, (∀ n, K ≤ n → f n = 1) →
        ComputableInPolyTime f encUnary encNat := by
      intro K
      induction K with
      | zero =>
        intro f hf
        exact (ComputableInPolyTime.const 1).of_enc_eq fun n => by rw [hf n (Nat.zero_le n)]
      | succ K ih =>
        intro f hf
        let fTail : ℕ → ℕ := fun n => if n < K then f n else 1
        have hTail := ih fTail (fun n hn => by simp [fTail, not_lt.mpr hn])
        have hcond := ComputableInPolyTime.unary_beq ComputableInPolyTime.id'
          (ComputableInPolyTime.const K)
        refine (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const (f K)) hTail).of_enc_eq
          fun n => ?_
        congr 1
        by_cases hEq : n = K
        · subst hEq; simp
        · have hbeq : (n == K) = false := beq_false_of_ne hEq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, fTail]
          by_cases hlt : n < K
          · simp [hlt]
          · simp [hlt, hf n (by omega)]
    let singleDimFn : ℕ → ℕ := fun s =>
      if hs : s < gates.numSys then G.dim [gates.sys ⟨s, hs⟩] else 1
    have hsingleDim_poly : ComputableInPolyTime singleDimFn encUnary encNat :=
      hfinUnary gates.numSys singleDimFn (fun n hn => by simp [singleDimFn, not_lt.mpr hn])
    let dimComp : List ℕ → ℕ := fun idxs => (idxs.map singleDimFn).prod
    have hdimComp_poly : ComputableInPolyTime dimComp (encList encUnary) encNat :=
      computableInPolyTime_binary_prod.comp (ComputableInPolyTime.map hsingleDim_poly)
    have hdimComp_spec : ∀ (idxs : List ℕ) (hidxs : ∀ s ∈ idxs, s < gates.numSys),
        dimComp idxs = G.dim (gates.mapSys idxs hidxs) ∧
        G.dim (gates.mapSys idxs hidxs) ≤ 2 ^ (dimBitScale * idxs.length) := by
      intro idxs hidxs
      have hlist : idxs.map singleDimFn =
          (gates.mapSys idxs hidxs).map (fun A => G.dim [A]) := by
        apply List.ext_getElem
        · rw [List.length_map, List.length_map, GateSet.mapSys_length]
        · intro i hi1 hi2
          have hi : i < idxs.length := by simpa using hi1
          have hs : idxs[i] < gates.numSys := hidxs idxs[i] (List.getElem_mem hi)
          rw [List.getElem_map, List.getElem_map, GateSet.mapSys_getElem _ _ _ _ hi]
          simp [singleDimFn, hs]
      have heq : dimComp idxs = G.dim (gates.mapSys idxs hidxs) := by
        rw [G.dim_eq_prod]; exact congrArg List.prod hlist
      refine ⟨heq, ?_⟩
      rw [← heq]
      dsimp only [dimComp]
      have hle_prod : ∀ l : List ℕ, (∀ s ∈ l, s < gates.numSys) →
          (l.map singleDimFn).prod ≤ (2 ^ dimBitScale) ^ l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a l ihl =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
          have ha : a < gates.numSys := hl a List.mem_cons_self
          have h1 : singleDimFn a ≤ 2 ^ dimBitScale := by
            simp only [singleDimFn, ha, ↓reduceDIte]
            have hsup : G.dim [gates.sys ⟨a, ha⟩] ≤ maxSingleDim := by
              have := Finset.le_sup (f := fun s => G.dim [gates.sys s])
                (Finset.mem_univ ⟨a, ha⟩)
              omega
            exact hsup.trans (le_of_lt (Nat.lt_size_self maxSingleDim))
          exact Nat.mul_le_mul h1 (ihl fun s hs => hl s (List.mem_cons_of_mem a hs))
      simpa [pow_mul] using hle_prod idxs hidxs
    let maxOut : ℕ :=
      (Finset.univ : Finset (Fin gates.numGates)).sup gates.outcomes + 1
    let maxDOut : ℕ :=
      (Finset.univ : Finset (Fin gates.numGates)).sup
        (fun g => G.dim ((gates.outSys g).map gates.sys)) + 1
    let maxDIn : ℕ :=
      (Finset.univ : Finset (Fin gates.numGates)).sup
        (fun g => G.dim ((gates.inSys g).map gates.sys)) + 1
    let stride3 := maxDIn
    let stride2 := maxDOut * stride3
    let stride1 := maxOut * stride2
    let tableSize := gates.numGates * stride1 + 1
    let flatIdx (g r iM jM : ℕ) : ℕ :=
      g * stride1 + r * stride2 + iM * stride3 + jM
    let entryVal : Fin tableSize → ℝ := fun idx =>
      let g := idx.val / stride1
      let rem1 := idx.val % stride1
      let r := rem1 / stride2
      let rem2 := rem1 % stride2
      let iM := rem2 / stride3
      let jM := rem2 % stride3
      if hg : g < gates.numGates then
        if hr : r < gates.outcomes ⟨g, hg⟩ then
          if hi : iM < G.dim ((gates.outSys ⟨g, hg⟩).map gates.sys) then
            if hj : jM < G.dim ((gates.inSys ⟨g, hg⟩).map gates.sys) then
              gates.inst ⟨g, hg⟩ ⟨r, hr⟩ ⟨iM, hi⟩ ⟨jM, hj⟩
            else 0
          else 0
        else 0
      else 0
    have hentry_dyadic : ∀ idx : Fin tableSize, PolyTimeDyadicReal (entryVal idx) := fun idx => by
      dsimp only [entryVal]
      split_ifs
      · exact (gates.entry_computable _ _ _ _).toDyadic
      · simpa using (PolyTimeComputableReal.of_int 0).toDyadic
      · simpa using (PolyTimeComputableReal.of_int 0).toDyadic
      · simpa using (PolyTimeComputableReal.of_int 0).toDyadic
      · simpa using (PolyTimeComputableReal.of_int 0).toDyadic
    rcases polyTimeDyadic_of_fin_table entryVal hentry_dyadic with
      ⟨tableNum, htableNum_poly, htableNum_err, _⟩
    let boundScale : ℕ :=
      (Finset.univ : Finset (Fin tableSize)).sup (fun idx => Nat.ceil |entryVal idx|) + 1
    have hbound_entry : ∀ idx : Fin tableSize, |entryVal idx| ≤ (2 : ℝ) ^ boundScale := by
      intro idx
      have h1 : |entryVal idx| ≤ (Nat.ceil |entryVal idx| : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil |entryVal idx| ≤ boundScale := by
        have := Finset.le_sup (f := fun j : Fin tableSize => Nat.ceil |entryVal j|)
          (Finset.mem_univ idx)
        omega
      have h3 : (boundScale : ℝ) ≤ (2 : ℝ) ^ boundScale := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := boundScale))
      exact h1.trans ((Nat.cast_le.mpr h2).trans h3)
    let gateDimOut : ℕ → ℕ := fun g =>
      if hg : g < gates.numGates then G.dim ((gates.outSys ⟨g, hg⟩).map gates.sys) else 1
    let gateDimIn : ℕ → ℕ := fun g =>
      if hg : g < gates.numGates then G.dim ((gates.inSys ⟨g, hg⟩).map gates.sys) else 1
    have hgateDimOut_poly : ComputableInPolyTime gateDimOut encUnary encNat :=
      hfinUnary gates.numGates gateDimOut (fun n hn => by simp [gateDimOut, not_lt.mpr hn])
    have hgateDimIn_poly : ComputableInPolyTime gateDimIn encUnary encNat :=
      hfinUnary gates.numGates gateDimIn (fun n hn => by simp [gateDimIn, not_lt.mpr hn])
    let encInQ :=
      encPair (encPair encLayerDesc (encPair encUnary (encPair encNat encNat))) encUnary
    let num : ((LayerDesc × ℕ × ℕ × ℕ) × ℕ) → ℤ := fun q =>
      let d := q.1.1
      let r := q.1.2.1
      let i := q.1.2.2.1
      let j := q.1.2.2.2
      let m := q.2
      let dOut := gateDimOut d.2.1
      let dIn := gateDimIn d.2.1
      let dR := dimComp d.2.2
      let iL := i / (dOut * dR)
      let iMid := (i % (dOut * dR)) / dR
      let iR := i % dR
      let jL := j / (dIn * dR)
      let jMid := (j % (dIn * dR)) / dR
      let jR := j % dR
      if decide (iL = jL) && decide (iR = jR) &&
          decide (d.2.1 < gates.numGates) && decide (r < maxOut) &&
          decide (iMid < maxDOut) && decide (jMid < maxDIn) then
        tableNum (flatIdx d.2.1 r iMid jMid, m)
      else 0
    have hnum_poly : ComputableInPolyTime num encInQ encIntBin := by
      have hq1 := ComputableInPolyTime.fst
        (encPair encLayerDesc (encPair encUnary (encPair encNat encNat))) encUnary
      have hm := ComputableInPolyTime.snd
        (encPair encLayerDesc (encPair encUnary (encPair encNat encNat))) encUnary
      have hd := (ComputableInPolyTime.fst encLayerDesc
        (encPair encUnary (encPair encNat encNat))).comp hq1
      have hrest := (ComputableInPolyTime.snd encLayerDesc
        (encPair encUnary (encPair encNat encNat))).comp hq1
      have hr := (ComputableInPolyTime.fst encUnary (encPair encNat encNat)).comp hrest
      have hij := (ComputableInPolyTime.snd encUnary (encPair encNat encNat)).comp hrest
      have hi := (ComputableInPolyTime.fst encNat encNat).comp hij
      have hj := (ComputableInPolyTime.snd encNat encNat).comp hij
      have hd2 := (ComputableInPolyTime.snd (encList encUnary)
        (encPair encUnary (encList encUnary))).comp hd
      have hg := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hd2
      have hright := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hd2
      have hdOut := hgateDimOut_poly.comp hg
      have hdIn := hgateDimIn_poly.comp hg
      have hdR := hdimComp_poly.comp hright
      have hdOutR := ComputableInPolyTime.binary_mul.comp (hdOut.prod hdR)
      have hdInR := ComputableInPolyTime.binary_mul.comp (hdIn.prod hdR)
      have hiL := ComputableInPolyTime.binary_div' hi hdOutR
      have hiMid := ComputableInPolyTime.binary_div'
        (ComputableInPolyTime.binary_mod' hi hdOutR) hdR
      have hiR := ComputableInPolyTime.binary_mod' hi hdR
      have hjL := ComputableInPolyTime.binary_div' hj hdInR
      have hjMid := ComputableInPolyTime.binary_div'
        (ComputableInPolyTime.binary_mod' hj hdInR) hdR
      have hjR := ComputableInPolyTime.binary_mod' hj hdR
      have hand : ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
          (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
      have hc1 := computableInPolyTime_binary_eq' hiL hjL
      have hc2 := computableInPolyTime_binary_eq' hiR hjR
      have hc3 := computableInPolyTime_unary_lt' hg (ComputableInPolyTime.const gates.numGates)
      have hc4 := computableInPolyTime_unary_lt' hr (ComputableInPolyTime.const maxOut)
      have hc5 := ComputableInPolyTime.binary_lt' hiMid (ComputableInPolyTime.const maxDOut)
      have hc6 := ComputableInPolyTime.binary_lt' hjMid (ComputableInPolyTime.const maxDIn)
      have hcond := hand.comp
        ((hand.comp ((hand.comp ((hand.comp ((hand.comp (hc1.prod hc2)).prod hc3)).prod hc4)).prod
          hc5)).prod hc6)
      have hiMid_u : ComputableInPolyTime
          (fun q : (LayerDesc × ℕ × ℕ × ℕ) × ℕ =>
            min maxDOut (((q.1.2.2.1 % (gateDimOut q.1.1.2.1 * dimComp q.1.1.2.2)) /
              dimComp q.1.1.2.2))) encInQ encUnary :=
        ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const maxDOut) hiMid
      have hjMid_u : ComputableInPolyTime
          (fun q : (LayerDesc × ℕ × ℕ × ℕ) × ℕ =>
            min maxDIn (((q.1.2.2.2 % (gateDimIn q.1.1.2.1 * dimComp q.1.1.2.2)) /
              dimComp q.1.1.2.2))) encInQ encUnary :=
        ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const maxDIn) hjMid
      have hr_u : ComputableInPolyTime
          (fun q : (LayerDesc × ℕ × ℕ × ℕ) × ℕ => min maxOut q.1.2.1) encInQ encUnary :=
        ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.const maxOut).prod hr)
      have hg_u : ComputableInPolyTime
          (fun q : (LayerDesc × ℕ × ℕ × ℕ) × ℕ => min gates.numGates q.1.1.2.1) encInQ encUnary :=
        ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.const gates.numGates).prod hg)
      have hflat_u : ComputableInPolyTime
          (fun q : (LayerDesc × ℕ × ℕ × ℕ) × ℕ =>
            flatIdx (min gates.numGates q.1.1.2.1) (min maxOut q.1.2.1)
              (min maxDOut ((q.1.2.2.1 % (gateDimOut q.1.1.2.1 * dimComp q.1.1.2.2)) /
                dimComp q.1.1.2.2))
              (min maxDIn ((q.1.2.2.2 % (gateDimIn q.1.1.2.1 * dimComp q.1.1.2.2)) /
                dimComp q.1.1.2.2))) encInQ encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hg_u (ComputableInPolyTime.const stride1))
              (ComputableInPolyTime.unary_mul' hr_u (ComputableInPolyTime.const stride2)))
            (ComputableInPolyTime.unary_mul' hiMid_u (ComputableInPolyTime.const stride3)))
          hjMid_u
      have hbranch := htableNum_poly.comp (hflat_u.prod hm)
      refine (ComputableInPolyTime.ite' hcond hbranch (ComputableInPolyTime.const 0)).of_enc_eq
        fun q => ?_
      congr 1
      dsimp only [num, Function.comp_apply]
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨_, _⟩, hg'⟩, hr'⟩, hi'⟩, hj'⟩ := h
        rw [Nat.min_eq_right (le_of_lt hg'), Nat.min_eq_right (le_of_lt hr'),
          Nat.min_eq_right (le_of_lt hi'), Nat.min_eq_right (le_of_lt hj')]
      · rfl
    refine ⟨dimBitScale, boundScale, dimComp, num, hdimComp_poly, hdimComp_spec, hnum_poly, ?_⟩
    intro d hd r i j
    have hdR_eq : dimComp d.2.2 = G.dim (gates.mapSys d.2.2 hd.2.2) :=
      (hdimComp_spec d.2.2 hd.2.2).1
    have hdOut_eq : gateDimOut d.2.1 = G.dim ((gates.outSys ⟨d.2.1, hd.1⟩).map gates.sys) := by
      simp [gateDimOut, hd.1]
    have hdIn_eq : gateDimIn d.2.1 = G.dim ((gates.inSys ⟨d.2.1, hd.1⟩).map gates.sys) := by
      simp [gateDimIn, hd.1]
    have hentry := G.layerTransf_entry (gates.mapSys d.1 hd.2.1) (gates.mapSys d.2.2 hd.2.2)
      (gates.inst ⟨d.2.1, hd.1⟩ r) i j
    rw [GateSet.layerMat_apply, hentry]
    by_cases hmatch : i.val / (G.dim ((gates.outSys ⟨d.2.1, hd.1⟩).map gates.sys) *
          G.dim (gates.mapSys d.2.2 hd.2.2)) =
        j.val / (G.dim ((gates.inSys ⟨d.2.1, hd.1⟩).map gates.sys) *
          G.dim (gates.mapSys d.2.2 hd.2.2)) ∧
        i.val % G.dim (gates.mapSys d.2.2 hd.2.2) =
        j.val % G.dim (gates.mapSys d.2.2 hd.2.2)
    · simp only [hmatch]
      set dOut := G.dim ((gates.outSys ⟨d.2.1, hd.1⟩).map gates.sys)
      set dIn := G.dim ((gates.inSys ⟨d.2.1, hd.1⟩).map gates.sys)
      set dR := G.dim (gates.mapSys d.2.2 hd.2.2)
      set iM := (i.val % (dOut * dR)) / dR
      set jM := (j.val % (dIn * dR)) / dR
      have hiM_lt : iM < dOut := by
        have hi : i.val < G.dim (gates.mapSys d.1 hd.2.1) * (dOut * dR) := by
          simpa [GateSet.layerOutSys_eq_append, G.dim_append, dOut, dR] using i.isLt
        have hOutPos : 0 < dOut := by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hi
        have hRPos : 0 < dR := by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hi
        exact Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq (Nat.mod_lt _ (Nat.mul_pos hOutPos hRPos)) (mul_comm _ _))
      have hjM_lt : jM < dIn := by
        have hj : j.val < G.dim (gates.mapSys d.1 hd.2.1) * (dIn * dR) := by
          simpa [GateSet.layerInSys_eq_append, G.dim_append, dIn, dR] using j.isLt
        have hInPos : 0 < dIn := by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hj
        have hRPos : 0 < dR := by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hj
        exact Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq (Nat.mod_lt _ (Nat.mul_pos hInPos hRPos)) (mul_comm _ _))
      have hr_max : r.val < maxOut :=
        lt_of_lt_of_le r.isLt
          ((Finset.le_sup (f := gates.outcomes)
            (Finset.mem_univ ⟨d.2.1, hd.1⟩)).trans (Nat.le_succ _))
      have hiM_max : iM < maxDOut :=
        lt_of_lt_of_le hiM_lt
          ((Finset.le_sup (f := fun g => G.dim ((gates.outSys g).map gates.sys))
            (Finset.mem_univ ⟨d.2.1, hd.1⟩)).trans (Nat.le_succ _))
      have hjM_max : jM < maxDIn :=
        lt_of_lt_of_le hjM_lt
          ((Finset.le_sup (f := fun g => G.dim ((gates.inSys g).map gates.sys))
            (Finset.mem_univ ⟨d.2.1, hd.1⟩)).trans (Nat.le_succ _))
      have hmul_add_lt : ∀ {a A b B : ℕ}, a < A → b < B → a * B + b < A * B :=
        fun ha hb => by nlinarith
      have hrem_iM : iM * stride3 + jM < stride2 := hmul_add_lt hiM_max hjM_max
      have hrem_r : r.val * stride2 + (iM * stride3 + jM) < stride1 :=
        hmul_add_lt hr_max hrem_iM
      have hidx_lt : flatIdx d.2.1 r.val iM jM < tableSize := by
        have h3 : d.2.1 * stride1 + (r.val * stride2 + (iM * stride3 + jM)) <
            gates.numGates * stride1 := hmul_add_lt hd.1 hrem_r
        dsimp only [flatIdx, tableSize]; omega
      let idx : Fin tableSize := ⟨flatIdx d.2.1 r.val iM jM, hidx_lt⟩
      have hentry_eq : entryVal idx = gates.inst ⟨d.2.1, hd.1⟩ r ⟨iM, hiM_lt⟩ ⟨jM, hjM_lt⟩ := by
        have hs3 : 0 < stride3 := Nat.succ_pos _
        have hs2 : 0 < stride2 := Nat.mul_pos (Nat.succ_pos _) hs3
        have hs1 : 0 < stride1 := Nat.mul_pos (Nat.succ_pos _) hs2
        have hg_div : idx.val / stride1 = d.2.1 := by
          have : idx.val = (r.val * stride2 + (iM * stride3 + jM)) + stride1 * d.2.1 := by
            dsimp only [idx, flatIdx]; ring
          rw [this, Nat.add_mul_div_left _ _ hs1, Nat.div_eq_of_lt hrem_r, zero_add]
        have hrem1 : idx.val % stride1 = r.val * stride2 + (iM * stride3 + jM) := by
          have : idx.val = (r.val * stride2 + (iM * stride3 + jM)) + stride1 * d.2.1 := by
            dsimp only [idx, flatIdx]; ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_r]
        have hr_div : (idx.val % stride1) / stride2 = r.val := by
          rw [hrem1, show r.val * stride2 + (iM * stride3 + jM) =
              (iM * stride3 + jM) + stride2 * r.val by ring,
            Nat.add_mul_div_left _ _ hs2, Nat.div_eq_of_lt hrem_iM, zero_add]
        have hrem2 : (idx.val % stride1) % stride2 = iM * stride3 + jM := by
          rw [hrem1, show r.val * stride2 + (iM * stride3 + jM) =
              (iM * stride3 + jM) + stride2 * r.val by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_iM]
        have hiM_div : ((idx.val % stride1) % stride2) / stride3 = iM := by
          rw [hrem2, show iM * stride3 + jM = jM + stride3 * iM by ring,
            Nat.add_mul_div_left _ _ hs3, Nat.div_eq_of_lt hjM_max, zero_add]
        have hjM_mod : ((idx.val % stride1) % stride2) % stride3 = jM := by
          rw [hrem2, show iM * stride3 + jM = jM + stride3 * iM by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjM_max]
        have hentry_eval : ∀ (g' r' i' j' : ℕ),
            g' = d.2.1 → r' = r.val → i' = iM → j' = jM →
            (if hg : g' < gates.numGates then
              if hr : r' < gates.outcomes ⟨g', hg⟩ then
                if hi : i' < G.dim ((gates.outSys ⟨g', hg⟩).map gates.sys) then
                  if hj : j' < G.dim ((gates.inSys ⟨g', hg⟩).map gates.sys) then
                    gates.inst ⟨g', hg⟩ ⟨r', hr⟩ ⟨i', hi⟩ ⟨j', hj⟩
                  else 0 else 0 else 0 else 0) =
            gates.inst ⟨d.2.1, hd.1⟩ r ⟨iM, hiM_lt⟩ ⟨jM, hjM_lt⟩ := by
          rintro _ _ _ _ rfl rfl rfl rfl
          have hi' : iM < G.dim (List.map gates.sys (gates.outSys ⟨d.2.1, hd.1⟩)) := hiM_lt
          have hj' : jM < G.dim (List.map gates.sys (gates.inSys ⟨d.2.1, hd.1⟩)) := hjM_lt
          simp [hd.1, r.isLt, hi', hj']
        exact hentry_eval _ _ _ _ hg_div hr_div hiM_div hjM_mod
      constructor
      · rw [← hentry_eq]
        exact (hbound_entry idx).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right boundScale (Nat.succ_pos _)))
      · intro m
        have hnum_eq : num ((d, r.val, i.val, j.val), m) = tableNum (idx.val, m) := by
          dsimp only [num, idx]
          rw [hdOut_eq, hdIn_eq, hdR_eq]
          simp [hmatch.1, hmatch.2, hd.1, hr_max, hiM_max, hjM_max, dOut, dIn, dR, iM, jM]
        rw [hnum_eq, ← hentry_eq]
        exact htableNum_err idx m
    · simp only [hmatch, ↓reduceDIte, abs_zero]
      constructor
      · positivity
      · intro m
        have hnum_zero : num ((d, r.val, i.val, j.val), m) = 0 := by
          dsimp only [num]
          rw [hdOut_eq, hdIn_eq, hdR_eq]
          have hf : (decide (i.val / (G.dim ((gates.outSys ⟨d.2.1, hd.1⟩).map gates.sys) *
              G.dim (gates.mapSys d.2.2 hd.2.2)) =
              j.val / (G.dim ((gates.inSys ⟨d.2.1, hd.1⟩).map gates.sys) *
              G.dim (gates.mapSys d.2.2 hd.2.2))) &&
              decide (i.val % G.dim (gates.mapSys d.2.2 hd.2.2) =
              j.val % G.dim (gates.mapSys d.2.2 hd.2.2))) = false := by
            by_cases h1 : i.val / (G.dim ((gates.outSys ⟨d.2.1, hd.1⟩).map gates.sys) *
                G.dim (gates.mapSys d.2.2 hd.2.2)) =
                j.val / (G.dim ((gates.inSys ⟨d.2.1, hd.1⟩).map gates.sys) *
                G.dim (gates.mapSys d.2.2 hd.2.2))
            · have h2 : i.val % G.dim (gates.mapSys d.2.2 hd.2.2) ≠
                j.val % G.dim (gates.mapSys d.2.2 hd.2.2) := fun h2 => hmatch ⟨h1, h2⟩
              simp [h1, h2]
            · simp [h1]
          simp [hf]
        rw [hnum_zero]
        simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
        positivity

end TomographicallyLocalGPT

/-- **Theorem 6 (`main.tex:175-177`, Theorem 3.4.1 in Lee & Barrett 2015)**: for any
generalised probabilistic theory `G` satisfying tomographic locality, `BGP G ⊆ AWPP`. -/
theorem bgp_subset_awpp_of_tomographicLocality (G : TomographicallyLocalGPT) :
    BGP G.toGPT ⊆ AWPP encBits :=
  bgp_subset_awpp_of_nLocalTomography G.toNLocalTomographicGPT

/-- **Theorem 6 (`PP` corollary, `main.tex:176`)**: `BGP G ⊆ PP` for any tomographically local
GPT `G`. -/
theorem bgp_subset_pp_of_tomographicLocality (G : TomographicallyLocalGPT) :
    BGP G.toGPT ⊆ PP encBits :=
  (bgp_subset_awpp_of_tomographicLocality G).trans AWPP_subset_PP

/-- **Theorem 6 (`PSPACE` corollary, `main.tex:176`)**: `BGP G ⊆ PSPACE` for any tomographically
local GPT `G`. -/
theorem bgp_subset_pspace_of_tomographicLocality (G : TomographicallyLocalGPT) :
    BGP G.toGPT ⊆ PSPACE encBits :=
  (bgp_subset_pp_of_tomographicLocality G).trans PP_subset_PSPACE

end Papers.arxiv_2108_11454
