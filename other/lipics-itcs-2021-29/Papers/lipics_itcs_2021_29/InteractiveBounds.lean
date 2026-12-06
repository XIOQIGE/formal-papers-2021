module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.ProtocolDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coin-Space Decomposition, Concentration, and SLB Bounds for the Collapse Protocol

This module proves the probabilistic and combinatorial ingredients used in both completeness
and soundness of the 4-message private-coin interactive proof (`ProtocolDef.lean`):

* `coinEquiv`: exact equivalence decomposing `BitString (P.protoRho.eval N)` into the 5
  independent coin blocks `(c_u, c_r, c_w, c_slb, c_hash)`.
* Marginal counting bounds over `CoinTuple` and `u : Fin (P.K N)`.
* Concentration bounds `E₁, E₂, E₃, E₃', E₄` for Heavy/Gray query counts and `hlOracle` errors.
* Prefix/padding lemmas for `slbPowerAmplified` and union bounds over all SLB slots.
* Fiber cardinality `#Ω(z) = ∏ t, cnt x (z t)` and the `evalRunProto` vs `hlOracle` bridge.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.BitString Cslib.BitString.LinearHash Cslib.Probability Turing.MultiTapeTM

private theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a ↔ q (e a)) : #{a | p a} = #{b | q b} := by
  refine Finset.card_nbij e ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
    exact (h a).mp ha
  · intro a₁ _ a₂ _ heq
    exact e.injective heq
  · intro b hb
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
    exact (h (e.symm b)).mpr (by simpa using hb)

/-! ### BitString Splitting and 5-Block Coin Equivalence -/

/-- Split a bitstring of length `a + b` into its `a`-bit prefix and `b`-bit suffix. -/
@[expose] def splitEquiv (a b : ℕ) : BitString (a + b) ≃ BitString a × BitString b where
  toFun c := (fun i => c ⟨i.val, by omega⟩, fun j => c ⟨a + j.val, by omega⟩)
  invFun p k := if h : k.val < a then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - a, by omega⟩
  left_inv c := by
    ext k
    by_cases h : k.val < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      ext
      dsimp
      omega
  right_inv p := by
    ext i
    · simp [i.isLt]
    · have h : ¬ a + i.val < a := by omega
      simp [h]

theorem ofFn_splitEquiv (a b : ℕ) (c : BitString (a + b)) :
    List.ofFn c = List.ofFn (splitEquiv a b c).1 ++ List.ofFn (splitEquiv a b c).2 := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  by_cases h : i < a
  · simp [h, splitEquiv]
  · simp only [h, ↓reduceDIte, splitEquiv]
    congr 1
    ext
    dsimp
    omega

theorem take_ofFn_splitEquiv (a b : ℕ) (c : BitString (a + b)) :
    (List.ofFn c).take a = List.ofFn (splitEquiv a b c).1 := by
  rw [ofFn_splitEquiv, List.take_left' (by simp)]

theorem drop_ofFn_splitEquiv (a b : ℕ) (c : BitString (a + b)) :
    (List.ofFn c).drop a = List.ofFn (splitEquiv a b c).2 := by
  rw [ofFn_splitEquiv, List.drop_left' (by simp)]

/-- Cast a bitstring across a propositional length equality without dependent elimination. -/
@[expose] def castBits {a b : ℕ} (h : a = b) : BitString a ≃ BitString b where
  toFun c i := c ⟨i.val, h ▸ i.isLt⟩
  invFun c i := c ⟨i.val, h.symm ▸ i.isLt⟩
  left_inv c := by ext i; rfl
  right_inv c := by ext i; rfl

theorem ofFn_castBits {a b : ℕ} (h : a = b) (c : BitString a) :
    List.ofFn (castBits h c) = List.ofFn c := by
  refine List.ext_getElem (by simp [h]) fun i hi1 hi2 => ?_
  simp [castBits]

/-- 5-tuple of independent private-coin blocks `(c_u, c_r, c_w, c_slb, c_hash)`. -/
abbrev CoinTuple (P : CollapseParams) (N : ℕ) : Type :=
  BitString (P.lenU.eval N) × BitString (P.lenR.eval N) × BitString (P.lenW.eval N) ×
    BitString (P.lenSLB.eval N) × BitString (P.lenHash.eval N)

theorem protoRho_eval (P : CollapseParams) (N : ℕ) :
    P.protoRho.eval N =
      P.lenU.eval N + P.lenR.eval N + P.lenW.eval N + P.lenSLB.eval N + P.lenHash.eval N := by
  simp [CollapseParams.protoRho_eq]

/-- Exact equivalence between `BitString (P.protoRho.eval N)` and `CoinTuple P N`. -/
@[expose] noncomputable def coinEquiv (P : CollapseParams) (N : ℕ) :
    BitString (P.protoRho.eval N) ≃ CoinTuple P N :=
  (castBits (protoRho_eval P N)).trans <|
  (splitEquiv (P.lenU.eval N + P.lenR.eval N + P.lenW.eval N + P.lenSLB.eval N)
    (P.lenHash.eval N)).trans <|
  ((splitEquiv (P.lenU.eval N + P.lenR.eval N + P.lenW.eval N) (P.lenSLB.eval N)).trans <|
    ((splitEquiv (P.lenU.eval N + P.lenR.eval N) (P.lenW.eval N)).trans <|
      (splitEquiv (P.lenU.eval N) (P.lenR.eval N)).prodCongr (Equiv.refl _)).prodCongr
      (Equiv.refl _)).prodCongr (Equiv.refl _) |>.trans <|
  { toFun := fun ((((cu, cr), cw), cslb), chash) => (cu, cr, cw, cslb, chash)
    invFun := fun (cu, cr, cw, cslb, chash) => ((((cu, cr), cw), cslb), chash)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem ofFn_coinEquiv (P : CollapseParams) (N : ℕ) (c : BitString (P.protoRho.eval N)) :
    let t := coinEquiv P N c
    List.ofFn c = List.ofFn t.1 ++ List.ofFn t.2.1 ++ List.ofFn t.2.2.1 ++
      List.ofFn t.2.2.2.1 ++ List.ofFn t.2.2.2.2 := by
  set c' := castBits (protoRho_eval P N) c
  rw [← ofFn_castBits (protoRho_eval P N) c]
  change List.ofFn c' = _
  rw [ofFn_splitEquiv _ _ c', ofFn_splitEquiv _ _ (splitEquiv _ _ c').1,
    ofFn_splitEquiv _ _ (splitEquiv _ _ (splitEquiv _ _ c').1).1,
    ofFn_splitEquiv _ _ (splitEquiv _ _ (splitEquiv _ _ (splitEquiv _ _ c').1).1).1]
  rfl

section Bounds

variable (G : AuxInputFunction)
variable (R₀ : NonadaptiveOraclePPT (List Bool) Bool encBits encBool)
variable (q₀ : Polynomial ℕ)

/-- Extract the `s`-th run block `BitString cR` from `cr : BitString lenR`. -/
@[expose] noncomputable def runBlock (N : ℕ)
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval N))
    (s : Fin ((paramsOf R₀ q₀).SPoly.eval N)) :
    BitString ((paramsOf R₀ q₀).cRPoly.eval N) :=
  BitString.block (castBits (by simp [CollapseParams.lenR_eq]) cr) s

theorem ofFn_runBlock (N : ℕ) (cr : BitString ((paramsOf R₀ q₀).lenR.eval N))
    (s : Fin ((paramsOf R₀ q₀).SPoly.eval N)) :
    List.ofFn (runBlock R₀ q₀ N cr s) =
      listRow ((paramsOf R₀ q₀).cRPoly.eval N) s.val (List.ofFn cr) := by
  dsimp only [runBlock]
  rw [← ofFn_castBits (by simp [CollapseParams.lenR_eq] :
      (paramsOf R₀ q₀).lenR.eval N =
        (paramsOf R₀ q₀).SPoly.eval N * (paramsOf R₀ q₀).cRPoly.eval N) cr,
    listRow_eq_ofFn, BitString.ofList_ofFn]

/-- Extract the `slot`-th SLB seed block from `cslb : BitString lenSLB`. -/
@[expose] noncomputable def slbBlock (N : ℕ)
    (cslb : BitString ((paramsOf R₀ q₀).lenSLB.eval N))
    (slot : Fin ((paramsOf R₀ q₀).numSLBPoly.eval N)) :
    BitString ((paramsOf R₀ q₀).slbSeedSlotPoly.eval N) :=
  BitString.block (castBits (by simp [CollapseParams.lenSLB_eq]) cslb) slot

theorem ofFn_slbBlock (N : ℕ) (cslb : BitString ((paramsOf R₀ q₀).lenSLB.eval N))
    (slot : Fin ((paramsOf R₀ q₀).numSLBPoly.eval N)) :
    List.ofFn (slbBlock R₀ q₀ N cslb slot) =
      listRow ((paramsOf R₀ q₀).slbSeedSlotPoly.eval N) slot.val (List.ofFn cslb) := by
  dsimp only [slbBlock]
  rw [← ofFn_castBits (by simp [CollapseParams.lenSLB_eq] :
      (paramsOf R₀ q₀).lenSLB.eval N =
        (paramsOf R₀ q₀).numSLBPoly.eval N * (paramsOf R₀ q₀).slbSeedSlotPoly.eval N) cslb,
    listRow_eq_ofFn, BitString.ofList_ofFn]

theorem coinSlices_ofFn (N : ℕ) (c : BitString ((paramsOf R₀ q₀).protoRho.eval N)) :
    let P := paramsOf R₀ q₀
    let t := coinEquiv P N c
    coinU R₀ q₀ N (List.ofFn c) = List.ofFn t.1 ∧
    coinR R₀ q₀ N (List.ofFn c) = List.ofFn t.2.1 ∧
    coinW R₀ q₀ N (List.ofFn c) = List.ofFn t.2.2.1 ∧
    coinSLB R₀ q₀ N (List.ofFn c) = List.ofFn t.2.2.2.1 ∧
    coinHash R₀ q₀ N (List.ofFn c) = List.ofFn t.2.2.2.2 := by
  dsimp only
  let P := paramsOf R₀ q₀
  let t := coinEquiv P N c
  have hof : List.ofFn c =
      List.ofFn t.1 ++ List.ofFn t.2.1 ++ List.ofFn t.2.2.1 ++
      List.ofFn t.2.2.2.1 ++ List.ofFn t.2.2.2.2 := ofFn_coinEquiv P N c
  have h1 : (List.ofFn t.1).length = P.lenU.eval N := by simp
  have h2 : (List.ofFn t.2.1).length = P.lenR.eval N := by simp
  have h3 : (List.ofFn t.2.2.1).length = P.lenW.eval N := by simp
  have h4 : (List.ofFn t.2.2.2.1).length = P.lenSLB.eval N := by simp
  have h5 : (List.ofFn t.2.2.2.2).length = P.lenHash.eval N := by simp
  have h12 : (List.ofFn t.1 ++ List.ofFn t.2.1).length = P.lenU.eval N + P.lenR.eval N := by
    simp [h1, h2]
  have h123 : (List.ofFn t.1 ++ List.ofFn t.2.1 ++ List.ofFn t.2.2.1).length =
      P.lenU.eval N + P.lenR.eval N + P.lenW.eval N := by
    simp only [List.length_append, h1, h2, h3]
  have h1234 : (List.ofFn t.1 ++ List.ofFn t.2.1 ++ List.ofFn t.2.2.1 ++
      List.ofFn t.2.2.2.1).length =
      P.lenU.eval N + P.lenR.eval N + P.lenW.eval N + P.lenSLB.eval N := by
    simp only [List.length_append, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (List.ofFn c).take (P.lenU.eval N) = List.ofFn t.1
    rw [hof, List.append_assoc, List.append_assoc, List.append_assoc]
    exact List.take_left' h1
  · change ((List.ofFn c).drop (P.lenU.eval N)).take (P.lenR.eval N) = List.ofFn t.2.1
    rw [hof, List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' h1]
    exact List.take_left' h2
  · change ((List.ofFn c).drop (P.lenU.eval N + P.lenR.eval N)).take (P.lenW.eval N) =
      List.ofFn t.2.2.1
    have hrew : List.ofFn c = (List.ofFn t.1 ++ List.ofFn t.2.1) ++
        (List.ofFn t.2.2.1 ++ (List.ofFn t.2.2.2.1 ++ List.ofFn t.2.2.2.2)) := by
      rw [hof]; simp [List.append_assoc]
    rw [hrew, List.drop_left' h12, List.take_left' h3]
  · change ((List.ofFn c).drop (P.lenU.eval N + P.lenR.eval N + P.lenW.eval N)).take
      (P.lenSLB.eval N) = List.ofFn t.2.2.2.1
    have hrew : List.ofFn c = (List.ofFn t.1 ++ List.ofFn t.2.1 ++ List.ofFn t.2.2.1) ++
        (List.ofFn t.2.2.2.1 ++ List.ofFn t.2.2.2.2) := by
      rw [hof]; simp [List.append_assoc]
    rw [hrew, List.drop_left' h123, List.take_left' h4]
  · change ((List.ofFn c).drop (P.lenU.eval N + P.lenR.eval N + P.lenW.eval N +
      P.lenSLB.eval N)).take (P.lenHash.eval N) = List.ofFn t.2.2.2.2
    rw [hof, List.drop_left' h1234, List.take_of_length_le h5.le]

theorem extractU_lt_K (N : ℕ) (c_u : List Bool) :
    extractU R₀ q₀ N c_u < (paramsOf R₀ q₀).K N := by
  have h1 := BitString.binaryValue_lt_two_pow (c_u.take ((paramsOf R₀ q₀).bK N))
  have h2 : (c_u.take ((paramsOf R₀ q₀).bK N)).length ≤ (paramsOf R₀ q₀).bK N :=
    List.length_take_le _ _
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

/-- Uniformity of `extractU` over `Fin (P.K N)`. -/
theorem card_filter_extractU (N : ℕ) (pred : Fin ((paramsOf R₀ q₀).K N) → Prop)
    [DecidablePred pred] :
    #{cu : BitString ((paramsOf R₀ q₀).lenU.eval N) |
        pred ⟨extractU R₀ q₀ N (List.ofFn cu), extractU_lt_K R₀ q₀ N _⟩} =
      2 ^ ((paramsOf R₀ q₀).lenU.eval N - (paramsOf R₀ q₀).bK N) *
        #{u : Fin ((paramsOf R₀ q₀).K N) | pred u} := by
  classical
  let P := paramsOf R₀ q₀
  have hle : P.bK N ≤ P.lenU.eval N := P.bK_le_bKPoly N
  have hbv : ∀ v : BitString (P.bK N), BitString.binaryValue (List.ofFn v) < P.K N := fun v => by
    simpa [CollapseParams.K_eq] using BitString.binaryValue_lt_two_pow (List.ofFn v)
  have htake : #{cu : BitString (P.lenU.eval N) |
        pred ⟨extractU R₀ q₀ N (List.ofFn cu), extractU_lt_K R₀ q₀ N _⟩} =
      2 ^ (P.lenU.eval N - P.bK N) *
        #{v : BitString (P.bK N) | pred ⟨BitString.binaryValue (List.ofFn v), hbv v⟩} := by
    have hstep := BitString.card_filter_take hle (fun l : List Bool =>
      ∃ h : BitString.binaryValue l < P.K N, pred ⟨BitString.binaryValue l, h⟩)
    have hlhs : #{cu : BitString (P.lenU.eval N) |
          pred ⟨extractU R₀ q₀ N (List.ofFn cu), extractU_lt_K R₀ q₀ N _⟩} =
        #{cu : BitString (P.lenU.eval N) |
          ∃ h : BitString.binaryValue ((List.ofFn cu).take (P.bK N)) < P.K N,
            pred ⟨BitString.binaryValue ((List.ofFn cu).take (P.bK N)), h⟩} :=
      congrArg Finset.card (by
        ext cu
        rw [mem_filter, mem_filter]
        simp only [mem_univ, true_and, extractU_eq, P]
        exact ⟨fun hp => ⟨extractU_lt_K R₀ q₀ N _, hp⟩, fun ⟨_, hp⟩ => hp⟩)
    have hrhs : #{v : BitString (P.bK N) |
          ∃ h : BitString.binaryValue (List.ofFn v) < P.K N,
            pred ⟨BitString.binaryValue (List.ofFn v), h⟩} =
        #{v : BitString (P.bK N) | pred ⟨BitString.binaryValue (List.ofFn v), hbv v⟩} :=
      congrArg Finset.card (by
        ext v
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨hbv v, hp⟩⟩)
    rw [hlhs, hstep, hrhs]
  have hbij : #{v : BitString (P.bK N) | pred ⟨BitString.binaryValue (List.ofFn v), hbv v⟩} =
      #{u : Fin (P.K N) | pred u} := by
    let e : BitString (P.bK N) ≃ Fin (P.K N) :=
      { toFun := fun v => ⟨BitString.binaryValue (List.ofFn v), hbv v⟩
        invFun := fun u => BitString.ofList (P.bK N) (BitString.binaryWord (P.bK N) u.val)
        left_inv := fun v => by
          dsimp only
          have hlt : BitString.binaryValue (List.ofFn v) < 2 ^ P.bK N := hbv v
          have hlen : (BitString.binaryWord (P.bK N) (BitString.binaryValue (List.ofFn v))).length =
              (List.ofFn v).length := by
            rw [BitString.length_binaryWord hlt, List.length_ofFn]
          have heq : BitString.binaryWord (P.bK N) (BitString.binaryValue (List.ofFn v)) =
              List.ofFn v :=
            BitString.binaryValue_injective_of_length_eq hlen (BitString.binaryValue_binaryWord _ _)
          rw [heq, BitString.ofList_ofFn]
        right_inv := fun u => by
          ext
          dsimp only
          have hlen : (BitString.binaryWord (P.bK N) u.val).length = P.bK N :=
            BitString.length_binaryWord u.isLt
          have hof : List.ofFn (BitString.ofList (P.bK N) (BitString.binaryWord (P.bK N) u.val)) =
              BitString.binaryWord (P.bK N) u.val := by
            refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
            simp [BitString.ofList, List.getD_eq_getElem?_getD, hi2]
          rw [hof, BitString.binaryValue_binaryWord] }
    exact card_filter_equiv e _ _ (fun _ => Iff.rfl)
  have hres := htake.trans (congrArg (2 ^ (P.lenU.eval N - P.bK N) * ·) hbij)
  convert hres

theorem card_coinTuple (P : CollapseParams) (N : ℕ) :
    Fintype.card (CoinTuple P N) = 2 ^ P.protoRho.eval N := by
  rw [← Fintype.card_congr (coinEquiv P N)]
  simp [Fintype.card_fin, Fintype.card_bool]

theorem card_coinTuple_mul (P : CollapseParams) (N : ℕ) :
    2 ^ P.protoRho.eval N =
      2 ^ P.lenU.eval N * 2 ^ P.lenR.eval N * 2 ^ P.lenW.eval N *
        2 ^ P.lenSLB.eval N * 2 ^ P.lenHash.eval N := by
  rw [protoRho_eval, pow_add, pow_add, pow_add, pow_add]

/-! ### Concentration Bounds on `c_r` and `c_w` -/

/-- Number of Heavy queries in amplified run `r`. -/
@[expose] noncomputable def heavyCountR (x : List Bool) (u : ℕ)
    (r : BitString ((paramsOf R₀ q₀).cRPoly.eval x.length)) : ℕ := by
  classical
  exact #{j : Fin ((paramsOf R₀ q₀).qNumPoly.eval x.length) |
    ∃ y, queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ isHeavy G R₀ q₀ x u y}

theorem heavyCountR_eq (x : List Bool) (u : ℕ)
    (r : BitString ((paramsOf R₀ q₀).cRPoly.eval x.length)) :
    heavyCountR G R₀ q₀ x u r =
      let _ := Classical.propDecidable
      #{j : Fin ((paramsOf R₀ q₀).qNumPoly.eval x.length) |
        ∃ y, queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ isHeavy G R₀ q₀ x u y} := by
  classical
  simp only [heavyCountR]
  congr 1
  ext j
  simp

/-- Number of Gray queries in amplified run `r`. -/
@[expose] noncomputable def grayCountR (x : List Bool) (u : ℕ)
    (r : BitString ((paramsOf R₀ q₀).cRPoly.eval x.length)) : ℕ := by
  classical
  exact #{j : Fin ((paramsOf R₀ q₀).qNumPoly.eval x.length) |
    ∃ y, queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ isGray G R₀ q₀ x u y}

theorem grayCountR_eq (x : List Bool) (u : ℕ)
    (r : BitString ((paramsOf R₀ q₀).cRPoly.eval x.length)) :
    grayCountR G R₀ q₀ x u r =
      let _ := Classical.propDecidable
      #{j : Fin ((paramsOf R₀ q₀).qNumPoly.eval x.length) |
        ∃ y, queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ isGray G R₀ q₀ x u y} := by
  classical
  simp only [grayCountR]
  congr 1
  ext j
  simp

/-- Indicator of whether secret seed `w` emits a Heavy query. -/
@[expose] noncomputable def heavyIndW (x : List Bool) (u : ℕ)
    (w : BitString ((paramsOf R₀ q₀).D x.length)) : ℕ := by
  classical
  exact if ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isHeavy G R₀ q₀ x u y then 1 else 0

theorem heavyIndW_eq (x : List Bool) (u : ℕ)
    (w : BitString ((paramsOf R₀ q₀).D x.length)) :
    heavyIndW G R₀ q₀ x u w =
      let _ := Classical.propDecidable
      if ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isHeavy G R₀ q₀ x u y then 1 else 0 := by
  classical
  simp only [heavyIndW]
  split_ifs <;> rfl

/-- Indicator of whether secret seed `w` emits a Gray query. -/
@[expose] noncomputable def grayIndW (x : List Bool) (u : ℕ)
    (w : BitString ((paramsOf R₀ q₀).D x.length)) : ℕ := by
  classical
  exact if ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y then 1 else 0

theorem grayIndW_eq (x : List Bool) (u : ℕ)
    (w : BitString ((paramsOf R₀ q₀).D x.length)) :
    grayIndW G R₀ q₀ x u w =
      let _ := Classical.propDecidable
      if ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y then 1 else 0 := by
  classical
  simp only [grayIndW]
  split_ifs <;> rfl

/-- Heavy probability `p_H = Pr_w[emit x w is Heavy]`. -/
@[expose] noncomputable def pHeavy (x : List Bool) (u : ℕ) : ℝ :=
  ((∑ w : BitString ((paramsOf R₀ q₀).D x.length), (heavyIndW G R₀ q₀ x u w : ℝ)) /
    (2 ^ (paramsOf R₀ q₀).D x.length : ℝ))

theorem sum_heavyCountR_eq (x : List Bool) (u : ℕ) :
    (∑ r : BitString ((paramsOf R₀ q₀).cRPoly.eval x.length), (heavyCountR G R₀ q₀ x u r : ℝ)) /
      (2 ^ (paramsOf R₀ q₀).cRPoly.eval x.length : ℝ) =
      ((paramsOf R₀ q₀).Qpow x.length : ℝ) * pHeavy G R₀ q₀ x u := by
  classical
  let P := paramsOf R₀ q₀
  let N := x.length
  have hsum_nat : (∑ r : BitString (P.cRPoly.eval N), heavyCountR G R₀ q₀ x u r) =
      ∑ w : BitString (P.D N), heavyIndW G R₀ q₀ x u w := by
    have h1 := sum_queryAt_eq_card_emit R₀ q₀ x (isHeavy G R₀ q₀ x u)
    have hlhs : (∑ r : BitString (P.cRPoly.eval N), heavyCountR G R₀ q₀ x u r) =
        ∑ r : BitString (P.cRPoly.eval N), #{j : Fin (P.qNumPoly.eval N) |
          ∃ y, queryAt R₀ q₀ x (List.ofFn r) j.val = some y ∧ isHeavy G R₀ q₀ x u y} := by
      refine sum_congr rfl fun r _ => ?_
      dsimp only [heavyCountR]
    have hrhs : (∑ w : BitString (P.D N), heavyIndW G R₀ q₀ x u w) =
        #{w : BitString (P.D N) |
          ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isHeavy G R₀ q₀ x u y} := by
      dsimp only [heavyIndW]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hlhs, hrhs]
    exact h1
  have hsum_real : (∑ r : BitString (P.cRPoly.eval N), (heavyCountR G R₀ q₀ x u r : ℝ)) =
      ∑ w : BitString (P.D N), (heavyIndW G R₀ q₀ x u w : ℝ) := by
    exact_mod_cast hsum_nat
  have hD : (2 ^ P.D N : ℝ) = (P.Qpow N : ℝ) * (2 ^ P.cRPoly.eval N : ℝ) := by
    have : 2 ^ P.D N = P.Qpow N * 2 ^ P.cRPoly.eval N := by
      simp [CollapseParams.D_eq, CollapseParams.Qpow_eq, pow_add, mul_comm]
    exact_mod_cast this
  rw [pHeavy, hsum_real, hD]
  have hQpos : (0 : ℝ) < P.Qpow N := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hcpos : (0 : ℝ) < 2 ^ P.cRPoly.eval N := by positivity
  field_simp
  ring

private theorem lenR_eval_eq (N : ℕ) :
    (paramsOf R₀ q₀).lenR.eval N =
      (paramsOf R₀ q₀).SPoly.eval N * (paramsOf R₀ q₀).cRPoly.eval N := by
  simp [CollapseParams.lenR_eq]

private theorem card_filter_runBlock (N : ℕ)
    (q : (Fin ((paramsOf R₀ q₀).SPoly.eval N) →
      BitString ((paramsOf R₀ q₀).cRPoly.eval N)) → Prop) [DecidablePred q] :
    #{cr : BitString ((paramsOf R₀ q₀).lenR.eval N) |
        q (fun s => runBlock R₀ q₀ N cr s)} =
      #{ω : Fin ((paramsOf R₀ q₀).SPoly.eval N) →
        BitString ((paramsOf R₀ q₀).cRPoly.eval N) | q ω} := by
  classical
  let e : BitString ((paramsOf R₀ q₀).lenR.eval N) ≃
      (Fin ((paramsOf R₀ q₀).SPoly.eval N) → BitString ((paramsOf R₀ q₀).cRPoly.eval N)) :=
    (castBits (lenR_eval_eq R₀ q₀ N)).trans BitString.blocksEquiv
  exact card_filter_equiv e _ _ (fun _ => Iff.rfl)

/-- Chebyshev bound for `E₁`: `|(∑_s H(r_s)) - S * Qpow * p_H| ≥ S / 100` has prob `≤ 1/50`. -/
theorem card_badE1_le (x : List Bool) (u : ℕ) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let S := P.SPoly.eval N
    let _ := Classical.decPred fun cr : BitString (P.lenR.eval N) =>
      (S : ℝ) / 100 ≤ |(∑ s : Fin S,
        (heavyCountR G R₀ q₀ x u (runBlock R₀ q₀ N cr s) : ℝ)) -
        (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u|
    50 * #{cr : BitString (P.lenR.eval N) |
        (S : ℝ) / 100 ≤ |(∑ s : Fin S,
          (heavyCountR G R₀ q₀ x u (runBlock R₀ q₀ N cr s) : ℝ)) -
          (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u|} ≤
      2 ^ P.lenR.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let N := x.length
  let S := P.SPoly.eval N
  let cR := P.cRPoly.eval N
  have hlenR : P.lenR.eval N = S * cR := lenR_eval_eq R₀ q₀ N
  have hcheb := chebyshev_iid_real (α := BitString cR) (P.SPoly_pos N)
    (fun r => (heavyCountR G R₀ q₀ x u r : ℝ)) (P.Qpow N : ℝ)
    (fun r => ⟨Nat.cast_nonneg _, by
      have h1 : heavyCountR G R₀ q₀ x u r ≤ P.qNumPoly.eval N := by
        rw [heavyCountR_eq]
        calc _ ≤ #(univ : Finset (Fin (P.qNumPoly.eval N))) := card_le_univ _
          _ = P.qNumPoly.eval N := by simp
      have h2 := (P.qNum_lt_Qpow N).le
      exact_mod_cast h1.trans h2⟩)
    (ε := (1 : ℝ) / 100) (by norm_num)
  have hcard_eq : #{cr : BitString (P.lenR.eval N) |
        (S : ℝ) / 100 ≤ |(∑ s : Fin S,
          (heavyCountR G R₀ q₀ x u (runBlock R₀ q₀ N cr s) : ℝ)) -
          (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u|} =
      #{ω : Fin S → BitString cR |
        (S : ℝ) * ((1 : ℝ) / 100) ≤ |(∑ s : Fin S, (heavyCountR G R₀ q₀ x u (ω s) : ℝ)) -
          (S : ℝ) * ((∑ r : BitString cR, (heavyCountR G R₀ q₀ x u r : ℝ)) /
            Fintype.card (BitString cR))|} := by
    have hcard_cR : (Fintype.card (BitString cR) : ℝ) = (2 ^ cR : ℝ) := by
      simp [Fintype.card_fin, Fintype.card_bool]
    have hmean : (∑ r : BitString cR, (heavyCountR G R₀ q₀ x u r : ℝ)) /
        Fintype.card (BitString cR) = (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u := by
      rw [hcard_cR]
      exact sum_heavyCountR_eq G R₀ q₀ x u
    rw [card_filter_runBlock R₀ q₀ N (fun ω =>
      (S : ℝ) / 100 ≤ |(∑ s : Fin S, (heavyCountR G R₀ q₀ x u (ω s) : ℝ)) -
        (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u|)]
    congr 1; ext ω
    simp only [mem_filter, mem_univ, true_and, hmean, mul_assoc, mul_one_div]
  have hbound_real : (50 : ℝ) * (#{cr : BitString (P.lenR.eval N) |
        (S : ℝ) / 100 ≤ |(∑ s : Fin S,
          (heavyCountR G R₀ q₀ x u (runBlock R₀ q₀ N cr s) : ℝ)) -
          (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u|} : ℝ) ≤ (2 ^ P.lenR.eval N : ℝ) := by
    rw [hcard_eq]
    have hpow : (Fintype.card (BitString cR) : ℝ) ^ S = (2 ^ P.lenR.eval N : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hlenR, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [← pow_mul, mul_comm]
    rw [hpow] at hcheb
    have hcoef : 50 * ((P.Qpow N : ℝ) ^ 2 / ((S : ℝ) * ((1 : ℝ) / 100) ^ 2)) ≤ 1 := by
      let QubN : ℕ := P.QubPoly.eval N
      have hQle : (P.Qpow N : ℝ) ≤ (QubN : ℝ) := by exact_mod_cast P.Qpow_le_Qub N
      have hS_eq : (S : ℝ) = 500000 * (QubN : ℝ) ^ 2 := by
        have : S = 500000 * QubN ^ 2 := by
          simp [S, QubN, CollapseParams.SPoly_eq]
        exact_mod_cast this
      have hQpos : (0 : ℝ) < (QubN : ℝ) := by
        have hq := P.qPoly_pos N
        have hQub_pos : 0 < QubN := by
          simp only [QubN, CollapseParams.QubPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
          positivity
        exact_mod_cast hQub_pos
      rw [hS_eq]
      have hden : (0 : ℝ) < 500000 * (QubN : ℝ) ^ 2 * ((1 : ℝ) / 100) ^ 2 := by positivity
      rw [mul_div_assoc', div_le_one hden]
      nlinarith [sq_nonneg ((QubN : ℝ) - (P.Qpow N : ℝ))]
    calc (50 : ℝ) * _ ≤ 50 * ((P.Qpow N : ℝ) ^ 2 / ((S : ℝ) * ((1 : ℝ) / 100) ^ 2) *
            (2 ^ P.lenR.eval N : ℝ)) := by gcongr
      _ = (50 * ((P.Qpow N : ℝ) ^ 2 / ((S : ℝ) * ((1 : ℝ) / 100) ^ 2))) *
            (2 ^ P.lenR.eval N : ℝ) := by ring
      _ ≤ 1 * (2 ^ P.lenR.eval N : ℝ) := by gcongr
      _ = (2 ^ P.lenR.eval N : ℝ) := one_mul _
  have hnat : 50 * #{cr : BitString (P.lenR.eval N) |
        (S : ℝ) / 100 ≤ |(∑ s : Fin S,
          (heavyCountR G R₀ q₀ x u (runBlock R₀ q₀ N cr s) : ℝ)) -
          (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u|} ≤ 2 ^ P.lenR.eval N := by
    exact_mod_cast hbound_real
  convert hnat

/-- Markov bound for `E₂`: for good `u`, `100 * ∑_s G(r_s) ≥ S` has probability `≤ 1/200`. -/
theorem card_badE2_le (x : List Bool) {u : ℕ} (hgood : isGoodU G R₀ q₀ x u) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let S := P.SPoly.eval N
    let _ := Classical.decPred fun cr : BitString (P.lenR.eval N) =>
      S ≤ 100 * ∑ s : Fin S, grayCountR G R₀ q₀ x u (runBlock R₀ q₀ N cr s)
    200 * #{cr : BitString (P.lenR.eval N) |
        S ≤ 100 * ∑ s : Fin S, grayCountR G R₀ q₀ x u (runBlock R₀ q₀ N cr s)} ≤
      2 ^ P.lenR.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let N := x.length
  set S := P.SPoly.eval N
  set cR := P.cRPoly.eval N
  have hS100 : S = 100 * (5000 * (P.QubPoly.eval N) ^ 2) := by
    simp [S, CollapseParams.SPoly_eq]; ring
  let t := 5000 * (P.QubPoly.eval N) ^ 2
  have hmark := markov_iid_nat (α := BitString cR) (P.SPoly_pos N) (grayCountR G R₀ q₀ x u) t
  have hsum_gray : 20000 * ∑ r : BitString cR, grayCountR G R₀ q₀ x u r ≤ 2 ^ cR := by
    have h1 := sum_queryAt_eq_card_emit R₀ q₀ x (isGray G R₀ q₀ x u)
    have h2 : ∑ r : BitString cR, grayCountR G R₀ q₀ x u r =
        #{w : BitString (P.D N) |
          ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y} := by
      rw [← h1]
      refine sum_congr rfl fun r _ => ?_
      dsimp only [grayCountR]
    have hD : 2 ^ P.D N = P.Qpow N * 2 ^ cR := by
      simp [CollapseParams.D_eq, CollapseParams.Qpow_eq, cR, pow_add, mul_comm]
    have hgood' : 20000 * P.Qpow N * #{w : BitString (P.D N) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y} ≤ 2 ^ P.D N := by
      rw [isGoodU_eq] at hgood
      convert hgood
    rw [h2]
    have hmul : P.Qpow N * (20000 * #{w : BitString (P.D N) |
        ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y}) ≤ P.Qpow N * 2 ^ cR := by
      rw [← hD]; linarith
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)
  have hcard_eq : #{cr : BitString (P.lenR.eval N) |
        S ≤ 100 * ∑ s : Fin S, grayCountR G R₀ q₀ x u (runBlock R₀ q₀ N cr s)} =
      #{ω : Fin S → BitString cR | t ≤ ∑ s : Fin S, grayCountR G R₀ q₀ x u (ω s)} := by
    rw [card_filter_runBlock R₀ q₀ N (fun ω =>
      S ≤ 100 * ∑ s : Fin S, grayCountR G R₀ q₀ x u (ω s))]
    congr 1; ext ω
    simp only [mem_filter, mem_univ, true_and, hS100]
    omega
  have htpos : 0 < t := by
    have := P.qPoly_pos N
    simp only [t, CollapseParams.QubPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
    positivity
  have hlenR : P.lenR.eval N = S * cR := lenR_eval_eq R₀ q₀ N
  have hpow : (Fintype.card (BitString cR)) ^ (S - 1) * 2 ^ cR = 2 ^ P.lenR.eval N := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← pow_succ, Nat.sub_add_cancel (P.SPoly_pos N), ← pow_mul, mul_comm, hlenR]
  have hmul : t * (200 * #{ω : Fin S → BitString cR |
      t ≤ ∑ s : Fin S, grayCountR G R₀ q₀ x u (ω s)}) ≤ t * 2 ^ P.lenR.eval N := by
    have h200 : 200 * (t * #{ω : Fin S → BitString cR |
        t ≤ ∑ s : Fin S, grayCountR G R₀ q₀ x u (ω s)}) ≤
        200 * (S * (Fintype.card (BitString cR)) ^ (S - 1) *
          ∑ r : BitString cR, grayCountR G R₀ q₀ x u r) :=
      Nat.mul_le_mul_left 200 hmark
    have hS200 : 200 * S = t * 20000 := by omega
    calc t * (200 * #{ω : Fin S → BitString cR |
            t ≤ ∑ s : Fin S, grayCountR G R₀ q₀ x u (ω s)})
        = 200 * (t * #{ω : Fin S → BitString cR |
            t ≤ ∑ s : Fin S, grayCountR G R₀ q₀ x u (ω s)}) := by ring
      _ ≤ (200 * S) * (Fintype.card (BitString cR)) ^ (S - 1) *
            ∑ r : BitString cR, grayCountR G R₀ q₀ x u r := by
          linarith
      _ = t * ((Fintype.card (BitString cR)) ^ (S - 1) *
            (20000 * ∑ r : BitString cR, grayCountR G R₀ q₀ x u r)) := by
          rw [hS200]; ring
      _ ≤ t * ((Fintype.card (BitString cR)) ^ (S - 1) * 2 ^ cR) :=
          Nat.mul_le_mul_left t (Nat.mul_le_mul_left _ hsum_gray)
      _ = t * 2 ^ P.lenR.eval N := by rw [hpow]
  have hres : 200 * #{cr : BitString (P.lenR.eval N) |
        S ≤ 100 * ∑ s : Fin S, grayCountR G R₀ q₀ x u (runBlock R₀ q₀ N cr s)} ≤
      2 ^ P.lenR.eval N := by
    rw [hcard_eq]
    exact Nat.le_of_mul_le_mul_left hmul htpos
  convert hres

/-- Extract the `t`-th secret `D`-bit seed as a `BitString (P.D N)` from `c_w`. -/
@[expose] noncomputable def secretWtBit (N : ℕ)
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval N))
    (t : Fin ((paramsOf R₀ q₀).TPoly.eval N)) :
    BitString ((paramsOf R₀ q₀).D N) :=
  BitString.block (BitString.ofList ((paramsOf R₀ q₀).TPoly.eval N * (paramsOf R₀ q₀).D N)
    (List.ofFn cw)) t

theorem ofFn_secretWtBit (N : ℕ) (cw : BitString ((paramsOf R₀ q₀).lenW.eval N))
    (t : Fin ((paramsOf R₀ q₀).TPoly.eval N)) :
    List.ofFn (secretWtBit R₀ q₀ N cw t) = secretWt R₀ q₀ N (List.ofFn cw) t.val := by
  let P := paramsOf R₀ q₀
  dsimp only [secretWtBit]
  rw [secretWt_eq, secretW_eq]
  rw [listRow_eq_ofFn (P.D N) t ((List.ofFn cw).take (P.TPoly.eval N * P.D N))]
  congr 1
  ext i
  have hlt : (finProdFinEquiv (t, i)).val < P.TPoly.eval N * P.D N :=
    (finProdFinEquiv (t, i)).isLt
  simp only [BitString.block, BitString.ofList, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hlt]

theorem card_filter_secretW (N : ℕ)
    (pred : BitString ((paramsOf R₀ q₀).TPoly.eval N * (paramsOf R₀ q₀).D N) → Prop)
    [DecidablePred pred] :
    #{cw : BitString ((paramsOf R₀ q₀).lenW.eval N) |
        pred (BitString.ofList ((paramsOf R₀ q₀).TPoly.eval N * (paramsOf R₀ q₀).D N)
          (List.ofFn cw))} =
      2 ^ ((paramsOf R₀ q₀).lenW.eval N -
        (paramsOf R₀ q₀).TPoly.eval N * (paramsOf R₀ q₀).D N) *
        #{W : BitString ((paramsOf R₀ q₀).TPoly.eval N * (paramsOf R₀ q₀).D N) | pred W} := by
  classical
  let P := paramsOf R₀ q₀
  have hle : P.TPoly.eval N * P.D N ≤ P.lenW.eval N := by
    simp only [CollapseParams.lenW_eq, Polynomial.eval_mul]
    exact Nat.mul_le_mul_left _ (P.D_le_DPoly N)
  have h1 := BitString.card_filter_take hle
    (fun l => pred (BitString.ofList (P.TPoly.eval N * P.D N) l))
  have hlhs : #{cw : BitString (P.lenW.eval N) |
        pred (BitString.ofList (P.TPoly.eval N * P.D N) (List.ofFn cw))} =
      #{cw : BitString (P.lenW.eval N) |
        pred (BitString.ofList (P.TPoly.eval N * P.D N)
          ((List.ofFn cw).take (P.TPoly.eval N * P.D N)))} := by
    congr 1
    ext cw
    simp only [mem_filter, mem_univ, true_and]
    have heq : BitString.ofList (P.TPoly.eval N * P.D N)
        ((List.ofFn cw).take (P.TPoly.eval N * P.D N)) =
        BitString.ofList (P.TPoly.eval N * P.D N) (List.ofFn cw) := by
      ext i
      simp [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]
    rw [heq]
  have hrhs : #{W : BitString (P.TPoly.eval N * P.D N) |
        pred (BitString.ofList (P.TPoly.eval N * P.D N) (List.ofFn W))} =
      #{W : BitString (P.TPoly.eval N * P.D N) | pred W} := by
    simp only [BitString.ofList_ofFn]
  have hres := hlhs.trans (h1.trans (congrArg (2 ^ (P.lenW.eval N - P.TPoly.eval N * P.D N) * ·)
    hrhs))
  convert hres

/-- Chebyshev bound for `E₃`: `|∑_t H(w_t) - T * p_H| ≥ T / deltaInv` has probability `≤ 1/100`. -/
theorem card_badE3_le (x : List Bool) (u : ℕ) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let T := P.TPoly.eval N
    let dI := P.deltaInvPoly.eval N
    let _ := Classical.decPred fun cw : BitString (P.lenW.eval N) =>
      (T : ℝ) / (dI : ℝ) ≤ |(∑ t : Fin T,
        (heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N cw t) : ℝ)) -
        (T : ℝ) * pHeavy G R₀ q₀ x u|
    100 * #{cw : BitString (P.lenW.eval N) |
        (T : ℝ) / (dI : ℝ) ≤ |(∑ t : Fin T,
          (heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N cw t) : ℝ)) -
          (T : ℝ) * pHeavy G R₀ q₀ x u|} ≤
      2 ^ P.lenW.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let N := x.length
  let T := P.TPoly.eval N
  let dI := P.deltaInvPoly.eval N
  have hdIpos : (0 : ℝ) < dI := by
    have := P.qPoly_pos N
    simp only [dI, CollapseParams.deltaInvPoly_eq, CollapseParams.QubPoly_eq, Polynomial.eval_mul,
      Polynomial.eval_C]
    positivity
  have hle : T * P.D N ≤ P.lenW.eval N := by
    simp only [CollapseParams.lenW_eq, Polynomial.eval_mul]
    exact Nat.mul_le_mul_left _ (P.D_le_DPoly N)
  have hcheb := chebyshev_iid_real (α := BitString (P.D N)) (P.TPoly_pos N)
    (fun w => (heavyIndW G R₀ q₀ x u w : ℝ)) (1 : ℝ)
    (fun w => ⟨Nat.cast_nonneg _, by dsimp only [heavyIndW]; split_ifs <;> norm_num⟩)
    (ε := (1 : ℝ) / dI) (by positivity)
  have hstep := card_filter_secretW R₀ q₀ N (fun W : BitString (T * P.D N) =>
    (T : ℝ) / (dI : ℝ) ≤ |(∑ t : Fin T, (heavyIndW G R₀ q₀ x u (BitString.block W t) : ℝ)) -
      (T : ℝ) * pHeavy G R₀ q₀ x u|)
  have hcard_W : #{W : BitString (T * P.D N) |
        (T : ℝ) / (dI : ℝ) ≤ |(∑ t : Fin T, (heavyIndW G R₀ q₀ x u (BitString.block W t) : ℝ)) -
          (T : ℝ) * pHeavy G R₀ q₀ x u|} =
      #{ω : Fin T → BitString (P.D N) |
        (T : ℝ) * ((1 : ℝ) / dI) ≤ |(∑ t : Fin T, (heavyIndW G R₀ q₀ x u (ω t) : ℝ)) -
          (T : ℝ) * ((∑ w : BitString (P.D N), (heavyIndW G R₀ q₀ x u w : ℝ)) /
            Fintype.card (BitString (P.D N)))|} := by
    have hcardD : (Fintype.card (BitString (P.D N)) : ℝ) = (2 ^ P.D N : ℝ) := by
      simp [Fintype.card_fin, Fintype.card_bool]
    let e : BitString (T * P.D N) ≃ (Fin T → BitString (P.D N)) := BitString.blocksEquiv
    refine card_filter_equiv e _ _ fun W => ?_
    simp only [pHeavy, hcardD, mul_one_div]
    rfl
  have h100_W : 100 * #{W : BitString (T * P.D N) |
        (T : ℝ) / (dI : ℝ) ≤ |(∑ t : Fin T, (heavyIndW G R₀ q₀ x u (BitString.block W t) : ℝ)) -
          (T : ℝ) * pHeavy G R₀ q₀ x u|} ≤ 2 ^ (T * P.D N) := by
    have hreal : (100 : ℝ) * (#{W : BitString (T * P.D N) |
          (T : ℝ) / (dI : ℝ) ≤ |(∑ t : Fin T, (heavyIndW G R₀ q₀ x u (BitString.block W t) : ℝ)) -
            (T : ℝ) * pHeavy G R₀ q₀ x u|} : ℝ) ≤ (2 ^ (T * P.D N) : ℝ) := by
      rw [hcard_W]
      have hpow : (Fintype.card (BitString (P.D N)) : ℝ) ^ T = (2 ^ (T * P.D N) : ℝ) := by
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
          Nat.cast_ofNat]
        rw [← pow_mul, mul_comm]
      rw [hpow] at hcheb
      have hTge : 100 * (dI : ℝ) ^ 2 ≤ (T : ℝ) := by
        have : 100 * dI ^ 2 ≤ T := by
          simp only [T, dI, CollapseParams.TPoly_eq, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow]
          omega
        exact_mod_cast this
      have hcoef : 100 * ((1 : ℝ) ^ 2 / ((T : ℝ) * ((1 : ℝ) / dI) ^ 2)) ≤ 1 := by
        have hden : (0 : ℝ) < (T : ℝ) * ((1 : ℝ) / dI) ^ 2 := by
          have : (0 : ℝ) < T := by exact_mod_cast P.TPoly_pos N
          positivity
        rw [one_pow, mul_div_assoc', mul_one, div_le_one hden]
        have : (100 : ℝ) ≤ (T : ℝ) / (dI : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          exact hTge
        have heq : (T : ℝ) * ((1 : ℝ) / dI) ^ 2 = (T : ℝ) / (dI : ℝ) ^ 2 := by
          field_simp
        linarith
      calc (100 : ℝ) * _ ≤ 100 * ((1 : ℝ) ^ 2 / ((T : ℝ) * ((1 : ℝ) / dI) ^ 2) *
              (2 ^ (T * P.D N) : ℝ)) := by gcongr
        _ = (100 * ((1 : ℝ) ^ 2 / ((T : ℝ) * ((1 : ℝ) / dI) ^ 2))) *
              (2 ^ (T * P.D N) : ℝ) := by ring
        _ ≤ 1 * (2 ^ (T * P.D N) : ℝ) := by gcongr
        _ = (2 ^ (T * P.D N) : ℝ) := one_mul _
    exact_mod_cast hreal
  have hpowW : 2 ^ P.lenW.eval N = 2 ^ (P.lenW.eval N - T * P.D N) * 2 ^ (T * P.D N) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hres : 100 * #{cw : BitString (P.lenW.eval N) |
        (T : ℝ) / (dI : ℝ) ≤ |(∑ t : Fin T,
          (heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N cw t) : ℝ)) -
          (T : ℝ) * pHeavy G R₀ q₀ x u|} ≤ 2 ^ P.lenW.eval N := by
    have heq_f : #{cw : BitString (P.lenW.eval N) |
          (T : ℝ) / (dI : ℝ) ≤ |(∑ t : Fin T,
            (heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N cw t) : ℝ)) -
            (T : ℝ) * pHeavy G R₀ q₀ x u|} =
        #{cw : BitString (P.lenW.eval N) |
          (T : ℝ) / (dI : ℝ) ≤ |(∑ t : Fin T,
            (heavyIndW G R₀ q₀ x u
              (BitString.block (BitString.ofList (T * P.D N) (List.ofFn cw)) t) : ℝ)) -
            (T : ℝ) * pHeavy G R₀ q₀ x u|} := by
      congr 1
    rw [heq_f, hstep, hpowW]
    calc 100 * (2 ^ (P.lenW.eval N - T * P.D N) * _)
        = 2 ^ (P.lenW.eval N - T * P.D N) * (100 * _) := by ring
      _ ≤ 2 ^ (P.lenW.eval N - T * P.D N) * 2 ^ (T * P.D N) := Nat.mul_le_mul_left _ h100_W
  convert hres

/-- Markov bound for `E₃'`: for good `u`, `200 * Qpow * ∑_t G(w_t) ≥ T` has probability `≤ 1/50`. -/
theorem card_badE3'_le (x : List Bool) {u : ℕ} (hgood : isGoodU G R₀ q₀ x u) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let T := P.TPoly.eval N
    let _ := Classical.decPred fun cw : BitString (P.lenW.eval N) =>
      T ≤ 200 * P.Qpow N * ∑ t : Fin T, grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N cw t)
    50 * #{cw : BitString (P.lenW.eval N) |
        T ≤ 200 * P.Qpow N * ∑ t : Fin T, grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N cw t)} ≤
      2 ^ P.lenW.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let N := x.length
  let T := P.TPoly.eval N
  let q200 := 200 * P.Qpow N
  let thr := T / q200
  have hQpos : 0 < P.Qpow N := Nat.two_pow_pos _
  have hq200pos : 0 < q200 := by positivity
  have hTbig : 2 * q200 ≤ T := by
    have hQub := P.Qpow_le_Qub N
    have hq1 : 1 ≤ P.QubPoly.eval N := by
      have := P.qPoly_pos N
      simp only [CollapseParams.QubPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
      omega
    have hTge : 100 * (200 * P.QubPoly.eval N) ^ 2 ≤ T := by
      simp only [T, CollapseParams.TPoly_eq, CollapseParams.deltaInvPoly_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      omega
    have hsq : P.QubPoly.eval N ≤ (P.QubPoly.eval N) ^ 2 := by nlinarith
    have hexp : (200 * P.QubPoly.eval N) ^ 2 = 40000 * (P.QubPoly.eval N) ^ 2 := by ring
    dsimp only [q200]
    nlinarith
  have hthr_ge : T ≤ 2 * (q200 * thr) := by
    have hdiv := Nat.div_add_mod T q200
    have hmod := Nat.mod_lt T hq200pos
    have h1 : 1 ≤ thr := Nat.div_pos (by omega) hq200pos
    have hqle : q200 ≤ q200 * thr := Nat.le_mul_of_pos_right _ h1
    dsimp only [thr] at h1 hqle ⊢
    omega
  have hle : T * P.D N ≤ P.lenW.eval N := by
    simp only [CollapseParams.lenW_eq, Polynomial.eval_mul]
    exact Nat.mul_le_mul_left _ (P.D_le_DPoly N)
  have hstep := card_filter_secretW R₀ q₀ N (fun W : BitString (T * P.D N) =>
    T ≤ q200 * ∑ t : Fin T, grayIndW G R₀ q₀ x u (BitString.block W t))
  have hmark := markov_iid_nat (α := BitString (P.D N)) (P.TPoly_pos N) (grayIndW G R₀ q₀ x u) thr
  have hsum_gray : 20000 * P.Qpow N * ∑ w : BitString (P.D N), grayIndW G R₀ q₀ x u w ≤
      2 ^ P.D N := by
    have hsum : ∑ w : BitString (P.D N), grayIndW G R₀ q₀ x u w =
        #{w : BitString (P.D N) |
          ∃ y, emit R₀ q₀ x (List.ofFn w) = some y ∧ isGray G R₀ q₀ x u y} := by
      dsimp only [grayIndW]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum]
    rw [isGoodU_eq] at hgood
    convert hgood
  have hcard_le : #{W : BitString (T * P.D N) |
        T ≤ q200 * ∑ t : Fin T, grayIndW G R₀ q₀ x u (BitString.block W t)} ≤
      #{ω : Fin T → BitString (P.D N) | thr ≤ ∑ t : Fin T, grayIndW G R₀ q₀ x u (ω t)} := by
    let e : BitString (T * P.D N) ≃ (Fin T → BitString (P.D N)) := BitString.blocksEquiv
    calc #{W : BitString (T * P.D N) |
            T ≤ q200 * ∑ t : Fin T, grayIndW G R₀ q₀ x u (BitString.block W t)}
        ≤ #{W : BitString (T * P.D N) |
            thr ≤ ∑ t : Fin T, grayIndW G R₀ q₀ x u (BitString.block W t)} := by
          refine card_le_card fun W hW => ?_
          rw [mem_filter] at hW ⊢
          refine ⟨mem_univ _, ?_⟩
          exact Nat.div_le_of_le_mul hW.2
      _ = #{ω : Fin T → BitString (P.D N) | thr ≤ ∑ t : Fin T, grayIndW G R₀ q₀ x u (ω t)} :=
          card_filter_equiv e _ _ (fun _ => Iff.rfl)
  have h50_W : 50 * #{W : BitString (T * P.D N) |
        T ≤ q200 * ∑ t : Fin T, grayIndW G R₀ q₀ x u (BitString.block W t)} ≤ 2 ^ (T * P.D N) := by
    have hpow : (Fintype.card (BitString (P.D N))) ^ (T - 1) * 2 ^ P.D N = 2 ^ (T * P.D N) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      rw [← pow_succ, Nat.sub_add_cancel (P.TPoly_pos N), ← pow_mul, mul_comm]
    have hmul : T * (50 * #{ω : Fin T → BitString (P.D N) |
          thr ≤ ∑ t : Fin T, grayIndW G R₀ q₀ x u (ω t)}) ≤ T * 2 ^ (T * P.D N) := by
      calc T * (50 * #{ω : Fin T → BitString (P.D N) |
              thr ≤ ∑ t : Fin T, grayIndW G R₀ q₀ x u (ω t)})
          ≤ (2 * (q200 * thr)) * (50 * #{ω : Fin T → BitString (P.D N) |
              thr ≤ ∑ t : Fin T, grayIndW G R₀ q₀ x u (ω t)}) :=
            Nat.mul_le_mul_right _ hthr_ge
        _ = (20000 * P.Qpow N) * (thr * #{ω : Fin T → BitString (P.D N) |
              thr ≤ ∑ t : Fin T, grayIndW G R₀ q₀ x u (ω t)}) := by
            simp only [q200]; ring
        _ ≤ (20000 * P.Qpow N) * (T * (Fintype.card (BitString (P.D N))) ^ (T - 1) *
              ∑ w : BitString (P.D N), grayIndW G R₀ q₀ x u w) :=
            Nat.mul_le_mul_left _ hmark
        _ = T * ((Fintype.card (BitString (P.D N))) ^ (T - 1) *
              (20000 * P.Qpow N * ∑ w : BitString (P.D N), grayIndW G R₀ q₀ x u w)) := by ring
        _ ≤ T * ((Fintype.card (BitString (P.D N))) ^ (T - 1) * 2 ^ P.D N) :=
            Nat.mul_le_mul_left T (Nat.mul_le_mul_left _ hsum_gray)
        _ = T * 2 ^ (T * P.D N) := by rw [hpow]
    exact (Nat.mul_le_mul_left 50 hcard_le).trans (Nat.le_of_mul_le_mul_left hmul (P.TPoly_pos N))
  have hpowW : 2 ^ P.lenW.eval N = 2 ^ (P.lenW.eval N - T * P.D N) * 2 ^ (T * P.D N) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hres : 50 * #{cw : BitString (P.lenW.eval N) |
        T ≤ q200 * ∑ t : Fin T, grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N cw t)} ≤
      2 ^ P.lenW.eval N := by
    have heq_f : #{cw : BitString (P.lenW.eval N) |
          T ≤ q200 * ∑ t : Fin T, grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N cw t)} =
        #{cw : BitString (P.lenW.eval N) |
          T ≤ q200 * ∑ t : Fin T,
            grayIndW G R₀ q₀ x u
              (BitString.block (BitString.ofList (T * P.D N) (List.ofFn cw)) t)} := by
      congr 1
    rw [heq_f, hstep, hpowW]
    calc 50 * (2 ^ (P.lenW.eval N - T * P.D N) * _)
        = 2 ^ (P.lenW.eval N - T * P.D N) * (50 * _) := by ring
      _ ≤ 2 ^ (P.lenW.eval N - T * P.D N) * 2 ^ (T * P.D N) := Nat.mul_le_mul_left _ h50_W
  convert hres

/-- Chebyshev bound for `E₄`: for good `u`, the fraction of `c_r` with `≥ 3/100` `hlOracle` errors
is at most `1/50`. -/
theorem card_badE4_le {L : Set (List Bool)}
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (hRed : ∀ O : List Bool → PMF Bool, AvoidsStretchedHSG G (3 / 4) O → R₀.DecidesWithOracle O L)
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (b : Bool) (hb : b = true ↔ x ∈ L)
    {u : ℕ} (hu : u < (paramsOf R₀ q₀).K x.length) (hgood : isGoodU G R₀ q₀ x u) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let S := P.SPoly.eval N
    let _ := Classical.decPred fun cr : BitString (P.lenR.eval N) =>
      3 * S ≤ 100 * #{s : Fin S |
        ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ b}
    50 * #{cr : BitString (P.lenR.eval N) |
        3 * S ≤ 100 * #{s : Fin S |
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ b}} ≤
      2 ^ P.lenR.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let N := x.length
  let cR := P.cRPoly.eval N
  let S := P.SPoly.eval N
  have herr := hlOracle_err_le_of_goodU G R₀ q₀ hstretch hRed hqBound x b hb u hu hgood
  have hlenR : P.lenR.eval N = S * cR := lenR_eval_eq R₀ q₀ N
  let ind : BitString cR → ℝ := fun r =>
    if ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn r) ≠ b then 1 else 0
  have hcheb := chebyshev_iid_real (α := BitString cR) (P.SPoly_pos N) ind 1
    (fun r => ⟨by dsimp [ind]; split_ifs <;> norm_num, by dsimp [ind]; split_ifs <;> norm_num⟩)
    (ε := (1 : ℝ) / 100) (by norm_num)
  have hμ_le : (∑ r : BitString cR, ind r) / Fintype.card (BitString cR) ≤ (1 : ℝ) / 50 := by
    have hsum : (∑ r : BitString cR, ind r) =
        (#{r : BitString cR | ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn r) ≠ b} : ℝ) := by
      dsimp only [ind]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Fintype.card (BitString cR) : ℝ) = (2 ^ cR : ℝ) := by
      simp [Fintype.card_fin, Fintype.card_bool]
    rw [hsum, hcard, div_le_div_iff₀ (by positivity) (by norm_num)]
    have herr' : (50 : ℝ) *
        (#{r : BitString cR | ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn r) ≠ b} : ℝ) ≤
        (2 ^ cR : ℝ) := by exact_mod_cast herr
    linarith
  have hcard_le : #{cr : BitString (P.lenR.eval N) |
        3 * S ≤ 100 * #{s : Fin S |
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ b}} ≤
      #{ω : Fin S → BitString cR |
        (S : ℝ) * ((1 : ℝ) / 100) ≤ |(∑ s : Fin S, ind (ω s)) -
          (S : ℝ) * ((∑ r : BitString cR, ind r) / Fintype.card (BitString cR))|} := by
    calc #{cr : BitString (P.lenR.eval N) |
            3 * S ≤ 100 * #{s : Fin S |
              ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ b}}
        = #{ω : Fin S → BitString cR |
            3 * S ≤ 100 * #{s : Fin S |
              ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (ω s)) ≠ b}} :=
          card_filter_runBlock R₀ q₀ N (fun ω =>
            3 * S ≤ 100 * #{s : Fin S |
              ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (ω s)) ≠ b})
      _ ≤ _ := by
          refine card_le_card fun ω hω => ?_
          rw [mem_filter] at hω ⊢
          refine ⟨mem_univ _, ?_⟩
          have hsum : (∑ s : Fin S, ind (ω s)) =
              (#{s : Fin S | ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (ω s)) ≠ b} :
                ℝ) := by
            dsimp only [ind]
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have h3S : (3 : ℝ) * S ≤ 100 * (∑ s : Fin S, ind (ω s)) := by
            rw [hsum]; exact_mod_cast hω.2
          have hSμ : (S : ℝ) * ((∑ r : BitString cR, ind r) / Fintype.card (BitString cR)) ≤
              (S : ℝ) * (1 / 50) := by gcongr
          have hdiff : (S : ℝ) * (1 / 100) ≤
              (∑ s : Fin S, ind (ω s)) -
                (S : ℝ) * ((∑ r : BitString cR, ind r) / Fintype.card (BitString cR)) := by
            linarith
          exact hdiff.trans (le_abs_self _)
  have hreal : (50 : ℝ) * (#{cr : BitString (P.lenR.eval N) |
        3 * S ≤ 100 * #{s : Fin S |
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ b}} : ℝ) ≤
      (2 ^ P.lenR.eval N : ℝ) := by
    have hpow : (Fintype.card (BitString cR) : ℝ) ^ S = (2 ^ P.lenR.eval N : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hlenR, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [← pow_mul, mul_comm]
    rw [hpow] at hcheb
    have hSge : (500000 : ℝ) ≤ S := by
      have hq1 : 1 ≤ P.QubPoly.eval N := by
        have := P.qPoly_pos N
        simp only [CollapseParams.QubPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]; omega
      have : 500000 ≤ S := by
        simp only [S, CollapseParams.SPoly_eq, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow]
        nlinarith
      exact_mod_cast this
    have hcoef : 50 * ((1 : ℝ) ^ 2 / ((S : ℝ) * ((1 : ℝ) / 100) ^ 2)) ≤ 1 := by
      have hden : (0 : ℝ) < (S : ℝ) * ((1 : ℝ) / 100) ^ 2 := by positivity
      rw [one_pow, mul_div_assoc', mul_one, div_le_one hden]
      linarith
    calc (50 : ℝ) * _ ≤ (50 : ℝ) * (#{ω : Fin S → BitString cR |
            (S : ℝ) * ((1 : ℝ) / 100) ≤ |(∑ s : Fin S, ind (ω s)) -
              (S : ℝ) * ((∑ r : BitString cR, ind r) / Fintype.card (BitString cR))|} : ℝ) := by
          gcongr
      _ ≤ 50 * ((1 : ℝ) ^ 2 / ((S : ℝ) * ((1 : ℝ) / 100) ^ 2) * (2 ^ P.lenR.eval N : ℝ)) := by
          gcongr
      _ = (50 * ((1 : ℝ) ^ 2 / ((S : ℝ) * ((1 : ℝ) / 100) ^ 2))) * (2 ^ P.lenR.eval N : ℝ) := by
          ring
      _ ≤ 1 * (2 ^ P.lenR.eval N : ℝ) := by gcongr
      _ = (2 ^ P.lenR.eval N : ℝ) := one_mul _
  have hnat : 50 * #{cr : BitString (P.lenR.eval N) |
        3 * S ≤ 100 * #{s : Fin S |
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ b}} ≤
      2 ^ P.lenR.eval N := by
    exact_mod_cast hreal
  convert hnat

/-! ### SLB Prefix/Padding Lemmas and Slot Union Bounds -/

theorem listRow_take_of_le (stride i M : ℕ) (l : List Bool) (h : (i + 1) * stride ≤ M) :
    listRow stride i (l.take M) = listRow stride i l := by
  rw [listRow_eq_ofFn stride ⟨i, Nat.lt_succ_self i⟩ (l.take M),
    listRow_eq_ofFn stride ⟨i, Nat.lt_succ_self i⟩ l]
  congr 2
  ext j
  simp [BitString.ofList, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (lt_of_lt_of_le j.isLt h)]

theorem slbPowerAmplified_take_seeds {R k D m seedStride witStride M : ℕ}
    (hM : 2 * R * seedStride ≤ M) (memTest : List Bool → Bool) (seeds wits : List Bool) :
    slbPowerAmplified R k D m seedStride witStride memTest (seeds.take M) wits =
      slbPowerAmplified R k D m seedStride witStride memTest seeds wits := by
  rw [slbPowerAmplified_eq, slbPowerAmplified_eq]
  split_ifs with hm
  · rfl
  · congr 1
    congr 1
    congr 1
    refine List.filter_congr fun i hi => ?_
    rw [List.mem_range] at hi
    have hlt : (i + 1) * seedStride ≤ M :=
      (Nat.mul_le_mul_right seedStride hi).trans hM
    rw [listRow_take_of_le seedStride i M seeds hlt]

theorem slbPowerAmplified_pad_wits {R k D m seedStride witStride W : ℕ}
    (hm : m ≠ 0) (hW : 2 * R * witStride ≤ W) (memTest : List Bool → Bool)
    (seeds wits : List Bool) (hwlen : wits.length = 2 * R * witStride) :
    slbPowerAmplified R k D m seedStride witStride memTest seeds
      (List.ofFn (BitString.ofList W wits)) =
      slbPowerAmplified R k D m seedStride witStride memTest seeds wits := by
  have htake : (List.ofFn (BitString.ofList W wits)).take (2 * R * witStride) =
      wits.take (2 * R * witStride) := by
    refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
    have h1 : idx < 2 * R * witStride := by simp at hi1; omega
    have h3 : idx < wits.length := by omega
    simp [BitString.ofList, List.getD_eq_getElem?_getD, h3]
  simp only [slbPowerAmplified_eq, hm, ↓reduceIte]
  congr 1
  congr 1
  congr 1
  refine List.filter_congr fun i hi => ?_
  rw [List.mem_range] at hi
  have hbound : (i + 1) * witStride ≤ 2 * R * witStride := Nat.mul_le_mul_right _ hi
  have hrow : listRow witStride i (List.ofFn (BitString.ofList W wits)) =
      listRow witStride i wits := by
    rw [← listRow_take_of_le witStride i (2 * R * witStride) _ hbound,
      ← listRow_take_of_le witStride i (2 * R * witStride) wits hbound, htake]
  rw [hrow]

/-- Single-slot completeness failure count inside a `slbSeedSlot`-bit block. -/
theorem card_slot_slb_completeness_le (N k m : ℕ) (hm : 0 < m)
    (hh : m ≤ (paramsOf R₀ q₀).HmaxPoly.eval N)
    (hk : k * (paramsOf R₀ q₀).D N ≤ (paramsOf R₀ q₀).witStridePoly.eval N)
    (memTest : List Bool → Bool)
    (hS : 4 * 2 ^ m ≤
      (#(univ.filter fun w : BitString ((paramsOf R₀ q₀).D N) =>
        memTest (List.ofFn w) = true)) ^ k) :
    let P := paramsOf R₀ q₀
    let _ := Classical.decPred fun s : BitString (P.slbSeedSlotPoly.eval N) =>
      ¬ ∃ wits : BitString (P.slbWitSlotPoly.eval N),
        slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
          (P.witStridePoly.eval N) memTest (List.ofFn s) (List.ofFn wits) = true
    2 ^ P.eSlb N * #{s : BitString (P.slbSeedSlotPoly.eval N) |
        ¬ ∃ wits : BitString (P.slbWitSlotPoly.eval N),
          slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N) memTest (List.ofFn s) (List.ofFn wits) = true} ≤
      2 ^ P.slbSeedSlotPoly.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  have hRle : P.RSlb N ≤ P.RSlbPoly.eval N := P.RSlb_le_RSlbPoly N
  have hss : m * (k * P.D N) + m ≤ P.seedStridePoly.eval N := P.seedStride_ge hh hk
  have hMle : 2 * P.RSlb N * P.seedStridePoly.eval N ≤ P.slbSeedSlotPoly.eval N := by
    simp only [CollapseParams.slbSeedSlotPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hRle)
  have hWle : 2 * P.RSlb N * P.witStridePoly.eval N ≤ P.slbWitSlotPoly.eval N := by
    simp only [CollapseParams.slbWitSlotPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hRle)
  have hcomp := slbPowerAmplified_completeness (e := P.eSlb N) (R := P.RSlb N) rfl hm hss hk
    memTest hS
  have hsub : #{s : BitString (P.slbSeedSlotPoly.eval N) |
        ¬ ∃ wits : BitString (P.slbWitSlotPoly.eval N),
          slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N) memTest (List.ofFn s) (List.ofFn wits) = true} ≤
      #{s : BitString (P.slbSeedSlotPoly.eval N) |
        ¬ ∃ wits : BitString (2 * P.RSlb N * P.witStridePoly.eval N),
          slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N) memTest
            ((List.ofFn s).take (2 * P.RSlb N * P.seedStridePoly.eval N))
            (List.ofFn wits) = true} := by
    refine card_le_card fun s hs => ?_
    rw [mem_filter] at hs ⊢
    refine ⟨mem_univ _, fun ⟨wits, hwits⟩ => hs.2 ?_⟩
    refine ⟨BitString.ofList (P.slbWitSlotPoly.eval N) (List.ofFn wits), ?_⟩
    rw [slbPowerAmplified_pad_wits hm.ne' hWle memTest _ _ (by simp),
      ← slbPowerAmplified_take_seeds (M := 2 * P.RSlb N * P.seedStridePoly.eval N) le_rfl memTest]
    exact hwits
  have htake := BitString.card_filter_take hMle (fun u : List Bool =>
    ¬ ∃ wits : BitString (2 * P.RSlb N * P.witStridePoly.eval N),
      slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
        (P.witStridePoly.eval N) memTest u (List.ofFn wits) = true)
  have hpow : 2 ^ P.slbSeedSlotPoly.eval N =
      2 ^ (P.slbSeedSlotPoly.eval N - 2 * P.RSlb N * P.seedStridePoly.eval N) *
        2 ^ (2 * P.RSlb N * P.seedStridePoly.eval N) := by
    rw [← pow_add, Nat.sub_add_cancel hMle]
  have hres : 2 ^ P.eSlb N * #{s : BitString (P.slbSeedSlotPoly.eval N) |
        ¬ ∃ wits : BitString (P.slbWitSlotPoly.eval N),
          slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N) memTest (List.ofFn s) (List.ofFn wits) = true} ≤
      2 ^ P.slbSeedSlotPoly.eval N := by
    calc 2 ^ P.eSlb N * _
        ≤ 2 ^ P.eSlb N * (2 ^ (P.slbSeedSlotPoly.eval N - 2 * P.RSlb N * P.seedStridePoly.eval N) *
            #{seeds : BitString (2 * P.RSlb N * P.seedStridePoly.eval N) |
              ¬ ∃ wits : BitString (2 * P.RSlb N * P.witStridePoly.eval N),
                slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
                  (P.witStridePoly.eval N) memTest (List.ofFn seeds) (List.ofFn wits) = true}) := by
          rw [← htake]; exact Nat.mul_le_mul_left _ hsub
      _ = 2 ^ (P.slbSeedSlotPoly.eval N - 2 * P.RSlb N * P.seedStridePoly.eval N) *
            (2 ^ P.eSlb N * _) := by ring
      _ ≤ 2 ^ (P.slbSeedSlotPoly.eval N - 2 * P.RSlb N * P.seedStridePoly.eval N) *
            2 ^ (2 * P.RSlb N * P.seedStridePoly.eval N) := Nat.mul_le_mul_left _ hcomp
      _ = 2 ^ P.slbSeedSlotPoly.eval N := hpow.symm
  convert hres

/-- Single-slot soundness failure count inside a `slbSeedSlot`-bit block. -/
theorem card_slot_slb_soundness_le (N k m : ℕ) (hm : 0 < m)
    (hh : m ≤ (paramsOf R₀ q₀).HmaxPoly.eval N)
    (hk : k * (paramsOf R₀ q₀).D N ≤ (paramsOf R₀ q₀).witStridePoly.eval N)
    (memTest : List Bool → Bool)
    (hS : 4 * (#(univ.filter fun w : BitString ((paramsOf R₀ q₀).D N) =>
        memTest (List.ofFn w) = true)) ^ k ≤ 2 ^ m) :
    let P := paramsOf R₀ q₀
    let _ := Classical.decPred fun s : BitString (P.slbSeedSlotPoly.eval N) =>
      ∃ wits : List Bool,
        slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
          (P.witStridePoly.eval N) memTest (List.ofFn s) wits = true
    2 ^ P.eSlb N * #{s : BitString (P.slbSeedSlotPoly.eval N) |
        ∃ wits : List Bool,
          slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N) memTest (List.ofFn s) wits = true} ≤
      2 ^ P.slbSeedSlotPoly.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  have hRle : P.RSlb N ≤ P.RSlbPoly.eval N := P.RSlb_le_RSlbPoly N
  have hss : m * (k * P.D N) + m ≤ P.seedStridePoly.eval N := P.seedStride_ge hh hk
  have hMle : 2 * P.RSlb N * P.seedStridePoly.eval N ≤ P.slbSeedSlotPoly.eval N := by
    simp only [CollapseParams.slbSeedSlotPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hRle)
  have hsnd := slbPowerAmplified_soundness (e := P.eSlb N) (R := P.RSlb N) (witStride :=
    P.witStridePoly.eval N) rfl hm hss memTest hS
  have heq : #{s : BitString (P.slbSeedSlotPoly.eval N) |
        ∃ wits : List Bool,
          slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N) memTest (List.ofFn s) wits = true} =
      #{s : BitString (P.slbSeedSlotPoly.eval N) |
        ∃ wits : List Bool,
          slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N) memTest
            ((List.ofFn s).take (2 * P.RSlb N * P.seedStridePoly.eval N)) wits = true} := by
    congr 1; ext s
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨wits, hw⟩ <;> refine ⟨wits, ?_⟩
    · rwa [slbPowerAmplified_take_seeds (M := 2 * P.RSlb N * P.seedStridePoly.eval N) le_rfl]
    · rwa [slbPowerAmplified_take_seeds (M := 2 * P.RSlb N * P.seedStridePoly.eval N) le_rfl] at hw
  have htake := BitString.card_filter_take hMle (fun u : List Bool =>
    ∃ wits : List Bool,
      slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
        (P.witStridePoly.eval N) memTest u wits = true)
  have hpow : 2 ^ P.slbSeedSlotPoly.eval N =
      2 ^ (P.slbSeedSlotPoly.eval N - 2 * P.RSlb N * P.seedStridePoly.eval N) *
        2 ^ (2 * P.RSlb N * P.seedStridePoly.eval N) := by
    rw [← pow_add, Nat.sub_add_cancel hMle]
  have hres : 2 ^ P.eSlb N * #{s : BitString (P.slbSeedSlotPoly.eval N) |
        ∃ wits : List Bool,
          slbPowerAmplified (P.RSlb N) k (P.D N) m (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N) memTest (List.ofFn s) wits = true} ≤
      2 ^ P.slbSeedSlotPoly.eval N := by
    rw [heq, htake]
    calc 2 ^ P.eSlb N *
            (2 ^ (P.slbSeedSlotPoly.eval N - 2 * P.RSlb N * P.seedStridePoly.eval N) * _)
        = 2 ^ (P.slbSeedSlotPoly.eval N - 2 * P.RSlb N * P.seedStridePoly.eval N) *
            (2 ^ P.eSlb N * _) := by ring
      _ ≤ 2 ^ (P.slbSeedSlotPoly.eval N - 2 * P.RSlb N * P.seedStridePoly.eval N) *
            2 ^ (2 * P.RSlb N * P.seedStridePoly.eval N) := Nat.mul_le_mul_left _ hsnd
      _ = 2 ^ P.slbSeedSlotPoly.eval N := hpow.symm
  convert hres

/-- Lifting a single SLB slot bound across all `numSLB` blocks of `c_slb`. -/
theorem card_union_slb_slots_le (N : ℕ)
    (badSlot : Fin ((paramsOf R₀ q₀).numSLBPoly.eval N) →
      BitString ((paramsOf R₀ q₀).slbSeedSlotPoly.eval N) → Prop)
    [∀ slot, DecidablePred (badSlot slot)]
    (hslot : ∀ slot, 2 ^ (paramsOf R₀ q₀).eSlb N *
      #{s : BitString ((paramsOf R₀ q₀).slbSeedSlotPoly.eval N) | badSlot slot s} ≤
      2 ^ (paramsOf R₀ q₀).slbSeedSlotPoly.eval N) :
    let P := paramsOf R₀ q₀
    1000 * #{cslb : BitString (P.lenSLB.eval N) |
        ∃ slot : Fin (P.numSLBPoly.eval N), badSlot slot (slbBlock R₀ q₀ N cslb slot)} ≤
      2 ^ P.lenSLB.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let num := P.numSLBPoly.eval N
  let wid := P.slbSeedSlotPoly.eval N
  have hlen : P.lenSLB.eval N = num * wid := by simp [P, num, wid, CollapseParams.lenSLB_eq]
  let e : BitString (P.lenSLB.eval N) ≃ (Fin num → BitString wid) :=
    (castBits hlen).trans BitString.blocksEquiv
  have hblk : ∀ (c : BitString (P.lenSLB.eval N)) (slot : Fin num),
      slbBlock R₀ q₀ N c slot = e c slot := fun _ _ => rfl
  have hcard_eq : #{cslb : BitString (P.lenSLB.eval N) |
        ∃ slot : Fin num, badSlot slot (slbBlock R₀ q₀ N cslb slot)} =
      #{f : Fin num → BitString wid | ∃ slot : Fin num, badSlot slot (f slot)} :=
    card_filter_equiv e _ _ (fun _ => by simp only [hblk])
  have hunion : #{f : Fin num → BitString wid | ∃ slot : Fin num, badSlot slot (f slot)} ≤
      ∑ slot : Fin num, #{f : Fin num → BitString wid | badSlot slot (f slot)} := by
    calc #{f : Fin num → BitString wid | ∃ slot : Fin num, badSlot slot (f slot)}
        ≤ #(univ.biUnion fun slot : Fin num =>
            univ.filter fun f : Fin num → BitString wid => badSlot slot (f slot)) := by
          refine card_le_card fun f hf => ?_
          rw [mem_filter] at hf
          obtain ⟨slot, hbad⟩ := hf.2
          exact mem_biUnion.mpr ⟨slot, mem_univ _, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩
      _ ≤ ∑ slot : Fin num, #{f : Fin num → BitString wid | badSlot slot (f slot)} :=
          card_biUnion_le
  have hcoord : ∀ slot : Fin num,
      2 ^ P.eSlb N * #{f : Fin num → BitString wid | badSlot slot (f slot)} ≤
        2 ^ P.lenSLB.eval N := by
    intro slot
    have hnum_pos : 0 < num := Nat.lt_of_le_of_lt (Nat.zero_le _) slot.isLt
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnum_pos.ne'
    have hfac : #{f : Fin num → BitString wid | badSlot slot (f slot)} =
        (2 ^ wid) ^ (num - 1) * #{s : BitString wid | badSlot slot s} := by
      let σ : Fin num ≃ Fin (m + 1) := finCongr hm
      let e1 : (Fin num → BitString wid) ≃ BitString wid × (Fin m → BitString wid) :=
        ((Equiv.piCongrLeft' (fun _ => BitString wid) σ).trans
          (Equiv.piCongrLeft' (fun _ => BitString wid) (Equiv.swap (σ slot) 0))).trans
          (Fin.consEquiv (fun _ => BitString wid)).symm
      have he1_fst : ∀ f : Fin num → BitString wid, (e1 f).1 = f slot := by
        intro f
        simp only [e1, Equiv.trans_apply, Equiv.piCongrLeft'_apply, Fin.consEquiv_symm_apply,
          Equiv.symm_swap, Equiv.swap_apply_right, Equiv.symm_apply_apply]
      have heq1 : #{f : Fin num → BitString wid | badSlot slot (f slot)} =
          #{p : BitString wid × (Fin m → BitString wid) | badSlot slot p.1} :=
        card_filter_equiv e1 _ _ (fun f => by rw [he1_fst])
      rw [heq1]
      have hprod : (univ.filter fun p : BitString wid × (Fin m → BitString wid) =>
          badSlot slot p.1) = (univ.filter fun s : BitString wid => badSlot slot s) ×ˢ univ := by
        ext ⟨s, rest⟩; simp
      rw [hprod, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, mul_comm, hm, Nat.succ_sub_one]
    rw [hfac]
    have hpow : (2 ^ wid) ^ (num - 1) * 2 ^ wid = 2 ^ P.lenSLB.eval N := by
      rw [← pow_succ, Nat.sub_add_cancel hnum_pos, ← pow_mul, mul_comm, hlen]
    calc 2 ^ P.eSlb N * ((2 ^ wid) ^ (num - 1) * #{s : BitString wid | badSlot slot s})
        = (2 ^ wid) ^ (num - 1) * (2 ^ P.eSlb N * #{s : BitString wid | badSlot slot s}) := by ring
      _ ≤ (2 ^ wid) ^ (num - 1) * 2 ^ wid := Nat.mul_le_mul_left _ (hslot slot)
      _ = 2 ^ P.lenSLB.eval N := hpow
  have hsum_le : 2 ^ P.eSlb N * ∑ slot : Fin num,
      #{f : Fin num → BitString wid | badSlot slot (f slot)} ≤ num * 2 ^ P.lenSLB.eval N := by
    rw [mul_sum]
    calc ∑ slot : Fin num, 2 ^ P.eSlb N * #{f : Fin num → BitString wid | badSlot slot (f slot)}
        ≤ ∑ _slot : Fin num, 2 ^ P.lenSLB.eval N := sum_le_sum fun slot _ => hcoord slot
      _ = num * 2 ^ P.lenSLB.eval N := by simp
  have hegt : 1000 * num ≤ 2 ^ P.eSlb N := by
    have h1 := P.numSLB_le_slbSlots N
    have h2 := P.eSlb_pow_gt N
    omega
  have hscale : 2 ^ P.eSlb N * (1000 * #{f : Fin num → BitString wid |
      ∃ slot : Fin num, badSlot slot (f slot)}) ≤ 2 ^ P.eSlb N * 2 ^ P.lenSLB.eval N := by
    calc 2 ^ P.eSlb N * (1000 * #{f : Fin num → BitString wid |
            ∃ slot : Fin num, badSlot slot (f slot)})
        = 1000 * (2 ^ P.eSlb N * #{f : Fin num → BitString wid |
            ∃ slot : Fin num, badSlot slot (f slot)}) := by ring
      _ ≤ 1000 * (2 ^ P.eSlb N * ∑ slot : Fin num,
            #{f : Fin num → BitString wid | badSlot slot (f slot)}) :=
          Nat.mul_le_mul_left 1000 (Nat.mul_le_mul_left _ hunion)
      _ ≤ 1000 * (num * 2 ^ P.lenSLB.eval N) := Nat.mul_le_mul_left 1000 hsum_le
      _ = (1000 * num) * 2 ^ P.lenSLB.eval N := by ring
      _ ≤ 2 ^ P.eSlb N * 2 ^ P.lenSLB.eval N := Nat.mul_le_mul_right _ hegt
  have hres : 1000 * #{cslb : BitString (P.lenSLB.eval N) |
        ∃ slot : Fin num, badSlot slot (slbBlock R₀ q₀ N cslb slot)} ≤ 2 ^ P.lenSLB.eval N := by
    rw [hcard_eq]
    exact Nat.le_of_mul_le_mul_left hscale (Nat.two_pow_pos _)
  convert hres

/-! ### Fiber `Ω(z)` Cardinality and `evalRunProto` Bridge -/

/-- Fiber `Ω(z) ⊆ BitString (T * D)` of all `W` whose `t`-th block emits `z t`. -/
@[expose] noncomputable def fiberOmega (x : List Bool)
    (z : Fin ((paramsOf R₀ q₀).TPoly.eval x.length) → Option (List Bool)) :
    Finset (BitString ((paramsOf R₀ q₀).TPoly.eval x.length * (paramsOf R₀ q₀).D x.length)) := by
  classical
  exact univ.filter fun W =>
    ∀ t : Fin ((paramsOf R₀ q₀).TPoly.eval x.length),
      emit R₀ q₀ x (List.ofFn (BitString.block W t)) = z t

theorem fiberOmega_eq (x : List Bool)
    (z : Fin ((paramsOf R₀ q₀).TPoly.eval x.length) → Option (List Bool)) :
    fiberOmega R₀ q₀ x z =
      let _ := Classical.propDecidable
      univ.filter fun W =>
        ∀ t : Fin ((paramsOf R₀ q₀).TPoly.eval x.length),
          emit R₀ q₀ x (List.ofFn (BitString.block W t)) = z t := by
  classical
  simp only [fiberOmega]
  ext W
  simp

theorem card_fiberOmega (x : List Bool)
    (z : Fin ((paramsOf R₀ q₀).TPoly.eval x.length) → Option (List Bool)) :
    #(fiberOmega R₀ q₀ x z) =
      ∏ t : Fin ((paramsOf R₀ q₀).TPoly.eval x.length), cnt R₀ q₀ x (z t) := by
  classical
  let P := paramsOf R₀ q₀
  let N := x.length
  let T := P.TPoly.eval N
  let e : BitString (T * P.D N) ≃ (Fin T → BitString (P.D N)) := BitString.blocksEquiv
  have h1 : #(fiberOmega R₀ q₀ x z) =
      #(Fintype.piFinset fun t : Fin T =>
        univ.filter fun w : BitString (P.D N) => emit R₀ q₀ x (List.ofFn w) = z t) := by
    refine Finset.card_nbij e ?_ ?_ ?_
    · intro W hW
      have ha := (mem_filter.mp (Finset.mem_coe.mp hW)).2
      simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
      intro t
      exact ha t
    · intro a _ b _ hab
      exact e.injective hab
    · intro f hf
      simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      simp only [Finset.mem_coe, fiberOmega_eq, mem_filter, mem_univ, true_and]
      intro t
      simpa [e] using hf t
  rw [h1, Fintype.card_piFinset]
  refine prod_congr rfl fun t _ => ?_
  rw [cnt_eq]

/-- Agreement of `effectiveAns` with `hlOracle` whenever `aBit` matches `isHeavy`. -/
theorem effectiveAns_eq_hlOracle (x : List Bool) (u : ℕ) (aBit : Bool) (y : List Bool)
    (hagree : ∀ k, findK G y = some k → isTiny G R₀ q₀ x.length k = false →
      (aBit = true ↔ isHeavy G R₀ q₀ x u y)) :
    effectiveAns G R₀ q₀ x aBit y = hlOracle G R₀ q₀ x u y := by
  classical
  let P := paramsOf R₀ q₀
  let N := x.length
  rw [effectiveAns_eq, hlOracle_eq]
  dsimp only
  rcases hfk : findK G y with _ | k
  · rfl
  · dsimp
    by_cases ht : isTiny G R₀ q₀ x.length k = true
    · simp only [ht, ↓reduceIte]
      have hcap : 2 ^ hsgInputLen G k ≤ P.tinyCapPoly.eval N := by
        have hle : hsgInputLen G k ≤ P.Mtiny N := by
          simpa [isTiny_eq] using ht
        exact (Nat.pow_le_pow_right (by decide) hle).trans (P.two_pow_Mtiny_le_tinyCap N)
      have hlen := (findK_eq_some_iff G y k).mp hfk
      have hiff := decideImageTiny_eq_true_iff G hlen hcap
      congr 1
      exact Bool.eq_iff_iff.mpr (hiff.trans (decide_eq_true_iff).symm)
    · have hnt : isTiny G R₀ q₀ x.length k = false := Bool.eq_false_iff.mpr ht
      simp only [hnt, Bool.false_eq_true, ↓reduceIte]
      congr 1
      exact Bool.eq_iff_iff.mpr ((hagree k hfk hnt).trans (decide_eq_true_iff).symm)

/-- If run `s` has `a_{s, j} = true ↔ isHeavy` for every non-tiny query slot `j < qNum`, then
`evalRunProto` agrees with `ampEvalDet (hlOracle)`. -/
theorem evalRunProto_eq_ampEvalDet_hlOracle
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x c_r m₂ : List Bool) (u s : ℕ)
    (hagree : ∀ j < (paramsOf R₀ q₀).qNumPoly.eval x.length, ∀ y k,
      queryAt R₀ q₀ x (listRow ((paramsOf R₀ q₀).cRPoly.eval x.length) s c_r) j = some y →
      findK G y = some k → isTiny G R₀ q₀ x.length k = false →
      (m₂.getD (s * (paramsOf R₀ q₀).qNumPoly.eval x.length + j) false = true ↔
        isHeavy G R₀ q₀ x u y)) :
    evalRunProto G R₀ q₀ x c_r m₂ s =
      ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
        (listRow ((paramsOf R₀ q₀).cRPoly.eval x.length) s c_r) := by
  let P := paramsOf R₀ q₀
  let N := x.length
  let r_s := listRow (P.cRPoly.eval N) s c_r
  simp only [evalRunProto_eq, ampEvalDet_eq, baseEvalDet_eq]
  congr 2
  refine List.countP_congr fun rep hrep => ?_
  rw [List.mem_range] at hrep
  let r₀ := listRow (R₀.coinPoly.eval N) rep r_s
  let qs := R₀.queryGen (x, r₀)
  have hqs_le : qs.length ≤ q₀.eval N := (hqBound x r₀ (length_listRow ..)).1
  have hzip_map : (qs.zipIdx.map fun p =>
      effectiveAns G R₀ q₀ x
        (m₂.getD (s * P.qNumPoly.eval N + (rep * q₀.eval N + p.2)) false) p.1) =
      qs.map (hlOracle G R₀ q₀ x u) := by
    refine List.ext_getElem (by simp) fun idx hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have hidx_lt : idx < qs.length := by simpa using hi2
    have hqpos : 0 < q₀.eval N := by omega
    have hj_lt : rep * q₀.eval N + idx < P.qNumPoly.eval N := by
      simp only [P, CollapseParams.qNumPoly_eq, paramsOf_eq, Polynomial.eval_mul,
        Polynomial.eval_C]
      have : (rep + 1) * q₀.eval N ≤ 84 * q₀.eval N := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hqAt : queryAt R₀ q₀ x r_s (rep * q₀.eval N + idx) = some qs[idx] := by
      have hdiv : (rep * q₀.eval N + idx) / q₀.eval N = rep := by
        rw [Nat.mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (rep * q₀.eval N + idx) % q₀.eval N = idx := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [queryAt_eq]
      change (if q₀.eval N = 0 then none
        else if (rep * q₀.eval N + idx) / q₀.eval N < 84 then
          (R₀.queryGen (x, listRow (R₀.coinPoly.eval N)
            ((rep * q₀.eval N + idx) / q₀.eval N) r_s))[(rep * q₀.eval N + idx) % q₀.eval N]?
        else none) = some qs[idx]
      simp only [hqpos.ne', ↓reduceIte, hdiv, hmod, hrep]
      exact List.getElem?_eq_getElem hidx_lt
    exact effectiveAns_eq_hlOracle G R₀ q₀ x u _ qs[idx]
      (fun k hk hnt => hagree (rep * q₀.eval N + idx) hj_lt qs[idx] k hqAt hk hnt)
  rw [hzip_map]

end Bounds

end Papers.lipics_itcs_2021_29
