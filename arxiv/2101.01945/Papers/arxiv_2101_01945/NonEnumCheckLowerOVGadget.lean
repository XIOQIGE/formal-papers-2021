module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.NonEnumCheckEquivSpec
public import Papers.arxiv_2101_01945.FineGrained

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Theorem 5.5 Semantic Gadget: `OV → RPQ-Test` over Sparse DBs)

Constructs the sparse graph database `ovDB A` (`|E| ≤ 2 |V|`, alphabet `Fin 3`) and regular
expression `ovQuery B` for Theorem 5.5 (`CCCheckLowerOVBoundsTheorem`), proving:
- exact sparsity `|(ovDB A).toGraphDB.edges| ≤ 2 * (ovDB A).numVerts`,
- size bounds `|ovDB A| = O(m d)` and `|ovQuery B| = O(n d)`,
- exact semantic equivalence
  `rpqTestPred (ovDB A, ovQuery B, 0, 1) ↔ ∃ i j, ∀ k, !(A i k && B j k)`,
- exact prefix-token and CSR adjacency-list formulas for the Word-RAM reduction.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Three-Letter Alphabet `Fin 3` (`0`, `1`, `#`) -/

/-- Symbol `'0'` in `Fin 3`, aligned with `optionCode (some ovSym0) = 1`. -/
@[expose] noncomputable def ovSym0 : Fin 3 := (Fintype.equivFin (Fin 3)).symm 0

/-- Symbol `'1'` in `Fin 3`, aligned with `optionCode (some ovSym1) = 2`. -/
@[expose] noncomputable def ovSym1 : Fin 3 := (Fintype.equivFin (Fin 3)).symm 1

/-- Symbol `'#'` in `Fin 3`, aligned with `optionCode (some ovSymH) = 3`. -/
@[expose] noncomputable def ovSymH : Fin 3 := (Fintype.equivFin (Fin 3)).symm 2

theorem ovSym0_ne_ovSym1 : ovSym0 ≠ ovSym1 := by
  intro h; have := congrArg (Fintype.equivFin (Fin 3)) h; simp [ovSym0, ovSym1] at this

theorem ovSym0_ne_ovSymH : ovSym0 ≠ ovSymH := by
  intro h; have := congrArg (Fintype.equivFin (Fin 3)) h; simp [ovSym0, ovSymH] at this

theorem ovSym1_ne_ovSymH : ovSym1 ≠ ovSymH := by
  intro h; have := congrArg (Fintype.equivFin (Fin 3)) h; simp [ovSym1, ovSymH] at this

theorem optionCode_ovSym0 : (optionCode (some ovSym0)).val = 1 := by
  simp [optionCode_some, ovSym0]

theorem optionCode_ovSym1 : (optionCode (some ovSym1)).val = 2 := by
  simp [optionCode_some, ovSym1]

theorem optionCode_ovSymH : (optionCode (some ovSymH)).val = 3 := by
  simp [optionCode_some, ovSymH]

theorem optionCode_symm_fin3_0 : (optionCode (Sym := Fin 3)).symm ⟨0, by decide⟩ = none := by
  apply (optionCode (Sym := Fin 3)).injective; apply Fin.ext
  rw [Equiv.apply_symm_apply]; exact optionCode_none.symm

theorem optionCode_symm_fin3_1 :
    (optionCode (Sym := Fin 3)).symm ⟨1, by decide⟩ = some ovSym0 := by
  apply (optionCode (Sym := Fin 3)).injective; apply Fin.ext
  rw [Equiv.apply_symm_apply]; exact optionCode_ovSym0.symm

theorem optionCode_symm_fin3_2 :
    (optionCode (Sym := Fin 3)).symm ⟨2, by decide⟩ = some ovSym1 := by
  apply (optionCode (Sym := Fin 3)).injective; apply Fin.ext
  rw [Equiv.apply_symm_apply]; exact optionCode_ovSym1.symm

theorem optionCode_symm_fin3_3 :
    (optionCode (Sym := Fin 3)).symm ⟨3, by decide⟩ = some ovSymH := by
  apply (optionCode (Sym := Fin 3)).injective; apply Fin.ext
  rw [Equiv.apply_symm_apply]; exact optionCode_ovSymH.symm

theorem ovSym_trichotomy (c : Fin 3) : c = ovSym0 ∨ c = ovSym1 ∨ c = ovSymH := by
  have hlt : (Fintype.equivFin (Fin 3) c).val < 3 := by
    simpa using (Fintype.equivFin (Fin 3) c).isLt
  rcases (by omega : (Fintype.equivFin (Fin 3) c).val = 0 ∨
      (Fintype.equivFin (Fin 3) c).val = 1 ∨ (Fintype.equivFin (Fin 3) c).val = 2) with
    h0 | h1 | h2
  · left; apply (Fintype.equivFin (Fin 3)).injective; apply Fin.ext; simp [ovSym0, h0]
  · right; left; apply (Fintype.equivFin (Fin 3)).injective; apply Fin.ext; simp [ovSym1, h1]
  · right; right; apply (Fintype.equivFin (Fin 3)).injective; apply Fin.ext; simp [ovSymH, h2]

/-- Map a Boolean bit to its symbol in `{ovSym0, ovSym1}`. -/
@[expose] noncomputable def ovBitSym (b : Bool) : Fin 3 := if b then ovSym1 else ovSym0

theorem ovBitSym_ne_ovSymH (b : Bool) : ovBitSym b ≠ ovSymH := by
  cases b <;> [exact ovSym0_ne_ovSymH; exact ovSym1_ne_ovSymH]

theorem ovBitSym_toToken (b : Bool) :
    (RE.atom (some (ovBitSym b))).toPrefixTokens = [if b then 2 else 1] := by
  cases b <;> simp [ovBitSym, ovSym0, ovSym1]

/-! ### 2. Query Construction `ovQuery B` -/

/-- Auxiliary right-associated word RE for `f off, f (off + 1), ..., f (off + k)`. -/
@[expose] noncomputable def ovWordAux (f : ℕ → Bool) : ℕ → ℕ → RE (Fin 3)
  | off, 0 => .atom (some (ovBitSym (f off)))
  | off, k + 1 => .concat (.atom (some (ovBitSym (f off)))) (ovWordAux f (off + 1) k)

theorem ovWordAux_lang (f : ℕ → Bool) (off k : ℕ) :
    (ovWordAux f off k).lang =
      {List.ofFn (fun j : Fin (k + 1) ↦ ovBitSym (f (off + j.val)))} := by
  induction k generalizing off with
  | zero =>
    ext w
    simp [ovWordAux]
  | succ k ih =>
    ext w
    simp only [ovWordAux, RE.lang_atom_some, RE.lang_concat,
      ih (off + 1), Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [show u = [ovBitSym (f off)] from hu,
        show v = List.ofFn (fun j : Fin (k + 1) ↦ ovBitSym (f (off + 1 + j.val))) from hv]
      change _ = _
      rw [List.ofFn_succ]
      simp [Nat.add_assoc, Nat.add_comm 1]
    · intro hw
      rw [show w = List.ofFn (fun j : Fin (k + 2) ↦ ovBitSym (f (off + j.val))) from hw]
      refine ⟨[ovBitSym (f off)], rfl,
        List.ofFn (fun j : Fin (k + 1) ↦ ovBitSym (f (off + 1 + j.val))), rfl, ?_⟩
      rw [List.ofFn_succ]
      simp [Nat.add_assoc, Nat.add_comm 1]

theorem ovWordAux_nodeCount (f : ℕ → Bool) (off k : ℕ) :
    (ovWordAux f off k).nodeCount = 2 * k + 1 := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih => simp [ovWordAux, ih]; omega

theorem ovWordAux_size (f : ℕ → Bool) (off k : ℕ) :
    (ovWordAux f off k).size = 4 * k + 1 := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih => simp [ovWordAux, ih]; omega

theorem ovWordAux_toPrefixTokens_getD (f : ℕ → Bool) (off k i : ℕ) :
    (ovWordAux f off k).toPrefixTokens.getD i 0 =
      if i < 2 * k then
        if i % 2 = 0 then 5 else if f (off + i / 2) then 2 else 1
      else if i = 2 * k then
        if f (off + k) then 2 else 1
      else 0 := by
  induction k generalizing off i with
  | zero =>
    have h0 : (ovWordAux f off 0).toPrefixTokens = [if f off then 2 else 1] := ovBitSym_toToken _
    rw [h0]; cases i <;> simp
  | succ k ih =>
    have hstep : (ovWordAux f off (k + 1)).toPrefixTokens =
        5 :: (if f off then 2 else 1) :: (ovWordAux f (off + 1) k).toPrefixTokens := by
      simp only [ovWordAux, RE.toPrefixTokens_atom_some,
        RE.toPrefixTokens_concat,
        Fintype.card_fin, List.singleton_append]
      congr 1; congr 1
      cases f off <;> simp [ovBitSym, ovSym0, ovSym1]
    rw [hstep]
    match i with
    | 0 => simp
    | 1 => simp; omega
    | i + 2 =>
      simp only [List.getD_cons_succ, ih (off + 1) i]
      have hmod : (i + 2) % 2 = i % 2 := by omega
      have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
      rw [hmod, hdiv, show off + (i / 2 + 1) = off + 1 + i / 2 by omega,
        show off + (k + 1) = off + 1 + k by omega]
      split_ifs <;> omega

/-- Word RE for a `d`-dimensional Boolean vector `b` (`d ≥ 1`). -/
@[expose] noncomputable def ovWordRE {d : ℕ} (b : Fin d → Bool) (_hd : 1 ≤ d) : RE (Fin 3) :=
  ovWordAux (fun k ↦ if h : k < d then b ⟨k, h⟩ else false) 0 (d - 1)

theorem ovWordRE_eq {d : ℕ} (b : Fin d → Bool) (hd : 1 ≤ d) :
    ovWordRE b hd = ovWordAux (fun k ↦ if h : k < d then b ⟨k, h⟩ else false) 0 (d - 1) := rfl

theorem ovWordRE_lang {d : ℕ} (b : Fin d → Bool) (hd : 1 ≤ d) :
    (ovWordRE b hd).lang = {List.ofFn (fun k : Fin d ↦ ovBitSym (b k))} := by
  rw [ovWordRE, ovWordAux_lang]
  have hlist : List.ofFn (fun j : Fin (d - 1 + 1) ↦
      ovBitSym (if h : 0 + j.val < d then b ⟨0 + j.val, h⟩ else false)) =
      List.ofFn (fun k : Fin d ↦ ovBitSym (b k)) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, Nat.zero_add,
      show i < d by rw [List.length_ofFn] at hi2; exact hi2, ↓reduceDIte]
  rw [hlist]

theorem ovWordRE_nodeCount {d : ℕ} (b : Fin d → Bool) (hd : 1 ≤ d) :
    (ovWordRE b hd).nodeCount = 2 * d - 1 := by
  rw [ovWordRE, ovWordAux_nodeCount]; omega

theorem ovWordRE_size {d : ℕ} (b : Fin d → Bool) (hd : 1 ≤ d) :
    (ovWordRE b hd).size = 4 * d - 3 := by
  rw [ovWordRE, ovWordAux_size]; omega

/-- Auxiliary right-associated alternation of `B off, ..., B (off + k)`. -/
@[expose] noncomputable def ovAltAux {n d : ℕ} (B : Fin n → Fin d → Bool) (hd : 1 ≤ d) :
    (off k : ℕ) → off + k < n → RE (Fin 3)
  | off, 0, h => ovWordRE (B ⟨off, h⟩) hd
  | off, k + 1, h =>
      .alt (ovWordRE (B ⟨off, by omega⟩) hd) (ovAltAux B hd (off + 1) k (by omega))

theorem ovAltAux_lang {n d : ℕ} (B : Fin n → Fin d → Bool) (hd : 1 ≤ d)
    (off k : ℕ) (h : off + k < n) :
    (ovAltAux B hd off k h).lang =
      {w | ∃ j : Fin n, off ≤ j.val ∧ j.val ≤ off + k ∧
        w = List.ofFn (fun c : Fin d ↦ ovBitSym (B j c))} := by
  induction k generalizing off with
  | zero =>
    ext w
    simp only [ovAltAux, ovWordRE_lang, Nat.add_zero]
    constructor
    · intro hw; rw [show w = _ from hw]; exact ⟨⟨off, h⟩, le_rfl, le_rfl, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      have hj : j = ⟨off, h⟩ := Fin.ext (Nat.le_antisymm h2 h1)
      rw [hj]; rfl
  | succ k ih =>
    ext w
    simp only [ovAltAux, RE.lang_alt,
      ovWordRE_lang, ih (off + 1) (by omega)]
    constructor
    · rintro (hw | ⟨j, h1, h2, rfl⟩)
      · rw [show w = _ from hw]; exact ⟨⟨off, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
      · exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      by_cases h0 : j.val = off
      · left; have hj : j = ⟨off, by omega⟩ := Fin.ext h0; rw [hj]; rfl
      · right; exact ⟨j, by omega, by omega, rfl⟩

theorem ovAltAux_nodeCount {n d : ℕ} (B : Fin n → Fin d → Bool) (hd : 1 ≤ d)
    (off k : ℕ) (h : off + k < n) :
    (ovAltAux B hd off k h).nodeCount = (k + 1) * (2 * d) - 1 := by
  induction k generalizing off with
  | zero =>
    simp only [ovAltAux, ovWordRE_nodeCount, Nat.zero_add, Nat.one_mul]
  | succ k ih =>
    simp only [ovAltAux, RE.nodeCount_alt,
      ovWordRE_nodeCount, ih (off + 1) (by omega)]
    have hmul : (k + 1 + 1) * (2 * d) = (k + 1) * (2 * d) + 2 * d := by ring
    have hge : 1 ≤ (k + 1) * (2 * d) := Nat.mul_pos (by omega) (by omega)
    omega

theorem ovAltAux_size {n d : ℕ} (B : Fin n → Fin d → Bool) (hd : 1 ≤ d)
    (off k : ℕ) (h : off + k < n) :
    (ovAltAux B hd off k h).size = (k + 1) * (4 * d) - 3 := by
  induction k generalizing off with
  | zero =>
    simp only [ovAltAux, ovWordRE_size, Nat.zero_add, Nat.one_mul]
  | succ k ih =>
    simp only [ovAltAux, RE.size_alt,
      ovWordRE_size, ih (off + 1) (by omega)]
    have hmul : (k + 1 + 1) * (4 * d) = (k + 1) * (4 * d) + 4 * d := by ring
    have hge : 4 ≤ (k + 1) * (4 * d) := by nlinarith
    omega

theorem ovAltAux_toPrefixTokens_getD {n d : ℕ} (B : Fin n → Fin d → Bool) (hd : 1 ≤ d)
    (off k : ℕ) (h : off + k < n) (i : ℕ) :
    (ovAltAux B hd off k h).toPrefixTokens.getD i 0 =
      if hi : i < k * (2 * d) then
        let blk := i / (2 * d)
        let rem := i % (2 * d)
        if rem = 0 then 6
        else (ovWordRE (B ⟨off + blk, by
          have : blk < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
          omega⟩) hd).toPrefixTokens.getD (rem - 1) 0
      else if i < (k + 1) * (2 * d) - 1 then
        (ovWordRE (B ⟨off + k, h⟩) hd).toPrefixTokens.getD (i - k * (2 * d)) 0
      else 0 := by
  induction k generalizing off i with
  | zero =>
    simp only [ovAltAux, Nat.zero_mul, Nat.not_lt_zero, ↓reduceDIte, Nat.zero_add, Nat.one_mul,
      Nat.sub_zero]
    by_cases hi : i < 2 * d - 1
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hlen : (ovWordRE (B ⟨off, h⟩) hd).toPrefixTokens.length = 2 * d - 1 := by
        rw [RE.length_toPrefixTokens, ovWordRE_nodeCount]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  | succ k ih =>
    have hstep : (ovAltAux B hd off (k + 1) h).toPrefixTokens =
        6 :: ((ovWordRE (B ⟨off, by omega⟩) hd).toPrefixTokens ++
          (ovAltAux B hd (off + 1) k (by omega)).toPrefixTokens) := by
      simp [ovAltAux]
    have hlenW : (ovWordRE (B ⟨off, by omega⟩) hd).toPrefixTokens.length = 2 * d - 1 := by
      rw [RE.length_toPrefixTokens, ovWordRE_nodeCount]
    have hlenA : (ovAltAux B hd (off + 1) k (by omega)).toPrefixTokens.length =
        (k + 1) * (2 * d) - 1 := by
      rw [RE.length_toPrefixTokens, ovAltAux_nodeCount]
    rw [hstep]
    by_cases hi0 : i = 0
    · subst hi0
      have hpos : 0 < (k + 1) * (2 * d) := Nat.mul_pos (by omega) (by omega)
      simp [hpos]
    · by_cases hiW : i < 2 * d
      · have hlt1 : i < (k + 1) * (2 * d) := by
          have : 2 * d ≤ (k + 1) * (2 * d) := Nat.le_mul_of_pos_left _ (by omega); omega
        have hdiv : i / (2 * d) = 0 := Nat.div_eq_of_lt hiW
        have hmod : i % (2 * d) = i := Nat.mod_eq_of_lt hiW
        simp only [hlt1, ↓reduceDIte, ↓reduceIte, hdiv, hmod, hi0, Nat.add_zero]
        cases i with
        | zero => omega
        | succ i' =>
          simp only [List.getD_cons_succ, Nat.add_sub_cancel]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [List.length_append, hlenW]; omega), Option.getD_some,
            List.getElem_append_left (by omega)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      · cases i with
        | zero => omega
        | succ i' =>
          simp only [List.getD_cons_succ]
          have hshift : i' + 1 - 2 * d = i' - (2 * d - 1) := by omega
          have hget : ((ovWordRE (B ⟨off, by omega⟩) hd).toPrefixTokens ++
              (ovAltAux B hd (off + 1) k (by omega)).toPrefixTokens).getD i' 0 =
              (ovAltAux B hd (off + 1) k (by omega)).toPrefixTokens.getD (i' + 1 - 2 * d) 0 := by
            by_cases htot : i' < (2 * d - 1) + ((k + 1) * (2 * d) - 1)
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp [List.length_append, hlenW, hlenA]; omega),
                Option.getD_some, List.getElem_append_right (by omega)]
              simp only [hlenW, ← hshift]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by simp [List.length_append, hlenW, hlenA]; omega)]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rw [hget, ih (off + 1) (by omega) (i' + 1 - 2 * d)]
          have hmul1 : (k + 1) * (2 * d) = 2 * d + k * (2 * d) := by ring
          have hmul2 : (k + 1 + 1) * (2 * d) = 2 * d + (k + 1) * (2 * d) := by ring
          by_cases hmid : i' + 1 < (k + 1) * (2 * d)
          · have hsub : i' + 1 - 2 * d < k * (2 * d) := by omega
            have hdiv : (i' + 1) / (2 * d) = (i' + 1 - 2 * d) / (2 * d) + 1 := by
              conv_lhs => rw [show i' + 1 = (i' + 1 - 2 * d) + 2 * d by omega]
              rw [Nat.add_div_right _ (by omega : 0 < 2 * d)]
            have hmod : (i' + 1) % (2 * d) = (i' + 1 - 2 * d) % (2 * d) := by
              conv_lhs => rw [show i' + 1 = (i' + 1 - 2 * d) + 2 * d by omega]
              rw [Nat.add_mod_right]
            simp only [hmid, hsub, ↓reduceDIte, hdiv, hmod,
              show off + ((i' + 1 - 2 * d) / (2 * d) + 1) = off + 1 + (i' + 1 - 2 * d) / (2 * d)
                by omega]
          · have hnsub : ¬ i' + 1 - 2 * d < k * (2 * d) := by omega
            simp only [hmid, hnsub, ↓reduceDIte]
            by_cases hlast : i' + 1 < (k + 1 + 1) * (2 * d) - 1
            · have hl2 : i' + 1 - 2 * d < (k + 1) * (2 * d) - 1 := by omega
              simp only [hlast, hl2, ↓reduceIte,
                show off + 1 + k = off + (k + 1) by omega,
                show i' + 1 - 2 * d - k * (2 * d) = i' + 1 - (k + 1) * (2 * d) by omega]
            · have hnl2 : ¬ i' + 1 - 2 * d < (k + 1) * (2 * d) - 1 := by omega
              simp only [hlast, hnl2, ↓reduceIte]

/-- Query `q_B = # · (w_0 | ... | w_{n - 1}) · #` for Theorem 5.5 (`n ≥ 1`, `d ≥ 1`). -/
@[expose] noncomputable def ovQuery {n d : ℕ} (B : Fin n → Fin d → Bool) (hn : 1 ≤ n)
    (hd : 1 ≤ d) : RE (Fin 3) :=
  .concat (.atom (some ovSymH))
    (.concat (ovAltAux B hd 0 (n - 1) (by omega)) (.atom (some ovSymH)))

theorem ovQuery_lang {n d : ℕ} (B : Fin n → Fin d → Bool) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (ovQuery B hn hd).lang =
      {w | ∃ j : Fin n, w =
        ovSymH :: (List.ofFn (fun c : Fin d ↦ ovBitSym (B j c)) ++ [ovSymH])} := by
  ext w
  simp only [ovQuery, RE.lang_atom_some, RE.lang_concat,
    ovAltAux_lang, Language.mem_mul]
  constructor
  · rintro ⟨u₁, hu₁, v₁, ⟨u₂, ⟨j, _, _, rfl⟩, v₂, hv₂, rfl⟩, rfl⟩
    rw [show u₁ = [ovSymH] from hu₁, show v₂ = [ovSymH] from hv₂]
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨[ovSymH], rfl, List.ofFn (fun c : Fin d ↦ ovBitSym (B j c)) ++ [ovSymH],
      ⟨List.ofFn (fun c : Fin d ↦ ovBitSym (B j c)),
        ⟨j, Nat.zero_le _, by have := j.isLt; omega, rfl⟩, [ovSymH], rfl, rfl⟩, rfl⟩

theorem ovQuery_nodeCount {n d : ℕ} (B : Fin n → Fin d → Bool) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (ovQuery B hn hd).nodeCount = 2 * n * d + 3 := by
  simp only [ovQuery, RE.nodeCount_atom, RE.nodeCount_concat,
    ovAltAux_nodeCount]
  have h1 : (n - 1 + 1) * (2 * d) = 2 * n * d := by
    rw [Nat.sub_add_cancel hn]; ring
  have hpos : 1 ≤ 2 * n * d := Nat.mul_pos (Nat.mul_pos (by omega) hn) hd
  omega

theorem ovQuery_size {n d : ℕ} (B : Fin n → Fin d → Bool) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (ovQuery B hn hd).size = 4 * n * d + 5 := by
  simp only [ovQuery, RE.size_atom, RE.size_concat, ovAltAux_size]
  have h1 : (n - 1 + 1) * (4 * d) = 4 * n * d := by
    rw [Nat.sub_add_cancel hn]; ring
  have hpos : 4 ≤ 4 * n * d := by nlinarith
  omega

theorem ovQuery_toPrefixTokens_getD {n d : ℕ} (B : Fin n → Fin d → Bool) (hn : 1 ≤ n)
    (hd : 1 ≤ d) (i : ℕ) :
    (ovQuery B hn hd).toPrefixTokens.getD i 0 =
      if i = 0 then 5
      else if i = 1 then 3
      else if i = 2 then 5
      else if i < 2 * n * d + 2 then
        (ovAltAux B hd 0 (n - 1) (by omega)).toPrefixTokens.getD (i - 3) 0
      else if i = 2 * n * d + 2 then 3
      else 0 := by
  have htok : (ovQuery B hn hd).toPrefixTokens =
      5 :: 3 :: 5 :: ((ovAltAux B hd 0 (n - 1) (by omega)).toPrefixTokens ++ [3]) := by
    simp [ovQuery, ovSymH]
  have hlenA : (ovAltAux B hd 0 (n - 1) (by omega)).toPrefixTokens.length = 2 * n * d - 1 := by
    rw [RE.length_toPrefixTokens, ovAltAux_nodeCount, Nat.sub_add_cancel hn]; ring_nf
  have hpos : 1 ≤ 2 * n * d := Nat.mul_pos (Nat.mul_pos (by omega) hn) hd
  rw [htok]
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | i + 3 =>
    simp only [List.getD_cons_succ, show i + 3 ≠ 0 by omega, show i + 3 ≠ 1 by omega,
      show i + 3 ≠ 2 by omega, ↓reduceIte, show i + 3 - 3 = i by omega]
    by_cases hlt : i < 2 * n * d - 1
    · simp only [show i + 3 < 2 * n * d + 2 by omega, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [List.length_append, hlenA]; omega), Option.getD_some,
        List.getElem_append_left (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · by_cases heq : i = 2 * n * d - 1
      · simp only [show i + 3 = 2 * n * d + 2 by omega, Nat.lt_irrefl, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [List.length_append, hlenA]; omega), Option.getD_some,
          List.getElem_append_right (by omega)]
        simp only [hlenA, show i - (2 * n * d - 1) = 0 by omega]
        rfl
      · simp only [show ¬ i + 3 < 2 * n * d + 2 by omega, show i + 3 ≠ 2 * n * d + 2 by omega,
          ↓reduceIte]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [List.length_append, hlenA]; omega)]
        rfl

/-! ### 3. Sparse Graph Database Construction `ovDB A` -/

/-- Sparse graph database `D_A` for Theorem 5.5 (`m ≥ 1`, `d ≥ 1`, `2 + m * (d + 1)` vertices):
- `0` = `s`, `1` = `t`,
- `2 + i * (d + 1) + j` = `v_{i, j}` (`i < m`, `j ≤ d`). -/
@[expose] noncomputable def ovDB {m d : ℕ} (A : Fin m → Fin d → Bool) (_hm : 1 ≤ m)
    (hd : 1 ≤ d) : AdjGraphDB (Fin 3) where
  numVerts := 2 + m * (d + 1)
  adj := fun u x ↦
    match x with
    | none => []
    | some c =>
      if c = ovSymH then
        if u.val = 0 then
          (List.finRange m).map (fun i ↦ ⟨2 + i.val * (d + 1), by
            have hi := i.isLt
            have : i.val * (d + 1) < m * (d + 1) := Nat.mul_lt_mul_of_pos_right hi (by omega)
            omega⟩)
        else if h2 : 2 ≤ u.val ∧ (u.val - 2) % (d + 1) = d then
          [⟨1, by omega⟩]
        else []
      else if c = ovSym0 then
        if h2 : 2 ≤ u.val ∧ (u.val - 2) % (d + 1) < d then
          [⟨u.val + 1, by
            have hu := u.isLt
            have hcomm : m * (d + 1) = (d + 1) * m := Nat.mul_comm _ _
            have hdiv : (u.val - 2) / (d + 1) < m :=
              Nat.div_lt_of_lt_mul (by omega)
            have hdm := Nat.div_add_mod (u.val - 2) (d + 1)
            have hmul : ((u.val - 2) / (d + 1) + 1) * (d + 1) ≤ m * (d + 1) :=
              Nat.mul_le_mul_right (d + 1) hdiv
            have hmul2 : ((u.val - 2) / (d + 1) + 1) * (d + 1) =
                (d + 1) * ((u.val - 2) / (d + 1)) + (d + 1) := by ring
            omega⟩]
        else []
      else
        if h2 : 2 ≤ u.val ∧ (u.val - 2) % (d + 1) < d then
          let iv : Fin m := ⟨(u.val - 2) / (d + 1),
            Nat.div_lt_of_lt_mul (by
              have := u.isLt; have hcomm : m * (d + 1) = (d + 1) * m := Nat.mul_comm _ _; omega)⟩
          let jv : Fin d := ⟨(u.val - 2) % (d + 1), h2.2⟩
          if !A iv jv then
            [⟨u.val + 1, by
              have hdm := Nat.div_add_mod (u.val - 2) (d + 1)
              have hmul : (iv.val + 1) * (d + 1) ≤ m * (d + 1) :=
                Nat.mul_le_mul_right (d + 1) iv.isLt
              have hmul2 : (iv.val + 1) * (d + 1) = (d + 1) * iv.val + (d + 1) := by ring
              dsimp only [iv] at hmul hmul2; omega⟩]
          else []
        else []
  adj_nodup := fun u x ↦ by
    cases x with
    | none => exact List.nodup_nil
    | some c =>
      dsimp only
      split_ifs
      · refine List.Nodup.map ?_ (List.nodup_finRange m)
        intro i₁ i₂ heq
        simp only [Fin.mk.injEq] at heq
        have : i₁.val * (d + 1) = i₂.val * (d + 1) := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d + 1) this)
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_nil
  adj_none_empty := fun _ ↦ rfl

theorem ovDB_numVerts {m d : ℕ} (A : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (ovDB A hm hd).numVerts = 2 + m * (d + 1) := rfl

/-- CSR adjacency-list values for vertex `u` and option-label code `c < 4` in `ovDB X hm hd`. -/
@[expose] noncomputable def ovBlkList {m d : ℕ} (X : Fin m → Fin d → Bool)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (u c : ℕ) : List ℕ :=
  if hu : u < 2 + m * (d + 1) then
    if hc : c < 4 then
      ((ovDB X hm hd).adj ⟨u, hu⟩ ((optionCode (Sym := Fin 3)).symm ⟨c, by simpa using hc⟩)).map
        Fin.val
    else []
  else []

theorem ovBlkList_of_lt {m d : ℕ} (X : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (u c : ℕ) (hu : u < 2 + m * (d + 1)) (hc : c < 4) :
    ovBlkList X hm hd u c =
      ((ovDB X hm hd).adj ⟨u, hu⟩ ((optionCode (Sym := Fin 3)).symm ⟨c, by simpa using hc⟩)).map
        Fin.val := by
  simp only [ovBlkList, hu, hc, ↓reduceDIte]

theorem ovDB_adj_map_val {m d : ℕ} (X : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (u c : ℕ) (hu : u < 2 + m * (d + 1)) (hc : c < 4) :
    ovBlkList X hm hd u c =
      if c = 0 then []
      else if c = 1 then
        if 2 ≤ u ∧ (u - 2) % (d + 1) < d then [u + 1] else []
      else if c = 2 then
        if h2 : 2 ≤ u ∧ (u - 2) % (d + 1) < d then
          let iv : Fin m := ⟨(u - 2) / (d + 1),
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
          let jv : Fin d := ⟨(u - 2) % (d + 1), h2.2⟩
          if !X iv jv then [u + 1] else []
        else []
      else
        if u = 0 then (List.finRange m).map (fun i ↦ 2 + i.val * (d + 1))
        else if 2 ≤ u ∧ (u - 2) % (d + 1) = d then [1]
        else [] := by
  dsimp only [ovBlkList]
  simp only [hu, hc, ↓reduceDIte]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
  · rw [show (⟨0, by simp⟩ : Fin (Fintype.card (Fin 3) + 1)) = ⟨0, by decide⟩ from rfl,
      optionCode_symm_fin3_0]
    simp [ovDB]
  · rw [show (⟨1, by simp⟩ : Fin (Fintype.card (Fin 3) + 1)) = ⟨1, by decide⟩ from rfl,
      optionCode_symm_fin3_1]
    simp only [ovDB, ovSym0_ne_ovSymH, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    split_ifs <;> simp
  · rw [show (⟨2, by simp⟩ : Fin (Fintype.card (Fin 3) + 1)) = ⟨2, by decide⟩ from rfl,
      optionCode_symm_fin3_2]
    simp only [ovDB, ovSym1_ne_ovSymH, ovSym0_ne_ovSym1.symm, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    split_ifs <;> simp
  · rw [show (⟨3, by simp⟩ : Fin (Fintype.card (Fin 3) + 1)) = ⟨3, by decide⟩ from rfl,
      optionCode_symm_fin3_3]
    simp only [ovDB, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
    split_ifs <;> simp [List.map_map]

private theorem ovDB_edge_iff {m d : ℕ} (A : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (u v : Fin (2 + m * (d + 1))) (x : Option (Fin 3)) :
    (u, x, v) ∈ (ovDB A hm hd).toGraphDB.edges ↔
      (x = some ovSymH ∧
        ((u.val = 0 ∧ ∃ i : Fin m, v.val = 2 + i.val * (d + 1)) ∨
         (∃ i : Fin m, u.val = 2 + i.val * (d + 1) + d ∧ v.val = 1))) ∨
      (x = some ovSym0 ∧
        ∃ (i : Fin m) (j : Fin d),
          u.val = 2 + i.val * (d + 1) + j.val ∧ v.val = 2 + i.val * (d + 1) + (j.val + 1)) ∨
      (x = some ovSym1 ∧
        ∃ (i : Fin m) (j : Fin d),
          u.val = 2 + i.val * (d + 1) + j.val ∧ v.val = 2 + i.val * (d + 1) + (j.val + 1) ∧
          A i j = false) := by
  have hm_eq : (u, x, v) ∈ (ovDB A hm hd).toGraphDB.edges ↔
      @Membership.mem (Fin (2 + m * (d + 1))) (List (Fin (2 + m * (d + 1))))
        List.instMembership ((ovDB A hm hd).adj u x) v :=
    AdjSigmaGraph.mem_toSigmaGraph_edges (ovDB A hm hd).toAdjSigmaGraph u x v
  rw [hm_eq]
  cases x with
  | none =>
    simp only [ovDB, List.not_mem_nil, false_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> nomatch h
  | some c =>
    rcases ovSym_trichotomy c with rfl | rfl | rfl
    · -- c = ovSym0
      simp only [ovDB, ovSym0_ne_ovSymH, ↓reduceIte, Option.some.injEq,
        ovSym0_ne_ovSym1, false_and, false_or, or_false, true_and]
      constructor
      · intro hv
        split_ifs at hv with h2
        · simp only [List.mem_singleton, Fin.ext_iff] at hv
          let iv : Fin m := ⟨(u.val - 2) / (d + 1),
            Nat.div_lt_of_lt_mul (by have := u.isLt; have := Nat.mul_comm m (d + 1); omega)⟩
          let jv : Fin d := ⟨(u.val - 2) % (d + 1), h2.2⟩
          have hdm := Nat.div_add_mod (u.val - 2) (d + 1)
          rw [Nat.mul_comm] at hdm
          exact ⟨iv, jv, by dsimp [iv, jv]; omega, by dsimp [iv, jv]; omega⟩
        · exact False.elim (List.not_mem_nil hv)
      · rintro ⟨i, j, hu, hv⟩
        have hmod : (u.val - 2) % (d + 1) = j.val := by
          rw [show u.val - 2 = j.val + i.val * (d + 1) by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by have := j.isLt; omega)]
        have h2 : 2 ≤ u.val ∧ (u.val - 2) % (d + 1) < d := ⟨by omega, by rw [hmod]; exact j.isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true h2)]
        simp only [List.mem_singleton, Fin.ext_iff]; omega
    · -- c = ovSym1
      simp only [ovDB, ovSym1_ne_ovSymH, ovSym0_ne_ovSym1.symm,
        ↓reduceIte, Option.some.injEq, false_and, false_or, true_and]
      constructor
      · intro hv
        split_ifs at hv with h2 hA
        · simp only [List.mem_singleton, Fin.ext_iff] at hv
          let iv : Fin m := ⟨(u.val - 2) / (d + 1),
            Nat.div_lt_of_lt_mul (by have := u.isLt; have := Nat.mul_comm m (d + 1); omega)⟩
          let jv : Fin d := ⟨(u.val - 2) % (d + 1), h2.2⟩
          have hdm := Nat.div_add_mod (u.val - 2) (d + 1)
          rw [Nat.mul_comm] at hdm
          exact ⟨iv, jv, by dsimp [iv, jv]; omega, by dsimp [iv, jv]; omega,
            by simpa [iv, jv] using hA⟩
        · exact False.elim (List.not_mem_nil hv)
        · exact False.elim (List.not_mem_nil hv)
      · rintro ⟨i, j, hu, hv, hA⟩
        have hdiv : (u.val - 2) / (d + 1) = i.val := by
          rw [show u.val - 2 = j.val + i.val * (d + 1) by omega,
            Nat.add_mul_div_right _ _ (by omega : 0 < d + 1),
            Nat.div_eq_of_lt (by have := j.isLt; omega), Nat.zero_add]
        have hmod : (u.val - 2) % (d + 1) = j.val := by
          rw [show u.val - 2 = j.val + i.val * (d + 1) by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by have := j.isLt; omega)]
        have h2 : 2 ≤ u.val ∧ (u.val - 2) % (d + 1) < d := ⟨by omega, by rw [hmod]; exact j.isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true h2)]
        have hiv : (⟨(u.val - 2) / (d + 1),
            Nat.div_lt_of_lt_mul (by have := u.isLt; have := Nat.mul_comm m (d + 1); omega)⟩ :
            Fin m) = i :=
          Fin.ext hdiv
        have hjv : (⟨(u.val - 2) % (d + 1), h2.2⟩ : Fin d) = j := Fin.ext hmod
        rw [hiv, hjv, hA]
        simp only [Bool.not_false, ↓reduceIte, List.mem_singleton, Fin.ext_iff]; omega
    · -- c = ovSymH
      simp only [ovDB, ↓reduceIte, Option.some.injEq,
        ovSym0_ne_ovSymH.symm, ovSym1_ne_ovSymH.symm, false_and, or_false, true_and]
      by_cases hu0 : u.val = 0
      · simp only [hu0, ↓reduceIte, List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
        constructor
        · rintro ⟨i, hi⟩; left; exact ⟨i, hi.symm⟩
        · rintro (⟨i, hi⟩ | ⟨i, h0, _⟩)
          · exact ⟨i, hi.symm⟩
          · omega
      · simp only [hu0, ↓reduceIte, false_and, false_or]
        constructor
        · intro hv
          split_ifs at hv with h2
          · simp only [List.mem_singleton, Fin.ext_iff] at hv
            let iv : Fin m := ⟨(u.val - 2) / (d + 1),
              Nat.div_lt_of_lt_mul (by have := u.isLt; have := Nat.mul_comm m (d + 1); omega)⟩
            have hdm := Nat.div_add_mod (u.val - 2) (d + 1)
            rw [Nat.mul_comm] at hdm
            exact ⟨iv, by dsimp [iv]; omega, hv⟩
          · exact False.elim (List.not_mem_nil hv)
        · rintro ⟨i, hu, hv⟩
          have hmod : (u.val - 2) % (d + 1) = d := by
            rw [show u.val - 2 = d + i.val * (d + 1) by omega, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega)]
          have h2 : 2 ≤ u.val ∧ (u.val - 2) % (d + 1) = d := ⟨by omega, hmod⟩
          rw [dite_eq_left_of_eq_true (eq_true h2)]
          simp only [List.mem_singleton, Fin.ext_iff]; exact hv

/-- **Sparsity** of `ovDB A`: `|E| ≤ 2 * |V|` for every `A` (in fact `|E| ≤ 2 * m * (d + 1)`). -/
theorem ovDB_sparse {m d : ℕ} (A : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (ovDB A hm hd).toGraphDB.edges.card ≤ 2 * (ovDB A hm hd).numVerts ∧
    (ovDB A hm hd).toGraphDB.graph.size ≤ 2 * (2 + m * (d + 1)) := by
  have hcard := AdjSigmaGraph.card_toSigmaGraph_edges (ovDB A hm hd).toAdjSigmaGraph
  have hsum : (ovDB A hm hd).toGraphDB.edges.card ≤ 2 * m * (d + 1) := by
    rw [show (ovDB A hm hd).toGraphDB.edges =
      (ovDB A hm hd).toAdjSigmaGraph.toSigmaGraph.edges from rfl,
      hcard]
    -- Sum of per-vertex degree bounds over all `2 + m * (d + 1)` vertices
    have hsplit : ∑ u : Fin (2 + m * (d + 1)),
        (if u.val = 0 then m else if u.val = 1 then 0 else
          if (u.val - 2) % (d + 1) = d then 1 else 2) = 2 * m * (d + 1) := by
      -- Count directly: `u = 0` contributes `m`; `u = 1` contributes `0`;
      -- `m` vertices with `rem = d` contribute `1` each; `m * d` vertices with `rem < d` contribute
      -- `2`.
      -- Total = `m + m + 2 * m * d = 2 * m * (d + 1)`!
      have h0 : ∑ u : Fin (2 + m * (d + 1)),
          (if u.val = 0 then m else if u.val = 1 then 0 else
            if (u.val - 2) % (d + 1) = d then 1 else 2) =
          m + ∑ k ∈ Finset.range (m * (d + 1)),
            if k % (d + 1) = d then 1 else 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun u ↦
          if u = 0 then m else if u = 1 then 0 else if (u - 2) % (d + 1) = d then 1 else 2)]
        rw [show 2 + m * (d + 1) = m * (d + 1) + 2 by omega]
        have hshift : ∀ r, ∑ u ∈ Finset.range (r + 2),
            (if u = 0 then m else if u = 1 then 0 else
              if (u - 2) % (d + 1) = d then 1 else 2) =
            m + ∑ k ∈ Finset.range r, if k % (d + 1) = d then 1 else 2 := by
          intro r
          induction r with
          | zero => simp [Finset.sum_range_succ]
          | succ r ih =>
            rw [show r + 1 + 2 = (r + 2) + 1 by omega, Finset.sum_range_succ, ih,
              Finset.sum_range_succ]
            simp only [show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega, ↓reduceIte,
              show r + 2 - 2 = r by omega]
            omega
        exact hshift (m * (d + 1))
      rw [h0]
      have hblk : ∀ r, ∑ k ∈ Finset.range (r * (d + 1)),
          (if k % (d + 1) = d then 1 else 2) = r * (2 * d + 1) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [show (r + 1) * (d + 1) = r * (d + 1) + (d + 1) by ring, Finset.sum_range_add, ih]
          have hone : ∑ x ∈ Finset.range (d + 1),
              (if (r * (d + 1) + x) % (d + 1) = d then 1 else 2) = 2 * d + 1 := by
            rw [Finset.sum_range_succ]
            have hlast : (r * (d + 1) + d) % (d + 1) = d := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hrest : ∑ x ∈ Finset.range d,
                (if (r * (d + 1) + x) % (d + 1) = d then 1 else 2) = 2 * d := by
              calc ∑ x ∈ Finset.range d, (if (r * (d + 1) + x) % (d + 1) = d then 1 else 2)
                  = ∑ _x ∈ Finset.range d, 2 := by
                    apply Finset.sum_congr rfl; intro x hx
                    have hx' : x < d := Finset.mem_range.mp hx
                    have hm' : (r * (d + 1) + x) % (d + 1) = x := by
                      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                    simp [hm', show x ≠ d by omega]
                _ = 2 * d := by simp; ring
            rw [hrest, hlast]; simp
          rw [hone]; ring
      rw [hblk m]; ring
    have hperV' : ∀ u : Fin (2 + m * (d + 1)),
        ∑ x : Option (Fin 3), ((ovDB A hm hd).adj u x).length ≤
          if u.val = 0 then m else if u.val = 1 then 0 else
            if (u.val - 2) % (d + 1) = d then 1 else 2 := by
      intro u
      have huniv : (Finset.univ : Finset (Option (Fin 3))) =
          {none, some ovSym0, some ovSym1, some ovSymH} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases x with
        | none => left; rfl
        | some c =>
          rcases ovSym_trichotomy c with rfl | rfl | rfl <;> [right; right; right]
          · left; rfl
          · right; left; rfl
          · right; right; rfl
      rw [huniv, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp [ovSym0_ne_ovSym1, ovSym0_ne_ovSymH]),
        Finset.sum_insert (by simp [ovSym1_ne_ovSymH]), Finset.sum_singleton]
      have hnone : ((ovDB A hm hd).adj u none).length = 0 := rfl
      by_cases hu0 : u.val = 0
      · simp [ovDB, ovSym0_ne_ovSymH, ovSym1_ne_ovSymH, ovSym0_ne_ovSym1.symm, hu0]
      · by_cases hu1 : u.val = 1
        · simp [ovDB, ovSym0_ne_ovSymH, ovSym1_ne_ovSymH, ovSym0_ne_ovSym1.symm, hu1]
        · by_cases hrem : (u.val - 2) % (d + 1) = d
          · simp [ovDB, ovSym0_ne_ovSymH, ovSym1_ne_ovSymH, ovSym0_ne_ovSym1.symm, hu0, hu1,
              hrem, show 2 ≤ u.val by omega]
          · simp only [ovDB, ovSym0_ne_ovSymH, ovSym1_ne_ovSymH, ovSym0_ne_ovSym1.symm, hu0, hu1,
              hrem, and_false, ↓reduceIte, ↓reduceDIte]
            split_ifs <;> simp
    calc ∑ u : Fin (2 + m * (d + 1)), ∑ x : Option (Fin 3), ((ovDB A hm hd).adj u x).length
        ≤ ∑ u : Fin (2 + m * (d + 1)),
            (if u.val = 0 then m else if u.val = 1 then 0 else
              if (u.val - 2) % (d + 1) = d then 1 else 2) := Finset.sum_le_sum (fun u _ ↦ hperV' u)
      _ = 2 * m * (d + 1) := hsplit
  have hmul : 2 * m * (d + 1) = 2 * (m * (d + 1)) := by ring
  refine ⟨by change (ovDB A hm hd).toGraphDB.edges.card ≤ 2 * (2 + m * (d + 1)); omega, ?_⟩
  have hv : (ovDB A hm hd).toGraphDB.verts.card = 2 + m * (d + 1) := by
    change (Finset.univ : Finset (Fin (2 + m * (d + 1)))).card = 2 + m * (d + 1)
    simp
  simp only [SigmaGraph.size_eq, GraphDB.verts_eq, GraphDB.edges_eq] at hv hsum ⊢
  exact max_le (by omega) (by omega)

/-! ### 4. Exact Semantic Equivalence `rpqTestPred (ovDB A, ovQuery B, 0, 1) ↔ Orthogonality` -/

private theorem ovDB_bitPath_iff {m d : ℕ} (A : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (b : Fin d → Bool) (i : Fin m) :
    ∀ (k : ℕ) (hk : k ≤ d) (u v : Fin (2 + m * (d + 1)))
      (p : (ovDB A hm hd).toGraphDB.graph.Path u v),
      u.val = 2 + i.val * (d + 1) + (d - k) →
      p.word = List.ofFn (fun c : Fin k ↦ ovBitSym (b ⟨d - k + c.val, by omega⟩)) →
      v.val = 2 + i.val * (d + 1) + d ∧
      ∀ c : Fin k, !(A i ⟨d - k + c.val, by omega⟩ && b ⟨d - k + c.val, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro _ u v p hu hw
    cases p with
    | nil _ => exact ⟨by omega, fun c ↦ Fin.elim0 c⟩
    | @cons _ w _ x he rest =>
      have hmem := (ovDB_edge_iff A hm hd _ w x).mp he
      rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · change ovSymH :: rest.word = [] at hw; exact False.elim (List.cons_ne_nil _ _ hw)
      · change ovSym0 :: rest.word = [] at hw; exact False.elim (List.cons_ne_nil _ _ hw)
      · change ovSym1 :: rest.word = [] at hw; exact False.elim (List.cons_ne_nil _ _ hw)
  | succ k ih =>
    intro hk u v p hu hw
    cases p with
    | nil _ =>
      rw [List.ofFn_succ] at hw
      change [] = _ :: _ at hw
      exact False.elim (List.cons_ne_nil _ _ hw.symm)
    | @cons _ w _ x he rest =>
      have hmem := (ovDB_edge_iff A hm hd _ w x).mp he
      rw [List.ofFn_succ] at hw
      have hdiv_u : (u.val - 2) / (d + 1) = i.val := by
        rw [show u.val - 2 = (d - (k + 1)) + i.val * (d + 1) by omega,
          Nat.add_mul_div_right _ _ (by omega : 0 < d + 1),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod_u : (u.val - 2) % (d + 1) = d - (k + 1) := by
        rw [show u.val - 2 = (d - (k + 1)) + i.val * (d + 1) by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
      rcases hmem with ⟨rfl, _⟩ | ⟨rfl, i', j', hui, hwi⟩ | ⟨rfl, i', j', hui, hwi, hA⟩
      · change ovSymH :: rest.word = _ :: _ at hw
        exact False.elim (ovBitSym_ne_ovSymH _ (List.cons.inj hw).1.symm)
      · change ovSym0 :: rest.word = _ :: _ at hw
        rcases List.cons.inj hw with ⟨hw1, hw2⟩
        have hi' : i' = i := Fin.ext (by
          have h1 : (u.val - 2) / (d + 1) = i'.val := by
            rw [show u.val - 2 = j'.val + i'.val * (d + 1) by omega,
              Nat.add_mul_div_right _ _ (by omega : 0 < d + 1),
              Nat.div_eq_of_lt (by have := j'.isLt; omega), Nat.zero_add]
          omega)
        subst hi'
        have hj' : j'.val = d - (k + 1) := by omega
        have hb0 : b ⟨d - (k + 1), by omega⟩ = false := by
          cases hb : b ⟨d - (k + 1), by omega⟩
          · rfl
          · simp only [ovBitSym, Fin.val_zero, Nat.add_zero, hb, ↓reduceIte] at hw1
            exact False.elim (ovSym0_ne_ovSym1 hw1)
        have hword_rest : rest.word =
            List.ofFn (fun c : Fin k ↦ ovBitSym (b ⟨d - k + c.val, by omega⟩)) :=
          hw2.trans (congrArg List.ofFn (funext fun c ↦
            congrArg (fun x ↦ ovBitSym (b x)) (Fin.ext (by simp only [Fin.val_succ]; omega))))
        obtain ⟨hv, hrest⟩ := ih (by omega) w v rest (by omega) hword_rest
        refine ⟨hv, fun c ↦ ?_⟩
        cases c using Fin.cases with
        | zero => simp [hb0]
        | succ c' => simpa [show d - (k + 1) + (c'.val + 1) =
          d - k + c'.val by omega] using hrest c'
      · change ovSym1 :: rest.word = _ :: _ at hw
        rcases List.cons.inj hw with ⟨_, hw2⟩
        have hi' : i' = i := Fin.ext (by
          have h1 : (u.val - 2) / (d + 1) = i'.val := by
            rw [show u.val - 2 = j'.val + i'.val * (d + 1) by omega,
              Nat.add_mul_div_right _ _ (by omega : 0 < d + 1),
              Nat.div_eq_of_lt (by have := j'.isLt; omega), Nat.zero_add]
          omega)
        subst hi'
        have hj'_val : j'.val = d - (k + 1) := by omega
        have hj' : j' = ⟨d - (k + 1), by omega⟩ := Fin.ext hj'_val
        rw [hj'] at hA
        have hword_rest : rest.word =
            List.ofFn (fun c : Fin k ↦ ovBitSym (b ⟨d - k + c.val, by omega⟩)) :=
          hw2.trans (congrArg List.ofFn (funext fun c ↦
            congrArg (fun x ↦ ovBitSym (b x)) (Fin.ext (by simp only [Fin.val_succ]; omega))))
        obtain ⟨hv, hrest⟩ := ih (by omega) w v rest (by omega) hword_rest
        refine ⟨hv, fun c ↦ ?_⟩
        cases c using Fin.cases with
        | zero => simp [hA]
        | succ c' => simpa [show d - (k + 1) + (c'.val + 1) =
          d - k + c'.val by omega] using hrest c'

/-- Exact semantic equivalence for Theorem 5.5: `(0, 1) ∈ (ovQuery B)(ovDB A)` iff some vector in
`A` is orthogonal to some vector in `B`. -/
theorem ovDB_test_iff {m n d : ℕ} (A : Fin m → Fin d → Bool) (B : Fin n → Fin d → Bool)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    rpqTestPred (ovDB A hm hd, ovQuery B hn hd, 0, 1) ↔
      ∃ (i : Fin m) (j : Fin n), ∀ c : Fin d, !(A i c && B j c) := by
  rw [rpqTestPred_iff, AdjGraphDB.mem_rpqEvalNat_iff]
  have h0_lt : 0 < (ovDB A hm hd).numVerts := by simp [ovDB]
  have h1_lt : 1 < (ovDB A hm hd).numVerts := by simp [ovDB]; omega
  simp only [h0_lt, h1_lt, exists_true_left, rpqEval_eq, Set.mem_ofPred,
    AdjGraphDB.toGraphDB_eq, GraphDB.verts_eq, AdjSigmaGraph.toSigmaGraph_eq, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨p, hpw⟩
    rw [ovQuery_lang] at hpw
    rcases hpw with ⟨j, hpw⟩
    cases p with
    | @cons _ w _ x he rest =>
      have hmem := (ovDB_edge_iff A hm hd _ w x).mp he
      rcases hmem with ⟨rfl, (⟨_, i, hw⟩ | ⟨_, h0, _⟩)⟩ | ⟨rfl, _, _, h0, _⟩ | ⟨rfl, _, _, h0, _, _⟩
      · change ovSymH :: rest.word = ovSymH :: _ at hpw
        replace hpw := (List.cons.inj hpw).2
        -- Split off the final `#`-edge from `rest`
        have hsplit : ∀ {a b : Fin (2 + m * (d + 1))} (q : (ovDB A hm hd).toGraphDB.graph.Path a b)
            (L : List (Fin 3)), (∀ s ∈ L, s ≠ ovSymH) → q.word = L ++ [ovSymH] →
            ∃ c : Fin (2 + m * (d + 1)), ∃ q' : (ovDB A hm hd).toGraphDB.graph.Path a c,
              q'.word = L := by
          intro a b q
          induction q with
          | nil _ =>
            intro L _ hL
            change [] = L ++ [ovSymH] at hL
            exact False.elim (List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _) hL.symm)
          | @cons a d' b y hey qrest ih =>
            intro L hnoH hL
            cases L with
            | nil =>
              exact ⟨a, .nil (Finset.mem_univ a), rfl⟩
            | cons s Ls =>
              have hs_ne : s ≠ ovSymH := hnoH s (List.mem_cons_self ..)
              have hmy := (ovDB_edge_iff A hm hd a d' y).mp hey
              rcases hmy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · change ovSymH :: qrest.word = s :: (Ls ++ [ovSymH]) at hL
                exact False.elim (hs_ne (List.cons.inj hL).1.symm)
              · change ovSym0 :: qrest.word = s :: (Ls ++ [ovSymH]) at hL
                rcases List.cons.inj hL with ⟨hL1, hL2⟩
                obtain ⟨c, q', hq'⟩ := ih Ls (fun t ht ↦ hnoH t (List.mem_cons_of_mem _ ht)) hL2
                exact ⟨c, .cons hey q', congrArg₂ List.cons hL1 hq'⟩
              · change ovSym1 :: qrest.word = s :: (Ls ++ [ovSymH]) at hL
                rcases List.cons.inj hL with ⟨hL1, hL2⟩
                obtain ⟨c, q', hq'⟩ := ih Ls (fun t ht ↦ hnoH t (List.mem_cons_of_mem _ ht)) hL2
                exact ⟨c, .cons hey q', congrArg₂ List.cons hL1 hq'⟩
        have hnoH : ∀ s ∈ List.ofFn (fun c : Fin d ↦ ovBitSym (B j c)), s ≠ ovSymH := by
          intro s hs; rw [List.mem_ofFn] at hs; rcases hs with ⟨c, rfl⟩; exact ovBitSym_ne_ovSymH _
        obtain ⟨c, q', hq'⟩ := hsplit rest _ hnoH hpw
        have hres := ovDB_bitPath_iff A hm hd (B j) i d le_rfl w c q' (by omega)
          (hq'.trans (congrArg List.ofFn (funext fun t ↦
            congrArg (fun x ↦ ovBitSym (B j x)) (Fin.ext (by dsimp only; omega)))))
        exact ⟨i, j, fun t ↦ by simpa using hres.2 t⟩
      · dsimp only at h0; omega
      · dsimp only at h0; omega
      · dsimp only at h0; omega
  · rintro ⟨i, j, horth⟩
    let D := (ovDB A hm hd).toGraphDB.graph
    have hchain : ∀ k (hk : k ≤ d),
        ∃ p : D.Path ⟨2 + i.val * (d + 1) + (d - k), by
          have : i.val * (d + 1) + (d - k) < m * (d + 1) := by
            have := Nat.mul_le_mul_right (d + 1) (show i.val + 1 ≤ m from i.isLt)
            have : (i.val + 1) * (d + 1) = i.val * (d + 1) + (d + 1) := by ring
            omega
          change 2 + i.val * (d + 1) + (d - k) < 2 + m * (d + 1); omega⟩
        ⟨2 + i.val * (d + 1) + d, by
          have : i.val * (d + 1) + d < m * (d + 1) := by
            have := Nat.mul_le_mul_right (d + 1) (show i.val + 1 ≤ m from i.isLt)
            have : (i.val + 1) * (d + 1) = i.val * (d + 1) + (d + 1) := by ring
            omega
          change 2 + i.val * (d + 1) + d < 2 + m * (d + 1); omega⟩,
        p.word = List.ofFn (fun c : Fin k ↦ ovBitSym (B j ⟨d - k + c.val, by omega⟩)) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨.nil (Finset.mem_univ _), rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨p, hp⟩ := ih (by omega)
        let pos : Fin d := ⟨d - (k + 1), by omega⟩
        have hstep_edge : (⟨2 + i.val * (d + 1) + (d - (k + 1)), by
              have := Nat.mul_le_mul_right (d + 1) (show i.val + 1 ≤ m from i.isLt)
              have : (i.val + 1) * (d + 1) = i.val * (d + 1) + (d + 1) := by ring
              change 2 + i.val * (d + 1) + (d - (k + 1)) < 2 + m * (d + 1); omega⟩,
            some (ovBitSym (B j pos)),
            ⟨2 + i.val * (d + 1) + (d - k), by
              have := Nat.mul_le_mul_right (d + 1) (show i.val + 1 ≤ m from i.isLt)
              have : (i.val + 1) * (d + 1) = i.val * (d + 1) + (d + 1) := by ring
              change 2 + i.val * (d + 1) + (d - k) < 2 + m * (d + 1); omega⟩) ∈ D.edges := by
          apply (ovDB_edge_iff A hm hd _ _ _).mpr
          cases hb : B j pos
          · right; left
            refine ⟨by simp [ovBitSym], i, pos, by simp [pos], by simp [pos]; omega⟩
          · right; right
            have hAf : A i pos = false := by
              have h1 := horth pos; simp only [hb, Bool.and_true, Bool.not_eq_true'] at h1; exact h1
            refine ⟨by simp [ovBitSym], i, pos, by simp [pos], by simp [pos]; omega, hAf⟩
        refine ⟨.cons hstep_edge p, ?_⟩
        rw [SigmaGraph.Path.word_cons, hp, List.ofFn_succ]
        simp only [Option.toList, List.singleton_append]
        refine congrArg₂ List.cons rfl (congrArg List.ofFn ?_)
        funext c; congr 2; apply Fin.ext; simp; omega
    obtain ⟨pMid, hpMid⟩ := hchain d le_rfl
    have he0 : (⟨0, h0_lt⟩, some ovSymH, ⟨2 + i.val * (d + 1) + (d - d), by
        have := Nat.mul_le_mul_right (d + 1) (show i.val + 1 ≤ m from i.isLt)
        have : (i.val + 1) * (d + 1) = i.val * (d + 1) + (d + 1) := by ring
        change 2 + i.val * (d + 1) + (d - d) < 2 + m * (d + 1); omega⟩) ∈ D.edges :=
      (ovDB_edge_iff A hm hd _ _ _).mpr (Or.inl ⟨rfl, Or.inl ⟨rfl, i, by simp⟩⟩)
    have heF : (⟨2 + i.val * (d + 1) + d, by
        have := Nat.mul_le_mul_right (d + 1) (show i.val + 1 ≤ m from i.isLt)
        have : (i.val + 1) * (d + 1) = i.val * (d + 1) + (d + 1) := by ring
        change 2 + i.val * (d + 1) + d < 2 + m * (d + 1); omega⟩,
        some ovSymH, ⟨1, h1_lt⟩) ∈ D.edges :=
      (ovDB_edge_iff A hm hd _ _ _).mpr (Or.inl ⟨rfl, Or.inr ⟨i, rfl, rfl⟩⟩)
    refine ⟨.cons he0 (pMid.append (.single heF)), ?_⟩
    rw [ovQuery_lang]
    refine ⟨j, ?_⟩
    change (SigmaGraph.Path.cons he0 (pMid.append (.single heF))).word = _
    rw [SigmaGraph.Path.word_cons, SigmaGraph.Path.word_append, hpMid]
    simp only [Option.toList, List.singleton_append, SigmaGraph.Path.single_eq,
      SigmaGraph.Path.word_nil, SigmaGraph.Path.word_cons, List.append_nil]
    refine congrArg₂ List.cons rfl (congrArg (· ++ [ovSymH]) (congrArg List.ofFn ?_))
    funext c; congr 2; apply Fin.ext; simp

end

end Papers.arxiv_2101_01945
